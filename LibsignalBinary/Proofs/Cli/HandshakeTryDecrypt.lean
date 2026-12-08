/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
import ProofLib.VDec.V2
import ProofLib.IPM
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDrops2
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import GeneratedLean.VDec.CliHandshakeTryDecryptDecomp

/-!
# `try_decrypt_with_state<Coins>` VDec V2 End-to-End Proof (`Cli.HandshakeTryDecrypt`)

Verifies `libsignal_protocol::session_management::try_decrypt_with_state::<Coins>`
(`tryDecryptWithStateAtom`) directly on its sharded V2 decompiled `LowIR`
(`GeneratedLean.VDec.CliHandshakeTryDecryptDecomp`) via `ProofLib.VDec.V2` + `IPM` + `ABI.V2`,
exposing `try_decrypt_with_state_of_narrow_ctx`, `try_decrypt_with_state_hrm_ok`, and
`try_decrypt_with_state_of_sdeps` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt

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

/-! ## 1. V2 Infrastructure: `CallCfg`, O(1) V1→V2 `FnSpecAt` Bridge, & Mod-16 Soundness Wrapper -/

private def tdMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

private abbrev tdCfg {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl cliHandshakeTryDecryptMachCFG cliHandshakeTryDecryptHints (tdMcs m pops)

private abbrev tdCfg0 : VDec.V2.CallCfg where
  symAddr        := fun _ => 0#64
  symSig?        := VDec.V2.symSigOfSigs cliHandshakeTryDecryptMachCFG.symSigs
  maxCalleeStack := 0
  sretSyms       := cliHandshakeTryDecryptMachCFG.sretSyms
  flavor         := .sysv
  retCount       := cliHandshakeTryDecryptHints.retRegs.length
  symSimdSig     := VDec.Lift.symSimdSigOf cliHandshakeTryDecryptMachCFG.symSimdSigs
  vretCount      := cliHandshakeTryDecryptHints.retVRegs.length

private abbrev cLocs : Nat → List RegLoc
  | 0 => []
  | 1 => [.x 0]
  | 2 => [.x 0, .x 1]
  | 3 => [.x 0, .x 1, .x 2]
  | 4 => [.x 0, .x 1, .x 2, .x 3]
  | 5 => [.x 0, .x 1, .x 2, .x 3, .x 4]
  | 6 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5]
  | 7 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6]
  | n => RegLoc.gprs n

private abbrev v1Sig (nArgs nRets stackNeed : Nat) : CallSig where
  argLocs   := cLocs nArgs
  retLocs   := cLocs nRets
  stackNeed := stackNeed
  flavor    := .sysv

private abbrev v1SigSret (nArgs nRets stackNeed : Nat) : CallSig where
  argLocs   := .sret :: cLocs nArgs
  retLocs   := cLocs nRets
  stackNeed := stackNeed
  flavor    := .sysv

private def v1CallSpec (nArgs nRets maxStack : Nat) (abi : AbiSpec) : CallSpec where
  sig  := v1Sig nArgs nRets maxStack
  pre  := fun args => abi.pre (CallSig.regsOfVals (cLocs nArgs) args)
  post := fun args rets => abi.post (CallSig.regsOfVals (cLocs nArgs) args) (CallSig.regsOfVals (cLocs nRets) rets)

private def v1CallSpecSret (nArgs nRets maxStack : Nat) (abi : AbiSpec) : CallSpec where
  sig  := v1SigSret nArgs nRets maxStack
  pre  := fun args => abi.pre (CallSig.regsOfVals (.sret :: cLocs nArgs) args)
  post := fun args rets => abi.post (CallSig.regsOfVals (.sret :: cLocs nArgs) args) (CallSig.regsOfVals (cLocs nRets) rets)

private theorem fnSpecAt_v1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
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

private theorem fnSpecAt_v1Sret {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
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

private theorem td_checkCall {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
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

private theorem td_checkCallSret {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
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

private theorem td_loadPairQ {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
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

private theorem td_loadPair64 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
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

private theorem td_storePairQ_uninit {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64) :
    (ptsToUninit p1 32 ∗
      ((ptsTo p1 .full (leBytes128 (VDec.IR.envGet env val1Idx).as128) ∗
        ptsTo p2 .full (leBytes128 (VDec.IR.envGet env val2Idx).as128)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePairQ_uninit (A := VDec.V2.arm64V2Arch)

private theorem td_storePairQ_split {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64) :
    (ptsToUninit p1 16 ∗ ptsToUninit p2 16 ∗
      ((ptsTo p1 .full (leBytes128 (VDec.IR.envGet env val1Idx).as128) ∗
        ptsTo p2 .full (leBytes128 (VDec.IR.envGet env val2Idx).as128)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePairQ_split_uninit (A := VDec.V2.arm64V2Arch)

private theorem td_storePair64_uninit {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64) :
    (ptsToUninit p1 16 ∗
      ((ptsTo p1 .full (leBytes64 (VDec.IR.envGet env val1Idx).as64) ∗
        ptsTo p2 .full (leBytes64 (VDec.IR.envGet env val2Idx).as64)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch)

private theorem td_storePair64_split {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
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
private theorem td_lift_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

/-! ## 2. Diverging `spqr::recv` / Allocator Specs & `TdEnv` Callee Accessors -/

private def spqrRecvPanicSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := pops.callStack
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
      stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      stBs.length ≤ 300000 ∧ pops.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
      (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true ∧
      pops.spqrRecvTerminates stBs msgBs ∧ pops.spqrRecvPhys ≤ pa ∧ pops.spqrRecvSlots ≤ sa⌝ ∗
    ptsToUninit sretPtr 0x30 ∗
    RustVecU8Own m.Block stPtr dqSt stBs ∗
    RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
    SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

private def spqrRecvStuckSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := pops.callStack
  pre := fun rb =>
    ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
      stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      stBs.length ≤ 300000 ∧ pops.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
      pops.allowSampleNttExcuse ∧ ¬ pops.spqrRecvTerminates stBs msgBs ∧
      pops.spqrRecvPhys ≤ pa ∧ pops.spqrRecvSlots ≤ sa⌝ ∗
    ptsToUninit sretPtr 0x30 ∗
    RustVecU8Own m.Block stPtr dqSt stBs ∗
    RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
    SpqrOnceStorageInv pl ∗ m.Heap pa sa
  post := fun _ _ => ⌜False⌝

private theorem spqr_recv_panic_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec m F K pops abortPre stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa) := by
  intro rb cap hsp hcap
  dsimp only [spqrRecvPanicSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
      stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      stBs.length ≤ 300000 ∧ pops.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
      (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true ∧
      pops.spqrRecvTerminates stBs msgBs ∧ pops.spqrRecvPhys ≤ pa ∧ pops.spqrRecvSlots ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        RustVecU8Own m.Block stPtr dqSt stBs ∗ RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
        SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre)) ?_
  refine Reaches.pure_left fun ⟨h0, h1, h8, hs1, hs2, hs3, hm1, hm2, hm3, hr1, hr2, hr3, hsl, hsv, hml, hp, ht, hpa, hsa⟩ => ?_
  exact Reaches.mono_post (fun _ => AtomSep.pure_elim False.elim)
    (hspqr_panic rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap hsp hcap h0 h1 h8
      hs1 hs2 hs3 hm1 hm2 hm3 hr1 hr2 hr3 hsl hsv hml hp ht hpa hsa)

private theorem spqr_recv_stuck_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvStuckSpec m pops stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa) := by
  intro rb cap hsp hcap
  dsimp only [spqrRecvStuckSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
      stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      stBs.length ≤ 300000 ∧ pops.trPqrValid stBs ∧ msgBs.length ≤ 2097152 ∧
      pops.allowSampleNttExcuse ∧ ¬ pops.spqrRecvTerminates stBs msgBs ∧
      pops.spqrRecvPhys ≤ pa ∧ pops.spqrRecvSlots ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        RustVecU8Own m.Block stPtr dqSt stBs ∗ RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
        SpqrOnceStorageInv pl ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨h0, h1, h8, hs1, hs2, hs3, hm1, hm2, hm3, hr1, hr2, hr3, hsl, hsv, hml, hexc, hnt, hpa, hsa⟩ => ?_
  have hdup : ctx ⊢ ctx ∗ SampleNttExcuseCtx onExit pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (pext.excuseCtx hexc))
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup) (by sep_perm))
    (Reaches.bind (Reaches.frame (R := SampleNttExcuseCtx onExit pl)
      (pext.spqr_recv_stuck hexc rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap hsp hcap h0 h1 h8
        hs1 hs2 hs3 hm1 hm2 hm3 hr1 hr2 hr3 hsl hsv hml hnt hpa hsa))
      fun pc' => reaches_of_sampleNttStuck (pl := pl) (R := emp) (by sep_perm))

private def tdAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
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

private theorem td_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem td_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem td_memmove_in_buf_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  AbiCallOk.mono_ctx (pers_pair (td_ctx_memmove hctx) (td_ctx_memcpy hctx))
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff hpl.sym_memmove hpl.sym_memcpy
      hndef_mc (hpl.no_veneers memmoveAtom.id 0x68))

/-- Bundled external proof context for `try_decrypt_with_state<Coins>` V2 helpers. -/
private structure TdEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) where
  hpl         : CliHrmPlacement pl
  hndef_mc    : pl.undefWeak "memcpy" = false
  hctx        : ctx ⊢ TryDecryptLoadedCtx pl
  hrt         : ctx ⊢ RuntimeLoadedCtx pl
  hm          : ctx ⊢ m.Ctx
  pext        : CliExtProtocol onExit pl ctx m F K pops abortPre
  hfmt_ok     : ProtocolAddrFmtOk onExit pl ctx m pops
  hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre
  hmlkem      : pops.allowMlKem

private theorem TdEnv.maxLogOff {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := E.pext.maxLogOff

private theorem TdEnv.rodata5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes :=
  Entails.trans (td_ctx_rodata5 E.hctx)
    (roDataAtomLoaded_noRelocs (atom := lanon_f338034f43cf1bed19add95adef97012_5Atom) (pl := pl) (by decide))

private theorem TdEnv.aesBadLen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ ptsTo (pl.atomAddr aesDecBadLenErrAtom.id) .discarded aesDecBadLenErrAtom.bytes :=
  Entails.trans E.pext.aesDecBadLenErr
    (roDataAtomLoaded_noRelocs (atom := aesDecBadLenErrAtom) (pl := pl) (by decide))

private theorem TdEnv.aesFailed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ ptsTo (pl.atomAddr aesDecFailedErrAtom.id) .discarded aesDecFailedErrAtom.bytes :=
  Entails.trans E.pext.aesDecFailedErr
    (roDataAtomLoaded_noRelocs (atom := aesDecFailedErrAtom) (pl := pl) (by decide))

private theorem TdEnv.deallocFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ptr : BitVec 64) (req pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 1)
      (v1CallSpec 3 0 (tdMcs m pops) (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) :=
  fnSpecAt_v1 3 0 (tdMcs m pops) (by dsimp [freeBlockNoRefundSpec, tdMcs]; omega)
    (td_dealloc_no_refund_ok m ptr req pa sa E.hpl E.hrt E.hm)

private theorem TdEnv.allocFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (req align pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 0)
      (v1CallSpec 2 1 (tdMcs m pops) (tdAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed)) :=
  fnSpecAt_v1 2 1 (tdMcs m pops) (by dsimp [tdAllocSpec, tdMcs]; omega)
    (td_alloc_ok m req align pa sa E.hpl E.hrt E.hm)

private theorem TdEnv.noAllocShimFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 2)
      (v1CallSpec 0 0 (tdMcs m pops) rustNoAllocShimSpec) :=
  fnSpecAt_v1 0 0 (tdMcs m pops) (by dsimp [rustNoAllocShimSpec, tdMcs]; omega)
    (rust_no_alloc_shim_in_runtime_ctx E.hpl.runtime E.hrt)

private theorem TdEnv.memcpyFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 24)
      (v1CallSpec 3 1 (tdMcs m pops) (memcpyUninitSpec dq srcBs)) :=
  fnSpecAt_v1 3 1 (tdMcs m pops) (by dsimp [memcpyUninitSpec, tdMcs]; omega)
    (td_memcpy_uninit_ok dq srcBs E.hpl E.hctx)

private theorem TdEnv.memmoveFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 25)
      (v1CallSpec 3 1 (tdMcs m pops) (memmoveInBufSpec base bufBs dstOff srcOff)) :=
  fnSpecAt_v1 3 1 (tdMcs m pops) (by dsimp [memmoveInBufSpec, tdMcs]; omega)
    (td_memmove_in_buf_ok base bufBs dstOff srcOff E.hpl E.hndef_mc E.hctx)

private theorem TdEnv.dropChainFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem TdEnv.coinsFillFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 26)
      (v1CallSpec 2 1 (tdMcs m pops) (coinsFillUninitSpec pl dqTape dstPtr nextPtr len tape)) :=
  fnSpecAt_v1 2 1 (tdMcs m pops) (by dsimp [coinsFillUninitSpec, tdMcs]; omega)
    (AbiCallOk.mono_ctx (td_ctx_coins E.hctx)
      (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape E.hpl.coins Entails.rfl))

private theorem TdEnv.trApplyFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (trPtr stPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 16)
      (v1CallSpec 2 0 (tdMcs m pops)
        (trApplyToSessionStateSpec m.Heap m.Block trPtr stPtr tr sd pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1 2 0 (tdMcs m pops) (by dsimp [trApplyToSessionStateSpec, tdMcs]; omega)
    (E.pext.tr_apply_to_session_ok trPtr stPtr tr sd pa sa)

private theorem TdEnv.clearUnackFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 11)
      (v1CallSpec 1 1 (tdMcs m pops)
        (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)) :=
  fnSpecAt_v1 1 1 (tdMcs m pops) (by dsimp [clearUnackPreKeyMsgSpec, tdMcs]; omega)
    (E.pext.session_state_clear_unack_ok selfPtr sd pa sa)

private theorem TdEnv.localIkFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 9)
      (v1CallSpecSret 1 0 (tdMcs m pops)
        (sessionStateLocalIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  fnSpecAt_v1Sret 1 0 (tdMcs m pops) (by dsimp [sessionStateLocalIkSpec, tdMcs]; omega)
    (E.pext.session_state_local_ik_ok sretPtr selfPtr dq sd)

private theorem TdEnv.remoteIkFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 10)
      (v1CallSpecSret 1 0 (tdMcs m pops)
        (sessionStateRemoteIkSpec m.Block sretPtr selfPtr dq sd pops.callStack)) :=
  fnSpecAt_v1Sret 1 0 (tdMcs m pops) (by dsimp [sessionStateRemoteIkSpec, tdMcs]; omega)
    (E.pext.session_state_remote_ik_ok sretPtr selfPtr dq sd)

private theorem TdEnv.sameAccountFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem TdEnv.trFromFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem TdEnv.findRecvCkFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr rsPtr ekPtr : BitVec 64) (dqRs dqEk : Dfrac) (rs : RatchetState) (ek : PublicKey) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 8)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (ratchetFindRecvChainKeySpec m.Block sretPtr rsPtr ekPtr dqRs dqEk rs ek pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [ratchetFindRecvChainKeySpec, tdMcs]; omega)
    (E.pext.ratchet_find_recv_ck_ok sretPtr rsPtr ekPtr dqRs dqEk rs ek)

private theorem TdEnv.createChainFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

private theorem ptsTo_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsTo (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq bs ⊢ ptsTo (base + BitVec.ofNat 64 c) dq bs :=
  Entails.of_eq (congrArg (fun p => ptsTo p dq bs) (ab_add base h))

private theorem ptsToU32_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 32}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU32 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢ ptsToU32 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU32 p dq v) (ab_add base h))

private theorem ptsToU64_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 64}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢ ptsToU64 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU64 p dq v) (ab_add base h))

private theorem ptsTo_of_w128 {p : BitVec 64} {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ⊢ ptsTo p .full bs :=
  Entails.of_eq (congrArg (ptsTo p .full) (leBytes128_word128_exact h16))

private theorem hide_hyp {Q : SepProp} : Q ⊢ ∃ₛ K : SepProp, ⌜K ⊢ Q⌝ ∗ K :=
  Entails.trans (pure_sepConj_intro_left Entails.rfl Entails.rfl) (sepExists_intro (fun K => ⌜K ⊢ Q⌝ ∗ K) Q)

private theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem expose_spqrErrorOwn_to (p q : BitVec 64) (err : Error) (hq24 : q.toNat + 0x18 ≤ 2 ^ 64) :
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

private theorem spe_copy_wand (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (tail40 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeCopyTag tag = true) (ht40 : tail40.length = 40) :
    emp ⊢ ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) := by
  iStart; iIntros [hw ht]
  dsimp only [SignalProtocolErrorAnyOwn]
  iExists (.copy tag tail40); dsimp only [SignalProtocolErrorValOwn]; iFrame!

private theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab) :
    (ab 0).toNat + 1380 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 1380 rfl).2 (by decide)

private theorem ab0_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab) :
    ab 0 ≠ 0#64 :=
  (hab.toBoundsOk 0 1380 rfl).1

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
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

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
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

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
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

private theorem u_split {p q : BitVec 64} {k m n : Nat} (hk : m + n = k) (hq : q = p + BitVec.ofNat 64 m) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit q n := by
  subst hk; subst hq
  simpa [Nat.add_sub_cancel_left] using ptsToUninit_slice0 (base := p) (total := m + n) (len := m) (Nat.le_add_right m n)

private theorem u_split3 {p q r : BitVec 64} {k a b c : Nat} (hk : a + b + c = k)
    (hq : q = p + BitVec.ofNat 64 a) (hr : r = p + BitVec.ofNat 64 (a + b)) :
    ptsToUninit p k ⊢ ptsToUninit p a ∗ ptsToUninit q b ∗ ptsToUninit r c := by
  iStart as h
  iDestruct (u_split (m := a) (n := b + c) (by omega) hq) with [h] as [ha hbc]
  iDestruct (u_split (q := r) (m := b) (n := c) rfl (by rw [hq, hr]; bv_omega)) with [hbc] as [hb hc]
  iFrame

private theorem u_split4 {p q r s : BitVec 64} {k a b c d : Nat} (hk : a + b + c + d = k)
    (hq : q = p + BitVec.ofNat 64 a) (hr : r = p + BitVec.ofNat 64 (a + b))
    (hs : s = p + BitVec.ofNat 64 (a + b + c)) :
    ptsToUninit p k ⊢ ptsToUninit p a ∗ ptsToUninit q b ∗ ptsToUninit r c ∗ ptsToUninit s d := by
  iStart as h
  iDestruct (u_split (m := a) (n := b + c + d) (by omega) hq) with [h] as [ha hbcd]
  iDestruct (u_split3 (q := r) (r := s) (a := b) (b := c) (c := d) rfl
    (by rw [hq, hr]; bv_omega) (by rw [hq, hs]; bv_omega)) with [hbcd] as [hb [hc hd]]
  iFrame

private theorem u_merge {p q : BitVec 64} {m n k : Nat} (hk : m + n = k) (hq : q = p + BitVec.ofNat 64 m) :
    (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p k := by
  subst hk; subst hq; exact ptsToUninit_merge

private theorem sepAnd_fst {A B : SepProp} : (A ∧ₛ B) ⊢ A := AtomSep.sepAnd_elim_left A B
private theorem sepAnd_snd {A B : SepProp} : (A ∧ₛ B) ⊢ B := AtomSep.sepAnd_elim_right A B
private theorem sepAnd3_mid {A B C : SepProp} : (A ∧ₛ (B ∧ₛ C)) ⊢ B :=
  Entails.trans (AtomSep.sepAnd_elim_right A (B ∧ₛ C)) (AtomSep.sepAnd_elim_left B C)
private theorem sepAnd3_thd {A B C : SepProp} : (A ∧ₛ (B ∧ₛ C)) ⊢ C :=
  Entails.trans (AtomSep.sepAnd_elim_right A (B ∧ₛ C)) (AtomSep.sepAnd_elim_right B C)

private theorem u_split_ab0 {p : BitVec 64} {k m n : Nat}
    (hk : m + n = k := by rfl) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  u_split hk rfl

private theorem u_merge_ab0 {p : BitVec 64} {m n k : Nat}
    (hk : m + n = k := by rfl) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p k :=
  u_merge hk rfl

private theorem u_split_ab {p : BitVec 64} {off k m n off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    ptsToUninit (p + BitVec.ofNat 64 off) k ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n :=
  u_split hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

private theorem u_merge_ab {p : BitVec 64} {off m n k off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    (ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n) ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) k :=
  u_merge hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

private theorem u_reclaim1 (p : BitVec 64) (b : BitVec 8) :
    ptsTo p .full [b] ⊢ |==> ptsToUninit p 1 :=
  ptsTo_reclaim_len 1 rfl

private theorem u_reclaim2 (p : BitVec 64) (w : BitVec 16) :
    ptsTo p .full (leBytes16 w) ⊢ |==> ptsToUninit p 2 :=
  ptsTo_reclaim_len 2 (by simp [leBytes16])

private theorem u_reclaim4 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 :=
  ptsTo_reclaim_len 4 (by simp [leBytes32])

private theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  ptsTo_reclaim_len 8 (by simp [leBytes64])

private theorem u_reclaim16 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  ptsTo_reclaim_len 16 (by simp [leBytes128])

private theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

private theorem reclaim_vec_backing
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  iStart as [hbs hun]
  iMod (ptsTo_reclaim (addr := buf) (bs := bs)) with [hbs] as hu1
  iDestruct (ptsToUninit_merge (addr := buf) (m := bs.length) (n := cap - bs.length)) with [hu1 hun] as hall
  rw [Nat.add_sub_of_le hle]; iModIntro; iExact hall

private theorem reclaim_optSenderChain (p : BitVec 64) (sc : Option SenderChain) :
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

private theorem reclaim_tr_to_err_slots (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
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

/-! ## 4. Epilogue Blocks (`blk 21, 20, 18, 16, 15, 13, 12, 11, 10, 44, 63, 58, 29`) -/

private theorem td_blk21_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp) :
    (ctx ∗ retPost []) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 21 [] tailPost := by
  iStart as [#hctx hret]
  wp_ret

private theorem td_blk20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr : BitVec 64) (bs48 : List (BitVec 8)) (hbs48 : bs48.length = 48) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 1252 ∗
      ptsTo (ab 0 + 1252#64) .full bs48 ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
      ((ptsTo sretPtr .full bs48 ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 20 [.i64 sretPtr] tailPost := by
  let b0 := bs48.take 16; let b1 := (bs48.drop 16).take 16; let b2 := bs48.drop 32
  have hb0 : b0.length = 16 := by simp [b0, hbs48]
  have hb1 : b1.length = 16 := by simp [b1, hbs48]
  have hb2 : b2.length = 16 := by simp [b2, hbs48]
  have hsplit : bs48 = b0 ++ b1 ++ b2 := by
    dsimp only [b0, b1, b2]
    rw [List.append_assoc, show bs48.drop 32 = (bs48.drop 16).drop 16 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  have h1252 : ptsTo (ab 0 + 1252#64) .full bs48 =
      (ptsTo (ab 0 + 1252#64) .full b0 ∗ ptsTo (ab 0 + 1268#64) .full b1 ∗
        ptsTo (ab 0 + 1284#64) .full b2) := by
    conv_lhs => rw [hsplit]
    rw [← ptsTo_join_step (q := ab 0 + 1284#64) (by simp [hb0, hb1]) (by simp [hb0, hb1, hb2]),
        ← ptsTo_join_step (q := ab 0 + 1268#64) (by rw [hb0]; bv_omega) (by simp [hb0, hb1])]
    sep_perm
  have hsret_eq : (ptsTo sretPtr .full b0 ∗ ptsTo (sretPtr + 16#64) .full b1 ∗
      ptsTo (sretPtr + 32#64) .full b2) = ptsTo sretPtr .full bs48 := by
    rw [hsplit]; simp only [← sepConj_assoc]
    rw [ptsTo_join_step (by rw [hb0]) (by simp [hb0, hb1]),
        ptsTo_join_step (by simp [hb0, hb1]) (by simp [hb0, hb1, hb2])]
  iStart as [#hctx [hsret [hu0 [hsrc [hu1 hret]]]]]
  rw [h1252]; iDestruct hsrc as [h0 [h1 h2]]
  iDestruct (u_split3 (q := sretPtr + 16#64) (r := sretPtr + 32#64) (a := 16) (b := 16) (c := 16)
    rfl (by bv_omega) (by bv_omega)) with [hsret] as [hs0 [hs1 hs2]]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1252#64) (ab 0 + 1268#64) rfl (by bv_omega) hb0 hb1)
  iSplitL [h0]; · iExact h0
  iSplitL [h1]; · iExact h1
  iIntros [h0 h1]
  wp_steps
  rw [leBytes128_word128_exact hb0, leBytes128_word128_exact hb1, leBytes128_word128_exact hb2]
  iMod (ptsTo_reclaim_len 16 hb0) with [h0] as hr0
  iMod (ptsTo_reclaim_len 16 hb1) with [h1] as hr1
  iMod (ptsTo_reclaim_len 16 hb2) with [h2] as hr2
  iDestruct (u_merge (m := 1252) (n := 16) rfl (by bv_omega)) with [hu0 hr0] as ha1
  iDestruct (u_merge (m := 1268) (n := 16) rfl (by bv_omega)) with [ha1 hr1] as ha2
  iDestruct (u_merge (m := 1284) (n := 16) rfl (by bv_omega)) with [ha2 hr2] as ha3
  iDestruct (u_merge (m := 1300) (n := 80) rfl (by bv_omega)) with [ha3 hu1] as hall
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_20
  iApply (td_blk21_ok (ctx := ctx) m pops ab retPost tailPost)
  iSplitL []; · iExact #hctx
  iApply hret
  iSplitR [hall]
  · rw [← hsret_eq]; iFrame
  · iExact hall

private theorem td_blk18_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem td_blk16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem td_blk15_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem td_blk13_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr w0 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 104 ∗
      ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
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
    iIntros [hh hall]; iApply hret; dsimp only [PollReadyVecResultOwn]; iFrame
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
    iIntros [hh hall]; iApply hret; dsimp only [PollReadyVecResultOwn]; iFrame

private theorem td_blk12_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr w0 w28 w8 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40)
    (hw28 : leBytes32 (w28.truncate 32) = (tail40.drop 16).take 4)
    (hw8 : leBytes32 (w8.truncate 32) = tail40.drop 36) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 432 ∗
      ptsTo (ab 0 + 660#64) .full ((tail40.drop 20).take 16) ∗
      ptsTo (ab 0 + 676#64) .full (tail40.take 16) ∗
      ptsToUninit (ab 0 + 692#64) 688 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 12
      [.i64 w28, .i64 w8, .i64 sretPtr, .i64 w0] tailPost := by
  let b0 := tail40.take 16; let m4 := (tail40.drop 16).take 4
  let c16 := (tail40.drop 20).take 16; let e4 := tail40.drop 36
  have hb0 : b0.length = 16 := by simp [b0, ht40]
  have hm4 : m4.length = 4 := by simp [m4, ht40]
  have hc16 : c16.length = 16 := by simp [c16, ht40]
  have he4 : e4.length = 4 := by simp [e4, ht40]
  have ht_eq : b0 ++ m4 ++ c16 ++ e4 = tail40 := by
    dsimp only [b0, m4, c16, e4]
    rw [List.append_assoc, List.append_assoc,
        show tail40.drop 36 = (tail40.drop 20).drop 16 by rw [List.drop_drop], List.take_append_drop,
        show tail40.drop 20 = (tail40.drop 16).drop 4 by rw [List.drop_drop], List.take_append_drop,
        List.take_append_drop]
  iStart as [#hctx [hsret [hwand [hu0 [hrcs [hu52 [hpqr [hu228 [hc16p [hb0p [hu692 [hheap hret]]]]]]]]]]]]
  iDestruct (u_split (q := ab 0 + 332#64) (m := 104) (n := 328) rfl (by bv_omega)) with [hu228] as [hu228a hu332]
  iDestruct (u_split4 (q := ab 0 + 348#64) (r := ab 0 + 352#64) (s := ab 0 + 368#64)
    (a := 16) (b := 4) (c := 16) (d := 292) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu332] as [hu332a [hu348 [hu352 hu368]]]
  iDestruct (u_split (q := ab 0 + 372#64) (m := 4) (n := 288) rfl (by bv_omega)) with [hu368] as [hu368a hu372a]
  iDestruct (u_split4 (q := ab 0 + 804#64) (r := ab 0 + 820#64) (s := ab 0 + 836#64)
    (a := 112) (b := 16) (c := 16) (d := 544) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu692] as [hu692a [hu804 [hu820 hu836]]]
  wp_steps
  iDestruct (u_merge (m := 16) (n := 16) (k := 32) rfl (by bv_omega)) with [hu804 hu820] as hu804_32
  iApply (td_storePairQ_uninit (ab 0 + 804#64) (ab 0 + 820#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]) (by bv_omega))
  iSplitL [hu804_32]; · iExact hu804_32
  iIntros [hu804 hu820]
  wp_steps
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_12
  rw [leBytes128_word128_exact hb0, leBytes128_word128_exact hc16, hw28, hw8]
  have hmerge40 : (((ptsTo (ab 0 + 332#64) .full b0 ∗ ptsTo (ab 0 + 348#64) .full m4) ∗
      ptsTo (ab 0 + 352#64) .full c16) ∗ ptsTo (ab 0 + 368#64) .full e4) =
      ptsTo (ab 0 + 332#64) .full tail40 := by
    rw [← ht_eq]
    rw [ptsTo_join_step (by rw [hb0]; bv_omega) (by simp [hb0, hm4]),
        ptsTo_join_step (by simp [hb0, hm4]) (by simp [hb0, hm4, hc16]),
        ptsTo_join_step (by simp [hb0, hm4, hc16]) (by simp [hb0, hm4, hc16, he4])]
  iCombine hu332a hu348 hu352 hu368a as ht40p
  rw [show BitVec.ofNat 64 (292 + 40) = 332#64 from rfl, show BitVec.ofNat 64 (292 + 60) = 352#64 from rfl, hmerge40]
  iMod (ptsTo_reclaim_len 16 hc16) with [hc16p] as hrc16
  iMod (ptsTo_reclaim_len 16 hb0) with [hb0p] as hrb0
  iMod (ptsTo_reclaim_len 16 hc16) with [hu804] as hr804
  iMod (ptsTo_reclaim_len 16 hb0) with [hu820] as hr820
  iDestruct (u_merge (m := 288) (n := 16) rfl (by bv_omega)) with [hu372a hrc16] as hm1
  iDestruct (u_merge (m := 304) (n := 16) rfl (by bv_omega)) with [hm1 hrb0] as hm2
  iDestruct (u_merge (m := 320) (n := 112) rfl (by bv_omega)) with [hm2 hu692a] as hm3
  iDestruct (u_merge (m := 432) (n := 16) rfl (by bv_omega)) with [hm3 hr804] as hm4
  iDestruct (u_merge (m := 448) (n := 16) rfl (by bv_omega)) with [hm4 hr820] as hm5
  iDestruct (u_merge (m := 464) (n := 544) rfl (by bv_omega)) with [hm5 hu836] as hu372All
  iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40); iFrame!

private theorem td_blk11_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (x2 sretPtr : BitVec 64) (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 11 [.i64 x2, .i64 sretPtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hrcs [hu52 [hpqr [hu228 [hheap hret]]]]]]]]
  wp_steps
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_11
  iDestruct (u_split4 (q := ab 0 + 660#64) (r := ab 0 + 676#64) (s := ab 0 + 692#64)
    (a := 432) (b := 16) (c := 16) (d := 688) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu228] as [hu228a [hu660 [hu676 hu692]]]
  iMaterialize hu660 as ⟨%c16, %hc16, hc16p⟩
  iMaterialize hu676 as ⟨%b0, %hb0, hb0p⟩
  let w0 : BitVec 64 := (0x18#64 &&& 0x0000ffffffffffff#64 ||| 0x8000000000000000#64) - 0x4#64
  let w8 : BitVec 64 := 0x18#64 &&& 0x0000ffffffffffff#64 ||| 0x8000000000000000#64
  let tail40 := b0 ++ leBytes32 (x2.truncate 32) ++ c16 ++ leBytes32 (w8.truncate 32)
  have ht40 : tail40.length = 40 := by simp [tail40, hb0, hc16, leBytes32]
  have hw0 : w0 = speTagBaseWord + BitVec.ofNat 64 20 := by decide
  have hcopy : isSpeCopyTag 20 = true := by decide
  have hb0_eq : tail40.take 16 = b0 := by
    dsimp only [tail40]; rw [List.append_assoc, List.append_assoc, List.take_left' hb0]
  have hm4_eq : (tail40.drop 16).take 4 = leBytes32 (x2.truncate 32) := by
    dsimp only [tail40]; rw [List.append_assoc, List.append_assoc, List.drop_left' hb0, List.take_left' (by rfl)]
  have hc16_eq : (tail40.drop 20).take 16 = c16 := by
    dsimp only [tail40]; rw [List.append_assoc, List.drop_left' (by simp [hb0, leBytes32]), List.take_left' hc16]
  have he4_eq : tail40.drop 36 = leBytes32 (w8.truncate 32) := by
    dsimp only [tail40]; rw [List.drop_left' (by simp [hb0, hc16, leBytes32])]
  iDestruct (spe_copy_wand m.Block sretPtr 20 tail40 hsret48 hcopy ht40) as hwand
  rw [← hw0]
  iApply (td_blk12_ok E ab retPost tailPost sretPtr w0 x2 w8 tail40 chs pqrBs pa sa
    ht40 hm4_eq.symm he4_eq.symm)
  rw [hb0_eq, hc16_eq]; iFrame!

private theorem td_blk10_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (x2 sretPtr v0 : BitVec 64) (bs8 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hbs8 : bs8.length = 8) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 152 ∗
      ptsToU64 (ab 0 + 380#64) .full v0 ∗ ptsTo (ab 0 + 388#64) .full bs8 ∗
      ptsToUninit (ab 0 + 396#64) 984 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 10 [.i64 x2, .i64 sretPtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hrcs [hu52 [hpqr [hu228 [hv0 [hbs8p [hu396 [hheap hret]]]]]]]]]]]
  dsimp only [ptsToU64]
  iDestruct (u_split4 (q := ab 0 + 676#64) (r := ab 0 + 684#64) (s := ab 0 + 692#64)
    (a := 280) (b := 8) (c := 8) (d := 688) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu396] as [hu396a [hu676 [hu684 hu692]]]
  wp_steps
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_10
  iMod (u_reclaim8 _ _) with [hv0] as hrv0
  iMod (ptsTo_reclaim_len 8 hbs8) with [hbs8p] as hrbs8
  iMod (u_reclaim8 _ _) with [hu676] as hr676
  iMod (u_reclaim8 _ _) with [hu684] as hr684
  iDestruct (u_merge (m := 152) (n := 8) rfl (by bv_omega)) with [hu228 hrv0] as hm1
  iDestruct (u_merge (m := 160) (n := 8) rfl (by bv_omega)) with [hm1 hrbs8] as hm2
  iDestruct (u_merge (m := 168) (n := 280) rfl (by bv_omega)) with [hm2 hu396a] as hm3
  iDestruct (u_merge (m := 448) (n := 8) rfl (by bv_omega)) with [hm3 hr676] as hm4
  iDestruct (u_merge (m := 456) (n := 8) rfl (by bv_omega)) with [hm4 hr684] as hm5
  iDestruct (u_merge (m := 464) (n := 688) rfl (by bv_omega)) with [hm5 hu692] as hu228All
  iApply (td_blk11_ok E ab retPost tailPost x2 sretPtr chs pqrBs pa sa hsret48); iFrame!

private theorem td_blk44_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (x2 sretPtr : BitVec 64) (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 44 [.i64 x2, .i64 sretPtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hrcs [hu52 [hpqr [hu228 [hheap hret]]]]]]]]
  iDestruct (u_split4 (q := ab 0 + 676#64) (r := ab 0 + 684#64) (s := ab 0 + 692#64)
    (a := 448) (b := 8) (c := 8) (d := 688) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu228] as [hu228a [hu676 [hu684 hu692]]]
  wp_steps
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_44
  iMod (u_reclaim8 _ _) with [hu676] as hr676
  iMod (u_reclaim8 _ _) with [hu684] as hr684
  iDestruct (u_merge (m := 448) (n := 8) rfl (by bv_omega)) with [hu228a hr676] as hm1
  iDestruct (u_merge (m := 456) (n := 8) rfl (by bv_omega)) with [hm1 hr684] as hm2
  iDestruct (u_merge (m := 464) (n := 688) rfl (by bv_omega)) with [hm2 hu692] as hu228All
  iApply (td_blk11_ok E ab retPost tailPost x2 sretPtr chs pqrBs pa sa hsret48); iFrame!

private theorem td_blk63_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 104 ∗
      ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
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

private theorem td_blk58_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full bufPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 104 ∗
      ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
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

private theorem td_blk29_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr statePtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (sd : ProtoSessionData) (pt : List (BitVec 8)) (pa sa : Nat)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      SessionStructureOwn m.Block statePtr .full sd ∗
      ptsToUninit (ab 0) 28 ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 40 ∗
      RustVecU8Own m.Block (ab 0 + 332#64) .full pt ∗
      ptsToUninit (ab 0 + 356#64) 1024 ∗
      m.Heap pa sa ∗
      ((∃ₛ pa' sa' : Nat, ⌜pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 29
      [.i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hstate [hu0 [htr [hu292 [hpt [hu356 [hheap hret]]]]]]]]]
  iDestruct (reloc_vecU8 m.Block .full pt (ab 0 + 332#64) (sretPtr + 8#64) (by bv_omega)) with [hpt] as ⟨%pt24, [%hpt24 [hpt24p hptWand]]⟩
  let pt16 := pt24.take 16; let pt8 := pt24.drop 16
  have hpt16 : pt16.length = 16 := by simp [pt16, hpt24]
  have hpt8 : pt8.length = 8 := by simp [pt8, hpt24]
  have hpt_sp : ptsTo (ab 0 + 332#64) .full pt24 =
      (ptsTo (ab 0 + 332#64) .full pt16 ∗ ptsTo (ab 0 + 348#64) .full (leBytes64 (word64OfBytesLE pt8 0))) := by
    rw [leBytes64_word64_exact hpt8, ← List.take_append_drop 16 pt24,
        ← ptsTo_join_step (q := ab 0 + 348#64) (by simp [hpt24]) (by simp [hpt24])]
  rw [hpt_sp]; iDestruct hpt24p as [hpt16p hpt8p]
  iDestruct (HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr (ab 0 + 28#64) (ab 0 + 372#64)
    (ab0_off_bound hab (off := 372) (len := 264) (by omega))) with [htr] as ⟨%tr264, [%htr264 [htr264p htrWand]]⟩
  iDestruct (u_split4 (q := sretPtr + 8#64) (r := sretPtr + 24#64) (s := sretPtr + 32#64)
    (a := 8) (b := 16) (c := 8) (d := 16) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hsret] as [hs0 [hs1 [hs2 hs3]]]
  iDestruct (u_split3 (q := ab 0 + 308#64) (r := ab 0 + 316#64)
    (a := 16) (b := 8) (c := 16) rfl (by bv_omega) (by bv_omega)) with [hu292] as [hu292a [hu308 hu316]]
  iDestruct (u_split3 (q := ab 0 + 372#64) (r := ab 0 + 636#64)
    (a := 16) (b := 264) (c := 744) rfl (by bv_omega) (by bv_omega)) with [hu356] as [hu356a [hu372 hu636]]
  wp_steps
  rw [leBytes128_word128_exact hpt16]
  iDestruct (E.memcpyFn .full tr264) with [#hctx] as #hmc
  td_call 24, 3, 1, (memcpyUninitSpec .full tr264)
  iSplitL [hu372 htr264p]
  · td_call_dsimp memcpyUninitSpec
    iSplitL []; · iPureIntro; exact ⟨by rw [htr264]; rfl, ab0_off_bound hab (off := 372) (len := 264) (by omega),
      ab0_off_bound hab (off := 28) (len := 264) (by omega)⟩
    rw [htr264]; iFrame
  · iClear hmc; td_call_dsimp memcpyUninitSpec
    iIntros %_mc [htrDst [htrSrc %_hmc]]
    iApplyWand htrWand htrDst as htrAt372
    wp_steps
    iDestruct (E.trApplyFn (ab 0 + 372#64) statePtr tr sd pa sa) with [#hctx] as #happly
    td_call 16, 2, 0, (trApplyToSessionStateSpec m.Heap m.Block (ab 0 + 372#64) statePtr tr sd pa sa
      pops.callPhys pops.callSlots pops.callStack)
    iSplitL [htrAt372 hstate hheap]
    · td_call_dsimp trApplyToSessionStateSpec
      iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hpa, hsa⟩
      iFrame
    · iClear happly; td_call_dsimp trApplyToSessionStateSpec
      iIntros ⟨%pa1, %sa1, [%hp1 [htrU [hstate' hheap']]]⟩
      rcases hp1 with ⟨hpa1, hsa1⟩
      wp_steps
      iDestruct (E.clearUnackFn statePtr (applyTrProto tr sd) pa1 sa1) with [#hctx] as #hclr
      td_call 11, 1, 1, (clearUnackPreKeyMsgSpec m.Heap m.Block statePtr (applyTrProto tr sd) pa1 sa1 m.freeStackNeed)
      iSplitL [hstate' hheap']
      · td_call_dsimp clearUnackPreKeyMsgSpec
        iSplitL []; · iPureIntro; rfl
        iFrame
      · iClear hclr; td_call_dsimp clearUnackPreKeyMsgSpec
        iIntros %_cu [hstate'' hheap'']
        wp_steps
        td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_29
        iMaterialize hs3 as ⟨%pad16, %hpad16, hpad16p⟩
        iMod (ptsTo_reclaim_len 264 htr264) with [htrSrc] as hr28
        iMod (ptsTo_reclaim_len 16 hpt16) with [hu292a] as hr292
        iMod (u_reclaim8 _ _) with [hu308] as hr308
        iMod (ptsTo_reclaim_len 16 hpt16) with [hpt16p] as hr332
        iMod (u_reclaim8 _ _) with [hpt8p] as hr348
        iDestruct (u_merge (m := 28) (n := 264) rfl (by bv_omega)) with [hu0 hr28] as hm1
        iDestruct (u_merge (m := 292) (n := 16) rfl (by bv_omega)) with [hm1 hr292] as hm2
        iDestruct (u_merge (m := 308) (n := 8) rfl (by bv_omega)) with [hm2 hr308] as hm3
        iDestruct (u_merge (m := 316) (n := 16) rfl (by bv_omega)) with [hm3 hu316] as hm4
        iDestruct (u_merge (m := 332) (n := 16) rfl (by bv_omega)) with [hm4 hr332] as hm5
        iDestruct (u_merge (m := 348) (n := 8) rfl (by bv_omega)) with [hm5 hr348] as hm6
        iDestruct (u_merge (m := 356) (n := 16) rfl (by bv_omega)) with [hm6 hu356a] as hm7
        iDestruct (u_merge (m := 372) (n := 264) rfl (by bv_omega)) with [hm7 htrU] as hm8
        iDestruct (u_merge (m := 636) (n := 744) rfl (by bv_omega)) with [hm8 hu636] as hall
        have hsret_pt : (ptsTo (sretPtr + 8#64) .full pt16 ∗
            ptsTo (sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE pt8 0))) =
            ptsTo (sretPtr + 8#64) .full pt24 := by
          rw [leBytes64_word64_exact hpt8, ← List.take_append_drop 16 pt24]
          exact ptsTo_join_step (by rw [hpt16]; bv_omega) (by omega)
        iCombine hs1 hs2 as hsPt24
        rw [hsret_pt]
        iApplyWand hptWand hsPt24 as hptVec
        iApply (td_blk21_ok (ctx := ctx) m pops ab retPost tailPost)
        iSplitL []; · iExact #hctx
        iApply hret
        iExists pa1, sa1
        iSplitL []; · iPureIntro; exact ⟨hpa1, hsa1⟩
        iSplitL [hs0 hptVec hpad16p]
        · dsimp only [PollReadyVecResultOwn]
          iExists pad16
          iSplitL []; · iPureIntro; exact ⟨hsret48, hpad16⟩
          iSplitL [hs0]; · dsimp only [ptsToU64, Protocol.DefsLayout.resultOkNeg2Word]; iExact hs0
          iFrame
        · iFrame

/-! ## 5. Stage 1 (`is_self_send`: blks 0–7, 34) -/

private theorem list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

private theorem trunc8_zext32 (x : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 x) = x := by bv_omega
private theorem trunc16_zext32 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by bv_omega
private theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega

private theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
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

private theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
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

private theorem word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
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

private theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

private theorem td_blk3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (w0 w1 statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 1352 ∗
      ((ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗ ptsToUninit (ab 0 + 28#64) 1352) -∗
        VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 8
          [.i64 statePtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 3
      [.i64 w0, .i64 w1, .i64 statePtr, .i64 sretPtr, .i64 smPtr,
       .i64 sessType32, .i64 receiverPtr, .i64 msgType32] tailPost := by
  iStart as [#hctx [hu0 [hsender [hu28 hk8]]]]
  iDestruct (E.maxLogOff) with [#hctx] as #hlog
  dsimp only [ptsToU64, maxLogLevelFilterSym]
  iDestruct (u_split4 (q := ab 0 + 996#64) (r := ab 0 + 1004#64) (s := ab 0 + 1012#64)
    (a := 968) (b := 8) (c := 8) (d := 368) rfl (by bv_omega) (by bv_omega) (by bv_omega)) with [hu28] as [hu28a [hu996 [hu1004 hu1012]]]
  iDestruct (u_split3 (q := ab 0 + 1252#64) (r := ab 0 + 1260#64)
    (a := 240) (b := 8) (c := 120) rfl (by bv_omega) (by bv_omega)) with [hu1012] as [hu1012a [hu1252 hu1260]]
  wp_steps
  rw [show BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64 from rfl]
  wp_steps
  rw [show (tdCfg pl m pops).symAddr 29 = pl.symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" from rfl]
  wp_steps; wp_branch hlt
  · wp_steps
    td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_5
    iMod (u_reclaim8 _ _) with [hu996] as hr996
    iMod (u_reclaim8 _ _) with [hu1004] as hr1004
    iMod (u_reclaim8 _ _) with [hu1252] as hr1252
    iDestruct (u_merge (m := 968) (n := 8) rfl (by bv_omega)) with [hu28a hr996] as hm1
    iDestruct (u_merge (m := 976) (n := 8) rfl (by bv_omega)) with [hm1 hr1004] as hm2
    iDestruct (u_merge (m := 984) (n := 240) rfl (by bv_omega)) with [hm2 hu1012a] as hm3
    iDestruct (u_merge (m := 1224) (n := 8) rfl (by bv_omega)) with [hm3 hr1252] as hm4
    iDestruct (u_merge (m := 1232) (n := 120) rfl (by bv_omega)) with [hm4 hu1260] as hu28All
    iApply hk8; iFrame
  · exfalso; exact absurd (by decide : (0#64 : BitVec 64) < 2#64) (by simp at hlt)

private theorem td_blk2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (w0 w1 statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 352 ∗
      ptsToU64 (ab 0 + 380#64) .full w0 ∗ ptsToU64 (ab 0 + 388#64) .full w1 ∗
      ptsToUninit (ab 0 + 396#64) 984 ∗
      ((ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗ ptsToUninit (ab 0 + 28#64) 1352) -∗
        VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 8
          [.i64 statePtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 2
      [.i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 receiverPtr, .i64 msgType32] tailPost := by
  iStart as [#hctx [hu0 [hsender [hu28 [hw0 [hw1 [hu396 hk8]]]]]]]
  dsimp only [ptsToU64]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 380#64) (ab 0 + 388#64)
    (bs1 := leBytes64 w0) (bs2 := leBytes64 w1) rfl (by bv_omega) (by simp [leBytes64]) (by simp [leBytes64]))
  iSplitL [hw0]; · iExact hw0
  iSplitL [hw1]; · iExact hw1
  iIntros [hw0 hw1]
  wp_steps
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_2
  iMod (u_reclaim8 _ _) with [hw0] as hr380
  iMod (u_reclaim8 _ _) with [hw1] as hr388
  iDestruct (u_merge (m := 352) (n := 8) rfl (by bv_omega)) with [hu28 hr380] as hm1
  iDestruct (u_merge (m := 360) (n := 8) rfl (by bv_omega)) with [hm1 hr388] as hm2
  iDestruct (u_merge (m := 368) (n := 984) rfl (by bv_omega)) with [hm2 hu396] as hu28All
  iApply (td_blk3_ok E ab retPost tailPost _ _ statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr)
  iFrame!

private theorem td_blk6_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (localIk : IdentityKey) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 344 ∗
      RemoteIkResultOwn m.Block (ab 0 + 372#64) .full (.ok none) ∗
      ptsToUninit (ab 0 + 428#64) 824 ∗
      IdentityKeyAt (ab 0 + 1252#64) .full localIk ∗
      ptsToUninit (ab 0 + 1284#64) 96 ∗
      ((ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352) -∗
        VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 8
          [.i64 statePtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 6
      [.i64 receiverPtr, .i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 msgType32] tailPost := by
  iStart as [#hctx [hu0 [hsender [hu28 [hrem [hu428 [hlik [hu1284 hk8]]]]]]]]
  dsimp only [RemoteIkResultOwn]
  iDestruct hrem as ⟨%pad54, [%hp54 [ht0 [ht1 hpad54]]]⟩
  rcases hp54 with ⟨_, h54⟩
  let p0 := pad54.take 4; let p1 := (pad54.drop 4).take 2
  let p2 := (pad54.drop 6).take 8; let p3 := (pad54.drop 14).take 8
  let p5 := (pad54.drop 23).take 8; let p7 := pad54.drop 32
  have hp0l : p0.length = 4 := by simp [p0, h54]
  have hp1l : p1.length = 2 := by simp [p1, h54]
  have hp2l : p2.length = 8 := by simp [p2, h54]
  have hp3l : p3.length = 8 := by simp [p3, h54]
  have hp5l : p5.length = 8 := by simp [p5, h54]
  have hp7l : p7.length = 22 := by simp [p7, h54]
  have hsp54 : ptsTo (ab 0 + 374#64) .full pad54 =
      (ptsTo (ab 0 + 374#64) .full p0 ∗ ptsTo (ab 0 + 378#64) .full p1 ∗
        ptsTo (ab 0 + 380#64) .full p2 ∗ ptsTo (ab 0 + 388#64) .full p3 ∗
        ptsTo (ab 0 + 396#64) .full [pad54.getD 22 0#8] ∗
        ptsTo (ab 0 + 397#64) .full p5 ∗ ptsTo (ab 0 + 405#64) .full [pad54.getD 31 0#8] ∗
        ptsTo (ab 0 + 406#64) .full p7) := by
    rw [ptsTo_split2 (bs := pad54) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := pad54.drop 4) (n := 2) (by simp [h54]) (by simp [h54]),
        ptsTo_split2 (bs := (pad54.drop 4).drop 2) (n := 8) (by simp [h54]) (by simp [h54]),
        ptsTo_split2 (bs := ((pad54.drop 4).drop 2).drop 8) (n := 8) (by simp [h54]) (by simp [h54]),
        ptsTo_split2 (bs := (((pad54.drop 4).drop 2).drop 8).drop 8) (n := 1) (by simp [h54]) (by simp [h54]),
        ptsTo_split2 (bs := ((((pad54.drop 4).drop 2).drop 8).drop 8).drop 1) (n := 8) (by simp [h54]) (by simp [h54]),
        ptsTo_split2 (bs := (((((pad54.drop 4).drop 2).drop 8).drop 8).drop 1).drop 8) (n := 1) (by simp [h54]) (by simp [h54])]
    have hb22 : (pad54.drop 22).take 1 = [pad54.getD 22 0#8] := list_take1_drop pad54 22 0#8 (by omega)
    have hb31 : (pad54.drop 31).take 1 = [pad54.getD 31 0#8] := list_take1_drop pad54 31 0#8 (by omega)
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb22, hb31]; rfl
  rw [show ab 0 + 372#64 + 1#64 = ab 0 + 373#64 by bv_omega,
      show ab 0 + 372#64 + 2#64 = ab 0 + 374#64 by bv_omega, hsp54]
  iDestruct hpad54 as [hp0 [hp1 [hp2 [hp3 [hp4 [hp5 [hp6 hp7]]]]]]]
  dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU8]
  iDestruct hlik as [%_hlikB hlikP]
  iDestruct (u_split_ab (m := 296) (n := 48) (off2 := 324)) with [hu28] as [hu28a hu324r]
  iDestruct (u_split_ab (m := 8) (n := 40) (off2 := 332)) with [hu324r] as [hu324 hu332r]
  iDestruct (u_split_ab (m := 1) (n := 39) (off2 := 333)) with [hu332r] as [hu332 hu333]
  iDestruct (u_split_ab (m := 520) (n := 304) (off2 := 948)) with [hu428] as [hu428a hu948r]
  iDestruct (u_split_ab (m := 4) (n := 300) (off2 := 952)) with [hu948r] as [hu948 hu952r]
  iDestruct (u_split_ab (m := 2) (n := 298) (off2 := 954)) with [hu952r] as [hu952 hu954]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 380#64) (ab 0 + 388#64) (bs1 := p2) (bs2 := p3) rfl (by bv_omega) hp2l hp3l)
  iFrame [hp2 hp3]
  iIntros [hp2 hp3]
  wp_steps; wp_branch hbit
  · wp_steps
    td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_34
    iMod (u_reclaim8 _ _) with [hu324] as hr324
    iMod (u_reclaim1 _ _) with [hu332] as hr332
    iMod (u_reclaim1 _ _) with [ht0] as hr372
    iMod (u_reclaim1 _ _) with [ht1] as hr373
    iMod (ptsTo_reclaim_len 4 hp0l) with [hp0] as hr374
    iMod (ptsTo_reclaim_len 2 hp1l) with [hp1] as hr378
    iMod (ptsTo_reclaim_len 8 hp2l) with [hp2] as hr380
    iMod (ptsTo_reclaim_len 8 hp3l) with [hp3] as hr388
    iMod (u_reclaim1 _ _) with [hp4] as hr396
    iMod (ptsTo_reclaim_len 8 hp5l) with [hp5] as hr397
    iMod (u_reclaim1 _ _) with [hp6] as hr405
    iMod (ptsTo_reclaim_len 22 hp7l) with [hp7] as hr406
    iMod (u_reclaim4 _ _) with [hu948] as hr948
    iMod (u_reclaim2 _ _) with [hu952] as hr952
    iMod (ptsTo_reclaim_len 32 localIk.publicKey.bytes.toList_length) with [hlikP] as hr1252
    iDestruct (u_merge_ab (k := 304)) with [hu28a hr324] as hm1
    iDestruct (u_merge_ab (k := 305)) with [hm1 hr332] as hm2
    iDestruct (u_merge_ab (k := 344)) with [hm2 hu333] as hm3
    iDestruct (u_merge_ab (k := 345)) with [hm3 hr372] as hm4
    iDestruct (u_merge_ab (k := 346)) with [hm4 hr373] as hm5
    iDestruct (u_merge_ab (k := 350)) with [hm5 hr374] as hm6
    iDestruct (u_merge_ab (k := 352)) with [hm6 hr378] as hm7
    iDestruct (u_merge_ab (k := 360)) with [hm7 hr380] as hm8
    iDestruct (u_merge_ab (k := 368)) with [hm8 hr388] as hm9
    iDestruct (u_merge_ab (k := 369)) with [hm9 hr396] as hm10
    iDestruct (u_merge_ab (k := 377)) with [hm10 hr397] as hm11
    iDestruct (u_merge_ab (k := 378)) with [hm11 hr405] as hm12
    iDestruct (u_merge_ab (k := 400)) with [hm12 hr406] as hm13
    iDestruct (u_merge_ab (k := 920)) with [hm13 hu428a] as hm14
    iDestruct (u_merge_ab (k := 924)) with [hm14 hr948] as hm15
    iDestruct (u_merge_ab (k := 926)) with [hm15 hr952] as hm16
    iDestruct (u_merge_ab (k := 1224)) with [hm16 hu954] as hm17
    iDestruct (u_merge_ab (k := 1256)) with [hm17 hr1252] as hm18
    iDestruct (u_merge_ab (k := 1352)) with [hm18 hu1284] as hu28All
    iApply (td_blk3_ok E ab retPost tailPost _ _ statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr)
    iFrame!
  · exfalso; revert hbit; decide

private theorem td_blk6_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem td_blk0_to_8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63) :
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
      dsimp only [LocalIkResultOwn]
      iDestruct hlikRes as ⟨%pad7, %tail32, %w0, %w1, [%hp [htag [hpad7 [hw0 [hw1 htail32]]]]]⟩
      rcases hp with ⟨_, h7, h32⟩
      dsimp only [ptsToU8]
      wp_steps; wp_branch heq
      · iMod (u_reclaim1 _ _) with [htag] as hr372
        iMod (ptsTo_reclaim_len 7 h7) with [hpad7] as hr373
        iMod (ptsTo_reclaim_len 32 h32) with [htail32] as hr396
        iDestruct (u_merge_ab (k := 345)) with [hu28 hr372] as hm1
        iDestruct (u_merge_ab (k := 352)) with [hm1 hr373] as hu28_352
        rw [show BitVec.ofNat 64 (372 + 8) = 380#64 from rfl,
            show BitVec.ofNat 64 (372 + 16) = 388#64 from rfl,
            show BitVec.ofNat 64 (372 + 24) = 396#64 from rfl]
        iDestruct (u_merge_ab (k := 984)) with [hr396 hu428] as hu396_984
        have hf : evalIsSelfSend sd recipientName senderName = false := by simp [evalIsSelfSend, hlik]
        iApply (td_blk2_ok E ab retPost tailPost w0 w1 statePtr sretPtr smPtr
          (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
          (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr)
        iSplitL []; · iExact #hctx
        iSplitL [hu0]; · iExact hu0
        iSplitL [hu20]; · dsimp only [ptsToU64]; iExact hu20
        iSplitL [hu28_352]; · iExact hu28_352
        iSplitL [hw0]; · iExact hw0
        iSplitL [hw1]; · iExact hw1
        iSplitL [hu396_984]; · iExact hu396_984
        iIntros [hu0 [hsender hu28All]]
        iSpecialize hk8 with (BitVec.zeroExtend 64 0#32)
        iApply hk8
        iSplitL []; · iPureIntro; rw [hf]; decide
        iFrame
      · exfalso; revert heq; decide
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
            dsimp only [RemoteIkResultOwn]
            iDestruct hremRes as ⟨%pad7, %tail32, %w0, %w1, [%hp [htag [hpad7 [hw0 [hw1 htail32]]]]]⟩
            rcases hp with ⟨_, h7, h32⟩
            dsimp only [ptsToU8]
            wp_steps; wp_branch hne
            · exfalso; revert hne; decide
            · dsimp only [IdentityKeyAt, PublicKeyAt]
              iDestruct hlikAt1252 as [%_h1 hlikP]
              iMod (u_reclaim1 _ _) with [htag] as hr372
              iMod (ptsTo_reclaim_len 7 h7) with [hpad7] as hr373
              iMod (ptsTo_reclaim_len 32 h32) with [htail32] as hr396
              iMod (ptsTo_reclaim_len 32 localIk.publicKey.bytes.toList_length) with [hlikP] as hr1252
              iDestruct (u_merge_ab (k := 345)) with [hu28 hr372] as hm1
              iDestruct (u_merge_ab (k := 352)) with [hm1 hr373] as hu28_352
              rw [show BitVec.ofNat 64 (372 + 8) = 380#64 from rfl,
                  show BitVec.ofNat 64 (372 + 16) = 388#64 from rfl,
                  show BitVec.ofNat 64 (372 + 24) = 396#64 from rfl]
              iDestruct (u_merge_ab (k := 856)) with [hr396 hu428_824] as hn1
              iDestruct (u_merge_ab (k := 888)) with [hn1 hr1252] as hn2
              iDestruct (u_merge_ab (k := 984)) with [hn2 hu1284] as hu396_984
              have hf : evalIsSelfSend sd recipientName senderName = false := by
                unfold evalIsSelfSend; rw [hlik]; dsimp only
                split at hrem
                · simp at hrem
                · rename_i hne_emp; simp only [hne_emp, Bool.false_eq_true, ↓reduceIte]
                  cases hd : decodeIdentityKey sd.remoteIdentityPublic with
                  | error _ => rfl
                  | ok _ => simp [hd, Except.map] at hrem
              iApply (td_blk2_ok E ab retPost tailPost w0 w1 statePtr sretPtr smPtr
                (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
                (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr)
              iSplitL []; · iExact #hctx
              iSplitL [hu0]; · iExact hu0
              iSplitL [hu20]; · dsimp only [ptsToU64]; iExact hu20
              iSplitL [hu28_352]; · iExact hu28_352
              iSplitL [hw0]; · iExact hw0
              iSplitL [hw1]; · iExact hw1
              iSplitL [hu396_984]; · iExact hu396_984
              iIntros [hu0 [hsender hu28All]]
              iSpecialize hk8 with (BitVec.zeroExtend 64 0#32)
              iApply hk8
              iSplitL []; · iPureIntro; rw [hf]; decide
              iFrame
          | ok optRemote =>
            cases optRemote with
            | none =>
              have heval_eq : evalIsSelfSend sd recipientName senderName = false := by
                unfold evalIsSelfSend; rw [hlik]; dsimp only
                by_cases hemp : sd.remoteIdentityPublic.isEmpty = true
                · simp [hemp]
                · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
                  cases hd : decodeIdentityKey sd.remoteIdentityPublic with
                  | error _ => simp [hd, Except.map] at hrem
                  | ok _ => simp [hd, Except.map] at hrem
              dsimp only [RemoteIkResultOwn]
              iDestruct hremRes as ⟨%pad54, [%hp54 [ht0 [ht1 hpad54]]]⟩
              rcases hp54 with ⟨hb56, h54⟩
              dsimp only [ptsToU8]
              wp_steps; wp_branch hne
              · iApply (td_blk6_none_ok E ab retPost tailPost statePtr sretPtr smPtr
                  (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
                  (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr localIk)
                iSplitL []; · iExact #hctx
                iSplitL [hu0]; · iExact hu0
                iSplitL [hu20]; · dsimp only [ptsToU64]; iExact hu20
                iSplitL [hu28]; · iExact hu28
                iSplitL [ht0 ht1 hpad54]
                · dsimp only [RemoteIkResultOwn, ptsToU8]
                  iExists pad54; iSplitL []; · iPureIntro; exact ⟨hb56, h54⟩
                  rw [show ab 0 + 372#64 + 1#64 = ab 0 + BitVec.ofNat 64 (372 + 1) by bv_omega,
                      show ab 0 + 372#64 + 2#64 = ab 0 + BitVec.ofNat 64 (372 + 2) by bv_omega]
                  iFrame
                iSplitL [hu428_824]; · iExact hu428_824
                iSplitL [hlikAt1252]; · iExact hlikAt1252
                iSplitL [hu1284]; · iExact hu1284
                iIntros [hu0 [hsender hu28All]]
                iSpecialize hk8 with (BitVec.zeroExtend 64 0#32)
                iApply hk8
                iSplitL []; · iPureIntro; rw [heval_eq]; decide
                iFrame
              · exfalso; revert hne; decide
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

/-! ## 6. Stage 2a: `from_session_state`, `find_receiver_chain_key`, `create_chain` (blks 8–9, 22–23, 30–32) -/

private abbrev SmUnpacked (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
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

private theorem reloc_tripleRatchet_word0 (block : BitVec 64 → Nat → SepProp)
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
    (reloc_pair (HandshakeTryDecrypt0.reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair (HandshakeTryDecrypt0.reloc_publicKey .full tr.localIdentityKey.publicKey)
            (HandshakeTryDecrypt0.reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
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

private theorem td_blk32_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr smPtr msgType32 statePtr : BitVec 64)
    (err : SignalProtocolError) (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 28 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 152 ∗
      SignalProtocolErrorOwn m.Block (ab 0 + 380#64) .full err ∗
      ptsToUninit (ab 0 + 428#64) 952 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 32
      [.i64 sretPtr, .i64 smPtr, .i64 msgType32, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hrcs [hu52 [hpqr [hu228 [herr [hu428 [hheap hret]]]]]]]]]]
  iDestruct (speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 380#64) (dst := sretPtr) (err := err) hsret48)
    with [herr] as ⟨%w0, %tail40, [%hp [hw0 [ht40p hwand]]]⟩
  rcases hp with ⟨ht40, hw0_ne⟩
  let b0 := tail40.take 16; let m4 := (tail40.drop 16).take 4
  let c16 := (tail40.drop 20).take 16; let e4 := tail40.drop 36
  have hb0 : b0.length = 16 := by simp [b0, ht40]
  have hm4 : m4.length = 4 := by simp [m4, ht40]
  have hc16 : c16.length = 16 := by simp [c16, ht40]
  have he4 : e4.length = 4 := by simp [e4, ht40]
  have ht_sp : ptsTo (ab 0 + 388#64) .full tail40 =
      (ptsTo (ab 0 + 388#64) .full b0 ∗ ptsTo (ab 0 + 404#64) .full m4 ∗
        ptsTo (ab 0 + 408#64) .full c16 ∗ ptsTo (ab 0 + 424#64) .full e4) := by
    rw [ptsTo_split2 (bs := tail40) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := tail40.drop 16) (n := 4) (by simp [ht40]) (by simp [ht40]),
        ptsTo_split2 (bs := (tail40.drop 16).drop 4) (n := 16) (by simp [ht40]) (by simp [ht40])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; rfl
  rw [show ab 0 + 380#64 + 8#64 = ab 0 + 388#64 by bv_omega, ht_sp]
  iDestruct ht40p as [hb0p [hm4p [hc16p he4p]]]
  dsimp only [ptsToU64]
  iDestruct (u_split_ab (m := 232) (n := 720) (off2 := 660)) with [hu428] as [hu428a hu660r]
  iDestruct (u_split_ab (m := 16) (n := 704) (off2 := 676)) with [hu660r] as [hu660 hu676r]
  iDestruct (u_split_ab (m := 16) (n := 688) (off2 := 692)) with [hu676r] as [hu676 hu692]
  wp_steps
  rw [leBytes128_word128_exact hb0, leBytes128_word128_exact hc16]
  wp_branch hne
  · iMod (u_reclaim8 _ _) with [hw0] as hr380
    iMod (ptsTo_reclaim_len 16 hb0) with [hb0p] as hr388
    iMod (ptsTo_reclaim_len 4 hm4) with [hm4p] as hr404
    iMod (ptsTo_reclaim_len 16 hc16) with [hc16p] as hr408
    iMod (ptsTo_reclaim_len 4 he4) with [he4p] as hr424
    iDestruct (u_merge_ab (k := 160)) with [hu228 hr380] as hm1
    iDestruct (u_merge_ab (k := 176)) with [hm1 hr388] as hm2
    iDestruct (u_merge_ab (k := 180)) with [hm2 hr404] as hm3
    iDestruct (u_merge_ab (k := 196)) with [hm3 hr408] as hm4_m
    iDestruct (u_merge_ab (k := 200)) with [hm4_m hr424] as hm5
    iDestruct (u_merge_ab (k := 432)) with [hm5 hu428a] as hu228All
    iApply (td_blk12_ok E ab retPost tailPost sretPtr w0
      (BitVec.zeroExtend 64 (word32OfBytesLE m4 0)) (BitVec.zeroExtend 64 (word32OfBytesLE e4 0))
      tail40 chs pqrBs pa sa ht40
      (by rw [zext64_trunc32, leBytes32_word32_exact hm4])
      (by rw [zext64_trunc32, leBytes32_word32_exact he4]))
    iFrame!
  · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne; exact hw0_ne (by bv_omega)

private theorem td_blk30_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (sretPtr statePtr smPtr msgType32 ckMid4 receiverPtr senderPtr : BitVec 64)
    (smCounter : BitVec 32) (tr : TripleRatchet (List (BitVec 8))) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = none) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full smCounter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 1088 ∗
      m.Heap pa sa ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 30
      [.i64 smPtr, .i64 msgType32, .i64 ckMid4, .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [hheap hret]]]]]]]]]]
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  iDestruct htr as [%_hb264 [hrs [hpqr [hlik hrik]]]]
  iDestruct hrs as ⟨%pad, [%hpadP [hrcs [hosc [hrk [hmfj [hpc hpad]]]]]]⟩
  rcases hpadP with ⟨_, hpad⟩
  rw [hsc]; dsimp only [OptSenderChainAt, IdentityKeyAt, PublicKeyAt, ptsToU32, ptsToU64]
  iDestruct hosc as ⟨%tail100, [%ht100P [htag htail100]]⟩
  iDestruct hlik as [%_hlikB hlikP]
  iDestruct hrik as [%_hrikB hrikP]
  rcases ht100P with ⟨_, ht100⟩
  rw [show ab 0 + 28#64 + 24#64 = ab 0 + 52#64 by bv_omega,
      show ab 0 + 52#64 + 4#64 = ab 0 + 56#64 by bv_omega,
      show ab 0 + 28#64 + 128#64 = ab 0 + 156#64 by bv_omega,
      show ab 0 + 28#64 + 160#64 = ab 0 + 188#64 by bv_omega,
      show ab 0 + 28#64 + 168#64 = ab 0 + 196#64 by bv_omega,
      show ab 0 + 28#64 + 172#64 = ab 0 + 200#64 by bv_omega,
      show ab 0 + 28#64 + 176#64 = ab 0 + 204#64 by bv_omega,
      show ab 0 + 28#64 + 200#64 = ab 0 + 228#64 by bv_omega,
      show ab 0 + 28#64 + 232#64 = ab 0 + 260#64 by bv_omega]
  wp_steps; wp_branch hne
  · iMod (u_reclaim8 _ _) with [hrecv] as hr4
    iMod (u_reclaim4 _ _) with [hcnt] as hr12
    iMod (u_reclaim8 _ _) with [hsender] as hr20
    iDestruct (u_merge_ab0 (k := 12)) with [hu0 hr4] as hm1
    iDestruct (u_merge_ab0 (k := 16)) with [hm1 hr12] as hm2
    iDestruct (u_merge_ab0 (k := 20)) with [hm2 hu16] as hm3
    iDestruct (u_merge_ab0 (k := 28)) with [hm3 hr20] as hu0_28
    have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
    iMod (u_reclaim4 _ _) with [htag] as hr52
    iMod (ptsTo_reclaim_len 100 ht100) with [htail100] as hr56
    iMod (ptsTo_reclaim_len 32 hrk32) with [hrk] as hr156
    iMod (u_reclaim8 _ _) with [hmfj] as hr188
    iMod (u_reclaim4 _ _) with [hpc] as hr196
    iMod (ptsTo_reclaim_len 4 hpad) with [hpad] as hr200
    iDestruct (u_merge_ab (k := 104)) with [hr52 hr56] as hn1
    iDestruct (u_merge_ab (k := 136)) with [hn1 hr156] as hn2
    iDestruct (u_merge_ab (k := 144)) with [hn2 hr188] as hn3
    iDestruct (u_merge_ab (k := 148)) with [hn3 hr196] as hn4
    iDestruct (u_merge_ab (k := 152)) with [hn4 hr200] as hu52_152
    iMod (ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length) with [hlikP] as hr228
    iMod (ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length) with [hrikP] as hr260
    iDestruct (u_merge_ab (k := 64)) with [hr228 hr260] as hk1
    iDestruct (u_merge_ab (k := 1152)) with [hk1 hu292] as hu228_1152
    iApply (td_blk44_ok E ab retPost tailPost ckMid4 sretPtr
      (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa sa hsret48)
    iFrame!
  · exfalso; revert hne; decide

private theorem unfold_tr_someSc_ab0 (block : BitVec 64 → Nat → SepProp) (b : BitVec 64)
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

private theorem td_blk30_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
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
          (PollReadyVecResultOwn m.Block sretPtr none ∗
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
        dsimp only [CreateChainResultOwn, ptsToU32]
        iDestruct hccRes as ⟨%pad4, %tail16, [%herrP [hcct [hpad4 [herr htail16]]]]⟩
        rcases herrP with ⟨_, hp4, ht16⟩
        wp_steps; wp_branch hbit
        · exfalso; revert hbit; decide
        · iMod (u_reclaim8 _ _) with [hrecv] as hr4
          iMod (u_reclaim4 _ _) with [hcnt] as hr12
          iMod (u_reclaim8 _ _) with [hsender] as hr20
          iDestruct (u_merge_ab0 (k := 12)) with [hu0 hr4] as ha1
          iDestruct (u_merge_ab0 (k := 16)) with [ha1 hr12] as ha2
          iDestruct (u_merge_ab0 (k := 20)) with [ha2 hu16] as ha3
          iDestruct (u_merge_ab0 (k := 28)) with [ha3 hr20] as hu0_28
          dsimp only [PublicKeyAt, ChainKeyAt, IdentityKeyAt, ptsToU64, ptsToU32]
          iDestruct hpk as [%_hpkB hpkP]
          iDestruct hck as [%_hckB [hckK hckI]]
          iDestruct hlik as [%_hlikB hlikP]
          iDestruct hrik as [%_hrikB hrikP]
          iDestruct (ptsTo_ab_add (ab 0) (a := 120) (b := 32) (c := 152)) with [hckI] as hckI
          iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full pad4)
            (show BitVec.ofNat 64 (372 + 4) = 376#64 from rfl))) with [hpad4] as hpad4
          iDestruct (Entails.of_eq (congrArg (fun off => SignalProtocolErrorOwn m.Block (ab 0 + off) .full err)
            (show BitVec.ofNat 64 (372 + 8) = 380#64 from rfl))) with [herr] as herr
          iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full tail16)
            (show BitVec.ofNat 64 (372 + 56) = 428#64 from rfl))) with [htail16] as htail16
          iMod (u_reclaim4 _ _) with [htag] as hr52
          iMod (ptsTo_reclaim_len 32 oldSc.ratchetKey.publicKey.bytes.toList_length) with [hpkP] as hr56
          iMod (ptsTo_reclaim_len 16 hsk_t) with [hsk0] as hr88
          iMod (ptsTo_reclaim_len 16 hsk_d) with [hsk1] as hr104
          have hck32 : (keyToBytes32 oldSc.chainKey.key).length = 32 := by simp [keyToBytes32]
          iMod (ptsTo_reclaim_len 32 hck32) with [hckK] as hr120
          iMod (u_reclaim4 _ _) with [hckI] as hr152
          iMod (u_reclaim16 _ _) with [hrk0] as hr156
          iMod (u_reclaim16 _ _) with [hrk1] as hr172
          iMod (u_reclaim8 _ _) with [hmfj] as hr188
          iMod (u_reclaim4 _ _) with [hpc] as hr196
          iMod (ptsTo_reclaim_len 4 hpad) with [hpad] as hr200
          iDestruct (u_merge_ab (k := 36)) with [hr52 hr56] as hb1
          iDestruct (u_merge_ab (k := 52)) with [hb1 hr88] as hb2
          iDestruct (u_merge_ab (k := 68)) with [hb2 hr104] as hb3
          iDestruct (u_merge_ab (k := 100)) with [hb3 hr120] as hb4
          iDestruct (u_merge_ab (k := 104)) with [hb4 hr152] as hb5
          iDestruct (u_merge_ab (k := 120)) with [hb5 hr156] as hb6
          iDestruct (u_merge_ab (k := 136)) with [hb6 hr172] as hb7
          iDestruct (u_merge_ab (k := 144)) with [hb7 hr188] as hb8
          iDestruct (u_merge_ab (k := 148)) with [hb8 hr196] as hb9
          iDestruct (u_merge_ab (k := 152)) with [hb9 hr200] as hu52_152
          iMod (ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length) with [hlikP] as hr228
          iMod (ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length) with [hrikP] as hr260
          iMod (u_reclaim4 _ _) with [hcct] as hr372
          iMod (ptsTo_reclaim_len 4 hp4) with [hpad4] as hr376
          iDestruct (u_merge_ab (k := 64)) with [hr228 hr260] as hc1
          iDestruct (u_merge_ab (k := 144)) with [hc1 hu292a] as hc2
          iDestruct (u_merge_ab (k := 148)) with [hc2 hr372] as hc3
          iDestruct (u_merge_ab (k := 152)) with [hc3 hr376] as hu228_152
          iMod (ptsTo_reclaim_len 16 ht16) with [htail16] as hr428
          iDestruct (u_merge_ab (k := 952)) with [hr428 hu444_936] as hu428_952
          iDestruct (Entails.trans hK30 sepAnd_fst) with [hk] as hret_err
          iApply (td_blk32_ok E ab retPost tailPost sretPtr smPtr msgType32 statePtr err
            (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa1 sa1 hsret48)
          iFrame
          iIntros [hpoll [hheap hall]]
          iSpecialize hret_err with pa1
          iSpecialize hret_err with sa1
          iApply hret_err
          iSplit; · exact ⟨by rw [hcc]; rfl, hpa1, hsa1⟩
          dsimp only [PublicKeyAt]; iFrame

private theorem td_blk22_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (_E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (receiverPtr smPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (smCounter : BitVec 32) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) :
    (ctx ∗ ptsToUninit (ab 0) 12 ∗ ptsToU32 (ab 0 + 12#64) .full smCounter ∗
      ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsToU32 (ab 0 + 372#64) .full 1#32 ∗
      ChainKeyAt (ab 0 + 376#64) .full ck ∗
      ptsToUninit (ab 0 + 412#64) 968 ∗
      ((ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full smCounter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 688) -∗
       VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
         [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
          .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 22
      [.i64 receiverPtr, .i64 (BitVec.zeroExtend 64 1#32), .i64 smPtr, .i64 msgType32,
       .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hu0 [hcnt [hu16 [hsender [htr [hu292 [htag [hck [hu412 hk24]]]]]]]]]]
  dsimp only [ChainKeyAt, ptsToU32]
  iDestruct hck as [%_hckB [hckK hckI]]
  let ckb := keyToBytes32 ck.key
  have hck32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  let c0 := ckb.take 4; let c1 := (ckb.drop 4).take 8; let c2 := (ckb.drop 12).take 4
  let c3 := (ckb.drop 16).take 4; let c4 := ckb.drop 20 ++ leBytes32 ck.index
  have hc0 : c0.length = 4 := by simp [c0, hck32]
  have hc1 : c1.length = 8 := by simp [c1, hck32]
  have hc2 : c2.length = 4 := by simp [c2, hck32]
  have hc3 : c3.length = 4 := by simp [c3, hck32]
  have hc4 : c4.length = 16 := by simp [c4, hck32, leBytes32]
  have hsp_ck : (ptsTo (ab 0 + 376#64) .full ckb ∗ ptsTo (ab 0 + 408#64) .full (leBytes32 ck.index)) =
      (ptsTo (ab 0 + 376#64) .full c0 ∗ ptsTo (ab 0 + 380#64) .full c1 ∗
        ptsTo (ab 0 + 388#64) .full c2 ∗ ptsTo (ab 0 + 392#64) .full c3 ∗
        ptsTo (ab 0 + 396#64) .full c4) := by
    rw [ptsTo_split2 (bs := ckb) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := ckb.drop 4) (n := 8) (by simp [hck32]) (by simp [hck32]),
        ptsTo_split2 (bs := (ckb.drop 4).drop 8) (n := 4) (by simp [hck32]) (by simp [hck32]),
        ptsTo_split2 (bs := ((ckb.drop 4).drop 8).drop 4) (n := 4) (by simp [hck32]) (by simp [hck32]),
        ptsTo_append (addr := ab 0 + 396#64) (by simp [hck32, leBytes32]),
        show (ckb.drop 20).length = 12 by simp [hck32]]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, Nat.reduceAdd]; rfl
  rw [show ab 0 + 376#64 + 32#64 = ab 0 + 408#64 by bv_omega,
      show keyToBytes32 ck.key = ckb from rfl]
  iCombine hckK hckI as hckAll; rw [hsp_ck]
  iDestruct hckAll as [hc0p [hc1p [hc2p [hc3p hc4p]]]]
  iDestruct (u_split_ab0 (m := 4) (n := 8)) with [hu0] as [hu0_4 hu4_8]
  iDestruct (u_split_ab (m := 248) (n := 720) (off2 := 660)) with [hu412] as [hu412a hu660r]
  iDestruct (u_split_ab (m := 16) (n := 704) (off2 := 676)) with [hu660r] as [hu660 hu676r]
  iDestruct (u_split_ab (m := 4) (n := 700) (off2 := 680)) with [hu676r] as [hu676 hu680r]
  iDestruct (u_split_ab (m := 8) (n := 692) (off2 := 688)) with [hu680r] as [hu680 hu688r]
  iDestruct (u_split_ab (m := 4) (n := 688) (off2 := 692)) with [hu688r] as [hu688 hu692]
  iDestruct (u_split_ab (m := 176) (n := 512) (off2 := 868)) with [hu692] as [hu692a hu868r]
  iDestruct (u_split_ab (m := 16) (n := 496) (off2 := 884)) with [hu868r] as [hu868 hu884]
  wp_steps; wp_branch hne1
  · exfalso; revert hne1; decide
  · wp_steps
    td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_23
    rw [zext64_trunc32, zext64_trunc32, leBytes128_word128_exact hc4, leBytes128_word128_exact hc4,
        leBytes32_word32_exact hc0, leBytes64_word64_exact hc1, leBytes32_word32_exact hc2]
    have hjoin16 : ((ptsTo (ab 0 + 676#64) .full c0 ∗ ptsTo (ab 0 + 680#64) .full c1) ∗
        ptsTo (ab 0 + 688#64) .full c2) = ptsTo (ab 0 + 676#64) .full (ckb.take 16) := by
      have h16 : ckb.take 16 = c0 ++ c1 ++ c2 := by
        dsimp only [c0, c1, c2]
        rw [List.append_assoc, ← List.take_append_drop 4 (ckb.take 16), List.take_take, Nat.min_eq_left (by omega),
            List.drop_take, ← List.take_append_drop 8 ((ckb.drop 4).take 12), List.take_take,
            Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
      rw [h16, ptsTo_join_step (by rw [hc0]; bv_omega) (by simp [hc0, hc1]),
          ptsTo_join_step (by simp [hc0, hc1]) (by simp [hc0, hc1, hc2])]
    iCombine hu676 hu680 hu688 as h676_16; rw [hjoin16]
    iMod (u_reclaim4 _ _) with [htag] as hr372
    iMod (ptsTo_reclaim_len 4 hc0) with [hc0p] as hr376
    iMod (ptsTo_reclaim_len 8 hc1) with [hc1p] as hr380
    iMod (ptsTo_reclaim_len 4 hc2) with [hc2p] as hr388
    iMod (ptsTo_reclaim_len 4 hc3) with [hc3p] as hr392
    iMod (ptsTo_reclaim_len 16 hc4) with [hc4p] as hr396
    iDestruct (u_merge_ab (k := 84)) with [hu292 hr372] as ha1
    iDestruct (u_merge_ab (k := 88)) with [ha1 hr376] as ha2
    iDestruct (u_merge_ab (k := 96)) with [ha2 hr380] as ha3
    iDestruct (u_merge_ab (k := 100)) with [ha3 hr388] as ha4
    iDestruct (u_merge_ab (k := 104)) with [ha4 hr392] as ha5
    iDestruct (u_merge_ab (k := 120)) with [ha5 hr396] as ha6
    iDestruct (u_merge_ab (k := 368)) with [ha6 hu412a] as hu292_368
    iMod (ptsTo_reclaim_len 16 hc4) with [hu868] as hr868
    iDestruct (u_merge_ab (k := 192)) with [hu692a hr868] as hb1
    iDestruct (u_merge_ab (k := 688)) with [hb1 hu884] as hu692_688
    iApply hk24
    iSplitL [hu0_4]; · iExact hu0_4
    iSplitL [hu4_8]; · dsimp only [ptsToU64]; iExact hu4_8
    iSplitL [hcnt]; · iExact hcnt
    iFrame

private theorem ptsTo_split_208_16 (p : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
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

private theorem ptsTo_join_256_16L (p : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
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

private theorem td_blk22_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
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
          (PollReadyVecResultOwn m.Block sretPtr none ∗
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
      iDestruct (sepAnd_fst) with [hk] as hret_err
      iApply (td_blk30_none_ok E ab retPost tailPost sretPtr statePtr smPtr msgType32
        (BitVec.zeroExtend 64 (word32OfBytesLE t3 0)) receiverPtr senderPtr sm.counter tr pa sa hsc hsret48)
      iSplitL []; · iExact #hctx
      iSplitL [hsret]; · iExact hsret
      iSplitL [hu0_4]; · iExact hu0_4
      iSplitL [hu4_8]; · dsimp only [ptsToU64]; iExact hu4_8
      iSplitL [hu12]; · dsimp only [ptsToU32]; iExact hu12
      iSplitL [hu16]; · iExact hu16
      iSplitL [hsender]; · iExact hsender
      iSplitL [htr]; · iExact htr
      iSplitL [hu292_1088]; · iExact hu292_1088
      iSplitL [hheap]; · iExact hheap
      iIntros [hpoll [hheap hall]]
      iSpecialize hret_err with pa
      iSpecialize hret_err with sa
      iApply hret_err
      iSplitL []; · iPureIntro; exact ⟨Or.inl rfl, Nat.sub_le _ _, Nat.sub_le _ _⟩
      iFrame
    | some oldSc =>
      iApply (td_blk30_some_ok E ab retPost tailPost hab sretPtr statePtr smPtr msgType32
        (BitVec.zeroExtend 64 (word32OfBytesLE t3 0)) receiverPtr senderPtr dqSm tr oldSc sm pa sa
        hsc hsret48 hpa hsa)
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

private theorem ptsTo_split_208_16_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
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

private theorem ptsTo_join_256_16L_w128_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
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

private theorem u_split_28_for_blk9 (b : BitVec 64) :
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

private theorem reclaim_blk9_scratch (b : BitVec 64) (tr256 : List (BitVec 8)) (h256 : tr256.length = 256)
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

private theorem td_wpOps_append {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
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

private def blk9_ops_a : List VDec.IR.Op :=
  GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.ops.take 40

private def blk9_ops_b : List VDec.IR.Op :=
  (GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.ops.drop 40).take 50

private def blk9_ops_c : List VDec.IR.Op :=
  GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.ops.drop 90

private theorem blk9_ops_split :
    GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_9.ops =
      blk9_ops_a ++ (blk9_ops_b ++ blk9_ops_c) := by decide +kernel

private abbrev blk9_env1 (ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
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

private abbrev blk9_env2 (ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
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

private theorem td_blk9_part1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem td_blk9_part2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem td_blk9_part3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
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
          (PollReadyVecResultOwn m.Block sretPtr none ∗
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
      dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
      iDestruct hfindRes as ⟨%pad4, %tail16, %sPtr, %sBs, [%hfP [htag [hpad4 [hsPtr [hsLen [htail16 hsDisc]]]]]]⟩
      rcases hfP with ⟨_, hp4, ht16, _, _, _⟩
      iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [hpad4] as hpad4
      iDestruct (ptsToU64_ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl) with [hsPtr] as hsPtr
      iDestruct (ptsToU64_ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl) with [hsLen] as hsLen
      iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 24) (c := 396) rfl) with [htail16] as htail16
      wp_steps; wp_branch hne
      · exfalso; revert hne; decide
      · iMod (reclaim_tr_to_err_slots m.Block ab tr) with [htr] as [hrcs [hu52 [hpqr hu228_64]]]
        iMod (u_reclaim4 _ _) with [hu12] as hr12
        iMod (u_reclaim8 _ _) with [hsender] as hr20
        iDestruct (u_merge_ab0 (k := 16) rfl) with [hu0_12 hr12] as ha1
        iDestruct (u_merge_ab0 (k := 20) rfl) with [ha1 hu16] as ha2
        iDestruct (u_merge_ab0 (k := 28) rfl) with [ha2 hr20] as hu0_28
        iMod (u_reclaim4 _ _) with [htag] as hr372
        iMod (ptsTo_reclaim_len 4 hp4) with [hpad4] as hr376
        iMod (ptsTo_reclaim_len 16 ht16) with [htail16] as hr396
        iDestruct (u_merge_ab (k := 144) rfl rfl) with [hu228_64 hu292] as hb1
        iDestruct (u_merge_ab (k := 148) rfl rfl) with [hb1 hr372] as hb2
        iDestruct (u_merge_ab (k := 152) rfl rfl) with [hb2 hr376] as hu228_152
        iDestruct (u_merge_ab (k := 984) rfl rfl) with [hr396 hu412_968] as hu396_984
        iClear hsDisc
        iDestruct (Entails.trans hK9 sepAnd_fst) with [hk] as hret_err
        iApply (td_blk10_ok E ab retPost tailPost receiverPtr sretPtr sPtr
          (leBytes64 (BitVec.ofNat 64 sBs.length)) (tr.ratchet.receiverChains.map .ofReceiverChain)
          tr.pqrState pa sa rfl hsret48)
        dsimp only [ptsToU64]; iFrame
        iIntros [hpoll [hheap hall]]
        iSpecialize hret_err with pa
        iSpecialize hret_err with sa
        iApply hret_err
        iSplit; · exact ⟨Or.inl hfind, Nat.sub_le _ _, Nat.sub_le _ _⟩
        dsimp only [ptsToU32]; iFrame
    | some optCk =>
      cases optCk with
      | none =>
        dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
        iDestruct hfindRes as ⟨%tail36, [%ht36P [htag htail36]]⟩
        rcases ht36P with ⟨_, ht36⟩
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [htail36] as htail36
        wp_steps; wp_branch hne
        · iApply (td_blk22_none_ok E ab retPost tailPost hab receiverPtr smPtr msgType32 sretPtr statePtr
            senderPtr dqSm tr sm tail36 pa sa ht36 hsret48 hpa hsa)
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
        dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
        iDestruct hfindRes as [%_hfB [htag hck]]
        iDestruct (Entails.of_eq (congrArg (fun p => ChainKeyAt p .full ck) (ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl))) with [hck] as hck
        wp_steps; wp_branch hne
        · iDestruct (Entails.trans hK9 sepAnd3_mid) with [hk] as hk24
          iSpecialize hk24 with ck
          iSpecialize hk24 with %hfind
          iApply (td_blk22_some_ok E ab retPost tailPost receiverPtr smPtr msgType32 sretPtr statePtr
            senderPtr sm.counter tr ck)
          dsimp only [ptsToU32, ptsToU64]; iFrame
          iIntros [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 hu692]]]]]]]]]
          iApply hk24
          iFrame
        · exfalso; revert hne; decide

private theorem td_blk9_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) :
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
          (PollReadyVecResultOwn m.Block sretPtr none ∗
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
    statePtr senderPtr dqSm tr tr256 sm pa sa htr256 hsret48 hpa hsa)
  dsimp only [ptsToU32]; iFrame

private theorem td_blk8_to_24_45_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) :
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
          (PollReadyVecResultOwn m.Block sretPtr none ∗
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
      dsimp only [TripleRatchetResultOwn]
      iDestruct htrRes as ⟨%tail208, [%ht208P [htag [herr htail208]]]⟩
      rcases ht208P with ⟨_, ht208⟩
      rw [show ab 0 + 372#64 + 8#64 = ab 0 + 380#64 by bv_omega,
          show ab 0 + 372#64 + 56#64 = ab 0 + 428#64 by bv_omega]
      iDestruct (HandshakeTryDecrypt0.reloc_speOwn m.Block .full err (ab 0 + 380#64) sretPtr hsret48)
        with [herr] as ⟨%bs48, [%hbs48 [hbs48p hwandErr]]⟩
      let e0 := bs48.take 16; let e1 := (bs48.drop 16).take 16; let e2 := bs48.drop 32
      have he0 : e0.length = 16 := by simp [e0, hbs48]
      have he1 : e1.length = 16 := by simp [e1, hbs48]
      have he2 : e2.length = 16 := by simp [e2, hbs48]
      have hsp48 : ptsTo (ab 0 + 380#64) .full bs48 =
          (ptsTo (ab 0 + 380#64) .full e0 ∗ ptsTo (ab 0 + 396#64) .full e1 ∗ ptsTo (ab 0 + 412#64) .full e2) := by
        rw [ptsTo_split2 (bs := bs48) (n := 16) (by omega) (by omega),
            ptsTo_split2 (bs := bs48.drop 16) (n := 16) (by simp [hbs48]) (by simp [hbs48])]
        simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; rfl
      iDestruct (Entails.of_eq hsp48) with [hbs48p] as [he0p [he1p he2p]]
      dsimp only [ptsToU64]
      wp_steps
      iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268)).symm)
      iFrame [hu1252 hu1268]
      iIntros [hu1252 hu1268]
      wp_steps
      iDestruct (ptsTo_of_w128 he0) with [hu1252] as hu1252
      iDestruct (ptsTo_of_w128 he1) with [hu1268] as hu1268
      iDestruct (ptsTo_of_w128 he2) with [hu1284] as hu1284
      wp_branch heq
      · iMod (u_reclaim8 _ _) with [hsender] as hr20
        iMod (u_reclaim8 _ _) with [htag] as hr372
        iMod (ptsTo_reclaim_len 16 he0) with [he0p] as hr380
        iMod (ptsTo_reclaim_len 16 he1) with [he1p] as hr396
        iMod (ptsTo_reclaim_len 16 he2) with [he2p] as hr412
        iMod (ptsTo_reclaim_len 208 ht208) with [htail208] as hr428
        iDestruct (u_merge_ab0 (k := 28)) with [hu0 hr20] as ha1
        iDestruct (u_merge_ab0 (k := 372)) with [ha1 hu28_344] as ha2
        iDestruct (u_merge_ab0 (k := 380)) with [ha2 hr372] as ha3
        iDestruct (u_merge_ab0 (k := 396)) with [ha3 hr380] as ha4
        iDestruct (u_merge_ab0 (k := 412)) with [ha4 hr396] as ha5
        iDestruct (u_merge_ab0 (k := 428)) with [ha5 hr412] as ha6
        iDestruct (u_merge_ab0 (k := 636)) with [ha6 hr428] as ha7
        iDestruct (u_merge_ab0 (k := 1252)) with [ha7 hu636] as hu0_1252
        have hm48 : ((ptsTo (ab 0 + 1252#64) .full e0 ∗ ptsTo (ab 0 + 1268#64) .full e1) ∗
            ptsTo (ab 0 + 1284#64) .full e2) = ptsTo (ab 0 + 1252#64) .full bs48 := by
          have hcat : e0 ++ e1 ++ e2 = bs48 := by
            dsimp only [e0, e1, e2]
            rw [List.append_assoc, show bs48.drop 32 = (bs48.drop 16).drop 16 by rw [List.drop_drop],
                List.take_append_drop, List.take_append_drop]
          rw [← hcat, ptsTo_join_step (by rw [he0]; bv_omega) (by simp [he0, he1]),
              ptsTo_join_step (by simp [he0, he1]) (by simp [he0, he1, he2])]
        iCombine hu1252 hu1268 hu1284 as h1252_48; rw [hm48]
        iDestruct (Entails.trans hK8b sepAnd_fst) with [hk] as hret_err
        iApply (td_blk20_ok (ctx := ctx) m pops ab retPost tailPost sretPtr bs48 hbs48)
        iSplitL []; · iExact #hctx
        iSplitL [hsret]; · iExact hsret
        iSplitL [hu0_1252]; · iExact hu0_1252
        iSplitL [h1252_48]; · iExact h1252_48
        iSplitL [hu1300]; · iExact hu1300
        iIntros [hsretBs hall]
        iApplyWand hwandErr hsretBs as hsretErr
        iSpecialize hret_err with pa1
        iSpecialize hret_err with sa1
        iApply hret_err
        iSplitL []; · iPureIntro; exact ⟨Or.inl (by rw [htr]; rfl), by omega, by omega⟩
        iSplitL [hsretErr]
        · dsimp only [PollReadyVecResultOwn, SignalProtocolErrorOwn, SignalProtocolErrorAnyOwn]
          iDestruct hsretErr as ⟨%rv, [%_h2 hrv]⟩
          iExists rv; iExact hrv
        · iFrame
      · exfalso; revert heq; decide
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
          statePtr senderPtr dqSm tr tr256 sm pa1 sa1 htr256 hsret48 (by omega) (by omega))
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

/-! ### Stage 2b: DH Ratchet Step (blks 45–47, 53, 64–66, 71–79) -/

private theorem TdEnv.derivePubFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr skPtr : BitVec 64) (dq : Dfrac) (skBs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 5)
      (v1CallSpecSret 1 0 (tdMcs m pops)
        (privateKeyDerivePubBytesSpec sretPtr skPtr dq skBs pops.callStack)) :=
  fnSpecAt_v1Sret 1 0 (tdMcs m pops) (by dsimp [privateKeyDerivePubBytesSpec, tdMcs]; omega)
    (E.pext.private_key_derive_pub_ok sretPtr skPtr dq skBs)

private theorem TdEnv.x25519DropFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 22)
      (v1CallSpec 1 0 (tdMcs m pops) (x25519Drop32CallSpec pops.callStack ptr bs)) :=
  fnSpecAt_v1 1 0 (tdMcs m pops) (by dsimp [x25519Drop32CallSpec, tdMcs]; omega)
    (E.pext.x25519_static_drop_ok ptr bs)

private theorem TdEnv.pkSerFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (pkPtr : BitVec 64) (dq : Dfrac) (pk : PublicKey) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 13)
      (v1CallSpec 1 2 (tdMcs m pops) (publicKeySerializeSpec m pkPtr dq pk pa sa)) :=
  fnSpecAt_v1 1 2 (tdMcs m pops) (by dsimp [publicKeySerializeSpec, tdMcs]; omega)
    (E.pext.public_key_serialize_ok pkPtr dq pk pa sa)

private theorem TdEnv.ckToPbFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 6)
      (v1CallSpecSret 1 0 (tdMcs m pops)
        (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa m.mallocStackNeed)) :=
  fnSpecAt_v1Sret 1 0 (tdMcs m pops) (by dsimp [chainKeyToPbSpec, tdMcs]; omega)
    (E.pext.chain_key_to_pb_ok sretPtr ckPtr dq ck pa sa)

private theorem TdEnv.growChainFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (hdrPtr oldBuf : BitVec 64) (cap : Nat) (used : List (BitVec 8)) (pa sa : Nat) (hcap_le : cap ≤ 1000) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 14)
      (v1CallSpec 1 0 (tdMcs m pops)
        (rawVecGrowOneSpec 104 m.Heap m.Block hdrPtr oldBuf cap used pa sa
          pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1 1 0 (tdMcs m pops) (by dsimp [rawVecGrowOneSpec, tdMcs]; omega)
    (E.pext.grow_one_chain_ok hdrPtr oldBuf cap used pa sa hcap_le)

private theorem ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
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

private theorem and32_0xf8_clamp (b : BitVec 8) :
    (BitVec.zeroExtend 32 b &&& 0xf8#32).truncate 8 = b &&& 0xf8#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem bfm32_0_5_clamp (b : BitVec 8) :
    (Arm64.evalBitfield .W32 .BFM ((0x40#32).zeroExtend 64)
        ((BitVec.zeroExtend 32 b).zeroExtend 64) 0 5).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield]

private theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8)) (h32 : raw.length = 32) :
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

private theorem prevCtr_csinc_eq (idx : BitVec 32) :
    idx - (if Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) then 0#32 else 0#32 + 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32
  · subst hz; decide
  · have hf : Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) = false := by
      simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry]; bv_omega
    rw [hf, beq_eq_false_iff_ne.mpr hz]; simp

private theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

private theorem writeSlice_shift_left (headBs tailBs : List (BitVec 8)) :
    AtomSep.Pure.writeSlice (headBs ++ tailBs) 0
      (AtomSep.Pure.readSlice (headBs ++ tailBs) headBs.length tailBs.length) =
    tailBs ++ (headBs ++ tailBs).drop tailBs.length := by
  unfold AtomSep.Pure.writeSlice AtomSep.Pure.readSlice
  simp [List.drop_append_of_le_length (Nat.le_refl headBs.length)]

private theorem split_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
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

private theorem join_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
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

private theorem split_ck36_at (p : BitVec 64) (ck : ChainKey) :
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

private theorem pack_ck36_at (p : BitVec 64) (ck : ChainKey) (hb : p.toNat + 36 ≤ 2 ^ 64) :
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

private def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src; iStart as h; iExists bs, emp
  iSplit; · exact ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩
  iFrame

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : IndepReloc P n) :
    IndepReloc Q n := by
  intro src; rw [← heq src]
  iStart as hp; iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => heq dst ▸ hP.2 dst hd⟩
  iFrame

private theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only; iStart as [%_h hp]
  iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => pure_sepConj_intro_left hd (hP.2 dst hd)⟩
  iFrame

private theorem ireloc_frame_r {n : Nat} {P : BitVec 64 → SepProp} (H : SepProp) (h : IndepReloc P n) :
    IndepReloc (fun p => P p ∗ H) n := by
  intro src; dsimp only; iStart as [hp hH]
  iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, (B ∗ H)
  iSplit; · exact ⟨hP.1, fun dst hd => by rw [← sepConj_assoc]; exact sepConj_mono_left H (hP.2 dst hd)⟩
  iFrame

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, IndepReloc (F x) n) :
    IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only; iStart as ⟨%x, hx⟩
  iDestruct (h x src) with [hx] as ⟨%bs, %B, [%hP [hsrc hB]]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => Entails.trans (hP.2 dst hd) (sepExists_intro (fun y => F y dst) x)⟩
  iFrame

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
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

private theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp) (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1))) (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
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

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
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

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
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

private theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := ireloc_pure (ireloc_pair (by decide)
    (ireloc_pair (by decide) (ireloc_pair (by decide) (ireloc_vecU8 block ch.senderRatchetKey) (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
      (ireloc_vecMk block ch.messageKeys)) (ireloc_optChainKey block ch.chainKey))
  refine ireloc_congr (fun p => ?_) h104; simp only [Nat.reduceAdd, sepConj_assoc]

private theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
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

private theorem protoChainSlice_append_singleton (block : BitVec 64 → Nat → SepProp)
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

private theorem protoChainOwn_word0_and_tail96 (block : BitVec 64 → Nat → SepProp)
    (ch : ProtoChainData) (src dst : BitVec 64) (hdst : dst.toNat + 104 ≤ 2 ^ 64) :
    ProtoChainOwn block src .full ch ⊢
      ∃ₛ (w0 : BitVec 64) (tail96 : List (BitVec 8)),
        ⌜tail96.length = 96 ∧ w0 ≠ 0xffffffffffffffff#64⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail96 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail96) -∗ ProtoChainOwn block dst .full ch) := by
  dsimp only [ProtoChainOwn]
  iStart as [%_h [hsrk [hpriv [hmks hck]]]]
  dsimp only [RustVecU8Own]
  iDestruct hsrk as ⟨%cap, %bufPtr, [%hP [hcap [hbuf [hlen hback]]]]⟩
  rcases hP with ⟨_, hle, hcap63, hbnz, hbbnd⟩
  have hw_ne : BitVec.ofNat 64 cap ≠ 0xffffffffffffffff#64 := by bv_omega
  let hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)
  have hr16 := reloc_ptsTo .full hdr16; rw [show hdr16.length = 16 from rfl] at hr16
  have hr96 := reloc_pair hr16
    (reloc_pair (reloc_vecU8 block .full ch.senderRatchetKeyPrivate)
      (reloc_pair (reloc_vecMk block .full ch.messageKeys) (reloc_optChainKey block .full ch.chainKey)))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr96
  have heq80 : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (RustVecU8Own block ((p + 8#64) + 16#64) .full ch.senderRatchetKeyPrivate ∗
          (VecProtoMessageKeyOwn block (((p + 8#64) + 16#64) + 24#64) .full ch.messageKeys ∗
            OptProtoChainKeyOwn block ((((p + 8#64) + 16#64) + 24#64) + 24#64) .full ch.chainKey))) =
      (ptsToU64 (p + 8#64) .full bufPtr ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
        RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn block (p + 48#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn block (p + 72#64) .full ch.chainKey) := by
    intro p; dsimp only [ptsToU64, hdr16]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 bufPtr).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [heq80 src, heq80 dst] at hr96
  dsimp only [RustVecU8Own] at hr96
  iCombine hmks hck as hmc; iCombine hpriv hmc as hpmc; iCombine hlen hpmc as hlpmc; iCombine hbuf hlpmc as htailIn
  iDestruct (hr96) with [htailIn] as ⟨%tail96, [%ht96 [ht96p hwand96]]⟩
  iExists (BitVec.ofNat 64 cap), tail96
  iSplit; · exact ⟨ht96, hw_ne⟩
  iSplitL [hcap]; · iExact hcap
  iSplitL [ht96p]; · iExact ht96p
  iIntros [hd0 hd96]
  iApplyWand hwand96 hd96 as hdOut
  iDestruct hdOut as [hdBuf [hdLen [hdPriv [hdMks hdCk]]]]
  iSplit; · exact hdst
  iSplitR [hdPriv hdMks hdCk]
  · iExists cap, bufPtr
    iSplit; · exact ⟨by omega, hle, hcap63, hbnz, hbbnd⟩
    iFrame
  · iFrame

private theorem td_blk79_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (_E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (smPtr sretPtr statePtr : BitVec 64) (msgType32 : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (sendCk recvCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (hrk2 : rk2Bs.length = 32) :
    (ctx ∗ ptsToU32 (ab 0) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
      ptsToUninit (ab 0 + 52#64) 104 ∗
      ptsTo (ab 0 + 156#64) .full rk2Bs ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 704 ∗
      ptsTo (ab 0 + 996#64) .full newPub.bytes.toList ∗
      ptsTo (ab 0 + 1028#64) .full newPriv.bytes.toList ∗
      ptsToUninit (ab 0 + 1060#64) 128 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsTo (ab 0 + 1220#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ∗
      ptsTo (ab 0 + 1236#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1252#64) 128 ∗
      ((ptsToUninit (ab 0) 4 ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full
          { tr with ratchet :=
            { tr.ratchet with
              rootKey := bytesToKey32 rk2Bs
              senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
              receiverChains := newRcs
              previousCounter := prevCtr } } ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 688) -∗
       VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
         [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
          .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 79
      [.i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hmt [hrcs [hu52 [hrk2p [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hnp [hns [hu1060 [hrck0 [hrck1 [hsck0 [hsck1 [hu1252 hk24]]]]]]]]]]]]]]]]]]]]
  let npb := newPub.bytes.toList
  let nsb := newPriv.bytes.toList
  let sckb := keyToBytes32 sendCk.key
  let rckb := keyToBytes32 recvCk.key
  have hnp32 : npb.length = 32 := newPub.bytes.toList_length
  have hns32 : nsb.length = 32 := newPriv.bytes.toList_length
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hnp_t : (npb.take 16).length = 16 := by simp [hnp32]
  have hnp_d : (npb.drop 16).length = 16 := by simp [hnp32]
  have hns_t : (nsb.take 16).length = 16 := by simp [hns32]
  have hns_d : (nsb.drop 16).length = 16 := by simp [hns32]
  have hs0l : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  have hs1l : (sckb.take 16).length = 16 := by simp [hsck32]
  have hr0l : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  have hr1l : (rckb.take 16).length = 16 := by simp [hrck32]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 996#64) (bs := npb) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl])) with [hnp] as [hnp0 hnp1]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 1028#64) (bs := nsb) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1028) (b := 16) (c := 1044) rfl])) with [hns] as [hns0 hns1]
  iDestruct (u_split_ab (p := ab 0) (off := 52) (k := 104) (m := 4) (n := 100) (off2 := 56) rfl rfl) with [hu52] as [hu52a hr56]
  iDestruct (u_split_ab (p := ab 0) (off := 56) (k := 100) (m := 16) (n := 84) (off2 := 72) rfl rfl) with [hr56] as [hu56 hr72]
  iDestruct (u_split_ab (p := ab 0) (off := 72) (k := 84) (m := 16) (n := 68) (off2 := 88) rfl rfl) with [hr72] as [hu72 hr88]
  iDestruct (u_split_ab (p := ab 0) (off := 88) (k := 68) (m := 16) (n := 52) (off2 := 104) rfl rfl) with [hr88] as [hu88 hr104]
  iDestruct (u_split_ab (p := ab 0) (off := 104) (k := 52) (m := 16) (n := 36) (off2 := 120) rfl rfl) with [hr104] as [hu104 hr120]
  iDestruct (u_split_ab (p := ab 0) (off := 120) (k := 36) (m := 16) (n := 20) (off2 := 136) rfl rfl) with [hr120] as [hu120 hr136]
  iDestruct (u_split_ab (p := ab 0) (off := 136) (k := 20) (m := 4) (n := 16) (off2 := 140) rfl rfl) with [hr136] as [hu136 hu140]
  iDestruct (u_split_ab (p := ab 0) (off := 292) (k := 704) (m := 368) (n := 336) (off2 := 660) rfl rfl) with [hu292] as [hu292a hr660]
  iDestruct (u_split_ab (p := ab 0) (off := 660) (k := 336) (m := 16) (n := 320) (off2 := 676) rfl rfl) with [hr660] as [hu660 hr676]
  iDestruct (u_split_ab (p := ab 0) (off := 676) (k := 320) (m := 16) (n := 304) (off2 := 692) rfl rfl) with [hr676] as [hu676 hu692a]
  iDestruct (u_split_ab (p := ab 0) (off := 1060) (k := 128) (m := 16) (n := 112) (off2 := 1076) rfl rfl) with [hu1060] as [hu1060a hr1076]
  iDestruct (u_split_ab (p := ab 0) (off := 1076) (k := 112) (m := 16) (n := 96) (off2 := 1092) rfl rfl) with [hr1076] as [hu1076 hr1092]
  iDestruct (u_split_ab (p := ab 0) (off := 1092) (k := 96) (m := 16) (n := 80) (off2 := 1108) rfl rfl) with [hr1092] as [hu1092 hr1108]
  iDestruct (u_split_ab (p := ab 0) (off := 1108) (k := 80) (m := 16) (n := 64) (off2 := 1124) rfl rfl) with [hr1108] as [hu1108 hr1124]
  iDestruct (u_split_ab (p := ab 0) (off := 1124) (k := 64) (m := 16) (n := 48) (off2 := 1140) rfl rfl) with [hr1124] as [hu1124 hr1140]
  iDestruct (u_split_ab (p := ab 0) (off := 1140) (k := 48) (m := 16) (n := 32) (off2 := 1156) rfl rfl) with [hr1140] as [hu1140 hu1156]
  iCombine hrcs hrk2p hmfj hpc hu200 hpqr hlik hrik hu292a hu692a hu1060a hu1156 hu1252 hk24 as hSave79
  iDestruct (hide_hyp) with [hSave79] as ⟨%S79, [%hS79 hSave79]⟩
  dsimp only [ptsToU32]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1220#64) (ab 0 + 1236#64) (by rfl) (ab_add (ab 0) (a := 1220) (b := 16) (c := 1236) rfl).symm hs0l hs1l)
  iFrame [hsck0 hsck1]; iIntros [hsck0 hsck1]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 996#64) (ab 0 + 1012#64) (by rfl) (ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl).symm hnp_t hnp_d)
  iFrame [hnp0 hnp1]; iIntros [hnp0 hnp1]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1028#64) (ab 0 + 1044#64) (by rfl) (ab_add (ab 0) (a := 1028) (b := 16) (c := 1044) rfl).symm hns_t hns_d)
  iFrame [hns0 hns1]; iIntros [hns0 hns1]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1076#64) (ab 0 + 1092#64) (by rfl) (ab_add (ab 0) (a := 1076) (b := 16) (c := 1092) rfl).symm)
  iFrame [hu1076 hu1092]; iIntros [hu1076 hu1092]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1188#64) (ab 0 + 1204#64) (by rfl) (ab_add (ab 0) (a := 1188) (b := 16) (c := 1204) rfl).symm hr0l hr1l)
  iFrame [hrck0 hrck1]; iIntros [hrck0 hrck1]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1108#64) (ab 0 + 1124#64) (by rfl) (ab_add (ab 0) (a := 1108) (b := 16) (c := 1124) rfl).symm)
  iFrame [hu1108 hu1124]; iIntros [hu1108 hu1124]
  wp_steps
  td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_79
  iDestruct (hS79) with [hSave79] as [[[[[[[[[[[[[hrcs hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292a] hu692a] hu1060a] hu1156] hu1252] hk24]
  iDestruct (ptsTo_of_w128 hnp_t) with [hu56] as hu56
  iDestruct (ptsTo_of_w128 hnp_d) with [hu72] as hu72
  iDestruct (ptsTo_of_w128 hns_t) with [hu88] as hu88
  iDestruct (ptsTo_of_w128 hns_d) with [hu104] as hu104
  iDestruct (ptsTo_of_w128 hs1l) with [hu120] as hu120
  iDestruct (ptsTo_of_w128 hs0l) with [hu140] as hu140
  iDestruct (ptsTo_of_w128 hr0l) with [hu660] as hu660
  iDestruct (ptsTo_of_w128 hr1l) with [hu676] as hu676
  iMod (u_reclaim4 _ _) with [hmt] as hu0_4
  iMod (ptsTo_reclaim_len 16 hnp_t) with [hnp0] as r996
  iMod (ptsTo_reclaim_len 16 hnp_d) with [hnp1] as r1012
  iMod (ptsTo_reclaim_len 16 hns_t) with [hns0] as r1028
  iMod (ptsTo_reclaim_len 16 hns_d) with [hns1] as r1044
  iMod (u_reclaim16 _ _) with [hu1076] as r1076
  iMod (u_reclaim16 _ _) with [hu1092] as r1092
  iMod (u_reclaim16 _ _) with [hu1108] as r1108
  iMod (u_reclaim16 _ _) with [hu1124] as r1124
  iMod (u_reclaim16 _ _) with [hu1140] as r1140
  iMod (ptsTo_reclaim_len 16 hr0l) with [hrck0] as r1188
  iMod (ptsTo_reclaim_len 16 hr1l) with [hrck1] as r1204
  iMod (ptsTo_reclaim_len 16 hs0l) with [hsck0] as r1220
  iMod (ptsTo_reclaim_len 16 hs1l) with [hsck1] as r1236
  iDestruct (u_merge_ab (k := 320) rfl rfl) with [hu692a r996] as hm1
  iDestruct (u_merge_ab (k := 336) rfl rfl) with [hm1 r1012] as hm2
  iDestruct (u_merge_ab (k := 352) rfl rfl) with [hm2 r1028] as hm3
  iDestruct (u_merge_ab (k := 368) rfl rfl) with [hm3 r1044] as hm4
  iDestruct (u_merge_ab (k := 384) rfl rfl) with [hm4 hu1060a] as hm5
  iDestruct (u_merge_ab (k := 400) rfl rfl) with [hm5 r1076] as hm6
  iDestruct (u_merge_ab (k := 416) rfl rfl) with [hm6 r1092] as hm7
  iDestruct (u_merge_ab (k := 432) rfl rfl) with [hm7 r1108] as hm8
  iDestruct (u_merge_ab (k := 448) rfl rfl) with [hm8 r1124] as hm9
  iDestruct (u_merge_ab (k := 464) rfl rfl) with [hm9 r1140] as hm10
  iDestruct (u_merge_ab (k := 496) rfl rfl) with [hm10 hu1156] as hm11
  iDestruct (u_merge_ab (k := 512) rfl rfl) with [hm11 r1188] as hm12
  iDestruct (u_merge_ab (k := 528) rfl rfl) with [hm12 r1204] as hm13
  iDestruct (u_merge_ab (k := 544) rfl rfl) with [hm13 r1220] as hm14
  iDestruct (u_merge_ab (k := 560) rfl rfl) with [hm14 r1236] as hm15
  iDestruct (u_merge_ab (k := 688) rfl rfl) with [hm15 hu1252] as hu692_688
  iMaterialize hu200 as ⟨%pad4, %hpad4, hpad4p⟩
  have hpack_tr :
      (((((((((((((VecProtoChainOwn m.Block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
        ptsTo (ab 0 + 52#64) .full (leBytes32 1#32)) ∗
        ptsTo (ab 0 + 56#64) .full (npb.take 16)) ∗ ptsTo (ab 0 + 72#64) .full (npb.drop 16)) ∗
        ptsTo (ab 0 + 88#64) .full (nsb.take 16)) ∗ ptsTo (ab 0 + 104#64) .full (nsb.drop 16)) ∗
        ptsTo (ab 0 + 120#64) .full (sckb.take 16)) ∗
        ptsTo (ab 0 + 136#64) .full (leBytes32 (word32OfBytesLE ((sckb.drop 16).take 4) 0))) ∗
        ptsTo (ab 0 + 140#64) .full (sckb.drop 20 ++ leBytes32 sendCk.index)) ∗
        ptsTo (ab 0 + 156#64) .full rk2Bs) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
        ptsTo (ab 0 + 196#64) .full (leBytes32 prevCtr)) ∗ ptsTo (ab 0 + 200#64) .full pad4) ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full
        { tr with ratchet :=
          { tr.ratchet with
            rootKey := bytesToKey32 rk2Bs
            senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
            receiverChains := newRcs
            previousCounter := prevCtr } } := by
    iStart as [[[[[[[[[[[[[hrcs h52] h56] h72] h88] h104] h120] h136] h140] hrk2] hmfj] hpc] hpad] [hpqr [hlik hrik]]]
    dsimp only [TripleRatchetOwn, RatchetStateOwn, OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU32]
    rw [keyToBytes32_bytesToKey32 hrk2,
        ab_add (ab 0) (a := 28) (b := 24) (c := 52) rfl, ab_add (ab 0) (a := 52) (b := 4) (c := 56) rfl,
        ab_add (ab 0) (a := 56) (b := 32) (c := 88) rfl, ab_add (ab 0) (a := 52) (b := 68) (c := 120) rfl,
        ab_add (ab 0) (a := 28) (b := 128) (c := 156) rfl, ab_add (ab 0) (a := 28) (b := 160) (c := 188) rfl,
        ab_add (ab 0) (a := 28) (b := 168) (c := 196) rfl, ab_add (ab 0) (a := 28) (b := 172) (c := 200) rfl,
        ab_add (ab 0) (a := 28) (b := 176) (c := 204) rfl, ab_add (ab 0) (a := 28) (b := 200) (c := 228) rfl,
        ab_add (ab 0) (a := 28) (b := 232) (c := 260) rfl]
    iCombine h56 h72 as hpkAll
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hnp_t]; bv_omega) (by omega), List.take_append_drop])) with [hpkAll] as hpkAll
    iCombine h88 h104 as hskAll
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hns_t]; bv_omega) (by omega), List.take_append_drop])) with [hskAll] as hskAll
    iCombine h120 h136 h140 as hckIn
    iDestruct (Entails.of_eq (by
      rw [← ab_add (ab 0) (a := 120) (b := 16) (c := 136) rfl, ← ab_add (ab 0) (a := 120) (b := 20) (c := 140) rfl])) with [hckIn] as hckIn
    iDestruct (pack_ck36_at (ab 0 + 120#64) sendCk (ab0_off_bound hab (off := 120) (len := 36) (by omega))) with [hckIn] as hckAll
    iSplit; · exact ab0_off_bound hab (off := 28) (len := 264) (by omega)
    iSplitR [hpqr hlik hrik]
    · iExists pad4
      iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 176) (by omega), hpad4⟩
      iSplitL [hrcs]; · iExact hrcs
      iSplitR [hrk2 hmfj hpc hpad]
      · iSplit; · exact ab0_off_bound hab (off := 52) (len := 104) (by omega)
        iSplitL [h52]; · iExact h52
        iSplitR [hckAll]
        · iSplit; · exact ab0_off_bound hab (off := 56) (len := 64) (by omega)
          iSplitL [hpkAll]
          · iSplit; · exact ab0_off_bound hab (off := 56) (len := 32) (by omega)
            iExact hpkAll
          · iSplit; · exact ab0_off_bound hab (off := 88) (len := 32) (by omega)
            iExact hskAll
        · iExact hckAll
      · iFrame
    · iFrame
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (npb.take 16)) (show BitVec.ofNat 64 (28 + 28) = 56#64 from rfl))) with [hu56] as hu56
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (npb.drop 16)) (show BitVec.ofNat 64 (28 + 44) = 72#64 from rfl))) with [hu72] as hu72
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (nsb.take 16)) (show BitVec.ofNat 64 (28 + 60) = 88#64 from rfl))) with [hu88] as hu88
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (nsb.drop 16)) (show BitVec.ofNat 64 (28 + 76) = 104#64 from rfl))) with [hu104] as hu104
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (sckb.take 16)) (show BitVec.ofNat 64 (28 + 92) = 120#64 from rfl))) with [hu120] as hu120
  dsimp only [ptsToU32]
  iCombine hrcs hu52a hu56 hu72 hu88 hu104 hu120 hu136 hu140 hrk2p hmfj hpc hpad4p as htrLeft
  iCombine hlik hrik as hlr; iCombine hpqr hlr as htrRight
  iCombine htrLeft htrRight as htrAll
  iDestruct (hpack_tr) with [htrAll] as htrOut
  iApply hk24
  iFrame

private theorem td_blk77_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (sendCkMid4 : BitVec 32) (recvCkMid4 smPtr sretPtr statePtr : BitVec 64)
    (rcCap : Nat) (rcBuf : BitVec 64) (pa sa : Nat)
    (hcap63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (_hbnz : rcBuf ≠ 0#64) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (ch0 : ProtoChainData) (rest : List ProtoChainData)
    (hge5 : 5 ≤ rest.length) (hle : (ch0 :: rest).length ≤ rcCap) :
    (ctx ∗ ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 (ch0 :: rest).length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full (ch0 :: rest) ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (ch0 :: rest).length)) (104 * (rcCap - (ch0 :: rest).length)) ∗
      ptsToUninit (ab 0 + 372#64) 104 ∗ ptsToUninit (ab 0 + 1252#64) 96 ∗
      m.Heap pa sa ∗
      ((ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 rest.length) ∗
        ProtoChainSliceOwn m.Block rcBuf .full rest ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rest.length)) (104 * (rcCap - rest.length)) ∗
        ptsToUninit (ab 0 + 372#64) 104 ∗ ptsToUninit (ab 0 + 1252#64) 96 ∗
        m.Heap pa sa) -∗
       if 5 < rest.length then
         VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 77
           [.i64 (BitVec.ofNat 64 rest.length), .i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost
       else
         VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 79
           [.i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 77
      [.i64 (BitVec.ofNat 64 (ch0 :: rest).length), .i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hbuf [hlen [hsl [hun [hu372 [hu1252 [hheap hk]]]]]]]]
  have hlen_cons : (ch0 :: rest).length = rest.length + 1 := rfl
  iDestruct (hide_hyp) with [hk] as ⟨%K77, [%hK77 hk]⟩
  dsimp only [ProtoChainSliceOwn]
  iDestruct hsl as [hch0 hrestSl]
  iDestruct (protoChainOwn_word0_and_tail96 m.Block ch0 rcBuf (ab 0 + 372#64)
    (ab0_off_bound hab (off := 372) (len := 104) (by omega))) with [hch0] as
    ⟨%w0, %tail96, [%hp0 [hw0 [ht96 hwand0]]]⟩
  rcases hp0 with ⟨ht96, hw0_ne⟩
  iDestruct (ireloc_protoChainSlice m.Block rest (by omega) (rcBuf + 104#64)) with [hrestSl] as
    ⟨%restBs, %B_rest, [%hrestP [hrestP_bs hB_rest]]⟩
  rcases hrestP with ⟨hrestBs, hpack_rest⟩
  have hsp96 : ∀ p : BitVec 64, ptsTo p .full tail96 =
      (ptsTo p .full (tail96.take 16) ∗
        ptsTo (p + 16#64) .full ((tail96.drop 16).take 16) ∗
        ptsTo (p + 32#64) .full ((tail96.drop 32).take 16) ∗
        ptsTo (p + 48#64) .full ((tail96.drop 48).take 16) ∗
        ptsTo (p + 64#64) .full ((tail96.drop 64).take 16) ∗
        ptsTo (p + 80#64) .full (tail96.drop 80)) := by
    intro p
    rw [ptsTo_split2 (bs := tail96) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := tail96.drop 16) (n := 16) (by simp [ht96]) (by simp [ht96]),
        ptsTo_split2 (bs := (tail96.drop 16).drop 16) (n := 16) (by simp [ht96]) (by simp [ht96]),
        ptsTo_split2 (bs := ((tail96.drop 16).drop 16).drop 16) (n := 16) (by simp [ht96]) (by simp [ht96]),
        ptsTo_split2 (bs := (((tail96.drop 16).drop 16).drop 16).drop 16) (n := 16) (by simp [ht96]) (by simp [ht96])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have ht0l : (tail96.take 16).length = 16 := by simp [ht96]
  have ht1l : ((tail96.drop 16).take 16).length = 16 := by simp [ht96]
  have ht2l : ((tail96.drop 32).take 16).length = 16 := by simp [ht96]
  have ht3l : ((tail96.drop 48).take 16).length = 16 := by simp [ht96]
  have ht4l : ((tail96.drop 64).take 16).length = 16 := by simp [ht96]
  have ht5l : (tail96.drop 80).length = 16 := by simp [ht96]
  iDestruct (Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp96 (rcBuf + 8#64))) with [ht96] as
    [hs0 [hs1 [hs2 [hs3 [hs4 hs5]]]]]
  iDestruct (u_split_ab (p := ab 0) (off := 1252) (k := 96) (m := 16) (n := 80) (off2 := 1268) rfl rfl) with [hu1252] as [hu1252a hr1268]
  iDestruct (u_split_ab (p := ab 0) (off := 1268) (k := 80) (m := 16) (n := 64) (off2 := 1284) rfl rfl) with [hr1268] as [hu1268 hr1284]
  iDestruct (u_split_ab (p := ab 0) (off := 1284) (k := 64) (m := 16) (n := 48) (off2 := 1300) rfl rfl) with [hr1284] as [hu1284 hr1300]
  iDestruct (u_split_ab (p := ab 0) (off := 1300) (k := 48) (m := 16) (n := 32) (off2 := 1316) rfl rfl) with [hr1300] as [hu1300 hr1316]
  iDestruct (u_split_ab (p := ab 0) (off := 1316) (k := 32) (m := 16) (n := 16) (off2 := 1332) rfl rfl) with [hr1316] as [hu1316 hu1332]
  iCombine hlen hun hu372 hheap hwand0 hrestP_bs hB_rest hk as hSave77
  iDestruct (hide_hyp) with [hSave77] as ⟨%S77, [%hS77 hSave77]⟩
  dsimp only [ptsToU64]
  wp_steps
  iDestruct (hS77) with [hSave77] as [[[[[[[hlen hun] hu372] hheap] hwand0] hrestP_bs] hB_rest] hk]
  iDestruct (ptsTo_of_w128 ht0l) with [hu1252a] as hu1252a
  iDestruct (ptsTo_of_w128 ht1l) with [hu1268] as hu1268
  iDestruct (ptsTo_of_w128 ht2l) with [hu1284] as hu1284
  iDestruct (ptsTo_of_w128 ht3l) with [hu1300] as hu1300
  iDestruct (ptsTo_of_w128 ht4l) with [hu1316] as hu1316
  iDestruct (ptsTo_of_w128 ht5l) with [hu1332] as hu1332
  have hjoin_buf : ((((((ptsTo rcBuf .full (leBytes64 w0) ∗
      ptsTo (rcBuf + 8#64) .full (tail96.take 16)) ∗
      ptsTo (rcBuf + 24#64) .full ((tail96.drop 16).take 16)) ∗
      ptsTo (rcBuf + 40#64) .full ((tail96.drop 32).take 16)) ∗
      ptsTo (rcBuf + 56#64) .full ((tail96.drop 48).take 16)) ∗
      ptsTo (rcBuf + 72#64) .full ((tail96.drop 64).take 16)) ∗
      ptsTo (rcBuf + 88#64) .full (tail96.drop 80) ∗
      ptsTo (rcBuf + 104#64) .full restBs) ⊢
      ptsTo rcBuf .full ((leBytes64 w0 ++ tail96) ++ restBs) := by
    iStart as [[[[[[hw hs0] hs1] hs2] hs3] hs4] [hs5 hrb]]
    iCombine hs0 hs1 hs2 hs3 hs4 hs5 as htAll
    iDestruct (Entails.of_eq (by
      have := (hsp96 (rcBuf + 8#64)).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at this ⊢; exact this)) with [htAll] as htAll
    iCombine hw htAll hrb as hAll
    iDestruct (Entails.of_eq (by
      rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, ht96]),
          ptsTo_join_step (by simp [leBytes64, ht96]) (by simp [leBytes64, ht96, hrestBs]; omega)])) with [hAll] as hAll
    iExact hAll
  iCombine hs5 hrestP_bs as h5r
  iCombine hw0 hs0 hs1 hs2 hs3 hs4 h5r as hbufIn
  iDestruct (hjoin_buf) with [hbufIn] as hbufBs
  have hmadd_len : (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat =
      restBs.length := by
    have hbv : 0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32 =
        BitVec.ofNat 64 (104 * rest.length) := by
      rw [show (ch0 :: rest).length = rest.length + 1 from rfl,
          show BitVec.zeroExtend 64 104#32 = 104#64 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, ofNat64_toNat (by omega), ofNat64_toNat (by omega)]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    rw [hbv, ofNat64_toNat (by omega), hrestBs]
  iCombine hbuf hlen hun hu372 hu1252a hu1268 hu1284 hu1300 hu1316 hu1332 hheap hwand0 hB_rest hk as hFrmMM
  iDestruct (hide_hyp) with [hFrmMM] as ⟨%FMM, [%hFMM hFrmMM]⟩
  iDestruct (E.memmoveFn rcBuf ((leBytes64 w0 ++ tail96) ++ restBs) 0 104) with [#hctx] as #hmmFn
  td_call 25, 3, 1, (memmoveInBufSpec rcBuf ((leBytes64 w0 ++ tail96) ++ restBs) 0 104)
  iSplitL [hbufBs]
  · td_call_dsimp memmoveInBufSpec
    iSplit
    · change rcBuf = rcBuf + 0#64 ∧ rcBuf + 104#64 = rcBuf + 104#64 ∧
        0 + (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat ≤
          ((leBytes64 w0 ++ tail96) ++ restBs).length ∧
        104 + (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat ≤
          ((leBytes64 w0 ++ tail96) ++ restBs).length ∧
        (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat < 2 ^ 63 ∧
        rcBuf.toNat + ((leBytes64 w0 ++ tail96) ++ restBs).length ≤ 2 ^ 64
      exact ⟨by bv_omega, rfl, by rw [hmadd_len]; simp [leBytes64, ht96, hrestBs]; omega,
        by rw [hmadd_len]; simp [leBytes64, ht96, hrestBs]; omega, by rw [hmadd_len]; omega,
        by simp [leBytes64, ht96, hrestBs]; omega⟩
    · iExact hbufBs
  · iClear hmmFn; td_call_dsimp memmoveInBufSpec
    iIntros %_mmRet [hbufPost %_hretEq]
    iDestruct (hFMM) with [hFrmMM] as [[[[[[[[[[[[[hbuf hlen] hun] hu372] hu1252a] hu1268] hu1284] hu1300] hu1316] hu1332] hheap] hwand0] hB_rest] hk]
    have hshift : AtomSep.Pure.writeSlice ((leBytes64 w0 ++ tail96) ++ restBs) 0
        (AtomSep.Pure.readSlice ((leBytes64 w0 ++ tail96) ++ restBs) 104
          (0xffffffffffffff98#64 + BitVec.ofNat 64 (ch0 :: rest).length * BitVec.zeroExtend 64 104#32).toNat) =
        restBs ++ ((leBytes64 w0 ++ tail96) ++ restBs).drop restBs.length := by
      have h := writeSlice_shift_left (leBytes64 w0 ++ tail96) restBs
      rw [show (leBytes64 w0 ++ tail96).length = 104 by simp [leBytes64, ht96]] at h
      rw [hmadd_len]; exact h
    iDestruct (Entails.of_eq (congrArg (ptsTo rcBuf .full) hshift)) with [hbufPost] as hbufPost
    iDestruct (Entails.of_eq (by
      rw [ptsTo_append (addr := rcBuf) (by simp [leBytes64, ht96, hrestBs]; omega), hrestBs])) with [hbufPost] as [hrestOut htailOut]
    iCombine hrestOut hB_rest as hrestIn
    iDestruct (hpack_rest rcBuf (by omega)) with [hrestIn] as hrestSl
    have htail104 : (((leBytes64 w0 ++ tail96) ++ restBs).drop (104 * rest.length)).length = 104 := by
      simp [leBytes64, ht96, hrestBs]; omega
    iMod (ptsTo_reclaim_len 104 htail104) with [htailOut] as htailUn
    have hm_un : (ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rest.length)) 104 ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (ch0 :: rest).length)) (104 * (rcCap - (ch0 :: rest).length))) ⊢
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rest.length)) (104 * (rcCap - rest.length)) := by
      have ha : rcBuf + BitVec.ofNat 64 (104 * (ch0 :: rest).length) =
          (rcBuf + BitVec.ofNat 64 (104 * rest.length)) + BitVec.ofNat 64 104 := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by omega),
            ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)]; simp; omega
      exact u_merge (by simp at hle ⊢; omega) ha
    iCombine htailUn hun as hunIn
    iDestruct (hm_un) with [hunIn] as hunNew
    iCombine hbuf hrestSl hunNew hu372 hu1252a hu1268 hu1284 hu1300 hu1316 hu1332 hheap hwand0 hk as hS77b
    iDestruct (hide_hyp) with [hS77b] as ⟨%S77b, [%hS77b hS77b]⟩
    dsimp only [ptsToU64]
    wp_steps; wp_branch heq
    · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at heq
      exact hw0_ne (by bv_omega)
    · iDestruct (hS77b) with [hS77b] as [[[[[[[[[[[[hbuf hrestSl] hunNew] hu372] hu1252a] hu1268] hu1284] hu1300] hu1316] hu1332] hheap] hwand0] hk]
      iDestruct (u_split_ab (p := ab 0) (off := 372) (k := 104) (m := 8) (n := 96) (off2 := 380) rfl rfl) with [hu372] as [hu372a hr380]
      iDestruct (u_split_ab (p := ab 0) (off := 380) (k := 96) (m := 16) (n := 80) (off2 := 396) rfl rfl) with [hr380] as [hu380 hr396]
      iDestruct (u_split_ab (p := ab 0) (off := 396) (k := 80) (m := 16) (n := 64) (off2 := 412) rfl rfl) with [hr396] as [hu396 hr412]
      iDestruct (u_split_ab (p := ab 0) (off := 412) (k := 64) (m := 16) (n := 48) (off2 := 428) rfl rfl) with [hr412] as [hu412 hr428]
      iDestruct (u_split_ab (p := ab 0) (off := 428) (k := 48) (m := 16) (n := 32) (off2 := 444) rfl rfl) with [hr428] as [hu428 hr444]
      iDestruct (u_split_ab (p := ab 0) (off := 444) (k := 32) (m := 16) (n := 16) (off2 := 460) rfl rfl) with [hr444] as [hu444 hu460]
      iCombine hbuf hlen hrestSl hunNew hheap hwand0 hk as hS78
      iDestruct (hide_hyp) with [hS78] as ⟨%S78, [%hS78 hS78]⟩
      wp_steps
      iApply (td_loadPairQ .full (ab 0 + 1284#64) (ab 0 + 1300#64) (by rfl) (ab_add (ab 0) (a := 1284) (b := 16) (c := 1300) rfl).symm ht2l ht3l)
      iFrame [hu1284 hu1300]; iIntros [hu1284 hu1300]
      wp_steps
      iApply (td_loadPairQ .full (ab 0 + 1316#64) (ab 0 + 1332#64) (by rfl) (ab_add (ab 0) (a := 1316) (b := 16) (c := 1332) rfl).symm ht4l ht5l)
      iFrame [hu1316 hu1332]; iIntros [hu1316 hu1332]
      wp_steps
      iApply (td_loadPairQ .full (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm ht0l ht1l)
      iFrame [hu1252a hu1268]; iIntros [hu1252a hu1268]
      wp_steps
      iDestruct (hS78) with [hS78] as [[[[[[hbuf hlen] hrestSl] hunNew] hheap] hwand0] hk]
      iDestruct (ptsTo_of_w128 ht0l) with [hu380] as hu380
      iDestruct (ptsTo_of_w128 ht1l) with [hu396] as hu396
      iDestruct (ptsTo_of_w128 ht2l) with [hu412] as hu412
      iDestruct (ptsTo_of_w128 ht3l) with [hu428] as hu428
      iDestruct (ptsTo_of_w128 ht4l) with [hu444] as hu444
      iDestruct (ptsTo_of_w128 ht5l) with [hu460] as hu460
      iCombine hu380 hu396 hu412 hu428 hu444 hu460 as htDst
      iDestruct (Entails.of_eq (by
        have := (hsp96 (ab 0 + 380#64)).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at this ⊢; exact this)) with [htDst] as htDst
      iCombine hu372a htDst as hch0In
      iDestruct (Entails.of_eq (congrArg (fun p => (ptsTo (ab 0 + 372#64) .full (leBytes64 w0) ∗ ptsTo p .full tail96) -∗
          ProtoChainOwn m.Block (ab 0 + 372#64) .full ch0) (ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl))) with [hwand0] as hwand0
      iApplyWand hwand0 hch0In as hch0At372
      iMod (ptsTo_reclaim_len 16 ht0l) with [hu1252a] as r1252
      iMod (ptsTo_reclaim_len 16 ht1l) with [hu1268] as r1268
      iMod (ptsTo_reclaim_len 16 ht2l) with [hu1284] as r1284
      iMod (ptsTo_reclaim_len 16 ht3l) with [hu1300] as r1300
      iMod (ptsTo_reclaim_len 16 ht4l) with [hu1316] as r1316
      iMod (ptsTo_reclaim_len 16 ht5l) with [hu1332] as r1332
      iDestruct (u_merge_ab (k := 32) rfl rfl) with [r1252 r1268] as hm1
      iDestruct (u_merge_ab (k := 48) rfl rfl) with [hm1 r1284] as hm2
      iDestruct (u_merge_ab (k := 64) rfl rfl) with [hm2 r1300] as hm3
      iDestruct (u_merge_ab (k := 80) rfl rfl) with [hm3 r1316] as hm4
      iDestruct (u_merge_ab (k := 96) rfl rfl) with [hm4 r1332] as hu1252_96
      iCombine hbuf hlen hrestSl hunNew hu1252_96 hk as hFrmDr
      iDestruct (E.dropChainFn (ab 0 + 372#64) ch0 pa sa) with [#hctx] as #hdrFn
      td_call 27, 1, 0, (dropGlueChainSpec m.Heap m.Block (ab 0 + 372#64) ch0 pa sa m.freeStackNeed)
      iSplitL [hch0At372 hheap]
      · td_call_dsimp dropGlueChainSpec
        iSplit; · exact rfl
        iFrame
      · iClear hdrFn; td_call_dsimp dropGlueChainSpec
        iIntros [hu372_104 hheap]
        iDestruct hFrmDr as [[[[[hbuf hlen] hrestSl] hunNew] hu1252_96] hk]
        have hlen_eq : BitVec.ofNat 64 (ch0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
          apply BitVec.eq_of_toNat_eq; simp [List.length_cons] at hle ⊢; omega
        iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 44#64) .full (leBytes64 w)) hlen_eq)) with [hlen] as hlen
        wp_steps; wp_branch hhi
        · have hgt5 : 5 < rest.length := by
            rw [AtomSep.conditionHolds_HI_subPState, decide_eq_true_eq, BitVec.lt_def,
                ofNat64_toNat (by omega)] at hhi
            simp only [BitVec.toNat_ofNat, Nat.reducePow] at hhi; omega
          iDestruct (hK77) with [hk] as hk
          simp only [hgt5, ↓reduceIte]
          iApply hk; dsimp only [ptsToU64]; iFrame
        · have hle5 : ¬(5 < rest.length) := by
            rw [AtomSep.conditionHolds_HI_subPState, decide_eq_false_iff_not, BitVec.lt_def,
                ofNat64_toNat (by omega)] at hhi
            simp only [BitVec.toNat_ofNat, Nat.reducePow] at hhi; omega
          iDestruct (hK77) with [hk] as hk
          simp only [hle5, ↓reduceIte]
          iApply hk; dsimp only [ptsToU64]; iFrame

private theorem td_blk77_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (sendCkMid4 : BitVec 32) (recvCkMid4 smPtr sretPtr statePtr : BitVec 64)
    (rcCap : Nat) (rcBuf : BitVec 64) (pa sa : Nat)
    (hcap63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64)
    (k : Nat) :
    ∀ (chs : List ProtoChainData),
      chs.length = k + 6 → chs.length ≤ rcCap →
      (ctx ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 chs.length) ∗
        ProtoChainSliceOwn m.Block rcBuf .full chs ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
        m.Block rcBuf (104 * rcCap) ∗
        ptsToUninit (ab 0 + 372#64) 104 ∗ ptsToUninit (ab 0 + 1252#64) 96 ∗
        m.Heap pa sa ∗
        ((VecProtoChainOwn m.Block (ab 0 + 28#64) .full (chs.drop (chs.length - 5)) ∗
          ptsToUninit (ab 0 + 372#64) 104 ∗ ptsToUninit (ab 0 + 1252#64) 96 ∗
          m.Heap pa sa) -∗
         VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 79
           [.i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 77
        [.i64 (BitVec.ofNat 64 chs.length), .i32 sendCkMid4, .i64 recvCkMid4, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  induction k with
  | zero =>
    intro chs hlen hle
    rcases chs with _ | ⟨ch0, rest⟩; · simp at hlen
    have hrest : rest.length = 5 := by simp at hlen; omega
    iStart as [#hctx [hcap [hbuf [hl [hsl [hun [hblk [hu372 [hu1252 [hheap hk79]]]]]]]]]]
    iApply (td_blk77_step E ab retPost tailPost hab sendCkMid4 recvCkMid4 smPtr sretPtr statePtr
      rcCap rcBuf pa sa hcap63 h104 hbnz hbbnd ch0 rest (by omega) hle)
    iFrame
    iIntros [hbuf [hl [hsl [hun [hu372 [hu1252 hheap]]]]]]
    simp only [show ¬(5 < rest.length) by omega, ↓reduceIte]
    iApply hk79
    iSplitR [hu372 hu1252 hheap]
    · rw [show (ch0 :: rest).drop ((ch0 :: rest).length - 5) = rest by simp [hlen]]
      dsimp only [VecProtoChainOwn]
      iExists rcCap, rcBuf
      iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 24) (by omega), by omega, hcap63, h104, hbnz, hbal, hbbnd⟩
      have hcnz : rcCap ≠ 0 := by omega
      simp only [hcnz, ↓reduceIte, ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl,
        ab_add (ab 0) (a := 28) (b := 16) (c := 44) rfl]
      iFrame
    · iFrame
  | succ k' ih =>
    intro chs hlen hle
    rcases chs with _ | ⟨ch0, rest⟩; · simp at hlen
    have hrest : rest.length = k' + 6 := by simp at hlen; omega
    iStart as [#hctx [hcap [hbuf [hl [hsl [hun [hblk [hu372 [hu1252 [hheap hk79]]]]]]]]]]
    iApply (td_blk77_step E ab retPost tailPost hab sendCkMid4 recvCkMid4 smPtr sretPtr statePtr
      rcCap rcBuf pa sa hcap63 h104 hbnz hbbnd ch0 rest (by omega) hle)
    iFrame
    iIntros [hbuf [hl [hsl [hun [hu372 [hu1252 hheap]]]]]]
    simp only [show 5 < rest.length by omega, ↓reduceIte]
    have hdrop_eq : rest.drop (rest.length - 5) = (ch0 :: rest).drop ((ch0 :: rest).length - 5) := by
      simp [List.length_cons, hrest]
    iApply (ih rest hrest (by simp at hle; omega))
    rw [hdrop_eq]; iFrame

private theorem td_blk73_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr newBuf serPtr rcBuf : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage)
    (newPub : PublicKey) (newPriv : PrivateKey) (rk2 : List (BitVec 8))
    (sendCk recvCk : ChainKey) (prevCtr : BitVec 32)
    (rcCap pa4 sa4 : Nat)
    (hrk2 : rk2.length = 32) (hserNz : serPtr ≠ 0#64) (hnb_nz : newBuf ≠ 0#64)
    (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64)
    (hlt_cap : tr.ratchet.receiverChains.length < rcCap)
    (hc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63)
    (hbnz : rcBuf ≠ 0#64) (hbal : rcBuf.toNat % 8 = 0) (hbbnd : rcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let rs' : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2
        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
        receiverChains := appendedRcs.drop (appendedRcs.length - 5)
        previousCounter := prevCtr }
    (ctx ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (ab 0 + 36#64) .full rcBuf ∗
      ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 oldChs.length) ∗
      ProtoChainSliceOwn m.Block rcBuf .full oldChs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) ∗
      m.Block rcBuf (104 * rcCap) ∗
      OptProtoChainKeyOwn m.Block (ab 0 + 372#64) .full (some (.ofChainKey recvCk)) ∗
      ptsTo newBuf .full sm.senderRatchetKey.serialize ∗ m.Block newBuf 33 ∗
      ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33 ∗
      ptsToU32 (ab 0) .full msgType32 ∗
      ptsToUninit (ab 0 + 52#64) 104 ∗ ptsTo (ab 0 + 156#64) .full rk2 ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 404#64) 592 ∗
      ptsTo (ab 0 + 996#64) .full newPub.bytes.toList ∗
      ptsTo (ab 0 + 1028#64) .full newPriv.bytes.toList ∗
      ptsToUninit (ab 0 + 1060#64) 128 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsTo (ab 0 + 1220#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ∗
      ptsTo (ab 0 + 1236#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1252#64) 128 ∗ m.Heap pa4 sa4 ∗
      ((ptsToUninit (ab 0) 4 ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 688 ∗ m.Heap pa4 sa4) -∗
       VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
         [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
          .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 73
      [.i64 (BitVec.ofNat 64 oldChs.length), .i64 newBuf, .i64 33#64, .i64 serPtr,
       .i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro oldChs newRc appendedRcs rs'
  iStart as [#hctx [hcap [hbuf [hlen [hsl [hun [hblk [hckPb [hnbBs [hnbBlk [hserBs [hserBlk [hmt [hu52 [hrk2p [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hu404 [hnp [hns [hu1060 [hrck0 [hrck1 [hsck0 [hsck1 [hu1252 [hheap hk24]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
  have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
  let elemPtr := rcBuf + BitVec.ofNat 64 (104 * oldChs.length)
  have hmadd_eq : rcBuf + BitVec.ofNat 64 oldChs.length * BitVec.zeroExtend 64 104#32 = elemPtr := by
    dsimp only [elemPtr]; congr 1; exact mul_104_bv (n := oldChs.length) (by omega)
  have hmadd_eq' : rcBuf + BitVec.ofNat 64 oldChs.length * 104#64 = elemPtr := hmadd_eq
  have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    have h1 : 104 * oldChs.length < 2 ^ 64 := by omega
    have h2 : elemPtr.toNat = rcBuf.toNat + 104 * oldChs.length := by
      dsimp only [elemPtr]; rw [BitVec.toNat_add, ofNat64_toNat h1, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsplit_un : ptsToUninit elemPtr (104 * (rcCap - oldChs.length)) =
      (ptsToUninit elemPtr 16 ∗ ptsToUninit (elemPtr + 16#64) 16 ∗
        ptsToUninit (elemPtr + 32#64) 16 ∗ ptsToUninit (elemPtr + 48#64) 16 ∗
        ptsToUninit (elemPtr + 64#64) 8 ∗ ptsToUninit (elemPtr + 72#64) 16 ∗
        ptsToUninit (elemPtr + 88#64) 16 ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (oldChs.length + 1))) (104 * (rcCap - (oldChs.length + 1)))) := by
    have hrem : 104 * (rcCap - oldChs.length) = 104 + 104 * (rcCap - (oldChs.length + 1)) := by omega
    have ha104 : elemPtr + BitVec.ofNat 64 104 = rcBuf + BitVec.ofNat 64 (104 * (oldChs.length + 1)) := by
      dsimp only [elemPtr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by decide),
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hrem, ptsToUninit_add (by omega), ha104]
    rw [show (104 : Nat) = 16 + (16 + (16 + (16 + (8 + (16 + 16))))) by decide]
    repeat rw [ptsToUninit_add (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  iDestruct (Entails.of_eq hsplit_un) with [hun] as [he0 [he16 [he32 [he48 [he64 [he72 [he88 hunRem]]]]]]]
  iDestruct (reloc_optChainKey m.Block .full (some (.ofChainKey recvCk)) (ab 0 + 372#64) (elemPtr + 72#64) (by bv_omega)) with [hckPb] as
    ⟨%ckBs, [%hckBs [hckBsP hwandCk]]⟩
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := ckBs) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl])) with [hckBsP] as [hck0 hck1]
  have hck0l : (ckBs.take 16).length = 16 := by simp [hckBs]
  have hck1l : (ckBs.drop 16).length = 16 := by simp [hckBs]
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 64#64) 8) hmadd_eq.symm)) with [he64] as he64
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 72#64) 16) hmadd_eq.symm)) with [he72] as he72
  iDestruct (Entails.of_eq (congrArg (fun p => ptsToUninit (p + 88#64) 16) hmadd_eq.symm)) with [he88] as he88
  iCombine hcap hsl hunRem hblk hwandCk hnbBs hnbBlk hserBs hserBlk hmt hu52 hrk2p hmfj hpc hu200 hpqr hlik hrik hu292 hu404 hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252 hheap hk24 as hSave73
  iDestruct (hide_hyp) with [hSave73] as ⟨%S73, [%hS73 hSave73]⟩
  dsimp only [ptsToU64]
  wp_steps
  iApply (td_storePair64_uninit elemPtr (elemPtr + 8#64) hmadd_eq.symm rfl)
  iFrame [he0]; iIntros [he0a he0b]
  wp_steps
  iApply (td_storePair64_uninit (elemPtr + 32#64) (elemPtr + 40#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hmadd_eq']) (by bv_omega))
  iFrame [he32]; iIntros [he32a he32b]
  wp_steps
  iApply (td_storePair64_uninit (elemPtr + 16#64) (elemPtr + 24#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hmadd_eq']) (by bv_omega))
  iFrame [he16]; iIntros [he16a he16b]
  wp_steps
  iApply (td_storePair64_uninit (elemPtr + 48#64) (elemPtr + 56#64) (by dsimp [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hmadd_eq']) (by bv_omega))
  iFrame [he48]; iIntros [he48a he48b]
  wp_steps
  wp_branch hz33
  · exfalso; revert hz33; decide
  · iDestruct (hS73) with [hSave73] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[hcap hsl] hunRem] hblk] hwandCk] hnbBs] hnbBlk] hserBs] hserBlk] hmt] hu52] hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404] hnp] hns] hu1060] hrck0] hrck1] hsck0] hsck1] hu1252] hheap] hk24]
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 64#64) .full (leBytes64 0#64)) hmadd_eq)) with [he64] as he64
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 72#64) .full _) hmadd_eq)) with [he72] as he72
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (p + 88#64) .full _) hmadd_eq)) with [he88] as he88
    iDestruct (ptsTo_of_w128 hck0l) with [he72] as he72
    iDestruct (ptsTo_of_w128 hck1l) with [he88] as he88
    iCombine he72 he88 as he72All
    iDestruct (Entails.of_eq (by
      rw [ptsTo_join_step (by rw [hck0l]; bv_omega) (by omega), List.take_append_drop])) with [he72All] as he72All
    iApplyWand hwandCk he72All as hckAtElem
    let newCh : ProtoChainData := ProtoChainData.ofReceiverChain newRc
    have hpack_ch :
        (((((((((((ptsTo elemPtr .full (leBytes64 33#64) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 newBuf)) ∗
          ptsTo (elemPtr + 16#64) .full (leBytes64 33#64)) ∗
          ptsTo newBuf .full sm.senderRatchetKey.serialize) ∗ m.Block newBuf 33) ∗
          ptsTo (elemPtr + 24#64) .full (leBytes64 0#64)) ∗ ptsTo (elemPtr + 32#64) .full (leBytes64 1#64)) ∗
          ptsTo (elemPtr + 40#64) .full (leBytes64 0#64)) ∗
          ptsTo (elemPtr + 48#64) .full (leBytes64 0#64)) ∗ ptsTo (elemPtr + 56#64) .full (leBytes64 8#64)) ∗
          ptsTo (elemPtr + 64#64) .full (leBytes64 0#64)) ∗
          OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey recvCk))) ⊢
        ProtoChainOwn m.Block elemPtr .full newCh := by
      iStart as [[[[[[[[[[[he0a he0b] he16a] hnbBs] hnbBlk] he16b] he32a] he32b] he48a] he48b] he64] hckE]
      dsimp only [ProtoChainOwn, newCh, ProtoChainData.ofReceiverChain, newRc]
      iSplit; · exact helem_bnd
      iSplitL [he0a he0b he16a hnbBs hnbBlk]
      · dsimp only [RustVecU8Own, ptsToU64]
        iExists 33, newBuf
        iSplit; · exact ⟨by omega, by omega, by decide, hnb_nz, by omega⟩
        rw [hser33]; simp only [Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte]
        iFrame
      · iSplitL [he16b he32a he32b]
        · dsimp only [RustVecU8Own, ptsToU64]
          iExists 0, 1#64
          iSplit; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide⟩
          simp only [List.length_nil, ↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
          iFrame
        · iSplitL [he48a he48b he64]
          · dsimp only [VecProtoMessageKeyOwn, ptsToU64]
            iExists 0, 8#64
            iSplit; · exact ⟨by bv_omega, by decide, by decide, by decide, by decide, by decide, by decide⟩
            simp only [↓reduceIte, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
            iFrame
          · dsimp only [Option.map]; iExact hckE
    iCombine he0a he0b he16a hnbBs hnbBlk he16b he32a he32b he48a he48b he64 hckAtElem as hchIn
    iDestruct (hpack_ch) with [hchIn] as hchOut
    iCombine hsl hchOut as hslIn
    iDestruct (protoChainSlice_append_singleton m.Block oldChs rcBuf newCh (by omega)) with [hslIn] as hslApp
    iMod (ptsTo_reclaim_len 16 hck0l) with [hck0] as r372
    iMod (ptsTo_reclaim_len 16 hck1l) with [hck1] as r388
    iDestruct (u_merge_ab (k := 32) rfl rfl) with [r372 r388] as hu372_32
    iMod (ptsTo_reclaim_len 33 hser33) with [hserBs] as hserUn
    iCombine hcap hbuf hlen hslApp hunRem hblk hmt hu52 hrk2p hmfj hpc hu200 hpqr hlik hrik hu292 hu372_32 hu404 hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252 hk24 as hFrm74
    iDestruct (hide_hyp) with [hFrm74] as ⟨%F74, [%hF74 hFrm74]⟩
    wp_steps
    iDestruct (E.deallocFn serPtr 33 pa4 sa4) with [#hctx] as #hde74
    td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block serPtr 33 pa4 sa4 m.freeStackNeed)
    iSplitL [hserUn hserBlk hheap]
    · td_call_dsimp freeBlockNoRefundSpec
      iSplit; · exact ⟨rfl, hserNz⟩
      iFrame
    · iClear hde74; td_call_dsimp freeBlockNoRefundSpec
      iIntros hheap
      iDestruct (hF74) with [hFrm74] as [[[[[[[[[[[[[[[[[[[[[[[[[[hcap hbuf] hlen] hslApp] hunRem] hblk] hmt] hu52] hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372_32] hu404] hnp] hns] hu1060] hrck0] hrck1] hsck0] hsck1] hu1252] hk24]
      let appendedChs := oldChs ++ [newCh]
      have happ_map : appendedRcs.map ProtoChainData.ofReceiverChain = appendedChs := by
        simp [appendedRcs, appendedChs, oldChs, newCh]
      have happ_len : appendedChs.length = oldChs.length + 1 := by simp [appendedChs]
      have hlen1 : BitVec.ofNat 64 oldChs.length + 1#64 = BitVec.ofNat 64 appendedChs.length := by
        rw [happ_len]; bv_omega
      have hdrop_map : (appendedRcs.drop (appendedRcs.length - 5)).map ProtoChainData.ofReceiverChain =
          appendedChs.drop (appendedChs.length - 5) := by
        rw [List.map_drop, happ_map, show appendedChs.length = appendedRcs.length by simp [appendedChs, appendedRcs, oldChs]]
      iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 44#64) .full (leBytes64 w)) hlen1)) with [hlen] as hlen
      iCombine hcap hbuf hslApp hunRem hblk hmt hu52 hrk2p hmfj hpc hu200 hpqr hlik hrik hu292 hu372_32 hu404 hnp hns hu1060 hrck0 hrck1 hsck0 hsck1 hu1252 hheap hk24 as hS75
      iDestruct (hide_hyp) with [hS75] as ⟨%S75, [%hS75 hS75]⟩
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_74
      wp_steps; wp_branch hlt6
      · iDestruct (hS75) with [hS75] as [[[[[[[[[[[[[[[[[[[[[[[[[[hcap hbuf] hslApp] hunRem] hblk] hmt] hu52] hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372_32] hu404] hnp] hns] hu1060] hrck0] hrck1] hsck0] hsck1] hu1252] hheap] hk24]
        have hle5 : appendedChs.length ≤ 5 := by
          rw [AtomSep.conditionHolds_CC_subPState, decide_eq_true_eq, BitVec.lt_def,
              ofNat64_toNat (by omega)] at hlt6
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hlt6; omega
        have hdrop0 : appendedChs.drop (appendedChs.length - 5) = appendedChs := by
          rw [Nat.sub_eq_zero_of_le hle5, List.drop_zero]
        have hpack_v : (((((ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
            ptsTo (ab 0 + 36#64) .full (leBytes64 rcBuf)) ∗
            ptsTo (ab 0 + 44#64) .full (leBytes64 (BitVec.ofNat 64 appendedChs.length))) ∗
            ProtoChainSliceOwn m.Block rcBuf .full appendedChs) ∗
            ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (oldChs.length + 1))) (104 * (rcCap - (oldChs.length + 1)))) ∗
            m.Block rcBuf (104 * rcCap)) ⊢
            VecProtoChainOwn m.Block (ab 0 + 28#64) .full ((appendedRcs.drop (appendedRcs.length - 5)).map .ofReceiverChain) := by
          iStart as [[[[[hcap hbuf] hlen] hsl] hun] hblk]
          rw [hdrop_map, hdrop0, ← happ_len]; dsimp only [VecProtoChainOwn, ptsToU64]
          iExists rcCap, rcBuf
          iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 24) (by omega), by omega, hc63, h104, hbnz, hbal, hbbnd⟩
          have hcne : rcCap ≠ 0 := by omega
          simp only [hcne, ↓reduceIte, happ_len, ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl,
            ab_add (ab 0) (a := 28) (b := 16) (c := 44) rfl]
          iFrame
        iCombine hcap hbuf hlen hslApp hunRem hblk as hvIn
        iDestruct (hpack_v) with [hvIn] as hvecOut
        iDestruct (u_merge_ab (k := 112) rfl rfl) with [hu292 hu372_32] as hm1
        iDestruct (u_merge_ab (k := 704) rfl rfl) with [hm1 hu404] as hu292_704
        iApply (td_blk79_ok E ab retPost tailPost hab smPtr sretPtr statePtr msgType32 tr newPub newPriv
          rk2 sendCk recvCk (appendedRcs.drop (appendedRcs.length - 5)) prevCtr hrk2)
        dsimp only [ptsToU64]; iFrame
        iIntros [hu0 [htr [hu292 [h660 [h676 hu692]]]]]
        iApply hk24; iFrame
      · iDestruct (hS75) with [hS75] as [[[[[[[[[[[[[[[[[[[[[[[[[[hcap hbuf] hslApp] hunRem] hblk] hmt] hu52] hrk2p] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372_32] hu404] hnp] hns] hu1060] hrck0] hrck1] hsck0] hsck1] hu1252] hheap] hk24]
        have hge6 : 6 ≤ appendedChs.length := by
          rw [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not, BitVec.lt_def,
              ofNat64_toNat (by omega)] at hlt6
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hlt6; omega
        wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_76
        iDestruct (u_split_ab (p := ab 0) (off := 404) (k := 592) (m := 72) (n := 520) (off2 := 476) rfl rfl) with [hu404] as [hu404a hu476]
        iDestruct (u_merge_ab (k := 104) rfl rfl) with [hu372_32 hu404a] as hu372_104
        iDestruct (u_split_ab (p := ab 0) (off := 1252) (k := 128) (m := 96) (n := 32) (off2 := 1348) rfl rfl) with [hu1252] as [hu1252_96 hu1348]
        iDestruct (Entails.of_eq (congrArg (fun n => ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * n)) (104 * (rcCap - n))) happ_len.symm)) with [hunRem] as hunRem
        iApply (td_blk77_loop_ok E ab retPost tailPost hab
          (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0)
          (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0))
          smPtr sretPtr statePtr rcCap rcBuf pa4 sa4 hc63 h104 hbnz hbal hbbnd
          (appendedChs.length - 6) appendedChs (by omega) (by omega))
        dsimp only [ptsToU64]; iFrame
        iIntros [hvecOut [hu372_104 [hu1252_96 hheap]]]
        iDestruct (Entails.of_eq (congrArg (VecProtoChainOwn m.Block (ab 0 + 28#64) .full) hdrop_map.symm)) with [hvecOut] as hvecOut
        iDestruct (u_merge_ab (k := 184) rfl rfl) with [hu292 hu372_104] as hm1
        iDestruct (u_merge_ab (k := 704) rfl rfl) with [hm1 hu476] as hu292_704
        iDestruct (u_merge_ab (k := 128) rfl rfl) with [hu1252_96 hu1348] as hu1252_128
        iApply (td_blk79_ok E ab retPost tailPost hab smPtr sretPtr statePtr msgType32 tr newPub newPriv
          rk2 sendCk recvCk (appendedRcs.drop (appendedRcs.length - 5)) prevCtr hrk2)
        dsimp only [ptsToU64]; iFrame
        iIntros [hu0 [htr [hu292 [h660 [h676 hu692]]]]]
        iApply hk24; iFrame

private theorem td_blk53_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (sm : SignalMessage)
    (newPub : PublicKey) (newPriv : PrivateKey) (rk2 : List (BitVec 8))
    (sendCk recvCk : ChainKey) (pa1 sa1 : Nat)
    (hrk2 : rk2.length = 32) (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hpa1 : pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa1)
    (hsa1 : pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa1) :
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    let rs' : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2
        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
        receiverChains := appendedRcs.drop (appendedRcs.length - 5)
        previousCounter := prevCtr }
    (ctx ∗ ptsToU32 (ab 0) .full msgType32 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
      ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk2, sendCk)) ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗
      ptsTo (ab 0 + 948#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToU32 (ab 0 + 964#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 968#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 984#64) 12 ∗
      ptsTo (ab 0 + 996#64) .full newPub.bytes.toList ∗
      ptsTo (ab 0 + 1028#64) .full newPriv.bytes.toList ∗
      ptsTo (ab 0 + 1060#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 1076#64) 80 ∗
      ptsToUninit (ab 0 + 1156#64) 32 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1220#64) 160 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      m.Heap pa1 sa1 ∗
      (∀ₛ (pa4 sa4 : Nat),
        ⌜pa1 - (pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
         sa1 - (pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
        (ptsToUninit (ab 0) 4 ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 688 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
          m.Heap pa4 sa4) -∗
        VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
          [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
           .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr] tailPost)) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 53
      [.i64 smPtr, .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 sretPtr, .i64 statePtr] tailPost := by
  intro newRc appendedRcs prevCtr rs'
  iStart as [#hctx [hmt [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc2 [hu444 [h948 [h964 [h968 [hu984 [hnp [hns [h1060 [hu1076 [h1156 [h1188 [h1204 [hu1220 [hsmPk [hheap hk24]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk24] as ⟨%K53, [%hK53 hk24]⟩
  let sckb := keyToBytes32 sendCk.key
  let rckb := keyToBytes32 recvCk.key
  have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  have hser33 : sm.senderRatchetKey.serialize.length = 33 := by
    unfold PublicKey.serialize; simp [sm.senderRatchetKey.bytes.toList_length]
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  iDestruct hcc2 as [%_hcc2P [hcct [hrk2 [%_hckB [hsckK hsckI]]]]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [hrk2] as hrk2
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl) with [hsckK] as hsckK
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes32 sendCk.index))
    (by rw [ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl, ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl]))) with [hsckI] as hsckI
  iDestruct (split_rk32_at (ab 0 + 376#64) rk2 hrk2) with [hrk2] as [hrk2a [hrk2b [hrk2c hrk2d]]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 4) (c := 380) rfl) with [hrk2b] as hrk2b
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 12) (c := 388) rfl) with [hrk2c] as hrk2c
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 28) (c := 404) rfl) with [hrk2d] as hrk2d
  iCombine hsckK hsckI as hsckIn
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 408#64) .full sckb ∗ ptsTo p .full (leBytes32 sendCk.index))
    (ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl).symm)) with [hsckIn] as hsckIn
  iDestruct (split_ck36_at (ab 0 + 408#64) sendCk) with [hsckIn] as [hsckT [hsckM hsckD]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl) with [hsckM] as hsckM
  iDestruct (ptsTo_ab_add (ab 0) (a := 408) (b := 20) (c := 428) rfl) with [hsckD] as hsckD
  have hunf_old : OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ⊢
      ptsTo (ab 0 + 52#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 56#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
      ptsTo (ab 0 + 88#64) .full oldSc.ratchetKey.privateKey.bytes.toList ∗
      ptsTo (ab 0 + 120#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
      ptsTo (ab 0 + 152#64) .full (leBytes32 oldSc.chainKey.index) := by
    dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32]
    iStart as [%_h1 [ht [[%_h2 [[%_h3 hpk] [%_h4 hsk]]] [%_h5 [hckK hckI]]]]]
    rw [ab_add (ab 0) (a := 52) (b := 4) (c := 56) rfl, ab_add (ab 0) (a := 56) (b := 32) (c := 88) rfl,
        ab_add (ab 0) (a := 52) (b := 68) (c := 120) rfl, ab_add (ab 0) (a := 120) (b := 32) (c := 152) rfl]
    iFrame
  iDestruct (hunf_old) with [hosc] as [ho52 [ho56 [ho88 [ho120 ho152]]]]
  iMod (ptsTo_reclaim_len 32 (by decide : (List.replicate 32 0#8).length = 32)) with [hz32] as hu156
  iDestruct (u_split_ab (p := ab 0) (off := 156) (k := 32) (m := 4) (n := 28) (off2 := 160) rfl rfl) with [hu156] as [hu156a hr160]
  iDestruct (u_split_ab (p := ab 0) (off := 160) (k := 28) (m := 8) (n := 20) (off2 := 168) rfl rfl) with [hr160] as [hu160 hr168]
  iDestruct (u_split_ab (p := ab 0) (off := 168) (k := 20) (m := 16) (n := 4) (off2 := 184) rfl rfl) with [hr168] as [hu168 hu184]
  iDestruct (u_split_ab (p := ab 0) (off := 1220) (k := 160) (m := 16) (n := 144) (off2 := 1236) rfl rfl) with [hu1220] as [hu1220a hr1236]
  iDestruct (u_split_ab (p := ab 0) (off := 1236) (k := 144) (m := 16) (n := 128) (off2 := 1252) rfl rfl) with [hr1236] as [hu1236 hu1252]
  have hrk2cl : ((rk2.drop 12).take 16).length = 16 := by simp [hrk2]
  have hsckTl : (sckb.take 16).length = 16 := by simp [hsck32]
  have hsckDl : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16 := by simp [hsck32, leBytes32]
  iCombine hmt hrcs ho52 ho56 ho88 ho120 hmfj hu200 hpqr hlik hrik hu292 hcct hu444 h948 h964 h968 hu984 hnp hns h1060 hu1076 h1156 h1188 h1204 hu1252 hsmPk hheap hk24 as hS53
  iDestruct (hide_hyp) with [hS53] as ⟨%S53, [%hS53 hS53]⟩
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1220#64) (ab 0 + 1236#64) (by rfl) (ab_add (ab 0) (a := 1220) (b := 16) (c := 1236) rfl).symm)
  iFrame [hu1220a hu1236]; iIntros [hu1220a hu1236]
  wp_steps
  iDestruct (hS53) with [hS53] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hmt hrcs] ho52] ho56] ho88] ho120] hmfj] hu200] hpqr] hlik] hrik] hu292] hcct] hu444] h948] h964] h968] hu984] hnp] hns] h1060] hu1076] h1156] h1188] h1204] hu1252] hsmPk] hheap] hk24]
  iDestruct (ptsTo_of_w128 hrk2cl) with [hu168] as hu168
  iDestruct (ptsTo_of_w128 hsckDl) with [hu1220a] as hu1220a
  iDestruct (ptsTo_of_w128 hsckTl) with [hu1236] as hu1236
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 196#64) .full (leBytes32 w)) (prevCtr_csinc_eq oldSc.chainKey.index))) with [hpc] as hpc
  iCombine hu156a hu160 hu168 hu184 as h156In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 156) (b := 4) (c := 160) rfl, ← ab_add (ab 0) (a := 156) (b := 12) (c := 168) rfl,
        ← ab_add (ab 0) (a := 156) (b := 28) (c := 184) rfl])) with [h156In] as h156In
  iDestruct (join_rk32_at (ab 0 + 156#64) rk2 hrk2) with [h156In] as hrk2At156
  iMod (u_reclaim4 _ _) with [hcct] as r372
  iMod (u_reclaim4 _ _) with [hrk2a] as r376
  iMod (u_reclaim8 _ _) with [hrk2b] as r380
  iMod (ptsTo_reclaim_len 16 hrk2cl) with [hrk2c] as r388
  iMod (u_reclaim4 _ _) with [hrk2d] as r404
  iMod (ptsTo_reclaim_len 16 hsckTl) with [hsckT] as r408
  iMod (u_reclaim4 _ _) with [hsckM] as r424
  iMod (ptsTo_reclaim_len 16 hsckDl) with [hsckD] as r428
  iDestruct (u_merge_ab (k := 8) rfl rfl) with [r372 r376] as ha1
  iDestruct (u_merge_ab (k := 16) rfl rfl) with [ha1 r380] as ha2
  iDestruct (u_merge_ab (k := 32) rfl rfl) with [ha2 r388] as hu372_32
  iDestruct (u_merge_ab (k := 20) rfl rfl) with [r404 r408] as hb1
  iDestruct (u_merge_ab (k := 24) rfl rfl) with [hb1 r424] as hb2
  iDestruct (u_merge_ab (k := 40) rfl rfl) with [hb2 r428] as hu404_40
  iCombine h948 h964 h968 as h948In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl, ← ab_add (ab 0) (a := 948) (b := 20) (c := 968) rfl])) with [h948In] as h948In
  iDestruct (pack_ck36_at (ab 0 + 948#64) recvCk (ab0_off_bound hab (off := 948) (len := 36) (by omega))) with [h948In] as hck948
  iMod (u_reclaim4 _ _) with [ho52] as r52
  iMod (ptsTo_reclaim_len 32 oldSc.ratchetKey.publicKey.bytes.toList_length) with [ho56] as r56
  iMod (ptsTo_reclaim_len 32 oldSc.ratchetKey.privateKey.bytes.toList_length) with [ho88] as r88
  have hock32 : (keyToBytes32 oldSc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have hrck_d16 : ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [keyToBytes32, leBytes32]
  iMod (ptsTo_reclaim_len 32 hock32) with [ho120] as r120
  iMod (u_reclaim4 _ _) with [ho152] as r152
  iDestruct (u_merge_ab (k := 36) rfl rfl) with [r52 r56] as hc1
  iDestruct (u_merge_ab (k := 68) rfl rfl) with [hc1 r88] as hc2
  iDestruct (u_merge_ab (k := 100) rfl rfl) with [hc2 r120] as hc3
  iDestruct (u_merge_ab (k := 104) rfl rfl) with [hc3 r152] as hu52_104
  iMod (ptsTo_reclaim_len 16 hrck_d16) with [h1060] as r1060
  iDestruct (u_merge_ab (k := 96) rfl rfl) with [r1060 hu1076] as hd1
  iDestruct (u_merge_ab (k := 128) rfl rfl) with [hd1 h1156] as hu1060_128
  iCombine hmt hrcs hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu372_32 hu404_40 hu444 hck948 hu984 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hk24 as hFrmPk
  iDestruct (hide_hyp) with [hFrmPk] as ⟨%FPk, [%hFPk hFrmPk]⟩
  iDestruct (E.pkSerFn (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa1 sa1) with [#hctx] as #hpkFn
  td_call 13, 1, 2, (publicKeySerializeSpec m (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa1 sa1)
  iSplitL [hsmPk hheap]
  · td_call_dsimp publicKeySerializeSpec
    iSplit; · exact ⟨rfl, by omega, by omega⟩
    iFrame
  · iClear hpkFn; td_call_dsimp publicKeySerializeSpec
    iIntros %serPtr %serLen [hsmPk [hbox hheap]]
    iDestruct (Entails.of_eq (by rfl : BoxSliceRegsOwn m.Block _ _ _ = BoxSliceRegsOwn m.Block serPtr serLen sm.senderRatchetKey.serialize)) with [hbox] as hbox
    dsimp only [BoxSliceRegsOwn]
    iDestruct hbox as [%hserP hserBack]
    rcases hserP with ⟨_, hserNz, hserBnd, hserLen⟩
    rw [hser33] at hserLen hserBnd
    subst hserLen
    wp_steps; wp_branch hbit
    · wp_steps; wp_branch hz33
      · exfalso; revert hz33; decide
      · wp_steps
        iDestruct (E.noAllocShimFn) with [#hctx] as #hshimFn
        td_call 2, 0, 0, rustNoAllocShimSpec
        iSplitL []; · td_call_dsimp rustNoAllocShimSpec; iPureIntro
        iClear hshimFn; td_call_dsimp rustNoAllocShimSpec; iIntros _
        wp_steps
        iCombine hFrmPk hsmPk hserBack as hFrmAl
        iDestruct (hide_hyp) with [hFrmAl] as ⟨%FAl, [%hFAl hFrmAl]⟩
        iDestruct (E.allocFn 33 1 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)) with [#hctx] as #halFn
        td_call 0, 2, 1, (tdAllocSpec m.Heap m.Block 33 1 (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) m.mallocStackNeed)
        iSplitL [hheap]
        · td_call_dsimp tdAllocSpec
          iSplit; · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by omega, by omega⟩
          iExact hheap
        · iClear halFn; td_call_dsimp tdAllocSpec
          iIntros %newBuf [%hnbP [hnbUn [hnbBlk hheap]]]
          rcases hnbP with ⟨hnb_nz, _, hnb_bnd⟩
          wp_steps; wp_branch hnz_b
          · exfalso; rw [beq_iff_eq] at hnz_b; exact hnb_nz hnz_b
          · iDestruct (hFAl) with [hFrmAl] as [[hFrmPk hsmPk] hserBack]
            iDestruct (Entails.of_eq (by rw [hser33]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte] :
              (if sm.senderRatchetKey.serialize.length = 0 then emp
                else ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr sm.senderRatchetKey.serialize.length) =
              (ptsTo serPtr .full sm.senderRatchetKey.serialize ∗ m.Block serPtr 33))) with [hserBack] as [hserBs hserBlk]
            iCombine hFrmPk hsmPk hnbBlk hserBlk hheap as hFrmMc
            iDestruct (hide_hyp) with [hFrmMc] as ⟨%FMc, [%hFMc hFrmMc]⟩
            wp_steps
            iDestruct (E.memcpyFn .full sm.senderRatchetKey.serialize) with [#hctx] as #hmcFn
            td_call 24, 3, 1, (memcpyUninitSpec .full sm.senderRatchetKey.serialize)
            iSplitL [hnbUn hserBs]
            · td_call_dsimp memcpyUninitSpec
              iSplit; · exact ⟨by rw [hser33]; rfl, by simpa using hnb_bnd, by simpa [hser33] using hserBnd⟩
              iFrame
            · iClear hmcFn; td_call_dsimp memcpyUninitSpec
              iIntros %_mc [hnbBs [hserBs %_h]]
              wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_66
              iDestruct (hFMc) with [hFrmMc] as [[[[hFrmPk hsmPk] hnbBlk] hserBlk] hheap]
              iDestruct (hFPk) with [hFrmPk] as [[[[[[[[[[[[[[[[[[[[[[[[hmt hrcs] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372_32] hu404_40] hu444] hck948] hu984] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hk24]
              iCombine hmt hrcs hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_40 hu444 hu984 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hsmPk hnbBs hnbBlk hserBs hserBlk hk24 as hFrmCk
              iDestruct (hide_hyp) with [hFrmCk] as ⟨%FCk, [%hFCk hFrmCk]⟩
              wp_steps
              iDestruct (E.ckToPbFn (ab 0 + 372#64) (ab 0 + 948#64) .full recvCk
                (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33)) with [#hctx] as #hckFn
              td_call_sret 6, 1, 0, (chainKeyToPbSpec m.Heap m.Block (ab 0 + 372#64) (ab 0 + 948#64) .full recvCk
                (pa1 - mallocPhysCost 33 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33) m.mallocStackNeed)
              iSplitL [hu372_32 hck948 hheap]
              · td_call_dsimp chainKeyToPbSpec
                iSplit; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega), by omega, by omega⟩
                iFrame
              · iClear hckFn; td_call_dsimp chainKeyToPbSpec
                iIntros [hckPb [hck948 hheap]]
                iDestruct (hFCk) with [hFrmCk] as [[[[[[[[[[[[[[[[[[[[[[[[[[[hmt hrcs] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_40] hu444] hu984] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hk24]
                have hrecl_948 : ChainKeyAt (ab 0 + 948#64) .full recvCk ⊢ |==> ptsToUninit (ab 0 + 948#64) 36 := by
                  dsimp only [ChainKeyAt, ptsToU32]; iStart as [%_h [hk hi]]
                  have h36 : (keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).length = 36 := by simp [keyToBytes32, leBytes32]
                  iCombine hk hi as hin
                  iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by simp [keyToBytes32]) (by simp [keyToBytes32, leBytes32])])) with [hin] as hin
                  iMod (ptsTo_reclaim_len 36 h36) with [hin] as hu; iModIntro; iExact hu
                iMod (hrecl_948) with [hck948] as r948
                iDestruct (u_merge_ab (k := 544) rfl rfl) with [hu404_40 hu444] as hm1
                iDestruct (u_merge_ab (k := 580) rfl rfl) with [hm1 r948] as hm2
                iDestruct (u_merge_ab (k := 592) rfl rfl) with [hm2 hu984] as hu404_592
                dsimp only [VecProtoChainOwn]
                iDestruct hrcs as ⟨%rcCap, %rcBuf, [%hrcP [hrcCap [hrcBuf [hrcLen hrcBack]]]]⟩
                rcases hrcP with ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
                iDestruct (ptsToU64_ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl) with [hrcBuf] as hrcBuf
                iDestruct (ptsToU64_ab_add (ab 0) (a := 28) (b := 16) (c := 44) rfl) with [hrcLen] as hrcLen
                let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
                have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
                let pa3 := pa1 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32
                let sa3 := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32
                iCombine hrcBuf hrcBack hckPb hmt hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_592 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hsmPk hnbBs hnbBlk hserBs hserBlk hheap hk24 as hS71
                iDestruct (hide_hyp) with [hS71] as ⟨%S71, [%hS71 hS71]⟩
                dsimp only [ptsToU64]
                wp_steps; wp_branch hne_cap
                · iDestruct (hS71) with [hS71] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hrcBuf hrcBack] hckPb] hmt] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_592] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hheap] hk24]
                  have hlt_c : tr.ratchet.receiverChains.length < rcCap := by
                    rw [AtomSep.conditionHolds_NE_subPState] at hne_cap
                    have hne' : (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length ≠ rcCap := by
                      intro heq; rw [heq] at hne_cap; simp at hne_cap
                    rw [List.length_map] at hne' hle_rc; omega
                  have hcnz : rcCap ≠ 0 := by omega
                  simp only [hcnz, ↓reduceIte]
                  iDestruct hrcBack as [hsl [hun hblk]]
                  rw [zext64_trunc32]
                  iApply (td_blk73_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr rcBuf
                    tr sm newPub newPriv rk2 sendCk recvCk prevCtr rcCap pa3 sa3 hrk2 hserNz hnb_nz (by omega)
                    hlt_c hcap63 h104 hbnz hbal hbbnd)
                  dsimp only [ptsToU32, ptsToU64]; iFrame
                  iIntros [hu0 [htr [hu292 [h660 [h676 [hu692 hheap]]]]]]
                  iDestruct (hK53) with [hk24] as hk24
                  iSpecialize hk24 with pa3; iSpecialize hk24 with sa3
                  iApply hk24
                  iSplit; · exact ⟨by omega, by omega⟩
                  iFrame
                · iDestruct (hS71) with [hS71] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hrcBuf hrcBack] hckPb] hmt] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_592] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hheap] hk24]
                  have heq_c : oldChs.length = rcCap := by
                    simp only [AtomSep.conditionHolds_NE_subPState, bne, Bool.not_eq_false', beq_iff_eq] at hne_cap
                    have ht := congrArg BitVec.toNat hne_cap
                    have h1 : (BitVec.ofNat 64 (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain).length).toNat =
                        tr.ratchet.receiverChains.length := by
                      rw [ofNat64_toNat (by rw [List.length_map]; omega), List.length_map]
                    have h2 : (BitVec.ofNat 64 rcCap).toNat = rcCap := ofNat64_toNat (by omega)
                    rw [h1, h2] at ht; omega
                  have hrcCap_le : rcCap ≤ 1000 := by omega
                  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 rcBuf))
                    (ab_add (ab 0) (a := 28) (b := 8) (c := 36) rfl).symm)) with [hrcBuf] as hrcBuf
                  by_cases hcz : rcCap = 0
                  · have hold_nil : oldChs = [] := List.eq_nil_of_length_eq_zero (by omega)
                    subst hcz
                    iCombine hrcLen hckPb hmt hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_592 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hsmPk hnbBs hnbBlk hserBs hserBlk hk24 as hFrmG0
                    iDestruct (hide_hyp) with [hFrmG0] as ⟨%FG0, [%hFG0 hFrmG0]⟩
                    wp_steps
                    iDestruct (E.growChainFn (ab 0 + 28#64) rcBuf 0 [] pa3 sa3 (by omega)) with [#hctx] as #hgrFn
                    td_call 14, 1, 0, (rawVecGrowOneSpec 104 m.Heap m.Block (ab 0 + 28#64) rcBuf 0 [] pa3 sa3 pops.callPhys pops.callSlots pops.callStack)
                    iSplitL [hrcCap hrcBuf hrcBack hheap]
                    · td_call_dsimp rawVecGrowOneSpec
                      iSplit; · exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 28) (len := 16) (by omega),
                          by decide, by decide, by decide, by omega, by omega⟩
                      simp only [↓reduceIte]; dsimp only [ptsToU64]
                      rw [show ab 0 + 28#64 + 8#64 = ab 0 + BitVec.ofNat 64 (28 + 8) by bv_omega]
                      iFrame
                    · iClear hgrFn; td_call_dsimp rawVecGrowOneSpec
                      iIntros ⟨%newCap, %newBufG, %pa4, %sa4, [%hgp [hcapG [hbufG [hptsNil [hunG [hblkG hheap]]]]]]⟩
                      rcases hgp with ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
                      wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_72
                      iDestruct (hFG0) with [hFrmG0] as [[[[[[[[[[[[[[[[[[[[[[[[[[hrcLen hckPb] hmt] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_592] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hk24]
                      iDestruct (Entails.of_eq (congrArg (fun off => ptsToU64 (ab 0 + off) .full newBufG)
                        (show BitVec.ofNat 64 (28 + 8) = 36#64 from rfl))) with [hbufG] as hbufG
                      iDestruct (Entails.of_eq (by rw [hold_nil]; dsimp only [ProtoChainSliceOwn]; rw [ptsTo_nil] :
                        ptsTo newBufG .full [] = ProtoChainSliceOwn m.Block newBufG .full oldChs)) with [hptsNil] as hslG
                      iDestruct (Entails.of_eq (by
                        rw [show ([] : List (BitVec 8)).length = 104 * oldChs.length by simp [hold_nil],
                            show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega] :
                        ptsToUninit (newBufG + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (104 * newCap - ([] : List (BitVec 8)).length) = _)) with [hunG] as hunG
                      rw [zext64_trunc32]
                      iApply (td_blk73_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr newBufG
                        tr sm newPub newPriv rk2 sendCk recvCk prevCtr newCap pa4 sa4 hrk2 hserNz hnb_nz (by omega)
                        (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd')
                      dsimp only [ptsToU32, ptsToU64]; iFrame
                      iIntros [hu0 [htr [hu292 [h660 [h676 [hu692 hheap]]]]]]
                      iDestruct (hK53) with [hk24] as hk24
                      iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
                      iApply hk24
                      iSplit; · exact ⟨by omega, by omega⟩
                      iFrame
                  · simp only [hcz, ↓reduceIte]
                    iDestruct hrcBack as [hsl [hun hblk]]
                    iDestruct (ireloc_protoChainSlice m.Block oldChs (by omega) rcBuf) with [hsl] as
                      ⟨%usedBs, %B_used, [%huP [husedBs hB_used]]⟩
                    rcases huP with ⟨husedLen, hpack_used⟩
                    iDestruct (Entails.of_eq (by
                      rw [← husedLen, show 104 * (rcCap - oldChs.length) = 104 * rcCap - usedBs.length by omega] :
                      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * oldChs.length)) (104 * (rcCap - oldChs.length)) = _)) with [hun] as hun
                    iCombine hrcLen hckPb hmt hu52_104 hrk2At156 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_592 hnp hns hu1060_128 h1188 h1204 hu1220a hu1236 hu1252 hsmPk hnbBs hnbBlk hserBs hserBlk hB_used hk24 as hFrmG1
                    iDestruct (hide_hyp) with [hFrmG1] as ⟨%FG1, [%hFG1 hFrmG1]⟩
                    wp_steps
                    iDestruct (E.growChainFn (ab 0 + 28#64) rcBuf rcCap usedBs pa3 sa3 hrcCap_le) with [#hctx] as #hgrFn
                    td_call 14, 1, 0, (rawVecGrowOneSpec 104 m.Heap m.Block (ab 0 + 28#64) rcBuf rcCap usedBs pa3 sa3 pops.callPhys pops.callSlots pops.callStack)
                    iSplitL [hrcCap hrcBuf husedBs hun hblk hheap]
                    · td_call_dsimp rawVecGrowOneSpec
                      iSplit; · exact ⟨rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 28) (len := 16) (by omega),
                          by decide, by omega, by omega, by omega, by omega⟩
                      simp only [hcz, ↓reduceIte]; dsimp only [ptsToU64]
                      rw [show ab 0 + 28#64 + 8#64 = ab 0 + BitVec.ofNat 64 (28 + 8) by bv_omega]
                      iFrame
                    · iClear hgrFn; td_call_dsimp rawVecGrowOneSpec
                      iIntros ⟨%newCap, %newBufG, %pa4, %sa4, [%hgp [hcapG [hbufG [husedG [hunG [hblkG hheap]]]]]]⟩
                      rcases hgp with ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
                      wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_72
                      iDestruct (hFG1) with [hFrmG1] as [[[[[[[[[[[[[[[[[[[[[[[[[[[hrcLen hckPb] hmt] hu52_104] hrk2At156] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_592] hnp] hns] hu1060_128] h1188] h1204] hu1220a] hu1236] hu1252] hsmPk] hnbBs] hnbBlk] hserBs] hserBlk] hB_used] hk24]
                      iDestruct (Entails.of_eq (congrArg (fun off => ptsToU64 (ab 0 + off) .full newBufG)
                        (show BitVec.ofNat 64 (28 + 8) = 36#64 from rfl))) with [hbufG] as hbufG
                      iCombine husedG hB_used as hslIn
                      iDestruct (hpack_used newBufG (by omega)) with [hslIn] as hslG
                      iDestruct (Entails.of_eq (by
                        rw [husedLen, show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega] :
                        ptsToUninit (newBufG + BitVec.ofNat 64 usedBs.length) (104 * newCap - usedBs.length) = _)) with [hunG] as hunG
                      rw [zext64_trunc32]
                      iApply (td_blk73_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr newBuf serPtr newBufG
                        tr sm newPub newPriv rk2 sendCk recvCk prevCtr newCap pa4 sa4 hrk2 hserNz hnb_nz (by omega)
                        (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd')
                      dsimp only [ptsToU32, ptsToU64]; iFrame
                      iIntros [hu0 [htr [hu292 [h660 [h676 [hu692 hheap]]]]]]
                      iDestruct (hK53) with [hk24] as hk24
                      iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
                      iApply hk24
                      iSplit; · exact ⟨by omega, by omega⟩
                      iFrame
    · exfalso; revert hbit; decide

private theorem td_blk46_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (sm : SignalMessage)
    (raw32 : List (BitVec 8)) (pa sa : Nat)
    (hrk1 : rk1.length = 32) (hraw32 : raw32.length = 32)
    (hrcs_le : tr.ratchet.receiverChains.length ≤ 999) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa) :
    let newPriv : PrivateKey := ⟨clampScalar ⟨raw32, hraw32⟩⟩
    let cl := newPriv.bytes.toList
    let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len cl⟩⟩
    let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
    let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
      ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsToUninit (ab 0 + 372#64) 72 ∗
      ptsToUninit (ab 0 + 444#64) 504 ∗
      ptsTo (ab 0 + 948#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToU32 (ab 0 + 964#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
      ptsTo (ab 0 + 968#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 984#64) 12 ∗
      ptsToUninit (ab 0 + 996#64) 64 ∗
      ptsTo (ab 0 + 1060#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsToUninit (ab 0 + 1076#64) 80 ∗
      ptsTo (ab 0 + 1156#64) .full rk1 ∗
      ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
      ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsToUninit (ab 0 + 1220#64) 32 ∗
      ptsTo (ab 0 + 1252#64) .full cl ∗
      ptsToUninit (ab 0 + 1284#64) 96 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      m.Heap pa sa ∗
      ((∀ₛ (err : SignalProtocolError) (pa1 sa1 : Nat),
          ⌜pops.createChainEval rk1 sm.senderRatchetKey newPriv = .error err ∧
            pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa1 sa1 ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rk2 : List (BitVec 8)) (sendCk : ChainKey) (pa4 sa4 : Nat),
          ⌜pops.createChainEval rk1 sm.senderRatchetKey newPriv = .ok (rk2, sendCk) ∧
            pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 ∧
            sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full
              { tr with ratchet :=
                { tr.ratchet with
                  rootKey := bytesToKey32 rk2
                  senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
                  receiverChains := appendedRcs.drop (appendedRcs.length - 5)
                  previousCounter := prevCtr } } ∗
            ptsToUninit (ab 0 + 292#64) 368 ∗
            ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
            ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
            ptsToUninit (ab 0 + 692#64) 688 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            m.Heap pa4 sa4) -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
            [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
             .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 46
      [.i64 smPtr, .i64 sretPtr,
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 statePtr] tailPost := by
  intro newPriv cl newPub newRc appendedRcs prevCtr
  iStart as [#hctx [hsret [hmt [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hu372 [hu444 [h948 [h964 [h968 [hu984 [hu996 [h1060 [hu1076 [h1156 [h1188 [h1204 [hu1220 [hcl [hu1284 [hsmPk [hheap hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K46, [%hK46 hk]⟩
  have hcl32 : cl.length = 32 := (clampScalar ⟨raw32, hraw32⟩).toList_length
  have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
  have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
  have hrck32 : (keyToBytes32 recvCk.key).length = 32 := by simp [keyToBytes32]
  iDestruct (u_split_ab (p := ab 0) (off := 996) (k := 64) (m := 32) (n := 32) (off2 := 1028) rfl rfl) with [hu996] as [hu996_32 hu1028_32]
  iDestruct (u_split_ab (p := ab 0) (off := 1028) (k := 32) (m := 16) (n := 16) (off2 := 1044) rfl rfl) with [hu1028_32] as [hu1028a hu1044]
  iCombine hsret hmt hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu372 hu444 h948 h964 h968 hu984 h1060 hu1076 h1156 h1188 h1204 hu1220 hu1284 hsmPk hheap hk as hFrm46a
  iDestruct (hide_hyp) with [hFrm46a] as ⟨%F46a, [%hF46a hFrm46a]⟩
  wp_steps
  iDestruct (E.derivePubFn (ab 0 + 996#64) (ab 0 + 1252#64) .full cl) with [#hctx] as #hdpFn
  td_call_sret 5, 1, 0, (privateKeyDerivePubBytesSpec (ab 0 + 996#64) (ab 0 + 1252#64) .full cl pops.callStack)
  iSplitL [hu996_32 hcl]
  · td_call_dsimp privateKeyDerivePubBytesSpec
    iSplit; · exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 996) (len := 32) (by omega),
        ab0_off_bound hab (off := 1252) (len := 32) (by omega)⟩
    iFrame
  · iClear hdpFn; td_call_dsimp privateKeyDerivePubBytesSpec
    iIntros [hpub996 hcl]
    iDestruct (Entails.of_eq (by
      rw [ptsTo_split2 (p := ab 0 + 1252#64) (bs := cl) (n := 16) (by omega) (by omega),
          ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl])) with [hcl] as [hcl0 hcl1]
    wp_steps
    iApply (td_loadPairQ .full (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm hcl_t hcl_d)
    iFrame [hcl0 hcl1]; iIntros [hcl0 hcl1]
    wp_steps
    iApply (td_storePairQ_split (ab 0 + 1028#64) (ab 0 + 1044#64) (by rfl) (ab_add (ab 0) (a := 1028) (b := 16) (c := 1044) rfl).symm)
    iFrame [hu1028a hu1044]; iIntros [hu1028a hu1044]
    wp_steps
    iDestruct (ptsTo_of_w128 hcl_t) with [hu1028a] as hu1028a
    iDestruct (ptsTo_of_w128 hcl_d) with [hu1044] as hu1044
    iCombine hu1028a hu1044 as h1028All
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by omega), List.take_append_drop])) with [h1028All] as h1028All
    iCombine hcl0 hcl1 as hclAll
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by omega), List.take_append_drop])) with [hclAll] as hclAll
    iDestruct (E.x25519DropFn (ab 0 + 1252#64) cl) with [#hctx] as #hxdrFn
    td_call 22, 1, 0, (x25519Drop32CallSpec pops.callStack (ab 0 + 1252#64) cl)
    iSplitL [hclAll]
    · td_call_dsimp x25519Drop32CallSpec
      iSplit; · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1252) (len := 32) (by omega)⟩
      iExact hclAll
    · iClear hxdrFn; td_call_dsimp x25519Drop32CallSpec
      iIntros hu1252_32
      iDestruct (hF46a) with [hFrm46a] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu372] hu444] h948] h964] h968] hu984] h1060] hu1076] h1156] h1188] h1204] hu1220] hu1284] hsmPk] hheap] hk]
      have h1028_priv : ptsTo (ab 0 + 1028#64) .full cl ⊢ PrivateKeyAt (ab 0 + 1028#64) .full newPriv := by
        dsimp only [PrivateKeyAt, newPriv]
        exact pure_sepConj_intro_left (ab0_off_bound hab (off := 1028) (len := 32) (by omega)) Entails.rfl
      iDestruct (h1028_priv) with [h1028All] as hpriv1028
      iCombine hsret hmt hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu444 h948 h964 h968 hu984 hpub996 h1060 hu1076 h1188 h1204 hu1220 hu1252_32 hu1284 hk as hFrmCc
      iDestruct (hide_hyp) with [hFrmCc] as ⟨%FCc, [%hFCc hFrmCc]⟩
      wp_steps
      iDestruct (E.createChainFn (ab 0 + 372#64) (ab 0 + 1156#64) (smPtr + 0x38#64) (ab 0 + 1028#64)
        .full dqSm .full rk1 sm.senderRatchetKey newPriv pa sa) with [#hctx] as #hccFn
      td_call_sret 12, 3, 0, (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval (ab 0 + 372#64)
        (ab 0 + 1156#64) (smPtr + 0x38#64) (ab 0 + 1028#64) .full dqSm .full rk1 sm.senderRatchetKey newPriv
        pa sa pops.callPhys pops.callSlots pops.callStack)
      iSplitL [hu372 h1156 hsmPk hpriv1028 hheap]
      · td_call_dsimp rootKeyCreateChainSpec
        iSplit
        · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1156) (by omega), hrk1,
            ab0_off_bound hab (off := 1156) (len := 32) (by omega),
            by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
            ab0_off_bound hab (off := 372) (len := 72) (by omega), by omega, by omega⟩
        · iFrame
      · iClear hccFn; td_call_dsimp rootKeyCreateChainSpec
        iIntros ⟨%pa1, %sa1, [%hp1 [hcc2 [h1156 [hsmPk [hpriv1028 hheap]]]]]⟩
        rcases hp1 with ⟨hpa1, hsa1⟩
        dsimp only [PrivateKeyAt]; iDestruct hpriv1028 as [%_h h1028]
        cases hcc2_eq : pops.createChainEval rk1 sm.senderRatchetKey newPriv with
        | error err =>
          dsimp only [CreateChainResultOwn, ptsToU32]
          iDestruct hcc2 as ⟨%pad4, %tail16, [%herrP [hcct [hpad4 [herr htail16]]]]⟩
          rcases herrP with ⟨_, hp4, ht16⟩
          wp_steps; wp_branch hne
          · exfalso; revert hne; decide
          · iDestruct (hFCc) with [hFrmCc] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu444] h948] h964] h968] hu984] hpub996] h1060] hu1076] h1188] h1204] hu1220] hu1252_32] hu1284] hk]
            iMod (reclaim_optSenderChain (ab 0 + 52#64) (some oldSc)) with [hosc] as r52_104
            iMod (ptsTo_reclaim_len 32 (by decide : (List.replicate 32 0#8).length = 32)) with [hz32] as r156
            dsimp only [ptsToU64, ptsToU32, IdentityKeyAt, PublicKeyAt]
            iDestruct hlik as [%_hl hlikP]; iDestruct hrik as [%_hr hrikP]
            iMod (u_reclaim8 _ _) with [hmfj] as r188
            iMod (u_reclaim4 _ _) with [hpc] as r196
            iDestruct (u_merge_ab (k := 136) rfl rfl) with [r52_104 r156] as ha1
            iDestruct (u_merge_ab (k := 144) rfl rfl) with [ha1 r188] as ha2
            iDestruct (u_merge_ab (k := 148) rfl rfl) with [ha2 r196] as ha3
            iDestruct (u_merge_ab (k := 152) rfl rfl) with [ha3 hu200] as hu52_152
            iMod (ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length) with [hlikP] as r228
            iMod (ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length) with [hrikP] as r260
            iMod (u_reclaim4 _ _) with [hcct] as r372
            iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full pad4) (show BitVec.ofNat 64 (372 + 4) = 376#64 from rfl))) with [hpad4] as hpad4
            iDestruct (Entails.of_eq (congrArg (fun off => SignalProtocolErrorOwn m.Block (ab 0 + off) .full err) (show BitVec.ofNat 64 (372 + 8) = 380#64 from rfl))) with [herr] as herr
            iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full tail16) (show BitVec.ofNat 64 (372 + 56) = 428#64 from rfl))) with [htail16] as htail16
            iMod (ptsTo_reclaim_len 4 hp4) with [hpad4] as r376
            iDestruct (u_merge_ab (k := 64) rfl rfl) with [r228 r260] as hb1
            iDestruct (u_merge_ab (k := 144) rfl rfl) with [hb1 hu292] as hb2
            iDestruct (u_merge_ab (k := 148) rfl rfl) with [hb2 r372] as hb3
            iDestruct (u_merge_ab (k := 152) rfl rfl) with [hb3 r376] as hu228_152
            have hrck_t16 : ((keyToBytes32 recvCk.key).take 16).length = 16 := by simp [keyToBytes32]
            have hrck_d16 : ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [keyToBytes32, leBytes32]
            iMod (ptsTo_reclaim_len 16 ht16) with [htail16] as r428
            iMod (ptsTo_reclaim_len 16 hrck_t16) with [h948] as r948
            iMod (u_reclaim4 _ _) with [h964] as r964
            iMod (ptsTo_reclaim_len 16 hrck_d16) with [h968] as r968
            iMod (ptsTo_reclaim_len 32 (hs_x25519Pubkey_len cl)) with [hpub996] as r996
            iMod (ptsTo_reclaim_len 32 hcl32) with [h1028] as r1028
            iMod (ptsTo_reclaim_len 16 hrck_d16) with [h1060] as r1060
            iMod (ptsTo_reclaim_len 32 hrk1) with [h1156] as r1156
            iMod (ptsTo_reclaim_len 16 hrck_d16) with [h1188] as r1188
            iMod (ptsTo_reclaim_len 16 hrck_t16) with [h1204] as r1204
            iDestruct (u_merge_ab (k := 520) rfl rfl) with [r428 hu444] as hc1
            iDestruct (u_merge_ab (k := 536) rfl rfl) with [hc1 r948] as hc2
            iDestruct (u_merge_ab (k := 540) rfl rfl) with [hc2 r964] as hc3
            iDestruct (u_merge_ab (k := 556) rfl rfl) with [hc3 r968] as hc4
            iDestruct (u_merge_ab (k := 568) rfl rfl) with [hc4 hu984] as hc5
            iDestruct (u_merge_ab (k := 600) rfl rfl) with [hc5 r996] as hc6
            iDestruct (u_merge_ab (k := 632) rfl rfl) with [hc6 r1028] as hc7
            iDestruct (u_merge_ab (k := 648) rfl rfl) with [hc7 r1060] as hc8
            iDestruct (u_merge_ab (k := 728) rfl rfl) with [hc8 hu1076] as hc9
            iDestruct (u_merge_ab (k := 760) rfl rfl) with [hc9 r1156] as hc10
            iDestruct (u_merge_ab (k := 776) rfl rfl) with [hc10 r1188] as hc11
            iDestruct (u_merge_ab (k := 792) rfl rfl) with [hc11 r1204] as hc12
            iDestruct (u_merge_ab (k := 824) rfl rfl) with [hc12 hu1220] as hc13
            iDestruct (u_merge_ab (k := 856) rfl rfl) with [hc13 hu1252_32] as hc14
            iDestruct (u_merge_ab (k := 952) rfl rfl) with [hc14 hu1284] as hu428_952
            iDestruct (speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 380#64) (dst := sretPtr) (err := err) hsret48) with [herr] as
              ⟨%w0, %tail40, [%ht40P [hw0 [ht40p hwandErr]]]⟩
            rcases ht40P with ⟨ht40, hw0_ne⟩
            let b0 := tail40.take 16; let m4 := (tail40.drop 16).take 4
            let c16 := (tail40.drop 20).take 16; let e4 := tail40.drop 36
            have hb0 : b0.length = 16 := by simp [b0, ht40]
            have hm4 : m4.length = 4 := by simp [m4, ht40]
            have hc16 : c16.length = 16 := by simp [c16, ht40]
            have he4 : e4.length = 4 := by simp [e4, ht40]
            iDestruct (ptsTo_ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl) with [ht40p] as ht40p
            have ht_sp : ptsTo (ab 0 + 388#64) .full tail40 =
                (ptsTo (ab 0 + 388#64) .full b0 ∗ ptsTo (ab 0 + 404#64) .full (leBytes32 (word32OfBytesLE m4 0)) ∗
                  ptsTo (ab 0 + 408#64) .full c16 ∗ ptsTo (ab 0 + 424#64) .full (leBytes32 (word32OfBytesLE e4 0))) := by
              rw [leBytes32_word32_exact hm4, leBytes32_word32_exact he4,
                  ptsTo_split2 (bs := tail40) (n := 16) (by omega) (by omega),
                  ptsTo_split2 (bs := tail40.drop 16) (n := 4) (by simp [ht40]) (by simp [ht40]),
                  ptsTo_split2 (bs := (tail40.drop 16).drop 4) (n := 16) (by simp [ht40]) (by simp [ht40])]
              simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]; rfl
            iDestruct (Entails.of_eq ht_sp) with [ht40p] as [hb0p [hm4p [hc16p he4p]]]
            iDestruct (u_split_ab (p := ab 0) (off := 428) (k := 952) (m := 232) (n := 720) (off2 := 660) rfl rfl) with [hu428_952] as [hu428_232 hr660]
            iDestruct (u_split_ab (p := ab 0) (off := 660) (k := 720) (m := 16) (n := 704) (off2 := 676) rfl rfl) with [hr660] as [hu660 hr676]
            iDestruct (u_split_ab (p := ab 0) (off := 676) (k := 704) (m := 16) (n := 688) (off2 := 692) rfl rfl) with [hr676] as [hu676 hu692]
            iCombine hsret hrecv hcnt hu16 hsender hrcs hu52_152 hpqr hu228_152 hu428_232 hu692 hwandErr hsmPk hheap hk as hS47
            iDestruct (hide_hyp) with [hS47] as ⟨%S47, [%hS47 hS47]⟩
            dsimp only [ptsToU64]
            wp_steps; wp_branch hne2
            · iDestruct (hS47) with [hS47] as [[[[[[[[[[[[[[hsret hrecv] hcnt] hu16] hsender] hrcs] hu52_152] hpqr] hu228_152] hu428_232] hu692] hwandErr] hsmPk] hheap] hk]
              iDestruct (ptsTo_of_w128 hc16) with [hu660] as hu660
              iDestruct (ptsTo_of_w128 hb0) with [hu676] as hu676
              iMod (u_reclaim4 _ _) with [hmt] as r0
              iMod (u_reclaim8 _ _) with [hrecv] as r4
              iMod (u_reclaim4 _ _) with [hcnt] as r12
              iMod (u_reclaim8 _ _) with [hsender] as r20
              iDestruct (u_merge_ab0 (k := 12) rfl) with [r0 r4] as hd1
              iDestruct (u_merge_ab0 (k := 16) rfl) with [hd1 r12] as hd2
              iDestruct (u_merge_ab0 (k := 20) rfl) with [hd2 hu16] as hd3
              iDestruct (u_merge_ab0 (k := 28) rfl) with [hd3 r20] as hu0_28
              iMod (u_reclaim8 _ _) with [hw0] as r380
              iMod (ptsTo_reclaim_len 16 hb0) with [hb0p] as r388
              iMod (u_reclaim4 _ _) with [hm4p] as r404
              iMod (ptsTo_reclaim_len 16 hc16) with [hc16p] as r408
              iMod (u_reclaim4 _ _) with [he4p] as r424
              iDestruct (u_merge_ab (k := 160) rfl rfl) with [hu228_152 r380] as he1
              iDestruct (u_merge_ab (k := 176) rfl rfl) with [he1 r388] as he2
              iDestruct (u_merge_ab (k := 180) rfl rfl) with [he2 r404] as he3
              iDestruct (u_merge_ab (k := 196) rfl rfl) with [he3 r408] as he4m
              iDestruct (u_merge_ab (k := 200) rfl rfl) with [he4m r424] as he5
              iDestruct (u_merge_ab (k := 432) rfl rfl) with [he5 hu428_232] as hu228_432
              iDestruct (Entails.trans hK46 sepAnd_fst) with [hk] as hret_err
              iApply (td_blk12_ok E ab retPost tailPost sretPtr w0
                (BitVec.zeroExtend 64 (word32OfBytesLE m4 0)) (BitVec.zeroExtend 64 (word32OfBytesLE e4 0))
                tail40 (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState pa1 sa1 ht40
                (by rw [zext64_trunc32, leBytes32_word32_exact hm4])
                (by rw [zext64_trunc32, leBytes32_word32_exact he4]))
              iFrame
              iIntros [hpoll [hheap hall]]
              iSpecialize hret_err with err; iSpecialize hret_err with pa1; iSpecialize hret_err with sa1
              iApply hret_err
              iSplit; · exact ⟨hcc2_eq, hpa1, hsa1⟩
              dsimp only [PublicKeyAt]; iFrame
            · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne2
              exact hw0_ne (by bv_omega)
        | ok pair2 =>
          rcases pair2 with ⟨rk2, sendCk⟩
          dsimp only [CreateChainResultOwn, ptsToU32]
          iDestruct hcc2 as [%hcc2P [hcct [hrk2 hsendCk]]]
          rcases hcc2P with ⟨hcc2B, hrk2⟩
          wp_steps; wp_branch hne
          · iDestruct (hFCc) with [hFrmCc] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu444] h948] h964] h968] hu984] hpub996] h1060] hu1076] h1188] h1204] hu1220] hu1252_32] hu1284] hk]
            iDestruct (u_merge_ab (k := 64) rfl rfl) with [hu1220 hu1252_32] as hm1
            iDestruct (u_merge_ab (k := 160) rfl rfl) with [hm1 hu1284] as hu1220_160
            have hrepack_cc2 : ((ptsTo (ab 0 + 372#64) .full (leBytes32 0#32) ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (372 + 4)) .full rk2) ∗
                ChainKeyAt (ab 0 + BitVec.ofNat 64 (372 + 36)) .full sendCk) ⊢
                CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk2, sendCk)) := by
              dsimp only [CreateChainResultOwn, ptsToU32]
              rw [ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl, ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl,
                  show BitVec.ofNat 64 (372 + 4) = 376#64 from rfl,
                  show BitVec.ofNat 64 (372 + 36) = 408#64 from rfl]
              iStart as [[ht hrk] hck]; iSplit; · exact ⟨hcc2B, hrk2⟩
              iFrame
            iCombine hcct hrk2 hsendCk as hcc2In
            iDestruct (hrepack_cc2) with [hcc2In] as hcc2Out
            iMod (ptsTo_reclaim_len 32 hrk1) with [h1156] as r1156
            iDestruct (Entails.of_eq (show ptsTo (ab 0 + 996#64) .full (x25519Pubkey cl) =
              ptsTo (ab 0 + 996#64) .full newPub.bytes.toList from rfl)) with [hpub996] as hpub996
            iApply (td_blk53_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr dqSm tr oldSc sm
              newPub newPriv rk2 sendCk recvCk pa1 sa1 hrk2 hrcs_le (by omega) (by omega))
            iFrame
            iIntros %pa4 %sa4 %hp4 [hu0 [htr [hu292 [h660 [h676 [hu692 [hsmPk hheap]]]]]]]
            iDestruct (Entails.trans hK46 sepAnd_snd) with [hk] as hk24
            iSpecialize hk24 with rk2; iSpecialize hk24 with sendCk
            iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
            iApply hk24
            iSplit; · exact ⟨hcc2_eq, by omega, by omega⟩
            iFrame
          · exfalso; revert hne; decide

private theorem td_blk45_to_24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (htape32 : 32 ≤ tape.length) (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
      ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
      ptsToUninit (ab 0 + 444#64) 936 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗
      ((∀ₛ (pa' sa' : Nat),
          ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = none ∧
            pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (rs' : RatchetState) (pa' sa' : Nat),
          ⌜evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
            pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' ∧
            sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa'⌝ -∗
          (ptsToUninit sretPtr 48 ∗
            ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
            ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
            ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
            TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
            ptsToUninit (ab 0 + 292#64) 368 ∗
            ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
            ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
            ptsToUninit (ab 0 + 692#64) 688 ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
            m.Heap pa' sa') -∗
          VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
            [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
             .i64 smPtr, .i64 (BitVec.zeroExtend 64 (msgType32.truncate 32)), .i64 sretPtr, .i64 statePtr] tailPost))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 45
      [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc1 [hu444 [hsmPk [hcoins [hheap hk]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K45, [%hK45 hk]⟩
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  dsimp only [CreateChainResultOwn, ChainKeyAt, ptsToU32]
  iDestruct hcc1 as [%hcc1P [hcct [hrk1 [%_hckB [hrckK hrckI]]]]]
  rcases hcc1P with ⟨_, hrk1⟩
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [hrk1] as hrk1
  iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl) with [hrckK] as hrckK
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes32 recvCk.index))
    (by rw [ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl, ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl]))) with [hrckI] as hrckI
  iDestruct (split_rk32_at (ab 0 + 376#64) rk1 hrk1) with [hrk1] as [hrk1a [hrk1b [hrk1c hrk1d]]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 4) (c := 380) rfl) with [hrk1b] as hrk1b
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 12) (c := 388) rfl) with [hrk1c] as hrk1c
  iDestruct (ptsTo_ab_add (ab 0) (a := 376) (b := 28) (c := 404) rfl) with [hrk1d] as hrk1d
  iCombine hrckK hrckI as hrckIn
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 408#64) .full rckb ∗ ptsTo p .full (leBytes32 recvCk.index))
    (ab_add (ab 0) (a := 408) (b := 32) (c := 440) rfl).symm)) with [hrckIn] as hrckIn
  iDestruct (split_ck36_at (ab 0 + 408#64) recvCk) with [hrckIn] as [hrckT [hrckM hrckD]]
  iDestruct (ptsTo_ab_add (ab 0) (a := 408) (b := 16) (c := 424) rfl) with [hrckM] as hrckM
  iDestruct (ptsTo_ab_add (ab 0) (a := 408) (b := 20) (c := 428) rfl) with [hrckD] as hrckD
  have hrk1cl : ((rk1.drop 12).take 16).length = 16 := by simp [hrk1]
  have hrckTl : (rckb.take 16).length = 16 := by simp [hrck32]
  have hrckDl : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16 := by simp [hrck32, leBytes32]
  iDestruct (u_split_ab (p := ab 0) (off := 444) (k := 936) (m := 504) (n := 432) (off2 := 948) rfl rfl) with [hu444] as [hu444_504 hr948]
  iDestruct (u_split_ab (p := ab 0) (off := 948) (k := 432) (m := 16) (n := 416) (off2 := 964) rfl rfl) with [hr948] as [hu948 hr964]
  iDestruct (u_split_ab (p := ab 0) (off := 964) (k := 416) (m := 4) (n := 412) (off2 := 968) rfl rfl) with [hr964] as [hu964 hr968]
  iDestruct (u_split_ab (p := ab 0) (off := 968) (k := 412) (m := 16) (n := 396) (off2 := 984) rfl rfl) with [hr968] as [hu968 hr984]
  iDestruct (u_split_ab (p := ab 0) (off := 984) (k := 396) (m := 12) (n := 384) (off2 := 996) rfl rfl) with [hr984] as [hu984 hr996]
  iDestruct (u_split_ab (p := ab 0) (off := 996) (k := 384) (m := 16) (n := 368) (off2 := 1012) rfl rfl) with [hr996] as [hu996 hr1012]
  iDestruct (u_split_ab (p := ab 0) (off := 1012) (k := 368) (m := 48) (n := 320) (off2 := 1060) rfl rfl) with [hr1012] as [hu1012 hr1060]
  iDestruct (u_split_ab (p := ab 0) (off := 1060) (k := 320) (m := 16) (n := 304) (off2 := 1076) rfl rfl) with [hr1060] as [hu1060 hr1076]
  iDestruct (u_split_ab (p := ab 0) (off := 1076) (k := 304) (m := 80) (n := 224) (off2 := 1156) rfl rfl) with [hr1076] as [hu1076 hr1156]
  iDestruct (u_split_ab (p := ab 0) (off := 1156) (k := 224) (m := 4) (n := 220) (off2 := 1160) rfl rfl) with [hr1156] as [hu1156 hr1160]
  iDestruct (u_split_ab (p := ab 0) (off := 1160) (k := 220) (m := 8) (n := 212) (off2 := 1168) rfl rfl) with [hr1160] as [hu1160 hr1168]
  iDestruct (u_split_ab (p := ab 0) (off := 1168) (k := 212) (m := 16) (n := 196) (off2 := 1184) rfl rfl) with [hr1168] as [hu1168 hr1184]
  iDestruct (u_split_ab (p := ab 0) (off := 1184) (k := 196) (m := 4) (n := 192) (off2 := 1188) rfl rfl) with [hr1184] as [hu1184 hr1188]
  iDestruct (u_split_ab (p := ab 0) (off := 1188) (k := 192) (m := 16) (n := 176) (off2 := 1204) rfl rfl) with [hr1188] as [hu1188 hr1204]
  iDestruct (u_split_ab (p := ab 0) (off := 1204) (k := 176) (m := 16) (n := 160) (off2 := 1220) rfl rfl) with [hr1204] as [hu1204 hr1220]
  iDestruct (u_split_ab (p := ab 0) (off := 1220) (k := 160) (m := 32) (n := 128) (off2 := 1252) rfl rfl) with [hr1220] as [hu1220 hr1252]
  iDestruct (u_split_ab (p := ab 0) (off := 1252) (k := 128) (m := 16) (n := 112) (off2 := 1268) rfl rfl) with [hr1252] as [hu1252a hr1268]
  iDestruct (u_split_ab (p := ab 0) (off := 1268) (k := 112) (m := 16) (n := 96) (off2 := 1284) rfl rfl) with [hr1268] as [hu1268 hu1284]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsToUninit (ab 0 + off) 4)
    (by decide : 1184#64 = BitVec.ofNat 64 (1380 + 18446744073709551420)))) with [hu1184] as hu1184
  iDestruct (Entails.of_eq (congrArg (fun off => ptsToUninit (ab 0 + off) 4)
    (by decide : 1156#64 = BitVec.ofNat 64 (1380 + 18446744073709551392)))) with [hu1156] as hu1156
  iCombine hsret hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hcct hu444_504 hu984 hu1012 hu1076 hu1220 hu1268 hu1284 hsmPk hcoins hheap hk as hS45
  iDestruct (hide_hyp) with [hS45] as ⟨%S45, [%hS45 hS45]⟩
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1188#64) (ab 0 + 1204#64) (by rfl) (ab_add (ab 0) (a := 1188) (b := 16) (c := 1204) rfl).symm)
  iFrame [hu1188 hu1204]; iIntros [hu1188 hu1204]
  wp_steps
  iDestruct (hS45) with [hS45] as [[[[[[[[[[[[[[[[[[[[[[[[[[hsret hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hcct] hu444_504] hu984] hu1012] hu1076] hu1220] hu1268] hu1284] hsmPk] hcoins] hheap] hk]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _)
    (by decide : BitVec.ofNat 64 (1380 + 18446744073709551420) = 1184#64))) with [hu1184] as hu1184
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _)
    (by decide : BitVec.ofNat 64 (1380 + 18446744073709551392) = 1156#64))) with [hu1156] as hu1156
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 212) = 1160#64 from rfl))) with [hu1160] as hu1160
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 220) = 1168#64 from rfl))) with [hu1168] as hu1168
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 272) = 948#64 from rfl))) with [hu948] as hu948
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 20) = 968#64 from rfl))) with [hu968] as hu968
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 48) = 996#64 from rfl))) with [hu996] as hu996
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 112) = 1060#64 from rfl))) with [hu1060] as hu1060
  iMod (u_reclaim4 _ _) with [hcct] as r372
  iMod (u_reclaim4 _ _) with [hrk1a] as r376
  iMod (u_reclaim8 _ _) with [hrk1b] as r380
  iMod (ptsTo_reclaim_len 16 hrk1cl) with [hrk1c] as r388
  iDestruct (u_merge_ab (k := 8) rfl rfl) with [r372 r376] as ha1
  iDestruct (u_merge_ab (k := 16) rfl rfl) with [ha1 r380] as hu372_16
  iDestruct (ptsTo_of_w128 hrk1cl) with [hu1168] as hu1168
  iDestruct (ptsTo_of_w128 hrckDl) with [hu968] as hu968
  iDestruct (ptsTo_of_w128 hrckDl) with [hu1060] as hu1060
  iDestruct (ptsTo_of_w128 hrckDl) with [hu1188] as hu1188
  iDestruct (ptsTo_of_w128 hrckTl) with [hu948] as hu948
  iDestruct (ptsTo_of_w128 hrckTl) with [hu1204] as hu1204
  iCombine hu1156 hu1160 hu1168 hu1184 as h1156In
  iDestruct (Entails.of_eq (by
    rw [← ab_add (ab 0) (a := 1156) (b := 4) (c := 1160) rfl, ← ab_add (ab 0) (a := 1156) (b := 12) (c := 1168) rfl,
        ← ab_add (ab 0) (a := 1156) (b := 28) (c := 1184) rfl])) with [h1156In] as h1156In
  iDestruct (join_rk32_at (ab 0 + 1156#64) rk1 hrk1) with [h1156In] as hrk1At1156
  iMod (u_reclaim4 _ _) with [hrk1d] as r404
  iMod (ptsTo_reclaim_len 16 hrckTl) with [hrckT] as r408
  iMod (u_reclaim4 _ _) with [hrckM] as r424
  iMod (ptsTo_reclaim_len 16 hrckDl) with [hrckD] as r428
  iDestruct (u_merge_ab (k := 20) rfl rfl) with [r404 r408] as hb1
  iDestruct (u_merge_ab (k := 24) rfl rfl) with [hb1 r424] as hb2
  iDestruct (u_merge_ab (k := 40) rfl rfl) with [hb2 r428] as hu404_40
  iMod (u_reclaim16 _ _) with [hu996] as r996
  iDestruct (u_merge_ab (k := 64) rfl rfl) with [r996 hu1012] as hu996_64
  iMod (u_reclaim16 _ _) with [hu1252a] as r1252
  iCombine hsret hu0 hrecv hcnt hu16 hsender hrcs hosc hz32 hmfj hpc hu200 hpqr hlik hrik hu292 hu404_40 hu444_504 hu948 hu964 hu968 hu984 hu996_64 hu1060 hu1076 hrk1At1156 hu1188 hu1204 hu1220 hu1284 hsmPk hheap hk as hS45b
  iDestruct (hide_hyp) with [hS45b] as ⟨%S45b, [%hS45b hS45b]⟩
  iApply (td_storePairQ_split (ab 0 + 372#64) (ab 0 + 388#64) (by rfl) (ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl).symm)
  iFrame [hu372_16 r388]; iIntros [hu372_16 r388]
  iMod (u_reclaim16 _ _) with [hu372_16] as ru372
  iMod (u_reclaim16 _ _) with [r388] as ru388
  iDestruct (u_merge_ab (k := 32) rfl rfl) with [ru372 ru388] as hu372_32
  wp_steps
  iDestruct (E.coinsFillFn dqTape (ab 0 + 372#64) nextPtr 32 tape) with [#hctx] as #hcfFn
  td_call 26, 2, 1, (coinsFillUninitSpec pl dqTape (ab 0 + 372#64) nextPtr 32 tape)
  iSplitL [hu372_32 hcoins]
  · td_call_dsimp coinsFillUninitSpec
    iSplit; · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega)⟩
    iFrame
  · iClear hcfFn; td_call_dsimp coinsFillUninitSpec
    iIntros %_cf [hraw [htapeCons hcoinsNext]]
    rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
    have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
    let cl := (clampScalar ⟨tape.take 32, hraw32⟩).toList
    have hcl32 : cl.length = 32 := (clampScalar ⟨tape.take 32, hraw32⟩).toList_length
    have hcl_t : (cl.take 16).length = 16 := by simp [hcl32]
    have hcl_d : (cl.drop 16).length = 16 := by simp [hcl32]
    iDestruct (Entails.of_eq (congrArg (ptsTo (ab 0 + 372#64) .full) hdraw)) with [hraw] as hraw
    iDestruct (Entails.of_eq (by
      rw [hmin] : CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) =
        CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32))) with [hcoinsNext] as hcoinsNext
    iClear htapeCons
    iDestruct (Entails.of_eq (by
      rw [ptsTo_split_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32,
          ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl,
          ab_add (ab 0) (a := 372) (b := 31) (c := 403) rfl])) with [hraw] as [hb0 [hb1_30 hb31]]
    wp_steps
    iDestruct (Entails.of_eq (congrArg (fun b => ptsTo (ab 0 + 372#64) .full [b]) (and32_0xf8_clamp ((tape.take 32).getD 0 0#8)))) with [hb0] as hb0
    iDestruct (Entails.of_eq (congrArg (fun b => ptsTo (ab 0 + 403#64) .full [b]) (bfm32_0_5_clamp ((tape.take 32).getD 31 0#8)))) with [hb31] as hb31
    iCombine hb0 hb1_30 hb31 as hclIn
    iDestruct (Entails.of_eq (by
      rw [← ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl,
          ← ab_add (ab 0) (a := 372) (b := 31) (c := 403) rfl,
          clampScalar_merge_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32])) with [hclIn] as hcl372
    iDestruct (Entails.of_eq (by
      rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := cl) (n := 16) (by omega) (by omega),
          ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl])) with [hcl372] as [hcl372a hcl388]
    iApply (td_loadPairQ .full (ab 0 + 372#64) (ab 0 + 388#64) (by rfl) (ab_add (ab 0) (a := 372) (b := 16) (c := 388) rfl).symm hcl_t hcl_d)
    iFrame [hcl372a hcl388]; iIntros [hcl372a hcl388]
    wp_steps
    iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm)
    iFrame [r1252 hu1268]; iIntros [h1252a h1268]
    wp_steps
    td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_45
    iDestruct (ptsTo_of_w128 hcl_t) with [h1252a] as h1252a
    iDestruct (ptsTo_of_w128 hcl_d) with [h1268] as h1268
    iCombine h1252a h1268 as hcl1252
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hcl_t]; bv_omega) (by omega), List.take_append_drop])) with [hcl1252] as hcl1252
    iMod (ptsTo_reclaim_len 16 hcl_t) with [hcl372a] as r372a
    iMod (ptsTo_reclaim_len 16 hcl_d) with [hcl388] as r388a
    iDestruct (u_merge_ab (k := 32) rfl rfl) with [r372a r388a] as hu372_32
    iDestruct (hS45b) with [hS45b] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hrecv] hcnt] hu16] hsender] hrcs] hosc] hz32] hmfj] hpc] hu200] hpqr] hlik] hrik] hu292] hu404_40] hu444_504] hu948] hu964] hu968] hu984] hu996_64] hu1060] hu1076] hrk1At1156] hu1188] hu1204] hu1220] hu1284] hsmPk] hheap] hk]
    iDestruct (u_merge_ab (k := 72) rfl rfl) with [hu372_32 hu404_40] as hu372_72
    iDestruct (ptsTo_of_w128 hrckTl) with [hu948] as hu948
    iDestruct (ptsTo_of_w128 hrckDl) with [hu968] as hu968
    iApply (td_blk46_ok E ab retPost tailPost hab (msgType32.truncate 32) smPtr sretPtr statePtr receiverPtr senderPtr
      dqSm tr oldSc rk1 recvCk sm (tape.take 32) pa sa hrk1 hraw32 hrcs_le hsret48 hpa hsa)
    dsimp only [ptsToU32, rckb, cl]; iFrame
    iSplit
    · iIntros %err %pa1 %sa1 %herr [hpoll [hsmPk [hheap hall]]]
      iDestruct (Entails.trans hK45 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa1; iSpecialize hret_err with sa1
      iApply hret_err
      iSplit
      · refine ⟨?_, herr.2.1, herr.2.2⟩
        unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
        rw [dite_eq_left hraw32]; simp [herr.1]
      · iFrame
    · iIntros %rk2 %sendCk %pa4 %sa4 %hok
        [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hsmPk hheap]]]]]]]]]]]]
      iDestruct (Entails.trans hK45 sepAnd_snd) with [hk] as hk24
      let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, hraw32⟩⟩
      let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
      let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
      let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
      let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
      iSpecialize hk24 with { tr.ratchet with
        rootKey := bytesToKey32 rk2
        senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
        receiverChains := appendedRcs.drop (appendedRcs.length - 5)
        previousCounter := prevCtr }
      iSpecialize hk24 with pa4; iSpecialize hk24 with sa4
      iApply hk24
      iSplit
      · refine ⟨?_, hok.2.1, hok.2.2⟩
        unfold evalDhRatchetStep; rw [hsc]; dsimp only; rw [hcc1]; dsimp only
        rw [dite_eq_left hraw32]
        have hdrop : tr.ratchet.receiverChains.length + 1 - 5 = tr.ratchet.receiverChains.length - 4 := by omega
        simp [hok.1, newPub, newPriv, prevCtr, appendedRcs, newRc, hdrop, hevict]
      · dsimp only [ptsToU32]; iFrame

/-! ### Stage 3 & 4: `consume_message_key`, `spqr::recv`, `generate_keys`, `verify_mac`, `aes_256_cbc_decrypt` (blks 24–83) -/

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

private def spqrErrLenOk : Error → Prop
  | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
  | _ => True

private theorem ptsTo_ab_pair64 (p : BitVec 64) {a b : Nat} (v0 v1 : BitVec 64) (hab : a + 8 = b) :
    (ptsTo (p + BitVec.ofNat 64 a) .full (leBytes64 v0) ∗ ptsTo (p + BitVec.ofNat 64 b) .full (leBytes64 v1)) =
      ptsTo (p + BitVec.ofNat 64 a) .full (leBytes64 v0 ++ leBytes64 v1) := by
  rw [← ab_add p (a := a) (b := 8) (c := b) (congrArg (BitVec.ofNat 64) hab)]
  exact ptsToU64_pair_eq (p + BitVec.ofNat 64 a) v0 v1

private theorem TdEnv.spqrRecvFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 3)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
          (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa sa pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [spqrRecvSpec, tdMcs]; omega)
    (E.pext.spqr_recv_ok E.hmlkem stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)

private theorem TdEnv.spqrPanicFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 3)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (spqrRecvPanicSpec m F K pops abortPre stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [spqrRecvPanicSpec, tdMcs]; omega)
    (spqr_recv_panic_abi_ok m F K pops abortPre E.hspqr_panic stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)

private theorem TdEnv.spqrStuckFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 3)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (spqrRecvStuckSpec m pops stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [spqrRecvStuckSpec, tdMcs]; omega)
    (spqr_recv_stuck_abi_ok m F K pops abortPre E.pext stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa)

private theorem TdEnv.consumeMkFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem TdEnv.verifyMacFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem TdEnv.mkgGenFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (selfPtr pqOptPtr sretPtr : BitVec 64) (v : ExtDepsProtocolLayout.MessageKeyGenVal)
    (pqKey : Option (List (BitVec 8))) (salt : CryptoGames.HKDF.Salt) (pa sa : Nat)
    (hvm : pops.allowSignalMsgVerifyMac) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 18)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v pqKey salt pa sa pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [mkgGenerateKeysSpec, tdMcs]; omega)
    (E.pext.mkg_generate_keys_ok hvm selfPtr pqOptPtr sretPtr v pqKey salt pa sa)

private theorem TdEnv.aesDecFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqK dqI : Dfrac) (ct ckey iv : List (BitVec 8)) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 19)
      (v1CallSpecSret 6 0 (tdMcs m pops)
        (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv
          MAX_MALLOC_REQ pa sa m.mallocStackNeed m.freeStackNeed pops.callStack)) :=
  fnSpecAt_v1Sret 6 0 (tdMcs m pops)
    (by dsimp [aes256CbcDecryptSpec, tdMcs]; simp only [Nat.max_def]; split <;> split <;> split <;> omega)
    (E.pext.aes256_cbc_decrypt_ok sretPtr ctPtr keyPtr ivPtr dqCt dqK dqI ct ckey iv pa sa)

private theorem TdEnv.fmtErrFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error) (pa sa : Nat)
    (hp : piecesPtr = pl.atomAddr str1_1_off3d5Atom.id ∨ piecesPtr = pl.atomAddr str1_1_off2faAtom.id)
    (hlen : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)
    (hfmt : pops.allowAllocFormat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 20)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
          pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [allocFmtFormatInnerErrSpec, tdMcs]; omega)
    (E.pext.alloc_format_inner_err_ok hfmt piecesPtr argsPtr errPtr sretPtr dqErr err pa sa hp hlen)

private theorem TdEnv.fmtStrFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr : BitVec 64) (dqVal dqStr : Dfrac)
    (strBs : List (BitVec 8)) (pa sa : Nat) (hp : piecesPtr = pl.atomAddr str1_1_off89Atom.id)
    (hfmt : pops.allowAllocFormat) :
    ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr 20)
      (v1CallSpecSret 2 0 (tdMcs m pops)
        (allocFmtFormatInnerStrSpec pl m.Heap m.Block piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr
          dqVal dqStr strBs pa sa pops.callPhys pops.callSlots pops.callStack)) :=
  fnSpecAt_v1Sret 2 0 (tdMcs m pops) (by dsimp [allocFmtFormatInnerStrSpec, tdMcs]; omega)
    (E.pext.alloc_format_inner_str_ok hfmt piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr dqVal dqStr strBs pa sa hp)

private theorem TdEnv.addrFmtFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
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

private theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (opt : Option (List (BitVec 8))) :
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

private theorem spe_withString_wand (block : BitVec 64 → Nat → SepProp)
    (src sretPtr : BitVec 64) (tag : Nat) (strBs tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (ht16 : tail16.length = 16) :
    (RustVecU8Own block src .full strBs ∗ ptsTo (src + 24#64) .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo src .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block sretPtr .full) := by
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
  rw [hj_dst]; dsimp only [SignalProtocolErrorAnyOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.withString tag strBs tail16))
  dsimp only [SignalProtocolErrorValOwn]
  refine pure_sepConj_intro_left ⟨hsret48, htag, ht16⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
    ((ptsTo (sretPtr + 8#64) .full v24 -∗ RustVecU8Own block (sretPtr + 8#64) .full strBs) ∗
      ptsTo (sretPtr + 8#64) .full v24) ∗ ptsTo (sretPtr + 32#64) .full tail16) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))

private theorem expose_box_slice_lt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      ∃ₛ ctPtr : BitVec 64, ⌜bs.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs ∗
        ((ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs) -∗
          RustBoxSliceOwn block hdrPtr dq bs) := by
  dsimp only [RustBoxSliceOwn]
  refine sepExists_elim fun ctPtr => pure_sepConj_elim_left fun ⟨h16, h63, hnz, hbnd⟩ => ?_
  have hct0 : (if bs.length = 0 then emp else ptsTo ctPtr dq bs ∗ (if dq = .full then block ctPtr bs.length else emp)) =
      (ptsTo ctPtr dq bs ∗ (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) := by
    by_cases h0 : bs.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; simp [ptsTo_nil]
    · simp [h0]
  rw [hct0]
  have hlt : ptsTo ctPtr dq bs ⊢ ⌜ctPtr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo ctPtr dq bs := by
    by_cases h0 : bs = []
    · subst h0; exact pure_sepConj_intro_left (by simpa using ctPtr.isLt) Entails.rfl
    · refine Entails.trans (extract_pers (ptsTo_va_bound h0)) (pure_sepConj_elim_left fun hva => ?_)
      have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
      exact pure_sepConj_intro_left (by omega) Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo ctPtr dq bs ∗ _)
    (Entails.trans (sepConj_mono_left _ hlt)
      (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hstrict => ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  refine pure_sepConj_intro_left ⟨h63, hnz, hstrict⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ ptsTo ctPtr dq bs ∗
    (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr)
  refine pure_sepConj_intro_left ⟨h16, h63, hnz, hbnd⟩ ?_; rw [hct0]; sep_perm

private theorem aes_out_va_bound {outPtr : BitVec 64} {pt : List (BitVec 8)} {ctLen : Nat}
    (hlt : pt.length < ctLen) (h63 : ctLen < 2 ^ 63) :
    (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ⊢
      ⌜outPtr.toNat + ctLen ≤ 2 ^ 64⌝ ∗
      ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) := by
  have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  refine Entails.trans (sepConj_mono_right _ (extract_pers (ptsToUninit_va_bound (by omega)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(outPtr + BitVec.ofNat 64 pt.length).toNat + (ctLen - pt.length) ≤ Arm64.USER_VA_LIMIT⌝ ∗
      (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)))
    (pure_sepConj_elim_left fun hu => ?_)
  cases pt with
  | nil =>
    refine pure_sepConj_intro_left ?_ Entails.rfl
    simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero] at hu; omega
  | cons b bs =>
    refine Entails.trans (sepConj_mono_left _ (extract_pers (ptsTo_va_bound (List.cons_ne_nil b bs)))) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜outPtr.toNat + (b :: bs).length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        (ptsTo outPtr .full (b :: bs) ∗ ptsToUninit (outPtr + BitVec.ofNat 64 (b :: bs).length) (ctLen - (b :: bs).length)))
      (pure_sepConj_elim_left fun hp => pure_sepConj_intro_left ?_ Entails.rfl)
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat = outPtr.toNat + (b :: bs).length := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu; omega

private def evalStage34 (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) :
    HrmEval (List (BitVec 8) × ProtoSessionData) :=
  let (mkRes, rs2) := pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet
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
        let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
        if !pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
        else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
            (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
          | none => .err
          | some pt =>
            let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrOut.state }
            .ok (pt, { applyTrProto tr' sd1 with pendingPreKey := none, pendingKyberPreKey := none })

private theorem reclaim_tr_from_parts (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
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

private theorem pack_rustVecU8_at (block : BitVec 64 → Nat → SepProp)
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

private theorem td_spqr_err_finish {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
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
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap paE saE ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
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

private theorem td_blk41_to_43_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (sretPtr statePtr spqrPtr outPtr : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (rs2 : RatchetState) (sd1 : ProtoSessionData) (spqrState pt : List (BitVec 8))
    (spqrCap ctLen pa6 sa6 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hct63 : ctLen < 2 ^ 63)
    (hout_nz : outPtr ≠ 0#64) (hpt_lt : pt.length < ctLen)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 656 ∗
      ptsToU64 (ab 0 + 948#64) .full (BitVec.ofNat 64 ctLen) ∗
      ptsToU64 (ab 0 + 956#64) .full outPtr ∗
      ptsToU64 (ab 0 + 964#64) .full (BitVec.ofNat 64 pt.length) ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗
      m.Block outPtr ctLen ∗ ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗ m.Heap pa6 sa6 ∗
      ((∃ₛ pa' sa' : Nat, ⌜pa6 - pops.callPhys ≤ pa' ∧ sa6 - pops.callSlots ≤ sa'⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto { tr with ratchet := rs2, pqrState := spqrState } sd1 with
              pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 41
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.ofNat 64 spqrState.length), .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hu0 [hspP [hu20 [hrs2 [hpqr [hlik [hrik [hu292 [h948 [h956 [h964 [hu972 [hspBack [houtBlk [houtPt [houtUn [hstate [hheap hret]]]]]]]]]]]]]]]]]]]]
  iCombine houtPt houtUn as houtIn
  iDestruct (aes_out_va_bound hpt_lt hct63) with [houtIn] as [%hout_bnd [houtPt houtUn]]
  dsimp only [ptsToU64]
  iCombine h948 h956 as h948p
  iDestruct (Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 948) (b := 956) (BitVec.ofNat 64 ctLen) outPtr rfl)) with [h948p] as h948_16
  dsimp only [RustVecU8Own]
  iDestruct hpqr as ⟨%oldPqrCap, %oldPqrPtr, [%holdP [hoCap [hoPtr [hoLen hoBack]]]]⟩
  rcases holdP with ⟨_, hold_le, hold_63, hold_nz, _⟩
  dsimp only [ptsToU64]
  iDestruct (ptsTo_ab_add (ab 0) (a := 204) (b := 8) (c := 212) rfl) with [hoPtr] as hoPtr
  iDestruct (ptsTo_ab_add (ab 0) (a := 204) (b := 16) (c := 220) rfl) with [hoLen] as hoLen
  iDestruct (u_split_l (ab 0), 292, [40, 16, 8, 384, 16, 8, 184]) with [hu292] as [hu292a [hu332 [hu348 [hu356 [hu740 [hu756 hu764]]]]]]
  have h16l : (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr).length = 16 := by simp [leBytes64]
  iCombine hsret hu0 hspP hu20 hrs2 hlik hrik hu292a hu332 hu348 hu356 hu764 hu972 hspBack houtBlk houtPt houtUn hstate hheap hret as hS41
  iDestruct (hide_hyp) with [hS41] as ⟨%S41, [%hS41 hS41]⟩
  wp_steps
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 64) = 740#64 from rfl))) with [hu740] as h740
  iDestruct (ptsTo_of_w128 h16l) with [h740] as h740
  have hblk43 :
      (ctx ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
        RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
        ptsTo (ab 0 + 204#64) .full (leBytes64 (BitVec.ofNat 64 oldPqrCap)) ∗
        ptsTo (ab 0 + 212#64) .full (leBytes64 oldPqrPtr) ∗
        ptsTo (ab 0 + 220#64) .full (leBytes64 (BitVec.ofNat 64 tr.pqrState.length)) ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 40 ∗ ptsToUninit (ab 0 + 332#64) 16 ∗ ptsToUninit (ab 0 + 348#64) 8 ∗
        ptsToUninit (ab 0 + 356#64) 384 ∗
        ptsTo (ab 0 + 740#64) .full (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr) ∗
        ptsTo (ab 0 + 756#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)) ∗
        ptsToUninit (ab 0 + 764#64) 184 ∗
        ptsTo (ab 0 + 948#64) .full (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr) ∗
        ptsTo (ab 0 + 964#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)) ∗
        ptsToUninit (ab 0 + 972#64) 408 ∗
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
          m.Block spqrPtr spqrCap) ∗
        m.Block outPtr ctLen ∗ ptsTo outPtr .full pt ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗ m.Heap pa6 sa6 ∗
        ((∃ₛ pa' sa' : Nat, ⌜pa6 - pops.callPhys ≤ pa' ∧ sa6 - pops.callSlots ≤ sa'⌝ ∗
            PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrState } sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 43
        [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.ofNat 64 spqrState.length), .i64 sretPtr, .i64 statePtr] tailPost := by
    iStart as [#hctx [hsret [hu0 [hspP [hu20 [hrs2 [hoCap [hoPtr [hoLen [hlik [hrik [hu292a [hu332 [hu348 [hu356 [h740 [h756 [hu764 [h948_16 [h964 [hu972 [hspBack [houtBlk [houtPt [houtUn [hstate [hheap hret]]]]]]]]]]]]]]]]]]]]]]]]]]]
    iMod (u_reclaim8 _ _) with [hoCap] as h204
    iMod (u_reclaim8 _ _) with [hoPtr] as h212
    iMod (u_reclaim8 _ _) with [hoLen] as r220
    iCombine hsret hu0 hu20 hrs2 hlik hrik hu292a hu356 hu764 h948_16 h964 hu972 hspBack houtBlk houtPt houtUn hstate hheap hret as hS43
    iDestruct (hide_hyp) with [hS43] as ⟨%S43, [%hS43 hS43]⟩
    dsimp only [ptsToU64]
    wp_steps
    iApply (td_storePair64_split (ab 0 + 204#64) (ab 0 + 212#64) (by rfl) (ab_add (ab 0) (a := 204) (b := 8) (c := 212) rfl).symm)
    iFrame [h204 h212]; iIntros [h204 h212]
    wp_steps
    td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_43
    iDestruct (hS43) with [hS43] as [[[[[[[[[[[[[[[[[[hsret hu0] hu20] hrs2] hlik] hrik] hu292a] hu356] hu764] h948_16] h964] hu972] hspBack] houtBlk] houtPt] houtUn] hstate] hheap] hret]
    iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (292 + 40) = 332#64 from rfl))) with [hu332] as h332
    iDestruct (ptsTo_of_w128 h16l) with [h332] as h332
    iDestruct (Entails.of_eq (ptsToU64_pair_eq (ab 0 + 332#64) (BitVec.ofNat 64 ctLen) outPtr).symm) with [h332] as [h332a h340a]
    iMod (u_reclaim8 _ _) with [hspP] as r12
    iCombine hu0 r12 hu20 as hu0_28
    iDestruct (u_merge_l0 (ab 0), 12, [8, 8]) with [hu0_28] as hu0_28
    iMod (ptsTo_reclaim_len 16 h16l) with [h740] as r740
    iMod (u_reclaim8 _ _) with [h756] as r756
    iMod (ptsTo_reclaim_len 16 h16l) with [h948_16] as r948
    iMod (u_reclaim8 _ _) with [h964] as r964
    iCombine hu356 r740 r756 hu764 r948 r964 hu972 as hu356_1024
    iDestruct (u_merge_l (ab 0), 356, [384, 16, 8, 184, 16, 8, 408]) with [hu356_1024] as hu356_1024
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 spqrPtr)) (ab_add (ab 0) (a := 204) (b := 8) (c := 212) rfl).symm)) with [h212] as h212
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 spqrState.length))) (ab_add (ab 0) (a := 204) (b := 16) (c := 220) rfl).symm)) with [r220] as h220
    iCombine h204 h212 h220 hspBack as hspvIn
    iDestruct (pack_rustVecU8_at m.Block (ab 0 + 204#64) spqrPtr spqrCap spqrState
      (ab0_off_bound hab (off := 204) (len := 24) (by omega)) hspqr_le hspqr_63 hspqr_nz hspqr_bnd) with [hspvIn] as hspVec
    have hct_nz : ctLen ≠ 0 := by omega
    iCombine houtPt houtUn houtBlk as houtBack
    iDestruct (Entails.of_eq (by
      simp only [hct_nz, ↓reduceIte, sepConj_assoc] :
      ((ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ∗ m.Block outPtr ctLen) =
      (if ctLen = 0 then emp else ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗ m.Block outPtr ctLen))) with [houtBack] as houtBack
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 pt.length))) (ab_add (ab 0) (a := 332) (b := 16) (c := 348) rfl).symm)) with [hu348] as h348
    dsimp only [ptsToU64]
    iCombine h332a h340a h348 houtBack as hptIn
    iDestruct (pack_rustVecU8_at m.Block (ab 0 + 332#64) outPtr ctLen pt
      (ab0_off_bound hab (off := 332) (len := 24) (by omega)) (by omega) hct63 hout_nz (fun _ => hout_bnd)) with [hptIn] as hptVec
    have htrPack : (((RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full spqrState) ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey) ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs2, pqrState := spqrState } := by
      dsimp only [TripleRatchetOwn]
      refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 264) (by omega)) ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    iCombine hrs2 hspVec hlik hrik as htrIn
    iDestruct (htrPack) with [htrIn] as htrOut
    iApply (td_blk29_ok E ab retPost tailPost sretPtr statePtr { tr with ratchet := rs2, pqrState := spqrState } sd1 pt pa6 sa6 hab hsret48 hpa6 hsa6)
    iFrame
  wp_branch holdz
  · have hc0 : oldPqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using holdz)
    iDestruct (hS41) with [hS41] as [[[[[[[[[[[[[[[[[[[hsret hu0] hspP] hu20] hrs2] hlik] hrik] hu292a] hu332] hu348] hu356] hu764] hu972] hspBack] houtBlk] houtPt] houtUn] hstate] hheap] hret]
    iDestruct (Entails.of_eq (by rw [hc0]; rfl : (if oldPqrCap = 0 then emp else _) = emp)) with [hoBack] as hoBack; iClear hoBack
    iApply (hblk43); iFrame
  · have hcnz : oldPqrCap ≠ 0 := by intro h0; subst h0; simp at holdz
    simp only [hcnz, ↓reduceIte]
    iDestruct hoBack as [hoBs [hoUn hoBlk]]
    iCombine hoBs hoUn as hoAll
    iMod (reclaim_vec_backing hold_le) with [hoAll] as hoUnAll
    iCombine hoCap hoLen h948_16 h964 h740 hu756 hS41 as hS42
    iDestruct (hide_hyp) with [hS42] as ⟨%S42, [%hS42 hS42]⟩
    wp_steps
    iDestruct (hS42) with [hS42] as [[[[[[hoCap hoLen] h948_16] h964] h740] hu756] hS41]
    iDestruct (hS41) with [hS41] as [[[[[[[[[[[[[[[[[[[hsret hu0] hspP] hu20] hrs2] hlik] hrik] hu292a] hu332] hu348] hu356] hu764] hu972] hspBack] houtBlk] houtPt] houtUn] hstate] hheap] hret]
    iCombine hsret hu0 hspP hu20 hrs2 hoCap hoPtr hoLen hlik hrik hu292a hu332 hu348 hu356 h740 hu756 hu764 h948_16 h964 hu972 hspBack houtBlk houtPt houtUn hstate hret as hFrm42
    iDestruct (hide_hyp) with [hFrm42] as ⟨%F42, [%hF42 hFrm42]⟩
    iDestruct (E.deallocFn oldPqrPtr oldPqrCap pa6 sa6) with [#hctx] as #hde42
    td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block oldPqrPtr oldPqrCap pa6 sa6 m.freeStackNeed)
    iSplitL [hoUnAll hoBlk hheap]
    · td_call_dsimp freeBlockNoRefundSpec
      iSplit; · exact ⟨rfl, hold_nz⟩
      iFrame
    · iClear hde42; td_call_dsimp freeBlockNoRefundSpec
      iIntros hheap
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_42
      iDestruct (hF42) with [hFrm42] as [[[[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hspP] hu20] hrs2] hoCap] hoPtr] hoLen] hlik] hrik] hu292a] hu332] hu348] hu356] h740] hu756] hu764] h948_16] h964] hu972] hspBack] houtBlk] houtPt] houtUn] hstate] hret]
      iApply (hblk43); iFrame

private theorem td_blk67_to_83_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrState : List (BitVec 8))
    (spqrCap ctLen pa6 sa6 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hfmt : pops.allowAllocFormat)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6) :
    let errAtom := if ctLen = 0 ∨ ctLen % 16 ≠ 0 then aesDecBadLenErrAtom else aesDecFailedErrAtom
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
      ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 656 ∗
      ptsToU64 (ab 0 + 948#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (ab 0 + 956#64) .full (pl.atomAddr errAtom.id) ∗
      ptsToU64 (ab 0 + 964#64) .full (BitVec.ofNat 64 errAtom.bytes.length) ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗
      m.Heap pa6 sa6 ∗
      (∀ₛ pa' sa' : Nat, ⌜pa6 - pops.callPhys ≤ pa' ∧ sa6 - pops.callSlots ≤ sa'⌝ -∗
        (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 67
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr] tailPost := by
  intro errAtom
  iStart as [#hctx [hsret [hmt [hu4 [hspP [hu20 [hrs2 [hpqr [hlik [hrik [hu292 [h948 [h956 [h964 [hu972 [hspBack [hheap hret]]]]]]]]]]]]]]]]]
  have herr_len : errAtom.bytes.length = if ctLen = 0 ∨ ctLen % 16 ≠ 0 then 51 else 17 := by
    dsimp only [errAtom]; split <;> decide
  have herr_ne_nil : errAtom.bytes ≠ [] := by
    intro h; rw [h] at herr_len; simp at herr_len; split at herr_len <;> omega
  have herr_ctx : ctx ⊢ ptsTo (pl.atomAddr errAtom.id) .discarded errAtom.bytes := by
    dsimp only [errAtom]; split
    · exact E.aesBadLen
    · exact E.aesFailed
  have hsym29 : (tdCfg pl m pops).symAddr 29 = pl.symAddr maxLogLevelFilterSym := rfl
  have hsym44 : (tdCfg pl m pops).symAddr 44 =
      pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id := BitVec.add_zero _
  have hsym45 : (tdCfg pl m pops).symAddr 45 = pl.atomAddr str1_1_off89Atom.id := BitVec.add_zero _
  have hsym51 : (tdCfg pl m pops).symAddr 51 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id := BitVec.add_zero _
  iCombine hsret hmt hu4 hspP hu20 hrs2 hpqr hlik hrik hu292 h948 h964 hu972 hspBack hheap hret as hS67
  iDestruct (hide_hyp) with [hS67] as ⟨%S67, [%hS67 hS67]⟩
  dsimp only [ptsToU64]
  wp_steps; wp_branch herrz
  · iDestruct (E.maxLogOff) with [#hctx] as #hlog0
    dsimp only [ptsToU64]
    wp_steps; rw [hsym29]; wp_steps; wp_branch hlog
    · iDestruct (hS67) with [hS67] as [[[[[[[[[[[[[[[hsret hmt] hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292] h948] h964] hu972] hspBack] hheap] hret]
      iDestruct (u_split_l (ab 0), 292, [40, 8, 8, 24, 576]) with [hu292] as [hu292a [h332a [h340a [hu348 hu372_576]]]]
      iCombine hsret hmt hu4 hspP hu20 hrs2 hpqr hlik hrik hu292a hu348 hu372_576 h948 h956 h964 hu972 hspBack hheap hret as hS82
      iDestruct (hide_hyp) with [hS82] as ⟨%S82, [%hS82 hS82]⟩
      wp_steps
      iApply (td_storePair64_split (ab 0 + 332#64) (ab 0 + 340#64) (by rfl) (ab_add (ab 0) (a := 332) (b := 8) (c := 340) rfl).symm)
      iFrame [h332a h340a]; iIntros [h332a h340a]
      wp_steps
      iDestruct (hS82) with [hS82] as [[[[[[[[[[[[[[[[[[hsret hmt] hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292a] hu348] hu372_576] h948] h956] h964] hu972] hspBack] hheap] hret]
      iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 332#64) .full (leBytes64 p)) hsym51)) with [h332a] as h332a
      iCombine h332a h340a as h332_16
      iDestruct (Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 332) (b := 340) (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id) (BitVec.zeroExtend 64 35#32) rfl)) with [h332_16] as h332_16
      iMaterialize hu348 as ⟨%pad24, %hpad24, hpad24p⟩
      let t40 := (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id) ++ leBytes64 (BitVec.zeroExtend 64 35#32)) ++ pad24
      have ht40 : t40.length = 40 := by simp [t40, leBytes64, hpad24]
      iCombine h332_16 hpad24p as ht40p
      iDestruct (Entails.of_eq (ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, hpad24]) : _ = ptsTo (ab 0 + 332#64) .full t40)) with [ht40p] as ht40p
      iMod (ptsToU32_to_uninit (ab 0) msgType32) with [hmt] as r0
      iCombine r0 hu4 as hu0_12
      iDestruct (u_merge_l0 (ab 0), 4, [8]) with [hu0_12] as hu0_12
      iMod (u_reclaim8 _ _) with [h948] as r948
      iMod (u_reclaim8 _ _) with [h956] as r956
      iMod (u_reclaim8 _ _) with [h964] as r964
      iCombine hu372_576 r948 r956 r964 hu972 as hu372_1008
      iDestruct (u_merge_l (ab 0), 372, [576, 8, 8, 8, 408]) with [hu372_1008] as hu372_1008
      have htag20 : ((0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64) - 4#64 = speTagBaseWord + 20#64 := by decide
      iDestruct (spe_copy_wand m.Block sretPtr 20 t40 hsret48 (by decide) ht40) as hwand20
      wp_branch hspnz
      · have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspnz
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 20#64)
          tr rs2 spqrState t40 spqrCap pa6 sa6 ht40 hspqr_le hspqr_nz hspqr_bnd
        simp only [hcnz, ↓reduceIte] at hf ⊢
        iDestruct hspBack as [hspBs [hspUn hspBlk]]
        rw [htag20]; iApply (hf); dsimp only [ptsToU64]; iFrame
        iIntros [hpoll [hheap hall]]
        iSpecialize hret with pa6; iSpecialize hret with sa6; iApply hret
        iSplit; · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
        iFrame
      · have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspnz)
        wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_83
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 20#64)
          tr rs2 spqrState t40 spqrCap pa6 sa6 ht40 hspqr_le hspqr_nz hspqr_bnd
        simp only [hc0, ↓reduceIte] at hf ⊢
        rw [htag20]; iApply (hf); dsimp only [ptsToU64]; iFrame
        iIntros [hpoll [hheap hall]]
        iSpecialize hret with pa6; iSpecialize hret with sa6; iApply hret
        iSplit; · exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
        iFrame
    · exfalso; revert hlog; decide
  · iDestruct (hS67) with [hS67] as [[[[[[[[[[[[[[[hsret hmt] hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292] h948] h964] hu972] hspBack] hheap] hret]
    iDestruct (herr_ctx) with [#hctx] as #herrP
    iPure herrP with (ptsTo_va_bound herr_ne_nil) as %herr_va
    have hlim_va : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    iDestruct (u_split_l (ab 0), 292, [40, 24, 1, 15, 8, 8, 560]) with [hu292] as [hu292a [hu332 [hu356 [hu357 [h372a [h380a hu388]]]]]]
    iDestruct (u_split_l (ab 0), 972, [24, 8, 8, 368]) with [hu972] as [hu972a [hu996 [hu1004 hu1012]]]
    iCombine hsret hmt hu4 hspP hu20 hrs2 hpqr hlik hrik hu292a hu332 hu356 hu357 hu388 h948 h956 hu972a hu1012 hspBack hheap hret as hS68
    iDestruct (hide_hyp) with [hS68] as ⟨%S68, [%hS68 hS68]⟩
    dsimp only [ptsToU64]
    wp_steps
    iApply (td_storePair64_split (ab 0 + 372#64) (ab 0 + 380#64) (by rfl) (ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl).symm)
    iFrame [h372a h380a]; iIntros [h372a h380a]
    wp_steps
    iDestruct (hS68) with [hS68] as [[[[[[[[[[[[[[[[[[[[hsret hmt] hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292a] hu332] hu356] hu357] hu388] h948] h956] hu972a] hu1012] hspBack] hheap] hret]
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 380#64) .full (leBytes64 p)) hsym44)) with [h380a] as h380a
    iCombine h372a h380a as h372_16
    iDestruct (Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 372) (b := 380) (ab 0 + 996#64)
      (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id) rfl)) with [h372_16] as h372_16
    iCombine hu996 hu1004 as h996_16
    iDestruct (Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 996) (b := 1004) (pl.atomAddr errAtom.id)
      (BitVec.ofNat 64 errAtom.bytes.length) rfl)) with [h996_16] as h996_16
    iCombine hsret hmt hu4 hspP hu20 hrs2 hpqr hlik hrik hu292a hu356 hu357 hu388 h948 h956 h964 hu972a hu1012 hspBack hret as hFrm68
    iDestruct (hide_hyp) with [hFrm68] as ⟨%F68, [%hF68 hFrm68]⟩
    iDestruct (E.fmtStrFn (pl.atomAddr str1_1_off89Atom.id) (ab 0 + 372#64) (ab 0 + 996#64)
      (pl.atomAddr errAtom.id)
      (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id)
      (ab 0 + 332#64) .full .discarded errAtom.bytes pa6 sa6 rfl hfmt) with [#hctx] as #hfmtFn
    td_call_sret 20, 2, 0, (allocFmtFormatInnerStrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off89Atom.id)
      (ab 0 + 372#64) (ab 0 + 996#64) (pl.atomAddr errAtom.id)
      (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id)
      (ab 0 + 332#64) .full .discarded errAtom.bytes pa6 sa6 pops.callPhys pops.callSlots pops.callStack)
    iSplitL [hu332 h372_16 h996_16 hheap]
    · td_call_dsimp allocFmtFormatInnerStrSpec
      iSplit
      · exact ⟨hsym45, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 16) (by omega),
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 996) (len := 16) (by omega),
          by simpa using herrz, by omega, by rw [herr_len]; split <;> omega,
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 332) (len := 24) (by omega),
          Or.inl rfl, hpa6, hsa6⟩
      · iFrame
    · iClear hfmtFn; td_call_dsimp allocFmtFormatInnerStrSpec
      iIntros ⟨%fmtBs, %pa7, %sa7, [%hp7 [hfmtVec [h372_16 [h996_16 [_herrOut hheap]]]]]⟩
      rcases hp7 with ⟨hpa7, hsa7⟩
      iDestruct (hF68) with [hFrm68] as [[[[[[[[[[[[[[[[[[[hsret hmt] hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292a] hu356] hu357] hu388] h948] h956] h964] hu972a] hu1012] hspBack] hret]
      iCombine hsret hu4 hspP hu20 hrs2 hpqr hlik hrik hu292a hfmtVec hu357 h372_16 hu388 h948 h956 h964 hu972a h996_16 hu1012 hspBack hheap hret as hS68b
      iDestruct (hide_hyp) with [hS68b] as ⟨%S68b, [%hS68b hS68b]⟩
      dsimp only [ptsToU32]
      wp_steps
      iDestruct (hS68b) with [hS68b] as [[[[[[[[[[[[[[[[[[[[[hsret hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292a] hfmtVec] hu357] h372_16] hu388] h948] h956] h964] hu972a] h996_16] hu1012] hspBack] hheap] hret]
      iMaterialize hu357 as ⟨%pad15, %hpad15, hpad15p⟩
      iCombine hu356 hpad15p as h356_16
      iDestruct (Entails.of_eq (ptsTo_join_step (by simp) (by simp [hpad15]) :
        _ = ptsTo (ab 0 + 356#64) .full (msgType32.truncate 8 :: pad15))) with [h356_16] as h356_16
      iCombine hfmtVec h356_16 as hspeIn
      have hspe24 := spe_withString_wand m.Block (ab 0 + 332#64) sretPtr 24 fmtBs (msgType32.truncate 8 :: pad15)
        hsret48 (by decide) (by simp [hpad15])
      rw [ab_add (ab 0) (a := 332) (b := 24) (c := 356) rfl] at hspe24
      iDestruct (hspe24) with [hspeIn] as ⟨%t40, [%ht40 [ht40p hwand24]]⟩
      iMod (u_reclaim4 _ _) with [hmt] as r0
      iCombine r0 hu4 as hu0_12
      iDestruct (u_merge_l0 (ab 0), 4, [8]) with [hu0_12] as hu0_12
      have h16_372 : (leBytes64 (ab 0 + 996#64) ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id)).length = 16 := by simp [leBytes64]
      have h16_996 : (leBytes64 (pl.atomAddr errAtom.id) ++ leBytes64 (BitVec.ofNat 64 errAtom.bytes.length)).length = 16 := by simp [leBytes64]
      iMod (ptsTo_reclaim_len 16 h16_372) with [h372_16] as r372
      iMod (u_reclaim8 _ _) with [h948] as r948
      iMod (u_reclaim8 _ _) with [h956] as r956
      iMod (u_reclaim8 _ _) with [h964] as r964
      iMod (ptsTo_reclaim_len 16 h16_996) with [h996_16] as r996
      iCombine r372 hu388 r948 r956 r964 hu972a r996 hu1012 as hu372_1008
      iDestruct (u_merge_l (ab 0), 372, [16, 560, 8, 8, 8, 24, 16, 368]) with [hu372_1008] as hu372_1008
      have htag24 : (0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 = speTagBaseWord + 24#64 := by decide
      wp_branch hspnz
      · have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspnz
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
          tr rs2 spqrState t40 spqrCap pa7 sa7 ht40 hspqr_le hspqr_nz hspqr_bnd
        simp only [hcnz, ↓reduceIte] at hf ⊢
        iDestruct hspBack as [hspBs [hspUn hspBlk]]
        rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame
        iIntros [hpoll [hheap hall]]
        iSpecialize hret with pa7; iSpecialize hret with sa7; iApply hret
        iSplit; · exact ⟨hpa7, hsa7⟩
        iFrame
      · have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspnz)
        wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_69
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
          tr rs2 spqrState t40 spqrCap pa7 sa7 ht40 hspqr_le hspqr_nz hspqr_bnd
        simp only [hc0, ↓reduceIte] at hf ⊢
        rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame
        iIntros [hpoll [hheap hall]]
        iSpecialize hret with pa7; iSpecialize hret with sa7; iApply hret
        iSplit; · exact ⟨hpa7, hsa7⟩
        iFrame

private theorem td_blk40_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr spqrPtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (sd1 : ProtoSessionData)
    (sm : SignalMessage) (spqrState : List (BitVec 8)) (spqrCap : Nat) (mks : MessageKeys)
    (pa5 sa5 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hfmt : pops.allowAllocFormat)
    (hpa5 : pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa5)
    (hsa5 : pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa5) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
      ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 960 ∗
      ptsTo (ab 0 + 1252#64) .full (keyToBytes32 mks.cipherKey) ∗
      ptsToUninit (ab 0 + 1284#64) 32 ∗
      ptsTo (ab 0 + 1316#64) .full (blockToBytesLE mks.iv) ∗
      ptsToUninit (ab 0 + 1332#64) 48 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      AesHwStorageInv pl ∗ m.Heap pa5 sa5 ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = none ∧
            pa5 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa5 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt ∧
            pa5 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa5 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrState } sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 40
      [.i64 smPtr, .i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.ofNat 64 spqrState.length), .i64 sretPtr, .i64 statePtr] tailPost := by
  iStart as [#hctx [hsret [hmt [hu4 [hspP [hu20 [hrs2 [hpqr [hlik [hrik [hu292 [hckey [hu1284 [hiv [hu1332 [hspBack [hstate [hctBox [haesHw [hheap hk]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K40, [%hK40 hk]⟩
  iDestruct (expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) with [hctBox] as
    ⟨%ctPtr, [%hctP [hctH0 [hctH1 [hctBs hctWand]]]]⟩
  rcases hctP with ⟨hct63, _, hct_lt⟩
  iDestruct (u_split_l (ab 0), 292, [656, 24, 280]) with [hu292] as [hu292_656 [hu948 hu972_280]]
  iCombine hsret hmt hu4 hspP hu20 hrs2 hpqr hlik hrik hu292_656 hu972_280 hu1284 hu1332 hspBack hstate hctWand hk as hFrm40
  iDestruct (hide_hyp) with [hFrm40] as ⟨%F40, [%hF40 hFrm40]⟩
  dsimp only [ptsToU64]
  wp_steps
  iApply (td_loadPair64 dqSm (smPtr + 0x18#64) (smPtr + BitVec.ofNat 64 (24 + 8))
    (bs1 := leBytes64 ctPtr) (bs2 := leBytes64 (BitVec.ofNat 64 sm.ciphertext.length))
    (by rfl) (by bv_omega) (by simp [leBytes64]) (by simp [leBytes64]))
  iFrame [hctH0 hctH1]; iIntros [hctH0 hctH1]
  wp_steps
  iDestruct (E.aesDecFn (ab 0 + 948#64) ctPtr (ab 0 + 1252#64) (ab 0 + 1316#64) dqSm .full .full
    sm.ciphertext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa5 sa5) with [#hctx] as #haesFn
  td_call_sret 19, 6, 0, (aes256CbcDecryptSpec pl m.Heap m.Block (ab 0 + 948#64) ctPtr (ab 0 + 1252#64)
    (ab 0 + 1316#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv)
    MAX_MALLOC_REQ pa5 sa5 m.mallocStackNeed m.freeStackNeed pops.callStack)
  iSplitL [hu948 hctBs hckey hiv haesHw hheap]
  · td_call_dsimp aes256CbcDecryptSpec
    iSplit
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [keyToBytes32], by simp [blockToBytesLE],
        hct63, hsm_ct, hct_lt, by omega, by omega⟩
    · iFrame
  · iClear haesFn; td_call_dsimp aes256CbcDecryptSpec
    iIntros ⟨%pa6, %sa6, [%hp6 [haesRes [hctBs [hckey [hiv [haesHw hheap]]]]]]⟩
    rcases hp6 with ⟨hpa6, hsa6⟩
    iDestruct (hF40) with [hFrm40] as [[[[[[[[[[[[[[[[hsret hmt] hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292_656] hu972_280] hu1284] hu1332] hspBack] hstate] hctWand] hk]
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p dqSm (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)))
      (by bv_omega : smPtr + BitVec.ofNat 64 (24 + 8) = smPtr + 0x18#64 + 8#64))) with [hctH1] as hctH1
    iCombine hctH1 hctBs as hctTail; iCombine hctH0 hctTail as hctIn
    iApplyWand hctWand hctIn as hctBox
    have hckey32 : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
    have hiv16 : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
    iMod (ptsTo_reclaim_len 32 hckey32) with [hckey] as r1252
    iMod (ptsTo_reclaim_len 16 hiv16) with [hiv] as r1316
    iCombine hu972_280 r1252 hu1284 r1316 hu1332 as hu972_408
    iDestruct (u_merge_l (ab 0), 972, [280, 32, 32, 16, 48]) with [hu972_408] as hu972_408
    dsimp only [AesCbcDecResultOwn]
    cases haes : aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
    | none =>
      dsimp only
      let errAtom := if sm.ciphertext.length = 0 ∨ sm.ciphertext.length % 16 ≠ 0
        then aesDecBadLenErrAtom else aesDecFailedErrAtom
      have herr_ptr_eq : (if sm.ciphertext.length = 0 ∨ sm.ciphertext.length % 16 ≠ 0
          then (pl.atomAddr aesDecBadLenErrAtom.id, 51#64)
          else (pl.atomAddr aesDecFailedErrAtom.id, 17#64)) =
          (pl.atomAddr errAtom.id, BitVec.ofNat 64 errAtom.bytes.length) := by
        dsimp only [errAtom]; split <;> rfl
      rw [herr_ptr_eq]; dsimp only
      iDestruct haesRes as [h948 [h956 h964]]
      iDestruct (ptsToU64_ab_add (ab 0) (a := 948) (b := 8) (c := 956) rfl) with [h956] as h956
      iDestruct (ptsToU64_ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl) with [h964] as h964
      iCombine hsret hmt hu4 hspP hu20 hrs2 hpqr hlik hrik hu292_656 h956 h964 hu972_408 hspBack hstate hctBox haesHw hheap hk as hS40n
      iDestruct (hide_hyp) with [hS40n] as ⟨%S40n, [%hS40n hS40n]⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hneg1
      · iDestruct (hS40n) with [hS40n] as [[[[[[[[[[[[[[[[[[hsret hmt] hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292_656] h956] h964] hu972_408] hspBack] hstate] hctBox] haesHw] hheap] hk]
        iApply (td_blk67_to_83_ok E ab retPost tailPost hab msgType32 sretPtr spqrPtr tr rs2 spqrState
          spqrCap sm.ciphertext.length pa6 sa6 hsret48 hspqr_le hspqr_63 hspqr_nz hspqr_bnd hfmt (by omega) (by omega))
        dsimp only [ptsToU64]; iFrame
        iIntros %pa' %sa' %hp' [hpoll [hheap hall]]
        iDestruct (Entails.trans hK40 sepAnd_fst) with [hk] as hret_err
        iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
        iSplit; · exact ⟨haes, by omega, by omega⟩
        iFrame
      · exfalso; revert hneg1; decide
    | some pt =>
      dsimp only
      iDestruct haesRes as ⟨%outPtr, [%houtP [h948 [h956 [h964 [houtBlk [houtPt houtUn]]]]]]⟩
      rcases houtP with ⟨hout_nz, hpt_lt⟩
      iDestruct (ptsToU64_ab_add (ab 0) (a := 948) (b := 8) (c := 956) rfl) with [h956] as h956
      iDestruct (ptsToU64_ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl) with [h964] as h964
      iCombine hsret hmt hu4 hspP hu20 hrs2 hpqr hlik hrik hu292_656 h956 h964 hu972_408 hspBack houtBlk houtPt houtUn hstate hctBox haesHw hheap hk as hS40s
      iDestruct (hide_hyp) with [hS40s] as ⟨%S40s, [%hS40s hS40s]⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hneg1
      · exfalso
        have : BitVec.ofNat 64 sm.ciphertext.length + 1#64 = 0#64 := by
          simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hneg1; bv_omega
        have hne0 := ofNat64_add_one_ne_zero hct63
        simp [this] at hne0
      · iDestruct (hS40s) with [hS40s] as [[[[[[[[[[[[[[[[[[[[[hsret hmt] hu4] hspP] hu20] hrs2] hpqr] hlik] hrik] hu292_656] h956] h964] hu972_408] hspBack] houtBlk] houtPt] houtUn] hstate] hctBox] haesHw] hheap] hk]
        iMod (ptsToU32_to_uninit (ab 0) msgType32) with [hmt] as r0
        iCombine r0 hu4 as hu0_12
        iDestruct (u_merge_l0 (ab 0), 4, [8]) with [hu0_12] as hu0_12
        iApply (td_blk41_to_43_ok E ab retPost tailPost hab sretPtr statePtr spqrPtr outPtr tr rs2 sd1
          spqrState pt spqrCap sm.ciphertext.length pa6 sa6 hsret48 hct63 hout_nz hpt_lt
          hspqr_le hspqr_63 hspqr_nz hspqr_bnd (by omega) (by omega))
        dsimp only [ptsToU64]; iFrame
        iIntros ⟨%pa', %sa', [%hp' [hpoll [hstate [hheap hall]]]]⟩
        iDestruct (Entails.trans hK40 sepAnd_snd) with [hk] as hret_ok
        iSpecialize hret_ok with pt; iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'; iApply hret_ok
        iSplit; · exact ⟨haes, by omega, by omega⟩
        iFrame

private theorem td_blk56_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (sretPtr spqrPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrState : List (BitVec 8))
    (spqrCap pa5 sa5 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hpa5 : mallocPhysCost 23 ≤ pa5) (hsa5 : mallocSlotsCost 23 ≤ sa5) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗
      ptsTo (ab 0 + 12#64) .full (leBytes64 spqrPtr) ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 1008 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗
      m.Heap pa5 sa5 ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗
        m.Heap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ∗
        ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 56
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr] tailPost := by
  iStart as [#hctx [hsret [hmt [r4 [h12 [r20 [hrs2 [hpqr [hlik [hrik [hu292_80 [hu372_1008 [hspBack [hheap hret]]]]]]]]]]]]]]
  have hsym42 : (tdCfg pl m pops).symAddr 42 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId := BitVec.add_zero _
  iCombine hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 hu372_1008 hspBack hret as hFrm56
  iDestruct (hide_hyp) with [hFrm56] as ⟨%F56, [%hF56 hFrm56]⟩
  wp_steps
  iDestruct (E.noAllocShimFn) with [#hctx] as #hshim
  td_call 2, 0, 0, rustNoAllocShimSpec
  iSplitL []; · td_call_dsimp rustNoAllocShimSpec; iPureIntro
  iClear hshim; td_call_dsimp rustNoAllocShimSpec; iIntros _
  wp_steps
  iDestruct (E.allocFn 23 1 pa5 sa5) with [#hctx] as #hal56
  td_call 0, 2, 1, (tdAllocSpec m.Heap m.Block 23 1 pa5 sa5 m.mallocStackNeed)
  iSplitL [hheap]
  · td_call_dsimp tdAllocSpec
    iSplit; · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hpa5, hsa5⟩
    iExact hheap
  · iClear hal56; td_call_dsimp tdAllocSpec
    iIntros %buf23 [%hbufP [hbufUn [hbufBlk hheap]]]
    rcases hbufP with ⟨hbuf_nz, _, hbuf_bnd⟩
    wp_steps; wp_branch hbufz
    · exfalso; rw [beq_iff_eq] at hbufz; exact hbuf_nz hbufz
    · iDestruct (hF56) with [hFrm56] as [[[[[[[[[[[[hsret hmt] r4] h12] r20] hrs2] hpqr] hlik] hrik] hu292_80] hu372_1008] hspBack] hret]
      let bs23 := lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes
      have hbs23 : bs23.length = 23 := by decide
      have h23_16 : (bs23.take 16).length = 16 := by simp [hbs23]
      have h23_8 : (bs23.drop 15).length = 8 := by simp [hbs23]
      iDestruct (E.rodata5) with [#hctx] as #hrod5
      have hrod_lo : ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded bs23 ⊢
          ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded (bs23.take 16) := by
        rw [ptsTo_split2 (bs := bs23) (n := 16) (by omega) (by omega)]; iStart as [h _]; iExact h
      have hrod_hi : ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded bs23 ⊢
          ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId + 15#64) .discarded (bs23.drop 15) := by
        rw [ptsTo_split2 (bs := bs23) (n := 15) (by omega) (by omega)]; iStart as [_ h]; iExact h
      iDestruct (hrod_lo) with [#hrod5] as #hrodLo
      iDestruct (hrod_hi) with [#hrod5] as #hrodHi
      iDestruct (u_split_l (ab 0), 292, [40, 8, 8, 8, 1, 15]) with [hu292_80] as [hu292a [hu332 [hu340 [hu348 [hu356 hu357]]]]]
      iDestruct (u_split_ab0 (p := buf23) (k := 23) (m := 16) (n := 7) rfl) with [hbufUn] as [hbuf16 hbuf7]
      iCombine hsret r4 h12 r20 hrs2 hpqr hlik hrik hu292a hu357 hu372_1008 hspBack hbufBlk hheap hret as hS57
      iDestruct (hide_hyp) with [hS57] as ⟨%S57, [%hS57 hS57]⟩
      wp_steps; rw [hsym42]; wp_steps
      iApply (td_storePair64_split (ab 0 + 332#64) (ab 0 + 340#64) (by rfl) (ab_add (ab 0) (a := 332) (b := 8) (c := 340) rfl).symm)
      iFrame [hu332 hu340]; iIntros [h332a h340a]
      wp_steps
      iDestruct (ptsTo_of_w128 h23_16) with [hbuf16] as hbuf16
      iDestruct (Entails.of_eq (ptsTo_split2 (p := buf23) (bs := bs23.take 16) (n := 15) (by omega) (by omega))) with [hbuf16] as [hbuf15 hbufB15]
      iMod (ptsTo_reclaim_len 1 (by simp [hbs23] : ((bs23.take 16).drop 15).length = 1)) with [hbufB15] as hbuf1u
      iCombine hbuf1u hbuf7 as hbuf8u
      iDestruct (u_merge_l buf23, 15, [1, 7]) with [hbuf8u] as hbuf8u
      dsimp only [ptsToU32]
      wp_steps
      iDestruct (hS57) with [hS57] as [[[[[[[[[[[[[[hsret r4] h12] r20] hrs2] hpqr] hlik] hrik] hu292a] hu357] hu372_1008] hspBack] hbufBlk] hheap] hret]
      iCombine hbuf15 hbuf8u as hbufFull
      iDestruct (Entails.of_eq (by
        rw [leBytes64_word64_exact h23_8, List.take_take, Nat.min_eq_left (by decide),
            ptsTo_join_step (by simp [hbs23]) (by simp [hbs23]), List.take_append_drop] :
        (ptsTo buf23 .full ((bs23.take 16).take 15) ∗ ptsTo (buf23 + 15#64) .full (leBytes64 (word64OfBytesLE (bs23.drop 15) 0))) =
        ptsTo buf23 .full bs23)) with [hbufFull] as hbufFull
      have hv23 : ((((ptsTo (ab 0 + 332#64) .full (leBytes64 (BitVec.zeroExtend 64 23#32)) ∗
          ptsTo (ab 0 + 340#64) .full (leBytes64 buf23)) ∗
          ptsTo (ab 0 + 348#64) .full (leBytes64 (BitVec.zeroExtend 64 23#32))) ∗
          ptsTo buf23 .full bs23) ∗ m.Block buf23 23) ⊢ RustVecU8Own m.Block (ab 0 + 332#64) .full bs23 := by
        iStart as [[[[h0 h1] h2] hbs] hblk]
        dsimp only [RustVecU8Own, ptsToU64]
        iExists 23, buf23
        iSplit; · exact ⟨ab0_off_bound hab (off := 332) (len := 24) (by omega), by omega, by decide, hbuf_nz, hbuf_bnd⟩
        simp only [hbs23, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj, OfNat.ofNat_ne_zero, ↓reduceIte,
          ab_add (ab 0) (a := 332) (b := 8) (c := 340) rfl, ab_add (ab 0) (a := 332) (b := 16) (c := 348) rfl,
          show BitVec.zeroExtend 64 23#32 = 23#64 from rfl]
        iFrame
      iCombine h332a h340a hu348 hbufFull hbufBlk as hv23In
      iDestruct (hv23) with [hv23In] as hv23Out
      iMaterialize hu357 as ⟨%pad15, %hpad15, hpad15p⟩
      iCombine hu356 hpad15p as h356_16
      iDestruct (Entails.of_eq (ptsTo_join_step (by simp) (by simp [hpad15]) :
        _ = ptsTo (ab 0 + 356#64) .full (msgType32.truncate 8 :: pad15))) with [h356_16] as h356_16
      iCombine hv23Out h356_16 as hspeIn
      have hspe24 := spe_withString_wand m.Block (ab 0 + 332#64) sretPtr 24 bs23 (msgType32.truncate 8 :: pad15)
        hsret48 (by decide) (by simp [hpad15])
      rw [ab_add (ab 0) (a := 332) (b := 24) (c := 356) rfl] at hspe24
      iDestruct (hspe24) with [hspeIn] as ⟨%t40, [%ht40 [ht40p hwand24]]⟩
      iMod (u_reclaim4 _ _) with [hmt] as r0
      iCombine r0 r4 as hu0_12
      iDestruct (u_merge_l0 (ab 0), 4, [8]) with [hu0_12] as hu0_12
      have htag24 : (0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 = speTagBaseWord + 24#64 := by decide
      wp_branch hspz
      · have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspz)
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
          tr rs2 spqrState t40 spqrCap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ht40 hspqr_le hspqr_nz hspqr_bnd
        simp only [hc0, ↓reduceIte] at hf ⊢
        rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame
      · have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspz
        have hf := td_spqr_err_finish E ab retPost tailPost hab sretPtr spqrPtr (speTagBaseWord + 24#64)
          tr rs2 spqrState t40 spqrCap (pa5 - mallocPhysCost 23) (sa5 - mallocSlotsCost 23) ht40 hspqr_le hspqr_nz hspqr_bnd
        simp only [hcnz, ↓reduceIte] at hf ⊢
        iDestruct hspBack as [hspBs [hspUn hspBlk]]
        rw [htag24]; iApply (hf); dsimp only [ptsToU64]; iFrame

private theorem td_blk38_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr spqrPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (mkgCap : Nat) (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8))
    (spqrOut : Recv) (spqrCap : Nat) (salt : CryptoGames.HKDF.Salt) (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61) (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0))
    (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3))
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa3) :
    let mks := evalMkgGenerateKeys F (.seed mkg) salt
    let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 784 ∗
      ptsTo (ab 0 + 1076#64) .full q0 ∗ ptsTo (ab 0 + 1092#64) .full q1 ∗
      ptsTo (ab 0 + 1108#64) .full q2 ∗ ptsTo (ab 0 + 1124#64) .full q3 ∗
      ptsToUninit (ab 0 + 1140#64) 112 ∗
      ptsToU64 (ab 0 + 1252#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToU64 (ab 0 + 1260#64) .full spqrPtr ∗
      ptsToU64 (ab 0 + 1268#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
      OptVecU8Own m.Block (ab 0 + 1276#64) .full spqrOut.key ∗
      ptsToUninit (ab 0 + 1300#64) 80 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
        m.Block spqrPtr spqrCap) ∗
      (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
        m.Block mkgPtr mkgCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      AesHwStorageInv pl ∗ m.Heap pa3 sa3 ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜(pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false ∨
              aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = none) ∧
            pa3 - (2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa3 - (2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
            aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt ∧
            pa3 - (2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa3 - (2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 38
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 mkgPtr,
       .i64 smPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro mks serAddrs
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0p [hq1p [hq2p [hq3p [hu1140 [h1252 [h1260 [h1268 [hpqOpt [hu1300 [hspBack [hmkgBack [hstate [hsAddr [hrAddr [hsmUnp [haesHw [hheap hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K38, [%hK38 hk]⟩
  have hsm_pack : SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ⊢ SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
    dsimp only [SignalMessageOwn, SmUnpacked]
    refine Entails.trans ?_ (sepExists_intro _ smPad)
    exact pure_sepConj_intro_left ⟨hsm120, hsmPad⟩ Entails.rfl
  iDestruct (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1276#64) (ab 0 + 836#64)
    (ab0_off_bound hab (off := 836) (len := 24) (by omega))) with [hpqOpt] as ⟨%pq24, [%hpq24 [hpq24p hpqWand]]⟩
  have hpq16l : (pq24.take 16).length = 16 := by simp [hpq24]
  have hpq8l : (pq24.drop 16).length = 8 := by simp [hpq24]
  iDestruct (Entails.of_eq (by
    rw [ptsTo_split2 (p := ab 0 + 1276#64) (bs := pq24) (n := 16) (by omega) (by omega),
        ab_add (ab 0) (a := 1276) (b := 16) (c := 1292) rfl, ← leBytes64_word64_exact hpq8l])) with [hpq24p] as [hpqLo hpqHi]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (word64OfBytesLE (pq24.drop 16) 0)))
    (by decide : 1292#64 = BitVec.ofNat 64 (1380 + 18446744073709551528)))) with [hpqHi] as hpqHi
  iDestruct (u_split_l (ab 0), 292, [80, 4, 4, 8, 8, 16, 16, 16, 16, 376, 16, 8, 216]) with [hu292] as
    [hu292_80 [hu372 [hu376 [h380a [h388a [hu396 [hu412 [hu428 [hu444 [hu460 [hu836 [hu852 hu860]]]]]]]]]]]]
  iCombine hsret hmt hrecv hsender hrs2 hpqr hlik hrik hu292_80 hu460 hu860 hu1140 h1252 hu1300 hspBack hmkgBack hstate hsAddr hrAddr hsmUnp haesHw hheap hpqWand hk as hS38
  iDestruct (hide_hyp) with [hS38] as ⟨%S38, [%hS38 hS38]⟩
  dsimp only [ptsToU64]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1076#64) (ab 0 + 1092#64) (by rfl) (ab_add (ab 0) (a := 1076) (b := 16) (c := 1092) rfl).symm hq0 hq1)
  iFrame [hq0p hq1p]; iIntros [hq0p hq1p]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 1260#64) (ab 0 + 1268#64)
    (bs1 := leBytes64 spqrPtr) (bs2 := leBytes64 (BitVec.ofNat 64 spqrOut.state.length))
    (congrArg (ab 0 + ·) (by decide : 1260#64 = BitVec.ofNat 64 (1380 + 18446744073709551496)))
    (ab_add (ab 0) (a := 1260) (b := 8) (c := 1268) rfl).symm (by simp [leBytes64]) (by simp [leBytes64]))
  iFrame [h1260 h1268]; iIntros [h1260 h1268]
  wp_steps
  iApply (td_loadPairQ .full (ab 0 + 1108#64) (ab 0 + 1124#64) (by rfl) (ab_add (ab 0) (a := 1108) (b := 16) (c := 1124) rfl).symm hq2 hq3)
  iFrame [hq2p hq3p]; iIntros [hq2p hq3p]
  wp_steps
  iApply (td_storePair64_split (ab 0 + 380#64) (ab 0 + 388#64) (by rfl) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm)
  iFrame [h380a h388a]; iIntros [h380a h388a]
  wp_steps
  iDestruct (hS38) with [hS38] as [[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] hsender] hrs2] hpqr] hlik] hrik] hu292_80] hu460] hu860] hu1140] h1252] hu1300] hspBack] hmkgBack] hstate] hsAddr] hrAddr] hsmUnp] haesHw] hheap] hpqWand] hk]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 160) = 836#64 from rfl))) with [hu836] as h836
  iDestruct (ptsTo_of_w128 hpq16l) with [h836] as h836
  iCombine h836 hu852 as hpqDst
  iDestruct (Entails.of_eq (by
    rw [leBytes64_word64_exact hpq8l, ptsTo_join_step (by rw [hpq16l]; bv_omega) (by omega), List.take_append_drop])) with [hpqDst] as hpqDst
  iApplyWand hpqWand hpqDst as hpqAt836
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 24) = 396#64 from rfl))) with [hu396] as h396
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 40) = 412#64 from rfl))) with [hu412] as h412
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 56) = 428#64 from rfl))) with [hu428] as h428
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (372 + 72) = 444#64 from rfl))) with [hu444] as h444
  iDestruct (ptsTo_of_w128 hq0) with [h396] as h396
  iDestruct (ptsTo_of_w128 hq1) with [h412] as h412
  iDestruct (ptsTo_of_w128 hq2) with [h428] as h428
  iDestruct (ptsTo_of_w128 hq3) with [h444] as h444
  have hmkgPack :
      ((((((((ptsTo (ab 0 + 372#64) .full (leBytes32 1#32) ∗
          ptsTo (ab 0 + 376#64) .full (leBytes32 (word32OfBytesLE pad4 0))) ∗
          ptsTo (ab 0 + 380#64) .full (leBytes64 (BitVec.ofNat 64 mkgCap))) ∗
          ptsTo (ab 0 + 388#64) .full (leBytes64 mkgPtr)) ∗
          ptsTo (ab 0 + 396#64) .full q0) ∗ ptsTo (ab 0 + 412#64) .full q1) ∗
          ptsTo (ab 0 + 428#64) .full q2) ∗ ptsTo (ab 0 + 444#64) .full q3) ∗
          (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
            ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗ m.Block mkgPtr mkgCap)) ⊢
      MessageKeyGenValOwn m.Block (ab 0 + 372#64) .full (.seed mkg) := by
    iStart as [[[[[[[[h372 h376] h380] h388] h396] h412] h428] h444] hback]
    iCombine h428 h444 as h428444; iCombine h412 h428444 as h412444; iCombine h396 h412444 as h396444
    iDestruct (Entails.of_eq hsp_mkg64.symm) with [h396444] as [h396L [h404C h408T]]
    iDestruct (Entails.of_eq hp4_eq.symm) with [h376] as h376
    dsimp only [MessageKeyGenValOwn, ptsToU32, ptsToU64]
    iExists pad4, tail52
    iSplit; · exact ⟨ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 372) (len := 88) (by omega), hp4, ht52⟩
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 mkgPtr)) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm)) with [h388] as h388
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 mkg.seed.length))) (ab_add (ab 0) (a := 380) (b := 16) (c := 396) rfl).symm)) with [h396L] as h396L
    iCombine h380 h388 h396L hback as hvIn
    iDestruct (pack_rustVecU8_at m.Block (ab 0 + 380#64) mkgPtr mkgCap mkg.seed
      (ab0_off_bound hab (off := 380) (len := 24) (by omega)) hmkg_le hmkg_63 hmkg_nz hmkg_bnd) with [hvIn] as hvOut
    rw [ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl, ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl,
        ab_add (ab 0) (a := 372) (b := 32) (c := 404) rfl, ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl]
    iFrame
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 372#64) .full (leBytes32 w)) (show (BitVec.zeroExtend 64 1#32).truncate 32 = 1#32 by decide))) with [hu372] as hu372
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 376#64) .full (leBytes32 w)) (zext64_trunc32 (word32OfBytesLE pad4 0)))) with [hu376] as hu376
  iCombine hu372 hu376 h380a h388a h396 h412 h428 h444 hmkgBack as hmkgIn
  iDestruct (hmkgPack) with [hmkgIn] as hmkgVal
  iMod (ptsTo_reclaim_len 16 hq0) with [hq0p] as r1076
  iMod (ptsTo_reclaim_len 16 hq1) with [hq1p] as r1092
  iMod (ptsTo_reclaim_len 16 hq2) with [hq2p] as r1108
  iMod (ptsTo_reclaim_len 16 hq3) with [hq3p] as r1124
  iCombine hu860 r1076 r1092 r1108 r1124 hu1140 as hu860_392
  iDestruct (u_merge_l (ab 0), 860, [216, 16, 16, 16, 16, 112]) with [hu860_392] as hu860_392
  iMod (u_reclaim8 _ _) with [h1252] as r1252
  iMod (u_reclaim8 _ _) with [h1260] as r1260
  iMod (u_reclaim8 _ _) with [h1268] as r1268
  iMod (ptsTo_reclaim_len 16 hpq16l) with [hpqLo] as r1276
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _)
    (by decide : BitVec.ofNat 64 (1380 + 18446744073709551528) = 1292#64))) with [hpqHi] as hpqHi
  iMod (u_reclaim8 _ _) with [hpqHi] as r1292
  iCombine r1252 r1260 r1268 r1276 r1292 hu1300 as hu1252_128
  iDestruct (u_merge_l (ab 0), 1252, [8, 8, 8, 16, 8, 80]) with [hu1252_128] as hu1252_128
  iDestruct (u_split_l (ab 0), 1252, [84, 44]) with [hu1252_128] as [hu1252_84 hu1336_44]
  iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_80 hu460 hu860_392 hu1336_44 hspBack hstate hsAddr hrAddr hsmUnp haesHw hk as hFrm18
  iDestruct (hide_hyp) with [hFrm18] as ⟨%F18, [%hF18 hFrm18]⟩
  iDestruct (E.mkgGenFn (ab 0 + 372#64) (ab 0 + 836#64) (ab 0 + 1252#64) (.seed mkg) spqrOut.key salt pa3 sa3 hvm) with [#hctx] as #hmkgFn
  td_call_sret 18, 2, 0, (mkgGenerateKeysSpec F m.Heap m.Block (ab 0 + 372#64) (ab 0 + 836#64)
    (ab 0 + 1252#64) (.seed mkg) spqrOut.key salt pa3 sa3 pops.callStack)
  iSplitL [hu1252_84 hmkgVal hpqAt836 hheap]
  · td_call_dsimp mkgGenerateKeysSpec
    iSplit
    · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 88) (by omega),
        ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 836) (len := 24) (by omega),
        ab0_off_bound hab (off := 1252) (len := 84) (by omega),
        hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact hmkg_seed_lt)⟩
    · iFrame
  · iClear hmkgFn; td_call_dsimp mkgGenerateKeysSpec
    iIntros ⟨%pa4, %sa4, [%hp4 [hmksAt [hu372_88 [hu836_24 hheap]]]]⟩
    rcases hp4 with ⟨hpa4, hsa4⟩
    iDestruct (hF18) with [hFrm18] as [[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_80] hu460] hu860_392] hu1336_44] hspBack] hstate] hsAddr] hrAddr] hsmUnp] haesHw] hk]
    dsimp only [MessageKeysAt]
    iDestruct hmksAt as [%_hmkB [hckey [hmack [hiv hmctr]]]]
    iDestruct (ptsTo_ab_add (ab 0) (a := 1252) (b := 32) (c := 1284) rfl) with [hmack] as hmack
    iDestruct (ptsTo_ab_add (ab 0) (a := 1252) (b := 64) (c := 1316) rfl) with [hiv] as hiv
    iDestruct (ptsToU32_ab_add (ab 0) (a := 1252) (b := 80) (c := 1332) rfl) with [hmctr] as hmctr
    iDestruct (u_split_l (ab 0), 372, [48, 40]) with [hu372_88] as [hu372_48 hu420_40]
    iCombine hsret hmt h12 hrs2 hpqr hlik hrik hu292_80 hu372_48 hu420_40 hu460 hu836_24 hu860_392 hckey hmack hiv hmctr hu1336_44 hspBack hstate hsAddr hrAddr hsmUnp haesHw hheap hk as hS38b
    iDestruct (hide_hyp) with [hS38b] as ⟨%S38b, [%hS38b hS38b]⟩
    dsimp only [ptsToU64]
    wp_steps
    iDestruct (hS38b) with [hS38b] as [[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] h12] hrs2] hpqr] hlik] hrik] hu292_80] hu372_48] hu420_40] hu460] hu836_24] hu860_392] hckey] hmack] hiv] hmctr] hu1336_44] hspBack] hstate] hsAddr] hrAddr] hsmUnp] haesHw] hheap] hk]
    iDestruct (hsm_pack) with [hsmUnp] as hsmOwn
    have hser_some : serAddrs ≠ none := by
      have hs := serializeProtocolAddresses_isSome senderDev32 recipientDev32 hsnd_sid hrcp_sid
      intro hn; simp [serAddrs, hn] at hs
    iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hu292_80 hu420_40 hu460 hu836_24 hu860_392 hckey hiv hmctr hu1336_44 hspBack hstate haesHw hk as hFrm17
    iDestruct (hide_hyp) with [hFrm17] as ⟨%F17, [%hF17 hFrm17]⟩
    iDestruct (E.verifyMacFn (ab 0 + 372#64) smPtr senderPtr receiverPtr (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 1284#64)
      dqSm .full .full .full sm smAddrs
      (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
      serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 hvm
      (fun _ => ⟨dqS, dqR, senderName, recipientName, senderDev32, recipientDev32, rfl, rfl⟩)) with [#hctx] as #hvmFn
    td_call_sret 17, 7, 0, (signalMessageVerifyMacSpec F m.Heap m.Block (ab 0 + 372#64) smPtr senderPtr receiverPtr
      (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 1284#64) dqSm .full .full .full sm smAddrs
      (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
      serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4 pops.callPhys pops.callSlots pops.callStack
      pops.verifyMacEval)
    iSplitL [hu372_48 hsmOwn hsAddr hrAddr hrik hlik hmack hheap]
    · td_call_dsimp signalMessageVerifyMacSpec
      iSplit
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 48) (by omega),
          ab0_off_bound hab (off := 1284) (len := 32) (by omega),
          hsm_ser_lo, hsm_ser_hi, hsm_addrs,
          ⟨fun h0 => absurd h0 hsender_nz, fun hn => absurd hn hser_some⟩,
          by omega, by omega⟩
      · iFrame
    · iClear hvmFn; td_call_dsimp signalMessageVerifyMacSpec
      iIntros ⟨%pa5, %sa5, [%hp5 [hvmRes [hsmOwn [[hsAddr hrAddr] [hrik [hlik [hmack hheap]]]]]]]⟩
      rcases hp5 with ⟨hpa5, hsa5⟩
      iDestruct (hF17) with [hFrm17] as [[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hu292_80] hu420_40] hu460] hu836_24] hu860_392] hckey] hiv] hmctr] hu1336_44] hspBack] hstate] haesHw] hk]
      iMod (u_reclaim8 _ _) with [hrecv] as r4
      iMod (u_reclaim8 _ _) with [hsender] as r20
      iMod (ptsTo_reclaim_len 32 (by simp [keyToBytes32] : (keyToBytes32 mks.macKey).length = 32)) with [hmack] as r1284
      iMod (ptsToU32_to_uninit (ab 0 + 1332#64) mks.counter) with [hmctr] as r1332
      iCombine r1332 hu1336_44 as hu1332_48
      iDestruct (u_merge_l (ab 0), 1332, [4, 44]) with [hu1332_48] as hu1332_48
      cases hmac : pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
        iDestruct hvmRes as ⟨%macPad, [%hmacP [h372w [h380b h381p]]]⟩
        rcases hmacP with ⟨_, _, hmacPad⟩
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl) with [h380b] as h380b
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 9) (c := 381) rfl) with [h381p] as h381p
        iCombine hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 h381p hu420_40 hu460 hu836_24 hu860_392 hckey r1284 hiv hu1332_48 hspBack hstate hsAddr hrAddr hsmOwn haesHw hheap hk as hS38f
        iDestruct (hide_hyp) with [hS38f] as ⟨%S38f, [%hS38f hS38f]⟩
        dsimp only [ptsToU64, ptsToU8]
        wp_steps; wp_branch hne_mac
        · exfalso
          simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, Protocol.DefsLayout.resultOkNeg2Word] at hne_mac
          exact absurd hne_mac (by decide)
        · wp_steps; wp_branch hbit0
          · iDestruct (hS38f) with [hS38f] as [[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] r4] h12] r20] hrs2] hpqr] hlik] hrik] hu292_80] h381p] hu420_40] hu460] hu836_24] hu860_392] hckey] r1284] hiv] hu1332_48] hspBack] hstate] hsAddr] hrAddr] hsmOwn] haesHw] hheap] hk]
            iMod (u_reclaim8 _ _) with [h372w] as r372
            iMod (u_reclaim1 _ _) with [h380b] as r380
            iMod (ptsTo_reclaim_len 39 hmacPad) with [h381p] as r381
            iMod (ptsTo_reclaim_len 32 (by simp [keyToBytes32] : (keyToBytes32 mks.cipherKey).length = 32)) with [hckey] as r1252
            iMod (ptsTo_reclaim_len 16 (by simp [blockToBytesLE] : (blockToBytesLE mks.iv).length = 16)) with [hiv] as r1316
            iCombine r372 r380 r381 hu420_40 hu460 hu836_24 hu860_392 r1252 r1284 r1316 hu1332_48 as hu372_1008
            iDestruct (u_merge_l (ab 0), 372, [8, 1, 39, 40, 376, 24, 392, 32, 32, 16, 48]) with [hu372_1008] as hu372_1008
            iApply (td_blk56_ok E ab retPost tailPost hab msgType32 sretPtr spqrPtr tr rs2 spqrOut.state spqrCap pa5 sa5
              hsret48 hspqr_le hspqr_63 hspqr_nz hspqr_bnd (by omega) (by omega))
            iFrame
            iIntros [hpoll [hheap hall]]
            iDestruct (Entails.trans hK38 sepAnd_fst) with [hk] as hret_err
            iSpecialize hret_err with (pa5 - mallocPhysCost 23)
            iSpecialize hret_err with (sa5 - mallocSlotsCost 23); iApply hret_err
            iSplit; · exact ⟨Or.inl hmac, by omega, by omega⟩
            iFrame
          · exfalso; revert hbit0; decide
      | true =>
        simp only [↓reduceIte, ResultNeg2AnyErrOwn]
        iDestruct hvmRes as ⟨%macPad, [%hmacP [h372w [h380b h381p]]]⟩
        rcases hmacP with ⟨_, _, hmacPad⟩
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl) with [h380b] as h380b
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 9) (c := 381) rfl) with [h381p] as h381p
        iCombine hsret hmt r4 h12 r20 hrs2 hpqr hlik hrik hu292_80 h381p hu420_40 hu460 hu836_24 hu860_392 hckey r1284 hiv hu1332_48 hspBack hstate hsAddr hrAddr hsmOwn haesHw hheap hk as hS38t
        iDestruct (hide_hyp) with [hS38t] as ⟨%S38t, [%hS38t hS38t]⟩
        dsimp only [ptsToU64, ptsToU8]
        wp_steps; wp_branch hne_mac
        · exfalso
          simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, Protocol.DefsLayout.resultOkNeg2Word] at hne_mac
          exact absurd hne_mac (by decide)
        · wp_steps; wp_branch hbit0
          · exfalso; revert hbit0; decide
          · iDestruct (hS38t) with [hS38t] as [[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] r4] h12] r20] hrs2] hpqr] hlik] hrik] hu292_80] h381p] hu420_40] hu460] hu836_24] hu860_392] hckey] r1284] hiv] hu1332_48] hspBack] hstate] hsAddr] hrAddr] hsmOwn] haesHw] hheap] hk]
            iMod (u_reclaim8 _ _) with [h372w] as r372
            iMod (u_reclaim1 _ _) with [h380b] as r380
            iMod (ptsTo_reclaim_len 39 hmacPad) with [h381p] as r381
            iCombine hu292_80 r372 r380 r381 hu420_40 hu460 hu836_24 hu860_392 as hu292_960
            iDestruct (u_merge_l (ab 0), 292, [80, 8, 1, 39, 40, 376, 24, 392]) with [hu292_960] as hu292_960
            dsimp only [SignalMessageOwn]
            iDestruct hsmOwn as ⟨%smP7, [%hsmP7P [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]]⟩
            iApply (td_blk40_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr spqrPtr dqSm
              tr rs2 sd1 sm spqrOut.state spqrCap mks pa5 sa5 hsret48 hsm_ct hspqr_le hspqr_63 hspqr_nz hspqr_bnd hfmt
              (by omega) (by omega))
            dsimp only [ptsToU64]; iFrame
            iSplit
            · iIntros %pa' %sa' %haesN [hpoll [hstate [hsmCt [haesHw [hheap hall]]]]]
              iDestruct (Entails.trans hK38 sepAnd_fst) with [hk] as hret_err
              iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
              iSplit; · exact ⟨Or.inr haesN.1, by omega, by omega⟩
              dsimp only [SignalMessageOwn]; iFrame; iExists smP7; iSplit; · exact hsmP7P
              iFrame
            · iIntros %pt %pa' %sa' %haesS [hpoll [hstate [hsmCt [haesHw [hheap hall]]]]]
              iDestruct (Entails.trans hK38 sepAnd_snd) with [hk] as hret_ok
              iSpecialize hret_ok with pt; iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'; iApply hret_ok
              iSplit; · exact ⟨hmac, haesS.1, by omega, by omega⟩
              dsimp only [SignalMessageOwn]; iFrame; iExists smP7; iSplit; · exact hsmP7P
              iFrame

private theorem td_blk60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (sretPtr receiverPtr senderPtr mkgPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (mkgSeed fmtBs t16 : List (BitVec 8)) (tag mkgCap pa4 sa4 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (ht16 : t16.length = 16)
    (hmkg_le : mkgSeed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63) (hmkg_nz : mkgPtr ≠ 0#64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 88 ∗
      RustVecU8Own m.Block (ab 0 + 380#64) .full fmtBs ∗
      ptsTo (ab 0 + 404#64) .full t16 ∗
      ptsToUninit (ab 0 + 420#64) 960 ∗
      (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkgSeed ∗
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkgSeed.length) (mkgCap - mkgSeed.length) ∗
        m.Block mkgPtr mkgCap) ∗
      m.Heap pa4 sa4 ∗
      ((PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa4 sa4 ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 60
      [.i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr,
       .i64 (speTagBaseWord + BitVec.ofNat 64 tag), .i64 mkgPtr] tailPost := by
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hfmt [ht16p [hu420 [hmkgBack [hheap hret]]]]]]]]]]]]]]]]
  iCombine hfmt ht16p as hspeIn
  have hspe := spe_withString_wand m.Block (ab 0 + 380#64) sretPtr tag fmtBs t16 hsret48 htag ht16
  rw [ab_add (ab 0) (a := 380) (b := 24) (c := 404) rfl] at hspe
  iDestruct (hspe) with [hspeIn] as ⟨%t40, [%ht40 [ht40p hwand]]⟩
  have ht0l : (t40.take 8).length = 8 := by simp [ht40]
  have ht1l : ((t40.drop 8).take 8).length = 8 := by simp [ht40]
  have ht2l : ((t40.drop 16).take 16).length = 16 := by simp [ht40]
  have ht3l : (t40.drop 32).length = 8 := by simp [ht40]
  have ht40_sp : ptsTo (ab 0 + 380#64) .full t40 =
      (ptsTo (ab 0 + 380#64) .full (leBytes64 (word64OfBytesLE (t40.take 8) 0)) ∗
       ptsTo (ab 0 + 388#64) .full (leBytes64 (word64OfBytesLE ((t40.drop 8).take 8) 0)) ∗
       ptsTo (ab 0 + 396#64) .full ((t40.drop 16).take 16) ∗
       ptsTo (ab 0 + 412#64) .full (leBytes64 (word64OfBytesLE (t40.drop 32) 0))) := by
    rw [leBytes64_word64_exact ht0l, leBytes64_word64_exact ht1l, leBytes64_word64_exact ht3l,
        ptsTo_split2 (p := ab 0 + 380#64) (bs := t40) (n := 8) (by omega) (by omega),
        ptsTo_split2 (bs := t40.drop 8) (n := 8) (by simp [ht40]) (by simp [ht40]),
        ptsTo_split2 (bs := (t40.drop 8).drop 8) (n := 16) (by simp [ht40]) (by simp [ht40])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  iDestruct (Entails.of_eq ht40_sp) with [ht40p] as [hb0 [hb1 [hb2 hb3]]]
  iDestruct (u_split_l (ab 0), 292, [40, 8, 8, 16, 8, 8]) with [hu292] as [hu292a [h332a [h340a [hu348 [hu364 hu372]]]]]
  iCombine hsret hmt hrecv hsender hrs2 hpqr hlik hrik hu292a hu372 hu420 hmkgBack hheap hwand hret as hS60
  iDestruct (hide_hyp) with [hS60] as ⟨%S60, [%hS60 hS60]⟩
  dsimp only [ptsToU64]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 380#64) (ab 0 + 388#64)
    (bs1 := leBytes64 (word64OfBytesLE (t40.take 8) 0))
    (bs2 := leBytes64 (word64OfBytesLE ((t40.drop 8).take 8) 0))
    (by rfl) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm (by simp [leBytes64]) (by simp [leBytes64]))
  iFrame [hb0 hb1]; iIntros [hb0 hb1]
  wp_steps
  iApply (td_storePair64_split (ab 0 + 332#64) (ab 0 + 340#64) (by rfl) (ab_add (ab 0) (a := 332) (b := 8) (c := 340) rfl).symm)
  iFrame [h332a h340a]; iIntros [h332a h340a]
  wp_steps; wp_branch hz1
  · exfalso; revert hz1; decide
  · iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (292 + 56) = 348#64 from rfl))) with [hu348] as h348
    iDestruct (ptsTo_of_w128 ht2l) with [h348] as h348
    iCombine h332a h340a h348 hu364 as ht40Dst
    have ht40_join :
        (((ptsTo (ab 0 + 332#64) .full (leBytes64 (word64OfBytesLE (t40.take 8) 0)) ∗
          ptsTo (ab 0 + 340#64) .full (leBytes64 (word64OfBytesLE ((t40.drop 8).take 8) 0))) ∗
          ptsTo (ab 0 + 348#64) .full ((t40.drop 16).take 16)) ∗
          ptsTo (ab 0 + 364#64) .full (leBytes64 (word64OfBytesLE (t40.drop 32) 0))) =
        ptsTo (ab 0 + 332#64) .full t40 := by
      rw [leBytes64_word64_exact ht0l, leBytes64_word64_exact ht1l, leBytes64_word64_exact ht3l,
          ptsTo_join_step (by simp [ht0l]) (by simp [ht0l, ht1l]),
          ptsTo_join_step (by simp [ht0l, ht1l]) (by simp [ht0l, ht1l, ht2l]),
          ptsTo_join_step (by simp [ht0l, ht1l, ht2l]) (by simp [ht0l, ht1l, ht2l, ht3l])]
      congr 1
      rw [List.append_assoc, List.append_assoc,
          show t40.drop 32 = (t40.drop 16).drop 16 by rw [List.drop_drop], List.take_append_drop,
          show t40.drop 16 = (t40.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop,
          List.take_append_drop]
    iDestruct (Entails.of_eq ht40_join) with [ht40Dst] as ht40Dst
    wp_steps
    iDestruct (hS60) with [hS60] as [[[[[[[[[[[[[[hsret hmt] hrecv] hsender] hrs2] hpqr] hlik] hrik] hu292a] hu372] hu420] hmkgBack] hheap] hwand] hret]
    iCombine hrs2 hpqr hlik hrik as htrP
    iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs [hu52 [hpqr hu228_64]]]
    iCombine hu228_64 hu292a as hu228_104
    iDestruct (u_merge_l (ab 0), 228, [64, 40]) with [hu228_104] as hu228_104
    iMod (u_reclaim8 _ _) with [hb0] as r380
    iMod (u_reclaim8 _ _) with [hb1] as r388
    iMod (ptsTo_reclaim_len 16 ht2l) with [hb2] as r396
    iMod (u_reclaim8 _ _) with [hb3] as r412
    iCombine hu372 r380 r388 r396 r412 hu420 as hu372_1008
    iDestruct (u_merge_l (ab 0), 372, [8, 8, 8, 16, 8, 960]) with [hu372_1008] as hu372_1008
    iMod (ptsToU32_to_uninit (ab 0) msgType32) with [hmt] as r0
    iMod (u_reclaim8 _ _) with [hrecv] as r4
    iMod (u_reclaim8 _ _) with [h12] as r12
    iMod (u_reclaim8 _ _) with [hsender] as r20
    iCombine r0 r4 r12 r20 as hu0_28
    iDestruct (u_merge_l0 (ab 0), 4, [8, 8, 8]) with [hu0_28] as hu0_28
    wp_branch hmkgz
    · have hc0 : mkgCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hmkgz)
      subst hc0; simp only [↓reduceIte]; iClear hmkgBack
      iApply (td_blk13_ok E ab retPost tailPost sretPtr (speTagBaseWord + BitVec.ofNat 64 tag) t40
        (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa4 sa4 ht40)
      iFrame
    · have hcnz : mkgCap ≠ 0 := by intro h0; subst h0; simp at hmkgz
      simp only [hcnz, ↓reduceIte]
      wp_steps; td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_62
      iDestruct hmkgBack as [hmBs [hmUn hmBlk]]
      iCombine hmBs hmUn as hmAll
      iMod (reclaim_vec_backing hmkg_le) with [hmAll] as hmUnAll
      iApply (td_blk63_ok E ab retPost tailPost sretPtr (speTagBaseWord + BitVec.ofNat 64 tag) mkgPtr mkgCap t40
        (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa4 sa4 ht40 hmkg_nz)
      iFrame

private theorem td_blk49_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (sretPtr receiverPtr senderPtr mkgPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (spqrErr : Error)
    (mkgSeed q0 q1 q2 q3 tail16 : List (BitVec 8)) (mkgCap pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (ht16 : tail16.length = 16)
    (hmkg_le : mkgSeed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63) (hmkg_nz : mkgPtr ≠ 0#64)
    (hlen_spqr : spqrErrLenOk spqrErr) (hfmt : pops.allowAllocFormat)
    (hpa3 : pops.callPhys ≤ pa3) (hsa3 : pops.callSlots ≤ sa3) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 784 ∗
      ptsTo (ab 0 + 1076#64) .full q0 ∗ ptsTo (ab 0 + 1092#64) .full q1 ∗
      ptsTo (ab 0 + 1108#64) .full q2 ∗ ptsTo (ab 0 + 1124#64) .full q3 ∗
      ptsToUninit (ab 0 + 1140#64) 112 ∗
      ptsToU64 (ab 0 + 1252#64) .full vecNoneNicheWord ∗
      SpqrErrorOwn (ab 0 + 1260#64) .full spqrErr ∗
      ptsTo (ab 0 + 1284#64) .full tail16 ∗
      ptsToUninit (ab 0 + 1300#64) 80 ∗
      (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkgSeed ∗
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkgSeed.length) (mkgCap - mkgSeed.length) ∗
        m.Block mkgPtr mkgCap) ∗
      m.Heap pa3 sa3 ∗
      (∀ₛ pa4 sa4 : Nat, ⌜pa3 - pops.callPhys ≤ pa4 ∧ sa3 - pops.callSlots ≤ sa4⌝ -∗
        (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa4 sa4 ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 49
      [.i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr, .i64 mkgPtr] tailPost := by
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0p [hq1p [hq2p [hq3p [hu1140 [h1252 [herr [ht16p [hu1300 [hmkgBack [hheap hret]]]]]]]]]]]]]]]]]]]]]]
  have hsym40 : (tdCfg pl m pops).symAddr 40 = pl.symAddr spqrErrorFmtSym := rfl
  have hsym41 : (tdCfg pl m pops).symAddr 41 = pl.atomAddr str1_1_off2faAtom.id := BitVec.add_zero _
  have hsym43 : (tdCfg pl m pops).symAddr 43 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id := BitVec.add_zero _
  have h16_916 : (leBytes64 (ab 0 + 996#64) ++ leBytes64 (pl.symAddr spqrErrorFmtSym)).length = 16 := by simp [leBytes64]
  have hrecl_spqr : SpqrErrorOwn (ab 0 + 996#64) .full spqrErr ⊢ |==> ptsToUninit (ab 0 + 996#64) 24 := by
    dsimp only [SpqrErrorOwn]
    refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨_, hbm⟩ => ?_
    exact Entails.trans (AtomSep.sepConj_elim_left _ _) (ptsTo_reclaim_len 24 hbm.1)
  iDestruct (expose_spqrErrorOwn_to (ab 0 + 1260#64) (ab 0 + 996#64) spqrErr
    (ab0_off_bound hab (off := 996) (len := 24) (by omega))) with [herr] as ⟨%ebs16, %ehi8, [%heP [he16 [he8 heWand]]]⟩
  rcases heP with ⟨hebs16, hehi8⟩
  iDestruct (ptsTo_ab_add (ab 0) (a := 1260) (b := 16) (c := 1276) rfl) with [he8] as he8
  iDestruct (Entails.of_eq (by rw [← leBytes64_word64_exact hehi8])) with [he8] as he8
  iDestruct (u_split_l (ab 0), 292, [88, 24, 16, 496, 8, 8, 64, 16, 8, 56]) with [hu292] as
    [hu292_88 [hu380 [hu404 [hu420_496 [hu916 [hu924 [hu932 [hu996 [hu1012 hu1020]]]]]]]]]
  iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_88 hu380 hu404 hu420_496 hu916 hu924 hu932 hu1020 hq0p hq1p hq2p hq3p hu1140 h1252 ht16p hu1300 hmkgBack hheap heWand hret as hS49
  iDestruct (hide_hyp) with [hS49] as ⟨%S49, [%hS49 hS49]⟩
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (948 + 48) = 996#64 from rfl))) with [hu996] as h996
  iDestruct (ptsTo_of_w128 hebs16) with [h996] as h996
  have he16_sp : ptsTo (ab 0 + 996#64) .full ebs16 = (ptsTo (ab 0 + 996#64) .full [ebs16.getD 0 0#8] ∗ ptsTo (ab 0 + 997#64) .full (ebs16.drop 1)) := by
    rw [ptsTo_split2 (p := ab 0 + 996#64) (bs := ebs16) (n := 1) (by omega) (by omega),
        ab_add (ab 0) (a := 996) (b := 1) (c := 997) rfl]
    have h0 : ebs16.take 1 = [ebs16.getD 0 0#8] := by simpa using list_take1_drop ebs16 0 0#8 (by omega)
    rw [h0]
  iDestruct (Entails.of_eq he16_sp) with [h996] as [h996b h997r]
  wp_steps
  iCombine h996b h997r as h996
  iDestruct (Entails.of_eq he16_sp.symm) with [h996] as h996
  iDestruct (Entails.of_eq (by rw [leBytes64_word64_exact hehi8, ← ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl])) with [hu1012] as h1012
  iDestruct (hS49) with [hS49] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_88] hu380] hu404] hu420_496] hu916] hu924] hu932] hu1020] hq0p] hq1p] hq2p] hq3p] hu1140] h1252] ht16p] hu1300] hmkgBack] hheap] heWand] hret]
  iCombine h996 h1012 as h996In
  iApplyWand heWand h996In as herr996
  iMod (ptsTo_reclaim_len 16 hq0) with [hq0p] as r1076
  iMod (ptsTo_reclaim_len 16 hq1) with [hq1p] as r1092
  iMod (ptsTo_reclaim_len 16 hq2) with [hq2p] as r1108
  iMod (ptsTo_reclaim_len 16 hq3) with [hq3p] as r1124
  iMod (ptsToU64_to_uninit (ab 0 + 1252#64) vecNoneNicheWord) with [h1252] as r1252
  iMod (ptsTo_reclaim_len 16 hebs16) with [he16] as r1260
  iMod (u_reclaim8 _ _) with [he8] as r1276
  iMod (ptsTo_reclaim_len 16 ht16) with [ht16p] as r1284
  iCombine hu1020 r1076 r1092 r1108 r1124 hu1140 r1252 r1260 r1276 r1284 hu1300 as hu1020_360
  iDestruct (u_merge_l (ab 0), 1020, [56, 16, 16, 16, 16, 112, 8, 16, 8, 16, 80]) with [hu1020_360] as hu1020_360
  wp_branch htag0
  · iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_88 hu380 hu404 hu420_496 hu932 herr996 hu1020_360 hmkgBack hheap hret as hS59
    iDestruct (hide_hyp) with [hS59] as ⟨%S59, [%hS59 hS59]⟩
    wp_steps
    iDestruct (hS59) with [hS59] as [[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_88] hu380] hu404] hu420_496] hu932] herr996] hu1020_360] hmkgBack] hheap] hret]
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 924#64) .full (leBytes64 p)) hsym40)) with [hu924] as h924
    iCombine hu916 h924 as h916_16
    iDestruct (Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 916) (b := 924) (ab 0 + 996#64) (pl.symAddr spqrErrorFmtSym) rfl)) with [h916_16] as h916_16
    iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_88 hu404 hu420_496 hu932 hu1020_360 hmkgBack hret as hFrm59
    iDestruct (hide_hyp) with [hFrm59] as ⟨%F59, [%hF59 hFrm59]⟩
    iDestruct (E.fmtErrFn (pl.atomAddr str1_1_off2faAtom.id) (ab 0 + 916#64) (ab 0 + 996#64) (ab 0 + 380#64) .full spqrErr pa3 sa3 (Or.inr rfl) hlen_spqr hfmt) with [#hctx] as #hfmtFn
    td_call_sret 20, 2, 0, (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off2faAtom.id)
      (ab 0 + 916#64) (ab 0 + 996#64) (ab 0 + 380#64) .full spqrErr pa3 sa3 pops.callPhys pops.callSlots pops.callStack)
    iSplitL [hu380 h916_16 herr996 hheap]
    · td_call_dsimp allocFmtFormatInnerErrSpec
      iSplit
      · exact ⟨hsym41, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 916) (len := 16) (by omega),
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 380) (len := 24) (by omega), hpa3, hsa3⟩
      · iFrame
    · iClear hfmtFn; td_call_dsimp allocFmtFormatInnerErrSpec
      iIntros ⟨%fmtBs, %pa4, %sa4, [%hp4 [hfmt [h916_16 [herr996 hheap]]]]⟩
      rcases hp4 with ⟨hpa4, hsa4⟩
      iDestruct (hF59) with [hFrm59] as [[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_88] hu404] hu420_496] hu932] hu1020_360] hmkgBack] hret]
      iDestruct (u_split_l (ab 0), 404, [8, 8]) with [hu404] as [h404a h412a]
      iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_88 hfmt hu420_496 h916_16 hu932 herr996 hu1020_360 hmkgBack hheap hret as hS59b
      iDestruct (hide_hyp) with [hS59b] as ⟨%S59b, [%hS59b hS59b]⟩
      wp_steps
      iApply (td_storePair64_split (ab 0 + 404#64) (ab 0 + 412#64) (by rfl) (ab_add (ab 0) (a := 404) (b := 8) (c := 412) rfl).symm)
      iFrame [h404a h412a]; iIntros [h404a h412a]
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_59
      iDestruct (hS59b) with [hS59b] as [[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_88] hfmt] hu420_496] h916_16] hu932] herr996] hu1020_360] hmkgBack] hheap] hret]
      iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 404#64) .full (leBytes64 p)) hsym43)) with [h404a] as h404a
      iCombine h404a h412a as h404_16
      iDestruct (Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 404) (b := 412)
        (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id) (BitVec.zeroExtend 64 7#32) rfl)) with [h404_16] as h404_16
      iMod (ptsTo_reclaim_len 16 h16_916) with [h916_16] as r916
      iMod (hrecl_spqr) with [herr996] as r996
      iCombine hu420_496 r916 hu932 r996 hu1020_360 as hu420_960
      iDestruct (u_merge_l (ab 0), 420, [496, 16, 64, 24, 360]) with [hu420_960] as hu420_960
      rw [show (0x8000000000000001#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 1 by decide]
      iApply (td_blk60_ok E ab retPost tailPost hab msgType32 sretPtr receiverPtr senderPtr mkgPtr
        tr rs2 mkgSeed fmtBs (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id) ++ leBytes64 (BitVec.zeroExtend 64 7#32))
        1 mkgCap pa4 sa4 hsret48 (by decide) (by simp [leBytes64]) hmkg_le hmkg_63 hmkg_nz)
      iFrame
      iIntros [hpoll [hheap hall]]
      iSpecialize hret with pa4; iSpecialize hret with sa4; iApply hret
      iSplit; · exact ⟨hpa4, hsa4⟩
      iFrame
  · iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_88 hu380 hu404 hu420_496 hu932 herr996 hu1020_360 hmkgBack hheap hret as hS50
    iDestruct (hide_hyp) with [hS50] as ⟨%S50, [%hS50 hS50]⟩
    wp_steps
    iDestruct (hS50) with [hS50] as [[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_88] hu380] hu404] hu420_496] hu932] herr996] hu1020_360] hmkgBack] hheap] hret]
    iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 924#64) .full (leBytes64 p)) hsym40)) with [hu924] as h924
    iCombine hu916 h924 as h916_16
    iDestruct (Entails.of_eq (ptsTo_ab_pair64 (ab 0) (a := 916) (b := 924) (ab 0 + 996#64) (pl.symAddr spqrErrorFmtSym) rfl)) with [h916_16] as h916_16
    iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292_88 hu404 hu420_496 hu932 hu1020_360 hmkgBack hret as hFrm50
    iDestruct (hide_hyp) with [hFrm50] as ⟨%F50, [%hF50 hFrm50]⟩
    iDestruct (E.fmtErrFn (pl.atomAddr str1_1_off2faAtom.id) (ab 0 + 916#64) (ab 0 + 996#64) (ab 0 + 380#64) .full spqrErr pa3 sa3 (Or.inr rfl) hlen_spqr hfmt) with [#hctx] as #hfmtFn
    td_call_sret 20, 2, 0, (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr str1_1_off2faAtom.id)
      (ab 0 + 916#64) (ab 0 + 996#64) (ab 0 + 380#64) .full spqrErr pa3 sa3 pops.callPhys pops.callSlots pops.callStack)
    iSplitL [hu380 h916_16 herr996 hheap]
    · td_call_dsimp allocFmtFormatInnerErrSpec
      iSplit
      · exact ⟨hsym41, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 916) (len := 16) (by omega),
          ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 380) (len := 24) (by omega), hpa3, hsa3⟩
      · iFrame
    · iClear hfmtFn; td_call_dsimp allocFmtFormatInnerErrSpec
      iIntros ⟨%fmtBs, %pa4, %sa4, [%hp4 [hfmt [h916_16 [herr996 hheap]]]]⟩
      rcases hp4 with ⟨hpa4, hsa4⟩
      iDestruct (hF50) with [hFrm50] as [[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_88] hu404] hu420_496] hu932] hu1020_360] hmkgBack] hret]
      iDestruct (u_split_l (ab 0), 404, [1, 15]) with [hu404] as [hu404a hu405]
      iCombine hsret hrecv h12 hsender hrs2 hpqr hlik hrik hu292_88 hfmt hu405 hu420_496 h916_16 hu932 herr996 hu1020_360 hmkgBack hheap hret as hS50b
      iDestruct (hide_hyp) with [hS50b] as ⟨%S50b, [%hS50b hS50b]⟩
      dsimp only [ptsToU32]
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_50
      iDestruct (hS50b) with [hS50b] as [[[[[[[[[[[[[[[[[[hsret hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292_88] hfmt] hu405] hu420_496] h916_16] hu932] herr996] hu1020_360] hmkgBack] hheap] hret]
      iMaterialize hu405 as ⟨%pad15, %hpad15, hpad15p⟩
      iCombine hu404a hpad15p as h404_16
      iDestruct (Entails.of_eq (ptsTo_join_step (by simp) (by simp [hpad15]) :
        _ = ptsTo (ab 0 + 404#64) .full (msgType32.truncate 8 :: pad15))) with [h404_16] as h404_16
      iMod (ptsTo_reclaim_len 16 h16_916) with [h916_16] as r916
      iMod (hrecl_spqr) with [herr996] as r996
      iCombine hu420_496 r916 hu932 r996 hu1020_360 as hu420_960
      iDestruct (u_merge_l (ab 0), 420, [496, 16, 64, 24, 360]) with [hu420_960] as hu420_960
      rw [show (0x18#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 = speTagBaseWord + BitVec.ofNat 64 24 by decide]
      iApply (td_blk60_ok E ab retPost tailPost hab msgType32 sretPtr receiverPtr senderPtr mkgPtr
        tr rs2 mkgSeed fmtBs (msgType32.truncate 8 :: pad15)
        24 mkgCap pa4 sa4 hsret48 (by decide) (by simp [hpad15]) hmkg_le hmkg_63 hmkg_nz)
      dsimp only [ptsToU32]; iFrame
      iIntros [hpoll [hheap hall]]
      iSpecialize hret with pa4; iSpecialize hret with sa4; iApply hret
      iSplit; · exact ⟨hpa4, hsa4⟩
      iFrame

private theorem td_blk37_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (smPtr sretPtr statePtr receiverPtr senderPtr mkgPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (mkgCap : Nat) (pad4 tail52 q0 q1 q2 q3 : List (BitVec 8))
    (pa2 sa2 : Nat) (stage34Panic : Bool)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgCap ≠ 0 → mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hq2 : q2.length = 16) (hq3 : q3.length = 16)
    (hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0))
    (hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
        ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3))
    (hpan_imp : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet).isPanic = true → stage34Panic = true)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa2) :
    let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 784 ∗
      ptsTo (ab 0 + 1076#64) .full q0 ∗ ptsTo (ab 0 + 1092#64) .full q1 ∗
      ptsTo (ab 0 + 1108#64) .full q2 ∗ ptsTo (ab 0 + 1124#64) .full q3 ∗
      ptsToUninit (ab 0 + 1140#64) 112 ∗
      ptsToUninit (ab 0 + 1252#64) 48 ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
      (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
        m.Block mkgPtr mkgCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜((∃ spqrErr, recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .error (.err spqrErr)) ∨
            ∃ spqrOut salt, recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
              recvKeyToSalt? spqrOut.key = some salt ∧
              let mks := evalMkgGenerateKeys F (.seed mkg) salt
              (pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false ∨
               aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                 (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = none)) ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)) (pa' sa' : Nat),
          ⌜recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
            recvKeyToSalt? spqrOut.key = some salt ∧
            let mks := evalMkgGenerateKeys F (.seed mkg) salt
            pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
            aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
              (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full
              { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 with
                pendingPreKey := none, pendingKyberPreKey := none } ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 37
      [.i64 smPtr, .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
       .i64 mkgPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro serAddrs
  iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0p [hq1p [hq2p [hq3p [hu1140 [hu1252 [hu1300 [hmkgBack [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K37, [%hK37 hk]⟩
  dsimp only [CliHwStorageInv, SmUnpacked]
  iDestruct hhw as [haesHw hspqrHw]
  iDestruct hsmUnp as [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]
  iCombine hsret hmt hrecv h12 hsender hrs2 hlik hrik hu292 hq0p hq1p hq2p hq3p hu1140 hu1300 hmkgBack hstate hsAddr hrAddr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p haesHw hk as hFrm37
  iDestruct (hide_hyp) with [hFrm37] as ⟨%F37, [%hF37 hFrm37]⟩
  wp_steps
  by_cases hterm : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet
  · by_cases hsp_pan : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet).isPanic = true
    · iDestruct (Entails.of_eq (by rw [hpan_imp hsp_pan]; simp only [↓reduceIte] :
        (if stage34Panic then abortPre else emp) = abortPre)) with [habort] as habort
      iDestruct (E.spqrPanicFn (ab 0 + 204#64) smPtr (ab 0 + 1252#64) .full dqSm tr.pqrState sm.pqRatchet pa2 sa2) with [#hctx] as #hspFn
      td_call_sret 3, 2, 0, (spqrRecvPanicSpec m F K pops abortPre (ab 0 + 204#64) smPtr (ab 0 + 1252#64)
        .full dqSm tr.pqrState sm.pqRatchet pa2 sa2)
      iSplitL [hu1252 hpqr hsmPqr hspqrHw hheap habort]
      · td_call_dsimp spqrRecvPanicSpec
        iSplit
        · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega),
            ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 204) (len := 24) (by omega),
            hsm_nz, hsm_al, by omega, ab0_off_ne_zero hab (off := 1252) (by omega),
            ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1252) (len := 48) (by omega),
            hpqr_len, hpqr_val, hsm_pqr, hsp_pan, hterm, by omega, by omega⟩
        · iFrame
      · iClear hspFn; td_call_dsimp spqrRecvPanicSpec; iIntros %hf; exact False.elim hf
    · have hsp_npan : !(recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet).isPanic = true := by
        cases hb : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet).isPanic
        · rfl
        · exact absurd hb hsp_pan
      iDestruct (E.spqrRecvFn (ab 0 + 204#64) smPtr (ab 0 + 1252#64) .full dqSm tr.pqrState sm.pqRatchet pa2 sa2) with [#hctx] as #hspFn
      td_call_sret 3, 2, 0, (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block
        (ab 0 + 204#64) smPtr (ab 0 + 1252#64) .full dqSm tr.pqrState sm.pqRatchet
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa2 sa2 pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)
      iSplitL [hu1252 hpqr hsmPqr hheap hspqrHw]
      · td_call_dsimp spqrRecvSpec
        iSplit
        · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega),
            ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 204) (len := 24) (by omega),
            hsm_nz, hsm_al, by omega, ab0_off_ne_zero hab (off := 1252) (by omega),
            ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1252) (len := 48) (by omega),
            hpqr_len, hpqr_val, hsm_pqr, hsp_npan, hterm, by omega, by omega⟩
        · iFrame
      · iClear hspFn; td_call_dsimp spqrRecvSpec
        iIntros ⟨%pa3, %sa3, [%hp3 [hspRes [hpqr [hsmPqr [hheap hspqrHw]]]]]⟩
        rcases hp3 with ⟨hpa3, hsa3⟩
        iDestruct (hF37) with [hFrm37] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hlik] hrik] hu292] hq0p] hq1p] hq2p] hq3p] hu1140] hu1300] hmkgBack] hstate] hsAddr] hrAddr] hsmCt] hsmSer] hsmPk] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] haesHw] hk]
        cases hrecv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
        | error serr =>
          cases serr with
          | panic _ => rw [hrecv] at hsp_npan; cases hsp_npan
          | err spqrErr =>
            dsimp only [SpqrRecvResultOwn]
            iDestruct hspRes as ⟨%tail16, [%ht16P [h1252 [herr ht16p]]]⟩
            rcases ht16P with ⟨_, ht16⟩
            iDestruct (Entails.of_eq (congrArg (fun p => SpqrErrorOwn p .full spqrErr) (ab_add (ab 0) (a := 1252) (b := 8) (c := 1260) rfl))) with [herr] as herr
            iDestruct (ptsTo_ab_add (ab 0) (a := 1252) (b := 32) (c := 1284) rfl) with [ht16p] as ht16p
            dsimp only [ptsToU64]
            iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 vecNoneNicheWord))
              (by decide : 1252#64 = BitVec.ofNat 64 (1380 + 18446744073709551488)))) with [h1252] as h1252
            iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292 hq0p hq1p hq2p hq3p hu1140 herr ht16p hu1300 hmkgBack hstate hsAddr hrAddr hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p haesHw hspqrHw hheap habort hk as hS37e
            iDestruct (hide_hyp) with [hS37e] as ⟨%S37e, [%hS37e hS37e]⟩
            wp_steps; wp_branch hneg1
            · iDestruct (hS37e) with [hS37e] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292] hq0p] hq1p] hq2p] hq3p] hu1140] herr] ht16p] hu1300] hmkgBack] hstate] hsAddr] hrAddr] hsmPqr] hsmCt] hsmSer] hsmPk] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] haesHw] hspqrHw] hheap] habort] hk]
              iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 vecNoneNicheWord))
                (by decide : BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64))) with [h1252] as h1252
              have hlen_spqr : spqrErrLenOk spqrErr := by
                revert hrecv
                cases spqrErr with
                | invalidParams msg => intro hr; exact False.elim (spqrRecv_not_invalidParams F K tr.pqrState sm.pqRatchet hr msg rfl)
                | _ => intro _; trivial
              iClear habort
              iApply (td_blk49_ok E ab retPost tailPost hab msgType32 sretPtr receiverPtr senderPtr mkgPtr
                tr rs2 spqrErr mkg.seed q0 q1 q2 q3 tail16 mkgCap pa3 sa3 hsret48 hq0 hq1 hq2 hq3 ht16
                hmkg_le hmkg_63 hmkg_nz hlen_spqr hfmt (by omega) (by omega))
              dsimp only [ptsToU64]; iFrame
              iIntros %pa4 %sa4 %hp4 [hpoll [hheap hall]]
              iDestruct (Entails.trans hK37 sepAnd_fst) with [hk] as hret_err
              iSpecialize hret_err with pa4; iSpecialize hret_err with sa4; iApply hret_err
              iSplit; · exact ⟨Or.inl ⟨spqrErr, hrecv⟩, by omega, by omega⟩
              dsimp only [CliHwStorageInv, SignalMessageOwn]; iFrame; iExists smPad; iSplit; · exact ⟨hsm120, hsmPad⟩
              iFrame
            · exfalso; revert hneg1; decide
        | ok spqrOut =>
          dsimp only [SpqrRecvResultOwn, RustVecU8Own]
          iDestruct hspRes as [%_hspB [⟨%spqrCap, %spqrPtr, [%hspP [h1252 [h1260 [h1268 hspBack]]]]⟩ hpqOpt]]
          rcases hspP with ⟨_, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
          iDestruct (Entails.of_eq (by simp only [↓reduceIte] :
            (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
              (if (Dfrac.full : Dfrac) = .full then
                ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap
               else emp)) =
            (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
              ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap))) with [hspBack] as hspBack
          iDestruct (ptsToU64_ab_add (ab 0) (a := 1252) (b := 8) (c := 1260) rfl) with [h1260] as h1260
          iDestruct (ptsToU64_ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl) with [h1268] as h1268
          iDestruct (Entails.of_eq (congrArg (fun p => OptVecU8Own m.Block p .full spqrOut.key)
            (ab_add (ab 0) (a := 1252) (b := 24) (c := 1276) rfl))) with [hpqOpt] as hpqOpt
          dsimp only [ptsToU64]
          iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
            (by decide : 1252#64 = BitVec.ofNat 64 (1380 + 18446744073709551488)))) with [h1252] as h1252
          iCombine hsret hmt hrecv h12 hsender hrs2 hpqr hlik hrik hu292 hq0p hq1p hq2p hq3p hu1140 h1260 h1268 hpqOpt hu1300 hspBack hmkgBack hstate hsAddr hrAddr hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p haesHw hspqrHw hheap habort hk as hS37o
          iDestruct (hide_hyp) with [hS37o] as ⟨%S37o, [%hS37o hS37o]⟩
          wp_steps; wp_branch hneg1
          · exfalso
            have : BitVec.ofNat 64 spqrCap + 1#64 = 0#64 := by
              simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hneg1; bv_omega
            have hne0 := ofNat64_add_one_ne_zero hspqr_63
            simp [this] at hne0
          · iDestruct (hS37o) with [hS37o] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hmt] hrecv] h12] hsender] hrs2] hpqr] hlik] hrik] hu292] hq0p] hq1p] hq2p] hq3p] hu1140] h1260] h1268] hpqOpt] hu1300] hspBack] hmkgBack] hstate] hsAddr] hrAddr] hsmPqr] hsmCt] hsmSer] hsmPk] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] haesHw] hspqrHw] hheap] habort] hk]
            iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full (leBytes64 (BitVec.ofNat 64 spqrCap)))
              (by decide : BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64))) with [h1252] as h1252
            iClear habort
            rcases Option.isSome_iff_exists.mp (recv_key_valid (spqrDeps F K) F tr.pqrState sm.pqRatchet hrecv) with ⟨salt, hsalt⟩
            iApply (td_blk38_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr receiverPtr senderPtr
              mkgPtr spqrPtr dqS dqR dqSm tr rs2 sd1 sm smAddrs smPad senderName senderDev32 recipientName recipientDev32
              mkg mkgCap pad4 tail52 q0 q1 q2 q3 spqrOut spqrCap salt pa3 sa3
              hsret48 hsender_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct hsnd_sid hrcp_sid hvm hfmt
              hmkg_seed_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz hmkg_bnd hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64
              hspqr_le hspqr_63 hspqr_nz (fun _ => hspqr_bnd) hsalt (by omega) (by omega))
            dsimp only [ptsToU64, SmUnpacked, RustVecU8Own]; iFrame
            iSplit
            · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [haesHw [hheap hall]]]]]]]
              iDestruct (Entails.trans hK37 sepAnd_fst) with [hk] as hret_err
              iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
              iSplit; · exact ⟨Or.inr ⟨spqrOut, salt, hrecv, hsalt, herrP.1⟩, by omega, by omega⟩
              dsimp only [CliHwStorageInv]; iFrame
            · iIntros %pt %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [haesHw [hheap hall]]]]]]]
              iDestruct (Entails.trans hK37 sepAnd_snd) with [hk] as hret_ok
              iSpecialize hret_ok with spqrOut; iSpecialize hret_ok with salt
              iSpecialize hret_ok with pt; iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'
              iApply hret_ok
              iSplit; · exact ⟨hrecv, hsalt, hokP.1, hokP.2.1, by omega, by omega⟩
              dsimp only [CliHwStorageInv]; iFrame
  · iDestruct (E.spqrStuckFn (ab 0 + 204#64) smPtr (ab 0 + 1252#64) .full dqSm tr.pqrState sm.pqRatchet pa2 sa2) with [#hctx] as #hspFn
    td_call_sret 3, 2, 0, (spqrRecvStuckSpec m pops (ab 0 + 204#64) smPtr (ab 0 + 1252#64)
      .full dqSm tr.pqrState sm.pqRatchet pa2 sa2)
    iSplitL [hu1252 hpqr hsmPqr hspqrHw hheap]
    · td_call_dsimp spqrRecvStuckSpec
      iSplit
      · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega),
          ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 204) (len := 24) (by omega),
          hsm_nz, hsm_al, by omega, ab0_off_ne_zero hab (off := 1252) (by omega),
          ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1252) (len := 48) (by omega),
          hpqr_len, hpqr_val, hsm_pqr, hspqr_term_ok.resolve_right hterm, hterm, by omega, by omega⟩
      · iFrame
    · iClear hspFn; td_call_dsimp spqrRecvStuckSpec; iIntros %hf; exact False.elim hf

private theorem td_blk35_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr fmtPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (fmtBytes pad4 tail52 : List (BitVec 8)) (fmtCap pa2 sa2 : Nat)
    (hcmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63) (hfmt_nz : fmtPtr ≠ 0#64)
    (hpa2 : pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa2)
    (hsa2 : pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa2) :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32).isPanic
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsTo (ab 0) .full (leBytes32 (msgType32.truncate 32)) ∗
      ptsTo (ab 0 + 4#64) .full (leBytes64 receiverPtr) ∗
      ptsTo (ab 0 + 12#64) .full (leBytes32 sm.counter) ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗
      ptsTo (ab 0 + 372#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 376#64) .full pad4 ∗
      RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 mkg.counter) ∗
      ptsTo (ab 0 + 408#64) .full tail52 ∗
      ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
      ptsToUninit (ab 0 + 728#64) 220 ∗
      ptsTo (ab 0 + 948#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap)) ∗
      ptsTo (ab 0 + 956#64) .full (leBytes64 fmtPtr) ∗
      ptsTo (ab 0 + 964#64) .full (leBytes64 (BitVec.ofNat 64 fmtBytes.length)) ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      ptsTo fmtPtr .full fmtBytes ∗
      (if fmtCap = 0 then emp else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap) ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32 = .err ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat),
          ⌜evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32 = .ok (pt, sd'') ∧
            pa2 - (pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa2 - (pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full sd'' ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 35
      [.i64 (BitVec.ofNat 64 fmtCap), .i64 smPtr, .i64 fmtPtr,
       .i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr, .i64 statePtr] tailPost := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrs2 [hpqr [hlik [hrik [hu292_80 [h372t [h376p [hmkgVec [h404c [h408p [hu460_232 [hu692 [hu728 [h948 [h956 [h964 [hu972 [hfmtBs [hfmtRest [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort2 hk]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K35, [%hK35 hk]⟩
  iDestruct (hide_hyp) with [hpqr] as ⟨%PQR, [%hPQR hpqr]⟩
  dsimp only [RustVecU8Own]
  iDestruct hmkgVec as ⟨%mkgCap, %mkgPtr, [%hmkgP [h380 [h388 [h396 hmkgBack]]]]⟩
  iDestruct (hPQR) with [hpqr] as hpqr
  rcases hmkgP with ⟨_, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
  iDestruct (Entails.of_eq (by simp only [↓reduceIte] :
    (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗ m.Block mkgPtr mkgCap
       else emp)) =
    (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
      ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗ m.Block mkgPtr mkgCap))) with [hmkgBack] as hmkgBack
  iDestruct (ptsToU64_ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl) with [h388] as h388
  iDestruct (ptsToU64_ab_add (ab 0) (a := 380) (b := 16) (c := 396) rfl) with [h396] as h396
  let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter ++ tail52.take 4
  let q1 := (tail52.drop 4).take 16
  let q2 := (tail52.drop 20).take 16
  let q3 := tail52.drop 36
  have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
  have hq1 : q1.length = 16 := by simp [q1, ht52]
  have hq2 : q2.length = 16 := by simp [q2, ht52]
  have hq3 : q3.length = 16 := by simp [q3, ht52]
  have hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := by
    dsimp only [ptsToU64, ptsToU32, q0, q1, q2, q3]
    rw [ptsTo_split2 (bs := tail52) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := tail52.drop 4) (n := 16) (by simp [ht52]) (by simp [ht52]),
        ptsTo_split2 (bs := (tail52.drop 4).drop 16) (n := 16) (by simp [ht52]) (by simp [ht52])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, ← sepConj_assoc]
    rw [ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, leBytes32]),
        ptsTo_join_step (by simp [leBytes64, leBytes32]) (by simp [leBytes64, leBytes32, ht52])]
  have hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 = ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) := by
    dsimp only [ptsToU32]; rw [leBytes32_word32_exact hp4]
  have hsp_mkg64' : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsTo (ab 0 + 404#64) .full (leBytes32 mkg.counter) ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := hsp_mkg64
  iCombine h404c h408p as h404_56; iCombine h396 h404_56 as h396_64
  iDestruct (Entails.of_eq hsp_mkg64') with [h396_64] as [hq0s [hq1s [hq2s hq3s]]]
  iDestruct (Entails.of_eq hp4_eq) with [h376p] as h376p
  iMod (u_reclaim4 _ _) with [hcnt] as r12
  iCombine r12 hu16 as hu12_8
  iDestruct (u_merge_l (ab 0), 12, [4, 4]) with [hu12_8] as hu12_8
  iDestruct (u_split_l (ab 0), 972, [104, 16, 16, 16, 16, 112, 16, 16, 96]) with [hu972] as
    [hu972_104 [hu1076 [hu1092 [hu1108 [hu1124 [hu1140 [hu1252 [hu1268 hu1284]]]]]]]]
  iCombine hsret hu0 hrecv hsender hrs2 hpqr hlik hrik hu292_80 h372t hu460_232 hu692 hu728 h948 h956 h964 hu972_104 hu1140 hu1284 hfmtBs hfmtRest hmkgBack hstate hsAddr hrAddr hsmUnp hhw hheap habort2 hk as hS35
  iDestruct (hide_hyp) with [hS35] as ⟨%S35, [%hS35 hS35]⟩
  dsimp only [ptsToU64, ptsToU32]
  wp_steps
  iApply (td_loadPair64 .full (ab 0 + 380#64) (ab 0 + 388#64)
    (bs1 := leBytes64 (BitVec.ofNat 64 mkgCap)) (bs2 := leBytes64 mkgPtr)
    (by rfl) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm (by simp [leBytes64]) (by simp [leBytes64]))
  iFrame [h380 h388]; iIntros [h380 h388]
  wp_steps
  iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm)
  iFrame [hu1252 hu1268]; iIntros [hu1252 hu1268]
  iDestruct (ptsTo_of_w128 hq0) with [hu1252] as hu1252
  iDestruct (ptsTo_of_w128 hq1) with [hu1268] as hu1268
  wp_step; wp_step; wp_step; wp_step; wp_step
  iApply (td_storePairQ_split (ab 0 + 1076#64) (ab 0 + 1092#64) (by rfl) (ab_add (ab 0) (a := 1076) (b := 16) (c := 1092) rfl).symm)
  iFrame [hu1076 hu1092]; iIntros [hq0d hq1d]
  iDestruct (ptsTo_of_w128 hq0) with [hq0d] as hq0d
  iDestruct (ptsTo_of_w128 hq1) with [hq1d] as hq1d
  wp_step; wp_step; wp_step
  iApply (td_storePairQ_split (ab 0 + 1108#64) (ab 0 + 1124#64) (by rfl) (ab_add (ab 0) (a := 1108) (b := 16) (c := 1124) rfl).symm)
  iFrame [hu1108 hu1124]; iIntros [hq2d hq3d]
  iDestruct (ptsTo_of_w128 hq2) with [hq2d] as hq2d
  iDestruct (ptsTo_of_w128 hq3) with [hq3d] as hq3d
  wp_steps
  iDestruct (hS35) with [hS35] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hrecv] hsender] hrs2] hpqr] hlik] hrik] hu292_80] h372t] hu460_232] hu692] hu728] h948] h956] h964] hu972_104] hu1140] hu1284] hfmtBs] hfmtRest] hmkgBack] hstate] hsAddr] hrAddr] hsmUnp] hhw] hheap] habort2] hk]
  iMod (u_reclaim4 _ _) with [h372t] as r372
  iMod (u_reclaim4 _ _) with [h376p] as r376
  iMod (u_reclaim8 _ _) with [h380] as r380
  iMod (u_reclaim8 _ _) with [h388] as r388
  iMod (ptsTo_reclaim_len 16 hq0) with [hq0s] as r396
  iMod (ptsTo_reclaim_len 16 hq1) with [hq1s] as r412
  iMod (ptsTo_reclaim_len 16 hq2) with [hq2s] as r428
  iMod (ptsTo_reclaim_len 16 hq3) with [hq3s] as r444
  iMod (u_reclaim8 _ _) with [h948] as r948
  iMod (u_reclaim8 _ _) with [h956] as r956
  iMod (u_reclaim8 _ _) with [h964] as r964
  iCombine hu292_80 r372 r376 r380 r388 r396 r412 r428 r444 hu460_232 hu692 hu728 r948 r956 r964 hu972_104 as hu292_784
  iDestruct (u_merge_l (ab 0), 292, [80, 4, 4, 8, 8, 16, 16, 16, 16, 232, 36, 220, 8, 8, 8, 104]) with [hu292_784] as hu292_784
  iMod (ptsTo_reclaim_len 16 hq0) with [hu1252] as r1252
  iMod (ptsTo_reclaim_len 16 hq1) with [hu1268] as r1268
  iCombine r1252 r1268 hu1284 as hu1252_128
  iDestruct (u_merge_l (ab 0), 1252, [16, 16, 96]) with [hu1252_128] as hu1252_128
  iDestruct (u_split_l (ab 0), 1252, [48, 80]) with [hu1252_128] as [hu1252_48 hu1300_80]
  have hpan_imp : (recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet).isPanic = true → stage34Panic = true := by
    intro hsp_pan; simp only [stage34Panic, evalStage34, hcmk]
    cases hr : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
    | ok _ => rw [hr] at hsp_pan; cases hsp_pan
    | error e =>
      cases e with
      | err _ => rw [hr] at hsp_pan; cases hsp_pan
      | panic _ => rfl
  have hcall37 :
      (ctx ∗ ptsToUninit sretPtr 48 ∗
        ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 784 ∗
        ptsTo (ab 0 + 1076#64) .full q0 ∗ ptsTo (ab 0 + 1092#64) .full q1 ∗
        ptsTo (ab 0 + 1108#64) .full q2 ∗ ptsTo (ab 0 + 1124#64) .full q3 ∗
        ptsToUninit (ab 0 + 1140#64) 112 ∗
        ptsToUninit (ab 0 + 1252#64) 48 ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗
        (if stage34Panic then abortPre else emp) ∗ K35) ⊢
      VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 37
        [.i64 smPtr, .i64 (BitVec.zeroExtend 64 1#32),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
         .i64 mkgPtr, .i64 sretPtr, .i64 statePtr] tailPost := by
    iStart as [#hctx [hsret [hmt [hrecv [h12 [hsender [hrs2 [hpqr [hlik [hrik [hu292 [hq0d [hq1d [hq2d [hq3d [hu1140 [hu1252 [hu1300 [hmkgBack [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]]]]]]]]
    iApply (td_blk37_ok E ab retPost tailPost hab (msgType32.truncate 32) smPtr sretPtr statePtr
      receiverPtr senderPtr mkgPtr dqS dqR dqSm tr rs2 sd1 sm smAddrs smPad senderName senderDev32
      recipientName recipientDev32 mkg mkgCap pad4 tail52 q0 q1 q2 q3 pa2 sa2 stage34Panic
      hsret48 hsender_nz hsm_nz hsm_al hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_pqr hsm_ct
      hsnd_sid hrcp_sid hpqr_len hpqr_val hspqr_term_ok hvm hfmt hmkg_seed_lt hp4 ht52 hmkg_le hmkg_63 hmkg_nz
      (fun _ => hmkg_bnd) hq0 hq1 hq2 hq3 hp4_eq hsp_mkg64 hpan_imp hpa2 hsa2)
    iFrame
    iSplit
    · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
      iDestruct (Entails.trans hK35 sepAnd_fst) with [hk] as hret_err
      iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
      iSplit
      · refine ⟨?_, herrP.2.1, herrP.2.2⟩
        rcases herrP.1 with ⟨spqrErr, hrecv⟩ | ⟨spqrOut, salt, hrecv, hsalt, hmac | haes⟩
        · simp [evalStage34, hcmk, hrecv]
        · simp [evalStage34, hcmk, hrecv, hsalt, hmac]
        · simp only [evalStage34, hcmk, hrecv, hsalt, haes]; split <;> rfl
      · iFrame
    · iIntros %spqrOut %salt %pt %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
      rcases hokP with ⟨hrecv, hsalt, hmac, haes, hpa', hsa'⟩
      iDestruct (Entails.trans hK35 sepAnd_snd) with [hk] as hret_ok
      iSpecialize hret_ok with pt
      iSpecialize hret_ok with { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 with pendingPreKey := none, pendingKyberPreKey := none }
      iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'; iApply hret_ok
      iSplit; · exact ⟨by simp [evalStage34, hcmk, hrecv, hsalt, hmac, haes], hpa', hsa'⟩
      iFrame
  wp_branch hfmtz
  · have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
    subst hc0; simp only [↓reduceIte]; iClear hfmtRest; iClear hfmtBs
    iApply (hcall37); dsimp only [ptsToU32, ptsToU64]; iFrame
  · have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
    simp only [hcnz, ↓reduceIte]
    iDestruct hfmtRest as [hfmtUn hfmtBlk]
    iCombine hfmtBs hfmtUn as hfmtAll
    iMod (reclaim_vec_backing hfmt_le) with [hfmtAll] as hfmtUnAll
    iCombine hsret hu0 hrecv hu12_8 hsender hrs2 hpqr hlik hrik hu292_784 hq0d hq1d hq2d hq3d hu1140 hu1252_48 hu1300_80 hmkgBack hstate hsAddr hrAddr hsmUnp hhw habort2 hk as hFrm36
    iDestruct (hide_hyp) with [hFrm36] as ⟨%F36, [%hF36 hFrm36]⟩
    wp_steps
    iDestruct (E.deallocFn fmtPtr fmtCap pa2 sa2) with [#hctx] as #hfrFn
    td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block fmtPtr fmtCap pa2 sa2 m.freeStackNeed)
    iSplitL [hfmtUnAll hfmtBlk hheap]
    · td_call_dsimp freeBlockNoRefundSpec
      iSplit; · exact ⟨rfl, hfmt_nz⟩
      iFrame
    · iClear hfrFn; td_call_dsimp freeBlockNoRefundSpec
      iIntros hheap
      wp_steps
      td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_36
      iDestruct (hF36) with [hFrm36] as [[[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hrecv] hu12_8] hsender] hrs2] hpqr] hlik] hrik] hu292_784] hq0d] hq1d] hq2d] hq3d] hu1140] hu1252_48] hu1300_80] hmkgBack] hstate] hsAddr] hrAddr] hsmUnp] hhw] habort2] hk]
      iApply (hcall37); dsimp only [ptsToU32, ptsToU64]; iFrame

private theorem td_blk25_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (fmtBytes : List (BitVec 8)) (pa1 sa1 : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hcmk_ok : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom sm.senderRatchetKey ck sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa1 : pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa1)
    (hsa1 : pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa1) :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32).isPanic
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 400 ∗
      ChainKeyAt (ab 0 + 692#64) .full ck ∗
      ptsToUninit (ab 0 + 728#64) 220 ∗
      RustVecU8Own m.Block (ab 0 + 948#64) .full fmtBytes ∗
      ptsToUninit (ab 0 + 972#64) 408 ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa1 sa1 ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32 = .err ∧
            pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat),
          ⌜evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32 = .ok (pt, sd'') ∧
            pa1 - (pops.consumeMkPhys + pops.spqrRecvPhys + 2 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa1 - (pops.consumeMkSlots + pops.spqrRecvSlots + 2 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full sd'' ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 25
      [.i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [hck [hu728 [hfmt [hu972 [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K25, [%hK25 hk]⟩
  dsimp only [RustVecU8Own]
  iDestruct hfmt as ⟨%fmtCap, %fmtPtr, [%hfmtP [h948 [h956 [h964 hfmtBack]]]]⟩
  rcases hfmtP with ⟨_, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
  iDestruct (ptsToU64_ab_add (ab 0) (a := 948) (b := 8) (c := 956) rfl) with [h956] as h956
  iDestruct (ptsToU64_ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl) with [h964] as h964
  iDestruct (Entails.of_eq (by
    simp only [↓reduceIte]
    exact vec_backing_split_ptsTo hfmt_le :
    (if fmtCap = 0 then emp else ptsTo fmtPtr .full fmtBytes ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗ m.Block fmtPtr fmtCap
       else emp)) = _)) with [hfmtBack] as [hfmtBs hfmtRest]
  iDestruct (u_split_l (ab 0), 292, [80, 88, 232]) with [hu292] as [hu292_80 [hu372_88 hu460_232]]
  dsimp only [TripleRatchetOwn, SmUnpacked]
  iDestruct htr as [%_htrB [hrs [hpqr [hlik hrik]]]]
  iDestruct (Entails.of_eq (congrArg (fun p => RustVecU8Own m.Block p .full tr.pqrState) (ab_add (ab 0) (a := 28) (b := 176) (c := 204) rfl))) with [hpqr] as hpqr
  iDestruct (Entails.of_eq (congrArg (fun p => IdentityKeyAt p .full tr.localIdentityKey) (ab_add (ab 0) (a := 28) (b := 200) (c := 228) rfl))) with [hlik] as hlik
  iDestruct (Entails.of_eq (congrArg (fun p => IdentityKeyAt p .full tr.remoteIdentityKey) (ab_add (ab 0) (a := 28) (b := 232) (c := 260) rfl))) with [hrik] as hrik
  iDestruct hsmUnp as [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]
  have habort_split : (if stage34Panic then abortPre else emp) =
      ((if (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 = .error .panic then abortPre else emp) ∗
       (if (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 = .error .panic then emp
        else if stage34Panic then abortPre else emp)) := by
    cases hmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet with
    | mk r s =>
      cases r with
      | ok _ => simp [emp_sepConj]
      | error e => cases e <;> simp [stage34Panic, evalStage34, hmk, HrmEval.isPanic, sepConj_emp]
  iDestruct (Entails.of_eq habort_split) with [habort] as [habort1 habort2]
  iCombine hsret hrecv hu16 hsender hpqr hlik hrik hu292_80 hu460_232 hu728 hu972 hfmtRest hstate hsAddr hrAddr hsmPqr hsmCt hsmSer hsmAd hsmC hsmPc hsmVer hsmP7p hhw habort2 hk as hS25
  iDestruct (hide_hyp) with [hS25] as ⟨%S25, [%hS25 hS25]⟩
  dsimp only [ptsToU64, ptsToU32]
  wp_steps
  iDestruct (E.consumeMkFn (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr
    dqSm .full .full tr.ratchet sm.senderRatchetKey ck sm.counter msgType fmtBytes pa1 sa1 hcmk_ok) with [#hctx] as #hcmkFn
  td_call_sret 7, 7, 0, (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre (ab 0 + 372#64)
    (ab 0 + 28#64) (smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr dqSm .full .full tr.ratchet sm.senderRatchetKey ck
    sm.counter msgType fmtBytes pa1 sa1 pops.consumeMkPhys pops.consumeMkSlots pops.callStack
    pops.consumeMkEval pops.consumeMkDom)
  iSplitL [hu372_88 hrs hsmPk hck hfmtBs hheap habort1]
  · td_call_dsimp ratchetConsumeMessageKeySpec
    iSplit
    · exact ⟨rfl, rfl, rfl, rfl, by simp,
        by rw [← hmt]; bv_omega,
        rfl, rfl, ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 88) (by omega),
        by omega, by omega, rfl, hch_ok, hmfj, hcmk_dom, by omega, by omega⟩
    · iFrame
  · iClear hcmkFn; td_call_dsimp ratchetConsumeMessageKeySpec
    cases hcmk : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet with
    | mk mkRes rs2 =>
      simp only [hcmk]
      cases mkRes with
      | error mkErr =>
        by_cases hpan : mkErr = .panic
        · subst hpan; simp only [↓reduceIte]; iIntros %hf; exact False.elim hf
        · have hne_pan : Except.error mkErr ≠ (Except.error SignalProtocolError.panic : Except SignalProtocolError MessageKeyGenerator) := by
            intro h; exact hpan (by injection h)
          simp only [hne_pan, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn]
          iIntros ⟨%pa2, %sa2, [%hp2 [⟨%pad4, %tail32, [%hresP [h372t [h376p [herr h428p]]]]⟩ [hrs2 [hsmPk [hu692 [hfmtBs hheap]]]]]]⟩
          rcases hp2 with ⟨hpa2, hsa2⟩
          rcases hresP with ⟨_, _, hp4, ht32⟩
          iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [h376p] as h376p
          iDestruct (Entails.of_eq (congrArg (fun p => SignalProtocolErrorOwn m.Block p .full mkErr) (ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl))) with [herr] as herr
          iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 56) (c := 428) rfl) with [h428p] as h428p
          dsimp only [ptsToU32]
          wp_steps; wp_branch hne2
          · exfalso; revert hne2; decide
          · iDestruct (hS25) with [hS25] as [[[[[[[[[[[[[[[[[[[[[[[[[hsret hrecv] hu16] hsender] hpqr] hlik] hrik] hu292_80] hu460_232] hu728] hu972] hfmtRest] hstate] hsAddr] hrAddr] hsmPqr] hsmCt] hsmSer] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] hhw] habort2] hk]
            iDestruct (speOwn_word0_ne_neg2 (block := m.Block) (src := ab 0 + 380#64) (dst := sretPtr) (err := mkErr) hsret48) with [herr] as ⟨%w0, %tail40, [%ht40P [h380w [h388p hwand]]]⟩
            rcases ht40P with ⟨ht40, hw0_ne⟩
            have ht0l : (tail40.take 8).length = 8 := by simp [ht40]
            have ht1l : ((tail40.drop 8).take 16).length = 16 := by simp [ht40]
            have ht2l : (tail40.drop 24).length = 16 := by simp [ht40]
            iDestruct (ptsTo_ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl) with [h388p] as h388p
            have ht40_sp : ptsTo (ab 0 + 388#64) .full tail40 =
                (ptsTo (ab 0 + 388#64) .full (leBytes64 (word64OfBytesLE (tail40.take 8) 0)) ∗
                 ptsTo (ab 0 + 396#64) .full ((tail40.drop 8).take 16) ∗
                 ptsTo (ab 0 + 412#64) .full (tail40.drop 24)) := by
              rw [leBytes64_word64_exact ht0l,
                  ptsTo_split2 (p := ab 0 + 388#64) (bs := tail40) (n := 8) (by omega) (by omega),
                  ptsTo_split2 (bs := tail40.drop 8) (n := 16) (by simp [ht40]) (by simp [ht40])]
              simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
            iDestruct (Entails.of_eq ht40_sp) with [h388p] as [ht40a [ht40b ht40c]]
            iDestruct (u_split_l (ab 0), 292, [40, 8, 16, 16]) with [hu292_80] as [hu292a [hu332 [hu340 hu356]]]
            iDestruct (u_split_l (ab 0), 972, [280, 16, 16, 96]) with [hu972] as [hu972a [hu1252 [hu1268 hu1284]]]
            iCombine hsret hu0 hrecv hcnt hu16 hsender hrs2 hpqr hlik hrik hu292a h372t h376p h428p hu460_232 hu692 hu728 h948 h956 h964 hu972a hu1284 hfmtBs hfmtRest hstate hsAddr hrAddr hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p hhw hheap habort2 hwand hk as hS26
            iDestruct (hide_hyp) with [hS26] as ⟨%S26, [%hS26 hS26]⟩
            dsimp only [ptsToU64]
            wp_steps
            iApply (td_loadPair64 .full (ab 0 + 380#64) (ab 0 + 388#64)
              (bs1 := leBytes64 w0) (bs2 := leBytes64 (word64OfBytesLE (tail40.take 8) 0))
              (by rfl) (ab_add (ab 0) (a := 380) (b := 8) (c := 388) rfl).symm (by simp [leBytes64]) (by simp [leBytes64]))
            iFrame [h380w ht40a]; iIntros [h380w ht40a]
            wp_steps
            iApply (td_storePairQ_split (ab 0 + 1252#64) (ab 0 + 1268#64) (by rfl) (ab_add (ab 0) (a := 1252) (b := 16) (c := 1268) rfl).symm)
            iFrame [hu1252 hu1268]; iIntros [hu1252 hu1268]
            iDestruct (ptsTo_of_w128 ht1l) with [hu1252] as hu1252
            iDestruct (ptsTo_of_w128 ht2l) with [hu1268] as hu1268
            wp_step; wp_step; wp_step
            iApply (td_storePairQ_split (ab 0 + 340#64) (ab 0 + 356#64) (by rfl) (ab_add (ab 0) (a := 340) (b := 16) (c := 356) rfl).symm)
            iFrame [hu340 hu356]; iIntros [h340 h356]
            iDestruct (ptsTo_of_w128 ht1l) with [h340] as h340
            iDestruct (ptsTo_of_w128 ht2l) with [h356] as h356
            wp_steps
            iDestruct (hS26) with [hS26] as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsret hu0] hrecv] hcnt] hu16] hsender] hrs2] hpqr] hlik] hrik] hu292a] h372t] h376p] h428p] hu460_232] hu692] hu728] h948] h956] h964] hu972a] hu1284] hfmtBs] hfmtRest] hstate] hsAddr] hrAddr] hsmPqr] hsmCt] hsmSer] hsmPk] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] hhw] hheap] habort2] hwand] hk]
            iCombine hu332 h340 h356 as ht40Dst
            have ht40_join :
                ((ptsTo (ab 0 + 332#64) .full (leBytes64 (word64OfBytesLE (tail40.take 8) 0)) ∗
                  ptsTo (ab 0 + 340#64) .full ((tail40.drop 8).take 16)) ∗
                  ptsTo (ab 0 + 356#64) .full (tail40.drop 24)) =
                ptsTo (ab 0 + 332#64) .full tail40 := by
              rw [leBytes64_word64_exact ht0l,
                  ptsTo_join_step (by simp [ht0l]) (by simp [ht0l, ht1l]),
                  ptsTo_join_step (by simp [ht0l, ht1l]) (by simp [ht0l, ht1l, ht2l])]
              congr 1
              rw [List.append_assoc, show tail40.drop 24 = (tail40.drop 8).drop 16 by rw [List.drop_drop],
                  List.take_append_drop, List.take_append_drop]
            iDestruct (Entails.of_eq ht40_join) with [ht40Dst] as ht40Dst
            iCombine hrs2 hpqr hlik hrik as htrP
            iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs [hu52 [hpqr hu228_64]]]
            iCombine hu228_64 hu292a as hu228_104
            iDestruct (u_merge_l (ab 0), 228, [64, 40]) with [hu228_104] as hu228_104
            iMod (u_reclaim4 _ _) with [hu0] as r0
            iMod (u_reclaim8 _ _) with [hrecv] as r4
            iMod (u_reclaim4 _ _) with [hcnt] as r12
            iMod (u_reclaim8 _ _) with [hsender] as r20
            iCombine r0 r4 r12 hu16 r20 as hu0_28
            iDestruct (u_merge_l0 (ab 0), 4, [8, 4, 4, 8]) with [hu0_28] as hu0_28
            iMod (u_reclaim4 _ _) with [h372t] as r372
            iMod (ptsTo_reclaim_len 4 hp4) with [h376p] as r376
            iMod (u_reclaim8 _ _) with [h380w] as r380
            iMod (u_reclaim8 _ _) with [ht40a] as r388
            iMod (ptsTo_reclaim_len 16 ht1l) with [ht40b] as r396
            iMod (ptsTo_reclaim_len 16 ht2l) with [ht40c] as r412
            iMod (ptsTo_reclaim_len 32 ht32) with [h428p] as r428
            iMod (u_reclaim8 _ _) with [h948] as r948
            iMod (u_reclaim8 _ _) with [h956] as r956
            iMod (u_reclaim8 _ _) with [h964] as r964
            iMod (ptsTo_reclaim_len 16 ht1l) with [hu1252] as r1252
            iMod (ptsTo_reclaim_len 16 ht2l) with [hu1268] as r1268
            iCombine r372 r376 r380 r388 r396 r412 r428 hu460_232 hu692 hu728 r948 r956 r964 hu972a r1252 r1268 hu1284 as hu372_1008
            iDestruct (u_merge_l (ab 0), 372, [4, 4, 8, 8, 16, 16, 32, 232, 36, 220, 8, 8, 8, 280, 16, 16, 96]) with [hu372_1008] as hu372_1008
            iClear habort2
            have hblk28 :
                (ctx ∗ ptsToUninit sretPtr 48 ∗
                  ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
                    SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
                  ptsToUninit (ab 0) 28 ∗
                  VecProtoChainOwn m.Block (ab 0 + 28#64) .full (rs2.receiverChains.map .ofReceiverChain) ∗
                  ptsToUninit (ab 0 + 52#64) 152 ∗
                  RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
                  ptsToUninit (ab 0 + 228#64) 104 ∗
                  ptsTo (ab 0 + 332#64) .full tail40 ∗
                  ptsToUninit (ab 0 + 372#64) 1008 ∗
                  SessionStructureOwn m.Block statePtr .full sd1 ∗
                  ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                  ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                  SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                  CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ K25) ⊢
                VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 28
                  [.i64 w0, .i64 sretPtr, .i64 statePtr] tailPost := by
              iStart as [#hctx [hsret [hwand [hu0 [hrcs [hu52 [hpqr [hu228 [ht40Dst [hu372 [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hk]]]]]]]]]]]]]]]]
              wp_steps; wp_branch hne_w0
              · iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 (rs2.receiverChains.map .ofReceiverChain) tr.pqrState pa2 sa2 ht40)
                iFrame
                iIntros [hpoll [hheap hall]]
                iDestruct (Entails.trans hK25 sepAnd_fst) with [hk] as hret_err
                iSpecialize hret_err with pa2; iSpecialize hret_err with sa2; iApply hret_err
                iSplit; · exact ⟨by cases mkErr <;> simp_all [evalStage34], by omega, by omega⟩
                iFrame
              · exfalso
                have : w0 + 2#64 = 0#64 := by simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_w0; bv_omega
                exact hw0_ne (by bv_omega)
            wp_branch hfmtz
            · have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
              subst hc0; simp only [↓reduceIte]; iClear hfmtRest; iClear hfmtBs
              iApply (hblk28); dsimp only [SignalMessageOwn]; iFrame; iExists smPad; iSplit; · exact ⟨hsm120, hsmPad⟩
              iFrame
            · have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
              simp only [hcnz, ↓reduceIte]
              iDestruct hfmtRest as [hfmtUn hfmtBlk]
              iCombine hfmtBs hfmtUn as hfmtAll
              iMod (reclaim_vec_backing hfmt_le) with [hfmtAll] as hfmtUnAll
              iCombine hsret hwand hu0_28 hrcs hu52 hpqr hu228_104 ht40Dst hu372_1008 hstate hsAddr hrAddr hsmPqr hsmCt hsmSer hsmPk hsmAd hsmC hsmPc hsmVer hsmP7p hhw hk as hFrm27
              iDestruct (hide_hyp) with [hFrm27] as ⟨%F27, [%hF27 hFrm27]⟩
              wp_steps
              iDestruct (E.deallocFn fmtPtr fmtCap pa2 sa2) with [#hctx] as #hfrFn
              td_call 1, 3, 0, (freeBlockNoRefundSpec m.Heap m.Block fmtPtr fmtCap pa2 sa2 m.freeStackNeed)
              iSplitL [hfmtUnAll hfmtBlk hheap]
              · td_call_dsimp freeBlockNoRefundSpec
                iSplit; · exact ⟨rfl, hfmt_nz⟩
                iFrame
              · iClear hfrFn; td_call_dsimp freeBlockNoRefundSpec
                iIntros hheap
                wp_steps
                td_jump GeneratedLean.VDec.CliHandshakeTryDecryptDecomp.cliHandshakeTryDecrypt_ir_27
                iDestruct (hF27) with [hFrm27] as [[[[[[[[[[[[[[[[[[[[[[hsret hwand] hu0_28] hrcs] hu52] hpqr] hu228_104] ht40Dst] hu372_1008] hstate] hsAddr] hrAddr] hsmPqr] hsmCt] hsmSer] hsmPk] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] hhw] hk]
                iApply (hblk28); dsimp only [SignalMessageOwn]; iFrame; iExists smPad; iSplit; · exact ⟨hsm120, hsmPad⟩
                iFrame
      | ok mkg =>
        have hne_pan : Except.ok mkg ≠ (Except.error SignalProtocolError.panic : Except SignalProtocolError MessageKeyGenerator) :=
          fun h => nomatch h
        simp only [hne_pan, ↓reduceIte, Except.map, ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
        iIntros ⟨%pa2, %sa2, [%hp2 [⟨%pad4, %tail52, [%hresP [h372t [h376p [hmkgVec [h404c h408p]]]]]⟩ [hrs2 [hsmPk [hu692 [hfmtBs hheap]]]]]]⟩
        rcases hp2 with ⟨hpa2, hsa2⟩
        rcases hresP with ⟨_, _, hp4, ht52⟩
        have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 := pops.consumeMk_seed_len_lt F _ _ _ _ hseed_lt hcmk
        dsimp only [ptsToU32]
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 4) (c := 376) rfl) with [h376p] as h376p
        iDestruct (Entails.of_eq (congrArg (fun p => RustVecU8Own m.Block p .full mkg.seed) (ab_add (ab 0) (a := 372) (b := 8) (c := 380) rfl))) with [hmkgVec] as hmkgVec
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 32) (c := 404) rfl) with [h404c] as h404c
        iDestruct (ptsTo_ab_add (ab 0) (a := 372) (b := 36) (c := 408) rfl) with [h408p] as h408p
        wp_steps; wp_branch hne2
        · iDestruct (hS25) with [hS25] as [[[[[[[[[[[[[[[[[[[[[[[[[hsret hrecv] hu16] hsender] hpqr] hlik] hrik] hu292_80] hu460_232] hu728] hu972] hfmtRest] hstate] hsAddr] hrAddr] hsmPqr] hsmCt] hsmSer] hsmAd] hsmC] hsmPc] hsmVer] hsmP7p] hhw] habort2] hk]
          have hab2_eq : (if (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 = .error .panic then emp
              else if stage34Panic then abortPre else emp) = (if stage34Panic then abortPre else emp) := by
            rw [hcmk]; simp only [reduceCtorEq, ↓reduceIte]
          iDestruct (Entails.of_eq hab2_eq) with [habort2] as habort2
          iApply (td_blk35_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr receiverPtr senderPtr fmtPtr
            dqS dqR dqSm tr ck rs2 sd1 sm smAddrs smPad msgType senderName senderDev32 recipientName recipientDev32
            mkg fmtBytes pad4 tail52 fmtCap pa2 sa2 hcmk hsret48 hsender_nz hsm_nz hsm_al hsm120 hsmPad
            hsm_ser_lo hsm_ser_hi hsm_addrs hsm_pqr hsm_ct hsnd_sid hrcp_sid hpqr_len hpqr_val hspqr_term_ok hvm hfmt hmkg_seed_lt
            hp4 ht52 hfmt_le hfmt_63 hfmt_nz (by omega) (by omega))
          dsimp only [ptsToU64, SmUnpacked]; iFrame
          iSplit
          · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
            iDestruct (Entails.trans hK25 sepAnd_fst) with [hk] as hret_err
            iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
            iSplit; · exact ⟨herrP.1, by omega, by omega⟩
            iFrame
          · iIntros %pt %sd'' %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
            iDestruct (Entails.trans hK25 sepAnd_snd) with [hk] as hret_ok
            iSpecialize hret_ok with pt; iSpecialize hret_ok with sd''
            iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'; iApply hret_ok
            iSplit; · exact ⟨hokP.1, by omega, by omega⟩
            iFrame
        · exfalso; revert hne2; decide

private theorem td_blk24_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term_ok : pops.allowSampleNttExcuse ∨ pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hfmt : pops.allowAllocFormat)
    (hcmk_ok : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom sm.senderRatchetKey ck sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hpa : pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length ≤ pa)
    (hsa : pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length ≤ sa) :
    let stage34Panic : Bool :=
      (evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32).isPanic
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
      ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 368 ∗
      ptsTo (ab 0 + 660#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
      ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
      ptsToUninit (ab 0 + 692#64) 688 ∗
      SessionStructureOwn m.Block statePtr .full sd1 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
      CliHwStorageInv pl ∗ m.Heap pa sa ∗
      (if stage34Panic then abortPre else emp) ∗
      ((∀ₛ pa' sa' : Nat,
          ⌜evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32 = .err ∧
            pa - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sd1 ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []) ∧ₛ
       (∀ₛ (pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat),
          ⌜evalStage34 F K pops tr ck sd1 sm msgType senderName senderDev32 recipientName recipientDev32 = .ok (pt, sd'') ∧
            pa - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys + mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length) ≤ pa' ∧
            sa - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots + mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length) ≤ sa'⌝ -∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full sd'' ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) -∗ retPost []))) ⊢
    VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost 24
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] tailPost := by
  intro stage34Panic
  iStart as [#hctx [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hstate [hsAddr [hrAddr [hsmUnp [hhw [hheap [habort hk]]]]]]]]]]]]]]]]]]]
  iDestruct (hide_hyp) with [hk] as ⟨%K24, [%hK24 hk]⟩
  have hsym37 : (tdCfg pl m pops).symAddr 37 = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id := BitVec.add_zero _
  let ckb := keyToBytes32 ck.key
  have hckb32 : ckb.length = 32 := by simp [ckb, keyToBytes32]
  have hck_t16 : (ckb.take 16).length = 16 := by simp [hckb32]
  have hck_m4 : ((ckb.drop 16).take 4).length = 4 := by simp [hckb32]
  have hck_d20 : (ckb.drop 20 ++ leBytes32 ck.index).length = 16 := by simp [hckb32, leBytes32]
  iDestruct (u_split_l (ab 0), 692, [16, 4, 16, 220, 8, 8, 8, 24, 8, 8, 8, 360]) with [hu692] as
    [hu692a [hu708 [hu712 [hu728 [hu948 [hu956 [hu964 [hu972 [hu996 [hu1004 [hu1012 hu1020]]]]]]]]]]]
  iCombine hsret hu0 hrecv hcnt hu16 htr hu292 hu728 hu972 hu1020 hstate hsAddr hrAddr hsmUnp hhw hheap habort hk as hS24
  iDestruct (hide_hyp) with [hS24] as ⟨%S24, [%hS24 hS24]⟩
  dsimp only [ptsToU64]
  wp_steps
  iDestruct (hS24) with [hS24] as [[[[[[[[[[[[[[[[[hsret hu0] hrecv] hcnt] hu16] htr] hu292] hu728] hu972] hu1020] hstate] hsAddr] hrAddr] hsmUnp] hhw] hheap] habort] hk]
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 16) = 692#64 from rfl))) with [hu692a] as h692
  iDestruct (Entails.of_eq (congrArg (fun off => ptsTo (ab 0 + off) .full _) (show BitVec.ofNat 64 (676 + 36) = 712#64 from rfl))) with [hu712] as h712
  iDestruct (ptsTo_of_w128 hck_t16) with [h692] as h692
  iDestruct (ptsTo_of_w128 hck_d20) with [h712] as h712
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 708#64) .full (leBytes32 w)) (zext64_trunc32 (word32OfBytesLE ((ckb.drop 16).take 4) 0)))) with [hu708] as h708
  have hckPack : ((ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗
      ptsTo (ab 0 + 708#64) .full (leBytes32 (word32OfBytesLE ((ckb.drop 16).take 4) 0))) ∗
      ptsTo (ab 0 + 712#64) .full (ckb.drop 20 ++ leBytes32 ck.index)) ⊢
      ChainKeyAt (ab 0 + 692#64) .full ck := by
    dsimp only [ChainKeyAt, ptsToU32]
    refine pure_sepConj_intro_left (ab0_off_bound hab (off := 692) (len := 36) (by omega)) ?_
    rw [leBytes32_word32_exact hck_m4, ptsTo_append (addr := ab 0 + 712#64) (by simp [hckb32, leBytes32]),
        show (ckb.drop 20).length = 12 by simp [hckb32],
        ab_add (ab 0) (a := 712) (b := 12) (c := 724) rfl,
        ab_add (ab 0) (a := 692) (b := 32) (c := 724) rfl]
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo (ab 0 + 692#64) .full (ckb.take 16) ∗ ptsTo (ab 0 + 708#64) .full ((ckb.drop 16).take 4)) ∗
        ptsTo (ab 0 + 712#64) .full (ckb.drop 20)) ∗ ptsTo (ab 0 + 724#64) .full (leBytes32 ck.index)) ?_
    rw [ptsTo_join_step (by rw [hck_t16]; bv_omega) (by omega),
        ptsTo_join_step (by simp [hck_t16, hck_m4]) (by simp [hck_t16, hck_m4, hckb32]),
        List.append_assoc, show ckb.drop 20 = (ckb.drop 16).drop 4 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
    exact Entails.rfl
  iCombine h692 h708 h712 as hckIn
  iDestruct (hckPack) with [hckIn] as hck692
  iMod (ptsTo_reclaim_len 16 hck_d20) with [h660] as r660
  iMod (ptsTo_reclaim_len 16 hck_t16) with [h676] as r676
  iCombine hu292 r660 r676 as hu292_400
  iDestruct (u_merge_l (ab 0), 292, [368, 16, 16]) with [hu292_400] as hu292_400
  iDestruct (Entails.of_eq (congrArg (fun p => ptsTo (ab 0 + 1004#64) .full (leBytes64 p)) hsym37)) with [hu1004] as h1004
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 1012#64) .full (leBytes64 w))
    (show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl))) with [hu1012] as h1012
  iDestruct (Entails.of_eq (congrArg (fun w => ptsTo (ab 0 + 956#64) .full (leBytes64 w))
    (show BitVec.zeroExtend 64 1#32 = 1#64 from rfl))) with [hu956] as h956
  iCombine hsret hu0 hrecv hcnt hu16 hsender htr hu292_400 hck692 hu728 hu972 hu1020 hstate hrAddr hsmUnp hhw habort hk as hFrm23
  iDestruct (hide_hyp) with [hFrm23] as ⟨%F23, [%hF23 hFrm23]⟩
  iDestruct (E.addrFmtFn senderPtr (ab 0 + 996#64) (ab 0 + 948#64)
    (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) dqS senderName senderDev32 pa sa) with [#hctx] as #hfmtFn
  td_call 23, 2, 1, (protocolAddressFmtSpec pl m.Heap m.Block senderPtr (ab 0 + 996#64) (ab 0 + 948#64)
    (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) dqS senderName senderDev32 pa sa pops.callPhys pops.callSlots pops.callStack)
  iSplitL [hsAddr hu996 h1004 h1012 hu948 h956 hu964 hheap]
  · td_call_dsimp protocolAddressFmtSpec
    iSplit
    · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 996) (len := 24) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 948) (len := 24) (by omega),
        Or.inr rfl, serviceIdParse_length_le_1048576 hsnd_sid, by omega, by omega⟩
    · dsimp only [ptsToU64]
      rw [ab_add (ab 0) (a := 996) (b := 8) (c := 1004) rfl, ab_add (ab 0) (a := 996) (b := 16) (c := 1012) rfl,
          ab_add (ab 0) (a := 948) (b := 8) (c := 956) rfl, ab_add (ab 0) (a := 948) (b := 16) (c := 964) rfl]
      iFrame
  · iClear hfmtFn; td_call_dsimp protocolAddressFmtSpec
    iIntros %rfmt ⟨%pa1, %sa1, %fmtBytes, [%hfmtP [hsAddr [hu996 [hfmtVec hheap]]]]⟩
    rcases hfmtP with ⟨hfmt0, hpa1, hsa1⟩
    wp_steps; wp_branch hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · iDestruct (hF23) with [hFrm23] as [[[[[[[[[[[[[[[[[hsret hu0] hrecv] hcnt] hu16] hsender] htr] hu292_400] hck692] hu728] hu972] hu1020] hstate] hrAddr] hsmUnp] hhw] habort] hk]
      iCombine hu972 hu996 hu1020 as hu972_408
      iDestruct (u_merge_l (ab 0), 972, [24, 24, 360]) with [hu972_408] as hu972_408
      iApply (td_blk25_ok E ab retPost tailPost hab msgType32 smPtr sretPtr statePtr receiverPtr senderPtr
        dqS dqR dqSm tr ck sd1 sm smAddrs smPad msgType senderName senderDev32 recipientName recipientDev32
        fmtBytes pa1 sa1 hmt hsret48 hsender_nz hsm_nz hsm_al hsm120 hsmPad hsm_ser_lo hsm_ser_hi
        hsm_addrs hsm_pqr hsm_ct hsnd_sid hrcp_sid hch_ok hmfj hpqr_len hpqr_val hspqr_term_ok hvm hfmt hcmk_ok hcmk_dom hseed_lt (by omega) (by omega))
      dsimp only [ptsToU64]; iFrame
      iSplit
      · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
        iDestruct (Entails.trans hK24 sepAnd_fst) with [hk] as hret_err
        iSpecialize hret_err with pa'; iSpecialize hret_err with sa'; iApply hret_err
        iSplit; · exact ⟨herrP.1, by omega, by omega⟩
        iFrame
      · iIntros %pt %sd'' %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
        iDestruct (Entails.trans hK24 sepAnd_snd) with [hk] as hret_ok
        iSpecialize hret_ok with pt; iSpecialize hret_ok with sd''
        iSpecialize hret_ok with pa'; iSpecialize hret_ok with sa'; iApply hret_ok
        iSplit; · exact ⟨hokP.1, by omega, by omega⟩
        iFrame

/-! ### Top-Level V2 Entry Proof & Headline `AbiCallOk` Theorems -/

private theorem td_v2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {abortPre : SepProp} (E : TdEnv (ctx := ctx) m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    let abi := tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail
    ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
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
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {}) := by
  intro abi ab a0 a1 a2 a3 a4 a5 a6 hab
  dsimp only [abi, tryDecryptWithStateSpec, CallSig.regsOfVals, cLocs, RegLoc.write,
    AtomSep.ABI.V2.writeGpr8, AbiVal.as64]
  iStart as [#hctx [[%hpre [hsret [hstate [hsAddr [hrAddr [hsmOwn [hcoins [hhw [hheap habort]]]]]]]]] huAll]]
  rcases hpre with ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _,
    hsm_nz, hsm_al, hsm_addrs, hbd, _, hpa_tot, hsa_tot⟩
  change a0 = sretPtr at h0; change a1 = statePtr at h1; change a2 = senderPtr at h2
  change a3 = receiverPtr at h3; change a4 = smPtr at h4
  change a5.truncate 8 = messageTypeByte msgType at h5; change a6 = sessType at h6
  subst a0; subst a1; subst a2; subst a3; subst a4; subst a6
  rcases hbd with ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
  dsimp only [SignalMessageOwn]
  iDestruct hsmOwn as ⟨%smPad, [%hsmP [hsmPqr [hsmCt [hsmSer [hsmPk [hsmAd [hsmC [hsmPc [hsmVer hsmP7p]]]]]]]]]⟩
  rcases hsmP with ⟨hsm120, hsmPad⟩
  let res := evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
  have hrc_ex : (∃ tr, pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain := fun ⟨tr, htr⟩ => (htr_all _ tr htr).1
  have hmt_zext : (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = messageTypeByte msgType := by
    rw [show (BitVec.zeroExtend 64 (a5.truncate 32)).truncate 8 = a5.truncate 8 by bv_omega]; exact h5
  have hret_err_top : ∀ (pa' sa' : Nat) (sd' : ProtoSessionData) (next' : BitVec 64) (tape' : List (BitVec 8)),
      res = .err →
      physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' →
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr none ∗
        SessionStructureOwn m.Block statePtr .full sd' ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape next' tape' ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) ⊢
      ((let res := evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
        match res with
        | .panic => ⌜False⌝
        | .err =>
          ∃ₛ (pa sa : Nat) (sdErr : ProtoSessionData) (np' : BitVec 64) (tp' : List (BitVec 8)),
            ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
              slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
            PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sdErr ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CoinsState pl dqTape np' tp' ∗
            CliHwStorageInv pl ∗
            m.Heap pa sa
        | .ok (pt, sd'') =>
          ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
            ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
              slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
            PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full sd'' ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CoinsState pl dqTape np' tp' ∗
            CliHwStorageInv pl ∗
            m.Heap pa sa) ∗ ptsToUninit (ab 0) 1380) := by
    intro pa' sa' sd' next' tape' hre hpa' hsa'
    dsimp only
    rw [show evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape = .err from hre]
    dsimp only
    iStart as [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hcoins [hhw [hheap hall]]]]]]]]
    iSplitR [hall]
    · iExists pa', sa', sd', next', tape'; iSplit; · exact ⟨hpa', hsa'⟩
      iFrame
    · iExact hall
  have hret_ok_top : ∀ (pt : List (BitVec 8)) (sd'' : ProtoSessionData) (pa' sa' : Nat)
      (next' : BitVec 64) (tape' : List (BitVec 8)),
      res = .ok (pt, sd'') →
      physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' →
      slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full sd'' ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape next' tape' ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1380) ⊢
      ((let res := evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape
        match res with
        | .panic => ⌜False⌝
        | .err =>
          ∃ₛ (pa sa : Nat) (sdErr : ProtoSessionData) (np' : BitVec 64) (tp' : List (BitVec 8)),
            ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
              slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
            PollReadyVecResultOwn m.Block sretPtr none ∗
            SessionStructureOwn m.Block statePtr .full sdErr ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CoinsState pl dqTape np' tp' ∗
            CliHwStorageInv pl ∗
            m.Heap pa sa
        | .ok (pt, sd'') =>
          ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
            ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
              slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
            PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
            SessionStructureOwn m.Block statePtr .full sd'' ∗
            ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
            ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
            SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
            CoinsState pl dqTape np' tp' ∗
            CliHwStorageInv pl ∗
            m.Heap pa sa) ∗ ptsToUninit (ab 0) 1380) := by
    intro pt sd'' pa' sa' next' tape' hro hpa' hsa'
    dsimp only
    rw [show evalTryDecryptWithState F K pops sd sm msgType senderName senderDev32 recipientName recipientDev32 tape = .ok (pt, sd'') from hro]
    dsimp only
    iStart as [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hcoins [hhw [hheap hall]]]]]]]]
    iSplitR [hall]
    · iExists pa', sa', next', tape'; iSplit; · exact ⟨hpa', hsa'⟩
      iFrame
    · iExact hall
  iApply (td_blk0_to_8_ok E ab _ _ hab sretPtr statePtr senderPtr receiverPtr smPtr a5 sessType
    dqS dqR sd senderName senderDev32 recipientName recipientDev32 hlik_len hrik_len)
  iFrame
  iIntros %selfW %hself [hu0 [hsender [hu28 [hstate [hsAddr hrAddr]]]]]
  iApply (td_blk8_to_24_45_ok E ab _ _ hab statePtr selfW sretPtr smPtr
    (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr (BitVec.zeroExtend 64 (a5.truncate 32)) senderPtr
    dqSm sd (evalIsSelfSend sd recipientName senderName) sm physAvail slotsAvail
    hself hsret48
    (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hrc_ex)
  iFrame
  iSplit
  · iIntros %pa' %sa' %herrP [hpoll [hstate [hsmPk [hsmC [hheap hall]]]]]
    have hres_err : res = .err := by
      dsimp only [res, evalTryDecryptWithState]
      rcases herrP.1 with htr | ⟨tr, htr, hfind | ⟨hfind, hsc | ⟨oldSc, hsc, hcc1⟩⟩⟩
      · cases hex : pops.trExtract sd (evalIsSelfSend sd recipientName senderName) with
        | error _ => rfl
        | ok _ => rw [hex] at htr; cases htr
      · rw [htr]; dsimp only; rw [hfind]
      · rw [htr]; dsimp only; rw [hfind]; dsimp only; unfold evalDhRatchetStep; rw [hsc]
      · rw [htr]; dsimp only; rw [hfind]; dsimp only; unfold evalDhRatchetStep; rw [hsc]; dsimp only
        cases hc : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey oldSc.ratchetKey.privateKey with
        | error _ => rfl
        | ok _ => rw [hc] at hcc1; cases hcc1
    iClear habort
    iApply (hret_err_top pa' sa' (pops.trSessionAfter sd) nextPtr tape hres_err
      (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
    dsimp only [SignalMessageOwn]; iFrame; iExists smPad; iSplit; · exact ⟨hsm120, hsmPad⟩
    iFrame
  · iSplit
    · iIntros %tr %ck %pa1 %sa1 %hp1 [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hstate [hsmPk [hsmC hheap]]]]]]]]]]]]]]
      rcases hp1 with ⟨htr, hfind, hpa1, hsa1⟩
      rcases htr_all _ tr htr with ⟨_, hch_ok, hmfj, _, hpqr_len, hpqr_val, _, hseed_lt, _, hspqr_term_ok, hvm, hfmt, hcmk_ok, hcmk_find, _⟩
      have hres_eq : res = evalStage34 F K pops tr ck (pops.trSessionAfter sd) sm msgType
          senderName senderDev32 recipientName recipientDev32 := by
        dsimp only [res, evalTryDecryptWithState, evalStage34]; rw [htr]; dsimp only; rw [hfind, hcommit]; rfl
      iDestruct (Entails.of_eq (congrArg (fun b => if b then abortPre else emp) (congrArg HrmEval.isPanic hres_eq))) with [habort] as habort
      iApply (td_blk24_ok E ab _ _ hab (BitVec.zeroExtend 64 (a5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr
        dqS dqR dqSm tr ck (pops.trSessionAfter sd) sm smAddrs smPad msgType
        senderName senderDev32 recipientName recipientDev32 pa1 sa1
        hmt_zext hsret48 hsend_nz hsm_nz hsm_al hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_pqr hsm_ct
        hsnd_sid hrcp_sid hch_ok (hmfj rfl) hpqr_len hpqr_val hspqr_term_ok hvm hfmt hcmk_ok (hcmk_find ck msgType hfind) hseed_lt
        (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega))
      dsimp only [SmUnpacked]; iFrame
      iSplit
      · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
        iApply (hret_err_top pa' sa' (pops.trSessionAfter sd) nextPtr tape (by rw [hres_eq]; exact herrP.1)
          (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
        iFrame
      · iIntros %pt %sd'' %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
        iApply (hret_ok_top pt sd'' pa' sa' nextPtr tape (by rw [hres_eq]; exact hokP.1)
          (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
        iFrame
    · iIntros %tr %oldSc %rk1 %recvCk %pa2 %sa2 %hp2 [hsret [hu0 [hrecv [hcnt [hu16 [hsender [hrcs [hosc [hz32 [hmfj [hpc [hu200 [hpqr [hlik [hrik [hu292 [hcc1 [hu444 [hstate [hsmPk [hsmC hheap]]]]]]]]]]]]]]]]]]]]]
      rcases hp2 with ⟨htr, hfind, hsc, hcc1, hpa2, hsa2⟩
      rcases htr_all _ tr htr with ⟨_, _, hmfj, hdh_ok, hpqr_len, hpqr_val, hrcs_le, hseed_lt, htape32_fn, hspqr_term_ok, hvm, hfmt, hcmk_ok, _, hcmk_dh⟩
      have htape32 : 32 ≤ tape.length := htape32_fn hfind
      iApply (td_blk45_to_24_ok E ab _ _ hab (BitVec.zeroExtend 64 (a5.truncate 32)) smPtr sretPtr statePtr
        receiverPtr senderPtr nextPtr dqSm dqTape tr oldSc rk1 recvCk sm tape pa2 sa2 hsc hcc1 htape32 hrcs_le hsret48
        (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega) hevict)
      iFrame
      iSplit
      · iIntros %pa' %sa' %hdhN [hpoll [hsmPk [hcoins [hheap hall]]]]
        have hres_err : res = .err := by
          dsimp only [res, evalTryDecryptWithState]; rw [htr]; dsimp only; rw [hfind]; dsimp only; rw [hdhN.1]
        iClear habort
        iApply (hret_err_top pa' sa' (pops.trSessionAfter sd) (nextPtr + 32#64) (tape.drop 32) hres_err
          (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
        dsimp only [SignalMessageOwn]; iFrame; iExists smPad; iSplit; · exact ⟨hsm120, hsmPad⟩
        iFrame
      · iIntros %rs' %pa3 %sa3 %hdhP [hsret [hu0 [hrecv [hcnt [hu16 [hsender [htr [hu292 [h660 [h676 [hu692 [hsmPk [hcoins hheap]]]]]]]]]]]]]
        rcases hdhP with ⟨hdh, hpa3, hsa3⟩
        have hch_ok' : ChainsOk rs' := hdh_ok rs' recvCk hdh
        have hseed_lt' : ∀ rc ∈ rs'.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61 :=
          dhRatchetStep_seed_len_lt hseed_lt hdh
        have hmfj' : rs'.maxForwardJumps ≤ 25000 := by
          have hmfj0 := hmfj rfl
          unfold evalDhRatchetStep at hdh
          rw [hsc] at hdh; dsimp only at hdh; rw [hcc1] at hdh; dsimp only at hdh
          have h32 : (tape.take 32).length = 32 := by simp [htape32]
          rw [dite_eq_left h32] at hdh
          cases hc2 : pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
          | error _ => rw [hc2] at hdh; cases hdh
          | ok p2 => rcases p2 with ⟨rk2, sck⟩; simp only [hc2, Option.some.injEq, Prod.mk.injEq] at hdh; rw [← hdh.1]; exact hmfj0
        have hres_eq : res = evalStage34 F K pops { tr with ratchet := rs' } recvCk (pops.trSessionAfter sd) sm msgType
            senderName senderDev32 recipientName recipientDev32 := by
          dsimp only [res, evalTryDecryptWithState, evalStage34]; rw [htr]; dsimp only; rw [hfind]; dsimp only; rw [hdh, hcommit]; rfl
        have hmt_zext2 : (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (a5.truncate 32)).truncate 32)).truncate 8 =
            messageTypeByte msgType := by rw [zext64_trunc32]; exact hmt_zext
        iDestruct (Entails.of_eq (congrArg (fun b => if b then abortPre else emp) (congrArg HrmEval.isPanic hres_eq))) with [habort] as habort
        iApply (td_blk24_ok E ab _ _ hab
          (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (a5.truncate 32)).truncate 32))
          smPtr sretPtr statePtr receiverPtr senderPtr
          dqS dqR dqSm { tr with ratchet := rs' } recvCk (pops.trSessionAfter sd) sm smAddrs smPad msgType
          senderName senderDev32 recipientName recipientDev32 pa3 sa3
          hmt_zext2 hsret48 hsend_nz hsm_nz hsm_al hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_pqr hsm_ct
          hsnd_sid hrcp_sid hch_ok' hmfj' hpqr_len hpqr_val hspqr_term_ok hvm hfmt hcmk_ok (hcmk_dh hfind rs' recvCk msgType hdh) hseed_lt'
          (by dsimp only [tryDecryptPhysCost] at hpa_tot; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot; omega))
        dsimp only [SmUnpacked]; iFrame
        iSplit
        · iIntros %pa' %sa' %herrP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
          iApply (hret_err_top pa' sa' (pops.trSessionAfter sd) (nextPtr + 32#64) (tape.drop 32) (by rw [hres_eq]; exact herrP.1)
            (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
          iFrame
        · iIntros %pt %sd'' %pa' %sa' %hokP [hpoll [hstate [hsAddr [hrAddr [hsmOwn [hhw [hheap hall]]]]]]]
          iApply (hret_ok_top pt sd'' pa' sa' (nextPtr + 32#64) (tape.drop 32) (by rw [hres_eq]; exact hokP.1)
            (by dsimp only [tryDecryptPhysCost] at hpa_tot ⊢; omega) (by dsimp only [tryDecryptSlotsCost] at hsa_tot ⊢; omega))
          iFrame

/-! ## 3. Headline `AbiCallOk` Theorems -/

/-- Narrow-context `AbiCallOk` contract for `try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`),
requiring only the 6-atom `TryDecryptLoadedCtx` so byte-identical monomorphizations (`RatchetTryDecrypt`)
can transfer directly via a remapped `LinkPlacement`. -/
theorem try_decrypt_with_state_of_narrow_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) := by
  let E : TdEnv (ctx := ctx) m F K pops abortPre := ⟨hpl, hndef_mc, hctx, hrt, hm, pext, hfmt_ok, hspqr_panic, hmlkem⟩
  exact td_lift_mod16 m pops
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    (td_ctx_code hctx)
    (Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers tryDecryptWithStateAtom.id)))
    (by dsimp only [tryDecryptWithStateSpec, tryDecryptStackNeed, tdMcs, cliHandshakeTryDecryptHints]; omega)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (td_v2_ok E sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
      sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit)

/-- Headline `AbiCallOk` contract for `try_decrypt_with_state<Coins>` (`tryDecryptWithStateAtom`). -/
theorem try_decrypt_with_state_hrm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops) (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hpl hndef_mc (hrm_ctx_try_decrypt_loaded hctx htry) hrt hm
    pext hfmt_ok hspqr_panic sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
    sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit hmlkem

/-- Convenience wrapper instantiating `try_decrypt_with_state_hrm_ok` from `CliExtStoresSpqr`. -/
theorem try_decrypt_with_state_of_sdeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp) (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (sdeps : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs msgType sessType senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  try_decrypt_with_state_hrm_ok m F K pops abortPre hpl hndef_mc hctx htry sdeps.runtimeCtx hm pext sdeps.protocol_addr_fmt_ok sdeps.spqr_recv_panic
    sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
    senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit hmlkem

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
