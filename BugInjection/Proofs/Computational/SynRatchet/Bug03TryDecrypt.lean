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
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.TripleRatchet1
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import GeneratedLean.CliAtoms

/-!
# Mutated `try_decrypt_with_state<Coins>` Contract for `Synthetic/Bug03` (`SynRatchet.Bug03TryDecrypt`)

Proves the layout-generic `0-sorry` happy-path contract `bug03_try_decrypt_happy_ok` for the
patched `libsignal_protocol::session_management::try_decrypt_with_state::<Coins>` machine code atom
compiled under `synthetic-recv-chain-priv-retained` (`Bug03`), where the DH ratchet push retains
the 32-byte `oldSc.ratchetKey.privateKey.serialize()` in the newly pushed receiver chain instead
of `vec![]`. Matches `DecryptSignalHappy.synTryDecryptHappySpec` for `evalTryDecryptBug03`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug03TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp emp_sepConj bupd_frame_r extract_pers
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  ptsTo_va_bound ptsToUninit_va_bound
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_comm sepConj_elim_right sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_mono sepImp_mp stackBelow_free_uninit
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageKeyGenerator MessageKeys MessageType PrivateKey
  PublicKey RatchetState ReceiverChain SenderChain ShaCompress SignalMessage
  SignalProtocolError TripleRatchet aesCbcDecrypt
)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Recv recv recvKeyToSalt? spqrDeps spqrHkdfWith
)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  AesCbcDecResultOwn aes256CbcDecryptSpec aes256CbcDecryptSpec_frameX16
  aes256CbcDecryptSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt KeyPairAt OptBoxSliceOwn OptProtoChainKeyOwn OptSenderChainAt
  OptVecU8Own PrivateKeyAt ProtoChainData ProtoChainOwn ProtoChainSliceOwn ProtoSessionData
  ProtocolAddressOwn PublicKeyAt RatchetStateOwn RustBoxSliceOwn RustVecU8Own SessionStructureOwn
  SignalMessageOwn TripleRatchetOwn TripleRatchetResultOwn VecProtoChainOwn
  VecProtoMessageKeyOwn messageTypeByte resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  privateKeySerializeSym privateKeySerializeSpec privateKeySerializeSpec_frameX16
  privateKeySerializeSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step
  reaches_forget_ptsTo reaches_mat_uninit reaches_merge_uninit
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  trApplyPhysNeed trApplySlotsNeed trApplyStackNeed
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsPlacement CoinsState coinsDraw coinsFillSpec coins_fill_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn ConsumeMessageKeyResultOwn CreateChainResultOwn FindRecvChainKeyResultOwn
  LocalIkResultOwn MessageKeyGenVal MessageKeyGenValOwn MessageKeysAt RemoteIkResultOwn
  SpqrRecvResultOwn ratchetConsumeMessageKeySym serializeProtocolAddresses
  trApplyToSessionStateSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  isSameAccountBool privateKeyDerivePubBytesSpec_frameX16
  privateKeyDerivePubBytesSpec_frameX30 publicKeySerializeSpec_frameX16
  publicKeySerializeSpec_frameX30 signalMessageVerifyMacSpec_frameX16
  signalMessageVerifyMacSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  clearUnackPreKeyMsgSpec_frameX16 clearUnackPreKeyMsgSpec_frameX30
  sessionStateLocalIkSpec_frameX16 sessionStateLocalIkSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyTrProto chainKeyToPbSpec_frameX16 chainKeyToPbSpec_frameX30 evalMkgGenerateKeys
  mkgGenerateKeysSpec_frameX16 mkgGenerateKeysSpec_frameX30
  ratchetFindRecvChainKeySpec_frameX16 ratchetFindRecvChainKeySpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  spqrRecvSpec_frameX16 spqrRecvSpec_frameX30
  trFromSessionStateSpec_frameX16 trFromSessionStateSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  protocolAddressFmtSpec protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30
  protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  RelocAt ofNat64_toNat pure_eq_emp reloc_optChainKey reloc_pair reloc_ptsTo reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len reloc_optSenderChain reloc_publicKey serializeProtocolAddresses_isSome
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_rt_ctx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom)
open BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers (
  RatchetStateOwnProto RecvChainsMatchKeys TripleRatchetOwnProto
  consumeMkZeroJumpProtoSpec consumeMkZeroJumpProtoSpec_frameX16
  consumeMkZeroJumpProtoSpec_frameX30
  trApplyToSessionStateProtoSpec trApplyToSessionStateProtoSpec_frameX16
  trApplyToSessionStateProtoSpec_frameX30
)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  evalTryDecryptBug03 synProtocolOps synTryHappyDom
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (
  synTryDecryptHappySpec
)
open BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon (
  Bug03TryTrace Words264At bug03_tryDecrypt_budgets chainKeyAt_eq_ptsTo36
  clampScalar_bytes_eq clamp_byte0_eq clamp_byte31_bfxil_eq
  copy32_local_ik_bytes copy32_remote_ik_bytes expose_box_slice_lt
  expose_mkgSeed_88 expose_vecU8_for_borrow findReceiverChainIndex_append_self
  findReceiverChainIndex_none_of_key_none ireloc_protoChainSlice
  pack_pollReadyVec_some_of_aes prevCtr_sub_eq protoChainSliceOwn_append_one
  ptsTo_eq_words264 ptsTo_split32_2Q ratchetStateOwn_eq_proto
  recvChainsMatchKeys_append_one reloc_optVecU8 reloc_tripleRatchetProto
  rustVecU8Own_fresh serializeProtocolAddresses_trunc8 split_ptsTo32_4_8_16_4
  split_ptsTo36_16_4_16 split_ptsTo_word128 split_ptsTo_word32 split_ptsTo_word64
  tripleRatchetOwn_eq_proto unpack_bug03_try_trace vecProtoMessageKeyOwn_empty
)

/-- Mutated `try_decrypt_with_state<Coins>` code atom for `Synthetic/Bug03`. -/
abbrev bug03TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

/-- Mutated `<String as fmt::Write>` vtable `AtomId` referenced at `0x408..0x40c`. -/
abbrev bug03FmtVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId

@[local simp] private theorem coinsFillSpec_frameX16 (pl : LinkPlacement) (dq : Dfrac)
    (dst next : BitVec 64) (old tape : List (BitVec 8)) :
    (coinsFillSpec pl dq dst next old tape).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] private theorem coinsFillSpec_frameX30 (pl : LinkPlacement) (dq : Dfrac)
    (dst next : BitVec 64) (old tape : List (BitVec 8)) :
    (coinsFillSpec pl dq dst next old tape).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  sessionStateLocalIkSpec_frameX16 sessionStateLocalIkSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  trFromSessionStateSpec_frameX16 trFromSessionStateSpec_frameX30
  ratchetFindRecvChainKeySpec_frameX16 ratchetFindRecvChainKeySpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  privateKeySerializeSpec_frameX16 privateKeySerializeSpec_frameX30
  chainKeyToPbSpec_frameX16 chainKeyToPbSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30
  consumeMkZeroJumpProtoSpec_frameX16 consumeMkZeroJumpProtoSpec_frameX30
  spqrRecvSpec_frameX16 spqrRecvSpec_frameX30
  mkgGenerateKeysSpec_frameX16 mkgGenerateKeysSpec_frameX30
  signalMessageVerifyMacSpec_frameX16 signalMessageVerifyMacSpec_frameX30
  aes256CbcDecryptSpec_frameX16 aes256CbcDecryptSpec_frameX30
  trApplyToSessionStateProtoSpec_frameX16 trApplyToSessionStateProtoSpec_frameX30
  clearUnackPreKeyMsgSpec_frameX16 clearUnackPreKeyMsgSpec_frameX30

private theorem bv64_1424_sub_128 (p : BitVec 64) : p + 1424#64 - 128#64 = p + 1296#64 := by bv_omega
private theorem bv64_1424_sub_224 (p : BitVec 64) : p + 1424#64 - 224#64 = p + 1200#64 := by bv_omega
private theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    (BitVec.zeroExtend 64 (x.truncate 32)).truncate 8 = x.truncate 8 := by bv_omega
private theorem trunc32_zext64 (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).truncate 32 = x := by bv_omega

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             rw [hseg]))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm)
               (by sep_frame; exact Entails.rfl) ?_))

local macro "forget_u" p:term:max n:term:max : tactic =>
  `(tactic| refine reaches_forget_ptsTo $p $n
      (by (try dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64, ptsToU128]); sep_frame; exact Entails.rfl)
      (by simp [leBytes16, leBytes32, leBytes64, leBytes128]) ?_)

/-! ## 1. Narrow Callee Dependencies & Local Helpers -/

/-- Narrow layout-generic callee dependencies for `bug03_try_decrypt_happy_ok`. -/
structure Bug03TryDecryptDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (abortPre : SepProp := emp) : Prop where
  no_veneers : ∀ off, pl.veneerAt bug03TryDecryptAtom.id off = none
  vt_fmt : pl.atomAddr bug03FmtVtId = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id
  code_td : ctx ⊢ CodeAtomLoaded bug03TryDecryptAtom pl
  rt_pl : RuntimePlacement pl
  coins_pl : CoinsPlacement pl
  rt_ctx : ctx ⊢ RuntimeLoadedCtx pl
  coins_ctx : ctx ⊢ CoinsCodeCtx pl
  m_ctx : ctx ⊢ m.Ctx
  memcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  priv_ser : ∀ sretPtr skPtr dq sk pa sa,
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privateKeySerializeSpec m sretPtr skPtr dq sk pa sa)
  consume_mk_proto : ∀ sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqAddr
      rs rcChs theirEk ck msgType addrStr ci ch0 pa sa stackNeed,
    480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤ stackNeed →
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (consumeMkZeroJumpProtoSpec realCrypto.F m.Heap m.Block sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 pa sa stackNeed)
  tr_apply_proto : ∀ trPtr statePtr tr rcChs sd sc pa sa physNeed slotsNeed stackNeed,
    trApplyPhysNeed ≤ physNeed → trApplySlotsNeed ≤ slotsNeed → trApplyStackNeed m ≤ stackNeed →
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateProtoSpec m.Heap m.Block trPtr statePtr tr rcChs sd sc
        pa sa physNeed slotsNeed stackNeed)
  pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K synProtocolOps abortPre
  fmt_ok : ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa synProtocolOps.callPhys synProtocolOps.callSlots
        synProtocolOps.callStack)

private def CalleeSavedStack (fb : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (fb + 1424#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (fb + 1440#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (fb + 1456#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (fb + 1472#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (fb + 1488#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (fb + 1504#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private theorem bv64_add_bound {p : BitVec 64} {off n cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (hcap : cap < 2 ^ 64) (h : off + n ≤ cap) :
    (p + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  by_cases hn : n = 0
  · subst hn; simp only [Nat.add_zero]; exact Nat.le_of_lt (p + BitVec.ofNat 64 off).isLt
  · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_add_mod8 {p : BitVec 64} {off cap : Nat}
    (hp8 : p.toNat % 8 = 0) (hp : p.toNat + cap ≤ 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hoff : off < cap) (h8 : off % 8 = 0) :
    (p + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, ofNat64_toNat (by omega)]
  rw [Nat.mod_eq_of_lt (show p.toNat + off < 2 ^ 64 by omega)]
  omega

private theorem bv64_add_mod4 {p : BitVec 64} {off cap : Nat}
    (hp8 : p.toNat % 8 = 0) (hp : p.toNat + cap ≤ 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hoff : off < cap) (h4 : off % 4 = 0) :
    (p + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, ofNat64_toNat (by omega)]
  rw [Nat.mod_eq_of_lt (show p.toNat + off < 2 ^ 64 by omega)]
  omega

private theorem simdCsEq_step' {r0 r1 r1' r2 : MachineRegs}
    (h1 : SimdCsEq r0 r1) (h2 : CalleeSavedPreserved r1' r2)
    (heq : SimdCsEq r1 r1' := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) : SimdCsEq r0 r2 := by
  dsimp only [SimdCsEq] at h1 heq ⊢
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨f8, f9, f10, f11, f12, f13, f14, f15⟩ := heq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨d8.trans (f8.trans e8), d9.trans (f9.trans e9), d10.trans (f10.trans e10),
    d11.trans (f11.trans e11), d12.trans (f12.trans e12), d13.trans (f13.trans e13),
    d14.trans (f14.trans e14), d15.trans (f15.trans e15)⟩

private theorem ptsTo_pair64_eq (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo p dq (leBytes64 a ++ leBytes64 b) = (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by simp [leBytes64])
  rw [show (leBytes64 a).length = 8 from rfl] at h
  exact h

private theorem ptsTo_pair128_eq (p : BitVec 64) (a b : BitVec 128) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) =
      (ptsToU128 p .full a ∗ ptsToU128 (p + 16#64) .full b) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes128 a) (bs2 := leBytes128 b)
    (by simp [leBytes128])
  rw [show (leBytes128 a).length = 16 from rfl] at h
  exact h

private theorem ptsTo_pair128_rev_eq (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) =
      ptsTo p .full bs := by
  rw [ptsTo_pair128_eq, ← ptsTo_split32_2Q p .full bs h]

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a :=
  AtomSep.word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by
  rw [AtomSep.word64OfBytesLE_append_leBytes64_eight a (leBytes64 b),
      AtomSep.Pure.word64OfBytesLE_leBytes64]

@[local simp]
private theorem readSlice_zero_leBytes128_pair (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  unfold AtomSep.Pure.readSlice leBytes128; rfl

@[local simp]
private theorem word128OfBytesLE_leBytes128_pair_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have h : leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0) = leBytes128 a := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) h

@[local simp]
private theorem word128OfBytesLE_leBytes128_pair_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have ha : (leBytes128 a).length = 16 := rfl
  have hb : (leBytes128 b).length = 16 := rfl
  have h : leBytes128 (word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16) = leBytes128 b := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb]),
      List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) h

private theorem split_ptsTo88 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 88) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
       ptsToU32 (p + 4#64) .full (word32OfBytesLE (bs.drop 4) 0) ∗
       ptsTo (p + 8#64) .full
         (leBytes64 (word64OfBytesLE (bs.drop 8) 0) ++ leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
       ptsToU128 (p + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
       ptsToU128 (p + 40#64) .full (word128OfBytesLE (bs.drop 40) 0) ∗
       ptsToU128 (p + 56#64) .full (word128OfBytesLE (bs.drop 56) 0) ∗
       ptsToU128 (p + 72#64) .full (word128OfBytesLE (bs.drop 72) 0)) := by
  rw [split_ptsTo_word32 p .full (n := 84) h,
      split_ptsTo_word32 (p + 4#64) .full (n := 80) (by simp [h]),
      split_ptsTo_word64 ((p + 4#64) + 4#64) .full (n := 72) (by simp [h]),
      split_ptsTo_word64 (((p + 4#64) + 4#64) + 8#64) .full (n := 64) (by simp [h]),
      split_ptsTo_word128 ((((p + 4#64) + 4#64) + 8#64) + 8#64) .full (n := 48) (by simp [h]),
      split_ptsTo_word128 (((((p + 4#64) + 4#64) + 8#64) + 8#64) + 16#64) .full (n := 32) (by simp [h]),
      split_ptsTo_word128 ((((((p + 4#64) + 4#64) + 8#64) + 8#64) + 16#64) + 16#64) .full (n := 16) (by simp [h]),
      split_ptsTo_word128 (((((((p + 4#64) + 4#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) .full (n := 0) (by simp [h]),
      show List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 8 (List.drop 8 (List.drop 4 (List.drop 4 bs))))))) = [] by simp [h],
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have hp8 := ptsTo_pair64_eq (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0)
    (word64OfBytesLE (bs.drop 16) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp8
  rw [hp8]; simp only [sepConj_assoc]

private theorem split_ptsTo24_Q_u64 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p .full (n := 8) h,
      split_ptsTo_word64 (p + 16#64) .full (n := 0) (by simp [h]),
      show (bs.drop 16).drop 8 = [] by simp [h], ptsTo_nil, sepConj_emp]

private theorem ptsToU64_pair_u128 (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsToU128 p .full (b ++ a) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by simp [leBytes64])
  rw [show (leBytes64 a).length = 8 from rfl] at h1
  change (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) = _
  rw [← h1]
  unfold ptsToU128
  rw [AtomSep.Pure.leBytes128_append]

private theorem word128_zero_to_replicate32 (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128 ++ leBytes128 0#128) =
      ptsTo p .full (List.replicate 32 0#8) :=
  rfl

private theorem split_ptsTo32_1_30_1 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs[0]'(by omega)) ∗
       ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
       ptsToU8 (p + 31#64) .full (bs[31]'(by omega))) := by
  have h0 : bs = [bs[0]'(by omega)] ++ ((bs.drop 1).take 30 ++ [bs[31]'(by omega)]) := by
    list_solve
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [bs[0]'(by omega)])
    (bs2 := (bs.drop 1).take 30 ++ [bs[31]'(by omega)]) (by simp [h])
  have h2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := (bs.drop 1).take 30)
    (bs2 := [bs[31]'(by omega)]) (by simp [h])
  simp only [List.length_cons, List.length_nil, List.length_take, List.length_drop, h,
    Nat.reduceSub, Nat.min_eq_left (by decide : 30 ≤ 31), BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  conv_lhs => rw [h0]
  rw [h1, h2]; rfl

private theorem pack_clamped_32 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 32) :
    (ptsToU8 p .full (bs[0]'(by omega) &&& 0xf8#8) ∗
     ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
     ptsToU8 (p + 31#64) .full ((bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8)) =
      ptsTo p .full (clampScalar ⟨bs, h⟩).toList := by
  rw [← clampScalar_bytes_eq bs h]
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [bs[0]'(by omega) &&& 0xf8#8])
    (bs2 := (bs.drop 1).take 30 ++ [(bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8]) (by simp [h])
  have h2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := (bs.drop 1).take 30)
    (bs2 := [(bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8]) (by simp [h])
  simp only [List.length_cons, List.length_nil, Nat.zero_add, List.length_take, List.length_drop, h,
    Nat.reduceSub, Nat.min_eq_left (by decide : 30 ≤ 31), BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  change ptsTo p .full _ ∗ ptsTo (p + 1#64) .full _ ∗ ptsTo (p + 31#64) .full _ = _
  rw [← h2, ← h1, List.append_assoc]

private theorem madd_104_bv (n : Nat) (base : BitVec 64) (h : 104 * n < 2 ^ 64) :
    base + BitVec.ofNat 64 n * 104#64 = base + BitVec.ofNat 64 (104 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem readSlice_word32 {bs : List (BitVec 8)} {off : Nat} (h : off + 4 ≤ bs.length) :
    word32OfBytesLE (AtomSep.Pure.readSlice bs off 4) 0 = word32OfBytesLE bs off := by
  have h1 := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := off) h
  have h2 : AtomSep.Pure.readSlice bs off 4 = leBytes32 (word32OfBytesLE bs off) := by
    simp [AtomSep.Pure.readSlice, h1]
  rw [h2, AtomSep.Pure.word32OfBytesLE_leBytes32]

private theorem readSlice_word16 {bs : List (BitVec 8)} {off : Nat} (h : off + 2 ≤ bs.length) :
    word16OfBytesLE (AtomSep.Pure.readSlice bs off 2) 0 = word16OfBytesLE bs off := by
  have h1 := AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs) (off := off) h
  have h2 : AtomSep.Pure.readSlice bs off 2 = leBytes16 (word16OfBytesLE bs off) := by
    simp [AtomSep.Pure.readSlice, h1]
  rw [h2, AtomSep.Pure.word16OfBytesLE_leBytes16]

private theorem readSlice_word64 {bs : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = word64OfBytesLE bs off := by
  have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) h
  have h2 : AtomSep.Pure.readSlice bs off 8 = leBytes64 (word64OfBytesLE bs off) := by
    simp [AtomSep.Pure.readSlice, h1]
  rw [h2, AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem readSlice_byte {bs : List (BitVec 8)} {off : Nat} (h : off < bs.length) :
    (AtomSep.Pure.readSlice bs off 1).getD 0 0#8 = bs[off]'h := by
  simp [AtomSep.Pure.readSlice, h]

private theorem readSlice16_word64_0 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word64OfBytesLE bs off := by
  have h1 : (AtomSep.Pure.readSlice bs off 16).take 8 = AtomSep.Pure.readSlice bs off 8 := by
    simp [AtomSep.Pure.readSlice, List.take_take]
  have h2 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
      leBytes64 (word64OfBytesLE bs off) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [AtomSep.Pure.readSlice]; omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, h1]; rfl
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun l => word64OfBytesLE l 0) h2

private theorem readSlice16_word64_8 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8 = word64OfBytesLE bs (off + 8) := by
  have h1 : ((AtomSep.Pure.readSlice bs off 16).drop 8).take 8 =
      AtomSep.Pure.readSlice bs (off + 8) 8 := by
    simp [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]
  have h2 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8) =
      leBytes64 (word64OfBytesLE bs (off + 8)) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [AtomSep.Pure.readSlice]; omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), h1]; rfl
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun l => word64OfBytesLE l 0) h2

private noncomputable def TryDecryptPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sdAfter : ProtoSessionData)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (pt : List (BitVec 8)) (physAvail slotsAvail : Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (tryDecryptStackNeed m synProtocolOps) ∗
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤ pa ∧
        slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤ sa⌝ ∗
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
      SessionStructureOwn m.Block statePtr .full sdAfter ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CoinsState pl dqTape np' tp' ∗
      CliHwStorageInv pl ∗
      m.Heap pa sa

private theorem trunc8_zext64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  revert b; decide

private theorem ofNat64_add_one_ne_zero {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n + 1#64 ≠ 0#64 := by
  intro h; have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)] at ht
  change n + 1 = 0 at ht; omega

private theorem aes_out_va_bound {outPtr : BitVec 64} {pt : List (BitVec 8)} {ctLen : Nat}
    (hlt : pt.length < ctLen) (h63 : ctLen < 2 ^ 63) :
    (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ⊢
      ⌜outPtr.toNat + ctLen ≤ 2 ^ 64⌝ ∗
      ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) := by
  have hlim : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  refine Entails.trans (sepConj_mono_right _ (extract_pers (ptsToUninit_va_bound (by omega)))) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(outPtr + BitVec.ofNat 64 pt.length).toNat + (ctLen - pt.length) ≤ Arm64.USER_VA_LIMIT⌝ ∗
      (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)))
    (pure_sepConj_elim_left fun hu => ?_)
  cases pt with
  | nil =>
    refine pure_sepConj_intro_left ?_ Entails.rfl
    simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero] at hu; omega
  | cons b bs =>
    refine Entails.trans (sepConj_mono_left _ (extract_pers (ptsTo_va_bound (List.cons_ne_nil b bs)))) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜outPtr.toNat + (b :: bs).length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        (ptsTo outPtr .full (b :: bs) ∗ ptsToUninit (outPtr + BitVec.ofNat 64 (b :: bs).length) (ctLen - (b :: bs).length)))
      (pure_sepConj_elim_left fun hp => pure_sepConj_intro_left ?_ Entails.rfl)
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat = outPtr.toNat + (b :: bs).length := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu; omega

private theorem prev_ctr_sub_eq (idx : BitVec 32) :
    idx - BitVec.truncate 32
        (if (idx == BitVec.truncate 32 0#64) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
      if (idx == 0#32) = true then 0#32 else idx - 1#32 := by
  by_cases h : idx = 0#32 <;> simp [h]

private theorem clamp_byte31_exact (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (64#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide

private theorem trunc16_zext64 (w : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by
  bv_omega

private theorem readSlice_leBytes64_1_7 (w : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 w) 1 7 = (leBytes64 w).drop 1 := by
  unfold AtomSep.Pure.readSlice leBytes64; rfl

private theorem writeSlice_local_ik_gen (dst c0 c3 c7 c15 c23 c31 : List (BitVec 8))
    (hd : dst.length = 32) (h0 : c0.length = 4) (h3 : c3.length = 4)
    (h7 : c7.length = 8) (h15 : c15.length = 8) (h23 : c23.length = 8) (h31 : c31.length = 1) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice
              (AtomSep.Pure.writeSlice dst 0 c0) 3 c3) 31 c31)
          7 c7) 15 c15) 23 c23 =
      c0.take 3 ++ c3 ++ c7 ++ c15 ++ c23 ++ c31 := by
  have hs1 : AtomSep.Pure.writeSlice dst 0 c0 = c0 ++ dst.drop 4 := by list_solve
  rw [hs1]
  have hs2 : AtomSep.Pure.writeSlice (c0 ++ dst.drop 4) 3 c3 = c0.take 3 ++ c3 ++ dst.drop 7 := by
    list_solve
  rw [hs2]
  have hs3 : AtomSep.Pure.writeSlice (c0.take 3 ++ c3 ++ dst.drop 7) 31 c31 =
      c0.take 3 ++ c3 ++ (dst.drop 7).take 24 ++ c31 := by list_solve
  rw [hs3]
  have hs4 : AtomSep.Pure.writeSlice (c0.take 3 ++ c3 ++ (dst.drop 7).take 24 ++ c31) 7 c7 =
      c0.take 3 ++ c3 ++ c7 ++ (dst.drop 15).take 16 ++ c31 := by list_solve
  rw [hs4]
  have hs5 : AtomSep.Pure.writeSlice (c0.take 3 ++ c3 ++ c7 ++ (dst.drop 15).take 16 ++ c31) 15 c15 =
      c0.take 3 ++ c3 ++ c7 ++ c15 ++ (dst.drop 23).take 8 ++ c31 := by list_solve
  rw [hs5]
  set pref := c0.take 3 ++ c3 ++ c7 ++ c15
  have hpref : pref.length = 23 := by simp [pref, h0, h3, h7, h15]
  have hmid : ((dst.drop 23).take 8).length = 8 := by simp [hd]
  unfold AtomSep.Pure.writeSlice
  rw [h23, List.append_assoc pref, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega), List.drop_append, hpref,
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 23 + 8 - 23 = 8 from rfl, List.drop_append, hmid,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]

private theorem writeSlice_loc7_eq (loc7 c0 c3 : List (BitVec 8))
    (h7 : loc7.length = 7) (h0 : c0.length = 4) (h3 : c3.length = 4) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice loc7 0 c0) 3 c3 = c0.take 3 ++ c3 := by
  have hs1 : AtomSep.Pure.writeSlice loc7 0 c0 = c0 ++ loc7.drop 4 := by list_solve
  rw [hs1]
  unfold AtomSep.Pure.writeSlice
  rw [h3, List.take_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by simp [h0, h7]), List.append_nil]

private theorem writeSlice_local_ik_eq (dst bs : List (BitVec 8))
    (hd : dst.length = 32) (hb : bs.length = 32) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice
              (AtomSep.Pure.writeSlice dst 0 (leBytes32 (word32OfBytesLE bs 0)))
              3 (leBytes32 (word32OfBytesLE bs 3)))
            31 [bs[31]'(by omega)])
          7 (leBytes64 (word64OfBytesLE bs 7)))
        15 (leBytes64 (word64OfBytesLE bs 15)))
      23 (leBytes64 (word64OfBytesLE bs 23)) = bs := by
  rw [writeSlice_local_ik_gen dst _ _ _ _ _ _ hd rfl rfl rfl rfl rfl rfl]
  exact copy32_local_ik_bytes bs hb

private theorem writeSlice_remote_ik_gen (dst c0 c4 c6 c7 c15 c23 c31 : List (BitVec 8))
    (hd : dst.length = 32) (h0 : c0.length = 4) (h4 : c4.length = 2) (h6 : c6.length = 1)
    (h7 : c7.length = 8) (h15 : c15.length = 8) (h23 : c23.length = 8) (h31 : c31.length = 1) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice
              (AtomSep.Pure.writeSlice
                (AtomSep.Pure.writeSlice dst 0 c0) 6 c6) 15 c15) 4 c4)
          7 c7) 23 c23) 31 c31 =
      c0 ++ c4 ++ c6 ++ c7 ++ c15 ++ c23 ++ c31 := by
  have hs1 : AtomSep.Pure.writeSlice dst 0 c0 = c0 ++ dst.drop 4 := by list_solve
  rw [hs1]
  have hs2 : AtomSep.Pure.writeSlice (c0 ++ dst.drop 4) 6 c6 =
      c0 ++ (dst.drop 4).take 2 ++ c6 ++ dst.drop 7 := by list_solve
  rw [hs2]
  have hs3 : AtomSep.Pure.writeSlice (c0 ++ (dst.drop 4).take 2 ++ c6 ++ dst.drop 7) 15 c15 =
      c0 ++ (dst.drop 4).take 2 ++ c6 ++ (dst.drop 7).take 8 ++ c15 ++ dst.drop 23 := by list_solve
  rw [hs3]
  have hs4 : AtomSep.Pure.writeSlice (c0 ++ (dst.drop 4).take 2 ++ c6 ++ (dst.drop 7).take 8 ++ c15 ++ dst.drop 23) 4 c4 =
      c0 ++ c4 ++ c6 ++ (dst.drop 7).take 8 ++ c15 ++ dst.drop 23 := by list_solve
  rw [hs4]
  have hs5 : AtomSep.Pure.writeSlice (c0 ++ c4 ++ c6 ++ (dst.drop 7).take 8 ++ c15 ++ dst.drop 23) 7 c7 =
      c0 ++ c4 ++ c6 ++ c7 ++ c15 ++ dst.drop 23 := by list_solve
  rw [hs5]
  have hs6 : AtomSep.Pure.writeSlice (c0 ++ c4 ++ c6 ++ c7 ++ c15 ++ dst.drop 23) 23 c23 =
      c0 ++ c4 ++ c6 ++ c7 ++ c15 ++ c23 ++ dst.drop 31 := by list_solve
  rw [hs6]
  set pref := c0 ++ c4 ++ c6 ++ c7 ++ c15 ++ c23
  have hpref : pref.length = 31 := by simp [pref, h0, h4, h6, h7, h15, h23]
  unfold AtomSep.Pure.writeSlice
  rw [h31, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_eq_nil_of_le (by simp [hpref, hd]), List.append_nil]

private theorem writeSlice_remote_ik_eq (dst bs : List (BitVec 8))
    (hd : dst.length = 32) (hb : bs.length = 32) :
    let w0 := word32OfBytesLE bs 0
    let h4 := word16OfBytesLE bs 4
    let x8 := word64OfBytesLE bs 6
    let x9 := word64OfBytesLE bs 14
    let b22 := bs[22]'(by omega)
    let x12 := word64OfBytesLE bs 23
    let b31 := bs[31]'(by omega)
    let x11 := word64OfBytesLE ((leBytes64 x8).drop 1 ++ [x9.truncate 8]) 0
    let x9e := (((BitVec.zeroExtend 64 b22) ++ x9) >>> 8).truncate 64
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice
              (AtomSep.Pure.writeSlice
                (AtomSep.Pure.writeSlice dst 0 (leBytes32 w0))
                6 [x8.truncate 8])
              15 (leBytes64 x9e))
            4 (leBytes16 h4))
          7 (leBytes64 x11))
        23 (leBytes64 x12))
      31 [b31] = bs := by
  dsimp only
  have hx11 : leBytes64 (word64OfBytesLE ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++
      [(word64OfBytesLE bs 14).truncate 8]) 0) =
      (leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8] := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes64])]
    simp [leBytes64]
  rw [hx11]
  rw [writeSlice_remote_ik_gen dst _ _ _ _ _ _ _ hd rfl rfl rfl (by simp [leBytes64]) rfl rfl rfl]
  exact copy32_remote_ik_bytes bs hb

private theorem readSlice_writeSlice_scr1 (buf w8 : List (BitVec 8)) (b : BitVec 8)
    (hbuf : 9 ≤ buf.length) (hw8 : w8.length = 8) :
    AtomSep.Pure.readSlice
      (AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice buf 8 [b]) 0 w8) 1 8 =
      w8.drop 1 ++ [b] := by
  list_solve

/-! ## 2. Stage 5 (`0x654 → ret`): MAC Verify, AES-CBC Decrypt, `apply_to_session_state`, Return -/

set_option maxHeartbeats 800000 in
private theorem stage5_mac_aes_apply {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug03TryDecryptDeps onExit pl ctx m abortPre)
    (rb0 rb5 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr np1 : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (_sd sd1 sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tp1 pt : List (BitVec 8)) (physAvail slotsAvail pa5 sa5 : Nat)
    (tr1 : TripleRatchet (List (BitVec 8))) (rcChs2 : List ProtoChainData)
    (scNew : SenderChain) (mks : MessageKeys) (spqrOut : Recv)
    (spqrCap : Nat) (spqrPtr : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (hbud_stk : 1520 ≤ tryDecryptStackNeed m synProtocolOps ∧
      synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      trApplyStackNeed m ≤ tryDecryptStackNeed m synProtocolOps - 1520)
    (hsp5 : rb5.sp = rb0.sp - 1520#64) (hx29 : rb5.x29 = (rb0.sp - 1520#64) + 1424#64)
    (hx19 : rb5.x19 = sretPtr) (hx20 : rb5.x20 = (rb0.sp - 1520#64) + 336#64)
    (hx21 : rb5.x21 = statePtr) (hx22 : rb5.x22 = smPtr)
    (hx24 : rb5.x24 = BitVec.ofNat 64 spqrOut.state.length)
    (hx27 : rb5.x27 = (rb0.sp - 1520#64) + 72#64)
    (hx28 : rb5.x28 = (rb0.sp - 1520#64) + 1296#64)
    (hsimd5 : SimdCsEq rb0 rb5)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsender_nz : senderPtr ≠ 0#64)
    (hsm_addrs : smAddrs = sm.addresses)
    (hser_s : (serviceIdParse uuidTryParse senderName).isSome)
    (hser_r : (serviceIdParse uuidTryParse recipientName).isSome)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_ct_max : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsc_new : tr1.ratchet.senderChain = some scNew)
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_c63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hmac : sm.verifyMacWithAddresses realCrypto.F
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr1.remoteIdentityKey tr1.localIdentityKey mks.macKey = true)
    (haes : aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
      (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hsd_final :
      { { applyTrProto { tr1 with pqrState := spqrOut.state } sd1 with receiverChains := rcChs2 } with
        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter)
    (hpa5 : 2 * synProtocolOps.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa5)
    (hsa5 : 2 * synProtocolOps.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa5)
    (hpa_fin : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤
      pa5 - synProtocolOps.callPhys - mallocPhysCost sm.ciphertext.length - synProtocolOps.callPhys)
    (hsa_fin : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤
      sa5 - synProtocolOps.callSlots - mallocSlotsCost sm.ciphertext.length - synProtocolOps.callSlots) :
    let fb := rb0.sp - 1520#64
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x654#64)
      (ctx ∗ regsOwn rb5 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1520) ∗
       ptsToUninit fb 16 ∗
       ptsToU64 (fb + 16#64) .full (BitVec.ofNat 64 spqrCap) ∗
       ptsToUninit (fb + 24#64) 8 ∗
       ptsToU64 (fb + 32#64) .full spqrPtr ∗
       ptsToUninit (fb + 40#64) 8 ∗
       ptsToU64 (fb + 48#64) .full receiverPtr ∗
       ptsToU64 (fb + 56#64) .full smPtr ∗
       ptsToU64 (fb + 64#64) .full senderPtr ∗
       TripleRatchetOwnProto m.Block (fb + 72#64) .full tr1 rcChs2 ∗
       ptsToUninit (fb + 336#64) 960 ∗
       MessageKeysAt (fb + 1296#64) .full mks ∗
       ptsToUninit (fb + 1380#64) 44 ∗
       CalleeSavedStack fb rb0 ∗
       ptsToUninit sretPtr 48 ∗
       SessionStructureOwn m.Block statePtr .full sd1 ∗
       ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
       SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
       CoinsState pl dqTape np1 tp1 ∗
       AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
       (if spqrCap = 0 then emp
        else ptsTo spqrPtr .full spqrOut.state ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length)
            (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap) ∗
       m.Heap pa5 sa5)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m synProtocolOps) ∗
        ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          ⌜physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤ pa ∧
            slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤ sa⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full sdAfter ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CoinsState pl dqTape np' tp' ∗
          CliHwStorageInv pl ∗
          m.Heap pa sa) := by
  intro fb
  change Reaches onExit _ _
    (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
      dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
      recipientName recipientDev32 pt physAvail slotsAvail)
  have hcode := deps.code_td
  have v674 := deps.no_veneers 0x674
  have v6b0 := deps.no_veneers 0x6b0
  have v6e4 := deps.no_veneers 0x6e4
  have v4d4 := deps.no_veneers 0x4d4
  have v4e0 := deps.no_veneers 0x4e0
  have v4e8 := deps.no_veneers 0x4e8
  have hfb_toNat : fb.toNat = rb0.sp.toNat - 1520 := by
    dsimp only [fb]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1520 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod16 : fb.toNat % 16 = 0 := by omega
  have hfb_mod8 : fb.toNat % 8 = 0 := by omega
  have hfb_bnd : fb.toNat + 1520 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hstk_1520 : 1520 ≤ tryDecryptStackNeed m synProtocolOps := hbud_stk.1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.1
  have hstk_free : m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.1
  have hstk_aes : 4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed 262144)) ≤
      tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.2.1
  have hstk_trApply : trApplyStackNeed m ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.2.2
  have hstk_80 : 80 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := by omega
  have hcp_val : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_val : synProtocolOps.callSlots = 896 := rfl
  have hpa5_n : 2 * 5500000 + mallocPhysCost sm.ciphertext.length ≤ pa5 := hpa5
  have hsa5_n : 2 * 896 + mallocSlotsCost sm.ciphertext.length ≤ sa5 := hsa5
  have hrb5_eq : rb5 = { rb5 with
      sp := fb, x29 := fb + 1424#64, x19 := sretPtr, x20 := fb + 336#64,
      x21 := statePtr, x22 := smPtr, x24 := BitVec.ofNat 64 spqrOut.state.length,
      x27 := fb + 72#64, x28 := fb + 1296#64 } := by
    cases rb5; dsimp only at hsp5 hx29 hx19 hx20 hx21 hx22 hx24 hx27 hx28
    rw [hsp5, hx29, hx19, hx20, hx21, hx22, hx24, hx27, hx28]
  rw [hrb5_eq] at hsimd5 ⊢
  -- Open `TripleRatchetOwnProto` and `MessageKeysAt` for `verify_mac_with_addresses` (`0x674`).
  sep_rw [(by unfold TripleRatchetOwnProto; exact Entails.rfl :
      TripleRatchetOwnProto m.Block (fb + 72#64) .full tr1 rcChs2 ⊢ _)]
  sep_rw [(by unfold MessageKeysAt; exact Entails.rfl :
      MessageKeysAt (fb + 1296#64) .full mks ⊢ _)]
  sym_open_inv as ⟨htr1_264, hmkg_84⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  split_seg (fb + 336#64) [80, 48, 528, 24, 280]
  -- `0x654..0x674`: prepare args and call `verify_mac_with_addresses`.
  sym_steps
  set serAddrs := serializeProtocolAddresses uuidTryParse
    senderName senderDev32 recipientName recipientDev32
  have hser_some : serAddrs ≠ none := by
    have h : serAddrs.isSome = true :=
      serializeProtocolAddresses_isSome senderDev32 recipientDev32 hser_s hser_r
    intro hnone; simp [hnone] at h
  have hmac_call := deps.pext.signal_msg_verify_mac_ok trivial (fb + 416#64) smPtr
    senderPtr receiverPtr (fb + 304#64) (fb + 272#64) (fb + 1328#64) dqSm .full .full .full
    sm smAddrs (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
    serAddrs tr1.remoteIdentityKey tr1.localIdentityKey mks.macKey pa5 sa5
    (fun _ => ⟨dqS, dqR, senderName, recipientName, senderDev32, recipientDev32, rfl, rfl⟩)
  have h416_al : (fb + 416#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h416_48 : (fb + 416#64).toNat + 48 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have h1328_32 : (fb + 1328#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hser_iff : senderPtr = 0#64 ↔ serAddrs = none :=
    ⟨fun h => absurd h hsender_nz, fun h => absurd h hser_some⟩
  have hpa5_call : 5500000 ≤ pa5 := by omega
  have hsa5_call : 896 ≤ sa5 := by omega
  sym_call hmac_call
  have hsimd := simdCsEq_step' hsimd5 hcs
  sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  have hmac' : sm.verifyMacWithAddresses CryptoVerification.LibsignalSpqrV1.sha256Compress
      serAddrs tr1.remoteIdentityKey tr1.localIdentityKey mks.macKey = true := hmac
  simp only [hmac', ↓reduceIte]
  sep_rw [(by unfold LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn; exact Entails.rfl :
      LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn m.Block 1
        (fun p d b => ptsToU8 p d (if b = true then 1#8 else 0#8)) (fb + 416#64) .full (some true) ⊢ _)]
  dsimp only
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨macTail, _, _, hmacTail⟩
  -- `0x678..0x68c`: check `-2` tag & `1#8` bool, fall through to `0x690`!
  sym_steps
  -- Open `SignalMessageOwn` to expose `sm.ciphertext` for `aes_256_cbc_decrypt` (`0x6b0`).
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  sep_rw [expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
  -- Merge `[smPtr+0x18, smPtr+0x20]` into 16B for `0x6a8: ldp x0, x1, [x8, #24]`!
  have hsm_ct_pair := ptsTo_pair64_eq (smPtr + 0x18#64) dqSm ctPtr (BitVec.ofNat 64 sm.ciphertext.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsm_ct_pair
  refine reaches_apply_sub (Entails.of_eq hsm_ct_pair.symm) (by sep_frame; exact Entails.rfl) ?_
  -- `0x690..0x6b0`: load `ctPtr, ctLen` and call `aes_256_cbc_decrypt`.
  sym_steps
  have hck32_len : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hiv16_len : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
  have hpa6_aes : mallocPhysCost sm.ciphertext.length ≤ pa6 := by change _ ≤ pa6; omega
  have hsa6_aes : mallocSlotsCost sm.ciphertext.length ≤ sa6 := by change _ ≤ sa6; omega
  have haes_call := deps.pext.aes256_cbc_decrypt_ok (fb + 992#64) ctPtr (fb + 1296#64) (fb + 1360#64)
    dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa6 sa6
  sym_call haes_call
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
  -- Split 16B `smPtr+0x18` back into two `ptsToU64` and re-pack `SignalMessageOwn` immediately.
  refine reaches_apply_sub (Entails.of_eq hsm_ct_pair) (by sep_frame; exact Entails.rfl) ?_
  set boxParts : SepProp :=
    ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
    ptsToU64 (smPtr + 0x20#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
    ptsTo ctPtr dqSm sm.ciphertext
  refine reaches_apply_sub (sepImp_mp boxParts (RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext))
    (by dsimp only [boxParts]; sep_frame; exact Entails.rfl) ?_
  have hrepack_sm : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
      RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
      ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
      ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
      ptsTo (smPtr + 0x71#64) dqSm smPad7) ⊢
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
    unfold SignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ smPad7)
    rw [pure_eq_emp ⟨hsm120, hsmPad7⟩, emp_sepConj]; sep_perm
  refine reaches_apply_sub hrepack_sm (by sep_frame; exact Entails.rfl) ?_
  -- Open `AesCbcDecResultOwn` (`some pt`).
  sep_rw [(by unfold AesCbcDecResultOwn; rw [haes]; exact Entails.rfl :
      AesCbcDecResultOwn pl m.Block (fb + 992#64) (keyToBytes32 mks.cipherKey)
        (blockToBytesLE mks.iv) sm.ciphertext ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨outPtr, hout_nz, hpt_lt⟩
  have hpt_le : pt.length ≤ sm.ciphertext.length := by omega
  have hct_ne0 : sm.ciphertext.length ≠ 0 := by omega
  sep_rw [aes_out_va_bound hpt_lt hct63]
  sym_open_inv as ⟨hout_bnd⟩
  -- Unpack old `tr1.pqrState` (`fb + 248`) so `0x6cc..0x6e4` can free it if `oldPqrCap ≠ 0`.
  sep_rw [(by unfold RustVecU8Own; exact Entails.rfl :
      RustVecU8Own m.Block (fb + 248#64) .full tr1.pqrState ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨oldPqrCap, oldPqrPtr, h248_24, holdPqr_le, holdPqr_c63, holdPqr_nz, holdPqr_bnd⟩
  -- Pack `[fb+992, fb+1000]` into 16B for `0x6c0: ldr q0, [x22]` and split `fb+464..991` for `fb+784..807`.
  have h992_q := ptsToU64_pair_u128 (fb + 992#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr
  rw [BitVec.add_assoc] at h992_q
  -- First check `0x6b4: ldr x8, [sp, #992]`; step `0x6b4..0x6bc` BEFORE packing `fb+992` to u128!
  sym_steps
  sym_branch hbr_aes_err
  · exfalso; exact ofNat64_add_one_ne_zero hct63 (beq_iff_eq.mp hbr_aes_err)
  -- Now at `0x6c0`: pack `[fb+992, fb+1000]` to u128, split `fb+464..991` to expose `fb+784..807`.
  refine reaches_apply_sub (Entails.of_eq h992_q) (by sep_frame; exact Entails.rfl) ?_
  split_seg (fb + 464#64) [320, 16, 8, 184]
  -- `0x6c0..0x6d8`: copy AES header to `fb+784..807`, load `oldPqrCap` into `x1`, branch `cbz x1`.
  sym_steps
  -- Continuation at `0x6ec` after optional old `pqrState` dealloc (`x9 = fb + 720`).
  have hcont_6ec : ∀ (rb6 : MachineRegs),
      rb6.sp = fb → rb6.x29 = fb + 1424#64 → rb6.x9 = fb + 720#64 →
      rb6.x19 = sretPtr → rb6.x20 = fb + 336#64 →
      rb6.x21 = statePtr → rb6.x24 = BitVec.ofNat 64 spqrOut.state.length →
      SimdCsEq rb0 rb6 →
      Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x6ec#64)
        (ctx ∗ regsOwn rb6 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1520) ∗
         ptsToUninit fb 16 ∗
         ptsToU64 (fb + 16#64) .full (BitVec.ofNat 64 spqrCap) ∗
         ptsToUninit (fb + 24#64) 8 ∗
         ptsToU64 (fb + 32#64) .full spqrPtr ∗
         ptsToUninit (fb + 40#64) 8 ∗
         ptsToU64 (fb + 48#64) .full receiverPtr ∗
         ptsToU64 (fb + 56#64) .full smPtr ∗
         ptsToU64 (fb + 64#64) .full senderPtr ∗
         RatchetStateOwnProto m.Block (fb + 72#64) .full tr1.ratchet rcChs2 ∗
         ptsToU64 (fb + 248#64) .full (BitVec.ofNat 64 oldPqrCap) ∗
         ptsToU64 (fb + 256#64) .full oldPqrPtr ∗
         ptsToU64 (fb + 264#64) .full (BitVec.ofNat 64 tr1.pqrState.length) ∗
         IdentityKeyAt (fb + 272#64) .full tr1.localIdentityKey ∗
         IdentityKeyAt (fb + 304#64) .full tr1.remoteIdentityKey ∗
         ptsToUninit (fb + 336#64) 80 ∗
         ptsToU64 (fb + 416#64) .full resultOkNeg2Word ∗
         ptsToU8 (fb + 424#64) .full 1#8 ∗
         ptsTo (fb + 425#64) .full macTail ∗
         ptsToUninit (fb + 464#64) 320 ∗
         ptsToU128 (fb + 784#64) .full (outPtr ++ BitVec.ofNat 64 sm.ciphertext.length) ∗
         ptsToU64 (fb + 800#64) .full (BitVec.ofNat 64 pt.length) ∗
         ptsToUninit (fb + 808#64) 184 ∗
         ptsToU128 (fb + 992#64) .full (outPtr ++ BitVec.ofNat 64 sm.ciphertext.length) ∗
         ptsToU64 (fb + 1008#64) .full (BitVec.ofNat 64 pt.length) ∗
         ptsToUninit (fb + 1016#64) 280 ∗
         ptsTo (fb + 1296#64) .full (keyToBytes32 mks.cipherKey) ∗
         ptsTo (fb + 1328#64) .full (keyToBytes32 mks.macKey) ∗
         ptsTo (fb + 1360#64) .full (blockToBytesLE mks.iv) ∗
         ptsToU32 (fb + 1376#64) .full mks.counter ∗
         ptsToUninit (fb + 1380#64) 44 ∗
         CalleeSavedStack fb rb0 ∗
         ptsToUninit sretPtr 48 ∗
         SessionStructureOwn m.Block statePtr .full sd1 ∗
         ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
         ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
         SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
         CoinsState pl dqTape np1 tp1 ∗
         AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
         (if spqrCap = 0 then emp
          else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length)
              (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap) ∗
         m.Block outPtr sm.ciphertext.length ∗ ptsTo outPtr .full pt ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (sm.ciphertext.length - pt.length) ∗
         m.Heap pa7 sa7)
        (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
          dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
          recipientName recipientDev32 pt physAvail slotsAvail) := by
    intro rb6 hsp6 hx29_6 hx9_6 hx19_6 hx20_6 hx21_6 hx24_6 hsimd6
    have hrb6_eq : rb6 = { rb6 with
        sp := fb, x29 := fb + 1424#64, x9 := fb + 720#64, x19 := sretPtr, x20 := fb + 336#64,
        x21 := statePtr, x24 := BitVec.ofNat 64 spqrOut.state.length } := by
      cases rb6; dsimp only at hsp6 hx29_6 hx9_6 hx19_6 hx20_6 hx21_6 hx24_6
      rw [hsp6, hx29_6, hx9_6, hx19_6, hx20_6, hx21_6, hx24_6]
    rw [hrb6_eq] at hsimd6 ⊢
    -- Forget dead `[fb+416..463]` and merge `[fb+416..679]` for `0x4d4: memcpy(fb+416, fb+72, 264)`.
    forget_u (fb + 416#64) 8
    forget_u (fb + 424#64) 1
    refine reaches_forget_ptsTo (fb + 425#64) 39 (by sep_frame; exact Entails.rfl) hmacTail ?_
    merge_seg (fb + 416#64) [8, 1, 39, 320]
    split_seg (fb + 416#64) [264, 104]
    split_seg (fb + 336#64) [16, 8, 16, 16, 8, 16]
    split_seg sretPtr [8, 16, 8, 16]
    -- Merge `[fb+248, fb+256]` into 16B for `0x6fc: stp x10, x8, [sp, #248]`!
    forget_u (fb + 248#64) 8
    forget_u (fb + 256#64) 8
    merge_seg (fb + 248#64) [8, 8]
    -- `0x6e8..0x70c -> 0x4b0..0x4d4`: install new `pqrState`, copy AES header to `sretPtr+8..31`, setup `memcpy`.
    sym_steps
    -- Split `ptsTo (fb + 248) 16` written by `0x6fc: stp` back into two `ptsToU64`s!
    have hpqr_pair := ptsTo_pair64_eq (fb + 248#64) .full (BitVec.ofNat 64 spqrCap) spqrPtr
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpqr_pair
    refine reaches_apply_sub (Entails.of_eq hpqr_pair) (by sep_frame; exact Entails.rfl) ?_
    -- Re-pack `TripleRatchetOwnProto` at `fb+72` with `pqrState := spqrOut.state`, then relocate to `fb+416`!
    have hpqr_new : (ptsToU64 (fb + 248#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToU64 (fb + 256#64) .full spqrPtr ∗
        ptsToU64 (fb + 264#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
        (if spqrCap = 0 then emp
         else ptsTo spqrPtr .full spqrOut.state ∗
           ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length)
             (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap)) ⊢
        RustVecU8Own m.Block (fb + 248#64) .full spqrOut.state := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ spqrCap)
      refine Entails.trans ?_ (sepExists_intro _ spqrPtr)
      rw [pure_eq_emp ⟨h248_24, hspqr_le, hspqr_c63, hspqr_nz, hspqr_bnd⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
      sep_perm
    refine reaches_apply_sub hpqr_new (by sep_frame; exact Entails.rfl) ?_
    have h72_264 : (fb + 72#64).toNat + 264 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    have htr_new : (RatchetStateOwnProto m.Block (fb + 72#64) .full tr1.ratchet rcChs2 ∗
        RustVecU8Own m.Block (fb + 248#64) .full spqrOut.state ∗
        IdentityKeyAt (fb + 272#64) .full tr1.localIdentityKey ∗
        IdentityKeyAt (fb + 304#64) .full tr1.remoteIdentityKey) ⊢
        TripleRatchetOwnProto m.Block (fb + 72#64) .full
          { tr1 with pqrState := spqrOut.state } rcChs2 := by
      unfold TripleRatchetOwnProto
      rw [pure_eq_emp h72_264, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    refine reaches_apply_sub htr_new (by sep_frame; exact Entails.rfl) ?_
    have h416_264 : (fb + 416#64).toNat + 264 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    sep_rw [reloc_tripleRatchetProto m.Block .full { tr1 with pqrState := spqrOut.state } rcChs2
      (fb + 72#64) (fb + 416#64) h416_264]
    sym_open_inv as ⟨trRaw264, htrRaw264⟩
    -- `0x4d4`: `memcpy(fb + 416, fb + 72, 264)`.
    sym_call (deps.memcpy .full trRaw264)
    have hsimd6 := simdCsEq_step' hsimd6 hcs
    sym_open_inv as ⟨_⟩
    -- Apply relocation wand -> `TripleRatchetOwnProto` at `fb+416`!
    refine reaches_apply_sub
      (sepImp_mp (ptsTo (fb + 416#64) .full trRaw264)
        (TripleRatchetOwnProto m.Block (fb + 416#64) .full { tr1 with pqrState := spqrOut.state } rcChs2))
      (by sep_frame; exact Entails.rfl) ?_
    -- `0x4d8..0x4e0`: `tr_apply_to_session_state_proto_ok`.
    sym_steps
    obtain ⟨_, _, _, _, _, _, _, _, _, _, htrP, htrS, _⟩ :=
      bug03_tryDecrypt_budgets m sm.ciphertext.length
        (tryDecryptPhysCost synProtocolOps sm.ciphertext.length)
        (tryDecryptSlotsCost synProtocolOps sm.ciphertext.length) (Nat.le_refl _) (Nat.le_refl _)
    have htr_apply := deps.tr_apply_proto (fb + 416#64) statePtr
      { tr1 with pqrState := spqrOut.state } rcChs2 sd1 scNew pa7 sa7
      synProtocolOps.callPhys synProtocolOps.callSlots (tryDecryptStackNeed m synProtocolOps - 1520)
      htrP htrS hbud_stk.2.2.2.2
    have hpa7_call : 5500000 ≤ pa7 := by change synProtocolOps.callPhys ≤ pa7; omega
    have hsa7_call : 896 ≤ sa7 := by change synProtocolOps.callSlots ≤ sa7; omega
    sym_call htr_apply
    have hsimd6 := simdCsEq_step' hsimd6 hcs
    sym_open_inv as ⟨pa8, sa8, hpa8, hsa8⟩
    -- `0x4e4..0x4e8`: `session_state_clear_unack_ok`.
    sym_steps
    have hclear := deps.pext.session_state_clear_unack_ok statePtr
      { applyTrProto { tr1 with pqrState := spqrOut.state } sd1 with receiverChains := rcChs2 }
      pa8 sa8
    sym_call hclear
    have hsimd6 := simdCsEq_step' hsimd6 hcs
    -- `0x4ec..0x4f4 -> 0x38c`: write `-2` tag at `[sretPtr]`, branch to epilogue!
    sym_steps to 0x38c
    -- Pack `PollReadyVecResultOwn m.Block sretPtr (some pt)`.
    have hsr8 := ptsToU64_pair_u128 (sretPtr + 8#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr
    rw [BitVec.add_assoc] at hsr8
    refine reaches_apply_sub (Entails.of_eq hsr8.symm) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_mat_uninit (sretPtr + 32#64) 16 (by sep_frame; exact Entails.rfl) fun srTail hsrTail => ?_
    have hpack_poll := pack_pollReadyVec_some_of_aes m.Block sretPtr outPtr sm.ciphertext.length
      pt srTail hsret48 hsrTail hpt_le hct63 hct_ne0 hout_nz (by omega)
    refine reaches_apply_sub hpack_poll (by sep_frame; exact Entails.rfl) ?_
    -- Forget all remaining stack slots `fb + 0..1423` back into `ptsToUninit fb 1424`.
    forget_u (fb + 16#64) 8
    forget_u (fb + 32#64) 8
    forget_u (fb + 48#64) 8
    forget_u (fb + 56#64) 8
    forget_u (fb + 64#64) 8
    refine reaches_forget_ptsTo (fb + 72#64) 264 (by sep_frame; exact Entails.rfl) htrRaw264 ?_
    forget_u (fb + 336#64) 16
    forget_u (fb + 352#64) 8
    forget_u (fb + 376#64) 16
    forget_u (fb + 392#64) 8
    forget_u (fb + 784#64) 16
    forget_u (fb + 800#64) 8
    forget_u (fb + 992#64) 16
    forget_u (fb + 1008#64) 8
    refine reaches_forget_ptsTo (fb + 1296#64) 32 (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32]) ?_
    refine reaches_forget_ptsTo (fb + 1328#64) 32 (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32]) ?_
    refine reaches_forget_ptsTo (fb + 1360#64) 16 (by sep_frame; exact Entails.rfl) (by simp [blockToBytesLE]) ?_
    forget_u (fb + 1376#64) 4
    merge_seg fb [16, 8, 8, 8, 8, 8, 8, 8, 264, 16, 8, 16, 16, 8, 16, 264, 104, 16, 8, 184, 16, 8, 280, 32, 32, 16, 4, 44]
    -- Epilogue `0x38c..0x3a8` + `stackBelow_free_uninit` + `ret`!
    sep_rw [(by unfold CalleeSavedStack; exact Entails.rfl : CalleeSavedStack fb rb0 ⊢ _)]
    sym_steps to 0x3a8
    refine reaches_forget_ptsTo (fb + 1424#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1440#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1456#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1472#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1488#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1504#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    merge_seg fb [1424, 16, 16, 16, 16, 16, 16]
    have hsb_free := stackBelow_free_uninit (sp := rb0.sp)
      (rem := tryDecryptStackNeed m synProtocolOps - 1520) (frame := 1520) (by omega)
    rw [show tryDecryptStackNeed m synProtocolOps - 1520 + 1520 =
        tryDecryptStackNeed m synProtocolOps by omega] at hsb_free
    refine reaches_apply_sub (Entails.of_eq hsb_free) (by sep_frame; exact Entails.rfl) ?_
    sym_steps
    -- Close postcondition!
    rw [hsd_final]
    have hsp_back : fb + 1520#64 = rb0.sp := by dsimp only [fb]; bv_omega
    rw [hsp_back]
    sym_bind_regs rb_fin
    refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
    refine Entails.trans (sepConj_elim_right ctx _) ?_
    refine Entails.trans ?_ (sepExists_intro _ rb_fin)
    refine pure_sepConj_intro_left ?_ ?_
    · dsimp only [CalleeSavedPreserved, rb_fin]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hsimd6.1, hsimd6.2.1, hsimd6.2.2.1, hsimd6.2.2.2.1,
        hsimd6.2.2.2.2.1, hsimd6.2.2.2.2.2.1, hsimd6.2.2.2.2.2.2.1, hsimd6.2.2.2.2.2.2.2⟩
    · refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro _ pa8)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro _ sa8)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro _ np1)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro _ tp1)))
      have hpa_ok : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤ pa8 := by
        omega
      have hsa_ok : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤ sa8 := by
        omega
      have hcli_hw : (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ⊢ CliHwStorageInv pl := by
        unfold CliHwStorageInv; exact Entails.rfl
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      rw [pure_eq_emp ⟨hpa_ok, hsa_ok⟩, emp_sepConj]
      refine Entails.trans (by sep_perm : _ ⊢ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ hcli_hw) (by sep_perm)
  -- Discharge the two branches of `0x6d8: cbz x1` (`oldPqrCap = 0` vs `oldPqrCap ≠ 0`).
  sym_branch hcbz_pqr
  · have h0 : oldPqrCap = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_pqr)
      rwa [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    have hite : (if oldPqrCap = 0 then (emp : SepProp)
        else ptsTo oldPqrPtr .full tr1.pqrState ∗
          (ptsToUninit (oldPqrPtr + BitVec.ofNat 64 tr1.pqrState.length) (oldPqrCap - tr1.pqrState.length) ∗
            m.Block oldPqrPtr oldPqrCap)) = emp := by
      simp [h0]
    rw [hite, emp_sepConj]
    sym_bind_regs rb6
    have hsimd6' : SimdCsEq rb0 rb6 := by
      dsimp only [SimdCsEq, rb6]; exact hsimd
    refine Reaches.mono_pre ?_ (hcont_6ec rb6 rfl rfl rfl rfl rfl rfl rfl hsimd6')
    sep_frame; try exact Entails.rfl
  · have hne : oldPqrCap ≠ 0 := by
      intro h0; subst h0; simp at hcbz_pqr
    have hite : (if oldPqrCap = 0 then (emp : SepProp)
        else ptsTo oldPqrPtr .full tr1.pqrState ∗
          (ptsToUninit (oldPqrPtr + BitVec.ofNat 64 tr1.pqrState.length) (oldPqrCap - tr1.pqrState.length) ∗
            m.Block oldPqrPtr oldPqrCap)) =
        (ptsTo oldPqrPtr .full tr1.pqrState ∗
          (ptsToUninit (oldPqrPtr + BitVec.ofNat 64 tr1.pqrState.length) (oldPqrCap - tr1.pqrState.length) ∗
            m.Block oldPqrPtr oldPqrCap)) := by
      simp [hne]
    rw [hite]
    refine reaches_forget_ptsTo oldPqrPtr tr1.pqrState.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit oldPqrPtr tr1.pqrState.length (oldPqrCap - tr1.pqrState.length)
      (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [Nat.add_sub_of_le holdPqr_le]
    sym_steps
    have hfree_pqr := dealloc_no_refund_in_rt_ctx m oldPqrPtr oldPqrCap pa7 sa7
      deps.rt_pl deps.rt_ctx deps.m_ctx
    sym_call hfree_pqr
    have hsimd := simdCsEq_step' hsimd hcs
    sym_steps to 0x6ec
    sym_bind_regs rb6
    have hsimd6' : SimdCsEq rb0 rb6 := by
      dsimp only [SimdCsEq, rb6]; exact hsimd
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (hcont_6ec rb6 rfl rfl rfl rfl rfl rfl rfl hsimd6')

/-! ## 3. Stage 4 (`0x3ec → 0x654`): Format Addr, `consume_message_key`, `spqr::recv`, `generate_keys` -/

set_option maxHeartbeats 1600000 in
private theorem stage4_consume_spqr_mkg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug03TryDecryptDeps onExit pl ctx m abortPre)
    (rb0 rb4 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr np1 : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sd1 sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tp1 pt : List (BitVec 8)) (physAvail slotsAvail pa4 sa4 : Nat)
    (tr1 : TripleRatchet (List (BitVec 8))) (rcChs1 : List ProtoChainData)
    (scNew : SenderChain) (recvCk : ChainKey) (ci : Nat) (ch0 : ProtoChainData)
    (spqrOut : Recv) (salt : Salt)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (hbud_stk : 1520 ≤ tryDecryptStackNeed m synProtocolOps ∧
      synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      trApplyStackNeed m ≤ tryDecryptStackNeed m synProtocolOps - 1520)
    (hsp4 : rb4.sp = rb0.sp - 1520#64) (hx29 : rb4.x29 = (rb0.sp - 1520#64) + 1424#64)
    (hx11 : rb4.x11 = (rb0.sp - 1520#64) + 720#64)
    (hx19 : rb4.x19 = sretPtr) (hx20 : rb4.x20 = (rb0.sp - 1520#64) + 336#64)
    (hx21 : rb4.x21 = statePtr) (hx22 : rb4.x22 = smPtr)
    (hx23 : rb4.x23 = (rb0.sp - 1520#64) + 1296#64)
    (hx24 : rb4.x24.truncate 8 = messageTypeByte .whisper)
    (hx25 : rb4.x25 = (rb0.sp - 1520#64) + 416#64)
    (hx28 : rb4.x28.truncate 32 = word32OfBytesLE ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 16) 0)
    (hsimd4 : SimdCsEq rb0 rb4)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsender_nz : senderPtr ≠ 0#64) (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm_addrs : smAddrs = sm.addresses)
    (hsname_le : senderName.length ≤ 1048576)
    (hser_s : (serviceIdParse uuidTryParse senderName).isSome)
    (hser_r : (serviceIdParse uuidTryParse recipientName).isSome)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_pqr_le : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct_max : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsc_new : tr1.ratchet.senderChain = some scNew)
    (hmaxj : tr1.ratchet.maxForwardJumps ≤ 25000)
    (hctr0 : sm.counter = 0#32) (hrecv_idx0 : recvCk.index = 0#32)
    (hmatch : RecvChainsMatchKeys tr1.ratchet.receiverChains rcChs1)
    (hfind_ci : tr1.ratchet.findReceiverChainIndex sm.senderRatchetKey = some ci)
    (hci_eq : rcChs1[ci]? = some ch0)
    (hpqr_len : tr1.pqrState.length ≤ 300000)
    (hpqr_val : synProtocolOps.trPqrValid tr1.pqrState)
    (hpqr_term : synProtocolOps.spqrRecvTerminates tr1.pqrState sm.pqRatchet)
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) tr1.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac :
      let mkg := recvCk.messageKeys realCrypto.F
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      sm.verifyMacWithAddresses realCrypto.F
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr1.remoteIdentityKey tr1.localIdentityKey mks.macKey = true)
    (haes :
      let mkg := recvCk.messageKeys realCrypto.F
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hsd_final :
      let rcChs2 := rcChs1.set ci { ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F recvCk)) }
      { { applyTrProto { tr1 with pqrState := spqrOut.state } sd1 with receiverChains := rcChs2 } with
        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter)
    (hpa4 : 3 * synProtocolOps.callPhys + 2 * mallocPhysCost 32 + synProtocolOps.spqrRecvPhys +
      mallocPhysCost sm.ciphertext.length ≤ pa4)
    (hsa4 : 3 * synProtocolOps.callSlots + 2 * mallocSlotsCost 32 + synProtocolOps.spqrRecvSlots +
      mallocSlotsCost sm.ciphertext.length ≤ sa4)
    (hpa_fin : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤
      pa4 - synProtocolOps.callPhys - 2 * mallocPhysCost 32 - synProtocolOps.spqrRecvPhys -
      synProtocolOps.callPhys - mallocPhysCost sm.ciphertext.length - synProtocolOps.callPhys)
    (hsa_fin : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤
      sa4 - synProtocolOps.callSlots - 2 * mallocSlotsCost 32 - synProtocolOps.spqrRecvSlots -
      synProtocolOps.callSlots - mallocSlotsCost sm.ciphertext.length - synProtocolOps.callSlots) :
    let fb := rb0.sp - 1520#64
    let recvCkBs := keyToBytes32 recvCk.key ++ leBytes32 recvCk.index
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x3ec#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1520) ∗
       ptsToUninit fb 48 ∗
       ptsToU64 (fb + 48#64) .full receiverPtr ∗
       ptsToU32 (fb + 56#64) .full sm.counter ∗
       ptsToUninit (fb + 60#64) 4 ∗
       ptsToU64 (fb + 64#64) .full senderPtr ∗
       TripleRatchetOwnProto m.Block (fb + 72#64) .full tr1 rcChs1 ∗
       ptsToUninit (fb + 336#64) 368 ∗
       ptsToU128 (fb + 704#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0) ∗
       ptsToU128 (fb + 720#64) .full (word128OfBytesLE recvCkBs 0) ∗
       ptsToUninit (fb + 736#64) 688 ∗
       CalleeSavedStack fb rb0 ∗
       ptsToUninit sretPtr 48 ∗
       SessionStructureOwn m.Block statePtr .full sd1 ∗
       ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
       SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
       CoinsState pl dqTape np1 tp1 ∗
       AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
       m.Heap pa4 sa4)
      (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
        dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
        recipientName recipientDev32 pt physAvail slotsAvail) := by
  intro fb recvCkBs
  have hcode := deps.code_td
  have v438 := deps.no_veneers 0x438
  have v46c := deps.no_veneers 0x46c
  have v5c8 := deps.no_veneers 0x5c8
  have v5e4 := deps.no_veneers 0x5e4
  have v650 := deps.no_veneers 0x650
  have hfb_toNat : fb.toNat = rb0.sp.toNat - 1520 := by
    dsimp only [fb]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1520 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod8 : fb.toNat % 8 = 0 := by omega
  have hfb_bnd : fb.toNat + 1520 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hstk_1520 : 1520 ≤ tryDecryptStackNeed m synProtocolOps := hbud_stk.1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.1
  have hstk_free : m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.1
  have hstk_cmk : 480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤
      tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.2.1
  have hstk_aes : 4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed 262144)) ≤
      tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.2.2.1
  have hstk_trApply : trApplyStackNeed m ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.2.2.2
  have hpa4_n : 3 * 5500000 + synProtocolOps.spqrRecvPhys + 2 * mallocPhysCost 32 +
      mallocPhysCost sm.ciphertext.length ≤ pa4 := hpa4
  have hsa4_n : 3 * 896 + synProtocolOps.spqrRecvSlots + 2 * mallocSlotsCost 32 +
      mallocSlotsCost sm.ciphertext.length ≤ sa4 := hsa4
  have hrecvCkBs_len : recvCkBs.length = 36 := by simp [recvCkBs, keyToBytes32, leBytes32]
  have hrb4_eq : rb4 = { rb4 with
      sp := fb, x29 := fb + 1424#64, x11 := fb + 720#64, x19 := sretPtr,
      x20 := fb + 336#64, x21 := statePtr, x22 := smPtr, x23 := fb + 1296#64,
      x25 := fb + 416#64 } := by
    cases rb4; dsimp only at hsp4 hx29 hx11 hx19 hx20 hx21 hx22 hx23 hx25
    rw [hsp4, hx29, hx11, hx19, hx20, hx21, hx22, hx23, hx25]
  rw [hrb4_eq] at hx24 hx28 hsimd4 ⊢
  -- Split `fb + 736..1423` (`688 B`) into exact slots for Stage 4 (with 32B pairs for `stp q` at `1120, 1152, 1296`)!
  split_seg (fb + 736#64) [16, 4, 16, 108, 16, 8, 88, 8, 8, 8, 24, 8, 8, 8, 56, 32, 32, 112, 32, 16, 36, 44]
  -- `0x3ec..0x438`: assemble `ChainKeyAt (fb+736)` & empty `String`/`Formatter`, call `protocol_addr_fmt`.
  sym_steps
  have hfmt_call := deps.fmt_ok senderPtr (fb + 1040#64) (fb + 992#64)
    (pl.atomAddr bug03FmtVtId) dqS senderName senderDev32 pa4 sa4
  have hvt_or : pl.atomAddr bug03FmtVtId = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug03FmtVtId = pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id :=
    Or.inl deps.vt_fmt
  have h1040_al : (fb + 1040#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h1040_24 : (fb + 1040#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have h992_al : (fb + 992#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h992_24 : (fb + 992#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa4_call : 5500000 ≤ pa4 := by omega
  have hsa4_call : 896 ≤ sa4 := by omega
  sym_call hfmt_call
  have hsimd := simdCsEq_step' hsimd4 hcs
  sym_open_inv as ⟨pa4a, sa4a, fmtBytes, hfmt_ret0, hpa4a, hsa4a⟩
  -- Pack `ChainKeyAt (fb + 736) .full recvCk` using `hx28`!
  have hck736 : (ptsToU128 (fb + 736#64) .full (word128OfBytesLE recvCkBs 0) ∗
      ptsToU32 (fb + 752#64) .full (rb4.x28.truncate 32) ∗
      ptsToU128 (fb + 756#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0)) ⊢
      ChainKeyAt (fb + 736#64) .full recvCk := by
    rw [hx28, chainKeyAt_eq_ptsTo36, pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)),
        emp_sepConj, split_ptsTo36_16_4_16 (fb + 736#64) .full hrecvCkBs_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hck736 (by sep_frame; exact Entails.rfl) ?_
  -- Expose `fmtBytes`, `RatchetStateOwnProto`, and `sm.senderRatchetKey` for `0x46c: consume_message_key`.
  sep_rw [expose_vecU8_for_borrow m.Block (fb + 992#64) fmtBytes]
  sym_open_inv as ⟨fmtCap, fmtPtr, hfmt_le, hfmt_c63, hfmt_nz, hfmt_bnd, hfmt_l63, hfmt_lbnd⟩
  sep_rw [(by unfold TripleRatchetOwnProto; exact Entails.rfl :
      TripleRatchetOwnProto m.Block (fb + 72#64) .full tr1 rcChs1 ⊢ _)]
  sym_open_inv as ⟨htr1_264⟩
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  split_seg fb [16, 8, 16, 4, 4]
  split_seg (fb + 336#64) [80, 88, 200]
  -- `0x43c..0x46c`: check `cbnz w0` (`0`), load args, call `consume_message_key_zero_jump_proto_ok`!
  sym_branch hbr_fmt
  · exfalso; simp [hfmt_ret0] at hbr_fmt
  sym_steps
  have hcmk_call := deps.consume_mk_proto (fb + 416#64) (fb + 72#64) (smPtr + 0x38#64)
    (fb + 736#64) fmtPtr dqSm .full tr1.ratchet rcChs1 sm.senderRatchetKey recvCk .whisper
    fmtBytes ci ch0 pa4a sa4a (tryDecryptStackNeed m synProtocolOps - 1520) hbud_stk.2.2.2.1
  have h416_al : (fb + 416#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h416_58 : (fb + 416#64).toNat + 0x58 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hmaxj64 : tr1.ratchet.maxForwardJumps < 2 ^ 64 := by omega
  have hidx_ne_all1 : recvCk.index ≠ BitVec.allOnes 32 := by rw [hrecv_idx0]; decide
  have hpa4a_cmk : 2 * mallocPhysCost 32 ≤ pa4a := by change 2 * mallocPhysCost 32 ≤ pa4a; omega
  have hsa4a_cmk : 2 * mallocSlotsCost 32 ≤ sa4a := by change 2 * mallocSlotsCost 32 ≤ sa4a; omega
  have hctr_eq : (BitVec.zeroExtend 64 sm.counter).truncate 32 = recvCk.index := by
    rw [hctr0, hrecv_idx0]; rfl
  have hsm_ctr_idx : sm.counter = recvCk.index := hctr0.trans hrecv_idx0.symm
  have hmt_eq : rb4.x24.truncate 8 = messageTypeByte .whisper := hx24
  sym_call hcmk_call
  have hsimd := simdCsEq_step' hsimd hcs
  -- Expose `mkg` (`88 B`) via `expose_mkgSeed_88` + `split_ptsTo88` so `0x470..0x5b4` saves it cleanly!
  set mkg := ChainKey.messageKeys CryptoVerification.LibsignalSpqrV1.sha256Compress recvCk
  set rcChs2 := rcChs1.set ci { ch0 with chainKey := some (.ofChainKey (step1 CryptoVerification.LibsignalSpqrV1.sha256Compress recvCk)) }
  sep_rw [(by unfold LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.ConsumeMessageKeyResultOwn; exact Entails.rfl :
      LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.ConsumeMessageKeyResultOwn m.Block (fb + 416#64) .full
        (.ok (LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenVal.seed mkg)) ⊢ _)]
  dsimp only
  have hmkg_eq :
      LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenValOwn m.Block (fb + 416#64) .full (.seed mkg) =
      MessageKeyGenValOwn m.Block (fb + 416#64) .full (.seed mkg) := rfl
  sep_rw [hmkg_eq, expose_mkgSeed_88 m.Block (fb + 416#64) mkg]
  sym_open_inv as ⟨mkgRaw88, hmkg88_len, hmkg88_w0⟩
  have hmkg_split := split_ptsTo88 (fb + 416#64) hmkg88_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hmkg88_w0] at hmkg_split
  refine reaches_apply_sub (Entails.of_eq hmkg_split) (by sep_frame; exact Entails.rfl) ?_
  -- Re-merge `fb+56..63` (`[fb+56]` u32 + `[fb+60]` uninit 4 -> uninit 8 for `0x5a4: str x22, [sp, #56]`).
  forget_u (fb + 56#64) 4
  refine reaches_merge_uninit (fb + 56#64) 4 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  -- `0x470..0x478 -> 0x588..0x5b8`: save `mkgRaw88` into `(w24=1, w26, [fb+24..39], fb+1120..1183)`, check `cbz x28` (`fmtCap`).
  sym_steps
  -- Split `ptsTo (fb + 24) 16` written by `0x5ac: stp x9, x10, [sp, #24]` into two `ptsToU64`s for `0x608`/`0x63c`!
  have h24_pair := ptsTo_pair64_eq (fb + 24#64) .full
    (word64OfBytesLE (mkgRaw88.drop 16) 0) (word64OfBytesLE (mkgRaw88.drop 8) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h24_pair
  refine reaches_apply_sub (Entails.of_eq h24_pair) (by sep_frame; exact Entails.rfl) ?_
  -- Continuation at `0x5cc` after optional `fmtPtr` dealloc!
  have hcont_5cc : ∀ (rb5c : MachineRegs),
      rb5c.sp = fb → rb5c.x29 = fb + 1424#64 → rb5c.x19 = sretPtr →
      rb5c.x20 = fb + 336#64 → rb5c.x21 = statePtr → rb5c.x23 = fb + 1296#64 →
      rb5c.x24 = 1#64 → rb5c.x25 = fb + 416#64 →
      rb5c.x26 = (word32OfBytesLE (mkgRaw88.drop 4) 0).zeroExtend 64 →
      SimdCsEq rb0 rb5c →
      Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x5cc#64)
        (ctx ∗ regsOwn rb5c ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1520) ∗
         ptsToUninit fb 16 ∗ ptsToUninit (fb + 16#64) 8 ∗
         ptsToU64 (fb + 24#64) .full (word64OfBytesLE (mkgRaw88.drop 16) 0) ∗
         ptsToU64 (fb + 32#64) .full (word64OfBytesLE (mkgRaw88.drop 8) 0) ∗
         ptsToUninit (fb + 40#64) 4 ∗ ptsToU32 (fb + 44#64) .full (rb4.x24.truncate 32) ∗
         ptsToU64 (fb + 48#64) .full receiverPtr ∗
         ptsToU64 (fb + 56#64) .full smPtr ∗
         ptsToU64 (fb + 64#64) .full senderPtr ∗
         RatchetStateOwnProto m.Block (fb + 72#64) .full tr1.ratchet rcChs2 ∗
         RustVecU8Own m.Block (fb + 248#64) .full tr1.pqrState ∗
         IdentityKeyAt (fb + 272#64) .full tr1.localIdentityKey ∗
         IdentityKeyAt (fb + 304#64) .full tr1.remoteIdentityKey ∗
         ptsToUninit (fb + 336#64) 80 ∗
         ptsToU32 (fb + 416#64) .full 1#32 ∗
         ptsToU32 (fb + 420#64) .full (word32OfBytesLE (mkgRaw88.drop 4) 0) ∗
         ptsTo (fb + 424#64) .full
           (leBytes64 (word64OfBytesLE (mkgRaw88.drop 8) 0) ++
            leBytes64 (word64OfBytesLE (mkgRaw88.drop 16) 0)) ∗
         ptsToU128 (fb + 440#64) .full (word128OfBytesLE (mkgRaw88.drop 24) 0) ∗
         ptsToU128 (fb + 456#64) .full (word128OfBytesLE (mkgRaw88.drop 40) 0) ∗
         ptsToU128 (fb + 472#64) .full (word128OfBytesLE (mkgRaw88.drop 56) 0) ∗
         ptsToU128 (fb + 488#64) .full (word128OfBytesLE (mkgRaw88.drop 72) 0) ∗
         ptsToUninit (fb + 504#64) 200 ∗
         ptsToU128 (fb + 704#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0) ∗
         ptsToU128 (fb + 720#64) .full (word128OfBytesLE recvCkBs 0) ∗
         ptsToUninit (fb + 736#64) 36 ∗
         ptsToUninit (fb + 772#64) 108 ∗
         ptsToUninit (fb + 880#64) 16 ∗ ptsToUninit (fb + 896#64) 8 ∗
         ptsToUninit (fb + 904#64) 88 ∗
         ptsToU64 (fb + 992#64) .full (BitVec.ofNat 64 fmtCap) ∗
         ptsToU64 (fb + 1000#64) .full fmtPtr ∗
         ptsToU64 (fb + 1008#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
         ptsToUninit (fb + 1016#64) 24 ∗ ptsToUninit (fb + 1040#64) 24 ∗
         ptsToUninit (fb + 1064#64) 56 ∗
         ptsTo (fb + 1120#64) .full
           (leBytes128 (word128OfBytesLE (mkgRaw88.drop 24) 0) ++
            leBytes128 (word128OfBytesLE (mkgRaw88.drop 40) 0)) ∗
         ptsTo (fb + 1152#64) .full
           (leBytes128 (word128OfBytesLE (mkgRaw88.drop 56) 0) ++
            leBytes128 (word128OfBytesLE (mkgRaw88.drop 72) 0)) ∗
         ptsToUninit (fb + 1184#64) 112 ∗
         ptsTo (fb + 1296#64) .full
           (leBytes128 (word128OfBytesLE (mkgRaw88.drop 24) 0) ++
            leBytes128 (word128OfBytesLE (mkgRaw88.drop 40) 0)) ∗
         ptsToUninit (fb + 1328#64) 16 ∗ ptsToUninit (fb + 1344#64) 36 ∗
         ptsToUninit (fb + 1380#64) 44 ∗
         CalleeSavedStack fb rb0 ∗
         (ptsTo (fb + 416#64) .full mkgRaw88 -∗ MessageKeyGenValOwn m.Block (fb + 416#64) .full (.seed mkg)) ∗
         ptsToUninit sretPtr 48 ∗
         SessionStructureOwn m.Block statePtr .full sd1 ∗
         ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
         ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
         RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
         RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
         RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
         PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
         OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
         ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
         ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
         ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
         ptsTo (smPtr + 0x71#64) dqSm smPad7 ∗
         CoinsState pl dqTape np1 tp1 ∗
         AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
         m.Heap (pa4a - 2 * mallocPhysCost 32) (sa4a - 2 * mallocSlotsCost 32))
        (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
          dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
          recipientName recipientDev32 pt physAvail slotsAvail) := by
    intro rb5c hsp5c hx29_5c hx19_5c hx20_5c hx21_5c hx23_5c hx24_5c hx25_5c hx26_5c hsimd5c
    have hrb5c_eq : rb5c = { rb5c with
        sp := fb, x29 := fb + 1424#64, x19 := sretPtr, x20 := fb + 336#64,
        x21 := statePtr, x23 := fb + 1296#64, x24 := 1#64, x25 := fb + 416#64,
        x26 := (word32OfBytesLE (mkgRaw88.drop 4) 0).zeroExtend 64 } := by
      cases rb5c; dsimp only at hsp5c hx29_5c hx19_5c hx20_5c hx21_5c hx23_5c hx24_5c hx25_5c hx26_5c
      rw [hsp5c, hx29_5c, hx19_5c, hx20_5c, hx21_5c, hx23_5c, hx24_5c, hx25_5c, hx26_5c]
    rw [hrb5c_eq] at hsimd5c ⊢
    -- Forget `[fb+1296..1327]` and merge `fb+1296..1343` (`48 B`) for `0x5e4: spqr::recv`.
    refine reaches_forget_ptsTo (fb + 1296#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    merge_seg (fb + 1296#64) [32, 16]
    -- `0x5cc..0x5e4`: call `spqr_recv_ok`.
    sym_steps
    have hspqr_call := deps.pext.spqr_recv_ok trivial (fb + 248#64) smPtr (fb + 1296#64) .full dqSm
      tr1.pqrState sm.pqRatchet (pa4a - 2 * mallocPhysCost 32) (sa4a - 2 * mallocSlotsCost 32)
    have hspqr_not_panic : !(recv (spqrDeps realCrypto.F realPqxdhPrims.K)
        (spqrHkdfWith realCrypto.F) tr1.pqrState sm.pqRatchet).isPanic := by
      rw [hspqr]; rfl
    have h248_nz : (fb + 248#64) ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_add, ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)] at this
      change fb.toNat + 248 = 0 at this; omega
    have h248_al : (fb + 248#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
    have h248_24 : (fb + 248#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    have hsm_24 : smPtr.toNat + 24 ≤ 2 ^ 64 := by omega
    have h1296_nz : (fb + 1296#64) ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_add, ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)] at this
      change fb.toNat + 1296 = 0 at this; omega
    have h1296_al : (fb + 1296#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
    have h1296_30 : (fb + 1296#64).toNat + 0x30 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    have hpa_spqr : synProtocolOps.spqrRecvPhys ≤ pa4a - 2 * mallocPhysCost 32 := by
      change synProtocolOps.spqrRecvPhys ≤ _; omega
    have hsa_spqr : synProtocolOps.spqrRecvSlots ≤ sa4a - 2 * mallocSlotsCost 32 := by
      change synProtocolOps.spqrRecvSlots ≤ _; omega
    sym_call hspqr_call
    have hsimd5c := simdCsEq_step' hsimd5c hcs
    sym_open_inv as ⟨pa5a, sa5a, hpa5a, hsa5a⟩
    -- Open `SpqrRecvResultOwn` (`ok spqrOut`) -> `RustVecU8Own` at `fb+1296` + `OptVecU8Own` at `fb+1320`!
    change recv (spqrDeps CryptoVerification.LibsignalSpqrV1.sha256Compress CryptoGames.MLKEM.mlkem768Incremental)
      (spqrHkdfWith CryptoVerification.LibsignalSpqrV1.sha256Compress) tr1.pqrState sm.pqRatchet = .ok spqrOut at hspqr
    rw [hspqr]
    sep_rw [(by unfold SpqrRecvResultOwn; exact Entails.rfl :
        SpqrRecvResultOwn m.Block (fb + 1296#64) .full (Except.ok spqrOut) ⊢ _)]
    dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_open_inv as ⟨_⟩
    sep_rw [(by unfold RustVecU8Own; exact Entails.rfl :
        RustVecU8Own m.Block (fb + 1296#64) .full spqrOut.state ⊢ _)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
    sym_open_inv as ⟨spqrCap, spqrPtr, _, hspqr_le, hspqr_c63, hspqr_nz, hspqr_bnd⟩
    -- Merge `[fb+1304, fb+1312]` into 16B for `0x624: ldp x8, x24, [x29, #-120]`!
    have h1304_pair := ptsTo_pair64_eq (fb + 1304#64) .full spqrPtr (BitVec.ofNat 64 spqrOut.state.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1304_pair
    refine reaches_apply_sub (Entails.of_eq h1304_pair.symm) (by sep_frame; exact Entails.rfl) ?_
    -- Relocate `OptVecU8Own` from `fb+1320` -> `fb+880` (`24 B`)!
    sep_rw [reloc_optVecU8 m.Block .full spqrOut.key (fb + 1320#64) (fb + 880#64)
      (bv64_add_bound hfb_bnd (by decide) (by decide))]
    sym_open_inv as ⟨optRaw24, hoptRaw24⟩
    rw [split_ptsTo24_Q_u64 (fb + 1320#64) hoptRaw24]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- `0x5e8..0x650`: check `cmn x8, #1`, copy `spqrOut.key` -> `fb+880`, save `spqrOut.state`, restore `mkgRaw88` at `fb+416`!
    sym_steps
    sym_branch hbr_spqr_err
    · exfalso; exact ofNat64_add_one_ne_zero hspqr_c63 (beq_iff_eq.mp hbr_spqr_err)
    sym_steps
    -- Re-pack `OptVecU8Own` at `fb+880` and `MessageKeyGenValOwn` at `fb+416`!
    have hopt_pack : (ptsToU128 (fb + 880#64) .full (word128OfBytesLE optRaw24 0) ∗
        ptsToU64 (fb + 896#64) .full (word64OfBytesLE (optRaw24.drop 16) 0)) =
        ptsTo (fb + 880#64) .full optRaw24 := by
      rw [split_ptsTo24_Q_u64 (fb + 880#64) hoptRaw24]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (Entails.of_eq hopt_pack) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub
      (sepImp_mp (ptsTo (fb + 880#64) .full optRaw24) (OptVecU8Own m.Block (fb + 880#64) .full spqrOut.key))
      (by sep_frame; exact Entails.rfl) ?_
    have hmkg_pack : (ptsToU32 (fb + 416#64) .full 1#32 ∗
        ptsToU32 (fb + 420#64) .full (word32OfBytesLE (mkgRaw88.drop 4) 0) ∗
        ptsTo (fb + 424#64) .full
          (leBytes64 (word64OfBytesLE (mkgRaw88.drop 8) 0) ++
           leBytes64 (word64OfBytesLE (mkgRaw88.drop 16) 0)) ∗
        ptsToU128 (fb + 440#64) .full (word128OfBytesLE (mkgRaw88.drop 24) 0) ∗
        ptsToU128 (fb + 456#64) .full (word128OfBytesLE (mkgRaw88.drop 40) 0) ∗
        ptsToU128 (fb + 472#64) .full (word128OfBytesLE (mkgRaw88.drop 56) 0) ∗
        ptsToU128 (fb + 488#64) .full (word128OfBytesLE (mkgRaw88.drop 72) 0)) =
        ptsTo (fb + 416#64) .full mkgRaw88 := by
      rw [split_ptsTo88 (fb + 416#64) hmkg88_len, hmkg88_w0]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (Entails.of_eq hmkg_pack) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub
      (sepImp_mp (ptsTo (fb + 416#64) .full mkgRaw88) (MessageKeyGenValOwn m.Block (fb + 416#64) .full (.seed mkg)))
      (by sep_frame; exact Entails.rfl) ?_
    -- Forget `fb+1296..1343` and merge with `fb+1344..1379` -> `ptsToUninit (fb + 1296) 84` for `0x650: generate_keys`!
    forget_u (fb + 1296#64) 8
    refine reaches_forget_ptsTo (fb + 1304#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    forget_u (fb + 1320#64) 16
    forget_u (fb + 1336#64) 8
    merge_seg (fb + 1296#64) [8, 16, 16, 8, 36]
    -- `0x650`: `mkg_generate_keys_ok`!
    have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 := by
      have h32 : mkg.seed.length = 32 := by
        dsimp only [mkg, ChainKey.messageKeys, CryptoGames.Ratchet.chainHmac,
          CryptoGames.HMAC.hmacWith, CryptoGames.HMAC.sha256With]
        simp [CryptoGames.HMAC.toBEBytes]
      omega
    have hmkg_call := deps.pext.mkg_generate_keys_ok trivial (fb + 416#64) (fb + 880#64) (fb + 1296#64)
      (.seed mkg) spqrOut.key salt pa5a sa5a
    have h880_al : (fb + 880#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
    have h880_24 : (fb + 880#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    have h1296_54 : (fb + 1296#64).toNat + 0x54 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    have hmkg_k : ∀ mk, MessageKeyGenVal.seed mkg = .keys mk → spqrOut.key = none := fun _ h => nomatch h
    have hmkg_s : ∀ g, MessageKeyGenVal.seed mkg = .seed g → g.seed.length < 2 ^ 61 := by
      intro g h; cases h; exact hmkg_seed_lt
    sym_call hmkg_call
    have hsimd5c := simdCsEq_step' hsimd5c hcs
    sym_open_inv as ⟨pa5b, sa5b, hpa5b, hsa5b⟩
    -- Re-pack `TripleRatchetOwnProto` and `SignalMessageOwn`, collapse `fb+336..1295` -> uninit 960, call Stage 5!
    have htr_repack : (RatchetStateOwnProto m.Block (fb + 72#64) .full tr1.ratchet rcChs2 ∗
        RustVecU8Own m.Block (fb + 248#64) .full tr1.pqrState ∗
        IdentityKeyAt (fb + 272#64) .full tr1.localIdentityKey ∗
        IdentityKeyAt (fb + 304#64) .full tr1.remoteIdentityKey) ⊢
        TripleRatchetOwnProto m.Block (fb + 72#64) .full tr1 rcChs2 := by
      unfold TripleRatchetOwnProto; rw [pure_eq_emp htr1_264, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub htr_repack (by sep_frame; exact Entails.rfl) ?_
    have hsm_repack : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
        RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
        RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
        OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
        ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
        ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
        ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
        ptsTo (smPtr + 0x71#64) dqSm smPad7) ⊢
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
      unfold SignalMessageOwn
      refine Entails.trans ?_ (sepExists_intro _ smPad7)
      rw [pure_eq_emp ⟨hsm120, hsmPad7⟩, emp_sepConj]; sep_perm
    refine reaches_apply_sub hsm_repack (by sep_frame; exact Entails.rfl) ?_
    forget_u (fb + 24#64) 8
    forget_u (fb + 44#64) 4
    merge_seg (fb + 40#64) [4, 4]
    forget_u (fb + 704#64) 16
    forget_u (fb + 720#64) 16
    forget_u (fb + 992#64) 8
    forget_u (fb + 1000#64) 8
    forget_u (fb + 1008#64) 8
    refine reaches_forget_ptsTo (fb + 1120#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    refine reaches_forget_ptsTo (fb + 1152#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    merge_seg (fb + 336#64) [80, 88, 200, 16, 16, 36, 108, 24, 88, 8, 8, 8, 24, 24, 56, 32, 32, 112]
    sym_bind_regs rb5
    have hsimd5' : SimdCsEq rb0 rb5 := by
      dsimp only [SimdCsEq, rb5]; exact hsimd5c
    have hcp : synProtocolOps.callPhys = 5500000 := rfl
    have hcs_o : synProtocolOps.callSlots = 896 := rfl
    have hsp : synProtocolOps.spqrRecvPhys =
        LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_PHYS := rfl
    have hss : synProtocolOps.spqrRecvSlots =
        LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_SLOTS := rfl
    refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (stage5_mac_aes_apply m abortPre deps rb0 rb5 sretPtr statePtr senderPtr receiverPtr smPtr
        np1 dqS dqR dqSm dqTape sd sd1 sdAfter sm smAddrs senderName senderDev32 recipientName
        recipientDev32 tp1 pt physAvail slotsAvail pa5b sa5b tr1 rcChs2 scNew
        (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt) spqrOut spqrCap spqrPtr
        hsp0 ⟨hbud_stk.1, hbud_stk.2.1, hbud_stk.2.2.1, hbud_stk.2.2.2.2.1, hbud_stk.2.2.2.2.2⟩
        rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb5]; exact bv64_1424_sub_128 fb) hsimd5' hsret48 hsender_nz hsm_addrs hser_s hser_r
        hsm_ser_lo hsm_ser_hi hsm_ct_max hsc_new hspqr_le hspqr_c63 hspqr_nz hspqr_bnd
        hmac haes hsd_final (by omega) (by omega) (by omega) (by omega))
  -- Discharge the two branches of `0x5b8: cbz x28` (`fmtCap = 0` vs `fmtCap ≠ 0`).
  sym_branch hcbz_fmt
  · have h0 : fmtCap = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_fmt)
      rwa [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    have hite : (if fmtCap = 0 then (emp : SepProp)
        else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
          m.Block fmtPtr fmtCap) = emp := by
      simp [h0]
    rw [hite, emp_sepConj]
    sym_bind_regs rb5c
    have hsimd5' : SimdCsEq rb0 rb5c := by
      dsimp only [SimdCsEq, rb5c]; exact hsimd
    refine Reaches.mono_pre ?_
      (hcont_5cc rb5c rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd5')
    sep_frame; try exact Entails.rfl
  · have hne : fmtCap ≠ 0 := by intro h0; subst h0; simp at hcbz_fmt
    have hite : (if fmtCap = 0 then (emp : SepProp)
        else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
          m.Block fmtPtr fmtCap) =
        (ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
          m.Block fmtPtr fmtCap) := by
      simp [hne]
    rw [hite]
    refine reaches_forget_ptsTo fmtPtr fmtBytes.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit fmtPtr fmtBytes.length (fmtCap - fmtBytes.length) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [Nat.add_sub_of_le hfmt_le]
    sym_steps
    have hfree_fmt := dealloc_no_refund_in_rt_ctx m fmtPtr fmtCap
      (pa4a - 2 * mallocPhysCost 32) (sa4a - 2 * mallocSlotsCost 32) deps.rt_pl deps.rt_ctx deps.m_ctx
    sym_call hfree_fmt
    have hsimd := simdCsEq_step' hsimd hcs
    sym_bind_regs rb5c
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (hcont_5cc rb5c rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

/-! ## 4. Stage 3 (`0x8c0 → 0x3ec`): Update `prevCtr`/`rootKey`, Push Bug 03 Chain, Update `senderChain` -/

set_option maxHeartbeats 4000000 in
private theorem stage3_push_chain {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug03TryDecryptDeps onExit pl ctx m abortPre)
    (rb0 rb3 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr np1 : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sd1 sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tp1 pt : List (BitVec 8)) (physAvail slotsAvail pa3 sa3 : Nat)
    (tr : TripleRatchet (List (BitVec 8))) (trPad4 : List (BitVec 8))
    (oldSc : SenderChain) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (recvCk sendCk : ChainKey) (spqrOut : Recv) (salt : Salt)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (hbud_stk : 1520 ≤ tryDecryptStackNeed m synProtocolOps ∧
      synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      32 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      48 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      trApplyStackNeed m ≤ tryDecryptStackNeed m synProtocolOps - 1520)
    (hsp3 : rb3.sp = rb0.sp - 1520#64) (hx29 : rb3.x29 = (rb0.sp - 1520#64) + 1424#64)
    (hx19 : rb3.x19 = sretPtr) (hx20 : rb3.x20 = (rb0.sp - 1520#64) + 336#64)
    (hx21 : rb3.x21 = statePtr) (hx22 : rb3.x22 = smPtr)
    (hx23 : rb3.x23 = (rb0.sp - 1520#64) + 1296#64)
    (hx25 : rb3.x25 = (rb0.sp - 1520#64) + 416#64)
    (hx26 : rb3.x26 = (rb0.sp - 1520#64) + 992#64)
    (hx27 : rb3.x27 = (rb0.sp - 1520#64) + 72#64)
    (hx28 : rb3.x28.truncate 32 = word32OfBytesLE ((keyToBytes32 recvCk.key ++ leBytes32 recvCk.index).drop 16) 0)
    (hsimd3 : SimdCsEq rb0 rb3)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsender_nz : senderPtr ≠ 0#64) (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm_addrs : smAddrs = sm.addresses)
    (hsname_le : senderName.length ≤ 1048576)
    (hser_s : (serviceIdParse uuidTryParse senderName).isSome)
    (hser_r : (serviceIdParse uuidTryParse recipientName).isSome)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_pqr_le : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct_max : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hmsg_mt : (rb0.x5.truncate 32).truncate 8 = messageTypeByte .whisper)
    (htrPad4 : trPad4.length = 4)
    (hrk2_32 : rk2Bs.length = 32)
    (hfind_none : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none)
    (hlen_le : tr.ratchet.receiverChains.length ≤ 4)
    (hmaxj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hctr0 : sm.counter = 0#32) (hrecv_idx0 : recvCk.index = 0#32)
    (hpqr_len : tr.pqrState.length ≤ 300000)
    (hpqr_val : synProtocolOps.trPqrValid tr.pqrState)
    (hpqr_term : synProtocolOps.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac :
      let mkg := recvCk.messageKeys realCrypto.F
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      sm.verifyMacWithAddresses realCrypto.F
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true)
    (haes :
      let mkg := recvCk.messageKeys realCrypto.F
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hsd_final :
      let prevCtr : BitVec 32 :=
        if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
      let ch0 : ProtoChainData :=
        { senderRatchetKey := sm.senderRatchetKey.serialize
          senderRatchetKeyPrivate := oldSc.ratchetKey.privateKey.bytes.toList
          messageKeys := []
          chainKey := some (.ofChainKey recvCk) }
      let rcChs1 := tr.ratchet.receiverChains.map .ofReceiverChain ++ [ch0]
      let rcChs2 := rcChs1.set tr.ratchet.receiverChains.length
        { ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F recvCk)) }
      let rs1 : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2Bs
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
          previousCounter := prevCtr }
      let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs1, pqrState := spqrOut.state }
      { { applyTrProto tr' sd1 with receiverChains := rcChs2 } with
        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter)
    (hpa3 : 4 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
      2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 4 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
      2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hpa_fin : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤
      pa3 - (4 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
        2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length))
    (hsa_fin : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤
      sa3 - (4 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
        2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length)) :
    let fb := rb0.sp - 1520#64
    let recvCkBs := keyToBytes32 recvCk.key ++ leBytes32 recvCk.index
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x8c0#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1520) ∗
       ptsToUninit fb 44 ∗
       ptsToU32 (fb + 44#64) .full (rb0.x5.truncate 32) ∗
       ptsToU64 (fb + 48#64) .full receiverPtr ∗
       ptsToU32 (fb + 56#64) .full sm.counter ∗
       ptsToUninit (fb + 60#64) 4 ∗
       ptsToU64 (fb + 64#64) .full senderPtr ∗
       VecProtoChainOwn m.Block (fb + 72#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
       OptSenderChainAt (fb + 96#64) .full (some oldSc) ∗
       ptsToUninit (fb + 200#64) 32 ∗
       ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
       ptsToU32 (fb + 240#64) .full tr.ratchet.previousCounter ∗
       ptsTo (fb + 244#64) .full trPad4 ∗
       RustVecU8Own m.Block (fb + 248#64) .full tr.pqrState ∗
       IdentityKeyAt (fb + 272#64) .full tr.localIdentityKey ∗
       IdentityKeyAt (fb + 304#64) .full tr.remoteIdentityKey ∗
       ptsToUninit (fb + 336#64) 80 ∗
       CreateChainResultOwn m.Block (fb + 416#64) .full (.ok (rk2Bs, sendCk)) ∗
       ptsToUninit (fb + 488#64) 440 ∗
       PrivateKeyAt (fb + 928#64) .full oldSc.ratchetKey.privateKey ∗
       ptsToUninit (fb + 960#64) 32 ∗
       ChainKeyAt (fb + 992#64) .full recvCk ∗
       ptsToUninit (fb + 1028#64) 12 ∗
       ptsTo (fb + 1040#64) .full newPub.bytes.toList ∗
       ptsTo (fb + 1072#64) .full newPriv.bytes.toList ∗
       ptsToUninit (fb + 1104#64) 128 ∗
       ptsTo (fb + 1232#64) .full
         (leBytes128 (word128OfBytesLE (recvCkBs.drop 20) 0) ++
          leBytes128 (word128OfBytesLE recvCkBs 0)) ∗
       ptsToUninit (fb + 1264#64) 160 ∗
       CalleeSavedStack fb rb0 ∗
       ptsToUninit sretPtr 48 ∗
       SessionStructureOwn m.Block statePtr .full sd1 ∗
       ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
       SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
       CoinsState pl dqTape np1 tp1 ∗
       AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
       m.Heap pa3 sa3)
      (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
        dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
        recipientName recipientDev32 pt physAvail slotsAvail) := by
  intro fb recvCkBs
  have hcode := deps.code_td
  have v908 := deps.no_veneers 0x908
  have v9f4 := deps.no_veneers 0x9f4
  have va04 := deps.no_veneers 0xa04
  have va18 := deps.no_veneers 0xa18
  have va88 := deps.no_veneers 0xa88
  have vab4 := deps.no_veneers 0xab4
  have vac0 := deps.no_veneers 0xac0
  have vad8 := deps.no_veneers 0xad8
  have vb88 := deps.no_veneers 0xb88
  have vba0 := deps.no_veneers 0xba0
  have vbf8 := deps.no_veneers 0xbf8
  have vc0c := deps.no_veneers 0xc0c
  have hfb_toNat : fb.toNat = rb0.sp.toNat - 1520 := by
    dsimp only [fb]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1520 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod8 : fb.toNat % 8 = 0 := by omega
  have hfb_bnd : fb.toNat + 1520 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hstk_1520 : 1520 ≤ tryDecryptStackNeed m synProtocolOps := hbud_stk.1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.1
  have hstk_m32 : 32 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.1
  have hstk_m48 : 48 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.2.1
  have hstk_malloc : m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.2.2.1
  have hstk_free : m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.2.2.2.2.1
  have hstk_80 : 80 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := by omega
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  have hpa3_n : 4 * 5500000 + synProtocolOps.spqrRecvPhys + 2 * mallocPhysCost 33 +
      5 * mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length ≤ pa3 := hpa3
  have hsa3_n : 4 * 896 + synProtocolOps.spqrRecvSlots + 2 * mallocSlotsCost 33 +
      5 * mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length ≤ sa3 := hsa3
  have hrb3_eq : rb3 = { rb3 with
      sp := fb, x29 := fb + 1424#64, x19 := sretPtr, x20 := fb + 336#64,
      x21 := statePtr, x22 := smPtr, x23 := fb + 1296#64, x25 := fb + 416#64,
      x26 := fb + 992#64, x27 := fb + 72#64 } := by
    cases rb3; dsimp only at hsp3 hx29 hx19 hx20 hx21 hx22 hx23 hx25 hx26 hx27
    rw [hsp3, hx29, hx19, hx20, hx21, hx22, hx23, hx25, hx26, hx27]
  rw [hrb3_eq] at hx28 hsimd3 ⊢
  -- Open `OptSenderChainAt (some oldSc)` and `CreateChainResultOwn (.ok (rk2Bs, sendCk))`.
  sep_rw [(by unfold OptSenderChainAt KeyPairAt ChainKeyAt; exact Entails.rfl :
      OptSenderChainAt (fb + 96#64) .full (some oldSc) ⊢ _)]
  sep_rw [(by unfold CreateChainResultOwn; exact Entails.rfl :
      CreateChainResultOwn m.Block (fb + 416#64) .full (.ok (rk2Bs, sendCk)) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, _, _, _, _⟩
  set sendCkBs := keyToBytes32 sendCk.key ++ leBytes32 sendCk.index
  have hsendCkBs_len : sendCkBs.length = 36 := by simp [sendCkBs, keyToBytes32, leBytes32]
  rw [split_ptsTo32_4_8_16_4 (fb + 420#64) .full hrk2_32,
      chainKeyAt_eq_ptsTo36 (fb + 452#64) .full sendCk]
  sym_open_inv as ⟨_⟩
  rw [split_ptsTo36_16_4_16 (fb + 452#64) .full hsendCkBs_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Open `SignalMessageOwn` to expose `sm.senderRatchetKey` for `0x908: PublicKey::serialize`.
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  split_seg (fb + 200#64) [4, 8, 16, 4]
  split_seg (fb + 1264#64) [32, 24, 104]
  -- `0x8c0..0x908`: update `prevCtr` (`fb+240`) & `rootKey` (`fb+200..231`), stash `sendCk` (`fb+1264..1295`, `w24`), call `PublicKey::serialize`!
  sym_steps
  have hpk_ser := deps.pext.public_key_serialize_ok (smPtr + 0x38#64) dqSm sm.senderRatchetKey pa3 sa3
  have hpa3_33 : mallocPhysCost 33 ≤ pa3 := by omega
  have hsa3_33 : mallocSlotsCost 33 ≤ sa3 := by omega
  sym_call hpk_ser
  have hsimd := simdCsEq_step' hsimd3 hcs
  sep_rw [(by unfold BoxSliceRegsOwn; exact Entails.rfl :
      BoxSliceRegsOwn m.Block rb_ret.x0 rb_ret.x1 sm.senderRatchetKey.serialize ⊢ _)]
  sym_open_inv as ⟨_, hpkTmp_nz, hpkTmp_bnd, hpkLen_eq⟩
  have hpk33 : sm.senderRatchetKey.serialize.length = 33 := by
    simp [PublicKey.serialize, sm.senderRatchetKey.bytes.toList_length]
  rw [hpk33] at hpkLen_eq hpkTmp_bnd ⊢
  rw [hpkLen_eq]
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  set pkTmpPtr := rb_ret.x0
  split_seg fb [8, 4, 4, 8, 8, 8, 4]
  -- `0x90c..0x910 -> 0x9ec..0x9f4`: save `pkTmpPtr` at `[fb+32]`, call `rust_no_alloc_shim`.
  sym_steps
  sym_call (rust_no_alloc_shim_in_runtime_ctx deps.rt_pl deps.rt_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  -- `0x9f8..0xa04`: `rust_alloc(33, 1)` -> `pkVecPtr`.
  sym_steps
  have halloc33 := rust_alloc_in_runtime_ctx m (pa3 - mallocPhysCost 33) (sa3 - mallocSlotsCost 33)
    deps.rt_pl deps.rt_ctx deps.m_ctx
  have hpa3_33b : mallocPhysCost (33#64 : BitVec 64).toNat ≤ pa3 - mallocPhysCost 33 := by
    change mallocPhysCost 33 ≤ pa3 - mallocPhysCost 33; omega
  have hsa3_33b : mallocSlotsCost (33#64 : BitVec 64).toNat ≤ sa3 - mallocSlotsCost 33 := by
    change mallocSlotsCost 33 ≤ sa3 - mallocSlotsCost 33; omega
  sym_call halloc33
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨hpkVec_nz, _, _, hpkVec_bnd⟩
  have hpkVec_bnd : rb_ret.x0.toNat + 33 ≤ 2 ^ 64 := by omega
  set pkVecPtr := rb_ret.x0
  -- `0xa08..0xa18`: OOM check + `memcpy(pkVecPtr, pkTmpPtr, 33)`.
  sym_branch hbr_pk_oom
  · exfalso; exact hpkVec_nz (beq_iff_eq.mp hbr_pk_oom)
  sym_steps
  sym_call (deps.memcpy .full sm.senderRatchetKey.serialize)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨_⟩
  -- `0xa1c -> 0xa80..0xa88`: **Bug 03 mutation**: `PrivateKey::serialize(x8 = fb+1296, x0 = fb+928)`!
  sym_steps
  have h1424_sub128 : fb + 1424#64 - 128#64 = fb + 1296#64 := by bv_omega
  have hpa3_2x33 : pa3 - mallocPhysCost 33 - mallocPhysCost 33 = pa3 - 2 * mallocPhysCost 33 := by omega
  have hsa3_2x33 : sa3 - mallocSlotsCost 33 - mallocSlotsCost 33 = sa3 - 2 * mallocSlotsCost 33 := by omega
  rw [h1424_sub128, hpa3_2x33, hsa3_2x33]
  have hsk_ser := deps.priv_ser (fb + 1296#64) (fb + 928#64) .full oldSc.ratchetKey.privateKey
    (pa3 - 2 * mallocPhysCost 33) (sa3 - 2 * mallocSlotsCost 33)
  have h1296_al : (fb + 1296#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h1296_24 : (fb + 1296#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa3_32a : mallocPhysCost 32 ≤ pa3 - 2 * mallocPhysCost 33 := by omega
  have hsa3_32a : mallocSlotsCost 32 ≤ sa3 - 2 * mallocSlotsCost 33 := by omega
  sym_call hsk_ser
  have hsimd := simdCsEq_step' hsimd hcs
  -- Unpack `RustVecU8Own` at `fb+1296` (`oldSc.ratchetKey.privateKey.bytes.toList`, length 32)!
  set skBs := oldSc.ratchetKey.privateKey.bytes.toList
  have hsk32 : skBs.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
  sep_rw [(by unfold RustVecU8Own; exact Entails.rfl :
      RustVecU8Own m.Block (fb + 1296#64) .full skBs ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨skTmpCap, skTmpPtr, _, hsk_le, hsk_c63, hskTmp_nz, hskTmp_bnd⟩
  have hskTmp_ne0 : skTmpCap ≠ 0 := by omega
  simp only [hskTmp_ne0, ↓reduceIte]
  rw [hsk32] at hsk_le ⊢
  -- `0xa8c..0xab4`: save `w24` (`sendCk[16..19]`) at `[fb+12]`, `skTmpPtr` at `[fb+16]`, call `rust_no_alloc_shim`.
  sym_steps
  sym_call (rust_no_alloc_shim_in_runtime_ctx deps.rt_pl deps.rt_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  -- `0xab8..0xac0`: `rust_alloc(32, 1)` -> `skVecPtr`.
  sym_steps
  have halloc32 := rust_alloc_in_runtime_ctx m
    (pa3 - 2 * mallocPhysCost 33 - mallocPhysCost 32)
    (sa3 - 2 * mallocSlotsCost 33 - mallocSlotsCost 32) deps.rt_pl deps.rt_ctx deps.m_ctx
  have hpa3_32b : mallocPhysCost (32#64 : BitVec 64).toNat ≤ pa3 - 2 * mallocPhysCost 33 - mallocPhysCost 32 := by
    change mallocPhysCost 32 ≤ pa3 - 2 * mallocPhysCost 33 - mallocPhysCost 32; omega
  have hsa3_32b : mallocSlotsCost (32#64 : BitVec 64).toNat ≤ sa3 - 2 * mallocSlotsCost 33 - mallocSlotsCost 32 := by
    change mallocSlotsCost 32 ≤ sa3 - 2 * mallocSlotsCost 33 - mallocSlotsCost 32; omega
  sym_call halloc32
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨hskVec_nz, _, _, hskVec_bnd⟩
  have hskVec_bnd : rb_ret.x0.toNat + 32 ≤ 2 ^ 64 := by omega
  set skVecPtr := rb_ret.x0
  -- `0xac4..0xad8`: `mov w8, #1`, OOM check + `memcpy(skVecPtr, skTmpPtr, 32)`.
  sym_steps
  sym_branch hbr_sk_oom
  · exfalso; exact hskVec_nz (beq_iff_eq.mp hbr_sk_oom)
  sym_steps
  sym_call (deps.memcpy .full skBs)
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨_⟩
  -- Forget dead `CreateChainResultOwn` at `fb+416..487` so `fb+416..447` is uninit 32 for `0xb88: ChainKey::to_pb`!
  forget_u (fb + 416#64) 4
  forget_u (fb + 420#64) 4
  forget_u (fb + 424#64) 8
  forget_u (fb + 432#64) 16
  forget_u (fb + 448#64) 4
  forget_u (fb + 452#64) 16
  forget_u (fb + 468#64) 4
  forget_u (fb + 472#64) 16
  merge_seg (fb + 416#64) [4, 4, 8, 16, 4, 16, 4, 16, 440]
  split_seg (fb + 416#64) [32, 480]
  -- `0xadc -> 0xb80..0xb88`: `chain_key_to_pb_ok(x8 = fb+416, x0 = fb+992)`.
  sym_steps
  have hpa3_2x32 : pa3 - 2 * mallocPhysCost 33 - mallocPhysCost 32 - mallocPhysCost 32 =
      pa3 - 2 * mallocPhysCost 33 - 2 * mallocPhysCost 32 := by omega
  have hsa3_2x32 : sa3 - 2 * mallocSlotsCost 33 - mallocSlotsCost 32 - mallocSlotsCost 32 =
      sa3 - 2 * mallocSlotsCost 33 - 2 * mallocSlotsCost 32 := by omega
  rw [hpa3_2x32, hsa3_2x32]
  have hck_pb := deps.pext.chain_key_to_pb_ok (fb + 416#64) (fb + 992#64) .full recvCk
    (pa3 - 2 * mallocPhysCost 33 - 2 * mallocPhysCost 32)
    (sa3 - 2 * mallocSlotsCost 33 - 2 * mallocSlotsCost 32)
  have h416_al : (fb + 416#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h416_32 : (fb + 416#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa3_32c : mallocPhysCost 32 ≤ pa3 - 2 * mallocPhysCost 33 - 2 * mallocPhysCost 32 := by omega
  have hsa3_32c : mallocSlotsCost 32 ≤ sa3 - 2 * mallocSlotsCost 33 - 2 * mallocSlotsCost 32 := by omega
  sym_call hck_pb
  have hsimd := simdCsEq_step' hsimd hcs
  have hpa3_3x32 : pa3 - 2 * mallocPhysCost 33 - 2 * mallocPhysCost 32 - mallocPhysCost 32 =
      pa3 - 2 * mallocPhysCost 33 - 3 * mallocPhysCost 32 := by omega
  have hsa3_3x32 : sa3 - 2 * mallocSlotsCost 33 - 2 * mallocSlotsCost 32 - mallocSlotsCost 32 =
      sa3 - 2 * mallocSlotsCost 33 - 3 * mallocSlotsCost 32 := by omega
  rw [hpa3_3x32, hsa3_3x32]
  -- Unpack `VecProtoChainOwn` at `fb+72` (`rcChs0 = tr.ratchet.receiverChains.map .ofReceiverChain`).
  set rcChs0 := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  have hrc0_len : rcChs0.length = tr.ratchet.receiverChains.length := List.length_map _
  sep_rw [(by unfold VecProtoChainOwn; exact Entails.rfl :
      VecProtoChainOwn m.Block (fb + 72#64) .full rcChs0 ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨rcCap, rcBuf, h72_24, hrc_le, hrc_c63, hrc_104c63, hrc_nz, hrc_al, hrc_bnd⟩
  sep_rw [(by unfold PublicKeyAt; exact Entails.rfl :
      PublicKeyAt (fb + 100#64) .full oldSc.ratchetKey.publicKey ⊢ _)]
  sep_rw [(by unfold PrivateKeyAt; exact Entails.rfl :
      PrivateKeyAt (fb + 132#64) .full oldSc.ratchetKey.privateKey ⊢ _)]
  sym_open_inv as ⟨_, _⟩
  rw [prev_ctr_sub_eq]
  -- `0xb8c..0xb98`: load `len` (`x24`), `cap` (`x8`), compare `len == cap`.
  sym_steps
  -- Unified continuation at `0xba4` with capacity `rcCap' > rcChs0.length` and buffer `rcBuf'`!
  have hcont_ba4 : ∀ (rbba : MachineRegs) (rcCap' : Nat) (rcBuf' : BitVec 64) (paG saG : Nat),
      rbba.sp = fb → rbba.x29 = fb + 1424#64 → rbba.x19 = sretPtr →
      rbba.x20 = fb + 336#64 → rbba.x21 = statePtr → rbba.x22 = smPtr →
      rbba.x23 = fb + 1296#64 →
      rbba.x24 = BitVec.ofNat 64 rcChs0.length → rbba.x25 = fb + 416#64 →
      rbba.x26 = 33#64 → rbba.x27 = 32#64 →
      rbba.x28.truncate 32 = word32OfBytesLE (recvCkBs.drop 16) 0 →
      SimdCsEq rb0 rbba →
      rcChs0.length + 1 ≤ rcCap' → rcCap' < 2 ^ 63 → 104 * rcCap' < 2 ^ 63 →
      rcBuf' ≠ 0#64 → rcBuf'.toNat % 8 = 0 → rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64 →
      pa3 - 2 * mallocPhysCost 33 - 3 * mallocPhysCost 32 - synProtocolOps.callPhys ≤ paG →
      sa3 - 2 * mallocSlotsCost 33 - 3 * mallocSlotsCost 32 - synProtocolOps.callSlots ≤ saG →
      Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0xba4#64)
        (ctx ∗ regsOwn rbba ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1520) ∗
         ptsToU64 fb .full skVecPtr ∗
         ptsToUninit (fb + 8#64) 4 ∗
         ptsToU32 (fb + 12#64) .full (word32OfBytesLE (sendCkBs.drop 16) 0) ∗
         ptsToU64 (fb + 16#64) .full skTmpPtr ∗
         ptsToU64 (fb + 24#64) .full pkVecPtr ∗
         ptsToU64 (fb + 32#64) .full pkTmpPtr ∗
         ptsToUninit (fb + 40#64) 4 ∗
         ptsToU32 (fb + 44#64) .full (rb0.x5.truncate 32) ∗
         ptsToU64 (fb + 48#64) .full receiverPtr ∗
         ptsToU32 (fb + 56#64) .full sm.counter ∗
         ptsToUninit (fb + 60#64) 4 ∗
         ptsToU64 (fb + 64#64) .full senderPtr ∗
         ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcCap') ∗
         ptsToU64 (fb + 80#64) .full rcBuf' ∗
         ptsToU64 (fb + 88#64) .full (BitVec.ofNat 64 rcChs0.length) ∗
         ProtoChainSliceOwn m.Block rcBuf' .full rcChs0 ∗
         ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * rcChs0.length))
           (104 * rcCap' - 104 * rcChs0.length) ∗
         m.Block rcBuf' (104 * rcCap') ∗
         ptsToU32 (fb + 96#64) .full 1#32 ∗
         ptsTo (fb + 100#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
         ptsTo (fb + 132#64) .full oldSc.ratchetKey.privateKey.bytes.toList ∗
         ptsTo (fb + 164#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
         ptsToU32 (fb + 196#64) .full oldSc.chainKey.index ∗
         ptsToU32 (fb + 200#64) .full (word32OfBytesLE rk2Bs 0) ∗
         ptsToU64 (fb + 204#64) .full (word64OfBytesLE (rk2Bs.drop 4) 0) ∗
         ptsToU128 (fb + 212#64) .full (word128OfBytesLE (rk2Bs.drop 12) 0) ∗
         ptsToU32 (fb + 228#64) .full (word32OfBytesLE (rk2Bs.drop 28) 0) ∗
         ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
         ptsToU32 (fb + 240#64) .full
           (if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32) ∗
         ptsTo (fb + 244#64) .full trPad4 ∗
         RustVecU8Own m.Block (fb + 248#64) .full tr.pqrState ∗
         IdentityKeyAt (fb + 272#64) .full tr.localIdentityKey ∗
         IdentityKeyAt (fb + 304#64) .full tr.remoteIdentityKey ∗
         ptsToUninit (fb + 336#64) 80 ∗
         OptProtoChainKeyOwn m.Block (fb + 416#64) .full (some (.ofChainKey recvCk)) ∗
         ptsToUninit (fb + 448#64) 480 ∗
         PrivateKeyAt (fb + 928#64) .full oldSc.ratchetKey.privateKey ∗
         ptsToUninit (fb + 960#64) 32 ∗
         ChainKeyAt (fb + 992#64) .full recvCk ∗
         ptsToUninit (fb + 1028#64) 12 ∗
         ptsTo (fb + 1040#64) .full newPub.bytes.toList ∗
         ptsTo (fb + 1072#64) .full newPriv.bytes.toList ∗
         ptsToUninit (fb + 1104#64) 128 ∗
         ptsTo (fb + 1232#64) .full
           (leBytes128 (word128OfBytesLE (recvCkBs.drop 20) 0) ++
            leBytes128 (word128OfBytesLE recvCkBs 0)) ∗
         ptsTo (fb + 1264#64) .full
           (leBytes128 (word128OfBytesLE (sendCkBs.drop 20) 0) ++
            leBytes128 (word128OfBytesLE sendCkBs 0)) ∗
         ptsToU64 (fb + 1296#64) .full (BitVec.ofNat 64 skTmpCap) ∗
         ptsToU64 (fb + 1304#64) .full skTmpPtr ∗
         ptsToU64 (fb + 1312#64) .full 32#64 ∗
         ptsToUninit (fb + 1320#64) 104 ∗
         CalleeSavedStack fb rb0 ∗
         ptsTo pkTmpPtr .full sm.senderRatchetKey.serialize ∗ m.Block pkTmpPtr 33 ∗
         ptsTo pkVecPtr .full sm.senderRatchetKey.serialize ∗ m.Block pkVecPtr 33 ∗
         ptsTo skTmpPtr .full skBs ∗
         ptsToUninit (skTmpPtr + 32#64) (skTmpCap - 32) ∗ m.Block skTmpPtr skTmpCap ∗
         ptsTo skVecPtr .full skBs ∗ m.Block skVecPtr 32 ∗
         ptsToUninit sretPtr 48 ∗
         SessionStructureOwn m.Block statePtr .full sd1 ∗
         ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
         ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
         RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
         RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
         RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
         PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
         OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
         ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
         ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
         ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
         ptsTo (smPtr + 0x71#64) dqSm smPad7 ∗
         CoinsState pl dqTape np1 tp1 ∗
         AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
         m.Heap paG saG)
        (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
          dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
          recipientName recipientDev32 pt physAvail slotsAvail) := by
    intro rbba rcCap' rcBuf' paG saG hsp_b hx29_b hx19_b hx20_b hx21_b hx22_b hx23_b hx24_b hx25_b
      hx26_b hx27_b hx28_b hsimd_b hrc_lt' hrc_c63' hrc_104c63' hrc_nz' hrc_al' hrc_bnd'
      hpaG hsaG
    have hrbba_eq : rbba = { rbba with
        sp := fb, x29 := fb + 1424#64, x19 := sretPtr, x20 := fb + 336#64,
        x21 := statePtr, x22 := smPtr, x23 := fb + 1296#64,
        x24 := BitVec.ofNat 64 rcChs0.length,
        x25 := fb + 416#64, x26 := 33#64, x27 := 32#64 } := by
      cases rbba; dsimp only at hsp_b hx29_b hx19_b hx20_b hx21_b hx22_b hx23_b hx24_b hx25_b hx26_b hx27_b
      rw [hsp_b, hx29_b, hx19_b, hx20_b, hx21_b, hx22_b, hx23_b, hx24_b, hx25_b, hx26_b, hx27_b]
    rw [hrbba_eq] at hx28_b hsimd_b ⊢
    -- Split 104B slot at `dst = rcBuf' + 104 * rcChs0.length` for writing the Bug 03 `ProtoChainData`.
    set dst := rcBuf' + BitVec.ofNat 64 (104 * rcChs0.length)
    have hdst_104 : dst.toNat + 104 ≤ 2 ^ 64 := by
      dsimp only [dst]
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hsplit_slot :
        ptsToUninit dst (104 * rcCap' - 104 * rcChs0.length) =
        (ptsToUninit dst 104 ∗
         ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * (rcChs0.length + 1)))
           (104 * (rcCap' - (rcChs0.length + 1)))) := by
      have hsub : 104 * rcCap' - 104 * rcChs0.length = 104 + 104 * (rcCap' - (rcChs0.length + 1)) := by
        omega
      rw [hsub, ptsToUninit_add (by omega)]
      have haddr : dst + 104#64 = rcBuf' + BitVec.ofNat 64 (104 * (rcChs0.length + 1)) := by
        dsimp only [dst]; rw [Nat.mul_add, Nat.mul_one, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [haddr]
    rw [hsplit_slot]
    split_seg dst [16, 16, 16, 16, 8, 16, 16]
    -- Relocate `OptProtoChainKeyOwn` from `fb+416` -> `dst+72` (`32 B`)!
    have hdst72_32 : (dst + 72#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hdst_104 (by decide) (by decide)
    sep_rw [reloc_optChainKey m.Block .full (some (.ofChainKey recvCk)) (fb + 416#64) (dst + 72#64) hdst72_32]
    sym_open_inv as ⟨ckPbRaw32, hckPb32⟩
    rw [ptsTo_split32_2Q (fb + 416#64) .full ckPbRaw32 hckPb32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- `0xba4..0xbf8`: write 104B Bug 03 `ProtoChainData`, increment `len`, call `rust_dealloc(skTmpPtr, skTmpCap, 1)`.
    sym_steps to 0xba8
    sym_steps to 0xbb0
    -- Rewrite `madd x8, x24, x8, x9` = `dst` before stores!
    have hmadd_eq : rcBuf' + BitVec.ofNat 64 rcChs0.length *
        BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = dst := by
      dsimp only [dst]
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 by decide]
      exact madd_104_bv rcChs0.length rcBuf' (by omega)
    rw [hmadd_eq]
    sym_steps
    -- Split 4×16B `stp` chunks at `dst+{0,16,32,48}` into `ptsToU64`s!
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide]
    rw [ptsTo_pair64_eq dst .full 33#64 pkVecPtr,
        ptsTo_pair64_eq (dst + 16#64) .full 33#64 32#64,
        ptsTo_pair64_eq (dst + 32#64) .full skVecPtr 32#64,
        ptsTo_pair64_eq (dst + 48#64) .full 0#64 8#64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Deallocate `skTmpPtr` (`0xbec: cbz x1; 0xbf8: rust_dealloc`).
    sym_branch hcbz_sk
    · exfalso; apply hskTmp_ne0
      have := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_sk)
      rwa [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    sym_steps
    refine reaches_forget_ptsTo skTmpPtr 32 (by sep_frame; exact Entails.rfl) hsk32 ?_
    refine reaches_merge_uninit skTmpPtr 32 (skTmpCap - 32) (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [Nat.add_sub_of_le hsk_le]
    have hfree_sk := dealloc_no_refund_in_rt_ctx m skTmpPtr skTmpCap paG saG
      deps.rt_pl deps.rt_ctx deps.m_ctx
    sym_call hfree_sk
    have hsimd_b := simdCsEq_step' hsimd_b hcs
    -- `0xbfc..0xc0c`: deallocate `pkTmpPtr` (`33 B`).
    sym_steps
    refine reaches_forget_ptsTo pkTmpPtr 33 (by sep_frame; exact Entails.rfl) hpk33 ?_
    have hfree_pk := dealloc_no_refund_in_rt_ctx m pkTmpPtr 33 paG saG
      deps.rt_pl deps.rt_ctx deps.m_ctx
    sym_call hfree_pk
    have hsimd_b := simdCsEq_step' hsimd_b hcs
    -- `0xc10..0xc18`: `cmp x26, #6` (`len + 1 ≤ 5 < 6` -> branches directly to `0xcb8`!).
    have hlen_lt6 : (BitVec.ofNat 64 rcChs0.length + 1#64).toNat < 6 := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    -- Prepare `fb+96..199` and `newPub`/`newPriv` (`fb+1040..1103`) and `fb+1104..1231` and `fb+704..735` for `0xcb8..0xd14`!
    refine reaches_forget_ptsTo (fb + 100#64) 32 (by sep_frame; exact Entails.rfl) oldSc.ratchetKey.publicKey.bytes.toList_length ?_
    refine reaches_forget_ptsTo (fb + 132#64) 32 (by sep_frame; exact Entails.rfl) oldSc.ratchetKey.privateKey.bytes.toList_length ?_
    refine reaches_forget_ptsTo (fb + 164#64) 32 (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32]) ?_
    forget_u (fb + 196#64) 4
    merge_seg (fb + 100#64) [32, 32, 32, 4]
    split_seg (fb + 100#64) [16, 16, 16, 16, 16, 4, 16]
    split_seg (fb + 1104#64) [16, 32, 32, 16, 32]
    split_seg (fb + 448#64) [256, 16, 16, 192]
    -- `0xc10..0xc18 -> 0xcb8..0xd14 -> 0x3ec`!
    sym_steps
    sym_branch hbr_lt6
    swap
    · exfalso
      rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_lt6
      exact hbr_lt6 hlen_lt6
    sym_steps to 0x3ec
    rw [AtomSep.readSlice_zero_full newPub.bytes.toList_length,
        AtomSep.readSlice_zero_full newPriv.bytes.toList_length]
    -- Pack the newly written Bug 03 `ProtoChainData` + `VecProtoChainOwn`!
    set ch0 : ProtoChainData :=
      { senderRatchetKey := sm.senderRatchetKey.serialize
        senderRatchetKeyPrivate := skBs
        messageKeys := []
        chainKey := some (.ofChainKey recvCk) }
    have hck_dst72 : (ptsToU128 (dst + 72#64) .full (word128OfBytesLE ckPbRaw32 0) ∗
        ptsToU128 (dst + 88#64) .full (word128OfBytesLE ckPbRaw32 16)) =
        ptsTo (dst + 72#64) .full ckPbRaw32 := by
      rw [ptsTo_split32_2Q (dst + 72#64) .full ckPbRaw32 hckPb32]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (Entails.of_eq hck_dst72) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub
      (sepImp_mp (ptsTo (dst + 72#64) .full ckPbRaw32)
        (OptProtoChainKeyOwn m.Block (dst + 72#64) .full (some (.ofChainKey recvCk))))
      (by sep_frame; exact Entails.rfl) ?_
    have hpk_vec_own : (ptsToU64 dst .full 33#64 ∗ ptsToU64 (dst + 8#64) .full pkVecPtr ∗
        ptsToU64 (dst + 16#64) .full 33#64 ∗ ptsTo pkVecPtr .full sm.senderRatchetKey.serialize ∗
        m.Block pkVecPtr 33) ⊢ RustVecU8Own m.Block dst .full sm.senderRatchetKey.serialize := by
      have h := rustVecU8Own_fresh m.Block dst pkVecPtr sm.senderRatchetKey.serialize
        (by omega) (by rw [hpk33]; decide) (by rw [hpk33]; decide) hpkVec_nz (by rw [hpk33]; exact hpkVec_bnd)
      rw [hpk33] at h; exact h
    have hsk_vec_own : (ptsToU64 (dst + 24#64) .full 32#64 ∗ ptsToU64 (dst + 32#64) .full skVecPtr ∗
        ptsToU64 (dst + 40#64) .full 32#64 ∗ ptsTo skVecPtr .full skBs ∗ m.Block skVecPtr 32) ⊢
        RustVecU8Own m.Block (dst + 24#64) .full skBs := by
      have h := rustVecU8Own_fresh m.Block (dst + 24#64) skVecPtr skBs
        (bv64_add_bound hdst_104 (by decide) (by decide)) (by rw [hsk32]; decide)
        (by rw [hsk32]; decide) hskVec_nz (by rw [hsk32]; exact hskVec_bnd)
      simp only [BitVec.add_assoc, BitVec.reduceAdd, hsk32] at h; exact h
    have hmk_own := vecProtoMessageKeyOwn_empty m.Block (dst + 48#64)
      (bv64_add_bound hdst_104 (by decide) (by decide))
    refine reaches_apply_sub hpk_vec_own (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hsk_vec_own (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hmk_own (by sep_frame; exact Entails.rfl) ?_
    have hch0_own : (RustVecU8Own m.Block dst .full sm.senderRatchetKey.serialize ∗
        RustVecU8Own m.Block (dst + 24#64) .full skBs ∗
        VecProtoMessageKeyOwn m.Block (dst + 48#64) .full [] ∗
        OptProtoChainKeyOwn m.Block (dst + 72#64) .full (some (.ofChainKey recvCk))) ⊢
        ProtoChainOwn m.Block dst .full ch0 := by
      unfold ProtoChainOwn; rw [pure_eq_emp hdst_104, emp_sepConj]; sep_perm
    refine reaches_apply_sub hch0_own (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (protoChainSliceOwn_append_one m.Block rcBuf' .full rcChs0 ch0)
      (by sep_frame; exact Entails.rfl) ?_
    set rcChs1 := rcChs0 ++ [ch0]
    have hlen1_bv : BitVec.ofNat 64 rcChs0.length + 1#64 = BitVec.ofNat 64 rcChs1.length := by
      simp only [rcChs1, List.length_append, List.length_singleton, BitVec.ofNat_add]
    have hvec_rc1 : (ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcCap') ∗
        ptsToU64 (fb + 80#64) .full rcBuf' ∗
        ptsToU64 (fb + 88#64) .full (BitVec.ofNat 64 rcChs0.length + 1#64) ∗
        ProtoChainSliceOwn m.Block rcBuf' .full rcChs1 ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * (rcChs0.length + 1)))
          (104 * (rcCap' - (rcChs0.length + 1))) ∗
        m.Block rcBuf' (104 * rcCap')) ⊢
        VecProtoChainOwn m.Block (fb + 72#64) .full rcChs1 := by
      unfold VecProtoChainOwn
      refine Entails.trans ?_ (sepExists_intro _ rcCap')
      refine Entails.trans ?_ (sepExists_intro _ rcBuf')
      have hrc1_len : rcChs1.length = rcChs0.length + 1 := by simp [rcChs1]
      have hne0 : rcCap' ≠ 0 := by omega
      rw [pure_eq_emp ⟨h72_24, by omega, hrc_c63', hrc_104c63', hrc_nz', hrc_al', hrc_bnd'⟩,
          emp_sepConj, hlen1_bv, hrc1_len]
      simp only [hne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub hvec_rc1 (by sep_frame; exact Entails.rfl) ?_
    -- Pack updated `OptSenderChainAt` (`fb+96..199`), `rootKey` (`fb+200..231`), `TripleRatchetOwnProto` (`fb+72..335`), & `SignalMessageOwn`!
    set prevCtr : BitVec 32 :=
      if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
    set scNew : SenderChain := ⟨⟨newPub, newPriv⟩, sendCk⟩
    set rs1 : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk2Bs
        senderChain := some scNew
        receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
        previousCounter := prevCtr }
    set tr1 : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs1 }
    have hsc_pack : (ptsToU32 (fb + 96#64) .full 1#32 ∗
        ptsToU128 (fb + 100#64) .full (word128OfBytesLE newPub.bytes.toList 0) ∗
        ptsToU128 (fb + 116#64) .full (word128OfBytesLE newPub.bytes.toList 16) ∗
        ptsToU128 (fb + 132#64) .full (word128OfBytesLE newPriv.bytes.toList 0) ∗
        ptsToU128 (fb + 148#64) .full (word128OfBytesLE newPriv.bytes.toList 16) ∗
        ptsToU128 (fb + 164#64) .full (word128OfBytesLE sendCkBs 0) ∗
        ptsToU32 (fb + 180#64) .full (word32OfBytesLE (sendCkBs.drop 16) 0) ∗
        ptsToU128 (fb + 184#64) .full (word128OfBytesLE (sendCkBs.drop 20) 0)) ⊢
        OptSenderChainAt (fb + 96#64) .full (some scNew) := by
      unfold OptSenderChainAt KeyPairAt PublicKeyAt PrivateKeyAt
      dsimp only [scNew]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [chainKeyAt_eq_ptsTo36,
          ptsTo_split32_2Q (fb + 100#64) .full newPub.bytes.toList newPub.bytes.toList_length,
          ptsTo_split32_2Q (fb + 132#64) .full newPriv.bytes.toList newPriv.bytes.toList_length,
          split_ptsTo36_16_4_16 (fb + 164#64) .full hsendCkBs_len,
          pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide) : (fb + 96#64).toNat + 104 ≤ 2 ^ 64),
          pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide) : (fb + 100#64).toNat + 64 ≤ 2 ^ 64),
          pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide) : (fb + 100#64).toNat + 32 ≤ 2 ^ 64),
          pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide) : (fb + 132#64).toNat + 32 ≤ 2 ^ 64),
          pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide) : (fb + 164#64).toNat + 36 ≤ 2 ^ 64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, emp_sepConj]; sep_perm
    have hrk2_pack : (ptsToU32 (fb + 200#64) .full (word32OfBytesLE rk2Bs 0) ∗
        ptsToU64 (fb + 204#64) .full (word64OfBytesLE (rk2Bs.drop 4) 0) ∗
        ptsToU128 (fb + 212#64) .full (word128OfBytesLE (rk2Bs.drop 12) 0) ∗
        ptsToU32 (fb + 228#64) .full (word32OfBytesLE (rk2Bs.drop 28) 0)) =
        ptsTo (fb + 200#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) := by
      rw [LibsignalBinary.Proofs.Protocol.RatchetKeys1a.keyToBytes32_bytesToKey32_of_len32 hrk2_32,
          split_ptsTo32_4_8_16_4 (fb + 200#64) .full hrk2_32]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub hsc_pack (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (Entails.of_eq hrk2_pack) (by sep_frame; exact Entails.rfl) ?_
    have htr1_pack : (VecProtoChainOwn m.Block (fb + 72#64) .full rcChs1 ∗
        OptSenderChainAt (fb + 96#64) .full (some scNew) ∗
        ptsTo (fb + 200#64) .full (keyToBytes32 rs1.rootKey) ∗
        ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 rs1.maxForwardJumps) ∗
        ptsToU32 (fb + 240#64) .full rs1.previousCounter ∗
        ptsTo (fb + 244#64) .full trPad4 ∗
        RustVecU8Own m.Block (fb + 248#64) .full tr1.pqrState ∗
        IdentityKeyAt (fb + 272#64) .full tr1.localIdentityKey ∗
        IdentityKeyAt (fb + 304#64) .full tr1.remoteIdentityKey) ⊢
        TripleRatchetOwnProto m.Block (fb + 72#64) .full tr1 rcChs1 := by
      unfold TripleRatchetOwnProto RatchetStateOwnProto
      dsimp only [tr1, rs1]
      rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ trPad4))
      rw [pure_eq_emp ⟨bv64_add_bound hfb_bnd (by decide) (by decide), htrPad4⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub htr1_pack (by sep_frame; exact Entails.rfl) ?_
    have hsm_repack : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
        RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
        RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
        OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
        ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
        ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
        ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
        ptsTo (smPtr + 0x71#64) dqSm smPad7) ⊢
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
      unfold SignalMessageOwn
      refine Entails.trans ?_ (sepExists_intro _ smPad7)
      rw [pure_eq_emp ⟨hsm120, hsmPad7⟩, emp_sepConj]; sep_perm
    refine reaches_apply_sub hsm_repack (by sep_frame; exact Entails.rfl) ?_
    -- Forget dead stack slots and merge into Stage 4's clean uninit layout!
    forget_u fb 8
    forget_u (fb + 12#64) 4
    forget_u (fb + 16#64) 8
    forget_u (fb + 24#64) 8
    forget_u (fb + 32#64) 8
    forget_u (fb + 44#64) 4
    merge_seg fb [8, 4, 4, 8, 8, 8, 4, 4]
    forget_u (fb + 416#64) 16
    forget_u (fb + 432#64) 16
    merge_seg (fb + 336#64) [80, 16, 16, 256]
    sep_rw [(by unfold PrivateKeyAt; exact Entails.rfl :
        PrivateKeyAt (fb + 928#64) .full oldSc.ratchetKey.privateKey ⊢ _)]
    sym_open_inv as ⟨_⟩
    rw [chainKeyAt_eq_ptsTo36 (fb + 992#64) .full recvCk]; sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo (fb + 928#64) 32 (by sep_frame; exact Entails.rfl) oldSc.ratchetKey.privateKey.bytes.toList_length ?_
    refine reaches_forget_ptsTo (fb + 992#64) 36 (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32, leBytes32]) ?_
    refine reaches_forget_ptsTo (fb + 1040#64) 32 (by sep_frame; exact Entails.rfl) newPub.bytes.toList_length ?_
    refine reaches_forget_ptsTo (fb + 1072#64) 32 (by sep_frame; exact Entails.rfl) newPriv.bytes.toList_length ?_
    refine reaches_forget_ptsTo (fb + 1120#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    refine reaches_forget_ptsTo (fb + 1152#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    forget_u (fb + 1184#64) 16
    refine reaches_forget_ptsTo (fb + 1232#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    refine reaches_forget_ptsTo (fb + 1264#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    forget_u (fb + 1296#64) 8
    forget_u (fb + 1304#64) 8
    forget_u (fb + 1312#64) 8
    merge_seg (fb + 736#64) [192, 32, 32, 36, 12, 32, 32, 16, 32, 32, 16, 32, 32, 32, 8, 8, 8, 104]
    -- Call Stage 4!
    have hmatch1 : RecvChainsMatchKeys rs1.receiverChains rcChs1 :=
      recvChainsMatchKeys_append_one sm.senderRatchetKey recvCk skBs
    have hfind1 : rs1.findReceiverChainIndex sm.senderRatchetKey = some tr.ratchet.receiverChains.length :=
      findReceiverChainIndex_append_self (findReceiverChainIndex_none_of_key_none hfind_none)
    have hci1 : rcChs1[tr.ratchet.receiverChains.length]? = some ch0 := by
      dsimp only [rcChs1]; rw [← hrc0_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    sym_bind_regs rb4
    have hsp4_4 : rb4.sp = rb0.sp - 1520#64 := rfl
    have hx29_4 : rb4.x29 = (rb0.sp - 1520#64) + 1424#64 := rfl
    have hx11_4 : rb4.x11 = (rb0.sp - 1520#64) + 720#64 := rfl
    have hx19_4 : rb4.x19 = sretPtr := rfl
    have hx20_4 : rb4.x20 = (rb0.sp - 1520#64) + 336#64 := rfl
    have hx21_4 : rb4.x21 = statePtr := rfl
    have hx22_4 : rb4.x22 = smPtr := rfl
    have hx23_4 : rb4.x23 = (rb0.sp - 1520#64) + 1296#64 := rfl
    have hx24_4 : rb4.x24.truncate 8 = messageTypeByte .whisper := by
      dsimp only [rb4]; exact hmsg_mt
    have hx25_4 : rb4.x25 = (rb0.sp - 1520#64) + 416#64 := rfl
    have hx28_4 : rb4.x28.truncate 32 = word32OfBytesLE (recvCkBs.drop 16) 0 := by
      dsimp only [rb4]; exact hx28_b
    have hsimd_4 : SimdCsEq rb0 rb4 := by
      dsimp only [SimdCsEq, rb4]; exact hsimd_b
    have hstage4 := stage4_consume_spqr_mkg m abortPre deps rb0 rb4 sretPtr statePtr senderPtr receiverPtr smPtr
      np1 dqS dqR dqSm dqTape sd sd1 sdAfter sm smAddrs senderName senderDev32 recipientName
      recipientDev32 tp1 pt physAvail slotsAvail paG saG tr1 rcChs1 scNew recvCk
      tr.ratchet.receiverChains.length ch0 spqrOut salt hsp0
      ⟨hbud_stk.1, hbud_stk.2.1, hbud_stk.2.2.2.2.2.1, hbud_stk.2.2.2.2.2.2.1,
       hbud_stk.2.2.2.2.2.2.2.1, hbud_stk.2.2.2.2.2.2.2.2⟩
      hsp4_4 hx29_4 hx11_4 hx19_4 hx20_4 hx21_4 hx22_4 hx23_4 hx24_4 hx25_4 hx28_4 hsimd_4
      hsret48 hsender_nz hsm_nz hsm_al hsm_addrs hsname_le hser_s hser_r
      hsm_ser_lo hsm_ser_hi hsm_pqr_le hsm_ct_max rfl hmaxj hctr0 hrecv_idx0 hmatch1 hfind1
      hci1 hpqr_len hpqr_val hpqr_term hspqr hsalt hmac haes hsd_final
      (by omega) (by omega) (by omega) (by omega)
    refine Reaches.mono_pre ?_ hstage4
    sep_frame; try exact Entails.rfl
  -- Discharge the two branches of `0xb98: b.ne` (`len = cap` -> `grow_one_chain` vs `len ≠ cap`)!
  sym_branch hgrow
  · -- `rcChs0.length ≠ rcCap` (skip `grow_one_chain`, already have spare slot!)
    have hne : rcChs0.length ≠ rcCap := by
      intro heq; simp [heq] at hgrow
    have hcap_ne0 : rcCap ≠ 0 := by omega
    simp only [hcap_ne0, ↓reduceIte]
    have hsub_eq : 104 * (rcCap - rcChs0.length) = 104 * rcCap - 104 * rcChs0.length := by omega
    rw [hsub_eq]
    sym_bind_regs rbba
    have hsimd_ba : SimdCsEq rb0 rbba := by
      dsimp only [SimdCsEq, rbba]; exact hsimd
    refine Reaches.mono_pre ?_
      (hcont_ba4 rbba rcCap rcBuf
        (pa3 - 2 * mallocPhysCost 33 - 3 * mallocPhysCost 32)
        (sa3 - 2 * mallocSlotsCost 33 - 3 * mallocSlotsCost 32)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hx28 hsimd_ba
        (by omega) hrc_c63 hrc_104c63 hrc_nz hrc_al hrc_bnd (by omega) (by omega))
    sep_frame; try exact Entails.rfl
  · -- `rcChs0.length = rcCap` -> call `grow_one_chain_ok` (`0xba0`)!
    have heq : rcChs0.length = rcCap := by
      have hbv : BitVec.ofNat 64 rcChs0.length = BitVec.ofNat 64 rcCap := by
        simpa [bne_iff_ne] using hgrow
      have := congrArg BitVec.toNat hbv
      rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at this
    by_cases hc0 : rcCap = 0
    · -- `rcCap = 0`, `rcChs0 = []`!
      have hnil : rcChs0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hite : (if rcCap = 0 then (emp : SepProp)
          else ProtoChainSliceOwn m.Block rcBuf .full rcChs0 ∗
            (ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs0.length))
              (104 * (rcCap - rcChs0.length)) ∗ m.Block rcBuf (104 * rcCap))) = emp := by
        simp [hc0]
      rw [hite, emp_sepConj]
      sym_steps
      rw [hc0]
      have hgrow_call := deps.pext.grow_one_chain_ok (fb + 72#64) rcBuf 0 []
        (pa3 - 2 * mallocPhysCost 33 - 3 * mallocPhysCost 32)
        (sa3 - 2 * mallocSlotsCost 33 - 3 * mallocSlotsCost 32) (by decide)
      have h72_al : (fb + 72#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
      have h72_16 : (fb + 72#64).toNat + 16 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
      have hpa_g0 : 5500000 ≤ pa3 - 2 * mallocPhysCost 33 - 3 * mallocPhysCost 32 := by omega
      have hsa_g0 : 896 ≤ sa3 - 2 * mallocSlotsCost 33 - 3 * mallocSlotsCost 32 := by omega
      sym_call hgrow_call
      have hsimd := simdCsEq_step' hsimd hcs
      sym_open_inv as ⟨newCap, newBuf, paG, saG, hnc_gt, hnc63, hnc104, hnb_nz, hnb_al, hnb_bnd, hpaG, hsaG⟩
      simp only [Nat.sub_zero, ptsTo_nil, emp_sepConj]
      have hslice_nil : (emp : SepProp) ⊢ ProtoChainSliceOwn m.Block newBuf .full rcChs0 := by
        rw [hnil]; unfold ProtoChainSliceOwn; exact Entails.rfl
      sym_bind_regs rbba
      refine Reaches.mono_pre ?_
        (hcont_ba4 rbba newCap newBuf paG saG rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hx28 hsimd
          (by omega) hnc63 hnc104 hnb_nz hnb_al hnb_bnd hpaG hsaG)
      rw [show rcChs0.length = 0 by omega]; simp only [Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ emp ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ hslice_nil) (by sep_frame; try exact Entails.rfl)
    · -- `0 < rcCap = rcChs0.length ≤ 4 ≤ 1000` -> relocate `ProtoChainSliceOwn` via `ireloc_protoChainSlice`!
      simp only [hc0, ↓reduceIte]
      sep_rw [ireloc_protoChainSlice m.Block rcChs0 (by omega) rcBuf]
      sym_open_inv as ⟨usedBs, B_used, hused_len, hpack_used⟩
      have hsub_eq : 104 * (rcCap - rcChs0.length) = 104 * rcCap - usedBs.length := by omega
      rw [hsub_eq, ← hused_len]
      sym_steps
      have hgrow_call := deps.pext.grow_one_chain_ok (fb + 72#64) rcBuf rcCap usedBs
        (pa3 - 2 * mallocPhysCost 33 - 3 * mallocPhysCost 32)
        (sa3 - 2 * mallocSlotsCost 33 - 3 * mallocSlotsCost 32) (by omega)
      have h72_al : (fb + 72#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
      have h72_16 : (fb + 72#64).toNat + 16 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
      have hused_le : usedBs.length ≤ 104 * rcCap := by omega
      have hgrow_cap62 : 104 * max 4 (2 * rcCap) < 2 ^ 62 := by omega
      have hpa_g1 : 5500000 ≤ pa3 - 2 * mallocPhysCost 33 - 3 * mallocPhysCost 32 := by omega
      have hsa_g1 : 896 ≤ sa3 - 2 * mallocSlotsCost 33 - 3 * mallocSlotsCost 32 := by omega
      have hite_g : (ptsTo rcBuf .full usedBs ∗
          ptsToUninit (rcBuf + BitVec.ofNat 64 usedBs.length) (104 * rcCap - usedBs.length) ∗
          m.Block rcBuf (104 * rcCap)) =
          (if rcCap = 0 then emp else ptsTo rcBuf .full usedBs ∗
            ptsToUninit (rcBuf + BitVec.ofNat 64 usedBs.length) (104 * rcCap - usedBs.length) ∗
            m.Block rcBuf (104 * rcCap)) := by simp [hc0]
      refine reaches_apply_sub (Entails.of_eq hite_g) (by sep_frame; exact Entails.rfl) ?_
      sym_call hgrow_call
      have hsimd := simdCsEq_step' hsimd hcs
      sym_open_inv as ⟨newCap, newBuf, paG, saG, hnc_gt, hnc63, hnc104, hnb_nz, hnb_al, hnb_bnd, hpaG, hsaG⟩
      refine reaches_apply_sub (hpack_used newBuf (by omega)) (by sep_frame; exact Entails.rfl) ?_
      rw [hused_len]
      sym_bind_regs rbba
      exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
        (hcont_ba4 rbba newCap newBuf paG saG rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hx28 hsimd
          (by omega) hnc63 hnc104 hnb_nz hnb_al hnb_bnd hpaG hsaG)

/-! ## 5. Stage 2 (`0x4f8 → 0x8c0`): DH Ratchet Chains, `Coins::fill`, Clamp, `derive_pub` -/

set_option maxHeartbeats 900000 in
private theorem stage2_dh_chains {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug03TryDecryptDeps onExit pl ctx m abortPre)
    (rb0 rb2 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sd1 sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape pt : List (BitVec 8)) (physAvail slotsAvail pa2 sa2 : Nat)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1Bs : List (BitVec 8)) (recvCk : ChainKey) (h32 : (tape.take 32).length = 32)
    (rk2Bs : List (BitVec 8)) (sendCk : ChainKey) (spqrOut : Recv) (salt : Salt)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (hbud_stk : 1520 ≤ tryDecryptStackNeed m synProtocolOps ∧
      synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      32 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      48 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      trApplyStackNeed m ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      80 ≤ tryDecryptStackNeed m synProtocolOps - 1520)
    (hsp2 : rb2.sp = rb0.sp - 1520#64) (hx29 : rb2.x29 = (rb0.sp - 1520#64) + 1424#64)
    (hx11 : rb2.x11 = (rb0.sp - 1520#64) + 720#64)
    (hx19 : rb2.x19 = sretPtr) (hx20 : rb2.x20 = (rb0.sp - 1520#64) + 336#64)
    (hx21 : rb2.x21 = statePtr) (hx23 : rb2.x23 = (rb0.sp - 1520#64) + 1296#64)
    (hx24 : rb2.x24.truncate 32 = rb0.x5.truncate 32)
    (hx25 : rb2.x25 = (rb0.sp - 1520#64) + 416#64)
    (hx26 : rb2.x26 = smPtr) (hx27 : rb2.x27 = (rb0.sp - 1520#64) + 72#64)
    (hsimd2 : SimdCsEq rb0 rb2)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsender_nz : senderPtr ≠ 0#64) (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm_addrs : smAddrs = sm.addresses)
    (hsname_le : senderName.length ≤ 1048576)
    (hser_s : (serviceIdParse uuidTryParse senderName).isSome)
    (hser_r : (serviceIdParse uuidTryParse recipientName).isSome)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_pqr_le : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct_max : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hmsg_mt : (rb0.x5.truncate 32).truncate 8 = messageTypeByte .whisper)
    (hfind_none : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hlen_le : tr.ratchet.receiverChains.length ≤ 4)
    (hmaxj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hctr0 : sm.counter = 0#32) (htape32 : 32 ≤ tape.length)
    (hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk))
    (hrk1_32 : rk1Bs.length = 32) (hrecv_idx0 : recvCk.index = 0#32)
    (hc2 : synProtocolOps.createChainEval rk1Bs sm.senderRatchetKey
      ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2Bs, sendCk))
    (hrk2_32 : rk2Bs.length = 32)
    (hpqr_len : tr.pqrState.length ≤ 300000)
    (hpqr_val : synProtocolOps.trPqrValid tr.pqrState)
    (hpqr_term : synProtocolOps.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac :
      let mkg := recvCk.messageKeys realCrypto.F
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      sm.verifyMacWithAddresses realCrypto.F
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true)
    (haes :
      let mkg := recvCk.messageKeys realCrypto.F
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hsd_final :
      let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
      let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
      let prevCtr : BitVec 32 :=
        if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
      let ch0 : ProtoChainData :=
        { senderRatchetKey := sm.senderRatchetKey.serialize
          senderRatchetKeyPrivate := oldSc.ratchetKey.privateKey.bytes.toList
          messageKeys := []
          chainKey := some (.ofChainKey recvCk) }
      let rcChs1 := tr.ratchet.receiverChains.map .ofReceiverChain ++ [ch0]
      let rcChs2 := rcChs1.set tr.ratchet.receiverChains.length
        { ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F recvCk)) }
      let rs1 : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2Bs
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
          previousCounter := prevCtr }
      let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs1, pqrState := spqrOut.state }
      { { applyTrProto tr' sd1 with receiverChains := rcChs2 } with
        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter)
    (hpa2 : 6 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
      2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length ≤ pa2)
    (hsa2 : 6 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
      2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length ≤ sa2)
    (hpa_fin : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤
      pa2 - (6 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
        2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length))
    (hsa_fin : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤
      sa2 - (6 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
        2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length)) :
    let fb := rb0.sp - 1520#64
    Reaches onExit (pl.atomAddr bug03TryDecryptAtom.id + 0x4f8#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1520) ∗
       ptsToUninit fb 48 ∗
       ptsToU64 (fb + 48#64) .full receiverPtr ∗
       ptsToU32 (fb + 56#64) .full sm.counter ∗
       ptsToUninit (fb + 60#64) 4 ∗
       ptsToU64 (fb + 64#64) .full senderPtr ∗
       TripleRatchetOwnProto m.Block (fb + 72#64) .full tr
         (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
       ptsToUninit (fb + 336#64) 1088 ∗
       CalleeSavedStack fb rb0 ∗
       ptsToUninit sretPtr 48 ∗
       SessionStructureOwn m.Block statePtr .full sd1 ∗
       ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
       SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
       CoinsState pl dqTape nextPtr tape ∗
       AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
       m.Heap pa2 sa2)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m synProtocolOps) ∗
        ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          ⌜physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤ pa ∧
            slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤ sa⌝ ∗
          PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full sdAfter ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CoinsState pl dqTape np' tp' ∗
          CliHwStorageInv pl ∗
          m.Heap pa sa) := by
  intro fb
  change Reaches onExit _ _
    (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
      dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
      recipientName recipientDev32 pt physAvail slotsAvail)
  have hcode := deps.code_td
  have v53c := deps.no_veneers 0x53c
  have v794 := deps.no_veneers 0x794
  have v7c8 := deps.no_veneers 0x7c8
  have v7d8 := deps.no_veneers 0x7d8
  have v7ec := deps.no_veneers 0x7ec
  have hfb_toNat : fb.toNat = rb0.sp.toNat - 1520 := by
    dsimp only [fb]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1520 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod8 : fb.toNat % 8 = 0 := by omega
  have hfb_bnd : fb.toNat + 1520 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hstk_1520 : 1520 ≤ tryDecryptStackNeed m synProtocolOps := hbud_stk.1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hbud_stk.2.1
  have hstk_80 : 80 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := by omega
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  have hpa2_n : 6 * 5500000 + synProtocolOps.spqrRecvPhys + 2 * mallocPhysCost 33 +
      5 * mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length ≤ pa2 := hpa2
  have hsa2_n : 6 * 896 + synProtocolOps.spqrRecvSlots + 2 * mallocSlotsCost 33 +
      5 * mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length ≤ sa2 := hsa2
  have hrb2_eq : rb2 = { rb2 with
      sp := fb, x29 := fb + 1424#64, x11 := fb + 720#64, x19 := sretPtr,
      x20 := fb + 336#64, x21 := statePtr, x23 := fb + 1296#64, x25 := fb + 416#64,
      x26 := smPtr, x27 := fb + 72#64 } := by
    cases rb2; dsimp only at hsp2 hx29 hx11 hx19 hx20 hx21 hx23 hx25 hx26 hx27
    rw [hsp2, hx29, hx11, hx19, hx20, hx21, hx23, hx25, hx26, hx27]
  rw [hrb2_eq] at hx24 hsimd2 ⊢
  -- Open `TripleRatchetOwnProto` & `OptSenderChainAt (some oldSc)` & `SignalMessageOwn`.
  sep_rw [(by unfold TripleRatchetOwnProto RatchetStateOwnProto; rw [hsc]; exact Entails.rfl :
      TripleRatchetOwnProto m.Block (fb + 72#64) .full tr
        (tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain) ⊢ _)]
  sym_open_inv as ⟨trPad4, _, _, htrPad4⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [(by unfold OptSenderChainAt KeyPairAt PrivateKeyAt; exact Entails.rfl :
      OptSenderChainAt (fb + 96#64) .full (some oldSc) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨h96_104, h100_64, h132_32⟩
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  -- Split `oldSc.priv` (`fb+132`) and `rootKey` (`fb+200`) into 2×u128 for `0x504..0x538`!
  rw [ptsTo_split32_2Q (fb + 132#64) .full oldSc.ratchetKey.privateKey.bytes.toList
        oldSc.ratchetKey.privateKey.bytes.toList_length,
      ptsTo_split32_2Q (fb + 200#64) .full (keyToBytes32 tr.ratchet.rootKey) (by simp [keyToBytes32])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  split_seg (fb + 336#64) [80, 72, 440, 32, 32, 16, 4, 16, 12, 16, 16, 32, 16, 80, 4, 8, 16, 4, 32, 32, 16, 16, 96]
  -- `0x4f8..0x53c`: copy `oldSc.priv` -> `fb+928`, `rootKey` -> `fb+960`, zero `fb+200..231`, call `create_chain #1`!
  sym_steps
  have hpriv928 : ptsTo (fb + 928#64) .full
        (leBytes128 (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 0) ++
         leBytes128 (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 16)) ⊢
      PrivateKeyAt (fb + 928#64) .full oldSc.ratchetKey.privateKey := by
    unfold PrivateKeyAt
    rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj,
        ptsTo_pair128_rev_eq (fb + 928#64) oldSc.ratchetKey.privateKey.bytes.toList_length]
    exact Entails.rfl
  have hrk960 : ptsTo (fb + 960#64) .full
        (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 0) ++
         leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 16)) =
      ptsTo (fb + 960#64) .full (keyToBytes32 tr.ratchet.rootKey) :=
    ptsTo_pair128_rev_eq (fb + 960#64) (by simp [keyToBytes32])
  refine reaches_apply_sub hpriv928 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq hrk960) (by sep_frame; exact Entails.rfl) ?_
  have hc1_call := deps.pext.root_key_create_chain_ok (fb + 416#64) (fb + 960#64)
    (smPtr + 0x38#64) (fb + 928#64) .full dqSm .full (keyToBytes32 tr.ratchet.rootKey)
    sm.senderRatchetKey oldSc.ratchetKey.privateKey pa2 sa2
  have h960_nz : (fb + 960#64) ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)] at this
    change fb.toNat + 960 = 0 at this; omega
  have hrk_32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  have h960_32 : (fb + 960#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have h416_al4 : (fb + 416#64).toNat % 4 = 0 := bv64_add_mod4 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h416_72a : (fb + 416#64).toNat + 72 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa2_c1 : 5500000 ≤ pa2 := by omega
  have hsa2_c1 : 896 ≤ sa2 := by omega
  sym_call hc1_call
  have hsimd := simdCsEq_step' hsimd2 hcs
  sym_open_inv as ⟨pa2a, sa2a, hpa2a, hsa2a⟩
  -- Open `CreateChainResultOwn` (`ok (rk1Bs, recvCk)`), step `0x540..0x544 -> 0x728..0x794`!
  change LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval
    CryptoVerification.LibsignalSpqrV1.sha256Compress _ _ _ = _ at hc1 hc2
  rw [hc1]
  sep_rw [(by unfold CreateChainResultOwn; exact Entails.rfl :
      CreateChainResultOwn m.Block (fb + 416#64) .full (.ok (rk1Bs, recvCk)) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, _⟩
  set recvCkBs := keyToBytes32 recvCk.key ++ leBytes32 recvCk.index
  have hrecvCkBs_len : recvCkBs.length = 36 := by simp [recvCkBs, keyToBytes32, leBytes32]
  rw [split_ptsTo32_4_8_16_4 (fb + 420#64) .full hrk1_32,
      chainKeyAt_eq_ptsTo36 (fb + 452#64) .full recvCk]
  sym_open_inv as ⟨_⟩
  rw [split_ptsTo36_16_4_16 (fb + 452#64) .full hrecvCkBs_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  split_seg fb [44, 4]
  -- `0x540..0x544 -> 0x728..0x78c`: copy `rk1Bs` -> `fb+1200`, `recvCk` -> `fb+992` & `fb+1232..1263` & `w28`, save `w24` at `[fb+44]`.
  sym_steps to 0x790
  -- Forget `fb+416..447` (`4+4+8+16 = 32 B`) -> `ptsToUninit (fb+416) 32` for `0x790: stp q0, q0, [x25]`!
  forget_u (fb + 416#64) 4
  forget_u (fb + 420#64) 4
  forget_u (fb + 424#64) 8
  forget_u (fb + 432#64) 16
  merge_seg (fb + 416#64) [4, 4, 8, 16]
  -- `0x790..0x794`: zero `fb+416..447`, call `coins_fill_sym_ok`!
  sym_steps
  refine reaches_apply_sub (Entails.of_eq (word128_zero_to_replicate32 (fb + 416#64)))
    (by sep_frame; exact Entails.rfl) ?_
  have hcoins_call := coins_fill_sym_ok (onExit := onExit) dqTape (fb + 416#64) nextPtr
    (List.replicate 32 0#8) tape deps.coins_pl deps.coins_ctx
  sym_call hcoins_call
  have hsimd := simdCsEq_step' hsimd hcs
  -- Drop consumed tape prefix `ptsTo nextPtr dqTape ...` (affine BI) and simplify `(coinsDraw tape 32).1 = tape.take 32`!
  have hdraw_eq : (coinsDraw tape 32).1 = tape.take 32 := by
    unfold coinsDraw
    have hmin : min tape.length 32 = 32 := Nat.min_eq_right htape32
    simp [hmin]
  rw [hdraw_eq]
  set np1 := nextPtr + BitVec.ofNat 64 (min tape.length 32)
  set tp1 := tape.drop (min tape.length 32)
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl :
        _ ⊢ ptsTo nextPtr dqTape (tape.take (min tape.length 32)) ∗ _)
      (sepConj_elim_right _ _)) ?_
  -- Split `tape.take 32` at byte 0 and byte 31 for `0x798..0x7bc` clamping!
  rw [split_ptsTo32_1_30_1 (fb + 416#64) h32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Forget scratch `fb+1296..1311` written at `0x758` and merge into 32B uninit for `0x7c4: stp q0, q1, [x23]`!
  forget_u (fb + 1296#64) 16
  merge_seg (fb + 1296#64) [16, 16]
  -- `0x798..0x7bc`: clamp bytes 0 and 31!
  sym_steps to 0x7c0
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 by decide, clamp_byte31_exact]
  have hpack_c := pack_clamped_32 (fb + 416#64) h32
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_c
  refine reaches_apply_sub (Entails.of_eq hpack_c) (by sep_frame; exact Entails.rfl) ?_
  set newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
  have hnewPriv32 : newPriv.bytes.toList.length = 32 := newPriv.bytes.toList_length
  -- Forget scratch `fb+1040..1055` (`0x740`) so `fb+1040..1071` is uninit 32 for `0x7c8: derive_public_key_bytes`!
  forget_u (fb + 1040#64) 16
  merge_seg (fb + 1040#64) [16, 16]
  -- `0x7c0..0x7c8`: copy `newPriv` -> `fb+1296..1327`, call `private_key_derive_pub_ok`!
  sym_steps
  have h1424_sub128 := bv64_1424_sub_128 fb
  rw [AtomSep.readSlice_zero_full (hnewPriv32 : (clampScalar ⟨tape.take 32, h32⟩).toList.length = 32), h1424_sub128]
  have hpriv1296 : ptsTo (fb + 1296#64) .full
        (leBytes128 (word128OfBytesLE newPriv.bytes.toList 0) ++
         leBytes128 (word128OfBytesLE newPriv.bytes.toList 16)) =
      ptsTo (fb + 1296#64) .full newPriv.bytes.toList :=
    ptsTo_pair128_rev_eq (fb + 1296#64) hnewPriv32
  refine reaches_apply_sub (Entails.of_eq hpriv1296) (by sep_frame; exact Entails.rfl) ?_
  have hder_call := deps.pext.private_key_derive_pub_ok (fb + 1040#64) (fb + 1296#64) .full
    newPriv.bytes.toList
  sym_call hder_call
  have hsimd := simdCsEq_step' hsimd hcs
  set newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
  -- `0x7cc..0x7d8`: copy `newPriv` from `fb+1296` -> `fb+1072`, call `x25519_static_drop_ok(fb+1296)`!
  sym_steps
  rw [AtomSep.readSlice_zero_full hnewPriv32, h1424_sub128]
  have hdrop_call := deps.pext.x25519_static_drop_ok (fb + 1296#64) newPriv.bytes.toList
  sym_call hdrop_call
  have hsimd := simdCsEq_step' hsimd hcs
  -- Prepare `fb+416..487` (`uninit 72`), `fb+1200` (`rk1Bs`), `fb+1072` (`PrivateKeyAt newPriv`) for `0x7ec: create_chain #2`!
  refine reaches_forget_ptsTo (fb + 416#64) 32 (by sep_frame; exact Entails.rfl) hnewPriv32 ?_
  forget_u (fb + 448#64) 4
  forget_u (fb + 452#64) 16
  forget_u (fb + 468#64) 4
  forget_u (fb + 472#64) 16
  merge_seg (fb + 416#64) [32, 4, 16, 4, 16]
  have hrk1_1200 : (ptsToU32 (fb + 1200#64) .full (word32OfBytesLE rk1Bs 0) ∗
      ptsToU64 (fb + 1204#64) .full (word64OfBytesLE (rk1Bs.drop 4) 0) ∗
      ptsToU128 (fb + 1212#64) .full (word128OfBytesLE (rk1Bs.drop 12) 0) ∗
      ptsToU32 (fb + 1228#64) .full (word32OfBytesLE (rk1Bs.drop 28) 0)) =
      ptsTo (fb + 1200#64) .full rk1Bs := by
    rw [split_ptsTo32_4_8_16_4 (fb + 1200#64) .full hrk1_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpriv1072 : ptsTo (fb + 1072#64) .full
        (leBytes128 (word128OfBytesLE newPriv.bytes.toList 0) ++
         leBytes128 (word128OfBytesLE newPriv.bytes.toList 16)) ⊢
      PrivateKeyAt (fb + 1072#64) .full newPriv := by
    unfold PrivateKeyAt
    rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj,
        ptsTo_pair128_rev_eq (fb + 1072#64) hnewPriv32]
    exact Entails.rfl
  refine reaches_apply_sub (Entails.of_eq hrk1_1200) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpriv1072 (by sep_frame; exact Entails.rfl) ?_
  -- `0x7dc..0x7ec`: `create_chain #2` (`x8 = fb+416, x0 = fb+1200, x1 = smPtr+56, x2 = fb+1072`)!
  sym_steps
  have h1424_sub224 := bv64_1424_sub_224 fb
  rw [h1424_sub224]
  have hc2_call := deps.pext.root_key_create_chain_ok (fb + 416#64) (fb + 1200#64)
    (smPtr + 0x38#64) (fb + 1072#64) .full dqSm .full rk1Bs sm.senderRatchetKey newPriv pa2a sa2a
  have h1200_nz : (fb + 1200#64) ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)] at this
    change fb.toNat + 1200 = 0 at this; omega
  have h1200_32 : (fb + 1200#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa2a_c2 : 5500000 ≤ pa2a := by change synProtocolOps.callPhys ≤ pa2a; omega
  have hsa2a_c2 : 896 ≤ sa2a := by change synProtocolOps.callSlots ≤ sa2a; omega
  sym_call hc2_call
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa3, sa3, hpa3, hsa3⟩
  -- `0x7f0..0x7f8 -> 0x8c0`: check `w8 == 0 ≠ 1`, branch to Stage 3!
  rw [hc2]
  sep_rw [(by unfold CreateChainResultOwn; exact Entails.rfl :
      CreateChainResultOwn m.Block (fb + 416#64) .full (.ok (rk2Bs, sendCk)) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨h416_72, _⟩
  sym_steps
  -- Re-pack `CreateChainResultOwn`, `OptSenderChainAt (some oldSc)`, `ChainKeyAt (fb+992)`, `SignalMessageOwn`, collapse scratch -> Stage 3!
  have hcc_repack : (ptsToU32 (fb + 416#64) .full 0#32 ∗ ptsTo (fb + 420#64) .full rk2Bs ∗
      ChainKeyAt (fb + 452#64) .full sendCk) ⊢
      CreateChainResultOwn m.Block (fb + 416#64) .full (.ok (rk2Bs, sendCk)) := by
    unfold CreateChainResultOwn; dsimp only
    rw [pure_eq_emp ⟨h416_72, hrk2_32⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hsc_repack : (ptsToU32 (fb + 96#64) .full 1#32 ∗
      PublicKeyAt (fb + 100#64) .full oldSc.ratchetKey.publicKey ∗
      ptsToU128 (fb + 132#64) .full (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 0) ∗
      ptsToU128 (fb + 148#64) .full (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 16) ∗
      ChainKeyAt (fb + 164#64) .full oldSc.chainKey) ⊢
      OptSenderChainAt (fb + 96#64) .full (some oldSc) := by
    unfold OptSenderChainAt KeyPairAt PrivateKeyAt
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsTo_split32_2Q (fb + 132#64) .full oldSc.ratchetKey.privateKey.bytes.toList
          oldSc.ratchetKey.privateKey.bytes.toList_length,
        pure_eq_emp h96_104, pure_eq_emp h100_64, pure_eq_emp h132_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, emp_sepConj]; sep_perm
  have hck992_repack : (ptsToU128 (fb + 992#64) .full (word128OfBytesLE recvCkBs 0) ∗
      ptsToU32 (fb + 1008#64) .full (word32OfBytesLE (recvCkBs.drop 16) 0) ∗
      ptsToU128 (fb + 1012#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0)) ⊢
      ChainKeyAt (fb + 992#64) .full recvCk := by
    rw [chainKeyAt_eq_ptsTo36, pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)),
        emp_sepConj, split_ptsTo36_16_4_16 (fb + 992#64) .full hrecvCkBs_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hsm_repack : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
      RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
      ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
      ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
      ptsTo (smPtr + 0x71#64) dqSm smPad7) ⊢
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
    unfold SignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ smPad7)
    rw [pure_eq_emp ⟨hsm120, hsmPad7⟩, emp_sepConj]; sep_perm
  refine reaches_apply_sub hcc_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hsc_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hck992_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hsm_repack (by sep_frame; exact Entails.rfl) ?_
  sep_rw [(by unfold PrivateKeyAt; exact Entails.rfl : PrivateKeyAt (fb + 1072#64) .full newPriv ⊢ _)]
  sym_open_inv as ⟨_⟩
  -- Forget dead slots `fb+200..231`, `fb+960..991`, `fb+1104..1119`, `fb+1200..1231`.
  forget_u (fb + 200#64) 16
  forget_u (fb + 216#64) 16
  merge_seg (fb + 200#64) [16, 16]
  refine reaches_forget_ptsTo (fb + 960#64) 32 (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32]) ?_
  forget_u (fb + 1104#64) 16
  refine reaches_forget_ptsTo (fb + 1200#64) 32 (by sep_frame; exact Entails.rfl) hrk1_32 ?_
  merge_seg (fb + 1104#64) [16, 80, 32]
  merge_seg (fb + 1264#64) [32, 32, 96]
  sym_bind_regs rb3
  have hsimd3' : SimdCsEq rb0 rb3 := by
    dsimp only [SimdCsEq, rb3]; exact hsimd
  have hnewPub_bs : x25519Pubkey (clampScalar ⟨List.take 32 tape, h32⟩).toList = newPub.bytes.toList := rfl
  rw [hnewPub_bs, hx24]
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (stage3_push_chain m abortPre deps rb0 rb3 sretPtr statePtr senderPtr receiverPtr smPtr np1
      dqS dqR dqSm dqTape sd sd1 sdAfter sm smAddrs senderName senderDev32 recipientName
      recipientDev32 tp1 pt physAvail slotsAvail pa3 sa3 tr trPad4 oldSc newPub newPriv rk2Bs
      recvCk sendCk spqrOut salt hsp0
      ⟨hbud_stk.1, hbud_stk.2.1, hbud_stk.2.2.1, hbud_stk.2.2.2.1, hbud_stk.2.2.2.2.1,
       hbud_stk.2.2.2.2.2.1, hbud_stk.2.2.2.2.2.2.1, hbud_stk.2.2.2.2.2.2.2.1,
       hbud_stk.2.2.2.2.2.2.2.2.1⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb3]; exact trunc32_zext64 _) hsimd3'
      hsret48 hsender_nz hsm_nz hsm_al hsm_addrs hsname_le hser_s hser_r hsm_ser_lo hsm_ser_hi
      hsm_pqr_le hsm_ct_max hmsg_mt htrPad4 hrk2_32 hfind_none hlen_le hmaxj hctr0 hrecv_idx0
      hpqr_len hpqr_val hpqr_term hspqr hsalt hmac haes hsd_final
      (by omega) (by omega) (by omega) (by omega))

/-! ## 6. Stage 1 & Top-Level Entry (`0x000 → 0x4f8`): `bug03_try_decrypt_happy_ok` -/

set_option maxHeartbeats 1000000 in
/-- Layout-generic `0-sorry` happy-path whisper contract for Bug 03's mutated
`try_decrypt_with_state<Coins>` (`synthetic-recv-chain-priv-retained`), matching
`DecryptSignalHappy.synTryDecryptHappySpec` for `evalTryDecryptBug03`. -/
theorem bug03_try_decrypt_happy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug03TryDecryptDeps onExit pl ctx m abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (recipientDev : BitVec 8)
    (tape pt : List (BitVec 8)) (rik : IdentityKey) (physAvail slotsAvail : Nat)
    (hsd_tr : senderDev32.truncate 8 = senderDev)
    (hrd_tr : recipientDev32.truncate 8 = recipientDev)
    (heval : evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    AbiCallOk onExit (pl.atomAddr bug03TryDecryptAtom.id) ctx
      (synTryDecryptHappySpec m synProtocolOps sretPtr statePtr senderPtr receiverPtr smPtr
        nextPtr dqS dqR dqSm dqTape sd sdAfter sm smAddrs senderName senderDev32 recipientName
        recipientDev32 tape pt physAvail slotsAvail) := by
  have hcode := deps.code_td
  have v050 := deps.no_veneers 0x50
  have v09c := deps.no_veneers 0x9c
  have v1e0 := deps.no_veneers 0x1e0
  have v1f0 := deps.no_veneers 0x1f0
  have v2b8 := deps.no_veneers 0x2b8
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [synTryDecryptHappySpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsret_nz, hsret_al, hsret48,
    hstate_nz, hstate_al, hsender_nz, hsender_al, hrecv_nz, hrecv_al, hsm_nz, hsm_al,
    hsm_addrs, hloc_lt, hrem_lt, hsname_lt, hser_s, hser_r, hsm_ser_lo, hsm_ser_hi,
    hsm_pqr_le, hsm_ct_max, hdom, hpa, hsa⟩
  obtain ⟨trc⟩ := unpack_bug03_try_trace hsd_tr hrd_tr hdom heval
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, _, _, _, _, hpa_tot, hsa_tot⟩ :=
    bug03_tryDecrypt_budgets m sm.ciphertext.length physAvail slotsAvail hpa hsa
  apply Reaches.assert_pure (φ := tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  have hbud_stk : 1520 ≤ tryDecryptStackNeed m synProtocolOps ∧
      synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      32 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      48 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      480 + max 5120 (max m.mallocStackNeed m.freeStackNeed) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
        tryDecryptStackNeed m synProtocolOps - 1520 ∧
      trApplyStackNeed m ≤ tryDecryptStackNeed m synProtocolOps - 1520 ∧
      80 ≤ tryDecryptStackNeed m synProtocolOps - 1520 :=
    ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩
  have hstk_1520 : 1520 ≤ tryDecryptStackNeed m synProtocolOps := hb1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1520 := hb2
  have hcp_val : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_val : synProtocolOps.callSlots = 896 := rfl
  have hpa_call : 5500000 ≤ physAvail := by omega
  have hsa_call : 896 ≤ slotsAvail := by omega
  have hsname_le : senderName.length ≤ 1048576 :=
    LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams.serviceIdParse_length_le_1048576 hser_s
  have hmsg_mt : (rb0.x5.truncate 32).truncate 8 = messageTypeByte .whisper := by
    rw [← hx5]; bv_omega
  -- Allocate `96 B` callee-saved area, step `0x000..0x01c`, then allocate `1424 B` locals!
  sym_stack_alloc 96
  sym_steps to 0x1c
  sym_stack_alloc 1424
  set fb := rb0.sp - 1520#64
  have hsp96_sub : rb0.sp - 96#64 - 1424#64 = fb := by dsimp only [fb]; bv_omega
  have hsp96_eq : rb0.sp - 96#64 = fb + 1424#64 := by dsimp only [fb]; bv_omega
  have hstk_sub : tryDecryptStackNeed m synProtocolOps - 96 - 1424 =
      tryDecryptStackNeed m synProtocolOps - 1520 := by omega
  rw [hsp96_sub, hsp96_eq, hstk_sub]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hfb_toNat : fb.toNat = rb0.sp.toNat - 1520 := by
    dsimp only [fb]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1520 ≤ rb0.sp.toNat; omega)]; rfl
  have hfb_mod8 : fb.toNat % 8 = 0 := by omega
  have hfb_bnd : fb.toNat + 1520 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  split_seg fb [8, 56, 8, 264, 32, 8, 1, 39, 56, 520, 4, 2, 122, 8, 1, 167, 32, 16, 80]
  -- `0x01c..0x050`: `sub sp, sp, #1424` + save regs + call `session_state_local_ik_ok`!
  sym_steps
  have hloc_call := deps.pext.session_state_local_ik_ok (fb + 416#64) statePtr .full sd
  have h416_al : (fb + 416#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h416_56 : (fb + 416#64).toNat + 56 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  sym_call hloc_call
  have hsimd := simdCsEq_step' (simdCsEq_refl rb0) hcs
  -- Open `LocalIkResultOwn` (`ok trc.localIk`) and copy 32B -> `fb+1296..1327` (`0x54..0x9c`)!
  rw [trc.hloc]
  sep_rw [(by unfold LocalIkResultOwn IdentityKeyAt PublicKeyAt; exact Entails.rfl :
      LocalIkResultOwn m.Block (fb + 416#64) .full (.ok trc.localIk) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨locPad23, _, hlocPad23, _⟩
  have h1424_sub128 : fb + 1424#64 - 128#64 = fb + 1296#64 := by bv_omega
  rw [h1424_sub128]
  split_seg (fb + 1296#64) [7, 8, 8, 8, 1]
  refine reaches_mat_uninit (fb + 1296#64) 7 (by sep_frame; exact Entails.rfl) fun loc7 hloc7 => ?_
  have hloc_bs32 : trc.localIk.publicKey.bytes.toList.length = 32 :=
    trc.localIk.publicKey.bytes.toList_length
  -- `0x54..0x78`: load `localIk`, write bytes `0..3` into `loc7`.
  sym_steps to 0x78
  set locBs := trc.localIk.publicKey.bytes.toList
  simp only [readSlice_word32 (bs := locBs) (off := 0) (by omega),
    readSlice_word32 (bs := locBs) (off := 3) (by omega)]
  have hloc7_w : (AtomSep.Pure.writeSlice loc7 0
      (leBytes32 (word32OfBytesLE locBs 0))).length = 7 := by
    rw [AtomSep.Pure.writeSlice_length (by simp [hloc7]), hloc7]
  -- `0x78..0x9c`: write bytes `3..6` into `loc7` and disjoint `[8, 8, 8, 1]` at `fb+1303..1327`!
  sym_steps to 0x9c
  simp only [readSlice_word64 (bs := locBs) (off := 7) (by omega),
    readSlice16_word64_0 (bs := locBs) (off := 15) (by omega),
    readSlice16_word64_8 (bs := locBs) (off := 15) (by omega),
    readSlice_byte (bs := locBs) (off := 31) (by omega),
    Nat.reduceAdd, trunc8_zext64,
    writeSlice_loc7_eq loc7 (leBytes32 (word32OfBytesLE locBs 0))
      (leBytes32 (word32OfBytesLE locBs 3)) hloc7 rfl rfl]
  have hloc_merge : (ptsTo (fb + 1296#64) .full
        ((leBytes32 (word32OfBytesLE locBs 0)).take 3 ++
          leBytes32 (word32OfBytesLE locBs 3)) ∗
      ptsToU64 (fb + 1303#64) .full (word64OfBytesLE locBs 7) ∗
      ptsToU64 (fb + 1311#64) .full (word64OfBytesLE locBs 15) ∗
      ptsToU64 (fb + 1319#64) .full (word64OfBytesLE locBs 23) ∗
      ptsToU8 (fb + 1327#64) .full (locBs[31]'(by omega))) =
      ptsTo (fb + 1296#64) .full locBs := by
    have h1 := ptsTo_append (addr := fb + 1296#64) (dq := .full)
      (bs1 := (leBytes32 (word32OfBytesLE locBs 0)).take 3 ++
        leBytes32 (word32OfBytesLE locBs 3))
      (bs2 := leBytes64 (word64OfBytesLE locBs 7))
      (by simp [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length])
    have h2 := ptsTo_append (addr := fb + 1296#64) (dq := .full)
      (bs1 := (leBytes32 (word32OfBytesLE locBs 0)).take 3 ++
        leBytes32 (word32OfBytesLE locBs 3) ++
        leBytes64 (word64OfBytesLE locBs 7))
      (bs2 := leBytes64 (word64OfBytesLE locBs 15))
      (by simp [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length])
    have h3 := ptsTo_append (addr := fb + 1296#64) (dq := .full)
      (bs1 := (leBytes32 (word32OfBytesLE locBs 0)).take 3 ++
        leBytes32 (word32OfBytesLE locBs 3) ++
        leBytes64 (word64OfBytesLE locBs 7) ++
        leBytes64 (word64OfBytesLE locBs 15))
      (bs2 := leBytes64 (word64OfBytesLE locBs 23))
      (by simp [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length])
    have h4 := ptsTo_append (addr := fb + 1296#64) (dq := .full)
      (bs1 := (leBytes32 (word32OfBytesLE locBs 0)).take 3 ++
        leBytes32 (word32OfBytesLE locBs 3) ++
        leBytes64 (word64OfBytesLE locBs 7) ++
        leBytes64 (word64OfBytesLE locBs 15) ++
        leBytes64 (word64OfBytesLE locBs 23))
      (bs2 := [locBs[31]'(by omega)])
      (by simp [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length])
    simp only [List.length_append, List.length_take, AtomSep.Pure.leBytes32_length,
      AtomSep.Pure.leBytes64_length, Nat.reduceAdd,
      Nat.min_eq_left (by decide : 3 ≤ 4), BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    change (ptsTo (fb + 1296#64) .full _ ∗ ptsTo (fb + 1303#64) .full _ ∗
      ptsTo (fb + 1311#64) .full _ ∗ ptsTo (fb + 1319#64) .full _ ∗
      ptsTo (fb + 1327#64) .full _) = _
    rw [← sepConj_assoc, ← h1, ← sepConj_assoc, ← h2, ← sepConj_assoc, ← h3, ← h4,
      copy32_local_ik_bytes locBs hloc_bs32]
  refine reaches_apply_sub (Entails.of_eq hloc_merge)
    (by dsimp only [ptsToU8, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- Forget `fb+416..471` (`1 + 32 + 23 = 56 B`) back to `ptsToUninit (fb + 416) 56` for `0x9c`!
  forget_u (fb + 416#64) 1
  refine reaches_forget_ptsTo (fb + 417#64) 32 (by sep_frame; exact Entails.rfl) hloc_bs32 ?_
  refine reaches_forget_ptsTo (fb + 449#64) 23 (by sep_frame; exact Entails.rfl) hlocPad23 ?_
  merge_seg (fb + 416#64) [1, 32, 23]
  have hrem_call := deps.pext.session_state_remote_ik_ok (fb + 416#64) statePtr .full sd
  sym_call hrem_call
  have hsimd := simdCsEq_step' hsimd hcs
  -- Open `RemoteIkResultOwn` (`ok (some trc.remoteIk)`), combine `fb+416..471` into one 56B `ptsTo`!
  have hrem_ne_f : sd.remoteIdentityPublic.isEmpty = false := by
    cases h : sd.remoteIdentityPublic with
    | nil => exact absurd (by simp [h]) trc.hrem_ne
    | cons _ _ => rfl
  simp only [hrem_ne_f, Bool.false_eq_true, ↓reduceIte, trc.hrem, Except.map]
  sep_rw [(by unfold RemoteIkResultOwn IdentityKeyAt PublicKeyAt; exact Entails.rfl :
      RemoteIkResultOwn m.Block (fb + 416#64) .full (.ok (some trc.remoteIk)) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨remPad22, _, hremPad22, _⟩
  set remBs := trc.remoteIk.publicKey.bytes.toList
  have hrem_bs32 : remBs.length = 32 := trc.remoteIk.publicKey.bytes.toList_length
  -- Split `fb+72..335` into disjoint `[4, 2, 1, 8, 8, 8, 1, 232]` for `0x164..0x1dc` remote IK copy!
  split_seg (fb + 72#64) [4, 2, 1, 8, 8, 8, 1, 232]
  -- `0xa0..0x194`: keep `[fb+416]=0`, `[fb+417]=1`, `[fb+418..449]=remBs` separate so both branches evaluate concretely!
  sym_steps to 0x198
  simp only [
    readSlice_word32 (bs := remBs) (off := 0) (by omega),
    readSlice_word16 (bs := remBs) (off := 4) (by omega),
    readSlice16_word64_0 (bs := remBs) (off := 6) (by omega),
    readSlice16_word64_8 (bs := remBs) (off := 6) (by omega),
    readSlice_word64 (bs := remBs) (off := 23) (by omega),
    readSlice_byte (bs := remBs) (off := 22) (by omega),
    readSlice_byte (bs := remBs) (off := 31) (by omega),
    Nat.reduceAdd, trunc8_zext64]
  -- `fb+416..449` is now dead (`remBs` fully loaded into regs/scratch)! Forget & split `[8, 1, 25]` for `0x198..0x1a0`!
  forget_u (fb + 416#64) 1
  forget_u (fb + 417#64) 1
  refine reaches_forget_ptsTo (fb + 418#64) 32 (by sep_frame; exact Entails.rfl) hrem_bs32 ?_
  merge_seg (fb + 416#64) [1, 1, 32]
  split_seg (fb + 416#64) [8, 1, 25]
  -- `0x198..0x1a0`: write byte 8 (`fb+424`) and bytes `0..7` (`fb+416`) directly into uninit!
  sym_steps to 0x1a4
  have hscr9 : (ptsToU64 (fb + 416#64) .full (word64OfBytesLE remBs 6) ∗
      ptsToU8 (fb + 424#64) .full ((word64OfBytesLE remBs 14).truncate 8)) =
      ptsTo (fb + 416#64) .full
        (leBytes64 (word64OfBytesLE remBs 6) ++ [(word64OfBytesLE remBs 14).truncate 8]) := by
    have h := ptsTo_append (addr := fb + 416#64) (dq := .full)
      (bs1 := leBytes64 (word64OfBytesLE remBs 6))
      (bs2 := [(word64OfBytesLE remBs 14).truncate 8]) (by simp [leBytes64])
    rw [show (leBytes64 (word64OfBytesLE remBs 6)).length = 8 from rfl] at h
    simpa [ptsToU64, ptsToU8, BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine reaches_apply_sub (Entails.of_eq hscr9) (by sep_frame; exact Entails.rfl) ?_
  -- `0x1a4..0x1e0`: write all 7 disjoint slices of `remoteIk` to `fb+72..103`!
  sym_steps to 0x1e0
  simp only [h1424_sub128, readSlice_leBytes64_1_7, trunc16_zext64, trunc8_zext64]
  have hrem_merge : (ptsToU32 (fb + 72#64) .full (word32OfBytesLE remBs 0) ∗
      ptsToU16 (fb + 76#64) .full (word16OfBytesLE remBs 4) ∗
      ptsToU8 (fb + 78#64) .full ((word64OfBytesLE remBs 6).truncate 8) ∗
      ptsToU64 (fb + 79#64) .full
        (word64OfBytesLE ((leBytes64 (word64OfBytesLE remBs 6)).drop 1 ++
          [(word64OfBytesLE remBs 14).truncate 8]) 0) ∗
      ptsToU64 (fb + 87#64) .full
        ((((BitVec.zeroExtend 64 (remBs[22]'(by omega))) ++ word64OfBytesLE remBs 14) >>> 8).truncate 64) ∗
      ptsToU64 (fb + 95#64) .full (word64OfBytesLE remBs 23) ∗
      ptsToU8 (fb + 103#64) .full (remBs[31]'(by omega))) =
      ptsTo (fb + 72#64) .full remBs := by
    have hx11 : leBytes64 (word64OfBytesLE ((leBytes64 (word64OfBytesLE remBs 6)).drop 1 ++
        [(word64OfBytesLE remBs 14).truncate 8]) 0) =
        (leBytes64 (word64OfBytesLE remBs 6)).drop 1 ++ [(word64OfBytesLE remBs 14).truncate 8] := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes64])]; simp [leBytes64]
    have h1 := ptsTo_append (addr := fb + 72#64) (dq := .full)
      (bs1 := leBytes32 (word32OfBytesLE remBs 0))
      (bs2 := leBytes16 (word16OfBytesLE remBs 4)) (by simp [leBytes32, leBytes16])
    have h2 := ptsTo_append (addr := fb + 72#64) (dq := .full)
      (bs1 := leBytes32 (word32OfBytesLE remBs 0) ++ leBytes16 (word16OfBytesLE remBs 4))
      (bs2 := [(word64OfBytesLE remBs 6).truncate 8]) (by simp [leBytes32, leBytes16])
    have h3 := ptsTo_append (addr := fb + 72#64) (dq := .full)
      (bs1 := leBytes32 (word32OfBytesLE remBs 0) ++ leBytes16 (word16OfBytesLE remBs 4) ++
        [(word64OfBytesLE remBs 6).truncate 8])
      (bs2 := (leBytes64 (word64OfBytesLE remBs 6)).drop 1 ++ [(word64OfBytesLE remBs 14).truncate 8])
      (by simp [leBytes32, leBytes16, leBytes64])
    have h4 := ptsTo_append (addr := fb + 72#64) (dq := .full)
      (bs1 := leBytes32 (word32OfBytesLE remBs 0) ++ leBytes16 (word16OfBytesLE remBs 4) ++
        [(word64OfBytesLE remBs 6).truncate 8] ++
        ((leBytes64 (word64OfBytesLE remBs 6)).drop 1 ++ [(word64OfBytesLE remBs 14).truncate 8]))
      (bs2 := leBytes64 ((((BitVec.zeroExtend 64 (remBs[22]'(by omega))) ++
        word64OfBytesLE remBs 14) >>> 8).truncate 64))
      (by simp [leBytes32, leBytes16, leBytes64])
    have h5 := ptsTo_append (addr := fb + 72#64) (dq := .full)
      (bs1 := leBytes32 (word32OfBytesLE remBs 0) ++ leBytes16 (word16OfBytesLE remBs 4) ++
        [(word64OfBytesLE remBs 6).truncate 8] ++
        ((leBytes64 (word64OfBytesLE remBs 6)).drop 1 ++ [(word64OfBytesLE remBs 14).truncate 8]) ++
        leBytes64 ((((BitVec.zeroExtend 64 (remBs[22]'(by omega))) ++
          word64OfBytesLE remBs 14) >>> 8).truncate 64))
      (bs2 := leBytes64 (word64OfBytesLE remBs 23))
      (by simp [leBytes32, leBytes16, leBytes64])
    have h6 := ptsTo_append (addr := fb + 72#64) (dq := .full)
      (bs1 := leBytes32 (word32OfBytesLE remBs 0) ++ leBytes16 (word16OfBytesLE remBs 4) ++
        [(word64OfBytesLE remBs 6).truncate 8] ++
        ((leBytes64 (word64OfBytesLE remBs 6)).drop 1 ++ [(word64OfBytesLE remBs 14).truncate 8]) ++
        leBytes64 ((((BitVec.zeroExtend 64 (remBs[22]'(by omega))) ++
          word64OfBytesLE remBs 14) >>> 8).truncate 64) ++
        leBytes64 (word64OfBytesLE remBs 23))
      (bs2 := [remBs[31]'(by omega)])
      (by simp [leBytes32, leBytes16, leBytes64])
    simp only [List.length_append, List.length_drop, AtomSep.Pure.leBytes32_length,
      AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes64_length,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6
    change (ptsTo (fb + 72#64) .full _ ∗ ptsTo (fb + 76#64) .full _ ∗
      ptsTo (fb + 78#64) .full _ ∗ ptsTo (fb + 79#64) .full _ ∗
      ptsTo (fb + 87#64) .full _ ∗ ptsTo (fb + 95#64) .full _ ∗
      ptsTo (fb + 103#64) .full _) = _
    rw [hx11, ← sepConj_assoc, ← h1, ← sepConj_assoc, ← h2, ← sepConj_assoc, ← h3,
      ← sepConj_assoc, ← h4, ← sepConj_assoc, ← h5, ← h6, copy32_remote_ik_bytes _ hrem_bs32]
  refine reaches_apply_sub (Entails.of_eq hrem_merge)
    (by dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  -- Pack `IdentityKeyAt` at `fb+1296` and `fb+72`, call `identity_key_same_account_ok` (`0x1e0`)!
  have hloc_ik : ptsTo (fb + 1296#64) .full trc.localIk.publicKey.bytes.toList ⊢
      IdentityKeyAt (fb + 1296#64) .full trc.localIk := by
    unfold IdentityKeyAt PublicKeyAt
    rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj]; exact Entails.rfl
  have hrem_ik : ptsTo (fb + 72#64) .full remBs ⊢ IdentityKeyAt (fb + 72#64) .full trc.remoteIk := by
    unfold IdentityKeyAt PublicKeyAt
    rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hloc_ik (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hrem_ik (by sep_frame; exact Entails.rfl) ?_
  have hsame_call := deps.pext.identity_key_same_account_ok (fb + 1296#64) receiverPtr
    (fb + 72#64) senderPtr .full dqR .full dqS trc.localIk recipientName recipientDev32
    trc.remoteIk senderName senderDev32
  sym_call hsame_call
  have hsimd := simdCsEq_step' hsimd hcs
  rw [trc.hsame]
  sym_open_inv as ⟨hsame_ret⟩
  -- Forget dead `fb+416..679` -> `ptsToUninit (fb + 416) 264` for `0x1f0: tr_from_session_state`!
  refine reaches_forget_ptsTo (fb + 416#64) 9 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine reaches_forget_ptsTo (fb + 450#64) 22 (by sep_frame; exact Entails.rfl) hremPad22 ?_
  split_seg (fb + 472#64) [208, 8, 8, 4, 1, 291]
  merge_seg (fb + 416#64) [9, 25, 22, 208]
  -- `0x1e4..0x1f0`: `tr_from_session_ok(x8 = fb+416, x0 = statePtr, w1 = 0)`.
  sym_steps
  rw [hsame_ret]
  have htr_call := deps.pext.tr_from_session_ok (fb + 416#64) statePtr sd false physAvail slotsAvail
    (fun _ => trc.hrcs_map)
  have h416_al : (fb + 416#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h416_264 : (fb + 416#64).toNat + 264 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa0_call : 5500000 ≤ physAvail := by omega
  have hsa0_call : 896 ≤ slotsAvail := by omega
  sym_call htr_call
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  set sd1 := synProtocolOps.trSessionAfter sd
  have htr' : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd false = .ok trc.tr := trc.htr
  rw [htr']
  sep_rw [(by unfold TripleRatchetResultOwn; exact Entails.rfl :
      TripleRatchetResultOwn m.Block (fb + 416#64) .full (.ok trc.tr) ⊢ _)]
  dsimp only
  rw [tripleRatchetOwn_eq_proto]
  -- Unpack `rcCap < 2^63` and relocate the remaining 256 bytes of `TripleRatchetOwnProto` `fb+424` -> `fb+80`!
  set rcChs0 := trc.tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  sep_rw [(by unfold TripleRatchetOwnProto RatchetStateOwnProto VecProtoChainOwn; exact Entails.rfl :
      TripleRatchetOwnProto m.Block (fb + 416#64) .full trc.tr rcChs0 ⊢ _)]
  sym_open_inv as ⟨trPad4, rcCap, rcBuf, _, _, htrPad4, _, hrc_le, hrc_c63, hrc_104, hrc_nz, hrc_al, hrc_bnd⟩
  have hrel256 :
      RelocAt (fun p =>
        ptsToU64 p .full rcBuf ∗
        ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 rcChs0.length) ∗
        OptSenderChainAt (p + 16#64) .full trc.tr.ratchet.senderChain ∗
        ptsTo (p + 120#64) .full (keyToBytes32 trc.tr.ratchet.rootKey) ∗
        ptsToU64 (p + 152#64) .full (BitVec.ofNat 64 trc.tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (p + 160#64) .full trc.tr.ratchet.previousCounter ∗
        ptsTo (p + 164#64) .full trPad4 ∗
        RustVecU8Own m.Block (p + 168#64) .full trc.tr.pqrState ∗
        IdentityKeyAt (p + 192#64) .full trc.tr.localIdentityKey ∗
        IdentityKeyAt (p + 224#64) .full trc.tr.remoteIdentityKey) .full 256 := by
    have h1 : RelocAt (fun p => ptsToU64 p .full rcBuf) .full 8 := reloc_ptsTo .full (leBytes64 rcBuf)
    have h2 : RelocAt (fun p => ptsToU64 p .full (BitVec.ofNat 64 rcChs0.length)) .full 8 :=
      reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 rcChs0.length))
    have h3 := reloc_optSenderChain .full trc.tr.ratchet.senderChain
    have h4 : RelocAt (fun p => ptsTo p .full (keyToBytes32 trc.tr.ratchet.rootKey)) .full 32 := by
      have h := reloc_ptsTo .full (keyToBytes32 trc.tr.ratchet.rootKey)
      rwa [show (keyToBytes32 trc.tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] at h
    have h5 : RelocAt (fun p => ptsToU64 p .full (BitVec.ofNat 64 trc.tr.ratchet.maxForwardJumps)) .full 8 :=
      reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 trc.tr.ratchet.maxForwardJumps))
    have h6 : RelocAt (fun p => ptsToU32 p .full trc.tr.ratchet.previousCounter) .full 4 :=
      reloc_ptsTo .full (leBytes32 trc.tr.ratchet.previousCounter)
    have h7 : RelocAt (fun p => ptsTo p .full trPad4) .full 4 := by
      have h := reloc_ptsTo .full trPad4; rwa [htrPad4] at h
    have h8 := reloc_vecU8 m.Block .full trc.tr.pqrState
    have h9 : RelocAt (fun p => IdentityKeyAt p .full trc.tr.localIdentityKey) .full 32 :=
      reloc_publicKey .full trc.tr.localIdentityKey.publicKey
    have h10 : RelocAt (fun p => IdentityKeyAt p .full trc.tr.remoteIdentityKey) .full 32 :=
      reloc_publicKey .full trc.tr.remoteIdentityKey.publicKey
    have hall := reloc_pair (reloc_pair (reloc_pair (reloc_pair h1 h2) (reloc_pair h3 h4))
      (reloc_pair (reloc_pair h5 h6) h7)) (reloc_pair h8 (reloc_pair h9 h10))
    intro src dst hdst
    have h := hall src dst hdst; dsimp only at h
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h
    refine Entails.trans (by dsimp only; sep_perm) (Entails.trans h (sepExists_mono fun raw => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepImp_intro ?_))
    exact Entails.trans (sepImp_mp _ _) (by dsimp only; sep_perm)
  have h80_256 : (fb + 80#64).toNat + 256 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  refine reaches_apply_sub (hrel256 (fb + 424#64) (fb + 80#64) h80_256)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨trTail256, htrTail256⟩
  set raw264 := leBytes64 (BitVec.ofNat 64 rcCap) ++ trTail256
  have hraw264 : raw264.length = 264 := by simp [raw264, htrTail256]
  have hcomb264 : (ptsToU64 (fb + 416#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsTo (fb + 424#64) .full trTail256) = ptsTo (fb + 416#64) .full raw264 := by
    have h := ptsTo_append (addr := fb + 416#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 rcCap)) (bs2 := trTail256) (by simp [htrTail256])
    rw [show (leBytes64 (BitVec.ofNat 64 rcCap)).length = 8 from rfl] at h
    simpa [raw264, ptsToU64, BitVec.add_assoc] using h.symm
  refine reaches_apply_sub (Entails.of_eq hcomb264) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsTo_eq_words264 (fb + 416#64) hraw264]; unfold Words264At
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw0_eq : word64OfBytesLE raw264 0 = BitVec.ofNat 64 rcCap := by
    dsimp only [raw264]
    rw [AtomSep.word64OfBytesLE_append_leBytes64_zero]
  have hrcCap_ne_neg1 : (BitVec.ofNat 64 rcCap == 0xffffffffffffffff#64) = false := by
    rw [Bool.eq_false_iff]; intro h; rw [beq_iff_eq] at h
    have ht := congrArg BitVec.toNat h
    rw [ofNat64_toNat (by omega)] at ht; change rcCap = 2 ^ 64 - 1 at ht; omega
  rw [hw0_eq]
  -- Prepare `fb+72..335` (`[8, 16, ..., 16]`), `fb+1296..1343` (`[16, 16, 16]`), `fb+56..63`, and open `SignalMessageOwn` for `0x1f4..0x2b8`!
  sep_rw [(by unfold IdentityKeyAt PublicKeyAt; exact Entails.rfl :
      IdentityKeyAt (fb + 72#64) .full trc.remoteIk ⊢ _)]
  sep_rw [(by unfold IdentityKeyAt PublicKeyAt; exact Entails.rfl :
      IdentityKeyAt (fb + 1296#64) .full trc.localIk ⊢ _)]
  sym_open_inv as ⟨_, _⟩
  refine reaches_forget_ptsTo (fb + 72#64) 32 (by sep_frame; exact Entails.rfl) hrem_bs32 ?_
  refine reaches_forget_ptsTo (fb + 1296#64) 32 (by sep_frame; exact Entails.rfl) hloc_bs32 ?_
  merge_seg (fb + 72#64) [32, 232]
  split_seg (fb + 72#64) [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16]
  split_seg (fb + 8#64) [40, 8, 4, 4]
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  -- `0x1f4..0x2b8`: copy 264B `TripleRatchetOwnProto` `fb+416` -> `fb+72`, save `sm.counter` at `[fb+56]`, `senderPtr` at `[fb+688]`, `0` at `[fb+700]`!
  sym_steps
  sym_branch hbr_tr_err
  · exfalso; exact ofNat64_add_one_ne_zero hrc_c63 (beq_iff_eq.mp hbr_tr_err)
  sym_steps to 0x2b8
  rw [ptsTo_pair128_eq (fb + 80#64), ptsTo_pair128_eq (fb + 112#64),
      ptsTo_pair128_eq (fb + 144#64), ptsTo_pair128_eq (fb + 176#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Re-pack `TripleRatchetOwnProto` at `fb+72` from `Words264At (fb + 72) raw264`!
  have hpack72 : (ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU128 (fb + 80#64) .full (word128OfBytesLE (raw264.drop 8) 0) ∗
      ptsToU128 (fb + 96#64) .full (word128OfBytesLE (raw264.drop 24) 0) ∗
      ptsToU128 (fb + 112#64) .full (word128OfBytesLE (raw264.drop 40) 0) ∗
      ptsToU128 (fb + 128#64) .full (word128OfBytesLE (raw264.drop 56) 0) ∗
      ptsToU128 (fb + 144#64) .full (word128OfBytesLE (raw264.drop 72) 0) ∗
      ptsToU128 (fb + 160#64) .full (word128OfBytesLE (raw264.drop 88) 0) ∗
      ptsToU128 (fb + 176#64) .full (word128OfBytesLE (raw264.drop 104) 0) ∗
      ptsToU128 (fb + 192#64) .full (word128OfBytesLE (raw264.drop 120) 0) ∗
      ptsToU128 (fb + 208#64) .full (word128OfBytesLE (raw264.drop 136) 0) ∗
      ptsToU128 (fb + 224#64) .full (word128OfBytesLE (raw264.drop 152) 0) ∗
      ptsToU128 (fb + 240#64) .full (word128OfBytesLE (raw264.drop 168) 0) ∗
      ptsToU128 (fb + 256#64) .full (word128OfBytesLE (raw264.drop 184) 0) ∗
      ptsToU128 (fb + 272#64) .full (word128OfBytesLE (raw264.drop 200) 0) ∗
      ptsToU128 (fb + 288#64) .full (word128OfBytesLE (raw264.drop 216) 0) ∗
      ptsToU128 (fb + 304#64) .full (word128OfBytesLE (raw264.drop 232) 0) ∗
      ptsToU128 (fb + 320#64) .full (word128OfBytesLE (raw264.drop 248) 0)) =
      (ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsTo (fb + 80#64) .full trTail256) := by
    have h1 : ptsTo (fb + 72#64) .full raw264 = Words264At (fb + 72#64) raw264 :=
      ptsTo_eq_words264 (fb + 72#64) hraw264
    unfold Words264At at h1; rw [hw0_eq] at h1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    rw [← h1]
    have h2 := ptsTo_append (addr := fb + 72#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 rcCap)) (bs2 := trTail256) (by simp [htrTail256])
    rw [show (leBytes64 (BitVec.ofNat 64 rcCap)).length = 8 from rfl] at h2
    simpa [raw264, ptsToU64, BitVec.add_assoc] using h2
  refine reaches_apply_sub (Entails.of_eq hpack72) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp (ptsTo (fb + 80#64) .full trTail256)
      (ptsToU64 (fb + 80#64) .full rcBuf ∗
        ptsToU64 (fb + 88#64) .full (BitVec.ofNat 64 rcChs0.length) ∗
        OptSenderChainAt (fb + 96#64) .full trc.tr.ratchet.senderChain ∗
        ptsTo (fb + 200#64) .full (keyToBytes32 trc.tr.ratchet.rootKey) ∗
        ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 trc.tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (fb + 240#64) .full trc.tr.ratchet.previousCounter ∗
        ptsTo (fb + 244#64) .full trPad4 ∗
        RustVecU8Own m.Block (fb + 248#64) .full trc.tr.pqrState ∗
        IdentityKeyAt (fb + 272#64) .full trc.tr.localIdentityKey ∗
        IdentityKeyAt (fb + 304#64) .full trc.tr.remoteIdentityKey))
    (by sep_frame; exact Entails.rfl) ?_
  have htr72_rs : (ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (fb + 80#64) .full rcBuf ∗
      ptsToU64 (fb + 88#64) .full (BitVec.ofNat 64 rcChs0.length) ∗
      (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full rcChs0 ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs0.length)) (104 * (rcCap - rcChs0.length)) ∗
        m.Block rcBuf (104 * rcCap)) ∗
      OptSenderChainAt (fb + 96#64) .full trc.tr.ratchet.senderChain ∗
      ptsTo (fb + 200#64) .full (keyToBytes32 trc.tr.ratchet.rootKey) ∗
      ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 trc.tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (fb + 240#64) .full trc.tr.ratchet.previousCounter ∗
      ptsTo (fb + 244#64) .full trPad4) ⊢
      RatchetStateOwn m.Block (fb + 72#64) .full trc.tr.ratchet := by
    rw [ratchetStateOwn_eq_proto]
    unfold RatchetStateOwnProto VecProtoChainOwn
    refine Entails.trans ?_ (sepExists_intro _ trPad4)
    rw [pure_eq_emp ⟨bv64_add_bound hfb_bnd (by decide) (by decide), htrPad4⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rcCap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rcBuf))
    rw [pure_eq_emp ⟨bv64_add_bound hfb_bnd (by decide) (by decide), hrc_le, hrc_c63, hrc_104,
      hrc_nz, hrc_al, hrc_bnd⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_perm
  refine reaches_apply_sub htr72_rs (by sep_frame; exact Entails.rfl) ?_
  -- Forget dead `fb+416..679` (`Words264At`) -> `ptsToUninit (fb + 416) 40 ∗ ptsToUninit (fb + 456) 224` for `0x2b8: find_receiver_chain_key`!
  forget_u (fb + 416#64) 8
  forget_u (fb + 424#64) 16
  forget_u (fb + 440#64) 16
  forget_u (fb + 456#64) 16
  forget_u (fb + 472#64) 16
  forget_u (fb + 488#64) 16
  forget_u (fb + 504#64) 16
  forget_u (fb + 520#64) 16
  forget_u (fb + 536#64) 16
  forget_u (fb + 552#64) 16
  forget_u (fb + 568#64) 16
  forget_u (fb + 584#64) 16
  forget_u (fb + 600#64) 16
  forget_u (fb + 616#64) 16
  forget_u (fb + 632#64) 16
  forget_u (fb + 648#64) 16
  forget_u (fb + 664#64) 16
  merge_seg (fb + 416#64) [8, 16, 16]
  merge_seg (fb + 456#64) [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  -- `0x2b8`: `ratchet_find_recv_ck_ok(x8 = fb+416, x0 = fb+72, x1 = smPtr+56)`.
  have hfind_call := deps.pext.ratchet_find_recv_ck_ok (fb + 416#64) (fb + 72#64)
    (smPtr + 0x38#64) .full dqSm trc.tr.ratchet sm.senderRatchetKey
  have h416_40 : (fb + 416#64).toNat + 40 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  sym_call hfind_call
  have hsimd := simdCsEq_step' hsimd hcs
  -- Open `FindRecvChainKeyResultOwn (some none)` -> `0#32` at `fb+416` + `tail36` at `fb+420..455`!
  rw [trc.hfind_none]; dsimp only [Except.toOption]
  sep_rw [(by unfold FindRecvChainKeyResultOwn; exact Entails.rfl :
      FindRecvChainKeyResultOwn (fb + 416#64) (some none) ⊢ _)]
  dsimp only
  sym_open_inv as ⟨findTail36, _, hfindTail36⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word32 (fb + 420#64) .full (n := 32) hfindTail36]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word64 (fb + 424#64) .full (n := 24) (by simp [hfindTail36])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word32 (fb + 432#64) .full (n := 20) (by simp [hfindTail36])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word32 (fb + 436#64) .full (n := 16) (by simp [hfindTail36])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word128 (fb + 440#64) .full (n := 0) (by simp [hfindTail36]),
      show ((((findTail36.drop 4).drop 8).drop 4).drop 4).drop 16 = [] by simp [hfindTail36],
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd]
  -- Split `fb+701..991` to expose `fb+912..927` (`[x22, #192]`) written at `0x3cc`!
  split_seg (fb + 701#64) [211, 16, 64]
  -- `0x2bc..0x2c4 -> 0x3ac..0x3d0 -> 0x4f8`!
  sym_steps to 0x4f8
  -- Re-pack `TripleRatchetOwnProto (fb+72)` and `SignalMessageOwn`, forget all Stage 1 scratch into `fb+336..1423` (`uninit 1088`), call Stage 2!
  have htr72_pack : (RatchetStateOwn m.Block (fb + 72#64) .full trc.tr.ratchet ∗
      RustVecU8Own m.Block (fb + 248#64) .full trc.tr.pqrState ∗
      IdentityKeyAt (fb + 272#64) .full trc.tr.localIdentityKey ∗
      IdentityKeyAt (fb + 304#64) .full trc.tr.remoteIdentityKey) ⊢
      TripleRatchetOwnProto m.Block (fb + 72#64) .full trc.tr rcChs0 := by
    rw [ratchetStateOwn_eq_proto]
    unfold TripleRatchetOwnProto
    rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hsm_repack : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
      RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
      ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
      ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
      ptsTo (smPtr + 0x71#64) dqSm smPad7) ⊢
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
    unfold SignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ smPad7)
    rw [pure_eq_emp ⟨hsm120, hsmPad7⟩, emp_sepConj]; sep_perm
  have hcs_pack : (ptsTo (fb + 1424#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (fb + 1440#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo (fb + 1456#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (fb + 1472#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (fb + 1488#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (fb + 1504#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      CalleeSavedStack fb rb0 := by
    unfold CalleeSavedStack; sep_perm
  refine reaches_apply_sub htr72_pack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hsm_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hcs_pack (by sep_frame; exact Entails.rfl) ?_
  forget_u fb 8
  merge_seg fb [8, 40]
  forget_u (fb + 368#64) 8
  forget_u (fb + 376#64) 1
  forget_u (fb + 416#64) 4
  forget_u (fb + 420#64) 4
  forget_u (fb + 424#64) 8
  forget_u (fb + 432#64) 4
  forget_u (fb + 436#64) 4
  forget_u (fb + 440#64) 16
  forget_u (fb + 688#64) 8
  forget_u (fb + 700#64) 1
  forget_u (fb + 912#64) 16
  forget_u (fb + 992#64) 4
  forget_u (fb + 996#64) 2
  forget_u (fb + 1120#64) 8
  forget_u (fb + 1128#64) 1
  refine reaches_forget_ptsTo (fb + 1296#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
  forget_u (fb + 1328#64) 16
  merge_seg (fb + 336#64) [32, 8, 1, 39, 4, 4, 8, 4, 4, 16, 224, 8, 8, 4, 1, 211, 16, 64, 4, 2, 122, 8, 1, 167, 32, 16, 80]
  -- Unpack `CliHwStorageInv` into `AesHwStorageInv ∗ SpqrOnceStorageInv` and invoke Stage 2!
  sep_rw [(by unfold CliHwStorageInv; exact Entails.rfl : CliHwStorageInv pl ⊢ _)]
  have hpqr_term : synProtocolOps.spqrRecvTerminates trc.tr.pqrState sm.pqRatchet := trc.hpqr_gr
  sym_bind_regs rb2
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  have hpc_bd : 7 * synProtocolOps.callPhys + synProtocolOps.spqrRecvPhys +
      2 * mallocPhysCost 33 + 5 * mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length ≤
      tryDecryptPhysCost synProtocolOps sm.ciphertext.length := by
    have h := bug03_tryDecrypt_budgets m sm.ciphertext.length
      (tryDecryptPhysCost synProtocolOps sm.ciphertext.length)
      (tryDecryptSlotsCost synProtocolOps sm.ciphertext.length) (Nat.le_refl _) (Nat.le_refl _)
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsc_bd : 7 * synProtocolOps.callSlots + synProtocolOps.spqrRecvSlots +
      2 * mallocSlotsCost 33 + 5 * mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length ≤
      tryDecryptSlotsCost synProtocolOps sm.ciphertext.length := by
    have h := bug03_tryDecrypt_budgets m sm.ciphertext.length
      (tryDecryptPhysCost synProtocolOps sm.ciphertext.length)
      (tryDecryptSlotsCost synProtocolOps sm.ciphertext.length) (Nat.le_refl _) (Nat.le_refl _)
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsimd2' : SimdCsEq rb0 rb2 := by
    dsimp only [SimdCsEq, rb2]; exact hsimd
  have hx24_2 : rb2.x24.truncate 32 = rb0.x5.truncate 32 := by
    dsimp only [rb2]
    rw [trunc32_zext64, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
        BitVec.zero_or, trunc32_zext64]
  refine Reaches.mono_pre ?_
    (stage2_dh_chains m abortPre deps rb0 rb2 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sd1 sdAfter sm smAddrs senderName senderDev32 recipientName
      recipientDev32 tape pt physAvail slotsAvail pa1 sa1 trc.tr trc.oldSc trc.rk1Bs trc.recvCk
      trc.h32 trc.rk2Bs trc.sendCk trc.spqrOut trc.salt ⟨hsp, hsp_ge⟩ hbud_stk
      rfl rfl rfl hx0 rfl hx1 rfl hx24_2 rfl hx4 rfl hsimd2'
      hsret48 hsender_nz hsm_nz hsm_al hsm_addrs hsname_le hser_s hser_r hsm_ser_lo hsm_ser_hi
      hsm_pqr_le hsm_ct_max hmsg_mt trc.hfind_none trc.hsc trc.hlen_le trc.hmaxj trc.hctr0
      trc.htape32 trc.hc1 trc.hrk1_32 trc.hrecv_idx0 trc.hc2 trc.hrk2_32 trc.hpqr_len
      trc.hpqr_val hpqr_term trc.hspqr trc.hsalt trc.hmac trc.haes trc.hsd_eq
      (by omega) (by omega) (by omega) (by omega))
  rw [hx2, hx3]; dsimp only [fb, ptsToU64]; sep_cancel

end BugInjection.Proofs.Computational.SynRatchet.Bug03TryDecrypt
