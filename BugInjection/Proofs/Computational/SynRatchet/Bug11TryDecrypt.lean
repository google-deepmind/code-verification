/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.RatchetProtoHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import GeneratedLean.CliAtoms
import BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
import BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon

/-!
# Mutated `try_decrypt_with_state<Coins>` VDec Contract for `Synthetic/Bug11` (`SynRatchet.Bug11TryDecrypt`)

Proves `bug11_try_decrypt_happy_ok`, establishing `DecryptSignalHappy.synTryDecryptHappySpec`
for Bug 11's mutated `try_decrypt_with_state<Coins>` atom (`synthetic-dh-ratchet-no-send-step`,
where the sending DH half-step is omitted and `self.root_key = new_root_key`) against
`WhisperRefute.evalTryDecryptBug11`. Because Bug 11 leaves the pushed receiver chain's
`senderRatchetKeyPrivate` empty (`[]`), all downstream protocol callees use the unmodified
`CliExtProtocol` contracts directly.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.Bug11TryDecrypt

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
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageKeyGenerator MessageKeys MessageType PrivateKey
  PublicKey RatchetState ReceiverChain SenderChain ShaCompress SignalMessage
  SignalProtocolError TripleRatchet aesCbcDecrypt
)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalSpqrV1 (
  Recv recv recvKeyToSalt? spqrDeps spqrHkdfWith
)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open CryptoVerification.SessionModel (ChainsOk)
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
  VecProtoMessageKeyOwn messageTypeByte resultOkNeg2Word
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step
  reaches_forget_ptsTo reaches_mat_uninit reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  BoxSliceRegsOwn ConsumeMessageKeyResultOwn CreateChainResultOwn FindRecvChainKeyResultOwn
  LocalIkResultOwn MessageKeyGenVal MessageKeyGenValOwn MessageKeysAt RemoteIkResultOwn
  SpqrRecvResultOwn serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  signalMessageVerifyMacSpec_frameX16 signalMessageVerifyMacSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  clearUnackPreKeyMsgSpec_frameX16 clearUnackPreKeyMsgSpec_frameX30
  sessionStateLocalIkSpec_frameX16 sessionStateLocalIkSpec_frameX30
  sessionStateRemoteIkSpec_frameX16 sessionStateRemoteIkSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1 (ratchetConsumeMessageKeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyTrProto chainKeyToPbSpec_frameX16 chainKeyToPbSpec_frameX30 evalMkgGenerateKeys
  mkgGenerateKeysSpec_frameX16 mkgGenerateKeysSpec_frameX30
  ratchetConsumeMessageKeySpec_frameX16 ratchetConsumeMessageKeySpec_frameX30
  ratchetFindRecvChainKeySpec_frameX16 ratchetFindRecvChainKeySpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  spqrRecvSpec_frameX16 spqrRecvSpec_frameX30
  trApplyToSessionStateSpec_frameX16 trApplyToSessionStateSpec_frameX30
  trFromSessionStateSpec_frameX16 trFromSessionStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  protocolAddressFmtSpec protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30
  protocolAddressFmtSym
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  RelocAt ofNat64_toNat pure_eq_emp reloc_optChainKey reloc_pair reloc_ptsTo reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  reloc_optSenderChain reloc_publicKey serializeProtocolAddresses_isSome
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
)
open BugInjection.Proofs.Computational.SynRatchet.MainRecvRunner (synProtocolOpsSet)
open BugInjection.Proofs.Computational.SynRatchet.WhisperRefute (
  evalTryDecryptBug11 synProtocolOps synTryHappyDom
)
open BugInjection.Proofs.Computational.SynRatchet.DecryptSignalHappy (synTryDecryptHappySpec)
open BugInjection.Proofs.Computational.SynRatchet.TryDecryptCommon (
  Bug11TryTrace Words264At bug11_tryDecrypt_budgets chainKeyAt_eq_ptsTo36
  copy32_local_ik_bytes copy32_remote_ik_bytes createChainEval_ok_props
  expose_box_slice_lt expose_mkgSeed_88 findReceiverChainIndex_append_self
  findReceiverChainIndex_none_of_key_none ireloc_protoChainSlice
  pack_pollReadyVec_some_of_aes protoChainSliceOwn_append_one
  ptsTo_eq_words264 ptsTo_split32_2Q ratchetStateOwn_eq_proto reloc_optVecU8
  reloc_tripleRatchetProto rustVecU8Own_empty rustVecU8Own_fresh
  split_ptsTo32_4_8_16_4 split_ptsTo36_16_4_16 split_ptsTo_word128
  split_ptsTo_word32 split_ptsTo_word64 tripleRatchetOwn_eq_proto unpack_bug11_try_trace
  vecProtoMessageKeyOwn_empty
)

/-- Mutated `try_decrypt_with_state<Coins>` code atom for `Synthetic/Bug11`. -/
abbrev bug11TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

/-- Mutated `<String as fmt::Write>` vtable `AtomId` referenced at `0x3f0..0x3f4`. -/
abbrev bug11FmtVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId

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
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  chainKeyToPbSpec_frameX16 chainKeyToPbSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  protocolAddressFmtSpec_frameX16 protocolAddressFmtSpec_frameX30
  consumeMkZeroJumpProtoSpec_frameX16 consumeMkZeroJumpProtoSpec_frameX30
  spqrRecvSpec_frameX16 spqrRecvSpec_frameX30
  mkgGenerateKeysSpec_frameX16 mkgGenerateKeysSpec_frameX30
  signalMessageVerifyMacSpec_frameX16 signalMessageVerifyMacSpec_frameX30
  aes256CbcDecryptSpec_frameX16 aes256CbcDecryptSpec_frameX30
  trApplyToSessionStateSpec_frameX16 trApplyToSessionStateSpec_frameX30
  clearUnackPreKeyMsgSpec_frameX16 clearUnackPreKeyMsgSpec_frameX30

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

/-- Narrow layout-generic callee dependencies for `bug11_try_decrypt_happy_ok`. -/
structure Bug11TryDecryptDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (abortPre : SepProp := emp) : Prop where
  no_veneers : ∀ off, pl.veneerAt bug11TryDecryptAtom.id off = none
  vt_fmt : pl.atomAddr bug11FmtVtId = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id
  code_td : ctx ⊢ CodeAtomLoaded bug11TryDecryptAtom pl
  rt_pl : RuntimePlacement pl
  rt_ctx : ctx ⊢ RuntimeLoadedCtx pl
  m_ctx : ctx ⊢ m.Ctx
  memcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs)
  pext : CliExtProtocol onExit pl ctx m realCrypto.F realPqxdhPrims.K
    (synProtocolOpsSet True False) abortPre
  consume_mk_proto : ∀ sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqAddr rs rcChs theirEk ck
      msgType addrStr ci ch0 pa sa,
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (consumeMkZeroJumpProtoSpec realCrypto.F m.Heap m.Block sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqAddr rs rcChs theirEk ck msgType addrStr ci ch0 pa sa
        synProtocolOps.callStack)
  fmt_ok : ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa synProtocolOps.callPhys synProtocolOps.callSlots
        synProtocolOps.callStack)

private def CalleeSavedStack (fb : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (fb + 1248#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (fb + 1264#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (fb + 1280#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (fb + 1296#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (fb + 1312#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (fb + 1328#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private noncomputable def TryDecryptPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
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
  have := p.isLt
  rw [BitVec.toNat_add, ofNat64_toNat (by omega),
      Nat.mod_eq_of_lt (a := p.toNat + off) (by omega)]
  omega

private theorem bv64_1248_sub_144 (p : BitVec 64) : p + 1248#64 - 144#64 = p + 1104#64 := by bv_omega
private theorem bv64_1248_sub_113 (p : BitVec 64) : p + 1248#64 - 113#64 = p + 1135#64 := by bv_omega
private theorem bv64_1248_sub_208 (p : BitVec 64) : p + 1248#64 - 208#64 = p + 1040#64 := by bv_omega
private theorem bv64_1248_sub_256 (p : BitVec 64) : p + 1248#64 - 256#64 = p + 992#64 := by bv_omega
private theorem bv64_sub1344_add (p : BitVec 64) : (p - 1344#64) + 1344#64 = p := by bv_omega
private theorem bv64_sub96_sub1248 (p : BitVec 64) : p - 96#64 - 1248#64 = p - 1344#64 := by bv_omega
private theorem bv64_sub96_eq (p : BitVec 64) : p - 96#64 = (p - 1344#64) + 1248#64 := by bv_omega
private theorem trunc8_zext64_trunc32 (x : BitVec 64) :
    (BitVec.zeroExtend 64 (x.truncate 32)).truncate 8 = x.truncate 8 := by bv_omega
private theorem trunc32_zext64 (x : BitVec 32) :
    (BitVec.zeroExtend 64 x).truncate 32 = x := by bv_omega
private theorem trunc16_zext64 (x : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 x) = x := by bv_omega
private theorem trunc8_zext64 (x : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = x := by revert x; decide

private theorem fb1344_props {sp0 : BitVec 64} {stk : Nat}
    (h16 : sp0.toNat % 16 = 0) (hle : stk ≤ sp0.toNat) (h1344 : 1344 ≤ stk) :
    (sp0 - 1344#64).toNat + 1344 ≤ 2 ^ 64 ∧ (sp0 - 1344#64).toNat % 16 = 0 ∧
      (sp0 - 1344#64).toNat % 8 = 0 := by
  have hsub : (sp0 - 1344#64).toNat = sp0.toNat - 1344 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1344 ≤ sp0.toNat; omega)]
    rfl
  have hlt := sp0.isLt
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

private theorem ptsToU64_pair_u128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
    ptsToU128 p .full (b ++ a) := by
  dsimp only [ptsToU64, ptsToU128]
  rw [AtomSep.Pure.leBytes128_append b a,
      ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
        (by simp [leBytes64])]
  rfl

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

private theorem split_ptsTo24_Q_u64 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs =
    (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
     ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p .full (n := 8) h,
      split_ptsTo_word64 (p + 16#64) .full (n := 0) (by simp [h]),
      show (bs.drop 16).drop 8 = [] by simp [h], ptsTo_nil, sepConj_emp]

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

private theorem madd_104_bv (n : Nat) (base : BitVec 64) (h : 104 * n < 2 ^ 64) :
    base + BitVec.ofNat 64 n * 104#64 = base + BitVec.ofNat 64 (104 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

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
      (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) := by
  have h1 : ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ⊢
      ⌜(outPtr + BitVec.ofNat 64 pt.length).toNat + (ctLen - pt.length) ≤ Arm64.USER_VA_LIMIT⌝ :=
    ptsToUninit_va_bound (by omega)
  refine Entails.trans (sepConj_mono_right _ (extract_pers h1)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(outPtr + BitVec.ofNat 64 pt.length).toNat + (ctLen - pt.length) ≤ Arm64.USER_VA_LIMIT⌝ ∗
      (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)))
    (pure_sepConj_elim_left fun hu => ?_)
  cases pt with
  | nil =>
    refine pure_sepConj_intro_left ?_ Entails.rfl
    simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero, Arm64.USER_VA_LIMIT] at hu ⊢; omega
  | cons b bs =>
    refine Entails.trans (sepConj_mono_left _ (extract_pers (ptsTo_va_bound (List.cons_ne_nil b bs)))) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜outPtr.toNat + (b :: bs).length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        (ptsTo outPtr .full (b :: bs) ∗ ptsToUninit (outPtr + BitVec.ofNat 64 (b :: bs).length) (ctLen - (b :: bs).length)))
      (pure_sepConj_elim_left fun hp => pure_sepConj_intro_left ?_ Entails.rfl)
    have hadd : (outPtr + BitVec.ofNat 64 (b :: bs).length).toNat = outPtr.toNat + (b :: bs).length := by
      dsimp only [Arm64.USER_VA_LIMIT] at hp hu
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd] at hu; dsimp only [Arm64.USER_VA_LIMIT] at hp hu; omega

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

private theorem writeSlice_loc7_eq (loc7 c0 c3 : List (BitVec 8))
    (h7 : loc7.length = 7) (h0 : c0.length = 4) (h3 : c3.length = 4) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice loc7 0 c0) 3 c3 = c0.take 3 ++ c3 := by
  have hs1 : AtomSep.Pure.writeSlice loc7 0 c0 = c0 ++ loc7.drop 4 := by list_solve
  rw [hs1]
  unfold AtomSep.Pure.writeSlice
  rw [h3, List.take_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by simp [h0, h7]), List.append_nil]

private theorem readSlice_leBytes64_1_7 (w : BitVec 64) (b : BitVec 8) :
    AtomSep.Pure.readSlice (leBytes64 w ++ [b]) 1 8 = (leBytes64 w).drop 1 ++ [b] := by
  list_solve

private theorem pack_remote_ik_segs (p : BitVec 64) (bs : List (BitVec 8)) (hb : bs.length = 32) :
    (ptsToU32 p .full (word32OfBytesLE bs 0) ∗
     ptsToU16 (p + 4#64) .full (word16OfBytesLE bs 4) ∗
     ptsToU8 (p + 6#64) .full ((word64OfBytesLE bs 6).truncate 8) ∗
     ptsToU64 (p + 7#64) .full
       (word64OfBytesLE ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8]) 0) ∗
     ptsToU64 (p + 15#64) .full
       (((BitVec.zeroExtend 64 (bs[22]'(by omega)) ++ word64OfBytesLE bs 14) >>> 8).truncate 64) ∗
     ptsToU64 (p + 23#64) .full (word64OfBytesLE bs 23) ∗
     ptsToU8 (p + 31#64) .full (bs[31]'(by omega))) =
    ptsTo p .full bs := by
  have hx11 : leBytes64 (word64OfBytesLE ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++
      [(word64OfBytesLE bs 14).truncate 8]) 0) =
      (leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8] := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes64])]; simp [leBytes64]
  dsimp only [ptsToU32, ptsToU16, ptsToU8, ptsToU64]
  rw [hx11]
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 (word32OfBytesLE bs 0))
    (bs2 := leBytes16 (word16OfBytesLE bs 4)) (by simp [leBytes32, leBytes16])
  have h2 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 (word32OfBytesLE bs 0) ++ leBytes16 (word16OfBytesLE bs 4))
    (bs2 := [(word64OfBytesLE bs 6).truncate 8]) (by simp [leBytes32, leBytes16])
  have h3 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 (word32OfBytesLE bs 0) ++ leBytes16 (word16OfBytesLE bs 4) ++ [(word64OfBytesLE bs 6).truncate 8])
    (bs2 := (leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8]) (by simp [leBytes64])
  have h4 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 (word32OfBytesLE bs 0) ++ leBytes16 (word16OfBytesLE bs 4) ++
      [(word64OfBytesLE bs 6).truncate 8] ++
      ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8]))
    (bs2 := leBytes64 (((BitVec.zeroExtend 64 (bs[22]'(by omega)) ++ word64OfBytesLE bs 14) >>> 8).truncate 64))
    (by simp [leBytes64])
  have h5 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 (word32OfBytesLE bs 0) ++ leBytes16 (word16OfBytesLE bs 4) ++
      [(word64OfBytesLE bs 6).truncate 8] ++
      ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8]) ++
      leBytes64 (((BitVec.zeroExtend 64 (bs[22]'(by omega)) ++ word64OfBytesLE bs 14) >>> 8).truncate 64))
    (bs2 := leBytes64 (word64OfBytesLE bs 23)) (by simp [leBytes64])
  have h6 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 (word32OfBytesLE bs 0) ++ leBytes16 (word16OfBytesLE bs 4) ++
      [(word64OfBytesLE bs 6).truncate 8] ++
      ((leBytes64 (word64OfBytesLE bs 6)).drop 1 ++ [(word64OfBytesLE bs 14).truncate 8]) ++
      leBytes64 (((BitVec.zeroExtend 64 (bs[22]'(by omega)) ++ word64OfBytesLE bs 14) >>> 8).truncate 64) ++
      leBytes64 (word64OfBytesLE bs 23))
    (bs2 := [bs[31]'(by omega)]) (by simp [leBytes64])
  simp only [List.length_append, List.length_drop, AtomSep.Pure.leBytes32_length,
    AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes64_length, List.length_singleton,
    Nat.reduceAdd] at h1 h2 h3 h4 h5 h6
  rw [← sepConj_assoc, ← h1, ← sepConj_assoc, ← h2, ← sepConj_assoc, ← h3,
      ← sepConj_assoc, ← h4, ← sepConj_assoc, ← h5, ← h6]
  have heq := copy32_remote_ik_bytes bs hb
  simpa only [List.append_assoc] using congrArg (ptsTo p .full) heq

/-! ## 2. Stage 4 (`0x628 → ret`): MAC Verify, AES-CBC Decrypt, `apply_to_session_state`, Return -/

set_option maxHeartbeats 1200000 in
private theorem stage4_mac_aes_apply {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug11TryDecryptDeps onExit pl ctx m abortPre)
    (rb0 rb4 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (_sd sd1 sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape pt : List (BitVec 8)) (physAvail slotsAvail pa4 sa4 : Nat)
    (tr2 : TripleRatchet (List (BitVec 8))) (mks : MessageKeys) (spqrOut : Recv)
    (spqrCap : Nat) (spqrPtr : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (hbud_stk : 1344 ≤ tryDecryptStackNeed m synProtocolOps ∧
      synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
        tryDecryptStackNeed m synProtocolOps - 1344)
    (hsp4 : rb4.sp = rb0.sp - 1344#64) (hx29 : rb4.x29 = (rb0.sp - 1344#64) + 1248#64)
    (hx19 : rb4.x19 = sretPtr) (hx20 : rb4.x20 = (rb0.sp - 1344#64) + 320#64)
    (hx21 : rb4.x21 = statePtr) (hx22 : rb4.x22 = smPtr)
    (hx23 : rb4.x23 = (rb0.sp - 1344#64) + 944#64)
    (hx24 : rb4.x24 = (rb0.sp - 1344#64) + 672#64)
    (hx27 : rb4.x27 = (rb0.sp - 1344#64) + 56#64)
    (hx28 : rb4.x28 = (rb0.sp - 1344#64) + 1104#64)
    (hsimd4 : SimdCsEq rb0 rb4)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsender_nz : senderPtr ≠ 0#64)
    (hsm_addrs : smAddrs = sm.addresses)
    (hser_s : (serviceIdParse uuidTryParse senderName).isSome)
    (hser_r : (serviceIdParse uuidTryParse recipientName).isSome)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_ct_max : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_c63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hmac : sm.verifyMacWithAddresses realCrypto.F
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr2.remoteIdentityKey tr2.localIdentityKey mks.macKey = true)
    (haes : aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
      (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hsd_final :
      { applyTrProto { tr2 with pqrState := spqrOut.state } sd1 with
        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter)
    (hpa4 : 2 * synProtocolOps.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa4)
    (hsa4 : 2 * synProtocolOps.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa4)
    (hpa_fin : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤
      pa4 - synProtocolOps.callPhys - mallocPhysCost sm.ciphertext.length - synProtocolOps.callPhys)
    (hsa_fin : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤
      sa4 - synProtocolOps.callSlots - mallocSlotsCost sm.ciphertext.length - synProtocolOps.callSlots) :
    let fb := rb0.sp - 1344#64
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x628#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1344) ∗
       ptsToU64 fb .full (BitVec.ofNat 64 spqrCap) ∗
       ptsToUninit (fb + 8#64) 8 ∗
       ptsToU64 (fb + 16#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
       ptsToUninit (fb + 24#64) 4 ∗
       ptsToU32 (fb + 28#64) .full (rb0.x5.truncate 32) ∗
       ptsToU64 (fb + 32#64) .full receiverPtr ∗
       ptsToU64 (fb + 40#64) .full spqrPtr ∗
       ptsToU64 (fb + 48#64) .full senderPtr ∗
       TripleRatchetOwn m.Block (fb + 56#64) .full tr2 ∗
       ptsToUninit (fb + 320#64) 784 ∗
       MessageKeysAt (fb + 1104#64) .full mks ∗
       ptsToUninit (fb + 1188#64) 60 ∗
       CalleeSavedStack fb rb0 ∗
       ptsToUninit sretPtr 48 ∗
       SessionStructureOwn m.Block statePtr .full sd1 ∗
       ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
       SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
       CoinsState pl dqTape nextPtr tape ∗
       AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
       (if spqrCap = 0 then emp
        else ptsTo spqrPtr .full spqrOut.state ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length)
            (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap) ∗
       m.Heap pa4 sa4)
      (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
        dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
        recipientName recipientDev32 pt physAvail slotsAvail) := by
  intro fb
  have hcode := deps.code_td
  have v648 := deps.no_veneers 0x648
  have v67c := deps.no_veneers 0x67c
  have v6b0 := deps.no_veneers 0x6b0
  have v4bc := deps.no_veneers 0x4bc
  have v4c8 := deps.no_veneers 0x4c8
  have v4d0 := deps.no_veneers 0x4d0
  have ⟨hfb_bnd, hfb_mod16, hfb_mod8⟩ := fb1344_props hsp0.1 hsp0.2 hbud_stk.1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1344 := hbud_stk.2.1
  have hstk_aes : 4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed 262144)) ≤
      tryDecryptStackNeed m synProtocolOps - 1344 := hbud_stk.2.2.2
  have hrb4_eq : rb4 = { rb4 with
      sp := fb, x29 := fb + 1248#64, x19 := sretPtr, x20 := fb + 320#64,
      x21 := statePtr, x22 := smPtr, x23 := fb + 944#64, x24 := fb + 672#64,
      x27 := fb + 56#64, x28 := fb + 1104#64 } := by
    cases rb4; dsimp only at hsp4 hx29 hx19 hx20 hx21 hx22 hx23 hx24 hx27 hx28
    rw [hsp4, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx27, hx28]
  rw [hrb4_eq] at hsimd4 ⊢
  sep_rw [(by unfold TripleRatchetOwn; exact Entails.rfl :
      TripleRatchetOwn m.Block (fb + 56#64) .full tr2 ⊢ _)]
  sep_rw [(by unfold MessageKeysAt; exact Entails.rfl :
      MessageKeysAt (fb + 1104#64) .full mks ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨htr_264, hmks_84⟩
  split_seg (fb + 320#64) [72, 48, 600, 24, 40]
  -- `0x628..0x648`: `signal_msg_verify_mac_ok`!
  sym_steps
  set serAddrs := serializeProtocolAddresses uuidTryParse
    senderName senderDev32 recipientName recipientDev32
  have hser_some : serAddrs ≠ none := by
    have h : serAddrs.isSome = true :=
      serializeProtocolAddresses_isSome senderDev32 recipientDev32 hser_s hser_r
    intro hnone; simp [hnone] at h
  have hmac_call := deps.pext.signal_msg_verify_mac_ok trivial (fb + 392#64) smPtr
    senderPtr receiverPtr (fb + 288#64) (fb + 256#64) (fb + 1136#64) dqSm .full .full .full
    sm smAddrs (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
    serAddrs tr2.remoteIdentityKey tr2.localIdentityKey mks.macKey pa4 sa4
    (fun _ => ⟨dqS, dqR, senderName, recipientName, senderDev32, recipientDev32, rfl, rfl⟩)
  have h392_al : (fb + 392#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h392_48 : (fb + 392#64).toNat + 48 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have h1136_32 : (fb + 1136#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hser_iff : senderPtr = 0#64 ↔ serAddrs = none :=
    ⟨fun h => absurd h hsender_nz, fun h => absurd h hser_some⟩
  have hpa4_c : 5500000 ≤ pa4 := by change synProtocolOps.callPhys ≤ pa4; omega
  have hsa4_c : 896 ≤ sa4 := by change synProtocolOps.callSlots ≤ sa4; omega
  sym_call hmac_call
  have hsimd := simdCsEq_step' hsimd4 hcs
  sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
  have hmac' : sm.verifyMacWithAddresses CryptoVerification.LibsignalSpqrV1.sha256Compress
      serAddrs tr2.remoteIdentityKey tr2.localIdentityKey mks.macKey = true := hmac
  simp only [hmac', ↓reduceIte]
  sep_rw [(by unfold LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn; exact Entails.rfl :
      LibsignalBinary.Proofs.Protocol.DefsLayout.ResultNeg2AnyErrOwn m.Block 1
        (fun p d b => ptsToU8 p d (if b = true then 1#8 else 0#8)) (fb + 392#64) .full (some true) ⊢ _)]
  dsimp only
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨macTail, _, _, hmacTail⟩
  -- `0x64c..0x65c`: check `-2` tag & `1#8` bool, fall through to `0x660`!
  sym_steps
  -- Expose `sm.ciphertext` via `expose_box_slice_lt` + merge `[smPtr+0x18, smPtr+0x20]` for `0x660: ldp x0, x1`!
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  sep_rw [expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
  have hsm_ct_pair := ptsTo_pair64_eq (smPtr + 0x18#64) dqSm ctPtr (BitVec.ofNat 64 sm.ciphertext.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsm_ct_pair
  refine reaches_apply_sub (Entails.of_eq hsm_ct_pair.symm) (by sep_frame; exact Entails.rfl) ?_
  -- `0x660..0x67c`: setup & call `aes_256_cbc_decrypt`!
  sym_steps
  have h1248_144 := bv64_1248_sub_144 fb
  have h1248_208 := bv64_1248_sub_208 fb
  rw [h1248_144, h1248_208]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have haes_call := deps.pext.aes256_cbc_decrypt_ok (fb + 1040#64) ctPtr (fb + 1104#64) (fb + 1168#64)
    dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa5 sa5
  have h1040_24 : (fb + 1040#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have h1104_32 : (fb + 1104#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have h1168_16 : (fb + 1168#64).toNat + 16 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hck32 : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hmk32 : (keyToBytes32 mks.macKey).length = 32 := by simp [keyToBytes32]
  have hiv16 : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  sym_call haes_call
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  -- Split `[smPtr+0x18]` back and close `SignalMessageOwn`.
  refine reaches_apply_sub (Entails.of_eq hsm_ct_pair) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp
      (ptsToU64 (smPtr + 0x18#64) dqSm ctPtr ∗
       ptsToU64 (smPtr + 0x18#64 + 8#64) dqSm (BitVec.ofNat 64 sm.ciphertext.length) ∗
       ptsTo ctPtr dqSm sm.ciphertext)
      (RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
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
  -- Unpack `AesCbcDecResultOwn` (`some pt`) at `fb+1040` and `RustVecU8Own tr2.pqrState` at `fb+232`.
  sep_rw [(by unfold AesCbcDecResultOwn; rw [haes]; exact Entails.rfl :
      AesCbcDecResultOwn pl m.Block (fb + 1040#64) (keyToBytes32 mks.cipherKey)
        (blockToBytesLE mks.iv) sm.ciphertext ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨outPtr, hout_nz, hpt_lt⟩
  refine reaches_apply_sub (aes_out_va_bound hpt_lt hct63) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hout_bnd⟩
  sep_rw [(by unfold RustVecU8Own; exact Entails.rfl :
      RustVecU8Own m.Block (fb + 232#64) .full tr2.pqrState ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨oldPqrCap, oldPqrPtr, h232_24, holdPqr_le, holdPqr_c63, holdPqr_nz, holdPqr_bnd⟩
  -- `0x680..0x68c`: check `x8 != -1` (`ctLen < 2^63`).
  sym_steps
  sym_branch hbr_aes_err
  · exfalso; exact ofNat64_add_one_ne_zero hct63 (beq_iff_eq.mp hbr_aes_err)
  -- Pack `[fb+1040, fb+1048]` -> u128 for `0x690: ldr q0, [x23, #96]`, split `fb+440..1039` (`600 B`) for `fb+848..871`.
  have h1040_q := ptsToU64_pair_u128 (fb + 1040#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr
  rw [BitVec.add_assoc] at h1040_q
  refine reaches_apply_sub (Entails.of_eq h1040_q) (by sep_frame; exact Entails.rfl) ?_
  split_seg (fb + 440#64) [408, 16, 8, 168]
  -- `0x690..0x6a4`: copy AES header to `fb+848..871`, load `oldPqrCap` into `x1`, branch `cbz x1, #16`.
  sym_steps
  -- Unified continuation at `0x6b4` after optional `oldPqr` dealloc!
  have hcont_6b4 : ∀ (rb6 : MachineRegs),
      rb6.sp = fb → rb6.x29 = fb + 1248#64 → rb6.x19 = sretPtr →
      rb6.x20 = fb + 320#64 → rb6.x21 = statePtr → rb6.x24 = fb + 672#64 →
      SimdCsEq rb0 rb6 →
      Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x6b4#64)
        (ctx ∗ regsOwn rb6 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1344) ∗
         ptsToU64 fb .full (BitVec.ofNat 64 spqrCap) ∗
         ptsToUninit (fb + 8#64) 8 ∗
         ptsToU64 (fb + 16#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
         ptsToUninit (fb + 24#64) 4 ∗
         ptsToU32 (fb + 28#64) .full (rb0.x5.truncate 32) ∗
         ptsToU64 (fb + 32#64) .full receiverPtr ∗
         ptsToU64 (fb + 40#64) .full spqrPtr ∗
         ptsToU64 (fb + 48#64) .full senderPtr ∗
         RatchetStateOwn m.Block (fb + 56#64) .full tr2.ratchet ∗
         ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 oldPqrCap) ∗
         ptsToU64 (fb + 240#64) .full oldPqrPtr ∗
         ptsToU64 (fb + 248#64) .full (BitVec.ofNat 64 tr2.pqrState.length) ∗
         IdentityKeyAt (fb + 256#64) .full tr2.localIdentityKey ∗
         IdentityKeyAt (fb + 288#64) .full tr2.remoteIdentityKey ∗
         ptsToUninit (fb + 320#64) 72 ∗
         ptsToU64 (fb + 392#64) .full resultOkNeg2Word ∗
         ptsToU8 (fb + 400#64) .full 1#8 ∗
         ptsTo (fb + 401#64) .full macTail ∗
         ptsToUninit (fb + 440#64) 408 ∗
         ptsToU128 (fb + 848#64) .full (outPtr ++ BitVec.ofNat 64 sm.ciphertext.length) ∗
         ptsToU64 (fb + 864#64) .full (BitVec.ofNat 64 pt.length) ∗
         ptsToUninit (fb + 872#64) 168 ∗
         ptsToU128 (fb + 1040#64) .full (outPtr ++ BitVec.ofNat 64 sm.ciphertext.length) ∗
         ptsToU64 (fb + 1056#64) .full (BitVec.ofNat 64 pt.length) ∗
         ptsToUninit (fb + 1064#64) 40 ∗
         ptsTo (fb + 1104#64) .full (keyToBytes32 mks.cipherKey) ∗
         ptsTo (fb + 1136#64) .full (keyToBytes32 mks.macKey) ∗
         ptsTo (fb + 1168#64) .full (blockToBytesLE mks.iv) ∗
         ptsToU32 (fb + 1184#64) .full mks.counter ∗
         ptsToUninit (fb + 1188#64) 60 ∗
         CalleeSavedStack fb rb0 ∗
         ptsToUninit sretPtr 48 ∗
         SessionStructureOwn m.Block statePtr .full sd1 ∗
         ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
         ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
         SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
         CoinsState pl dqTape nextPtr tape ∗
         AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
         (if spqrCap = 0 then emp
          else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length)
              (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap) ∗
         m.Block outPtr sm.ciphertext.length ∗ ptsTo outPtr .full pt ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (sm.ciphertext.length - pt.length) ∗
         m.Heap pa6 sa6)
        (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
          dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
          recipientName recipientDev32 pt physAvail slotsAvail) := by
    intro rb6 hsp6 hx29_6 hx19_6 hx20_6 hx21_6 hx24_6 hsimd6
    have hrb6_eq : rb6 = { rb6 with
        sp := fb, x29 := fb + 1248#64, x19 := sretPtr, x20 := fb + 320#64,
        x21 := statePtr, x24 := fb + 672#64 } := by
      cases rb6; dsimp only at hsp6 hx29_6 hx19_6 hx20_6 hx21_6 hx24_6
      rw [hsp6, hx29_6, hx19_6, hx20_6, hx21_6, hx24_6]
    rw [hrb6_eq] at hsimd6 ⊢
    forget_u (fb + 392#64) 8
    forget_u (fb + 400#64) 1
    refine reaches_forget_ptsTo (fb + 401#64) 39 (by sep_frame; exact Entails.rfl) hmacTail ?_
    merge_seg (fb + 392#64) [8, 1, 39, 408]
    split_seg (fb + 392#64) [264, 192]
    split_seg (fb + 320#64) [16, 8, 8, 16, 8, 16]
    split_seg sretPtr [8, 16, 8, 16]
    forget_u (fb + 232#64) 8
    forget_u (fb + 240#64) 8
    merge_seg (fb + 232#64) [8, 8]
    -- `0x6b4..0x6d8 -> 0x498..0x4bc`: install new `pqrState`, copy AES header to `sretPtr+8..31`, setup `memcpy`.
    sym_steps
    have hpqr_pair := ptsTo_pair64_eq (fb + 232#64) .full (BitVec.ofNat 64 spqrCap) spqrPtr
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpqr_pair
    refine reaches_apply_sub (Entails.of_eq hpqr_pair) (by sep_frame; exact Entails.rfl) ?_
    set tr3 : TripleRatchet (List (BitVec 8)) := { tr2 with pqrState := spqrOut.state }
    have hpqr_own : (ptsToU64 (fb + 232#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToU64 (fb + 240#64) .full spqrPtr ∗
        ptsToU64 (fb + 248#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
        (if spqrCap = 0 then emp
         else ptsTo spqrPtr .full spqrOut.state ∗
           ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length)
             (spqrCap - spqrOut.state.length) ∗ m.Block spqrPtr spqrCap)) ⊢
        RustVecU8Own m.Block (fb + 232#64) .full spqrOut.state := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ spqrCap)
      refine Entails.trans ?_ (sepExists_intro _ spqrPtr)
      rw [pure_eq_emp ⟨h232_24, hspqr_le, hspqr_c63, hspqr_nz, hspqr_bnd⟩, emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_perm
    refine reaches_apply_sub hpqr_own (by sep_frame; exact Entails.rfl) ?_
    have htr3_own : (RatchetStateOwn m.Block (fb + 56#64) .full tr3.ratchet ∗
        RustVecU8Own m.Block (fb + 232#64) .full tr3.pqrState ∗
        IdentityKeyAt (fb + 256#64) .full tr3.localIdentityKey ∗
        IdentityKeyAt (fb + 288#64) .full tr3.remoteIdentityKey) ⊢
        TripleRatchetOwnProto m.Block (fb + 56#64) .full tr3
          (tr3.ratchet.receiverChains.map ProtoChainData.ofReceiverChain) := by
      rw [← tripleRatchetOwn_eq_proto]; unfold TripleRatchetOwn
      rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub htr3_own (by sep_frame; exact Entails.rfl) ?_
    have h392_264 : (fb + 392#64).toNat + 264 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    sep_rw [reloc_tripleRatchetProto m.Block .full tr3
      (tr3.ratchet.receiverChains.map ProtoChainData.ofReceiverChain) (fb + 56#64) (fb + 392#64) h392_264]
    sym_open_inv as ⟨trRaw264, htrRaw264⟩
    have hmc_call := deps.memcpy .full trRaw264
    sym_call hmc_call
    have hsimd6 := simdCsEq_step' hsimd6 hcs
    refine reaches_apply_sub
      (sepImp_mp (ptsTo (fb + 392#64) .full trRaw264)
        (TripleRatchetOwnProto m.Block (fb + 392#64) .full tr3
          (tr3.ratchet.receiverChains.map ProtoChainData.ofReceiverChain)))
      (by sep_frame; exact Entails.rfl) ?_
    rw [← tripleRatchetOwn_eq_proto]
    -- `0x4c0..0x4c8`: UNMODIFIED `pext.tr_apply_to_session_ok(fb+392, statePtr)`!
    sym_steps
    have happly_call := deps.pext.tr_apply_to_session_ok (fb + 392#64) statePtr tr3 sd1 pa6 sa6
    have hpa6_c : 5500000 ≤ pa6 := by omega
    have hsa6_c : 896 ≤ sa6 := by omega
    sym_call happly_call
    have hsimd6 := simdCsEq_step' hsimd6 hcs
    sym_open_inv as ⟨pa7, sa7, hpa7, hsa7⟩
    -- `0x4cc..0x4d0`: `session_state_clear_unack_ok(statePtr)`!
    sym_steps
    have hclr_call := deps.pext.session_state_clear_unack_ok statePtr (applyTrProto tr3 sd1) pa7 sa7
    sym_call hclr_call
    have hsimd6 := simdCsEq_step' hsimd6 hcs
    -- `0x4d4..0x4dc -> 0x380`: write `-2` to `sretPtr`, pack `PollReadyVecResultOwn`!
    sym_steps to 0x380
    have hsret_pair : ptsToU128 (sretPtr + 8#64) .full (outPtr ++ BitVec.ofNat 64 sm.ciphertext.length) =
        (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 sm.ciphertext.length) ∗
         ptsToU64 (sretPtr + 16#64) .full outPtr) := by
      have h := (ptsToU64_pair_u128 (sretPtr + 8#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr).symm
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    refine reaches_apply_sub (Entails.of_eq hsret_pair) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_mat_uninit (sretPtr + 32#64) 16 (by sep_frame; exact Entails.rfl) fun srTail hsrTail => ?_
    have hpoll := pack_pollReadyVec_some_of_aes m.Block sretPtr outPtr sm.ciphertext.length pt srTail
      hsret48 hsrTail (by omega) hct63 (by omega) hout_nz (by omega)
    refine reaches_apply_sub hpoll (by sep_frame; exact Entails.rfl) ?_
    forget_u fb 8
    forget_u (fb + 16#64) 8
    forget_u (fb + 28#64) 4
    forget_u (fb + 32#64) 8
    forget_u (fb + 40#64) 8
    forget_u (fb + 48#64) 8
    refine reaches_forget_ptsTo (fb + 56#64) 264 (by sep_frame; exact Entails.rfl) htrRaw264 ?_
    forget_u (fb + 320#64) 16
    forget_u (fb + 336#64) 8
    forget_u (fb + 352#64) 16
    forget_u (fb + 368#64) 8
    forget_u (fb + 848#64) 16
    forget_u (fb + 864#64) 8
    forget_u (fb + 1040#64) 16
    forget_u (fb + 1056#64) 8
    refine reaches_forget_ptsTo (fb + 1104#64) 32 (by sep_frame; exact Entails.rfl) hck32 ?_
    refine reaches_forget_ptsTo (fb + 1136#64) 32 (by sep_frame; exact Entails.rfl) hmk32 ?_
    refine reaches_forget_ptsTo (fb + 1168#64) 16 (by sep_frame; exact Entails.rfl) hiv16 ?_
    forget_u (fb + 1184#64) 4
    merge_seg fb [8, 8, 8, 4, 4, 8, 8, 8, 264, 16, 8, 8, 16, 8, 16, 264, 192, 16, 8, 168, 16, 8, 40, 32, 32, 16, 4, 60]
    sep_rw [(by unfold CalleeSavedStack; exact Entails.rfl : CalleeSavedStack fb rb0 ⊢ _)]
    sym_steps to 0x39c
    refine reaches_forget_ptsTo (fb + 1248#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1264#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1280#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1296#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1312#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_forget_ptsTo (fb + 1328#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    merge_seg fb [1248, 16, 16, 16, 16, 16, 16]
    have hsb_free := stackBelow_free_uninit (sp := rb0.sp)
      (rem := tryDecryptStackNeed m synProtocolOps - 1344) (frame := 1344) (by omega)
    rw [show tryDecryptStackNeed m synProtocolOps - 1344 + 1344 =
        tryDecryptStackNeed m synProtocolOps by omega] at hsb_free
    refine reaches_apply_sub (Entails.of_eq hsb_free) (by sep_frame; exact Entails.rfl) ?_
    sym_steps
    rw [hsd_final]
    have hsp_back : fb + 1344#64 = rb0.sp := bv64_sub1344_add rb0.sp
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
        (sepExists_intro _ pa7)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro _ sa7)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro _ nextPtr)))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro _ tape)))
      have hpa_ok : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤ pa7 := by omega
      have hsa_ok : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤ sa7 := by omega
      have hcli_hw : (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ⊢ CliHwStorageInv pl := by
        unfold CliHwStorageInv; exact Entails.rfl
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      rw [pure_eq_emp ⟨hpa_ok, hsa_ok⟩, emp_sepConj]
      refine Entails.trans (by sep_perm : _ ⊢ (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ hcli_hw) (by sep_perm)
  -- Discharge `0x6a4: cbz x1, #16` (`oldPqrCap = 0` vs `oldPqrCap ≠ 0`).
  sym_branch hcbz_pqr
  · have h0 : oldPqrCap = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_pqr)
      rwa [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    have hite : (if oldPqrCap = 0 then (emp : SepProp)
        else ptsTo oldPqrPtr .full tr2.pqrState ∗
          (ptsToUninit (oldPqrPtr + BitVec.ofNat 64 tr2.pqrState.length) (oldPqrCap - tr2.pqrState.length) ∗
            m.Block oldPqrPtr oldPqrCap)) = emp := by
      simp [h0]
    rw [hite, emp_sepConj]
    sym_bind_regs rb6
    have hsimd6' : SimdCsEq rb0 rb6 := by
      dsimp only [SimdCsEq, rb6]; exact hsimd
    refine Reaches.mono_pre ?_ (hcont_6b4 rb6 rfl rfl rfl rfl rfl rfl hsimd6')
    sep_frame; try exact Entails.rfl
  · have hne : oldPqrCap ≠ 0 := by
      intro h0; subst h0; simp at hcbz_pqr
    have hite : (if oldPqrCap = 0 then (emp : SepProp)
        else ptsTo oldPqrPtr .full tr2.pqrState ∗
          (ptsToUninit (oldPqrPtr + BitVec.ofNat 64 tr2.pqrState.length) (oldPqrCap - tr2.pqrState.length) ∗
            m.Block oldPqrPtr oldPqrCap)) =
        (ptsTo oldPqrPtr .full tr2.pqrState ∗
          (ptsToUninit (oldPqrPtr + BitVec.ofNat 64 tr2.pqrState.length) (oldPqrCap - tr2.pqrState.length) ∗
            m.Block oldPqrPtr oldPqrCap)) := by
      simp [hne]
    rw [hite]
    refine reaches_forget_ptsTo oldPqrPtr tr2.pqrState.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit oldPqrPtr tr2.pqrState.length (oldPqrCap - tr2.pqrState.length)
      (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [Nat.add_sub_of_le holdPqr_le]
    sym_steps
    have hfree_pqr := dealloc_no_refund_in_rt_ctx m oldPqrPtr oldPqrCap pa6 sa6
      deps.rt_pl deps.rt_ctx deps.m_ctx
    sym_call hfree_pqr
    have hsimd := simdCsEq_step' hsimd hcs
    sym_bind_regs rb6
    have hsimd6' : SimdCsEq rb0 rb6 := by
      dsimp only [SimdCsEq, rb6]; exact hsimd
    exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (hcont_6b4 rb6 rfl rfl rfl rfl rfl rfl hsimd6')

/-! ## 3. Stage 3 (`0x3d8 → 0x628`): Format Addr, `consume_message_key`, `spqr::recv`, `generate_keys` -/

private theorem recvChainsMatchKeys_map_ofReceiverChain (rcs : List ReceiverChain) :
    RecvChainsMatchKeys rcs (rcs.map ProtoChainData.ofReceiverChain) := by
  induction rcs with
  | nil => exact .nil
  | cons rc tl ih =>
    exact .cons rfl ih

private theorem consume_zero_jump_eq {F : ShaCompress} {rs rs2 : RatchetState}
    {theirEk : PublicKey} {recvCk : ChainKey} {counter : BitVec 32} {msgType : MessageType}
    {mkg : MessageKeyGenerator} {ci : Nat} {rc : ReceiverChain}
    (hctr0 : counter = 0#32) (hidx0 : recvCk.index = 0#32)
    (hfind : rs.findReceiverChainIndex theirEk = some ci)
    (hget : rs.receiverChains[ci]? = some rc)
    (hcmk : RatchetState.consumeMessageKey F theirEk recvCk counter msgType rs = (.ok mkg, rs2)) :
    mkg = recvCk.messageKeys F ∧
    rs2 = { rs with receiverChains :=
      rs.receiverChains.set ci { rc with chainKey := some (step1 F recvCk) } } := by
  have hnext : recvCk.nextChainKey F = .ok (step1 F recvCk) := by
    unfold ChainKey.nextChainKey step1
    rw [hidx0]; rfl
  have hex_get : ∀ s, (liftM (StateT.get : StateM RatchetState RatchetState) :
      CryptoGames.LibsignalSession.Mut RatchetState RatchetState) s = (.ok s, s) := fun _ => rfl
  have hex_set : ∀ s' s, (liftM (StateT.set s' : StateM RatchetState PUnit) :
      CryptoGames.LibsignalSession.Mut RatchetState PUnit) s = (.ok (), s') := fun _ _ => rfl
  unfold RatchetState.consumeMessageKey at hcmk
  dsimp only at hcmk
  rw [hctr0, hidx0] at hcmk
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.lt_irrefl, ↓reduceIte,
    BitVec.sub_self, Nat.zero_mod, Nat.not_lt_zero, RatchetState.advanceChain,
    CryptoGames.LibsignalSession.liftE, hnext, RatchetState.setReceiverChainKey,
    pure, ExceptT.pure, ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont,
    StateT.pure, StateT.bind, MonadState.get, getThe, MonadStateOf.get,
    set, hex_get, hex_set, hfind, hget] at hcmk
  have hm := congrArg Prod.fst hcmk
  have hs := congrArg Prod.snd hcmk
  dsimp only at hm hs
  injection hm with hm'
  exact ⟨hm'.symm, hs.symm⟩

set_option maxHeartbeats 1600000 in
private theorem stage3_consume_spqr_mkg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug11TryDecryptDeps onExit pl ctx m abortPre)
    (rb0 rb3 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sd1 sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape pt : List (BitVec 8)) (physAvail slotsAvail pa3 sa3 : Nat)
    (tr1 : TripleRatchet (List (BitVec 8))) (recvCk : ChainKey)
    (rs2 : RatchetState) (mkg : MessageKeyGenerator) (spqrOut : Recv) (salt : Salt)
    (ci : Nat) (rc0 : ReceiverChain)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (hbud_stk : 1344 ≤ tryDecryptStackNeed m synProtocolOps ∧
      synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
        tryDecryptStackNeed m synProtocolOps - 1344)
    (hsp3 : rb3.sp = rb0.sp - 1344#64) (hx29 : rb3.x29 = (rb0.sp - 1344#64) + 1248#64)
    (hx19 : rb3.x19 = sretPtr) (hx20 : rb3.x20 = (rb0.sp - 1344#64) + 320#64)
    (hx21 : rb3.x21 = statePtr) (hx22 : rb3.x22 = smPtr)
    (hx23 : rb3.x23 = (rb0.sp - 1344#64) + 944#64)
    (hx24 : rb3.x24 = (rb0.sp - 1344#64) + 672#64)
    (hx25 : rb3.x25 = (rb0.sp - 1344#64) + 392#64)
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
    (hmsg_mt : rb0.x5.truncate 8 = messageTypeByte .whisper)
    (hctr0 : sm.counter = 0#32)
    (hrecv_idx0 : recvCk.index = 0#32)
    (hfind_ci : tr1.ratchet.findReceiverChainIndex sm.senderRatchetKey = some ci)
    (hget_ci : tr1.ratchet.receiverChains[ci]? = some rc0)
    (_hch_rs1 : ChainsOk tr1.ratchet)
    (hmaxj : tr1.ratchet.maxForwardJumps ≤ 25000)
    (hcmk : synProtocolOps.consumeMkEval realCrypto.F sm.senderRatchetKey recvCk sm.counter .whisper
      tr1.ratchet = (.ok mkg, rs2))
    (hmkg_seed : mkg.seed.length < 2 ^ 61)
    (hpqr_len : tr1.pqrState.length ≤ 300000)
    (hpqr_val : synProtocolOps.trPqrValid tr1.pqrState)
    (hpqr_term : synProtocolOps.spqrRecvTerminates tr1.pqrState sm.pqRatchet)
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) tr1.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac :
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      sm.verifyMacWithAddresses realCrypto.F
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr1.remoteIdentityKey tr1.localIdentityKey mks.macKey = true)
    (haes :
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hsd_final :
      { applyTrProto { tr1 with ratchet := rs2, pqrState := spqrOut.state } sd1 with
        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter)
    (hpa3 : 3 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
      mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 3 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
      mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hpa_fin : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤
      pa3 - synProtocolOps.callPhys - synProtocolOps.consumeMkPhys - synProtocolOps.spqrRecvPhys -
      synProtocolOps.callPhys - mallocPhysCost sm.ciphertext.length - synProtocolOps.callPhys)
    (hsa_fin : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤
      sa3 - synProtocolOps.callSlots - synProtocolOps.consumeMkSlots - synProtocolOps.spqrRecvSlots -
      synProtocolOps.callSlots - mallocSlotsCost sm.ciphertext.length - synProtocolOps.callSlots) :
    let fb := rb0.sp - 1344#64
    let recvCkBs := keyToBytes32 recvCk.key ++ leBytes32 recvCk.index
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x3d8#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1344) ∗
       ptsToUninit fb 28 ∗
       ptsToU32 (fb + 28#64) .full (rb0.x5.truncate 32) ∗
       ptsToU64 (fb + 32#64) .full receiverPtr ∗
       ptsToU32 (fb + 40#64) .full sm.counter ∗
       ptsToUninit (fb + 44#64) 4 ∗
       ptsToU64 (fb + 48#64) .full senderPtr ∗
       TripleRatchetOwn m.Block (fb + 56#64) .full tr1 ∗
       ptsToUninit (fb + 320#64) 352 ∗
       ptsToU128 (fb + 672#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0) ∗
       ptsToU128 (fb + 688#64) .full (word128OfBytesLE recvCkBs 0) ∗
       ptsToUninit (fb + 704#64) 544 ∗
       CalleeSavedStack fb rb0 ∗
       ptsToUninit sretPtr 48 ∗
       SessionStructureOwn m.Block statePtr .full sd1 ∗
       ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
       SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
       CoinsState pl dqTape nextPtr tape ∗
       AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
       m.Heap pa3 sa3)
      (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
        dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
        recipientName recipientDev32 pt physAvail slotsAvail) := by
  intro fb recvCkBs
  have hcode := deps.code_td
  have v41c := deps.no_veneers 0x41c
  have v448 := deps.no_veneers 0x448
  have v5a0 := deps.no_veneers 0x5a0
  have v5b8 := deps.no_veneers 0x5b8
  have v624 := deps.no_veneers 0x624
  have ⟨hfb_bnd, hfb_mod16, hfb_mod8⟩ := fb1344_props hsp0.1 hsp0.2 hbud_stk.1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1344 := hbud_stk.2.1
  have hstk_aes : 4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed 262144)) ≤
      tryDecryptStackNeed m synProtocolOps - 1344 := hbud_stk.2.2.2
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  have hsp : synProtocolOps.spqrRecvPhys =
      LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_PHYS := rfl
  have hss : synProtocolOps.spqrRecvSlots =
      LibsignalBinary.Proofs.Spqr.PoolAlloc1a.SPQR_RECV_POOL_SLOTS := rfl
  have hcmkp : synProtocolOps.consumeMkPhys =
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_PHYS := rfl
  have hcmks : synProtocolOps.consumeMkSlots =
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_SLOTS := rfl
  have hrb3_eq : rb3 = { rb3 with
      sp := fb, x29 := fb + 1248#64, x19 := sretPtr, x20 := fb + 320#64,
      x21 := statePtr, x22 := smPtr, x23 := fb + 944#64, x24 := fb + 672#64,
      x25 := fb + 392#64 } := by
    cases rb3; dsimp only at hsp3 hx29 hx19 hx20 hx21 hx22 hx23 hx24 hx25
    rw [hsp3, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25]
  rw [hrb3_eq] at hx28 hsimd3 ⊢
  have h672_32 := ptsTo_pair128_eq (fb + 672#64)
    (word128OfBytesLE (recvCkBs.drop 20) 0) (word128OfBytesLE recvCkBs 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h672_32
  refine reaches_apply_sub (Entails.of_eq h672_32.symm) (by sep_frame; exact Entails.rfl) ?_
  split_seg (fb + 704#64) [16, 4, 16, 12, 32, 32, 128, 8, 8, 8, 24, 24, 24, 16, 8, 40, 144]
  -- `0x3d8..0x41c`: build `ChainKeyAt (fb+704)`, `String (fb+1040)`, `Formatter (fb+944)`, call `ProtocolAddress::fmt`!
  sym_steps
  have h1248_208 := bv64_1248_sub_208 fb
  rw [h1248_208, deps.vt_fmt]
  have hfmt_str_pair := ptsTo_pair64_eq (fb + 1040#64) .full 0#64 1#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfmt_str_pair
  refine reaches_apply_sub (Entails.of_eq hfmt_str_pair) (by sep_frame; exact Entails.rfl) ?_
  have hfmt_call := deps.fmt_ok senderPtr (fb + 944#64) (fb + 1040#64)
    (pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id)
    dqS senderName senderDev32 pa3 sa3
  have hvt_or : pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id =
        pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id :=
    Or.inl rfl
  have h944_al : (fb + 944#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h944_24 : (fb + 944#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have h1040_al : (fb + 1040#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h1040_24 : (fb + 1040#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa3_c : 5500000 ≤ pa3 := by omega
  have hsa3_c : 896 ≤ sa3 := by omega
  sym_call hfmt_call
  have hsimd := simdCsEq_step' hsimd3 hcs
  sym_open_inv as ⟨pa3a, sa3a, fmtBytes, hfmt_ret0, hpa3a, hsa3a⟩
  sep_rw [(by unfold RustVecU8Own; exact Entails.rfl :
      RustVecU8Own m.Block (fb + 1040#64) .full fmtBytes ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨fmtCap, fmtPtr, h1040_24, hfmt_le, hfmt_c63, hfmt_nz, hfmt_bnd⟩
  have hfmt_pair := ptsTo_pair64_eq (fb + 1040#64) .full (BitVec.ofNat 64 fmtCap) fmtPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfmt_pair
  refine reaches_apply_sub (Entails.of_eq hfmt_pair.symm) (by sep_frame; exact Entails.rfl) ?_
  have hck704 : (ptsToU128 (fb + 704#64) .full (word128OfBytesLE recvCkBs 0) ∗
      ptsToU32 (fb + 720#64) .full (rb3.x28.truncate 32) ∗
      ptsToU128 (fb + 724#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0)) ⊢
      ChainKeyAt (fb + 704#64) .full recvCk := by
    rw [hx28, chainKeyAt_eq_ptsTo36,
        pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj,
        split_ptsTo36_16_4_16 (fb + 704#64) .full (by simp [keyToBytes32, leBytes32])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hck704 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [(by unfold TripleRatchetOwn; exact Entails.rfl :
      TripleRatchetOwn m.Block (fb + 56#64) .full tr1 ⊢ _)]
  sym_open_inv as ⟨htr1_264⟩
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  split_seg (fb + 320#64) [72, 88, 192]
  have hfmt_pts : (if fmtCap = 0 then (emp : SepProp)
      else ptsTo fmtPtr .full fmtBytes ∗
        (ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
          m.Block fmtPtr fmtCap)) ⊢
      ptsTo fmtPtr .full fmtBytes ∗
        (if fmtCap = 0 then emp
         else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
           m.Block fmtPtr fmtCap) := by
    by_cases h0 : fmtCap = 0
    · have hnil : fmtBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [h0, ↓reduceIte, hnil, ptsTo_nil, emp_sepConj]; exact Entails.rfl
    · simp only [h0, ↓reduceIte]; exact Entails.rfl
  refine reaches_apply_sub hfmt_pts (by sep_frame; exact Entails.rfl) ?_
  -- `0x420..0x448`: zero-jump `deps.consume_mk_proto` (works with arbitrary mutant `cst8_off38`)!
  sym_branch hbr_fmt
  · exfalso; simp [hfmt_ret0] at hbr_fmt
  sym_steps
  set rcChs1 := tr1.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  set ch0 := ProtoChainData.ofReceiverChain rc0
  have hrc1_match : RecvChainsMatchKeys tr1.ratchet.receiverChains rcChs1 :=
    recvChainsMatchKeys_map_ofReceiverChain tr1.ratchet.receiverChains
  have hrc1_get : rcChs1[ci]? = some ch0 := by
    dsimp only [rcChs1, ch0]; rw [List.getElem?_map, hget_ci]; rfl
  have ⟨hmkg_def, hrs2_def⟩ := consume_zero_jump_eq hctr0 hrecv_idx0 hfind_ci hget_ci hcmk
  sep_rw [Entails.of_eq (ratchetStateOwn_eq_proto m.Block (fb + 56#64) .full tr1.ratchet)]
  have hcmk_call := deps.consume_mk_proto (fb + 392#64) (fb + 56#64) (smPtr + 0x38#64)
    (fb + 704#64) fmtPtr dqSm .full tr1.ratchet rcChs1 sm.senderRatchetKey recvCk
    .whisper fmtBytes ci ch0 pa3a sa3a
  have h392_al : (fb + 392#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h392_58 : (fb + 392#64).toNat + 0x58 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hfmt_va : fmtPtr.toNat + fmtBytes.length ≤ 2 ^ 64 := by omega
  have hfmt_len63 : fmtBytes.length < 2 ^ 63 := by omega
  have hctr_tr : (BitVec.zeroExtend 64 sm.counter).truncate 32 = recvCk.index := by
    rw [trunc32_zext64, hctr0, hrecv_idx0]
  have hsm_ctr_idx : sm.counter = recvCk.index := hctr0.trans hrecv_idx0.symm
  have hmt_tr : (BitVec.zeroExtend 64 (rb0.x5.truncate 32)).truncate 8 = messageTypeByte .whisper := by
    rw [trunc8_zext64_trunc32, hmsg_mt]
  have hmaxj64 : tr1.ratchet.maxForwardJumps < 2 ^ 64 := by omega
  have hidx_ne_all1 : recvCk.index ≠ BitVec.allOnes 32 := by rw [hrecv_idx0]; decide
  have hcmk_p2 : 2 * mallocPhysCost 32 ≤ synProtocolOps.consumeMkPhys := by
    dsimp only [synProtocolOps, LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_PHYS]
    decide
  have hcmk_s2 : 2 * mallocSlotsCost 32 ≤ synProtocolOps.consumeMkSlots := by
    dsimp only [synProtocolOps, LibsignalBinary.Proofs.Cli.LinkBudgets.cliProtocolOps,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet.CONSUME_MK_POOL_SLOTS]
    decide
  have hpa3a_cmk : 2 * mallocPhysCost 32 ≤ pa3a := by omega
  have hsa3a_cmk : 2 * mallocSlotsCost 32 ≤ sa3a := by omega
  sym_call hcmk_call
  have hsimd := simdCsEq_step' hsimd hcs
  set pa3b := pa3a - 2 * mallocPhysCost 32
  set sa3b := sa3a - 2 * mallocSlotsCost 32
  have hpa3b : pa3a - synProtocolOps.consumeMkPhys ≤ pa3b := by omega
  have hsa3b : sa3a - synProtocolOps.consumeMkSlots ≤ sa3b := by omega
  have hrs2_proto_eq : RatchetStateOwnProto m.Block (fb + 56#64) .full tr1.ratchet
        (rcChs1.set ci { ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F recvCk)) }) =
      RatchetStateOwn m.Block (fb + 56#64) .full rs2 := by
    rw [ratchetStateOwn_eq_proto, hrs2_def]
    have hmap_set : rcChs1.set ci { ch0 with chainKey := some (.ofChainKey (step1 realCrypto.F recvCk)) } =
        (tr1.ratchet.receiverChains.set ci { rc0 with chainKey := some (step1 realCrypto.F recvCk) }).map
          ProtoChainData.ofReceiverChain := by
      dsimp only [rcChs1, ch0]
      rw [List.map_set]
      rfl
    rw [hmap_set]; rfl
  sep_rw [Entails.of_eq hrs2_proto_eq]
  have hmkg_res_eq : LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.ConsumeMessageKeyResultOwn
        m.Block (fb + 392#64) .full
        (.ok (LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenVal.seed (recvCk.messageKeys realCrypto.F))) =
      MessageKeyGenValOwn m.Block (fb + 392#64) .full (.seed mkg) := by
    rw [hmkg_def]; rfl
  sep_rw [Entails.of_eq hmkg_res_eq]
  sep_rw [expose_mkgSeed_88 m.Block (fb + 392#64) mkg]
  sym_open_inv as ⟨mkgRaw88, hmkg88_len, hmkg88_w0⟩
  have hmkg_split := split_ptsTo88 (fb + 392#64) hmkg88_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hmkg88_w0] at hmkg_split
  refine reaches_apply_sub (Entails.of_eq hmkg_split) (by sep_frame; exact Entails.rfl) ?_
  split_seg fb [8, 16, 4]
  split_seg (fb + 1104#64) [32, 112]
  -- `0x44c..0x454 -> 0x564..0x590`: save `mkgRaw88` and branch `cbz x28` (`fmtCap`).
  sym_steps
  have h8_pair := ptsTo_pair64_eq (fb + 8#64) .full
    (word64OfBytesLE (mkgRaw88.drop 16) 0) (word64OfBytesLE (mkgRaw88.drop 8) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h8_pair
  refine reaches_apply_sub (Entails.of_eq h8_pair) (by sep_frame; exact Entails.rfl) ?_
  -- Unified continuation at `0x5a4` after optional `fmtPtr` dealloc!
  have hcont_5a4 : ∀ (rb5 : MachineRegs),
      rb5.sp = fb → rb5.x29 = fb + 1248#64 → rb5.x19 = sretPtr →
      rb5.x20 = fb + 320#64 → rb5.x21 = statePtr → rb5.x22 = smPtr →
      rb5.x23 = fb + 944#64 → rb5.x24 = fb + 672#64 → rb5.x25 = fb + 392#64 →
      rb5.x26 = (word32OfBytesLE (mkgRaw88.drop 4) 0).zeroExtend 64 →
      SimdCsEq rb0 rb5 →
      Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x5a4#64)
        (ctx ∗ regsOwn rb5 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1344) ∗
         ptsToUninit fb 8 ∗
         ptsToU64 (fb + 8#64) .full (word64OfBytesLE (mkgRaw88.drop 16) 0) ∗
         ptsToU64 (fb + 16#64) .full (word64OfBytesLE (mkgRaw88.drop 8) 0) ∗
         ptsToUninit (fb + 24#64) 4 ∗
         ptsToU32 (fb + 28#64) .full (rb0.x5.truncate 32) ∗
         ptsToU64 (fb + 32#64) .full receiverPtr ∗
         ptsToU32 (fb + 40#64) .full 1#32 ∗
         ptsToUninit (fb + 44#64) 4 ∗
         ptsToU64 (fb + 48#64) .full senderPtr ∗
         RatchetStateOwn m.Block (fb + 56#64) .full rs2 ∗
         RustVecU8Own m.Block (fb + 232#64) .full tr1.pqrState ∗
         IdentityKeyAt (fb + 256#64) .full tr1.localIdentityKey ∗
         IdentityKeyAt (fb + 288#64) .full tr1.remoteIdentityKey ∗
         ptsToUninit (fb + 320#64) 72 ∗
         ptsToU32 (fb + 392#64) .full 1#32 ∗
         ptsToU32 (fb + 396#64) .full (word32OfBytesLE (mkgRaw88.drop 4) 0) ∗
         ptsTo (fb + 400#64) .full
           (leBytes64 (word64OfBytesLE (mkgRaw88.drop 8) 0) ++
            leBytes64 (word64OfBytesLE (mkgRaw88.drop 16) 0)) ∗
         ptsToU128 (fb + 416#64) .full (word128OfBytesLE (mkgRaw88.drop 24) 0) ∗
         ptsToU128 (fb + 432#64) .full (word128OfBytesLE (mkgRaw88.drop 40) 0) ∗
         ptsToU128 (fb + 448#64) .full (word128OfBytesLE (mkgRaw88.drop 56) 0) ∗
         ptsToU128 (fb + 464#64) .full (word128OfBytesLE (mkgRaw88.drop 72) 0) ∗
         ptsToUninit (fb + 480#64) 192 ∗
         ptsTo (fb + 672#64) .full
           (leBytes128 (word128OfBytesLE (recvCkBs.drop 20) 0) ++
            leBytes128 (word128OfBytesLE recvCkBs 0)) ∗
         ptsToUninit (fb + 704#64) 36 ∗
         ptsToUninit (fb + 740#64) 12 ∗
         ptsTo (fb + 752#64) .full
           (leBytes128 (word128OfBytesLE (mkgRaw88.drop 24) 0) ++
            leBytes128 (word128OfBytesLE (mkgRaw88.drop 40) 0)) ∗
         ptsTo (fb + 784#64) .full
           (leBytes128 (word128OfBytesLE (mkgRaw88.drop 56) 0) ++
            leBytes128 (word128OfBytesLE (mkgRaw88.drop 72) 0)) ∗
         ptsToUninit (fb + 816#64) 128 ∗
         ptsToUninit (fb + 944#64) 24 ∗
         ptsToUninit (fb + 968#64) 24 ∗
         ptsToUninit (fb + 992#64) 24 ∗
         ptsToUninit (fb + 1016#64) 24 ∗
         ptsTo (fb + 1040#64) .full (leBytes64 (BitVec.ofNat 64 fmtCap) ++ leBytes64 fmtPtr) ∗
         ptsToU64 (fb + 1056#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
         ptsToUninit (fb + 1064#64) 40 ∗
         ptsTo (fb + 1104#64) .full
           (leBytes128 (word128OfBytesLE (mkgRaw88.drop 24) 0) ++
            leBytes128 (word128OfBytesLE (mkgRaw88.drop 40) 0)) ∗
         ptsToUninit (fb + 1136#64) 112 ∗
         CalleeSavedStack fb rb0 ∗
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
         CoinsState pl dqTape nextPtr tape ∗
         AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
         (ptsTo (fb + 392#64) .full mkgRaw88 -∗ MessageKeyGenValOwn m.Block (fb + 392#64) .full (.seed mkg)) ∗
         m.Heap pa3b sa3b)
        (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
          dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
          recipientName recipientDev32 pt physAvail slotsAvail) := by
    intro rb5 hsp5 hx29_5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx25_5 hx26_5 hsimd5
    have hrb5_eq : rb5 = { rb5 with
        sp := fb, x29 := fb + 1248#64, x19 := sretPtr, x20 := fb + 320#64,
        x21 := statePtr, x22 := smPtr, x23 := fb + 944#64, x24 := fb + 672#64,
        x25 := fb + 392#64, x26 := (word32OfBytesLE (mkgRaw88.drop 4) 0).zeroExtend 64 } := by
      cases rb5; dsimp only at hsp5 hx29_5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx25_5 hx26_5
      rw [hsp5, hx29_5, hx19_5, hx20_5, hx21_5, hx22_5, hx23_5, hx24_5, hx25_5, hx26_5]
    rw [hrb5_eq] at hsimd5 ⊢
    refine reaches_forget_ptsTo (fb + 1104#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    split_seg (fb + 1136#64) [16, 36, 60]
    merge_seg (fb + 1104#64) [32, 16]
    -- `0x5a4..0x5b8`: `spqr_recv_ok(fb+232, smPtr, fb+1104)`!
    sym_steps
    have h1248_144 := bv64_1248_sub_144 fb
    rw [h1248_144]
    have hspqr_call := deps.pext.spqr_recv_ok trivial (fb + 232#64) smPtr (fb + 1104#64) .full dqSm
      tr1.pqrState sm.pqRatchet pa3b sa3b
    have h1104_al : (fb + 1104#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
    have h1104_30 : (fb + 1104#64).toNat + 0x30 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    have h1104_nz : (fb + 1104#64) ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0
      change fb.toNat + 1344 ≤ 2 ^ 64 at hfb_bnd
      rw [BitVec.toNat_add, ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)] at this
      change fb.toNat + 1104 = 0 at this; omega
    have h232_al : (fb + 232#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
    have h232_24 : (fb + 232#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    have h232_nz : (fb + 232#64) ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0
      change fb.toNat + 1344 ≤ 2 ^ 64 at hfb_bnd
      rw [BitVec.toNat_add, ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)] at this
      change fb.toNat + 232 = 0 at this; omega
    have hsm_24 : smPtr.toNat + 24 ≤ 2 ^ 64 := by omega
    have hspqr_not_panic : !(recv (spqrDeps realCrypto.F realPqxdhPrims.K)
        (spqrHkdfWith realCrypto.F) tr1.pqrState sm.pqRatchet).isPanic := by
      rw [hspqr]; rfl
    have hpa3b_spqr : synProtocolOps.spqrRecvPhys ≤ pa3b := by omega
    have hsa3b_spqr : synProtocolOps.spqrRecvSlots ≤ sa3b := by omega
    sym_call hspqr_call
    have hsimd5 := simdCsEq_step' hsimd5 hcs
    sym_open_inv as ⟨pa4a, sa4a, hpa4a, hsa4a⟩
    have hspqr' : recv (spqrDeps CryptoVerification.LibsignalSpqrV1.sha256Compress
        CryptoGames.MLKEM.mlkem768Incremental)
        (spqrHkdfWith CryptoVerification.LibsignalSpqrV1.sha256Compress)
        tr1.pqrState sm.pqRatchet = .ok spqrOut := hspqr
    rw [hspqr']
    sep_rw [(by unfold SpqrRecvResultOwn; exact Entails.rfl :
        SpqrRecvResultOwn m.Block (fb + 1104#64) .full (.ok spqrOut) ⊢ _)]
    dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_open_inv as ⟨_⟩
    sep_rw [(by unfold RustVecU8Own; exact Entails.rfl :
        RustVecU8Own m.Block (fb + 1104#64) .full spqrOut.state ⊢ _)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
    sym_open_inv as ⟨spqrCap, spqrPtr, _, hspqr_le, hspqr_c63, hspqr_nz, hspqr_bnd⟩
    have h1112_pair := ptsTo_pair64_eq (fb + 1112#64) .full spqrPtr (BitVec.ofNat 64 spqrOut.state.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1112_pair
    refine reaches_apply_sub (Entails.of_eq h1112_pair.symm) (by sep_frame; exact Entails.rfl) ?_
    have h992_24 : (fb + 992#64).toNat + 24 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    sep_rw [reloc_optVecU8 m.Block .full spqrOut.key (fb + 1128#64) (fb + 992#64) h992_24]
    sym_open_inv as ⟨optRaw24, hoptRaw24⟩
    rw [split_ptsTo24_Q_u64 (fb + 1128#64) hoptRaw24]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    split_seg (fb + 992#64) [16, 8]
    sym_steps
    sym_branch hbr_spqr_err
    · exfalso; exact ofNat64_add_one_ne_zero hspqr_c63 (beq_iff_eq.mp hbr_spqr_err)
    sym_steps to 0x5f8
    forget_u (fb + 40#64) 4
    merge_seg (fb + 40#64) [4, 4]
    sym_steps
    have h1248_256 := bv64_1248_sub_256 fb
    rw [h1248_144, h1248_256, show BitVec.truncate 32 1#64 = 1#32 from rfl]
    have hopt_pack : (ptsToU128 (fb + 992#64) .full (word128OfBytesLE optRaw24 0) ∗
        ptsToU64 (fb + 1008#64) .full (word64OfBytesLE (optRaw24.drop 16) 0)) =
        ptsTo (fb + 992#64) .full optRaw24 := by
      rw [split_ptsTo24_Q_u64 (fb + 992#64) hoptRaw24]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (Entails.of_eq hopt_pack) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub
      (sepImp_mp (ptsTo (fb + 992#64) .full optRaw24) (OptVecU8Own m.Block (fb + 992#64) .full spqrOut.key))
      (by sep_frame; exact Entails.rfl) ?_
    have hmkg_pack : (ptsToU32 (fb + 392#64) .full 1#32 ∗
        ptsToU32 (fb + 396#64) .full (word32OfBytesLE (mkgRaw88.drop 4) 0) ∗
        ptsTo (fb + 400#64) .full
          (leBytes64 (word64OfBytesLE (mkgRaw88.drop 8) 0) ++
           leBytes64 (word64OfBytesLE (mkgRaw88.drop 16) 0)) ∗
        ptsToU128 (fb + 416#64) .full (word128OfBytesLE (mkgRaw88.drop 24) 0) ∗
        ptsToU128 (fb + 432#64) .full (word128OfBytesLE (mkgRaw88.drop 40) 0) ∗
        ptsToU128 (fb + 448#64) .full (word128OfBytesLE (mkgRaw88.drop 56) 0) ∗
        ptsToU128 (fb + 464#64) .full (word128OfBytesLE (mkgRaw88.drop 72) 0)) =
        ptsTo (fb + 392#64) .full mkgRaw88 := by
      rw [split_ptsTo88 (fb + 392#64) hmkg88_len, hmkg88_w0]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (Entails.of_eq hmkg_pack) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub
      (sepImp_mp (ptsTo (fb + 392#64) .full mkgRaw88) (MessageKeyGenValOwn m.Block (fb + 392#64) .full (.seed mkg)))
      (by sep_frame; exact Entails.rfl) ?_
    forget_u (fb + 1104#64) 8
    refine reaches_forget_ptsTo (fb + 1112#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    forget_u (fb + 1128#64) 16
    forget_u (fb + 1144#64) 8
    merge_seg (fb + 1104#64) [8, 16, 16, 8, 36]
    -- `0x624`: `mkg_generate_keys_ok(fb+392, fb+992, fb+1104)`!
    have hmkg_call := deps.pext.mkg_generate_keys_ok trivial (fb + 392#64) (fb + 992#64) (fb + 1104#64)
      (.seed mkg) spqrOut.key salt pa4a sa4a
    have h992_al : (fb + 992#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
    have h1104_54 : (fb + 1104#64).toNat + 0x54 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
    have hmkg_k : ∀ mk, MessageKeyGenVal.seed mkg = .keys mk → spqrOut.key = none := fun _ h => nomatch h
    have hmkg_s : ∀ g, MessageKeyGenVal.seed mkg = .seed g → g.seed.length < 2 ^ 61 := by
      intro g h; cases h; exact hmkg_seed
    sym_call hmkg_call
    have hsimd5 := simdCsEq_step' hsimd5 hcs
    sym_open_inv as ⟨pa4b, sa4b, hpa4b, hsa4b⟩
    set tr2 : TripleRatchet (List (BitVec 8)) := { tr1 with ratchet := rs2 }
    have htr_repack : (RatchetStateOwn m.Block (fb + 56#64) .full tr2.ratchet ∗
        RustVecU8Own m.Block (fb + 232#64) .full tr2.pqrState ∗
        IdentityKeyAt (fb + 256#64) .full tr2.localIdentityKey ∗
        IdentityKeyAt (fb + 288#64) .full tr2.remoteIdentityKey) ⊢
        TripleRatchetOwn m.Block (fb + 56#64) .full tr2 := by
      unfold TripleRatchetOwn; rw [pure_eq_emp htr1_264, emp_sepConj]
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
    forget_u (fb + 8#64) 8
    refine reaches_forget_ptsTo (fb + 672#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    refine reaches_forget_ptsTo (fb + 752#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    refine reaches_forget_ptsTo (fb + 784#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    refine reaches_forget_ptsTo (fb + 1040#64) 16 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    forget_u (fb + 1056#64) 8
    merge_seg (fb + 320#64) [72, 88, 192, 32, 36, 12, 32, 32, 128, 24, 24, 24, 24, 16, 8, 40]
    sym_bind_regs rb4
    have hsimd4' : SimdCsEq rb0 rb4 := by
      dsimp only [SimdCsEq, rb4]; exact hsimd5
    refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
      (stage4_mac_aes_apply m abortPre deps rb0 rb4 sretPtr statePtr senderPtr receiverPtr smPtr
        nextPtr dqS dqR dqSm dqTape sd sd1 sdAfter sm smAddrs senderName senderDev32 recipientName
        recipientDev32 tape pt physAvail slotsAvail pa4b sa4b tr2
        (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt) spqrOut spqrCap spqrPtr
        hsp0 hbud_stk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd4'
        hsret48 hsender_nz hsm_addrs hser_s hser_r hsm_ser_lo hsm_ser_hi hsm_ct_max
        hspqr_le hspqr_c63 hspqr_nz hspqr_bnd hmac haes hsd_final
        (by omega) (by omega) (by omega) (by omega))
  -- Discharge `0x590: cbz x28, #20` (`fmtCap = 0` vs `fmtCap ≠ 0`).
  sym_branch hcbz_fmt
  · have h0 : fmtCap = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_fmt)
      rwa [ofNat64_toNat (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    have hite : (if fmtCap = 0 then (emp : SepProp)
        else ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
          m.Block fmtPtr fmtCap) = emp := by
      simp [h0]
    rw [hite, emp_sepConj]
    have hnil : fmtBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil, emp_sepConj]
    sym_bind_regs rb5
    have hsimd5' : SimdCsEq rb0 rb5 := by
      dsimp only [SimdCsEq, rb5]; exact hsimd
    refine Reaches.mono_pre ?_ (hcont_5a4 rb5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd5')
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hnil]; sep_cancel
  · have hne : fmtCap ≠ 0 := by
      intro h0; subst h0; simp at hcbz_fmt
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
    have hfree_fmt := dealloc_no_refund_in_rt_ctx m fmtPtr fmtCap pa3b sa3b
      deps.rt_pl deps.rt_ctx deps.m_ctx
    sym_call hfree_fmt
    have hsimd := simdCsEq_step' hsimd hcs
    sym_bind_regs rb5
    have hsimd5' : SimdCsEq rb0 rb5 := by
      dsimp only [SimdCsEq, rb5]; exact hsimd
    refine Reaches.mono_pre ?_
      (hcont_5a4 rb5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd5')
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel

/-! ## 4. Stage 2 (`0x4e0 → 0x3d8`): Bug 11 Receiver-Only DH Step (No Send Step!) -/

set_option maxHeartbeats 2500000 in
private theorem stage2_dh_recv_only {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug11TryDecryptDeps onExit pl ctx m abortPre)
    (rb0 rb2 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sd1 sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape pt : List (BitVec 8)) (physAvail slotsAvail pa2 sa2 : Nat)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1Bs : List (BitVec 8)) (recvCk : ChainKey)
    (rs2 : RatchetState) (mkg : MessageKeyGenerator) (spqrOut : Recv) (salt : Salt)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (hbud_stk : 1344 ≤ tryDecryptStackNeed m synProtocolOps ∧
      synProtocolOps.callStack ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      32 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      48 + m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      m.mallocStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      m.freeStackNeed ≤ tryDecryptStackNeed m synProtocolOps - 1344 ∧
      4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed synProtocolOps.callStack)) ≤
        tryDecryptStackNeed m synProtocolOps - 1344)
    (hsp2 : rb2.sp = rb0.sp - 1344#64) (hx29 : rb2.x29 = (rb0.sp - 1344#64) + 1248#64)
    (hx19 : rb2.x19 = sretPtr) (hx20 : rb2.x20 = (rb0.sp - 1344#64) + 320#64)
    (hx21 : rb2.x21 = statePtr) (hx22 : rb2.x22 = smPtr)
    (hx23 : rb2.x23 = (rb0.sp - 1344#64) + 944#64)
    (hx24 : rb2.x24 = (rb0.sp - 1344#64) + 672#64)
    (hx25 : rb2.x25 = (rb0.sp - 1344#64) + 392#64)
    (hx27 : rb2.x27 = (rb0.sp - 1344#64) + 56#64)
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
    (hmsg_mt : rb0.x5.truncate 8 = messageTypeByte .whisper)
    (hfind_none : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none)
    (hctr0 : sm.counter = 0#32)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hlen_le : tr.ratchet.receiverChains.length ≤ 4)
    (hmaxj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hc1 : synProtocolOps.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk))
    (hrk1_32 : rk1Bs.length = 32)
    (hch_rs1 :
      let rs1 : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk1Bs
          receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩] }
      ChainsOk rs1)
    (hcmk :
      let rs1 : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk1Bs
          receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩] }
      synProtocolOps.consumeMkEval realCrypto.F sm.senderRatchetKey recvCk sm.counter .whisper rs1 =
        (.ok mkg, rs2))
    (hmkg_seed : mkg.seed.length < 2 ^ 61)
    (hpqr_len : tr.pqrState.length ≤ 300000)
    (hpqr_val : synProtocolOps.trPqrValid tr.pqrState)
    (hpqr_term : synProtocolOps.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac :
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      sm.verifyMacWithAddresses realCrypto.F
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true)
    (haes :
      let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hsd_final :
      { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 with
        pendingPreKey := none, pendingKyberPreKey := none } = sdAfter)
    (hpa2 : 5 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
      2 * mallocPhysCost 33 + mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length ≤ pa2)
    (hsa2 : 5 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
      2 * mallocSlotsCost 33 + mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length ≤ sa2)
    (hpa_fin : physAvail - tryDecryptPhysCost synProtocolOps sm.ciphertext.length ≤
      pa2 - synProtocolOps.callPhys - 2 * mallocPhysCost 33 - mallocPhysCost 32 -
      synProtocolOps.callPhys - synProtocolOps.callPhys - synProtocolOps.consumeMkPhys -
      synProtocolOps.spqrRecvPhys - synProtocolOps.callPhys - mallocPhysCost sm.ciphertext.length -
      synProtocolOps.callPhys)
    (hsa_fin : slotsAvail - tryDecryptSlotsCost synProtocolOps sm.ciphertext.length ≤
      sa2 - synProtocolOps.callSlots - 2 * mallocSlotsCost 33 - mallocSlotsCost 32 -
      synProtocolOps.callSlots - synProtocolOps.callSlots - synProtocolOps.consumeMkSlots -
      synProtocolOps.spqrRecvSlots - synProtocolOps.callSlots - mallocSlotsCost sm.ciphertext.length -
      synProtocolOps.callSlots) :
    let fb := rb0.sp - 1344#64
    Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x4e0#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1344) ∗
       ptsToUninit fb 28 ∗
       ptsToU32 (fb + 28#64) .full (rb0.x5.truncate 32) ∗
       ptsToU64 (fb + 32#64) .full receiverPtr ∗
       ptsToU32 (fb + 40#64) .full sm.counter ∗
       ptsToUninit (fb + 44#64) 4 ∗
       ptsToU64 (fb + 48#64) .full senderPtr ∗
       TripleRatchetOwn m.Block (fb + 56#64) .full tr ∗
       ptsToUninit (fb + 320#64) 928 ∗
       CalleeSavedStack fb rb0 ∗
       ptsToUninit sretPtr 48 ∗
       SessionStructureOwn m.Block statePtr .full sd1 ∗
       ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
       ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
       SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
       CoinsState pl dqTape nextPtr tape ∗
       AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
       m.Heap pa2 sa2)
      (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
        dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
        recipientName recipientDev32 pt physAvail slotsAvail) := by
  intro fb
  have hcode := deps.code_td
  have v520 := deps.no_veneers 0x520
  have v748 := deps.no_veneers 0x748
  have v7ec := deps.no_veneers 0x7ec
  have v7fc := deps.no_veneers 0x7fc
  have v810 := deps.no_veneers 0x810
  have v8ec := deps.no_veneers 0x8ec
  have v904 := deps.no_veneers 0x904
  have v960 := deps.no_veneers 0x960
  have ⟨hfb_bnd, hfb_mod16, hfb_mod8⟩ := fb1344_props hsp0.1 hsp0.2 hbud_stk.1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1344 := hbud_stk.2.1
  have hstk_aes : 4016 + max 256 (max m.mallocStackNeed (max m.freeStackNeed 262144)) ≤
      tryDecryptStackNeed m synProtocolOps - 1344 := hbud_stk.2.2.2.2.2.2
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  have hrb2_eq : rb2 = { rb2 with
      sp := fb, x29 := fb + 1248#64, x19 := sretPtr, x20 := fb + 320#64,
      x21 := statePtr, x22 := smPtr, x23 := fb + 944#64, x24 := fb + 672#64,
      x25 := fb + 392#64, x27 := fb + 56#64 } := by
    cases rb2; dsimp only at hsp2 hx29 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27
    rw [hsp2, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx27]
  rw [hrb2_eq] at hsimd2 ⊢
  sep_rw [(by unfold TripleRatchetOwn RatchetStateOwn; exact Entails.rfl :
      TripleRatchetOwn m.Block (fb + 56#64) .full tr ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨trPad4, htr_264, hrs_176, htrPad4⟩
  rw [hsc]
  sep_rw [(by unfold OptSenderChainAt KeyPairAt PrivateKeyAt; exact Entails.rfl :
      OptSenderChainAt (fb + 80#64) .full (some oldSc) ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨h80_104, h84_64, h116_32⟩
  rw [ptsTo_split32_2Q (fb + 116#64) .full oldSc.ratchetKey.privateKey.bytes.toList
        oldSc.ratchetKey.privateKey.bytes.toList_length,
      ptsTo_split32_2Q (fb + 184#64) .full (keyToBytes32 tr.ratchet.rootKey) (by simp [keyToBytes32])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  split_seg (fb + 320#64) [72, 72, 288, 16, 4, 16, 28, 16, 112, 32, 64, 32, 16, 32, 80, 16, 32]
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  -- `0x4e0..0x520`: copy `oldSc.privateKey` -> `fb+1040`, `rootKey` -> `fb+944`, zero `fb+184..215`, call `create_chain`!
  sym_steps
  have h1248_208 := bv64_1248_sub_208 fb
  rw [h1248_208]
  have hpriv_1040 : ptsTo (fb + 1040#64) .full
        (leBytes128 (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 0) ++
         leBytes128 (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 16)) ⊢
      PrivateKeyAt (fb + 1040#64) .full oldSc.ratchetKey.privateKey := by
    unfold PrivateKeyAt
    rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj,
        ptsTo_pair128_eq, ← ptsTo_split32_2Q (fb + 1040#64) .full
          oldSc.ratchetKey.privateKey.bytes.toList oldSc.ratchetKey.privateKey.bytes.toList_length]
    exact Entails.rfl
  have hrk_944 : ptsTo (fb + 944#64) .full
        (leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 0) ++
         leBytes128 (word128OfBytesLE (keyToBytes32 tr.ratchet.rootKey) 16)) =
      ptsTo (fb + 944#64) .full (keyToBytes32 tr.ratchet.rootKey) := by
    rw [ptsTo_pair128_eq, ← ptsTo_split32_2Q (fb + 944#64) .full (keyToBytes32 tr.ratchet.rootKey) (by simp [keyToBytes32])]
  refine reaches_apply_sub hpriv_1040 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq hrk_944) (by sep_frame; exact Entails.rfl) ?_
  have hc1_call := deps.pext.root_key_create_chain_ok (fb + 392#64) (fb + 944#64)
    (smPtr + 0x38#64) (fb + 1040#64) .full dqSm .full (keyToBytes32 tr.ratchet.rootKey)
    sm.senderRatchetKey oldSc.ratchetKey.privateKey pa2 sa2
  have h392_al : (fb + 392#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h392_72 : (fb + 392#64).toNat + 72 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have h944_nz : (fb + 944#64) ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    change fb.toNat + 1344 ≤ 2 ^ 64 at hfb_bnd
    rw [BitVec.toNat_add, ofNat64_toNat (by decide), Nat.mod_eq_of_lt (by omega)] at this
    change fb.toNat + 944 = 0 at this; omega
  have h944_32 : (fb + 944#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hrk_32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  have hpa2_c : 5500000 ≤ pa2 := by omega
  have hsa2_c : 896 ≤ sa2 := by omega
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1344 := hbud_stk.2.1
  sym_call hc1_call
  have hsimd := simdCsEq_step' hsimd2 hcs
  sym_open_inv as ⟨pa2a, sa2a, hpa2a, hsa2a⟩
  change LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval
    CryptoVerification.LibsignalSpqrV1.sha256Compress _ _ _ = _ at hc1
  rw [hc1]
  sep_rw [(by unfold CreateChainResultOwn; exact Entails.rfl :
      CreateChainResultOwn m.Block (fb + 392#64) .full (.ok (rk1Bs, recvCk)) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, _⟩
  set recvCkBs := keyToBytes32 recvCk.key ++ leBytes32 recvCk.index
  have hrecvCkBs_len : recvCkBs.length = 36 := by simp [recvCkBs, keyToBytes32, leBytes32]
  rw [split_ptsTo32_4_8_16_4 (fb + 396#64) .full hrk1_32,
      chainKeyAt_eq_ptsTo36 (fb + 428#64) .full recvCk]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_⟩
  rw [split_ptsTo36_16_4_16 (fb + 428#64) .full hrecvCkBs_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  forget_u (fb + 184#64) 16
  forget_u (fb + 200#64) 16
  merge_seg (fb + 184#64) [16, 16]
  split_seg (fb + 184#64) [4, 8, 16, 4]
  split_seg fb [16, 8, 4]
  -- `0x524..0x528 -> 0x6f4..0x748`: store `rk1Bs` into `fb+184..215`, `recvCk` into `fb+752..787`, call `PublicKey::serialize`!
  sym_steps
  have hpk_ser_call := deps.pext.public_key_serialize_ok (smPtr + 0x38#64) dqSm
    sm.senderRatchetKey pa2a sa2a
  sym_call hpk_ser_call
  have hsimd := simdCsEq_step' hsimd hcs
  sep_rw [(by unfold BoxSliceRegsOwn; exact Entails.rfl :
      BoxSliceRegsOwn m.Block rb_ret.x0 rb_ret.x1 sm.senderRatchetKey.serialize ⊢ _)]
  sym_open_inv as ⟨_, hpkTmp_nz, hpkTmp_bnd, hpkLen_eq⟩
  have hpk33 : sm.senderRatchetKey.serialize.length = 33 := by
    simp [PublicKey.serialize, sm.senderRatchetKey.bytes.toList_length]
  rw [hpk33] at hpkLen_eq hpkTmp_bnd ⊢
  rw [hpkLen_eq]
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  set pkTmpPtr := rb_ret.x0
  -- `0x74c..0x750 -> 0x7e4..0x7ec`: store `pkTmpPtr` at `[fb+16]`, call `rust_no_alloc_shim`!
  sym_steps
  sym_call (rust_no_alloc_shim_in_runtime_ctx deps.rt_pl deps.rt_ctx)
  have hsimd := simdCsEq_step' hsimd hcs
  -- `0x7f0..0x7fc`: `rust_alloc(33, 1)` -> `pkVecPtr`!
  sym_steps
  have halloc_pk := rust_alloc_in_runtime_ctx m (pa2a - mallocPhysCost 33) (sa2a - mallocSlotsCost 33)
    deps.rt_pl deps.rt_ctx deps.m_ctx
  have hpa2_33b : mallocPhysCost (33#64 : BitVec 64).toNat ≤ pa2a - mallocPhysCost 33 := by
    change mallocPhysCost 33 ≤ pa2a - mallocPhysCost 33; omega
  have hsa2_33b : mallocSlotsCost (33#64 : BitVec 64).toNat ≤ sa2a - mallocSlotsCost 33 := by
    change mallocSlotsCost 33 ≤ sa2a - mallocSlotsCost 33; omega
  sym_call halloc_pk
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨hpkVec_nz, _, _, hpkVec_bnd⟩
  have hpkVec_bnd : rb_ret.x0.toNat + 33 ≤ 2 ^ 64 := by omega
  set pkVecPtr := rb_ret.x0
  -- `0x800..0x810`: check `pkVecPtr ≠ 0`, `memcpy(pkVecPtr, pkTmpPtr, 33)`!
  sym_branch hbr_pk_oom
  · exfalso; exact hpkVec_nz (beq_iff_eq.mp hbr_pk_oom)
  sym_steps
  have hmc_pk := deps.memcpy .full sm.senderRatchetKey.serialize
  sym_call hmc_pk
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨_⟩
  forget_u (fb + 392#64) 4
  forget_u (fb + 396#64) 4
  forget_u (fb + 400#64) 8
  forget_u (fb + 408#64) 16
  merge_seg (fb + 392#64) [4, 4, 8, 16]
  have hck752 : (ptsToU128 (fb + 752#64) .full (word128OfBytesLE recvCkBs 0) ∗
      ptsToU32 (fb + 768#64) .full (word32OfBytesLE (recvCkBs.drop 16) 0) ∗
      ptsToU128 (fb + 772#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0)) ⊢
      ChainKeyAt (fb + 752#64) .full recvCk := by
    rw [chainKeyAt_eq_ptsTo36, pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)),
        emp_sepConj, split_ptsTo36_16_4_16 (fb + 752#64) .full hrecvCkBs_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hck752 (by sep_frame; exact Entails.rfl) ?_
  -- `0x814 -> 0x8e4..0x8ec`: `chain_key_to_pb_ok(fb+392, fb+752)`!
  sym_steps
  rw [show pa2a - mallocPhysCost 33 - mallocPhysCost 33 = pa2a - 2 * mallocPhysCost 33 by omega,
      show sa2a - mallocSlotsCost 33 - mallocSlotsCost 33 = sa2a - 2 * mallocSlotsCost 33 by omega]
  have hpb_call := deps.pext.chain_key_to_pb_ok (fb + 392#64) (fb + 752#64) .full recvCk
    (pa2a - 2 * mallocPhysCost 33) (sa2a - 2 * mallocSlotsCost 33)
  have h392_32 : (fb + 392#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa2b_pb : mallocPhysCost 32 ≤ pa2a - 2 * mallocPhysCost 33 := by omega
  have hsa2b_pb : mallocSlotsCost 32 ≤ sa2a - 2 * mallocSlotsCost 33 := by omega
  sym_call hpb_call
  have hsimd := simdCsEq_step' hsimd hcs
  set rcChs0 := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  have hrc0_len : rcChs0.length = tr.ratchet.receiverChains.length := List.length_map _
  sep_rw [(by unfold VecProtoChainOwn; exact Entails.rfl :
      VecProtoChainOwn m.Block (fb + 56#64) .full rcChs0 ⊢ _)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_open_inv as ⟨rcCap, rcBuf, h56_24, hrc_le, hrc_c63, hrc_104c63, hrc_nz, hrc_al, hrc_bnd⟩
  -- `0x8f0..0x8fc`: load `len` (`x27`), `cap` (`x8`), compare `len == cap`.
  sym_steps
  -- Unified continuation at `0x908` with capacity `rcCap' > rcChs0.length` and buffer `rcBuf'`!
  have hcont_908 : ∀ (rb9 : MachineRegs) (rcCap' : Nat) (rcBuf' : BitVec 64) (paG saG : Nat),
      rb9.sp = fb → rb9.x29 = fb + 1248#64 → rb9.x19 = sretPtr →
      rb9.x20 = pkVecPtr → rb9.x21 = statePtr → rb9.x22 = smPtr →
      rb9.x23 = fb + 944#64 → rb9.x24 = fb + 672#64 → rb9.x25 = fb + 392#64 →
      rb9.x26 = 33#64 → rb9.x27 = BitVec.ofNat 64 rcChs0.length →
      rb9.x28.truncate 32 = word32OfBytesLE (recvCkBs.drop 16) 0 →
      SimdCsEq rb0 rb9 →
      rcChs0.length + 1 ≤ rcCap' → rcCap' < 2 ^ 63 → 104 * rcCap' < 2 ^ 63 →
      rcBuf' ≠ 0#64 → rcBuf'.toNat % 8 = 0 → rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64 →
      pa2a - 2 * mallocPhysCost 33 - mallocPhysCost 32 - synProtocolOps.callPhys ≤ paG →
      sa2a - 2 * mallocSlotsCost 33 - mallocSlotsCost 32 - synProtocolOps.callSlots ≤ saG →
      Reaches onExit (pl.atomAddr bug11TryDecryptAtom.id + 0x908#64)
        (ctx ∗ regsOwn rb9 ∗ StackBelow fb (tryDecryptStackNeed m synProtocolOps - 1344) ∗
         ptsToUninit fb 16 ∗
         ptsToU64 (fb + 16#64) .full pkTmpPtr ∗
         ptsToUninit (fb + 24#64) 4 ∗
         ptsToU32 (fb + 28#64) .full (rb0.x5.truncate 32) ∗
         ptsToU64 (fb + 32#64) .full receiverPtr ∗
         ptsToU32 (fb + 40#64) .full sm.counter ∗
         ptsToUninit (fb + 44#64) 4 ∗
         ptsToU64 (fb + 48#64) .full senderPtr ∗
         ptsToU64 (fb + 56#64) .full (BitVec.ofNat 64 rcCap') ∗
         ptsToU64 (fb + 64#64) .full rcBuf' ∗
         ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcChs0.length) ∗
         ProtoChainSliceOwn m.Block rcBuf' .full rcChs0 ∗
         ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * rcChs0.length))
           (104 * rcCap' - 104 * rcChs0.length) ∗
         m.Block rcBuf' (104 * rcCap') ∗
         ptsToU32 (fb + 80#64) .full 1#32 ∗
         PublicKeyAt (fb + 84#64) .full oldSc.ratchetKey.publicKey ∗
         ptsToU128 (fb + 116#64) .full (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 0) ∗
         ptsToU128 (fb + 132#64) .full (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 16) ∗
         ChainKeyAt (fb + 148#64) .full oldSc.chainKey ∗
         ptsToU32 (fb + 184#64) .full (word32OfBytesLE rk1Bs 0) ∗
         ptsToU64 (fb + 188#64) .full (word64OfBytesLE (rk1Bs.drop 4) 0) ∗
         ptsToU128 (fb + 196#64) .full (word128OfBytesLE (rk1Bs.drop 12) 0) ∗
         ptsToU32 (fb + 212#64) .full (word32OfBytesLE (rk1Bs.drop 28) 0) ∗
         ptsToU64 (fb + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
         ptsToU32 (fb + 224#64) .full tr.ratchet.previousCounter ∗
         ptsTo (fb + 228#64) .full trPad4 ∗
         RustVecU8Own m.Block (fb + 232#64) .full tr.pqrState ∗
         IdentityKeyAt (fb + 256#64) .full tr.localIdentityKey ∗
         IdentityKeyAt (fb + 288#64) .full tr.remoteIdentityKey ∗
         ptsToUninit (fb + 320#64) 72 ∗
         OptProtoChainKeyOwn m.Block (fb + 392#64) .full (some (.ofChainKey recvCk)) ∗
         ptsToU32 (fb + 424#64) .full (word32OfBytesLE (rk1Bs.drop 28) 0) ∗
         ptsToU128 (fb + 428#64) .full (word128OfBytesLE recvCkBs 0) ∗
         ptsToU32 (fb + 444#64) .full (word32OfBytesLE (recvCkBs.drop 16) 0) ∗
         ptsToU128 (fb + 448#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0) ∗
         ptsToUninit (fb + 464#64) 288 ∗
         ChainKeyAt (fb + 752#64) .full recvCk ∗
         ptsToUninit (fb + 788#64) 28 ∗
         ptsToU128 (fb + 816#64) .full (word128OfBytesLE recvCkBs 0) ∗
         ptsToUninit (fb + 832#64) 112 ∗
         ptsTo (fb + 944#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
         ptsToUninit (fb + 976#64) 64 ∗
         PrivateKeyAt (fb + 1040#64) .full oldSc.ratchetKey.privateKey ∗
         ptsToU128 (fb + 1072#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0) ∗
         ptsTo (fb + 1088#64) .full
           (leBytes128 (word128OfBytesLE recvCkBs 0) ++
            leBytes128 (word128OfBytesLE (rk1Bs.drop 12) 0)) ∗
         ptsToUninit (fb + 1120#64) 80 ∗
         ptsToU128 (fb + 1200#64) .full (word128OfBytesLE (recvCkBs.drop 20) 0) ∗
         ptsToUninit (fb + 1216#64) 32 ∗
         CalleeSavedStack fb rb0 ∗
         ptsTo pkTmpPtr .full sm.senderRatchetKey.serialize ∗ m.Block pkTmpPtr 33 ∗
         ptsTo pkVecPtr .full sm.senderRatchetKey.serialize ∗ m.Block pkVecPtr 33 ∗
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
         CoinsState pl dqTape nextPtr tape ∗
         AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
         m.Heap paG saG)
        (TryDecryptPost m rb0 sretPtr statePtr senderPtr receiverPtr smPtr
          dqS dqR dqSm dqTape sdAfter sm smAddrs senderName senderDev32
          recipientName recipientDev32 pt physAvail slotsAvail) := by
    intro rb9 rcCap' rcBuf' paG saG hsp9 hx29_9 hx19_9 hx20_9 hx21_9 hx22_9 hx23_9 hx24_9 hx25_9
      hx26_9 hx27_9 hx28_9 hsimd9 hrc_lt' hrc_c63' hrc_104c63' hrc_nz' hrc_al' hrc_bnd' hpaG hsaG
    have hrb9_eq : rb9 = { rb9 with
        sp := fb, x29 := fb + 1248#64, x19 := sretPtr, x20 := pkVecPtr,
        x21 := statePtr, x22 := smPtr, x23 := fb + 944#64, x24 := fb + 672#64,
        x25 := fb + 392#64, x26 := 33#64, x27 := BitVec.ofNat 64 rcChs0.length } := by
      cases rb9; dsimp only at hsp9 hx29_9 hx19_9 hx20_9 hx21_9 hx22_9 hx23_9 hx24_9 hx25_9 hx26_9 hx27_9
      rw [hsp9, hx29_9, hx19_9, hx20_9, hx21_9, hx22_9, hx23_9, hx24_9, hx25_9, hx26_9, hx27_9]
    rw [hrb9_eq] at hx28_9 hsimd9 ⊢
    set dst := rcBuf' + BitVec.ofNat 64 (104 * rcChs0.length)
    have hdst_104 : dst.toNat + 104 ≤ 2 ^ 64 := by
      dsimp only [dst]
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hsplit_slot :
        ptsToUninit dst (104 * rcCap' - 104 * rcChs0.length) =
        (ptsToUninit dst 104 ∗
         ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * (rcChs0.length + 1)))
           (104 * (rcCap' - (rcChs0.length + 1)))) := by
      have hsub : 104 * rcCap' - 104 * rcChs0.length = 104 + 104 * (rcCap' - (rcChs0.length + 1)) := by omega
      rw [hsub, ptsToUninit_add (by omega)]
      have haddr : dst + 104#64 = rcBuf' + BitVec.ofNat 64 (104 * (rcChs0.length + 1)) := by
        dsimp only [dst]; rw [Nat.mul_add, Nat.mul_one, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [haddr]
    rw [hsplit_slot]
    split_seg dst [16, 16, 16, 16, 8, 16, 16]
    have hdst72_32 : (dst + 72#64).toNat + 32 ≤ 2 ^ 64 := bv64_add_bound hdst_104 (by decide) (by decide)
    sep_rw [reloc_optChainKey m.Block .full (some (.ofChainKey recvCk)) (fb + 392#64) (dst + 72#64) hdst72_32]
    sym_open_inv as ⟨ckPbRaw32, hckPb32⟩
    rw [ptsTo_split32_2Q (fb + 392#64) .full ckPbRaw32 hckPb32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x914
    have hmadd_eq : rcBuf' + BitVec.ofNat 64 rcChs0.length *
        BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = dst := by
      dsimp only [dst]
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 by decide]
      exact madd_104_bv rcChs0.length rcBuf' (by omega)
    rw [hmadd_eq]
    sym_steps
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 by decide,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 by decide]
    rw [ptsTo_pair64_eq dst .full 33#64 pkVecPtr,
        ptsTo_pair64_eq (dst + 16#64) .full 33#64 0#64,
        ptsTo_pair64_eq (dst + 32#64) .full 1#64 0#64,
        ptsTo_pair64_eq (dst + 48#64) .full 0#64 8#64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_ptsTo pkTmpPtr 33 (by sep_frame; exact Entails.rfl) hpk33 ?_
    have hfree_pk := dealloc_no_refund_in_rt_ctx m pkTmpPtr 33 paG saG
      deps.rt_pl deps.rt_ctx deps.m_ctx
    sym_call hfree_pk
    have hsimd9 := simdCsEq_step' hsimd9 hcs
    have hlen_lt6 : (BitVec.ofNat 64 rcChs0.length + 1#64).toNat < 6 := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    split_seg (fb + 464#64) [208, 32, 48]
    sym_steps
    sym_branch hbr_lt6
    swap
    · exfalso
      rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_lt6
      exact hbr_lt6 hlen_lt6
    sym_steps to 0x3d8
    have h672_split := ptsTo_pair128_eq (fb + 672#64)
      (word128OfBytesLE (recvCkBs.drop 20) 0) (word128OfBytesLE recvCkBs 0)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h672_split
    refine reaches_apply_sub (Entails.of_eq h672_split) (by sep_frame; exact Entails.rfl) ?_
    set rc0 : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
    set ch0 : ProtoChainData := ProtoChainData.ofReceiverChain rc0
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
    have hsk_empty := rustVecU8Own_empty m.Block (dst + 24#64)
      (bv64_add_bound hdst_104 (by decide) (by decide))
    have hmk_empty := vecProtoMessageKeyOwn_empty m.Block (dst + 48#64)
      (bv64_add_bound hdst_104 (by decide) (by decide))
    refine reaches_apply_sub hpk_vec_own (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hsk_empty (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hmk_empty (by sep_frame; exact Entails.rfl) ?_
    have hch0_own : (RustVecU8Own m.Block dst .full sm.senderRatchetKey.serialize ∗
        RustVecU8Own m.Block (dst + 24#64) .full [] ∗
        VecProtoMessageKeyOwn m.Block (dst + 48#64) .full [] ∗
        OptProtoChainKeyOwn m.Block (dst + 72#64) .full (some (.ofChainKey recvCk))) ⊢
        ProtoChainOwn m.Block dst .full ch0 := by
      unfold ProtoChainOwn
      dsimp only [ch0, rc0, ProtoChainData.ofReceiverChain]
      rw [pure_eq_emp hdst_104, emp_sepConj]; sep_perm
    refine reaches_apply_sub hch0_own (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (protoChainSliceOwn_append_one m.Block rcBuf' .full rcChs0 ch0)
      (by sep_frame; exact Entails.rfl) ?_
    set rs1 : RatchetState :=
      { tr.ratchet with
        rootKey := bytesToKey32 rk1Bs
        receiverChains := tr.ratchet.receiverChains ++ [rc0] }
    set tr1 : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs1 }
    have hrc1_map : rcChs0 ++ [ch0] = rs1.receiverChains.map ProtoChainData.ofReceiverChain := by
      simp [rcChs0, ch0, rs1]
    have hlen1_bv : BitVec.ofNat 64 rcChs0.length + 1#64 =
        BitVec.ofNat 64 (rs1.receiverChains.map ProtoChainData.ofReceiverChain).length := by
      rw [← hrc1_map]; simp only [List.length_append, List.length_singleton, BitVec.ofNat_add]
    have hvec_rc1 : (ptsToU64 (fb + 56#64) .full (BitVec.ofNat 64 rcCap') ∗
        ptsToU64 (fb + 64#64) .full rcBuf' ∗
        ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcChs0.length + 1#64) ∗
        ProtoChainSliceOwn m.Block rcBuf' .full (rcChs0 ++ [ch0]) ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * (rcChs0.length + 1)))
          (104 * (rcCap' - (rcChs0.length + 1))) ∗
        m.Block rcBuf' (104 * rcCap')) ⊢
        VecProtoChainOwn m.Block (fb + 56#64) .full (rs1.receiverChains.map ProtoChainData.ofReceiverChain) := by
      unfold VecProtoChainOwn
      refine Entails.trans ?_ (sepExists_intro _ rcCap')
      refine Entails.trans ?_ (sepExists_intro _ rcBuf')
      have hrc1_len : (rs1.receiverChains.map ProtoChainData.ofReceiverChain).length = rcChs0.length + 1 := by
        rw [← hrc1_map]; simp
      have hne0 : rcCap' ≠ 0 := by omega
      rw [pure_eq_emp ⟨h56_24, by omega, hrc_c63', hrc_104c63', hrc_nz', hrc_al', hrc_bnd'⟩,
          emp_sepConj, hlen1_bv, hrc1_len, hrc1_map]
      simp only [hne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub hvec_rc1 (by sep_frame; exact Entails.rfl) ?_
    have hsc_repack : (ptsToU32 (fb + 80#64) .full 1#32 ∗
        PublicKeyAt (fb + 84#64) .full oldSc.ratchetKey.publicKey ∗
        ptsToU128 (fb + 116#64) .full (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 0) ∗
        ptsToU128 (fb + 132#64) .full (word128OfBytesLE oldSc.ratchetKey.privateKey.bytes.toList 16) ∗
        ChainKeyAt (fb + 148#64) .full oldSc.chainKey) ⊢
        OptSenderChainAt (fb + 80#64) .full (some oldSc) := by
      unfold OptSenderChainAt KeyPairAt PrivateKeyAt
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsTo_split32_2Q (fb + 116#64) .full oldSc.ratchetKey.privateKey.bytes.toList
            oldSc.ratchetKey.privateKey.bytes.toList_length,
          pure_eq_emp h80_104, pure_eq_emp h84_64, pure_eq_emp h116_32]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, emp_sepConj]; sep_perm
    have hrk1_pack : (ptsToU32 (fb + 184#64) .full (word32OfBytesLE rk1Bs 0) ∗
        ptsToU64 (fb + 188#64) .full (word64OfBytesLE (rk1Bs.drop 4) 0) ∗
        ptsToU128 (fb + 196#64) .full (word128OfBytesLE (rk1Bs.drop 12) 0) ∗
        ptsToU32 (fb + 212#64) .full (word32OfBytesLE (rk1Bs.drop 28) 0)) =
        ptsTo (fb + 184#64) .full (keyToBytes32 (bytesToKey32 rk1Bs)) := by
      rw [LibsignalBinary.Proofs.Protocol.RatchetKeys1a.keyToBytes32_bytesToKey32_of_len32 hrk1_32,
          split_ptsTo32_4_8_16_4 (fb + 184#64) .full hrk1_32]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub hsc_repack (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (Entails.of_eq hrk1_pack) (by sep_frame; exact Entails.rfl) ?_
    have htr1_pack : (VecProtoChainOwn m.Block (fb + 56#64) .full (rs1.receiverChains.map ProtoChainData.ofReceiverChain) ∗
        OptSenderChainAt (fb + 80#64) .full (some oldSc) ∗
        ptsTo (fb + 184#64) .full (keyToBytes32 (bytesToKey32 rk1Bs)) ∗
        ptsToU64 (fb + 216#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (fb + 224#64) .full tr.ratchet.previousCounter ∗
        ptsTo (fb + 228#64) .full trPad4 ∗
        RustVecU8Own m.Block (fb + 232#64) .full tr.pqrState ∗
        IdentityKeyAt (fb + 256#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (fb + 288#64) .full tr.remoteIdentityKey) ⊢
        TripleRatchetOwn m.Block (fb + 56#64) .full tr1 := by
      unfold TripleRatchetOwn RatchetStateOwn
      dsimp only [tr1, rs1]; rw [hsc]
      rw [pure_eq_emp htr_264, emp_sepConj]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ trPad4))
      rw [pure_eq_emp ⟨hrs_176, htrPad4⟩, emp_sepConj]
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
    forget_u (fb + 16#64) 8
    merge_seg fb [16, 8, 4]
    forget_u (fb + 392#64) 16
    forget_u (fb + 408#64) 16
    forget_u (fb + 424#64) 4
    forget_u (fb + 428#64) 16
    forget_u (fb + 444#64) 4
    forget_u (fb + 448#64) 16
    merge_seg (fb + 320#64) [72, 16, 16, 4, 16, 4, 16, 208]
    rw [chainKeyAt_eq_ptsTo36 (fb + 752#64) .full recvCk]; sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo (fb + 752#64) 36 (by sep_frame; exact Entails.rfl) (by simp [keyToBytes32, leBytes32]) ?_
    forget_u (fb + 816#64) 16
    refine reaches_forget_ptsTo (fb + 944#64) 32 (by sep_frame; exact Entails.rfl) hrk_32 ?_
    sep_rw [(by unfold PrivateKeyAt; exact Entails.rfl :
        PrivateKeyAt (fb + 1040#64) .full oldSc.ratchetKey.privateKey ⊢ _)]
    sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo (fb + 1040#64) 32 (by sep_frame; exact Entails.rfl)
      oldSc.ratchetKey.privateKey.bytes.toList_length ?_
    forget_u (fb + 1072#64) 16
    refine reaches_forget_ptsTo (fb + 1088#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
    forget_u (fb + 1200#64) 16
    merge_seg (fb + 704#64) [48, 36, 28, 16, 112, 32, 64, 32, 16, 32, 80, 16, 32]
    sym_bind_regs rb3
    have hsimd3' : SimdCsEq rb0 rb3 := by
      dsimp only [SimdCsEq, rb3]; exact hsimd9
    have hrecv_idx0 : recvCk.index = 0#32 := (createChainEval_ok_props hc1).2
    have hfind_ci : tr1.ratchet.findReceiverChainIndex sm.senderRatchetKey =
        some tr.ratchet.receiverChains.length := by
      have h0 := findReceiverChainIndex_append_self (ck := recvCk)
        (findReceiverChainIndex_none_of_key_none hfind_none)
      exact h0
    have hget_ci : tr1.ratchet.receiverChains[tr.ratchet.receiverChains.length]? =
        some ⟨sm.senderRatchetKey, some recvCk, []⟩ := by
      dsimp only [tr1, rs1]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    refine Reaches.mono_pre ?_
      (stage3_consume_spqr_mkg m abortPre deps rb0 rb3 sretPtr statePtr senderPtr receiverPtr smPtr
        nextPtr dqS dqR dqSm dqTape sd sd1 sdAfter sm smAddrs senderName senderDev32 recipientName
        recipientDev32 tape pt physAvail slotsAvail paG saG tr1 recvCk rs2 mkg spqrOut salt
        tr.ratchet.receiverChains.length ⟨sm.senderRatchetKey, some recvCk, []⟩
        hsp0 ⟨hbud_stk.1, hbud_stk.2.1, hbud_stk.2.2.2.2.2.1, hbud_stk.2.2.2.2.2.2⟩
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb3]; exact hx28_9) hsimd3'
        hsret48 hsender_nz hsm_nz hsm_al hsm_addrs hsname_le hser_s hser_r hsm_ser_lo hsm_ser_hi
        hsm_pqr_le hsm_ct_max hmsg_mt hctr0 hrecv_idx0 hfind_ci hget_ci
        hch_rs1 hmaxj hcmk hmkg_seed hpqr_len hpqr_val hpqr_term
        hspqr hsalt hmac haes hsd_final (by omega) (by omega) (by omega) (by omega))
    sep_frame; try exact Entails.rfl
  -- Discharge `0x8fc: b.ne 0x908` (`len != cap` vs `len = cap` -> `grow_one_chain_ok`)!
  sym_branch hgrow
  · have hne : rcChs0.length ≠ rcCap := by
      intro heq; simp [heq] at hgrow
    have hcap_ne0 : rcCap ≠ 0 := by omega
    simp only [hcap_ne0, ↓reduceIte]
    have hsub_eq : 104 * (rcCap - rcChs0.length) = 104 * rcCap - 104 * rcChs0.length := by omega
    rw [hsub_eq]
    sym_bind_regs rb9
    have hsimd9' : SimdCsEq rb0 rb9 := by
      dsimp only [SimdCsEq, rb9]; exact hsimd
    refine Reaches.mono_pre ?_
      (hcont_908 rb9 rcCap rcBuf
        (pa2a - 2 * mallocPhysCost 33 - mallocPhysCost 32)
        (sa2a - 2 * mallocSlotsCost 33 - mallocSlotsCost 32)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [rb9]; exact trunc32_zext64 _)
        hsimd9' (by omega) hrc_c63 hrc_104c63 hrc_nz hrc_al hrc_bnd (by omega) (by omega))
    sep_frame; try exact Entails.rfl
  · have heq : rcChs0.length = rcCap := by
      have h1 : BitVec.ofNat 64 rcChs0.length = BitVec.ofNat 64 rcCap := by simpa using hgrow
      have h2 := congrArg BitVec.toNat h1
      rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at h2
    have hcap_le1000 : rcCap ≤ 1000 := by omega
    by_cases hc0 : rcCap = 0
    · have hlen0 : rcChs0.length = 0 := by omega
      have hrc0_nil : rcChs0 = [] := List.eq_nil_of_length_eq_zero hlen0
      have hite_g : (if rcCap = 0 then (emp : SepProp)
          else ProtoChainSliceOwn m.Block rcBuf .full rcChs0 ∗
            (ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs0.length)) (104 * (rcCap - rcChs0.length)) ∗
              m.Block rcBuf (104 * rcCap))) =
          (if rcCap = 0 then emp
           else ptsTo rcBuf .full ([] : List (BitVec 8)) ∗
             ptsToUninit rcBuf (104 * rcCap - 0) ∗ m.Block rcBuf (104 * rcCap)) := by
        simp [hc0]
      rw [hite_g]
      sym_steps
      have hgrow_call := deps.pext.grow_one_chain_ok (fb + 56#64) rcBuf rcCap []
        (pa2a - 2 * mallocPhysCost 33 - mallocPhysCost 32)
        (sa2a - 2 * mallocSlotsCost 33 - mallocSlotsCost 32) hcap_le1000
      have h56_al : (fb + 56#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
      have h56_16 : (fb + 56#64).toNat + 16 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
      have hpaG_need : 5500000 ≤ pa2a - 2 * mallocPhysCost 33 - mallocPhysCost 32 := by omega
      have hsaG_need : 896 ≤ sa2a - 2 * mallocSlotsCost 33 - mallocSlotsCost 32 := by omega
      sym_call hgrow_call
      have hsimd := simdCsEq_step' hsimd hcs
      sym_open_inv as ⟨rcCap', rcBuf', paG, saG, hgt', hrc_c63', hrc_104c63', hrc_nz', hrc_al', hrc_bnd', hpaG, hsaG⟩
      have hnil_sl : ptsTo rcBuf' .full ([] : List (BitVec 8)) ⊢ ProtoChainSliceOwn m.Block rcBuf' .full rcChs0 := by
        rw [hrc0_nil, ptsTo_nil]; unfold ProtoChainSliceOwn; exact Entails.rfl
      refine reaches_apply_sub hnil_sl (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb9
      have hsimd9' : SimdCsEq rb0 rb9 := by
        dsimp only [SimdCsEq, rb9]; exact hsimd
      refine Reaches.mono_pre ?_
        (hcont_908 rb9 rcCap' rcBuf' paG saG rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by dsimp only [rb9]; exact trunc32_zext64 _) hsimd9'
          (by omega) hrc_c63' hrc_104c63' hrc_nz' hrc_al' hrc_bnd' (by omega) (by omega))
      rw [show 104 * rcChs0.length = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl,
          BitVec.add_zero]
      sep_frame; try exact Entails.rfl
    · have hite_ne : (if rcCap = 0 then (emp : SepProp)
          else ProtoChainSliceOwn m.Block rcBuf .full rcChs0 ∗
            (ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs0.length)) (104 * (rcCap - rcChs0.length)) ∗
              m.Block rcBuf (104 * rcCap))) =
          (ProtoChainSliceOwn m.Block rcBuf .full rcChs0 ∗
            (ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs0.length)) (104 * (rcCap - rcChs0.length)) ∗
              m.Block rcBuf (104 * rcCap))) := by
        simp [hc0]
      rw [hite_ne]
      sep_rw [ireloc_protoChainSlice m.Block rcChs0 (by omega) rcBuf]
      sym_open_inv as ⟨usedBytes, B_rest, hused_len, hB_repack⟩
      have hite_g : (ptsTo rcBuf .full usedBytes ∗
          ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs0.length)) (104 * (rcCap - rcChs0.length)) ∗
          m.Block rcBuf (104 * rcCap)) =
          (if rcCap = 0 then emp
           else ptsTo rcBuf .full usedBytes ∗
             ptsToUninit (rcBuf + BitVec.ofNat 64 usedBytes.length) (104 * rcCap - usedBytes.length) ∗
             m.Block rcBuf (104 * rcCap)) := by
        have hsub : 104 * (rcCap - rcChs0.length) = 104 * rcCap - usedBytes.length := by omega
        simp only [hc0, ↓reduceIte, hused_len, hsub]
      refine reaches_apply_sub (Entails.of_eq hite_g) (by sep_frame; exact Entails.rfl) ?_
      sym_steps
      have hgrow_call := deps.pext.grow_one_chain_ok (fb + 56#64) rcBuf rcCap usedBytes
        (pa2a - 2 * mallocPhysCost 33 - mallocPhysCost 32)
        (sa2a - 2 * mallocSlotsCost 33 - mallocSlotsCost 32) hcap_le1000
      have h56_al : (fb + 56#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
      have h56_16 : (fb + 56#64).toNat + 16 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
      have hpaG_need : 5500000 ≤ pa2a - 2 * mallocPhysCost 33 - mallocPhysCost 32 := by omega
      have hsaG_need : 896 ≤ sa2a - 2 * mallocSlotsCost 33 - mallocSlotsCost 32 := by omega
      sym_call hgrow_call
      have hsimd := simdCsEq_step' hsimd hcs
      sym_open_inv as ⟨rcCap', rcBuf', paG, saG, hgt', hrc_c63', hrc_104c63', hrc_nz', hrc_al', hrc_bnd', hpaG, hsaG⟩
      refine reaches_apply_sub (hB_repack rcBuf' (by omega)) (by sep_frame; exact Entails.rfl) ?_
      rw [hused_len]
      sym_bind_regs rb9
      have hsimd9' : SimdCsEq rb0 rb9 := by
        dsimp only [SimdCsEq, rb9]; exact hsimd
      refine Reaches.mono_pre ?_
        (hcont_908 rb9 rcCap' rcBuf' paG saG rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by dsimp only [rb9]; exact trunc32_zext64 _) hsimd9'
          (by omega) hrc_c63' hrc_104c63' hrc_nz' hrc_al' hrc_bnd' (by omega) (by omega))
      sep_frame; try exact Entails.rfl

/-! ## 5. Stage 1 & Top-Level Entry (`0x000 → 0x4e0`): `bug11_try_decrypt_happy_ok` -/

set_option maxHeartbeats 1200000 in
/-- Layout-generic `0-sorry` happy-path whisper contract for Bug 11's mutated
`try_decrypt_with_state<Coins>` (`synthetic-dh-ratchet-no-send-step`), matching
`DecryptSignalHappy.synTryDecryptHappySpec` for `evalTryDecryptBug11`. -/
theorem bug11_try_decrypt_happy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (abortPre : SepProp)
    (deps : Bug11TryDecryptDeps onExit pl ctx m abortPre)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd sdAfter : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (recipientDev : BitVec 8)
    (tape pt : List (BitVec 8)) (rik : IdentityKey) (physAvail slotsAvail : Nat)
    (hsd_tr : senderDev32.truncate 8 = senderDev)
    (hrd_tr : recipientDev32.truncate 8 = recipientDev)
    (heval : evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm senderName senderDev recipientName recipientDev tape = .ok (pt, sdAfter, rik)) :
    AbiCallOk onExit (pl.atomAddr bug11TryDecryptAtom.id) ctx
      (synTryDecryptHappySpec m synProtocolOps
        sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sdAfter sm smAddrs senderName senderDev32 recipientName recipientDev32
        tape pt physAvail slotsAvail) := by
  have hcode := deps.code_td
  have v050 := deps.no_veneers 0x50
  have v09c := deps.no_veneers 0x9c
  have v1e0 := deps.no_veneers 0x1e0
  have v1f0 := deps.no_veneers 0x1f0
  have v2b0 := deps.no_veneers 0x2b0
  apply AbiCallOk.of_exact_stack; intro rb0 hsp_al
  dsimp only [synTryDecryptHappySpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hmsg_mt, _hx6, _hsret_nz, _hsret_al, hsret48,
    _hstate_nz, _hstate_al, hsender_nz, _hsender_al, _hrecv_nz, _hrecv_al, hsm_nz, hsm_al,
    hsm_addrs, _hloc_lt, _hrem_lt, _hsname_lt, hser_s, hser_r, hsm_ser_lo, hsm_ser_hi,
    hsm_pqr_le, hsm_ct_max, hdom, hpa_in, hsa_in⟩
  have ⟨trc⟩ := unpack_bug11_try_trace hsd_tr hrd_tr hdom heval
  have hbud := bug11_tryDecrypt_budgets m sm.ciphertext.length physAvail slotsAvail hpa_in hsa_in
  apply Reaches.assert_pure (φ := tryDecryptStackNeed m synProtocolOps ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  have hsname_le : senderName.length ≤ 1048576 :=
    LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams.serviceIdParse_length_le_1048576 hser_s
  have hstk_96 : 96 ≤ tryDecryptStackNeed m synProtocolOps := by have := hbud.1; omega
  have hstk_1344 : 1344 ≤ tryDecryptStackNeed m synProtocolOps := hbud.1
  have hstk_call : 262144 ≤ tryDecryptStackNeed m synProtocolOps - 1344 := hbud.2.1
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  -- Allocate `96 B` callee-saved area, step `0x000..0x01c`, then allocate `1248 B` locals!
  sym_stack_alloc 96
  sym_steps to 0x1c
  sym_stack_alloc 1248
  set fb := rb0.sp - 1344#64
  have hsp96_sub : rb0.sp - 96#64 - 1248#64 = fb := bv64_sub96_sub1248 rb0.sp
  have hsp96_eq : rb0.sp - 96#64 = fb + 1248#64 := bv64_sub96_eq rb0.sp
  have hstk_sub : tryDecryptStackNeed m synProtocolOps - 96 - 1248 =
      tryDecryptStackNeed m synProtocolOps - 1344 := by omega
  rw [hsp96_sub, hsp96_eq, hstk_sub]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hfb_bnd, hfb_mod16, hfb_mod8⟩ := fb1344_props hsp_al hsp_ge hbud.1
  split_seg fb [8, 20, 4, 8, 4, 4, 8, 264, 72, 56, 208, 8, 4, 1, 35, 4, 2, 42, 8, 1, 183, 8, 1, 71, 16, 64, 32, 16, 96]
  -- `0x01c..0x050`: `sub sp, sp, #1248` + save regs + call `session_state_local_ik_ok(fb+392, statePtr)`!
  sym_steps
  have hloc_call := deps.pext.session_state_local_ik_ok (fb + 392#64) statePtr .full sd
  have h392_al : (fb + 392#64).toNat % 8 = 0 := bv64_add_mod8 hfb_mod8 hfb_bnd (by decide) (by decide) (by decide)
  have h392_56 : (fb + 392#64).toNat + 56 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  sym_call hloc_call
  have hsimd := simdCsEq_step' (simdCsEq_refl rb0) hcs
  -- Open `LocalIkResultOwn` (`ok trc.localIk`) and copy 32B -> `fb+1104..1135` (`0x54..0x9c`)!
  rw [trc.hloc]
  sep_rw [(by unfold LocalIkResultOwn IdentityKeyAt PublicKeyAt; exact Entails.rfl :
      LocalIkResultOwn m.Block (fb + 392#64) .full (.ok trc.localIk) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨locPad23, _, hlocPad23, _⟩
  have h1248_144 := bv64_1248_sub_144 fb
  split_seg (fb + 1104#64) [7, 8, 8, 8, 1]
  refine reaches_mat_uninit (fb + 1104#64) 7 (by sep_frame; exact Entails.rfl) fun loc7 hloc7 => ?_
  set locBs := trc.localIk.publicKey.bytes.toList
  have hloc_bs32 : locBs.length = 32 := trc.localIk.publicKey.bytes.toList_length
  sym_steps to 0x78
  simp only [readSlice_word32 (bs := locBs) (off := 0) (by omega),
    readSlice_word32 (bs := locBs) (off := 3) (by omega)]
  have hloc7_w : (AtomSep.Pure.writeSlice loc7 0 (leBytes32 (word32OfBytesLE locBs 0))).length = 7 := by
    rw [AtomSep.Pure.writeSlice_length (by simp [hloc7]), hloc7]
  sym_steps to 0x9c
  simp only [readSlice_word64 (bs := locBs) (off := 7) (by omega),
    readSlice16_word64_0 (bs := locBs) (off := 15) (by omega),
    readSlice16_word64_8 (bs := locBs) (off := 15) (by omega),
    readSlice_byte (bs := locBs) (off := 31) (by omega),
    Nat.reduceAdd, trunc8_zext64,
    writeSlice_loc7_eq loc7 (leBytes32 (word32OfBytesLE locBs 0))
      (leBytes32 (word32OfBytesLE locBs 3)) hloc7 rfl rfl]
  have hloc_merge : (ptsTo (fb + 1104#64) .full
        ((leBytes32 (word32OfBytesLE locBs 0)).take 3 ++ leBytes32 (word32OfBytesLE locBs 3)) ∗
      ptsToU64 (fb + 1111#64) .full (word64OfBytesLE locBs 7) ∗
      ptsToU64 (fb + 1119#64) .full (word64OfBytesLE locBs 15) ∗
      ptsToU64 (fb + 1127#64) .full (word64OfBytesLE locBs 23) ∗
      ptsToU8 (fb + 1135#64) .full (locBs[31]'(by omega))) =
      ptsTo (fb + 1104#64) .full locBs := by
    have h1 := ptsTo_append (addr := fb + 1104#64) (dq := .full)
      (bs1 := (leBytes32 (word32OfBytesLE locBs 0)).take 3 ++ leBytes32 (word32OfBytesLE locBs 3))
      (bs2 := leBytes64 (word64OfBytesLE locBs 7))
      (by simp [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length])
    have h2 := ptsTo_append (addr := fb + 1104#64) (dq := .full)
      (bs1 := (leBytes32 (word32OfBytesLE locBs 0)).take 3 ++ leBytes32 (word32OfBytesLE locBs 3) ++
        leBytes64 (word64OfBytesLE locBs 7))
      (bs2 := leBytes64 (word64OfBytesLE locBs 15))
      (by simp [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length])
    have h3 := ptsTo_append (addr := fb + 1104#64) (dq := .full)
      (bs1 := (leBytes32 (word32OfBytesLE locBs 0)).take 3 ++ leBytes32 (word32OfBytesLE locBs 3) ++
        leBytes64 (word64OfBytesLE locBs 7) ++ leBytes64 (word64OfBytesLE locBs 15))
      (bs2 := leBytes64 (word64OfBytesLE locBs 23))
      (by simp [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length])
    have h4 := ptsTo_append (addr := fb + 1104#64) (dq := .full)
      (bs1 := (leBytes32 (word32OfBytesLE locBs 0)).take 3 ++ leBytes32 (word32OfBytesLE locBs 3) ++
        leBytes64 (word64OfBytesLE locBs 7) ++ leBytes64 (word64OfBytesLE locBs 15) ++
        leBytes64 (word64OfBytesLE locBs 23))
      (bs2 := [locBs[31]'(by omega)])
      (by simp [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length])
    simp only [List.length_append, List.length_take, AtomSep.Pure.leBytes32_length,
      AtomSep.Pure.leBytes64_length, Nat.reduceAdd,
      Nat.min_eq_left (by decide : 3 ≤ 4), BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    change (ptsTo (fb + 1104#64) .full _ ∗ ptsTo (fb + 1111#64) .full _ ∗
      ptsTo (fb + 1119#64) .full _ ∗ ptsTo (fb + 1127#64) .full _ ∗
      ptsTo (fb + 1135#64) .full _) = _
    rw [← sepConj_assoc, ← h1, ← sepConj_assoc, ← h2, ← sepConj_assoc, ← h3, ← h4,
      copy32_local_ik_bytes locBs hloc_bs32]
  refine reaches_apply_sub (Entails.of_eq hloc_merge)
    (by dsimp only [ptsToU8, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  forget_u (fb + 392#64) 1
  refine reaches_forget_ptsTo (fb + 393#64) 32 (by sep_frame; exact Entails.rfl) hloc_bs32 ?_
  refine reaches_forget_ptsTo (fb + 425#64) 23 (by sep_frame; exact Entails.rfl) hlocPad23 ?_
  merge_seg (fb + 392#64) [1, 32, 23]
  -- `0x09c`: `session_state_remote_ik_ok(fb+392, statePtr)`!
  have hrem_call := deps.pext.session_state_remote_ik_ok (fb + 392#64) statePtr .full sd
  sym_call hrem_call
  have hsimd := simdCsEq_step' hsimd hcs
  have hrem_ne_f : sd.remoteIdentityPublic.isEmpty = false := by
    cases h : sd.remoteIdentityPublic with
    | nil => exact absurd (by simp [h]) trc.hrem_ne
    | cons _ _ => rfl
  simp only [hrem_ne_f, Bool.false_eq_true, ↓reduceIte, trc.hrem, Except.map]
  sep_rw [(by unfold RemoteIkResultOwn IdentityKeyAt PublicKeyAt; exact Entails.rfl :
      RemoteIkResultOwn m.Block (fb + 392#64) .full (.ok (some trc.remoteIk)) ⊢ _)]
  dsimp only
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨remPad22, _, hremPad22, _⟩
  set remBs := trc.remoteIk.publicKey.bytes.toList
  have hrem_bs32 : remBs.length = 32 := trc.remoteIk.publicKey.bytes.toList_length
  split_seg (fb + 56#64) [4, 2, 1, 8, 8, 8, 1, 232]
  -- `0xa0..0x194`: keep `[fb+392]=0`, `[fb+393]=1`, `[fb+394..425]=remBs` separate!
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
  forget_u (fb + 392#64) 1
  forget_u (fb + 393#64) 1
  refine reaches_forget_ptsTo (fb + 394#64) 32 (by sep_frame; exact Entails.rfl) hrem_bs32 ?_
  merge_seg (fb + 392#64) [1, 1, 32]
  split_seg (fb + 392#64) [8, 1, 25]
  sym_steps to 0x1a4
  have hscr9 : (ptsToU64 (fb + 392#64) .full (word64OfBytesLE remBs 6) ∗
      ptsToU8 (fb + 400#64) .full ((word64OfBytesLE remBs 14).truncate 8)) =
      ptsTo (fb + 392#64) .full
        (leBytes64 (word64OfBytesLE remBs 6) ++ [(word64OfBytesLE remBs 14).truncate 8]) := by
    have h := ptsTo_append (addr := fb + 392#64) (dq := .full)
      (bs1 := leBytes64 (word64OfBytesLE remBs 6))
      (bs2 := [(word64OfBytesLE remBs 14).truncate 8]) (by simp [leBytes64])
    rw [show (leBytes64 (word64OfBytesLE remBs 6)).length = 8 from rfl] at h
    simpa [ptsToU64, ptsToU8, BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  refine reaches_apply_sub (Entails.of_eq hscr9) (by sep_frame; exact Entails.rfl) ?_
  -- `0x1a4..0x1e0`: write `remoteIk` to `fb+56..87` and call `identity_key_same_account_ok`!
  sym_steps
  rw [h1248_144]
  simp only [readSlice_leBytes64_1_7, trunc16_zext64, trunc8_zext64]
  refine reaches_apply_sub (Entails.of_eq (pack_remote_ik_segs (fb + 56#64) remBs hrem_bs32))
    (by sep_frame; exact Entails.rfl) ?_
  have hloc_ik : ptsTo (fb + 1104#64) .full locBs ⊢ IdentityKeyAt (fb + 1104#64) .full trc.localIk := by
    unfold IdentityKeyAt PublicKeyAt
    rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj]; exact Entails.rfl
  have hrem_ik : ptsTo (fb + 56#64) .full remBs ⊢ IdentityKeyAt (fb + 56#64) .full trc.remoteIk := by
    unfold IdentityKeyAt PublicKeyAt
    rw [pure_eq_emp (bv64_add_bound hfb_bnd (by decide) (by decide)), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hloc_ik (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hrem_ik (by sep_frame; exact Entails.rfl) ?_
  have hsame_call := deps.pext.identity_key_same_account_ok (fb + 1104#64) receiverPtr
    (fb + 56#64) senderPtr .full dqR .full dqS trc.localIk recipientName recipientDev32
    trc.remoteIk senderName senderDev32
  sym_call hsame_call
  have hsimd := simdCsEq_step' hsimd hcs
  rw [trc.hsame]
  sym_open_inv as ⟨hsame_ret⟩
  refine reaches_forget_ptsTo (fb + 392#64) 9 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine reaches_forget_ptsTo (fb + 426#64) 22 (by sep_frame; exact Entails.rfl) hremPad22 ?_
  merge_seg (fb + 392#64) [9, 25, 22, 208]
  -- `0x1e4..0x1f0`: `tr_from_session_ok(x8 = fb+392, x0 = statePtr, w1 = 0)`!
  sym_steps
  rw [hsame_ret]
  have htr_call := deps.pext.tr_from_session_ok (fb + 392#64) statePtr sd false physAvail slotsAvail
    (fun _ => trc.hrcs_map)
  have h392_264 : (fb + 392#64).toNat + 264 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  have hpa0_call : 5500000 ≤ physAvail := by omega
  have hsa0_call : 896 ≤ slotsAvail := by omega
  sym_call htr_call
  have hsimd := simdCsEq_step' hsimd hcs
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  set sd1 := synProtocolOps.trSessionAfter sd
  have htr' : LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd false = .ok trc.tr := trc.htr
  rw [htr']
  sep_rw [(by unfold TripleRatchetResultOwn; exact Entails.rfl :
      TripleRatchetResultOwn m.Block (fb + 392#64) .full (.ok trc.tr) ⊢ _)]
  dsimp only
  -- Unpack `rcCap < 2^63` and relocate the remaining 256 bytes of `TripleRatchetOwn` `fb+400` -> `fb+64`!
  set rcChs0 := trc.tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  sep_rw [(by unfold TripleRatchetOwn RatchetStateOwn VecProtoChainOwn; exact Entails.rfl :
      TripleRatchetOwn m.Block (fb + 392#64) .full trc.tr ⊢ _)]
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
  have h64_256 : (fb + 64#64).toNat + 256 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  refine reaches_apply_sub (hrel256 (fb + 400#64) (fb + 64#64) h64_256)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨trTail256, htrTail256⟩
  set raw264 := leBytes64 (BitVec.ofNat 64 rcCap) ++ trTail256
  have hraw264 : raw264.length = 264 := by simp [raw264, htrTail256]
  have hcomb264 : (ptsToU64 (fb + 392#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsTo (fb + 400#64) .full trTail256) = ptsTo (fb + 392#64) .full raw264 := by
    have h := ptsTo_append (addr := fb + 392#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 rcCap)) (bs2 := trTail256) (by simp [htrTail256])
    rw [show (leBytes64 (BitVec.ofNat 64 rcCap)).length = 8 from rfl] at h
    simpa [raw264, ptsToU64, BitVec.add_assoc] using h.symm
  refine reaches_apply_sub (Entails.of_eq hcomb264) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsTo_eq_words264 (fb + 392#64) hraw264]; unfold Words264At
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw0_eq : word64OfBytesLE raw264 0 = BitVec.ofNat 64 rcCap := by
    dsimp only [raw264]; rw [AtomSep.word64OfBytesLE_append_leBytes64_zero]
  rw [hw0_eq]
  -- Prepare `fb+56..319`, `fb+1104..1151`, and open `SignalMessageOwn` for `0x1f4..0x2b0`!
  sep_rw [(by unfold IdentityKeyAt PublicKeyAt; exact Entails.rfl :
      IdentityKeyAt (fb + 56#64) .full trc.remoteIk ⊢ _)]
  sep_rw [(by unfold IdentityKeyAt PublicKeyAt; exact Entails.rfl :
      IdentityKeyAt (fb + 1104#64) .full trc.localIk ⊢ _)]
  sym_open_inv as ⟨_, _⟩
  refine reaches_forget_ptsTo (fb + 56#64) 32 (by sep_frame; exact Entails.rfl) hrem_bs32 ?_
  refine reaches_forget_ptsTo (fb + 1104#64) 32 (by sep_frame; exact Entails.rfl) hloc_bs32 ?_
  merge_seg (fb + 56#64) [32, 232]
  split_seg (fb + 56#64) [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16]
  sep_rw [(by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _)]
  sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  -- Combine `[fb+400, fb+416]` into 32B for `0x1f4: ldp q0, q1, [x20, #80]`!
  have h400_pair := ptsTo_pair128_eq (fb + 400#64)
    (word128OfBytesLE (raw264.drop 8) 0) (word128OfBytesLE (raw264.drop 24) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h400_pair
  refine reaches_apply_sub (Entails.of_eq h400_pair.symm) (by sep_frame; exact Entails.rfl) ?_
  -- `0x1f4..0x20c`: check `rcCap != -1`.
  sym_steps
  sym_branch hbr_tr_err
  · exfalso; exact ofNat64_add_one_ne_zero hrc_c63 (beq_iff_eq.mp hbr_tr_err)
  -- `0x210..0x2b0`: copy 264B `TripleRatchetOwn` `fb+392` -> `fb+56`, store `receiverPtr/counter/senderPtr/0`, setup `find_receiver_chain_key`!
  sym_steps to 0x2b0
  rw [ptsTo_pair128_eq (fb + 64#64), ptsTo_pair128_eq (fb + 96#64),
      ptsTo_pair128_eq (fb + 128#64), ptsTo_pair128_eq (fb + 160#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpack56 : (ptsToU64 (fb + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU128 (fb + 64#64) .full (word128OfBytesLE (raw264.drop 8) 0) ∗
      ptsToU128 (fb + 80#64) .full (word128OfBytesLE (raw264.drop 24) 0) ∗
      ptsToU128 (fb + 96#64) .full (word128OfBytesLE (raw264.drop 40) 0) ∗
      ptsToU128 (fb + 112#64) .full (word128OfBytesLE (raw264.drop 56) 0) ∗
      ptsToU128 (fb + 128#64) .full (word128OfBytesLE (raw264.drop 72) 0) ∗
      ptsToU128 (fb + 144#64) .full (word128OfBytesLE (raw264.drop 88) 0) ∗
      ptsToU128 (fb + 160#64) .full (word128OfBytesLE (raw264.drop 104) 0) ∗
      ptsToU128 (fb + 176#64) .full (word128OfBytesLE (raw264.drop 120) 0) ∗
      ptsToU128 (fb + 192#64) .full (word128OfBytesLE (raw264.drop 136) 0) ∗
      ptsToU128 (fb + 208#64) .full (word128OfBytesLE (raw264.drop 152) 0) ∗
      ptsToU128 (fb + 224#64) .full (word128OfBytesLE (raw264.drop 168) 0) ∗
      ptsToU128 (fb + 240#64) .full (word128OfBytesLE (raw264.drop 184) 0) ∗
      ptsToU128 (fb + 256#64) .full (word128OfBytesLE (raw264.drop 200) 0) ∗
      ptsToU128 (fb + 272#64) .full (word128OfBytesLE (raw264.drop 216) 0) ∗
      ptsToU128 (fb + 288#64) .full (word128OfBytesLE (raw264.drop 232) 0) ∗
      ptsToU128 (fb + 304#64) .full (word128OfBytesLE (raw264.drop 248) 0)) =
      (ptsToU64 (fb + 56#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsTo (fb + 64#64) .full trTail256) := by
    have h1 : ptsTo (fb + 56#64) .full raw264 = Words264At (fb + 56#64) raw264 :=
      ptsTo_eq_words264 (fb + 56#64) hraw264
    unfold Words264At at h1; rw [hw0_eq] at h1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    rw [← h1]
    have h2 := ptsTo_append (addr := fb + 56#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 rcCap)) (bs2 := trTail256) (by simp [htrTail256])
    rw [show (leBytes64 (BitVec.ofNat 64 rcCap)).length = 8 from rfl] at h2
    simpa [raw264, ptsToU64, BitVec.add_assoc] using h2
  refine reaches_apply_sub (Entails.of_eq hpack56) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp (ptsTo (fb + 64#64) .full trTail256)
      (ptsToU64 (fb + 64#64) .full rcBuf ∗
        ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcChs0.length) ∗
        OptSenderChainAt (fb + 80#64) .full trc.tr.ratchet.senderChain ∗
        ptsTo (fb + 184#64) .full (keyToBytes32 trc.tr.ratchet.rootKey) ∗
        ptsToU64 (fb + 216#64) .full (BitVec.ofNat 64 trc.tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (fb + 224#64) .full trc.tr.ratchet.previousCounter ∗
        ptsTo (fb + 228#64) .full trPad4 ∗
        RustVecU8Own m.Block (fb + 232#64) .full trc.tr.pqrState ∗
        IdentityKeyAt (fb + 256#64) .full trc.tr.localIdentityKey ∗
        IdentityKeyAt (fb + 288#64) .full trc.tr.remoteIdentityKey))
    (by sep_frame; exact Entails.rfl) ?_
  have htr56_rs : (ptsToU64 (fb + 56#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToU64 (fb + 64#64) .full rcBuf ∗
      ptsToU64 (fb + 72#64) .full (BitVec.ofNat 64 rcChs0.length) ∗
      (if rcCap = 0 then emp else ProtoChainSliceOwn m.Block rcBuf .full rcChs0 ∗
        ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * rcChs0.length)) (104 * (rcCap - rcChs0.length)) ∗
        m.Block rcBuf (104 * rcCap)) ∗
      OptSenderChainAt (fb + 80#64) .full trc.tr.ratchet.senderChain ∗
      ptsTo (fb + 184#64) .full (keyToBytes32 trc.tr.ratchet.rootKey) ∗
      ptsToU64 (fb + 216#64) .full (BitVec.ofNat 64 trc.tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (fb + 224#64) .full trc.tr.ratchet.previousCounter ∗
      ptsTo (fb + 228#64) .full trPad4) ⊢
      RatchetStateOwn m.Block (fb + 56#64) .full trc.tr.ratchet := by
    rw [ratchetStateOwn_eq_proto]
    unfold RatchetStateOwnProto VecProtoChainOwn
    refine Entails.trans ?_ (sepExists_intro _ trPad4)
    rw [pure_eq_emp ⟨bv64_add_bound hfb_bnd (by decide) (by decide), htrPad4⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rcCap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rcBuf))
    rw [pure_eq_emp ⟨bv64_add_bound hfb_bnd (by decide) (by decide), hrc_le, hrc_c63, hrc_104,
      hrc_nz, hrc_al, hrc_bnd⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_perm
  refine reaches_apply_sub htr56_rs (by sep_frame; exact Entails.rfl) ?_
  -- Forget dead `fb+392..655` -> `ptsToUninit (fb + 392) 40 ∗ ptsToUninit (fb + 432) 224` for `0x2b0: find_receiver_chain_key`!
  forget_u (fb + 392#64) 8
  refine reaches_forget_ptsTo (fb + 400#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
  forget_u (fb + 432#64) 16
  forget_u (fb + 448#64) 16
  forget_u (fb + 464#64) 16
  forget_u (fb + 480#64) 16
  forget_u (fb + 496#64) 16
  forget_u (fb + 512#64) 16
  forget_u (fb + 528#64) 16
  forget_u (fb + 544#64) 16
  forget_u (fb + 560#64) 16
  forget_u (fb + 576#64) 16
  forget_u (fb + 592#64) 16
  forget_u (fb + 608#64) 16
  forget_u (fb + 624#64) 16
  forget_u (fb + 640#64) 16
  merge_seg (fb + 392#64) [8, 32]
  merge_seg (fb + 432#64) [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  -- `0x2b0`: `ratchet_find_recv_ck_ok(x8 = fb+392, x0 = fb+56, x1 = smPtr+56)`.
  have hfind_call := deps.pext.ratchet_find_recv_ck_ok (fb + 392#64) (fb + 56#64)
    (smPtr + 0x38#64) .full dqSm trc.tr.ratchet sm.senderRatchetKey
  have h392_40 : (fb + 392#64).toNat + 40 ≤ 2 ^ 64 := bv64_add_bound hfb_bnd (by decide) (by decide)
  sym_call hfind_call
  have hsimd := simdCsEq_step' hsimd hcs
  rw [trc.hfind_none]; dsimp only [Except.toOption]
  sep_rw [(by unfold FindRecvChainKeyResultOwn; exact Entails.rfl :
      FindRecvChainKeyResultOwn (fb + 392#64) (some none) ⊢ _)]
  dsimp only
  sym_open_inv as ⟨findTail36, _, hfindTail36⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word32 (fb + 396#64) .full (n := 32) hfindTail36]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word64 (fb + 400#64) .full (n := 24) (by simp [hfindTail36])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word32 (fb + 408#64) .full (n := 20) (by simp [hfindTail36])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word32 (fb + 412#64) .full (n := 16) (by simp [hfindTail36])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [split_ptsTo_word128 (fb + 416#64) .full (n := 0) (by simp [hfindTail36]),
      show ((((findTail36.drop 4).drop 8).drop 4).drop 4).drop 16 = [] by simp [hfindTail36],
      ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd]
  -- `0x2b4..0x2bc -> 0x3a0..0x3c0 -> 0x4e0`!
  sym_steps to 0x4e0
  have htr56_pack : (RatchetStateOwn m.Block (fb + 56#64) .full trc.tr.ratchet ∗
      RustVecU8Own m.Block (fb + 232#64) .full trc.tr.pqrState ∗
      IdentityKeyAt (fb + 256#64) .full trc.tr.localIdentityKey ∗
      IdentityKeyAt (fb + 288#64) .full trc.tr.remoteIdentityKey) ⊢
      TripleRatchetOwn m.Block (fb + 56#64) .full trc.tr := by
    unfold TripleRatchetOwn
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
  have hcs_pack : (ptsTo (fb + 1248#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (fb + 1264#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
      ptsTo (fb + 1280#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
      ptsTo (fb + 1296#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
      ptsTo (fb + 1312#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
      ptsTo (fb + 1328#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      CalleeSavedStack fb rb0 := by
    unfold CalleeSavedStack; sep_perm
  refine reaches_apply_sub htr56_pack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hsm_repack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hcs_pack (by sep_frame; exact Entails.rfl) ?_
  forget_u fb 8
  merge_seg fb [8, 20]
  forget_u (fb + 392#64) 4
  forget_u (fb + 396#64) 4
  forget_u (fb + 400#64) 8
  forget_u (fb + 408#64) 4
  forget_u (fb + 412#64) 4
  forget_u (fb + 416#64) 16
  forget_u (fb + 656#64) 8
  forget_u (fb + 668#64) 1
  forget_u (fb + 704#64) 4
  forget_u (fb + 708#64) 2
  forget_u (fb + 752#64) 8
  forget_u (fb + 760#64) 1
  forget_u (fb + 944#64) 8
  forget_u (fb + 952#64) 1
  forget_u (fb + 1024#64) 16
  refine reaches_forget_ptsTo (fb + 1104#64) 32 (by sep_frame; exact Entails.rfl) (by simp [leBytes128]) ?_
  forget_u (fb + 1136#64) 16
  merge_seg (fb + 320#64) [72, 4, 4, 8, 4, 4, 16, 224, 8, 4, 1, 35, 4, 2, 42, 8, 1, 183, 8, 1, 71, 16, 64, 32, 16, 96]
  sep_rw [(by unfold CliHwStorageInv; exact Entails.rfl : CliHwStorageInv pl ⊢ _)]
  have hpqr_term : synProtocolOps.spqrRecvTerminates trc.tr.pqrState sm.pqRatchet := trc.hpqr_gr
  have hcp : synProtocolOps.callPhys = 5500000 := rfl
  have hcs_o : synProtocolOps.callSlots = 896 := rfl
  have hpc_bd : 6 * synProtocolOps.callPhys + synProtocolOps.consumeMkPhys + synProtocolOps.spqrRecvPhys +
      2 * mallocPhysCost 33 + mallocPhysCost 32 + mallocPhysCost sm.ciphertext.length ≤
      tryDecryptPhysCost synProtocolOps sm.ciphertext.length := by
    have h := bug11_tryDecrypt_budgets m sm.ciphertext.length
      (tryDecryptPhysCost synProtocolOps sm.ciphertext.length)
      (tryDecryptSlotsCost synProtocolOps sm.ciphertext.length) (Nat.le_refl _) (Nat.le_refl _)
    exact h.2.2.2.2.2.2.2.1
  have hsc_bd : 6 * synProtocolOps.callSlots + synProtocolOps.consumeMkSlots + synProtocolOps.spqrRecvSlots +
      2 * mallocSlotsCost 33 + mallocSlotsCost 32 + mallocSlotsCost sm.ciphertext.length ≤
      tryDecryptSlotsCost synProtocolOps sm.ciphertext.length := by
    have h := bug11_tryDecrypt_budgets m sm.ciphertext.length
      (tryDecryptPhysCost synProtocolOps sm.ciphertext.length)
      (tryDecryptSlotsCost synProtocolOps sm.ciphertext.length) (Nat.le_refl _) (Nat.le_refl _)
    exact h.2.2.2.2.2.2.2.2
  sym_bind_regs rb2
  have hsimd2' : SimdCsEq rb0 rb2 := by
    dsimp only [SimdCsEq, rb2]; exact hsimd
  refine Reaches.mono_pre ?_
    (stage2_dh_recv_only m abortPre deps rb0 rb2 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sd1 sdAfter sm smAddrs senderName senderDev32 recipientName
      recipientDev32 tape pt physAvail slotsAvail pa1 sa1 trc.tr trc.oldSc trc.rk1Bs trc.recvCk
      trc.rs2 trc.mkg trc.spqrOut trc.salt ⟨hsp_al, hsp_ge⟩
      ⟨hbud.1, hbud.2.1, hbud.2.2.1, hbud.2.2.2.1, hbud.2.2.2.2.1, hbud.2.2.2.2.2.1, hbud.2.2.2.2.2.2.1⟩
      rfl rfl hx0 rfl hx1 hx4 rfl rfl rfl rfl hsimd2'
      hsret48 hsender_nz hsm_nz hsm_al hsm_addrs hsname_le hser_s hser_r hsm_ser_lo hsm_ser_hi
      hsm_pqr_le hsm_ct_max hmsg_mt trc.hfind_none trc.hctr0 trc.hsc trc.hlen_le trc.hmaxj trc.hc1 trc.hrk1_32
      trc.hch_rs1 trc.hcmk trc.hmkg_seed trc.hpqr_len trc.hpqr_val hpqr_term trc.hspqr trc.hsalt
      trc.hmac trc.haes trc.hsd_eq (by omega) (by omega) (by omega) (by omega))
  have hmt32 : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x5)) = rb0.x5.truncate 32 := by
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
        BitVec.zero_or, trunc32_zext64]
  rw [hx2, hx3, hmt32]; dsimp only [fb, ptsToU64, ptsToU32]; sep_cancel

end BugInjection.Proofs.Computational.SynRatchet.Bug11TryDecrypt
