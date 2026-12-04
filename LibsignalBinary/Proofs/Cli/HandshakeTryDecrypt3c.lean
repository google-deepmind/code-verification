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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.Curve25519
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b

/-!
# `try_decrypt_with_state<Coins>` DH Step Stage 3.1 (`Cli.HandshakeTryDecrypt3c`)

Defines `DhStep1Frame` and `DhStep2Frame` and proves `dh_step_create_chain1` (`+0x4f8..+0x78c`:
`senderChain` check and first `RootKey::create_chain`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  emp ptsTo ptsTo_nil ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right sepImp_mp ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym rustNoAllocShimSpec_frameX16
  rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey KeyPair ChainKey
  SenderChain RatchetState TripleRatchet MessageType)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord messageTypeByte SignalProtocolErrorAnyOwn RustVecU8Own PublicKeyAt PrivateKeyAt
  IdentityKeyAt KeyPairAt ChainKeyAt OptSenderChainAt ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  VecProtoChainOwn RatchetStateOwn TripleRatchetOwn)
open LibsignalBinary.Proofs.Cli.Coins (
  coinsFillSym coinsDraw CoinsState coinsFillUninitSpec coins_fill_uninit_sym_ok)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn CreateChainResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom hrm_ctx_coins hrm_memcpy_uninit_ok pack_rustVecU8Own_full_exact)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure
  SimdCsEq simdCsEq_upd simdCsEq_v8_15 alloc_u8_pure memcpy_u8_pure reloc_optChainKey ofNat64_toNat)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalDhRatchetStep tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx speOwn_word0_ne_neg2 leBytes128_word128_exact TryDecSavedGprs)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a (try_decrypt_err_from_2e8 try_decrypt_err_from_2dc)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub trim_receiver_chains_loop)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (
  simdCsEq_call leBytes32_word32_eq leBytes64_word64_eq reaches_absorb_ptsTo list_len32_elems)

open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b (
  absorb_pts leBytes128_eq16 readSlice_16_eq readSlice16_pair_eq
  ptsTo_split_16_16 ptsTo_split_4_8_16_4 ptsTo_split_16_4_12 ptsTo_split_16_4_16_4
  cmn_neg2_false zext64_trunc32 idKey_ptsTo keyPair_ptsTo)
attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  ExtDepsProtocol1.publicKeySerializeSpec_frameX16 ExtDepsProtocol1.publicKeySerializeSpec_frameX30
  ExtDepsProtocol1.privateKeyDerivePubBytesSpec_frameX16 ExtDepsProtocol1.privateKeyDerivePubBytesSpec_frameX30
  ExtDepsProtocol3.rootKeyCreateChainSpec_frameX16 ExtDepsProtocol3.rootKeyCreateChainSpec_frameX30
  ExtDepsProtocol3.x25519Drop32CallSpec_frameX16 ExtDepsProtocol3.x25519Drop32CallSpec_frameX30
  ExtDepsProtocol3.chainKeyToPbSpec_frameX16 ExtDepsProtocol3.chainKeyToPbSpec_frameX30
  ExtDepsProtocol3.rawVecGrowOneSpec_frameX16 ExtDepsProtocol3.rawVecGrowOneSpec_frameX30

@[local simp] private theorem keyToBytes32_len (k) : (keyToBytes32 k).length = 32 := by simp [keyToBytes32]
@[local simp] private theorem leBytes128_len (w : BitVec 128) : (leBytes128 w).length = 16 := rfl

private theorem absorb_pts {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {bs : List (BitVec 8)} {P R : SepProp} (base p : BitVec 64) (m n : Nat) {post : BitVec 64 → SepProp}
    (hmn : m + n < 2 ^ 64) (hp : base + BitVec.ofNat 64 m = p)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsTo p .full bs) ∗ R) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit base (m + n) ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_absorb_ptsTo base p m n hmn hp hlen hperm hk

local syntax "r_abs" term:max term:max term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_absu" term:max term:max term:max term:max : tactic
local syntax "r_fgt" term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_fgtu" term:max term:max : tactic
local syntax "r_mrg" term:max term:max term:max term:max : tactic

macro_rules
  | `(tactic| r_abs $b $p $m $n ($hl)) =>
    `(tactic| refine absorb_pts $b $p $m $n (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_absu $b $p $m $n) =>
    `(tactic| refine absorb_pts $b $p $m $n (by decide) (by bv_omega) (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.writeSlice, Carbon.Pure.readSlice]) ?_)
  | `(tactic| r_fgt $p $n ($hl)) =>
    `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_fgtu $p $n) =>
    `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.writeSlice, Carbon.Pure.readSlice]) ?_)
  | `(tactic| r_mrg $b $q $m $n) =>
    `(tactic| refine reaches_merge_uninit $b $m $n (by decide) (by rw [show $b + BitVec.ofNat 64 $m = $q by bv_omega]; sep_frame; exact Entails.rfl) ?_)


/-! ## 2. Stage 3.1 (`+0x4f8..+0x78c`) & Stage 3.2 (`+0x78c..+0x9e4`) -/

@[expose] def DhStep1Frame (block : BitVec 64 → Nat → SepProp) (spF sretPtr receiverPtr senderPtr : BitVec 64)
    (msgW24 smCtr oldIdx : BitVec 32) (tr : TripleRatchet (List (BitVec 8)))
    (padRs rk1Bs : List (BitVec 8)) (recvCk : ChainKey) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x1c ∗ ptsToU32 (spF + 0x1c#64) .full msgW24 ∗
  ptsToU64 (spF + 0x20#64) .full receiverPtr ∗ ptsToU32 (spF + 0x28#64) .full smCtr ∗
  ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToU64 (spF + 0x30#64) .full senderPtr ∗
  VecProtoChainOwn block (spF + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
  ptsToUninit (spF + 0x50#64) 0x64 ∗ ptsToU32 (spF + 0xb4#64) .full oldIdx ∗
  ptsToUninit (spF + 0xb8#64) 0x20 ∗ ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (spF + 0xe0#64) .full tr.ratchet.previousCounter ∗ ptsTo (spF + 0xe4#64) .full padRs ∗
  RustVecU8Own block (spF + 0xe8#64) .full tr.pqrState ∗
  IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗
  IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
  ptsToUninit (spF + 0x140#64) 0x290 ∗ ChainKeyAt (spF + 0x3d0#64) .full recvCk ∗
  ptsToUninit (spF + 0x3f4#64) 0xac ∗ ptsTo (spF + 0x4a0#64) .full rk1Bs ∗
  ptsTo (spF + 0x4c0#64) .full (((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ++
    (keyToBytes32 recvCk.key).take 16) ∗
  ptsToUninit (spF + 0x4e0#64) 0xa0 ∗ TryDecSavedGprs spF rb0

@[expose] def DhStep2Frame (block : BitVec 64 → Nat → SepProp) (spF sretPtr receiverPtr senderPtr : BitVec 64)
    (msgW24 smCtr prevCtr : BitVec 32) (tr : TripleRatchet (List (BitVec 8)))
    (padRs rk2Bs : List (BitVec 8)) (newPub : PublicKey) (newPriv : PrivateKey)
    (recvCk sendCk : ChainKey) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x1c ∗ ptsToU32 (spF + 0x1c#64) .full msgW24 ∗
  ptsToU64 (spF + 0x20#64) .full receiverPtr ∗ ptsToU32 (spF + 0x28#64) .full smCtr ∗
  ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToU64 (spF + 0x30#64) .full senderPtr ∗
  VecProtoChainOwn block (spF + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
  ptsToUninit (spF + 0x50#64) 0x68 ∗ ptsTo (spF + 0xb8#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) ∗
  ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (spF + 0xe0#64) .full prevCtr ∗ ptsTo (spF + 0xe4#64) .full padRs ∗
  RustVecU8Own block (spF + 0xe8#64) .full tr.pqrState ∗
  IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗
  IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
  ptsToUninit (spF + 0x140#64) 0x290 ∗ ChainKeyAt (spF + 0x3d0#64) .full recvCk ∗
  ptsToUninit (spF + 0x3f4#64) 0x0c ∗ PublicKeyAt (spF + 0x400#64) .full newPub ∗
  PrivateKeyAt (spF + 0x420#64) .full newPriv ∗ ptsToUninit (spF + 0x440#64) 0x80 ∗
  ptsTo (spF + 0x4c0#64) .full (((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ++
    (keyToBytes32 recvCk.key).take 16) ∗
  ptsTo (spF + 0x4e0#64) .full (((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ++
    (keyToBytes32 sendCk.key).take 16) ∗
  ptsToUninit (spF + 0x500#64) 0x80 ∗ TryDecSavedGprs spF rb0

set_option maxHeartbeats 400000 in
private theorem dh_step_cc1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (rb0 rb rbC : MachineRegs) (sretPtr statePtr smPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1Bs : List (BitVec 8)) (recvCk : ChainKey) (Rest : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64)
    (hc_sp : rbC.sp = rb0.sp - 0x5e0#64) (hc_29 : rbC.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hc_19 : rbC.x19 = sretPtr) (hc_20 : rbC.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hc_21 : rbC.x21 = statePtr) (hc_22 : rbC.x22 = smPtr)
    (hc_23 : rbC.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hc_24 : rbC.x24 = rb.x24)
    (hc_25 : rbC.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hc_27 : rbC.x27 = (rb0.sp - 0x5e0#64) + 0x38#64) (hs1 : SimdCsEq rb0 rbC)
    (hk : ∀ (rb1 : MachineRegs), rk1Bs.length = 32 →
      rb1.sp = rb0.sp - 0x5e0#64 → rb1.x29 = (rb0.sp - 0x5e0#64) + 0x580#64 →
      rb1.x0 = (rb0.sp - 0x5e0#64) + 0x190#64 → rb1.x1 = 32#64 → rb1.x19 = sretPtr →
      rb1.x20 = (rb0.sp - 0x5e0#64) + 0x140#64 → rb1.x21 = statePtr → rb1.x22 = smPtr →
      rb1.x23 = (rb0.sp - 0x5e0#64) + 0x500#64 → rb1.x25 = (rb0.sp - 0x5e0#64) + 0x190#64 →
      rb1.x26 = (rb0.sp - 0x5e0#64) + 0x3d0#64 → rb1.x27 = (rb0.sp - 0x5e0#64) + 0x38#64 →
      leBytes32 (rb1.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4 →
      SimdCsEq rb0 rb1 →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x78c#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x5e0#64)
          (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
          ptsToUninit (rb0.sp - 0x5e0#64) 0x1c ∗
          ptsToU32 ((rb0.sp - 0x5e0#64) + 0x1c#64) .full (rb.x24.truncate 32) ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x50#64) 0x64 ∗
          ptsToU32 ((rb0.sp - 0x5e0#64) + 0xb4#64) .full oldSc.chainKey.index ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0xb8#64) 0x20 ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x140#64) 0x290 ∗
          ChainKeyAt ((rb0.sp - 0x5e0#64) + 0x3d0#64) .full recvCk ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x3f4#64) 0xac ∗
          ptsTo ((rb0.sp - 0x5e0#64) + 0x4a0#64) .full rk1Bs ∗
          ptsTo ((rb0.sp - 0x5e0#64) + 0x4c0#64) .full
            (((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ++
              (keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x4e0#64) 0xa0 ∗ Rest) RetPost) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x540#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow (rb0.sp - 0x5e0#64)
        (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
        ptsToUninit (rb0.sp - 0x5e0#64) 0x20 ∗
        ptsToU32 ((rb0.sp - 0x5e0#64) + 0x50#64) .full 1#32 ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0x54#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0x74#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.take 16) ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0x84#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.drop 16) ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0x94#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
        ptsToU32 ((rb0.sp - 0x5e0#64) + 0xb4#64) .full oldSc.chainKey.index ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0xb8#64) .full
          (Carbon.Pure.writeSlice ((keyToBytes32 tr.ratchet.rootKey).take 16) 0 (leBytes128 0#128)) ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0xc8#64) .full
          (Carbon.Pure.writeSlice ((keyToBytes32 tr.ratchet.rootKey).drop 16) 0 (leBytes128 0#128)) ∗
        ptsToUninit ((rb0.sp - 0x5e0#64) + 0x140#64) 0x50 ∗
        CreateChainResultOwn m.Block ((rb0.sp - 0x5e0#64) + 0x190#64) .full (.ok (rk1Bs, recvCk)) ∗
        ptsToUninit ((rb0.sp - 0x5e0#64) + 0x1d8#64) 0x1b8 ∗
        PrivateKeyAt ((rb0.sp - 0x5e0#64) + 0x390#64) .full oldSc.ratchetKey.privateKey ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0x3b0#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToUninit ((rb0.sp - 0x5e0#64) + 0x3d0#64) 0x1b0 ∗ Rest) RetPost := by
  let spF := rb0.sp - 0x5e0#64
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hsk32 := oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := keyToBytes32_len _
  have hrC : rbC =
      { rbC with
        sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64,
        x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x24 := rb.x24,
        x25 := spF + 0x190#64, x27 := spF + 0x38#64 } := by
    cases rbC; dsimp only at hc_sp hc_29 hc_19 hc_20 hc_21 hc_22 hc_23 hc_24 hc_25 hc_27 ⊢
    rw [hc_sp, hc_29, hc_19, hc_20, hc_21, hc_22, hc_23, hc_24, hc_25, hc_27]
  conv => enter [3, 2, 1, 1]; rw [hrC]
  dsimp only [CreateChainResultOwn, ChainKeyAt, PrivateKeyAt]; sym_open_inv as ⟨_, hrk1, _, _⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck32 : (keyToBytes32 recvCk.key).length = 32 := keyToBytes32_len _
  rw [ptsTo_split_4_8_16_4 (spF + 0x194#64) .full rk1Bs hrk1 (by bv_omega),
      ptsTo_split_16_4_12 (spF + 0x1b4#64) .full (keyToBytes32 recvCk.key) hck32 (by bv_omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmerge_1c8 : (ptsTo (spF + 0x1c8#64) .full ((keyToBytes32 recvCk.key).drop 20) ∗
      ptsToU32 (spF + 0x1d4#64) .full recvCk.index) =
      ptsTo (spF + 0x1c8#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) := by
    dsimp only [ptsToU32]
    have s := (ptsTo_append (addr := spF + 0x1c8#64) (dq := .full) (bs1 := (keyToBytes32 recvCk.key).drop 20) (bs2 := leBytes32 recvCk.index) (by simp)).symm
    rw [show ((keyToBytes32 recvCk.key).drop 20).length = 12 by simp, show (spF + 0x1c8#64) + 12#64 = spF + 0x1d4#64 by bv_omega] at s; exact s
  refine reaches_apply_sub (Entails.of_eq hmerge_1c8) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x788; r_fgtu (spF + 0x190#64) 4
  r_abs (spF + 0x190#64) (spF + 0x194#64) 4 4 (simp [hrk1])
  r_abs (spF + 0x190#64) (spF + 0x198#64) 8 8 (simp [hrk1])
  r_abs (spF + 0x190#64) (spF + 0x1a0#64) 16 16 (simp [hrk1])
  sym_steps to 0x78c; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, hrk1, hck32])])
  (repeat rw [readSlice_16_eq (by simp [hrk1, hck32])])
  (repeat rw [leBytes64_word64_eq (by simp [Carbon.Pure.readSlice, hrk1])])
  (repeat rw [leBytes32_word32_eq (by simp [Carbon.Pure.readSlice, hrk1, hck32])])
  simp only [Carbon.Pure.readSlice, List.drop_zero, List.take_take, Nat.min_self]
  sym_bind_regs rb1
  have hw28 : leBytes32 (rb1.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4 := by
    dsimp only [rb1]; rw [zext64_trunc32, leBytes32_word32_eq (by simp [hck32])]
    simp only [List.drop_zero, List.take_take, Nat.min_self]
  have hpack_rk1 : (ptsTo (spF + 0x4a0#64) .full (rk1Bs.take 4) ∗ ptsTo (spF + 0x4a4#64) .full ((rk1Bs.drop 4).take 8) ∗
      ptsTo (spF + 0x4ac#64) .full ((rk1Bs.drop 12).take 16) ∗ ptsTo (spF + 0x4bc#64) .full (rk1Bs.drop 28)) ⊢
      ptsTo (spF + 0x4a0#64) .full rk1Bs := by
    rw [ptsTo_split_4_8_16_4 (spF + 0x4a0#64) .full rk1Bs hrk1 (by bv_omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hpack_ck : (ptsTo (spF + 0x3d0#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
      ptsTo (spF + 0x3e0#64) .full (((keyToBytes32 recvCk.key).drop 16).take 4) ∗
      ptsTo (spF + 0x3e4#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index)) ⊢
      ChainKeyAt (spF + 0x3d0#64) .full recvCk := by
    dsimp only [ChainKeyAt, ptsToU32]
    have s := ptsTo_append (addr := spF + 0x3e4#64) (dq := .full) (bs1 := (keyToBytes32 recvCk.key).drop 20) (bs2 := leBytes32 recvCk.index) (by simp)
    rw [show ((keyToBytes32 recvCk.key).drop 20).length = 12 by simp, show (spF + 0x3e4#64) + 12#64 = spF + 0x3f0#64 by bv_omega] at s
    rw [s, pure_eq_emp (by bv_omega), emp_sepConj, ptsTo_split_16_4_12 (spF + 0x3d0#64) .full (keyToBytes32 recvCk.key) hck32 (by bv_omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hpack_rk1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_ck (by sep_frame; exact Entails.rfl) ?_
  r_fgtu (spF + 0x50#64) 4
  r_abs (spF + 0x50#64) (spF + 0x54#64) 4 32 (exact oldSc.ratchetKey.publicKey.bytes.toList_length)
  r_abs (spF + 0x50#64) (spF + 0x74#64) 36 16 (simp [hsk32]); r_abs (spF + 0x50#64) (spF + 0x84#64) 52 16 (simp [hsk32])
  r_absu (spF + 0x50#64) (spF + 0x94#64) 68 32
  r_fgt (spF + 0xb8#64) 16 (simp [Carbon.Pure.writeSlice])
  r_abs (spF + 0xb8#64) (spF + 0xc8#64) 16 16 (simp [Carbon.Pure.writeSlice])
  r_absu (spF + 0x140#64) (spF + 0x190#64) 0x50 32
  r_abs (spF + 0x140#64) (spF + 0x1b0#64) 0x70 4 (simp [hrk1]); r_abs (spF + 0x140#64) (spF + 0x1b4#64) 0x74 16 (simp [hck32])
  r_abs (spF + 0x140#64) (spF + 0x1c4#64) 0x84 4 (simp [hck32]); r_abs (spF + 0x140#64) (spF + 0x1c8#64) 0x88 16 (simp [hck32])
  r_mrg (spF + 0x140#64) (spF + 0x1d8#64) 0x98 0x1b8
  r_abs (spF + 0x140#64) (spF + 0x390#64) 0x250 32 (exact hsk32); r_abs (spF + 0x140#64) (spF + 0x3b0#64) 0x270 32 (exact hrk32)
  r_abs (spF + 0x3f4#64) (spF + 0x400#64) 0xc 16 (simp [hck32]); r_mrg (spF + 0x3f4#64) (spF + 0x410#64) 0x1c 0x30
  r_abs (spF + 0x3f4#64) (spF + 0x440#64) 0x4c 16 (simp [hck32]); r_mrg (spF + 0x3f4#64) (spF + 0x450#64) 0x5c 0x50
  r_abs (spF + 0x4e0#64) (spF + 0x500#64) 0x20 16 (simp [hrk1]); r_mrg (spF + 0x4e0#64) (spF + 0x510#64) 0x30 0x70
  refine Reaches.mono_pre ?_ (hk rb1 hrk1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hw28 (simdCsEq_v8_15 hs1))
  sep_frame

set_option maxHeartbeats 400000 in
private theorem dh_step_cc1_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (pa1 sa1 : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rbC : MachineRegs) (sretPtr receiverPtr senderPtr : BitVec 64) (smCtr : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (err1 : CryptoGames.LibsignalSession.SignalProtocolError) (padRs : List (BitVec 8))
    (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (_hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpadRs : padRs.length = 4)
    (hc_sp : rbC.sp = rb0.sp - 0x5e0#64) (hc_19 : rbC.x19 = sretPtr)
    (hc_20 : rbC.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hc_25 : rbC.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hs1 : SimdCsEq rb0 rbC)
    (hpost : ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
      (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa1 sa1 ∗ KeepPayload)) ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x540#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x20 ∗ ptsToU64 (spF + 0x20#64) .full receiverPtr ∗
        ptsToU32 (spF + 0x28#64) .full smCtr ∗ ptsToUninit (spF + 0x2c#64) 4 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToU32 (spF + 0x50#64) .full 1#32 ∗
        ptsTo (spF + 0x54#64) .full oldSc.ratchetKey.publicKey.bytes.toList ∗
        ptsTo (spF + 0x74#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.take 16) ∗
        ptsTo (spF + 0x84#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.drop 16) ∗
        ptsTo (spF + 0x94#64) .full (keyToBytes32 oldSc.chainKey.key) ∗
        ptsToU32 (spF + 0xb4#64) .full oldSc.chainKey.index ∗
        ptsTo (spF + 0xb8#64) .full (Carbon.Pure.writeSlice ((keyToBytes32 tr.ratchet.rootKey).take 16) 0 (leBytes128 0#128)) ∗
        ptsTo (spF + 0xc8#64) .full (Carbon.Pure.writeSlice ((keyToBytes32 tr.ratchet.rootKey).drop 16) 0 (leBytes128 0#128)) ∗
        ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (spF + 0xe0#64) .full tr.ratchet.previousCounter ∗ ptsTo (spF + 0xe4#64) .full padRs ∗
        RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
        IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (spF + 0x140#64) 0x50 ∗
        CreateChainResultOwn m.Block (spF + 0x190#64) .full (.error err1) ∗
        ptsToUninit (spF + 0x1d8#64) 0x1b8 ∗
        PrivateKeyAt (spF + 0x390#64) .full oldSc.ratchetKey.privateKey ∗
        ptsTo (spF + 0x3b0#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToUninit (spF + 0x3d0#64) 0x1b0 ∗
        TryDecSavedGprs spF rb0 ∗ m.Heap pa1 sa1 ∗ KeepPayload) RetPost := by
  intro spF innerNeed; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hsk32 := oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := keyToBytes32_len _
  have hrC : rbC = { rbC with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x25 := spF + 0x190#64 } := by
    cases rbC; dsimp only at hc_sp hc_19 hc_20 hc_25 ⊢; rw [hc_sp, hc_19, hc_20, hc_25]
  conv => enter [3, 2, 1, 1]; rw [hrC]
  refine reaches_apply_sub (idKey_ptsTo (spF + 0x100#64) tr.localIdentityKey) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (idKey_ptsTo (spF + 0x120#64) tr.remoteIdentityKey) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [CreateChainResultOwn, PrivateKeyAt]
  sym_open_inv as ⟨pad4, tail16, _, hpad4, htail16, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (speOwn_word0_ne_neg2 (src := spF + 0x198#64) (dst := sretPtr) hsret48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, tail40, ht40, hw_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsTo_split_16_4_16_4 (spF + 0x1a0#64) .full tail40 ht40 (by bv_omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x570; sym_branch hb
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, ht40])])
    (repeat rw [readSlice_16_eq (by simp [ht40])])
    sym_bind_regs rbE
    have hw28 : leBytes32 (rbE.x28.truncate 32) = (tail40.drop 16).take 4 := by
      dsimp only [rbE]; rw [zext64_trunc32, Carbon.Pure.readSlice_zero_exact (by simp [ht40]),
        leBytes32_word32_eq (by simp [ht40]), List.drop_zero, List.take_of_length_le (by simp [ht40])]
    have hw8 : leBytes32 (rbE.x8.truncate 32) = tail40.drop 36 := by
      dsimp only [rbE]; rw [zext64_trunc32, Carbon.Pure.readSlice_zero_exact (by simp [ht40]),
        leBytes32_word32_eq (by simp [ht40]), List.drop_zero, List.take_of_length_le (by simp [ht40])]
    r_absu spF (spF + 0x20#64) 0x20 8; r_absu spF (spF + 0x28#64) 0x28 4
    r_mrg spF (spF + 0x2c#64) 0x2c 4; r_absu spF (spF + 0x30#64) 0x30 8; r_fgtu (spF + 0x50#64) 4
    r_abs (spF + 0x50#64) (spF + 0x54#64) 4 32 (exact oldSc.ratchetKey.publicKey.bytes.toList_length)
    r_abs (spF + 0x50#64) (spF + 0x74#64) 36 16 (simp [hsk32]); r_abs (spF + 0x50#64) (spF + 0x84#64) 52 16 (simp [hsk32])
    r_absu (spF + 0x50#64) (spF + 0x94#64) 68 32; r_absu (spF + 0x50#64) (spF + 0xb4#64) 100 4
    r_abs (spF + 0x50#64) (spF + 0xb8#64) 104 16 (simp [Carbon.Pure.writeSlice])
    r_abs (spF + 0x50#64) (spF + 0xc8#64) 120 16 (simp [Carbon.Pure.writeSlice])
    r_absu (spF + 0x50#64) (spF + 0xd8#64) 136 8; r_absu (spF + 0x50#64) (spF + 0xe0#64) 144 4
    r_abs (spF + 0x50#64) (spF + 0xe4#64) 148 4 (exact hpadRs)
    refine reaches_forget_ptsTo (spF + 0x100#64) 32 (by sep_frame; exact Entails.rfl) tr.localIdentityKey.publicKey.bytes.toList_length ?_
    r_abs (spF + 0x100#64) (spF + 0x120#64) 32 32 (exact tr.remoteIdentityKey.publicKey.bytes.toList_length)
    r_mrg (spF + 0x100#64) (spF + 0x140#64) 64 0x50
    r_absu (spF + 0x100#64) (spF + 0x190#64) 0x90 4; r_abs (spF + 0x100#64) (spF + 0x194#64) 0x94 4 (exact hpad4)
    r_absu (spF + 0x100#64) (spF + 0x198#64) 0x98 8; r_abs (spF + 0x100#64) (spF + 0x1a0#64) 0xa0 16 (simp [ht40])
    r_abs (spF + 0x100#64) (spF + 0x1b0#64) 0xb0 4 (simp [ht40]); r_abs (spF + 0x100#64) (spF + 0x1b4#64) 0xb4 16 (simp [ht40])
    r_abs (spF + 0x100#64) (spF + 0x1c4#64) 0xc4 4 (simp [ht40]); r_abs (spF + 0x100#64) (spF + 0x1c8#64) 0xc8 16 (exact htail16)
    r_mrg (spF + 0x100#64) (spF + 0x1d8#64) 0xd8 0xd8
    r_abs (spF + 0x2d0#64) (spF + 0x390#64) 0xc0 32 (exact hsk32); r_abs (spF + 0x2d0#64) (spF + 0x3b0#64) 0xe0 32 (exact hrk32)
    r_mrg (spF + 0x2d0#64) (spF + 0x3d0#64) 0x100 0x1b0
    refine Reaches.mono_post hpost ?_
    refine Reaches.mono_pre ?_
      (try_decrypt_err_from_2e8 m pops pa1 sa1 hpl hctx hcode hrt hm rb0 rbE sretPtr w0 tail40
        (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState KeepPayload
        hsp_bound hsp_al hsret48 ht40 rfl rfl rfl rfl rfl rfl hw28 hw8 (simdCsEq_v8_15 hs1))
    sep_frame
  · exact False.elim (cmn_neg2_false hw_ne hb)

set_option maxHeartbeats 400000 in
theorem dh_step_create_chain1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa sa : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (rb0 rb : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk : PublicKey) (smCtr : BitVec 32) (msgType : MessageType)
    (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa_call : pops.callPhys ≤ pa) (hsa_call : pops.callSlots ≤ sa)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx29 : rb.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hx11 : rb.x11 = (rb0.sp - 0x5e0#64) + 0x2c0#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx21 : rb.x21 = statePtr)
    (hx23 : rb.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hx24 : rb.x24.truncate 8 = messageTypeByte msgType)
    (hx25 : rb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx26 : rb.x26 = smPtr)
    (hx27 : rb.x27 = (rb0.sp - 0x5e0#64) + 0x38#64) (hsimd : SimdCsEq rb0 rb)
    (herr_post : ∀ pa' sa', pa - pops.callPhys ≤ pa' → sa - pops.callSlots ≤ sa' →
      (tr.ratchet.senderChain = none ∨ ∃ oldSc err1, tr.ratchet.senderChain = some oldSc ∧
        pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) theirEk oldSc.ratchetKey.privateKey = .error err1) →
      ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗
          (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ KeepFrame))) ⊢ RetPost pc')
    (hk_ok : ∀ (oldSc : SenderChain) (rk1Bs : List (BitVec 8)) (recvCk : ChainKey)
        (padRs : List (BitVec 8)) (pa1 sa1 : Nat) (rb1 : MachineRegs),
      tr.ratchet.senderChain = some oldSc →
      pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) theirEk oldSc.ratchetKey.privateKey = .ok (rk1Bs, recvCk) →
      rk1Bs.length = 32 → padRs.length = 4 → pa - pops.callPhys ≤ pa1 → sa - pops.callSlots ≤ sa1 →
      rb1.sp = rb0.sp - 0x5e0#64 → rb1.x29 = (rb0.sp - 0x5e0#64) + 0x580#64 →
      rb1.x0 = (rb0.sp - 0x5e0#64) + 0x190#64 → rb1.x1 = 32#64 → rb1.x19 = sretPtr →
      rb1.x20 = (rb0.sp - 0x5e0#64) + 0x140#64 → rb1.x21 = statePtr → rb1.x22 = smPtr →
      rb1.x23 = (rb0.sp - 0x5e0#64) + 0x500#64 → rb1.x25 = (rb0.sp - 0x5e0#64) + 0x190#64 →
      rb1.x26 = (rb0.sp - 0x5e0#64) + 0x3d0#64 → rb1.x27 = (rb0.sp - 0x5e0#64) + 0x38#64 →
      leBytes32 (rb1.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4 → SimdCsEq rb0 rb1 →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x78c#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x5e0#64)
          (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
          DhStep1Frame m.Block (rb0.sp - 0x5e0#64) sretPtr receiverPtr senderPtr
            (rb.x24.truncate 32) smCtr oldSc.chainKey.index tr padRs rk1Bs recvCk rb0 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ m.Heap pa1 sa1 ∗ KeepFrame) RetPost) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x4f8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x20 ∗ ptsToU64 (spF + 0x20#64) .full receiverPtr ∗
        ptsToU32 (spF + 0x28#64) .full smCtr ∗ ptsToUninit (spF + 0x2c#64) 4 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗
        ptsToUninit (spF + 0x140#64) 0x440 ∗ TryDecSavedGprs spF rb0 ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ m.Heap pa sa ∗ KeepFrame) RetPost := by
  intro spF innerNeed; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven53c := hpl.no_veneers tryDecryptWithStateAtom.id 0x53c
  have hr : rb =
      { rb with
        sp := spF, x29 := spF + 0x580#64, x11 := spF + 0x2c0#64, x19 := sretPtr,
        x20 := spF + 0x140#64, x21 := statePtr, x23 := spF + 0x500#64, x25 := spF + 0x190#64,
        x26 := smPtr, x27 := spF + 0x38#64 } := by
    cases rb; dsimp only at hsp hx29 hx11 hx19 hx20 hx21 hx23 hx25 hx26 hx27 ⊢
    rw [hsp, hx29, hx11, hx19, hx20, hx21, hx23, hx25, hx26, hx27]
  conv => enter [3, 2, 1, 1]; rw [hr]
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  sym_open_inv as ⟨padRs, _, _, hpadRs⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  cases hsc : tr.ratchet.senderChain with
  | none =>
    refine reaches_apply_sub (idKey_ptsTo (spF + 0x100#64) tr.localIdentityKey) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (idKey_ptsTo (spF + 0x120#64) tr.remoteIdentityKey) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [OptSenderChainAt]; sym_open_inv as ⟨tail100, _, htail100⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x2dc; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_bind_regs rbE
    r_absu spF (spF + 0x20#64) 0x20 8; r_absu spF (spF + 0x28#64) 0x28 4
    r_mrg spF (spF + 0x2c#64) 0x2c 4; r_absu spF (spF + 0x30#64) 0x30 8; r_fgtu (spF + 0x50#64) 4
    r_abs (spF + 0x50#64) (spF + 0x54#64) 4 100 (exact htail100); r_absu (spF + 0x50#64) (spF + 0xb8#64) 104 32
    r_absu (spF + 0x50#64) (spF + 0xd8#64) 136 8; r_absu (spF + 0x50#64) (spF + 0xe0#64) 144 4
    r_abs (spF + 0x50#64) (spF + 0xe4#64) 148 4 (exact hpadRs)
    refine reaches_forget_ptsTo (spF + 0x100#64) 32 (by sep_frame; exact Entails.rfl) tr.localIdentityKey.publicKey.bytes.toList_length ?_
    r_abs (spF + 0x100#64) (spF + 0x120#64) 32 32 (exact tr.remoteIdentityKey.publicKey.bytes.toList_length)
    r_mrg (spF + 0x100#64) (spF + 0x140#64) 64 0x180
    r_absu (spF + 0x100#64) (spF + 0x2c0#64) 0x1c0 8; r_absu (spF + 0x100#64) (spF + 0x2c8#64) 0x1c8 8
    r_mrg (spF + 0x100#64) (spF + 0x2d0#64) 0x1d0 0x2b0
    refine Reaches.mono_post (herr_post pa sa (Nat.sub_le _ _) (Nat.sub_le _ _) (Or.inl hsc)) ?_
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbE ∗ StackBelow spF innerNeed ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x38 ∗ VecProtoChainOwn m.Block (spF + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (spF + 0x50#64) 0x98 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
        ptsToUninit (spF + 0x100#64) 0x480 ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗
        (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ KeepFrame)) (by sep_frame) ?_
    exact try_decrypt_err_from_2dc m pops pa sa hpl hctx hcode hrt hm rb0 rbE sretPtr
      (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ KeepFrame)
      hsp_bound hsp_al hsret48 rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl)
  | some oldSc =>
    dsimp only [OptSenderChainAt, ChainKeyAt]
    sym_open_inv as ⟨_, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (keyPair_ptsTo (spF + 0x54#64) oldSc.ratchetKey) (by sep_frame; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hsk32 := oldSc.ratchetKey.privateKey.bytes.toList_length
    have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := keyToBytes32_len _
    rw [ptsTo_split_16_16 (spF + 0x74#64) .full oldSc.ratchetKey.privateKey.bytes.toList hsk32 (by bv_omega),
        ptsTo_split_16_16 (spF + 0xb8#64) .full (keyToBytes32 tr.ratchet.rootKey) hrk32 (by bv_omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x53c; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, hsk32, hrk32])]); rw [readSlice16_pair_eq hsk32, readSlice16_pair_eq hrk32]
    have hpack_sk : ptsTo (spF + 0x390#64) .full oldSc.ratchetKey.privateKey.bytes.toList ⊢
        PrivateKeyAt (spF + 0x390#64) .full oldSc.ratchetKey.privateKey := by
      dsimp only [PrivateKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hpack_sk (by sep_frame; exact Entails.rfl) ?_
    have hsplit_190 : ptsToUninit (spF + 0x140#64) 0x250 =
        (ptsToUninit (spF + 0x140#64) 0x50 ∗ ptsToUninit (spF + 0x190#64) 72 ∗ ptsToUninit (spF + 0x1d8#64) 0x1b8) := by
      have s1 := ptsToUninit_add (addr := spF + 0x140#64) (m := 0x50) (n := 0x200) (by decide)
      have s2 := ptsToUninit_add (addr := spF + 0x190#64) (m := 72) (n := 0x1b8) (by decide)
      rw [show (spF + 0x140#64) + BitVec.ofNat 64 0x50 = spF + 0x190#64 by bv_omega] at s1
      rw [show (spF + 0x190#64) + BitVec.ofNat 64 72 = spF + 0x1d8#64 by bv_omega] at s2
      rw [show (0x250 : Nat) = 0x50 + 0x200 from rfl, s1, show (0x200 : Nat) = 72 + 0x1b8 from rfl, s2]
    sep_rw [Entails.of_eq hsplit_190]
    have hrk_nz : spF + 0x3b0#64 ≠ 0#64 := by intro h0; have := congrArg BitVec.toNat h0; bv_omega
    have hsret_al4 : (spF + 0x190#64).toNat % 4 = 0 := by bv_omega
    sym_call (pext.root_key_create_chain_ok (spF + 0x190#64) (spF + 0x3b0#64) (smPtr + 0x38#64) (spF + 0x390#64)
      .full dqSm .full (keyToBytes32 tr.ratchet.rootKey) theirEk oldSc.ratchetKey.privateKey pa sa)
    have hcs1 := ‹CalleeSavedPreserved _ _›
    have hs1 := simdCsEq_call (simdCsEq_v8_15 hsimd) hcs1
    sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
    cases hc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | error err1 =>
      sym_bind_regs rbC
      refine Reaches.mono_pre ?_
        (dh_step_cc1_err m pops pa1 sa1 hpl hctx hcode hrt hm rb0 rbC sretPtr receiverPtr senderPtr smCtr
          tr oldSc err1 padRs (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ KeepFrame) RetPost
          hsp_bound hsp_al hsp_top hsret48 hpadRs rfl rfl rfl rfl hs1
          (herr_post pa1 sa1 hpa1 hsa1 (Or.inr ⟨oldSc, err1, hsc, hc1⟩)))
      sep_frame
    | ok p1 =>
      rcases p1 with ⟨rk1Bs, recvCk⟩; sym_bind_regs rbC
      refine Reaches.mono_pre ?_
        (dh_step_cc1_ok m pops hcode rb0 rb rbC sretPtr statePtr smPtr tr oldSc rk1Bs recvCk
          (ptsToUninit sretPtr 48 ∗ ptsToU64 (spF + 0x20#64) .full receiverPtr ∗
            ptsToU32 (spF + 0x28#64) .full smCtr ∗ ptsToUninit (spF + 0x2c#64) 4 ∗
            ptsToU64 (spF + 0x30#64) .full senderPtr ∗
            VecProtoChainOwn m.Block (spF + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
            ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
            ptsToU32 (spF + 0xe0#64) .full tr.ratchet.previousCounter ∗
            ptsTo (spF + 0xe4#64) .full padRs ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
            IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗
            IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
            TryDecSavedGprs spF rb0 ∗ PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ m.Heap pa1 sa1 ∗ KeepFrame)
          RetPost hsp_al hsp_top rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs1 ?_)
      · sep_frame
      · intro rb1 hrk1 h1_sp h1_29 h1_0 h1_1 h1_19 h1_20 h1_21 h1_22 h1_23 h1_25 h1_26 h1_27 hw28 hs1'
        refine Reaches.mono_pre ?_
          (hk_ok oldSc rk1Bs recvCk padRs pa1 sa1 rb1 hsc hc1 hrk1 hpadRs hpa1 hsa1
            h1_sp h1_29 h1_0 h1_1 h1_19 h1_20 h1_21 h1_22 h1_23 h1_25 h1_26 h1_27 hw28 hs1')
        dsimp only [DhStep1Frame]; sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3c
