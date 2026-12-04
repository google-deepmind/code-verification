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
public import LibsignalBinary.Specifications.Curve25519 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3c -- proof-setup: allow-public-import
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
# `try_decrypt_with_state<Coins>` DH Step Stage 3.2 (`Cli.HandshakeTryDecrypt3d`)

Proves `dh_step_clamp_and_chain2` (`+0x78c..+0x9e4`: `signal_session_coins_fill`, X25519 scalar
clamping, public-key derivation, zeroize drop, second `RootKey::create_chain`, and `PublicKey`
serialization) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3d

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
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  hrm_coins_fill_uninit_drop_ok absorb_pts leBytes128_eq16 leBytes128_ldp_stp_32 readSlice_16_eq
  ptsTo_split_4_8_16_4 ptsTo_split_16_4_12 ptsTo_split_16_4_16_4 ptsTo_split_1_15_15_1
  cmn_neg2_false zext64_trunc32 pubKey_ptsTo idKey_ptsTo reaches_pack_clamp
  prevCtr_sub_eq coinsDraw_32_eq publicKey_serialize_len)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3c (DhStep1Frame DhStep2Frame)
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



@[expose] def dhClampPriv (tape : List (BitVec 8)) (h : 32 ≤ tape.length) : PrivateKey :=
  ⟨clampScalar ⟨tape.take 32, by simp [h]⟩⟩

@[expose] def dhClampPub (tape : List (BitVec 8)) (h : 32 ≤ tape.length) : PublicKey :=
  ⟨⟨x25519Pubkey (dhClampPriv tape h).bytes.toList, hs_x25519Pubkey_len _⟩⟩

@[expose] def dhPrevCtr (idx : BitVec 32) : BitVec 32 :=
  if idx == 0#32 then 0#32 else idx - 1#32

set_option maxHeartbeats 400000 in
private theorem dh_step_cc2_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (pa2 sa2 : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rbC : MachineRegs) (sretPtr receiverPtr senderPtr : BitVec 64)
    (msgW24 smCtr oldIdx : BitVec 32) (tr : TripleRatchet (List (BitVec 8)))
    (recvCk : ChainKey) (newPub : PublicKey) (newPriv : PrivateKey)
    (err2 : CryptoGames.LibsignalSession.SignalProtocolError) (padRs rk1Bs : List (BitVec 8))
    (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (_hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrk1 : rk1Bs.length = 32) (hpadRs : padRs.length = 4)
    (hc_sp : rbC.sp = rb0.sp - 0x5e0#64) (hc_19 : rbC.x19 = sretPtr)
    (hc_20 : rbC.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hc_25 : rbC.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hs_cc2 : SimdCsEq rb0 rbC)
    (hpost : ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
      (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa2 sa2 ∗ KeepPayload)) ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x7e8#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x1c ∗ ptsToU32 (spF + 0x1c#64) .full msgW24 ∗
        ptsToU64 (spF + 0x20#64) .full receiverPtr ∗ ptsToU32 (spF + 0x28#64) .full smCtr ∗
        ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToU64 (spF + 0x30#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (spF + 0x50#64) 0x64 ∗ ptsToU32 (spF + 0xb4#64) .full oldIdx ∗
        ptsToUninit (spF + 0xb8#64) 0x20 ∗
        ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (spF + 0xe0#64) .full tr.ratchet.previousCounter ∗ ptsTo (spF + 0xe4#64) .full padRs ∗
        RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
        IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (spF + 0x140#64) 0x50 ∗
        CreateChainResultOwn m.Block (spF + 0x190#64) .full (.error err2) ∗
        ptsToUninit (spF + 0x1d8#64) 0x1f8 ∗
        ChainKeyAt (spF + 0x3d0#64) .full recvCk ∗ ptsToUninit (spF + 0x3f4#64) 0x0c ∗
        PublicKeyAt (spF + 0x400#64) .full newPub ∗ PrivateKeyAt (spF + 0x420#64) .full newPriv ∗
        ptsToUninit (spF + 0x440#64) 0x60 ∗ ptsTo (spF + 0x4a0#64) .full rk1Bs ∗
        ptsTo (spF + 0x4c0#64) .full (((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ++
          (keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (spF + 0x4e0#64) 0x20 ∗ ptsToUninit (spF + 0x500#64) 32 ∗
        ptsToUninit (spF + 0x520#64) 0x60 ∗
        TryDecSavedGprs spF rb0 ∗ m.Heap pa2 sa2 ∗ KeepPayload) RetPost := by
  intro spF innerNeed; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hrC : rbC = { rbC with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x25 := spF + 0x190#64 } := by
    cases rbC; dsimp only at hc_sp hc_19 hc_20 hc_25 ⊢; rw [hc_sp, hc_19, hc_20, hc_25]
  conv => enter [3, 2, 1, 1]; rw [hrC]
  refine reaches_apply_sub (idKey_ptsTo (spF + 0x100#64) tr.localIdentityKey) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (idKey_ptsTo (spF + 0x120#64) tr.remoteIdentityKey) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pubKey_ptsTo (spF + 0x400#64) newPub) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [CreateChainResultOwn, PrivateKeyAt, ChainKeyAt]
  sym_open_inv as ⟨pad4, tail16, _, hpad4, htail16, _, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub (speOwn_word0_ne_neg2 (src := spF + 0x198#64) (dst := sretPtr) hsret48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, tail40, ht40, hw_ne⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsTo_split_16_4_16_4 (spF + 0x1a0#64) .full tail40 ht40 (by bv_omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsplit_2b0 : ptsToUninit (spF + 0x1d8#64) 0x1f8 =
      (ptsToUninit (spF + 0x1d8#64) 0xd8 ∗ ptsToUninit (spF + 0x2b0#64) 32 ∗ ptsToUninit (spF + 0x2d0#64) 0x100) := by
    have s1 := ptsToUninit_add (addr := spF + 0x1d8#64) (m := 0xd8) (n := 0x120) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x2b0#64) (m := 32) (n := 0x100) (by decide)
    rw [show (spF + 0x1d8#64) + BitVec.ofNat 64 0xd8 = spF + 0x2b0#64 by bv_omega] at s1
    rw [show (spF + 0x2b0#64) + BitVec.ofNat 64 32 = spF + 0x2d0#64 by bv_omega] at s2
    rw [show (0x1f8 : Nat) = 0xd8 + 0x120 from rfl, s1, show (0x120 : Nat) = 32 + 0x100 from rfl, s2]
  sep_rw [Entails.of_eq hsplit_2b0]; sym_steps to 0x820; sym_branch hb
  · (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, ht40])])
    (repeat rw [readSlice_16_eq (by simp [ht40])])
    sym_bind_regs rbE
    have hw28_e : leBytes32 (rbE.x28.truncate 32) = (tail40.drop 16).take 4 := by
      dsimp only [rbE]; rw [zext64_trunc32, Carbon.Pure.readSlice_zero_exact (by simp [ht40]),
        leBytes32_word32_eq (by simp [ht40]), List.drop_zero, List.take_of_length_le (by simp [ht40])]
    have hw8_e : leBytes32 (rbE.x8.truncate 32) = tail40.drop 36 := by
      dsimp only [rbE]; rw [zext64_trunc32, Carbon.Pure.readSlice_zero_exact (by simp [ht40]),
        leBytes32_word32_eq (by simp [ht40]), List.drop_zero, List.take_of_length_le (by simp [ht40])]
    r_absu spF (spF + 0x1c#64) 0x1c 4; r_absu spF (spF + 0x20#64) 0x20 8
    r_absu spF (spF + 0x28#64) 0x28 4; r_mrg spF (spF + 0x2c#64) 0x2c 4; r_absu spF (spF + 0x30#64) 0x30 8
    r_absu (spF + 0x50#64) (spF + 0xb4#64) 0x64 4; r_mrg (spF + 0x50#64) (spF + 0xb8#64) 0x68 0x20
    r_absu (spF + 0x50#64) (spF + 0xd8#64) 0x88 8; r_absu (spF + 0x50#64) (spF + 0xe0#64) 0x90 4
    r_abs (spF + 0x50#64) (spF + 0xe4#64) 0x94 4 (exact hpadRs)
    refine reaches_forget_ptsTo (spF + 0x100#64) 32 (by sep_frame; exact Entails.rfl) tr.localIdentityKey.publicKey.bytes.toList_length ?_
    r_abs (spF + 0x100#64) (spF + 0x120#64) 32 32 (exact tr.remoteIdentityKey.publicKey.bytes.toList_length)
    r_mrg (spF + 0x100#64) (spF + 0x140#64) 64 0x50
    r_absu (spF + 0x100#64) (spF + 0x190#64) 0x90 4; r_abs (spF + 0x100#64) (spF + 0x194#64) 0x94 4 (exact hpad4)
    r_absu (spF + 0x100#64) (spF + 0x198#64) 0x98 8; r_abs (spF + 0x100#64) (spF + 0x1a0#64) 0xa0 16 (simp [ht40])
    r_abs (spF + 0x100#64) (spF + 0x1b0#64) 0xb0 4 (simp [ht40]); r_abs (spF + 0x100#64) (spF + 0x1b4#64) 0xb4 16 (simp [ht40])
    r_abs (spF + 0x100#64) (spF + 0x1c4#64) 0xc4 4 (simp [ht40]); r_abs (spF + 0x100#64) (spF + 0x1c8#64) 0xc8 16 (exact htail16)
    r_mrg (spF + 0x100#64) (spF + 0x1d8#64) 0xd8 0xd8
    r_absu (spF + 0x2d0#64) (spF + 0x3d0#64) 0x100 32; r_absu (spF + 0x2d0#64) (spF + 0x3f0#64) 0x120 4
    r_mrg (spF + 0x2d0#64) (spF + 0x3f4#64) 0x124 0x0c
    r_abs (spF + 0x2d0#64) (spF + 0x400#64) 0x130 32 (exact newPub.bytes.toList_length)
    r_abs (spF + 0x2d0#64) (spF + 0x420#64) 0x150 32 (exact newPriv.bytes.toList_length)
    r_mrg (spF + 0x2d0#64) (spF + 0x440#64) 0x170 0x60; r_abs (spF + 0x2d0#64) (spF + 0x4a0#64) 0x1d0 32 (exact hrk1)
    r_absu (spF + 0x2d0#64) (spF + 0x4c0#64) 0x1f0 32
    r_mrg (spF + 0x2d0#64) (spF + 0x4e0#64) 0x210 0x20; r_mrg (spF + 0x2d0#64) (spF + 0x500#64) 0x230 32
    r_mrg (spF + 0x2d0#64) (spF + 0x520#64) 0x250 0x60
    refine Reaches.mono_post hpost ?_
    refine Reaches.mono_pre ?_
      (try_decrypt_err_from_2e8 m pops pa2 sa2 hpl hctx hcode hrt hm rb0 rbE sretPtr w0 tail40
        (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState KeepPayload
        hsp_bound hsp_al hsret48 ht40 rfl rfl rfl rfl rfl rfl hw28_e hw8_e (simdCsEq_v8_15 hs_cc2))
    sep_frame
  · exact False.elim (cmn_neg2_false hw_ne hb)

set_option maxHeartbeats 400000 in
private theorem dh_step_cc2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa2 sa2 : Nat) (hpl : CliHrmPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rbC : MachineRegs) (sretPtr statePtr smPtr : BitVec 64) (dqSm : Dfrac)
    (theirEk : PublicKey) (oldIdx prevCounter : BitVec 32)
    (rk1Bs rk2Bs : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (KeepRest : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0) (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64)
    (hrk1 : rk1Bs.length = 32)
    (hpa2_33 : mallocPhysCost 33 ≤ pa2) (hsa2_33 : mallocSlotsCost 33 ≤ sa2)
    (hc_sp : rbC.sp = rb0.sp - 0x5e0#64) (hc_29 : rbC.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hc_19 : rbC.x19 = sretPtr) (hc_20 : rbC.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hc_21 : rbC.x21 = statePtr) (hc_22 : rbC.x22 = smPtr)
    (hc_23 : rbC.x23 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (hc_25 : rbC.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hc_26 : rbC.x26 = (rb0.sp - 0x5e0#64) + 0x3d0#64)
    (hc_27 : rbC.x27 = (rb0.sp - 0x5e0#64) + 0x38#64)
    (hw28 : leBytes32 (rbC.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4)
    (hs_cc2 : SimdCsEq rb0 rbC)
    (hk : ∀ (serPtr : BitVec 64) (rb2 : MachineRegs),
      rk2Bs.length = 32 → serPtr ≠ 0#64 → serPtr.toNat + 33 ≤ 2 ^ 64 →
      rb2.sp = rb0.sp - 0x5e0#64 → rb2.x29 = (rb0.sp - 0x5e0#64) + 0x580#64 →
      rb2.x0 = serPtr → rb2.x24 = 33#64 → rb2.x19 = sretPtr →
      rb2.x20 = (rb0.sp - 0x5e0#64) + 0x140#64 → rb2.x21 = statePtr → rb2.x22 = smPtr →
      rb2.x23 = (rb0.sp - 0x5e0#64) + 0x500#64 → rb2.x25 = (rb0.sp - 0x5e0#64) + 0x190#64 →
      leBytes32 (rb2.x26.truncate 32) = ((keyToBytes32 sendCk.key).drop 16).take 4 →
      rb2.x27 = (rb0.sp - 0x5e0#64) + 0x38#64 →
      leBytes32 (rb2.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4 →
      SimdCsEq rb0 rb2 →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x9e4#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 0x5e0#64)
          (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x50#64) 0x68 ∗
          ptsTo ((rb0.sp - 0x5e0#64) + 0xb8#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) ∗
          ptsToU32 ((rb0.sp - 0x5e0#64) + 0xe0#64) .full (dhPrevCtr oldIdx) ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x140#64) 0x290 ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x440#64) 0x80 ∗
          ptsTo ((rb0.sp - 0x5e0#64) + 0x4e0#64) .full
            (((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ++
              (keyToBytes32 sendCk.key).take 16) ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x500#64) 0x80 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗
          ptsTo serPtr .full theirEk.serialize ∗ m.Block serPtr 33 ∗
          m.Heap (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33) ∗ KeepRest) RetPost) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x7e8#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow spF innerNeed ∗
        ptsToUninit (spF + 0x50#64) 0x64 ∗ ptsToU32 (spF + 0xb4#64) .full oldIdx ∗
        ptsToUninit (spF + 0xb8#64) 0x20 ∗ ptsToU32 (spF + 0xe0#64) .full prevCounter ∗
        ptsToUninit (spF + 0x140#64) 0x50 ∗
        CreateChainResultOwn m.Block (spF + 0x190#64) .full (.ok (rk2Bs, sendCk)) ∗
        ptsToUninit (spF + 0x1d8#64) 0x1f8 ∗
        ptsToUninit (spF + 0x440#64) 0x60 ∗ ptsTo (spF + 0x4a0#64) .full rk1Bs ∗
        ptsToUninit (spF + 0x4e0#64) 0x20 ∗ ptsToUninit (spF + 0x500#64) 32 ∗
        ptsToUninit (spF + 0x520#64) 0x60 ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ m.Heap pa2 sa2 ∗ KeepRest) RetPost := by
  intro spF innerNeed; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven900 := hpl.no_veneers tryDecryptWithStateAtom.id 0x900
  have hrC : rbC =
      { rbC with
        sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64,
        x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x25 := spF + 0x190#64,
        x26 := spF + 0x3d0#64, x27 := spF + 0x38#64 } := by
    cases rbC; dsimp only at hc_sp hc_29 hc_19 hc_20 hc_21 hc_22 hc_23 hc_25 hc_26 hc_27 ⊢
    rw [hc_sp, hc_29, hc_19, hc_20, hc_21, hc_22, hc_23, hc_25, hc_26, hc_27]
  conv => enter [3, 2, 1, 1]; rw [hrC]
  dsimp only [CreateChainResultOwn, ChainKeyAt]
  sym_open_inv as ⟨_, hrk2, _, _⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsck32 : (keyToBytes32 sendCk.key).length = 32 := keyToBytes32_len _
  rw [ptsTo_split_4_8_16_4 (spF + 0x194#64) .full rk2Bs hrk2 (by bv_omega),
      ptsTo_split_16_4_12 (spF + 0x1b4#64) .full (keyToBytes32 sendCk.key) hsck32 (by bv_omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmerge_1c8 : (ptsTo (spF + 0x1c8#64) .full ((keyToBytes32 sendCk.key).drop 20) ∗ ptsToU32 (spF + 0x1d4#64) .full sendCk.index) =
      ptsTo (spF + 0x1c8#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) := by
    dsimp only [ptsToU32]
    have s := (ptsTo_append (addr := spF + 0x1c8#64) (dq := .full) (bs1 := (keyToBytes32 sendCk.key).drop 20) (bs2 := leBytes32 sendCk.index) (by simp)).symm
    rw [show ((keyToBytes32 sendCk.key).drop 20).length = 12 by simp, show (spF + 0x1c8#64) + 12#64 = spF + 0x1d4#64 by bv_omega] at s; exact s
  refine reaches_apply_sub (Entails.of_eq hmerge_1c8) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x900; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, hrk2, hsck32])]); (repeat rw [readSlice_16_eq (by simp [hrk2, hsck32])])
  (repeat rw [leBytes64_word64_eq (by simp [Carbon.Pure.readSlice, hrk2])])
  (repeat rw [leBytes32_word32_eq (by simp [Carbon.Pure.readSlice, hrk2])])
  rw [prevCtr_sub_eq]
  simp only [Carbon.Pure.readSlice, List.drop_zero, List.take_take, Nat.min_self]
  have hpack_rk2 : (ptsTo (spF + 0xb8#64) .full (rk2Bs.take 4) ∗ ptsTo (spF + 0xbc#64) .full ((rk2Bs.drop 4).take 8) ∗
      ptsTo (spF + 0xc4#64) .full ((rk2Bs.drop 12).take 16) ∗ ptsTo (spF + 0xd4#64) .full (rk2Bs.drop 28)) ⊢
      ptsTo (spF + 0xb8#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) := by
    rw [keyToBytes32_bytesToKey32 hrk2, ptsTo_split_4_8_16_4 (spF + 0xb8#64) .full rk2Bs hrk2 (by bv_omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hpack_rk2 (by sep_frame; exact Entails.rfl) ?_
  sym_call (pext.public_key_serialize_ok (smPtr + 0x38#64) dqSm theirEk pa2 sa2)
  have hs_ser := simdCsEq_call (simdCsEq_v8_15 hs_cc2) ‹CalleeSavedPreserved _ _›
  dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨_, hser_ne, hser_bnd, hx1_ser⟩
  rw [publicKey_serialize_len theirEk] at hser_bnd hx1_ser ⊢
  simp only [Nat.succ_ne_zero, ↓reduceIte] at hx1_ser ⊢
  sym_steps to 0x908; sym_branch hb_ser
  · sym_bind_regs rb2
    have hw26_ser : leBytes32 (rb2.x26.truncate 32) = ((keyToBytes32 sendCk.key).drop 16).take 4 := by
      dsimp only [rb2]; rw [zext64_trunc32, leBytes32_word32_eq (by simp [hsck32])]
      simp only [List.drop_zero, List.take_take, Nat.min_self]
    r_absu (spF + 0x50#64) (spF + 0xb4#64) 0x64 4
    r_absu (spF + 0x140#64) (spF + 0x190#64) 0x50 4; r_abs (spF + 0x140#64) (spF + 0x194#64) 0x54 4 (simp [hrk2])
    r_abs (spF + 0x140#64) (spF + 0x198#64) 0x58 8 (simp [hrk2]); r_abs (spF + 0x140#64) (spF + 0x1a0#64) 0x60 16 (simp [hrk2])
    r_abs (spF + 0x140#64) (spF + 0x1b0#64) 0x70 4 (simp [hrk2]); r_abs (spF + 0x140#64) (spF + 0x1b4#64) 0x74 16 (simp [hsck32])
    r_abs (spF + 0x140#64) (spF + 0x1c4#64) 0x84 4 (simp [hsck32]); r_abs (spF + 0x140#64) (spF + 0x1c8#64) 0x88 16 (simp [hsck32])
    r_mrg (spF + 0x140#64) (spF + 0x1d8#64) 0x98 0x1f8
    r_abs (spF + 0x440#64) (spF + 0x4a0#64) 0x60 32 (exact hrk1); r_mrg (spF + 0x500#64) (spF + 0x520#64) 32 0x60
    refine Reaches.mono_pre ?_
      (hk _ rb2 hrk2 hser_ne hser_bnd rfl rfl rfl hx1_ser rfl rfl rfl rfl rfl rfl hw26_ser rfl hw28 (simdCsEq_upd hs_ser rfl))
    dsimp only [dhPrevCtr, ptsToU32]; sep_frame
  · exfalso; rw [hx1_ser] at hb_ser; revert hb_ser; decide

set_option maxHeartbeats 400000 in
theorem dh_step_clamp_and_chain2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa1 sa1 : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (rb0 rb1 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqSm dqTape : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk : PublicKey) (oldSc : SenderChain)
    (rk1Bs : List (BitVec 8)) (recvCk : ChainKey) (padRs tape : List (BitVec 8)) (smCtr msgW24 : BitVec 32)
    (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrk1 : rk1Bs.length = 32) (hpadRs : padRs.length = 4) (htape32 : 32 ≤ tape.length)
    (hpa1 : pops.callPhys + mallocPhysCost 33 ≤ pa1) (hsa1 : pops.callSlots + mallocSlotsCost 33 ≤ sa1)
    (hsp : rb1.sp = rb0.sp - 0x5e0#64) (hx29 : rb1.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hx0 : rb1.x0 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx1 : rb1.x1 = 32#64)
    (hx19 : rb1.x19 = sretPtr) (hx20 : rb1.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx21 : rb1.x21 = statePtr) (hx22 : rb1.x22 = smPtr) (hx23 : rb1.x23 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (hx25 : rb1.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx26 : rb1.x26 = (rb0.sp - 0x5e0#64) + 0x3d0#64)
    (hx27 : rb1.x27 = (rb0.sp - 0x5e0#64) + 0x38#64)
    (hw28 : leBytes32 (rb1.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4) (hsimd : SimdCsEq rb0 rb1)
    (herr_post : ∀ pa2 sa2 err2, pa1 - pops.callPhys ≤ pa2 → sa1 - pops.callSlots ≤ sa2 →
      pops.createChainEval rk1Bs theirEk (dhClampPriv tape htape32) = .error err2 →
      ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa2 sa2 ∗
          (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗
            CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ KeepFrame))) ⊢ RetPost pc')
    (hk_ok : ∀ (rk2Bs : List (BitVec 8)) (sendCk : ChainKey) (serPtr : BitVec 64) (pa2 sa2 : Nat) (rb2 : MachineRegs),
      pops.createChainEval rk1Bs theirEk (dhClampPriv tape htape32) = .ok (rk2Bs, sendCk) → rk2Bs.length = 32 →
      pa1 - pops.callPhys ≤ pa2 → sa1 - pops.callSlots ≤ sa2 →
      mallocPhysCost 33 ≤ pa2 → mallocSlotsCost 33 ≤ sa2 →
      serPtr ≠ 0#64 → serPtr.toNat + 33 ≤ 2 ^ 64 →
      rb2.sp = rb0.sp - 0x5e0#64 → rb2.x29 = (rb0.sp - 0x5e0#64) + 0x580#64 →
      rb2.x0 = serPtr → rb2.x24 = 33#64 → rb2.x19 = sretPtr → rb2.x20 = (rb0.sp - 0x5e0#64) + 0x140#64 →
      rb2.x21 = statePtr → rb2.x22 = smPtr → rb2.x23 = (rb0.sp - 0x5e0#64) + 0x500#64 →
      rb2.x25 = (rb0.sp - 0x5e0#64) + 0x190#64 →
      leBytes32 (rb2.x26.truncate 32) = ((keyToBytes32 sendCk.key).drop 16).take 4 →
      rb2.x27 = (rb0.sp - 0x5e0#64) + 0x38#64 →
      leBytes32 (rb2.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4 → SimdCsEq rb0 rb2 →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x9e4#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 0x5e0#64)
          (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
          DhStep2Frame m.Block (rb0.sp - 0x5e0#64) sretPtr receiverPtr senderPtr
            msgW24 smCtr (dhPrevCtr oldSc.chainKey.index) tr padRs rk2Bs
            (dhClampPub tape htape32) (dhClampPriv tape htape32) recvCk sendCk rb0 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗
          ptsTo serPtr .full theirEk.serialize ∗ m.Block serPtr 33 ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
          m.Heap (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33) ∗ KeepFrame) RetPost) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x78c#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x5e0#64)
        (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
        DhStep1Frame m.Block (rb0.sp - 0x5e0#64) sretPtr receiverPtr senderPtr
          msgW24 smCtr oldSc.chainKey.index tr padRs rk1Bs recvCk rb0 ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ CoinsState pl dqTape nextPtr tape ∗
        m.Heap pa1 sa1 ∗ KeepFrame) RetPost := by
  let spF := rb0.sp - 0x5e0#64
  let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
  dsimp only [DhStep1Frame]; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven78c := hpl.no_veneers tryDecryptWithStateAtom.id 0x78c
  have hven7c0 := hpl.no_veneers tryDecryptWithStateAtom.id 0x7c0
  have hven7d0 := hpl.no_veneers tryDecryptWithStateAtom.id 0x7d0
  have hven7e4 := hpl.no_veneers tryDecryptWithStateAtom.id 0x7e4
  have hr1 : rb1 =
      { rb1 with
        sp := spF, x29 := spF + 0x580#64, x0 := spF + 0x190#64, x1 := 32#64,
        x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr, x22 := smPtr,
        x23 := spF + 0x500#64, x25 := spF + 0x190#64, x26 := spF + 0x3d0#64, x27 := spF + 0x38#64 } := by
    cases rb1; dsimp only at hsp hx29 hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx25 hx26 hx27 ⊢
    rw [hsp, hx29, hx0, hx1, hx19, hx20, hx21, hx22, hx23, hx25, hx26, hx27]
  conv => enter [3, 2, 1, 1]; rw [hr1]
  have hsplit_coins : ptsToUninit (spF + 0x140#64) 0x290 =
      (ptsToUninit (spF + 0x140#64) 0x50 ∗ ptsToUninit (spF + 0x190#64) 32 ∗ ptsToUninit (spF + 0x1b0#64) 0x220) := by
    have s1 := ptsToUninit_add (addr := spF + 0x140#64) (m := 0x50) (n := 0x240) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x190#64) (m := 32) (n := 0x220) (by decide)
    rw [show (spF + 0x140#64) + BitVec.ofNat 64 0x50 = spF + 0x190#64 by bv_omega] at s1
    rw [show (spF + 0x190#64) + BitVec.ofNat 64 32 = spF + 0x1b0#64 by bv_omega] at s2
    rw [show (0x290 : Nat) = 0x50 + 0x240 from rfl, s1, show (0x240 : Nat) = 32 + 0x220 from rfl, s2]
  sep_rw [Entails.of_eq hsplit_coins]
  sym_call (hrm_coins_fill_uninit_drop_ok dqTape (spF + 0x190#64) nextPtr 32 tape hpl hctx)
  have hs_cf := simdCsEq_call hsimd ‹CalleeSavedPreserved _ _›
  rcases coinsDraw_32_eq htape32 with ⟨hdraw32, hmin32⟩
  rw [hdraw32, hmin32, show BitVec.ofNat 64 32 = 32#64 from rfl]
  let raw := tape.take 32; have hraw32 : raw.length = 32 := by simp [raw, htape32]
  let clamped := clampScalar ⟨raw, hraw32⟩; let cl := clamped.toList; have hcl32 : cl.length = 32 := clamped.toList_length
  rw [ptsTo_split_1_15_15_1 (spF + 0x190#64) raw hraw32 (by bv_omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x7b8
  refine reaches_pack_clamp (p := spF + 0x190#64) hraw32 (by bv_omega)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (by apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp)
    (by apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp) ?_
  have hsplit_500 : ptsToUninit (spF + 0x4e0#64) 0xa0 =
      (ptsToUninit (spF + 0x4e0#64) 0x20 ∗ ptsToUninit (spF + 0x500#64) 32 ∗ ptsToUninit (spF + 0x520#64) 0x60) := by
    have s1 := ptsToUninit_add (addr := spF + 0x4e0#64) (m := 0x20) (n := 0x80) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x500#64) (m := 32) (n := 0x60) (by decide)
    rw [show (spF + 0x4e0#64) + BitVec.ofNat 64 0x20 = spF + 0x500#64 by bv_omega] at s1
    rw [show (spF + 0x500#64) + BitVec.ofNat 64 32 = spF + 0x520#64 by bv_omega] at s2
    rw [show (0xa0 : Nat) = 0x20 + 0x80 from rfl, s1, show (0x80 : Nat) = 32 + 0x60 from rfl, s2]
  have hsplit_400 : ptsToUninit (spF + 0x3f4#64) 0xac =
      (ptsToUninit (spF + 0x3f4#64) 0x0c ∗ ptsToUninit (spF + 0x400#64) 32 ∗ ptsToUninit (spF + 0x420#64) 32 ∗ ptsToUninit (spF + 0x440#64) 0x60) := by
    have s1 := ptsToUninit_add (addr := spF + 0x3f4#64) (m := 0x0c) (n := 0xa0) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x400#64) (m := 32) (n := 0x80) (by decide)
    have s3 := ptsToUninit_add (addr := spF + 0x420#64) (m := 32) (n := 0x60) (by decide)
    rw [show (spF + 0x3f4#64) + BitVec.ofNat 64 0x0c = spF + 0x400#64 by bv_omega] at s1
    rw [show (spF + 0x400#64) + BitVec.ofNat 64 32 = spF + 0x420#64 by bv_omega] at s2
    rw [show (spF + 0x420#64) + BitVec.ofNat 64 32 = spF + 0x440#64 by bv_omega] at s3
    rw [show (0xac : Nat) = 0x0c + 0xa0 from rfl, s1, show (0xa0 : Nat) = 32 + 0x80 from rfl, s2, show (0x80 : Nat) = 32 + 0x60 from rfl, s3]
  sep_rw [Entails.of_eq hsplit_500, Entails.of_eq hsplit_400]
  rw [show (clampScalar ⟨raw, hraw32⟩).toList = cl from rfl]
  sym_steps to 0x7c0; simp only [show (spF + 1408#64) - 128#64 = spF + 0x500#64 by bv_omega]
  rw [leBytes128_ldp_stp_32 hcl32]
  sym_call (pext.private_key_derive_pub_ok (spF + 0x400#64) (spF + 0x500#64) .full cl)
  have hs_dp := simdCsEq_call (simdCsEq_v8_15 hs_cf) ‹CalleeSavedPreserved _ _›
  sym_steps to 0x7d0; simp only [show (spF + 1408#64) - 128#64 = spF + 0x500#64 by bv_omega]
  rw [leBytes128_ldp_stp_32 hcl32]
  let newPriv : PrivateKey := dhClampPriv tape htape32
  let newPub : PublicKey := dhClampPub tape htape32
  have hpack_newPriv : ptsTo (spF + 0x420#64) .full cl ⊢ PrivateKeyAt (spF + 0x420#64) .full newPriv := by
    dsimp only [PrivateKeyAt, newPriv, dhClampPriv]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  have hpack_newPub : ptsTo (spF + 0x400#64) .full (x25519Pubkey cl) ⊢ PublicKeyAt (spF + 0x400#64) .full newPub := by
    dsimp only [PublicKeyAt, newPub, dhClampPub, dhClampPriv]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hpack_newPriv (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_newPub (by sep_frame; exact Entails.rfl) ?_
  sym_call (pext.x25519_static_drop_ok (spF + 0x500#64) cl)
  have hs_zd := simdCsEq_call (simdCsEq_v8_15 hs_dp) ‹CalleeSavedPreserved _ _›
  refine reaches_forget_ptsTo (spF + 0x190#64) 32 (by sep_frame; exact Entails.rfl) hcl32 ?_
  r_mrg (spF + 0x190#64) (spF + 0x1b0#64) 32 0x220
  have hsplit_sret2 : ptsToUninit (spF + 0x190#64) 0x240 = (ptsToUninit (spF + 0x190#64) 72 ∗ ptsToUninit (spF + 0x1d8#64) 0x1f8) := by
    have s := ptsToUninit_add (addr := spF + 0x190#64) (m := 72) (n := 0x1f8) (by decide)
    rw [show (spF + 0x190#64) + BitVec.ofNat 64 72 = spF + 0x1d8#64 by bv_omega] at s; exact s
  sep_rw [Entails.of_eq hsplit_sret2]; sym_steps to 0x7e4
  simp only [show (spF + 1408#64) - 224#64 = spF + 0x4a0#64 by bv_omega]
  have hrk_nz : spF + 0x4a0#64 ≠ 0#64 := by intro h0; have := congrArg BitVec.toNat h0; bv_omega
  have hsret_al4 : (spF + 0x190#64).toNat % 4 = 0 := by bv_omega
  sym_call (pext.root_key_create_chain_ok (spF + 0x190#64) (spF + 0x4a0#64) (smPtr + 0x38#64) (spF + 0x420#64)
    .full dqSm .full rk1Bs theirEk newPriv pa1 sa1)
  have hs_cc2 := simdCsEq_call hs_zd ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  cases hc2 : pops.createChainEval rk1Bs theirEk newPriv with
  | error err2 =>
    sym_bind_regs rbC
    refine Reaches.mono_pre ?_
      (dh_step_cc2_err m pops pa2 sa2 hpl hctx hcode hrt hm rb0 rbC sretPtr receiverPtr senderPtr
        msgW24 smCtr oldSc.chainKey.index tr recvCk newPub newPriv err2 padRs rk1Bs
        (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ KeepFrame)
        RetPost hsp_bound hsp_al hsp_top hsret48 hrk1 hpadRs rfl rfl rfl rfl hs_cc2
        (herr_post pa2 sa2 err2 hpa2 hsa2 hc2))
    sep_frame
  | ok p2 =>
    rcases p2 with ⟨rk2Bs, sendCk⟩; sym_bind_regs rbC
    have hpa2_33 : mallocPhysCost 33 ≤ pa2 := by omega
    have hsa2_33 : mallocSlotsCost 33 ≤ sa2 := by omega
    refine Reaches.mono_pre ?_
      (dh_step_cc2_ok m F K pops pa2 sa2 hpl hcode pext rb0 rbC sretPtr statePtr smPtr dqSm
        theirEk oldSc.chainKey.index tr.ratchet.previousCounter rk1Bs rk2Bs recvCk sendCk
        (ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x1c ∗ ptsToU32 (spF + 0x1c#64) .full msgW24 ∗
          ptsToU64 (spF + 0x20#64) .full receiverPtr ∗ ptsToU32 (spF + 0x28#64) .full smCtr ∗
          ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToU64 (spF + 0x30#64) .full senderPtr ∗
          VecProtoChainOwn m.Block (spF + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsTo (spF + 0xe4#64) .full padRs ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
          IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
          ChainKeyAt (spF + 0x3d0#64) .full recvCk ∗ ptsToUninit (spF + 0x3f4#64) 0x0c ∗
          PublicKeyAt (spF + 0x400#64) .full newPub ∗ PrivateKeyAt (spF + 0x420#64) .full newPriv ∗
          ptsTo (spF + 0x4c0#64) .full (((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ++
            (keyToBytes32 recvCk.key).take 16) ∗
          TryDecSavedGprs spF rb0 ∗ CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ KeepFrame)
        RetPost hsp_al hsp_top hrk1 hpa2_33 hsa2_33
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hw28 hs_cc2 ?_)
    · sep_frame
    · intro serPtr rb2 hrk2 hser_ne hser_bnd h2_sp h2_29 h2_0 h2_24 h2_19 h2_20 h2_21 h2_22 h2_23 h2_25 hw26_ser h2_27 hw28_ser hs2
      refine Reaches.mono_pre ?_
        (hk_ok rk2Bs sendCk serPtr pa2 sa2 rb2 hc2 hrk2 hpa2 hsa2 hpa2_33 hsa2_33 hser_ne hser_bnd
          h2_sp h2_29 h2_0 h2_24 h2_19 h2_20 h2_21 h2_22 h2_23 h2_25 hw26_ser h2_27 hw28_ser hs2)
      dsimp only [DhStep2Frame]; sep_frame


end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3d
