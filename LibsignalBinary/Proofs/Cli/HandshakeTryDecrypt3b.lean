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
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a

/-!
# `try_decrypt_with_state<Coins>` DH Step Byte, Clamping, & Relocation Helpers (`Cli.HandshakeTryDecrypt3b`)

Proves `coinsFillUninitDropSpec`, `hrm_dealloc_no_refund_ok`, byte/slice/clamping split-merge
lemmas, and `IndepReloc` / `protoChainSlice_append_singleton` helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b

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
  IdentityKeyAt KeyPairAt ChainKeyAt OptSenderChainAt ProtoMessageKeyData ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  VecProtoChainOwn RatchetStateOwn TripleRatchetOwn)
open LibsignalBinary.Proofs.Cli.Coins (
  coinsFillSym coinsDraw CoinsState coinsFillUninitSpec coins_fill_uninit_sym_ok)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn CreateChainResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom pack_rustVecU8Own_full_exact)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure
  SimdCsEq simdCsEq_upd simdCsEq_v8_15 alloc_u8_pure memcpy_u8_pure reloc_optChainKey ofNat64_toNat)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalDhRatchetStep tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx td_ctx_coins
  speOwn_word0_ne_neg2 leBytes128_word128_exact TryDecSavedGprs)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a (try_decrypt_err_from_2e8 try_decrypt_err_from_2dc)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub trim_receiver_chains_loop)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (
  simdCsEq_call leBytes32_word32_eq leBytes64_word64_eq reaches_absorb_ptsTo list_len32_elems)

/-! ## 1. `coins_fill`, `dealloc`, Byte-Splitting, Clamping, & `IndepReloc` Helpers -/

@[expose] def coinsFillUninitDropSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr len ∗ CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length len
    ptsTo dstPtr .full (coinsDraw tape len).1 ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

@[simp] theorem coinsFillUninitDropSpec_frameX16 (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    (coinsFillUninitDropSpec pl dqTape dstPtr nextPtr len tape).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem coinsFillUninitDropSpec_frameX30 (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) :
    (coinsFillUninitDropSpec pl dqTape dstPtr nextPtr len tape).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hrm_coins_fill_uninit_drop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat)
    (tape : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillUninitDropSpec pl dqTape dstPtr nextPtr len tape) := by
  have hraw := AbiCallOk.mono_ctx (td_ctx_coins hctx)
    (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape hpl.coins Entails.rfl)
  intro rb cap hsp hcap
  exact Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [coinsFillUninitSpec, coinsFillUninitDropSpec]; sep_cancel))))) (hraw rb cap hsp hcap)

theorem hrm_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [VerifiedLibraries.Mallocng.freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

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

theorem absorb_pts {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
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

theorem leBytes128_eq16 {xs : List (BitVec 8)}
    (h : xs.length = 16 := by simp [Carbon.Pure.readSlice]) :
    leBytes128 (word128OfBytesLE xs 0) = xs := leBytes128_word128_exact h

theorem leBytes128_ldp_stp_32 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 0) ++ leBytes128 (word128OfBytesLE xs 16) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (show (xs.drop 16).length ≤ 16 by simp [h]),
      List.take_append_drop]

theorem readSlice_16_eq {xs : List (BitVec 8)} (h : xs.length = 16 := by simp) :
    Carbon.Pure.readSlice xs 0 16 = xs := Carbon.Pure.readSlice_zero_exact h

theorem readSlice16_pair_eq {xs : List (BitVec 8)} (h : xs.length = 32) :
    Carbon.Pure.readSlice (xs.take 16) 0 16 ++ Carbon.Pure.readSlice (xs.drop 16) 0 16 = xs := by
  rw [Carbon.Pure.readSlice_zero_exact (by simp [h]), Carbon.Pure.readSlice_zero_exact (by simp [h]), List.take_append_drop]

theorem readSlice32_pair_eq {xs : List (BitVec 8)} (h : xs.length = 32) :
    Carbon.Pure.readSlice xs 0 16 ++ Carbon.Pure.readSlice xs 16 16 = xs := by
  dsimp only [Carbon.Pure.readSlice]; rw [List.drop_zero, show (xs.drop 16).take 16 = xs.drop 16 by simp [h], List.take_append_drop]

theorem readSlice_app16_lo {a b : List (BitVec 8)} (ha : a.length = 16) :
    Carbon.Pure.readSlice (a ++ b) 0 16 = a := by
  rw [Carbon.Pure.readSlice_append_left (by omega), Carbon.Pure.readSlice_zero_exact ha]

theorem readSlice_app16_hi {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    Carbon.Pure.readSlice (a ++ b) 16 16 = b := by
  rw [Carbon.Pure.readSlice_append_right (by omega), show 16 - a.length = 0 by omega, Carbon.Pure.readSlice_zero_exact hb]

theorem ptsTo_split_16_16 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h32 : bs.length = 32) (_hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take 16) ∗ ptsTo (p + 16#64) dq (bs.drop 16)) := by
  have s := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [h32])
  rw [List.take_append_drop, show (bs.take 16).length = 16 by simp [h32]] at s; exact s

theorem ptsTo_split_4_8_16_4 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h32 : bs.length = 32) (_hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take 4) ∗ ptsTo (p + 4#64) dq ((bs.drop 4).take 8) ∗
      ptsTo (p + 12#64) dq ((bs.drop 12).take 16) ∗ ptsTo (p + 28#64) dq (bs.drop 28)) := by
  have h1 : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have h2 : bs.drop 4 = (bs.drop 4).take 8 ++ bs.drop 12 := by
    rw [show bs.drop 12 = (bs.drop 4).drop 8 by rw [List.drop_drop], List.take_append_drop]
  have h3 : bs.drop 12 = (bs.drop 12).take 16 ++ bs.drop 28 := by
    rw [show bs.drop 28 = (bs.drop 12).drop 16 by rw [List.drop_drop], List.take_append_drop]
  conv_lhs => rw [h1, h2, h3]
  have s1 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 4) (bs2 := (bs.drop 4).take 8 ++ ((bs.drop 12).take 16 ++ bs.drop 28)) (by simp [h32])
  have s2 := ptsTo_append (addr := p + 4#64) (dq := dq) (bs1 := (bs.drop 4).take 8) (bs2 := (bs.drop 12).take 16 ++ bs.drop 28) (by simp [h32])
  have s3 := ptsTo_append (addr := p + 12#64) (dq := dq) (bs1 := (bs.drop 12).take 16) (bs2 := bs.drop 28) (by simp [h32])
  rw [show (bs.take 4).length = 4 by simp [h32]] at s1
  rw [show ((bs.drop 4).take 8).length = 8 by simp [h32], show (p + 4#64) + 8#64 = p + 12#64 by bv_omega] at s2
  rw [show ((bs.drop 12).take 16).length = 16 by simp [h32], show (p + 12#64) + 16#64 = p + 28#64 by bv_omega] at s3
  rw [s1, s2, s3]

theorem ptsTo_split_16_4_12 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h32 : bs.length = 32) (_hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take 16) ∗ ptsTo (p + 16#64) dq ((bs.drop 16).take 4) ∗
      ptsTo (p + 20#64) dq (bs.drop 20)) := by
  have h1 : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have h2 : bs.drop 16 = (bs.drop 16).take 4 ++ bs.drop 20 := by
    rw [show bs.drop 20 = (bs.drop 16).drop 4 by rw [List.drop_drop], List.take_append_drop]
  conv_lhs => rw [h1, h2]
  have s1 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16) (bs2 := (bs.drop 16).take 4 ++ bs.drop 20) (by simp [h32])
  have s2 := ptsTo_append (addr := p + 16#64) (dq := dq) (bs1 := (bs.drop 16).take 4) (bs2 := bs.drop 20) (by simp [h32])
  rw [show (bs.take 16).length = 16 by simp [h32]] at s1
  rw [show ((bs.drop 16).take 4).length = 4 by simp [h32], show (p + 16#64) + 4#64 = p + 20#64 by bv_omega] at s2
  rw [s1, s2]

theorem ptsTo_split_16_4_16_4 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h40 : bs.length = 40) (_hbnd : p.toNat + 40 ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take 16) ∗ ptsTo (p + 16#64) dq ((bs.drop 16).take 4) ∗
      ptsTo (p + 20#64) dq ((bs.drop 20).take 16) ∗ ptsTo (p + 36#64) dq (bs.drop 36)) := by
  have h1 : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  have h2 : bs.drop 16 = (bs.drop 16).take 4 ++ bs.drop 20 := by
    rw [show bs.drop 20 = (bs.drop 16).drop 4 by rw [List.drop_drop], List.take_append_drop]
  have h3 : bs.drop 20 = (bs.drop 20).take 16 ++ bs.drop 36 := by
    rw [show bs.drop 36 = (bs.drop 20).drop 16 by rw [List.drop_drop], List.take_append_drop]
  conv_lhs => rw [h1, h2, h3]
  have s1 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 16) (bs2 := (bs.drop 16).take 4 ++ ((bs.drop 20).take 16 ++ bs.drop 36)) (by simp [h40])
  have s2 := ptsTo_append (addr := p + 16#64) (dq := dq) (bs1 := (bs.drop 16).take 4) (bs2 := (bs.drop 20).take 16 ++ bs.drop 36) (by simp [h40])
  have s3 := ptsTo_append (addr := p + 20#64) (dq := dq) (bs1 := (bs.drop 20).take 16) (bs2 := bs.drop 36) (by simp [h40])
  rw [show (bs.take 16).length = 16 by simp [h40]] at s1
  rw [show ((bs.drop 16).take 4).length = 4 by simp [h40], show (p + 16#64) + 4#64 = p + 20#64 by bv_omega] at s2
  rw [show ((bs.drop 20).take 16).length = 16 by simp [h40], show (p + 20#64) + 16#64 = p + 36#64 by bv_omega] at s3
  rw [s1, s2, s3]

theorem ptsTo_split_1_15_15_1 (p : BitVec 64) (bs : List (BitVec 8))
    (h32 : bs.length = 32) (_hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p .full bs = (ptsTo p .full [bs.getD 0 0#8] ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 15) ∗
      ptsTo (p + 16#64) .full ((bs.drop 16).take 15) ∗ ptsTo (p + 31#64) .full [bs.getD 31 0#8]) := by
  rcases list_len32_elems h32 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hbs⟩
  subst hbs; dsimp only [List.getD, List.drop, List.take]
  have s1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0])
    (bs2 := [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] ++
      ([b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31])) (by simp)
  have s2 := ptsTo_append (addr := p + 1#64) (dq := .full)
    (bs1 := [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])
    (bs2 := [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31]) (by simp)
  have s3 := ptsTo_append (addr := p + 16#64) (dq := .full)
    (bs1 := [b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30]) (bs2 := [b31]) (by simp)
  rw [show ([b0] : List (BitVec 8)).length = 1 from rfl] at s1
  rw [show ([b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] : List (BitVec 8)).length = 15 from rfl,
      show (p + 1#64) + 15#64 = p + 16#64 by bv_omega] at s2
  rw [show ([b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30] : List (BitVec 8)).length = 15 from rfl,
      show (p + 16#64) + 15#64 = p + 31#64 by bv_omega] at s3
  simp only [List.cons_append, List.nil_append] at s1 s2 s3; rw [s1, s2, s3]; sep_perm

private theorem clampScalar_full_merge (p : BitVec 64) (raw : List (BitVec 8))
    (h32 : raw.length = 32) (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    let cl := (clampScalar ⟨raw, h32⟩).toList
    (ptsTo p .full [raw.getD 0 0#8 &&& 0xf8#8] ∗ ptsTo (p + 1#64) .full ((raw.drop 1).take 15) ∗
      ptsTo (p + 16#64) .full ((raw.drop 16).take 15) ∗ ptsTo (p + 31#64) .full [(raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8]) ⊢
    ptsTo p .full cl := by
  intro cl; have hcl32 : cl.length = 32 := (clampScalar ⟨raw, h32⟩).toList_length
  obtain ⟨hlo, hhi⟩ : cl.take 16 = [raw.getD 0 0#8 &&& 0xf8#8] ++ (raw.drop 1).take 15 ∧
      cl.drop 16 = (raw.drop 16).take 15 ++ [(raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8] := by
    rcases list_len32_elems h32 with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hr⟩
    subst hr; exact ⟨rfl, rfl⟩
  rw [ptsTo_split_16_16 p .full cl hcl32 hbnd, hlo, hhi]
  have s1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [raw.getD 0 0#8 &&& 0xf8#8]) (bs2 := (raw.drop 1).take 15) (by simp [h32])
  have s2 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := (raw.drop 16).take 15) (bs2 := [(raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8]) (by simp [h32])
  rw [show ([raw.getD 0 0#8 &&& 0xf8#8] : List (BitVec 8)).length = 1 from rfl] at s1
  rw [show ((raw.drop 16).take 15).length = 15 by simp [h32], show (p + 16#64) + 15#64 = p + 31#64 by bv_omega] at s2
  rw [s1, s2]; refine Entails.of_eq ?_; sep_perm

theorem cmn_neg2_false {w0 : BitVec 64} (hne : w0 ≠ 0xfffffffffffffffe#64)
    (h : (w0 + 2#64 != 0#64) = false) : False := by
  rw [bne_eq_false_iff_eq] at h; exact hne (by bv_omega)

theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega

theorem pubKey_ptsTo (p : BitVec 64) (pk : PublicKey) :
    PublicKeyAt p .full pk ⊢ ptsTo p .full pk.bytes.toList := by
  dsimp only [PublicKeyAt]; exact pure_sepConj_elim_left fun _ => Entails.rfl

theorem idKey_ptsTo (p : BitVec 64) (ik : IdentityKey) :
    IdentityKeyAt p .full ik ⊢ ptsTo p .full ik.publicKey.bytes.toList := by
  dsimp only [IdentityKeyAt, PublicKeyAt]; exact pure_sepConj_elim_left fun _ => Entails.rfl

theorem keyPair_ptsTo (p : BitVec 64) (kp : KeyPair) :
    KeyPairAt p .full kp ⊢
      ptsTo p .full kp.publicKey.bytes.toList ∗ ptsTo (p + 32#64) .full kp.privateKey.bytes.toList := by
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]; refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
  exact sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl)

theorem reaches_pack_clamp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {p : BitVec 64} {raw : List (BitVec 8)} {b0 b31 : BitVec 8} {P Rest : SepProp} {post : BitVec 64 → SepProp}
    (h32 : raw.length = 32) (hbnd : p.toNat + 32 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo p .full [b0] ∗ ptsTo (p + 1#64) .full ((raw.drop 1).take 15) ∗
      ptsTo (p + 16#64) .full ((raw.drop 16).take 15) ∗ ptsTo (p + 31#64) .full [b31]) ∗ Rest)
    (hb0 : b0 = raw.getD 0 0#8 &&& 0xf8#8) (hb31 : b31 = (raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8)
    (hk : Reaches onExit pc (ptsTo p .full (clampScalar ⟨raw, h32⟩).toList ∗ Rest) post) :
    Reaches onExit pc P post := by
  subst hb0 hb31
  exact reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using clampScalar_full_merge p raw h32 hbnd) hperm hk

theorem prevCtr_sub_eq (idx : BitVec 32) :
    idx - (if (idx == BitVec.truncate 32 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64).truncate 32 =
    (if idx == 0#32 then 0#32 else idx - 1#32) := by
  rw [show BitVec.truncate 32 0#64 = 0#32 from rfl]
  by_cases hz : idx = 0#32
  · subst hz; decide
  · rw [beq_eq_false_iff_ne.mpr hz]; simp only [Bool.false_eq_true, ↓reduceIte]; bv_omega

theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

theorem publicKey_serialize_len (pk : PublicKey) : pk.serialize.length = 33 := by
  unfold PublicKey.serialize; simp [pk.bytes.toList_length]

@[expose] def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

private theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src
  refine Entails.trans ?_ (sepExists_intro (fun raw => ∃ₛ B : SepProp, _) bs)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩, emp_sepConj, sepConj_emp]
  exact Entails.rfl

private theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : IndepReloc P n) :
    IndepReloc Q n := by
  intro src; rw [← heq src]
  refine Entails.trans (h src) (sepExists_mono fun bs => sepExists_mono fun B => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  rw [pure_eq_emp ⟨hl, fun dst hd => heq dst ▸ hr dst hd⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only
  refine pure_sepConj_elim_left fun _ => Entails.trans (h src) (sepExists_mono fun bs => sepExists_mono fun B => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp hd, emp_sepConj]; exact hr dst hd⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_frame_r {n : Nat} {P : BitVec 64 → SepProp} (H : SepProp) (h : IndepReloc P n) :
    IndepReloc (fun p => P p ∗ H) n := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left H (h src)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun B => ?_
  have hp0 : ((⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
      ptsTo src .full bs ∗ B) ∗ H) =
      (⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
      ptsTo src .full bs ∗ (B ∗ H)) := by sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro (fun raw => ∃ₛ Bk : SepProp, _) bs)
  refine Entails.trans ?_ (sepExists_intro _ (B ∗ H))
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [← sepConj_assoc]; exact sepConj_mono_left H (hr dst hd)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, IndepReloc (F x) n) :
    IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only
  refine sepExists_elim fun x => Entails.trans (h x src) (sepExists_mono fun bs => sepExists_mono fun B => ?_)
  refine pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_
  rw [pure_eq_emp ⟨hl, fun dst hd => Entails.trans (hr dst hd) (sepExists_intro (fun y => F y dst) x)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only
  refine Entails.trans (sepConj_mono_left _ (h1 src)) (Entails.trans (sepConj_mono_right _ (h2 (src + BitVec.ofNat 64 n1))) ?_)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs1 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun B1 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun bs2 => ?_
  rw [sepExists_sepConj_right]; refine sepExists_elim fun B2 => ?_
  have hp0 : ∀ (φ1 φ2 : Prop) (S1 S2 : SepProp),
      ((⌜φ1⌝ ∗ ptsTo src .full bs1 ∗ S1) ∗ (⌜φ2⌝ ∗ ptsTo (src + BitVec.ofNat 64 n1) .full bs2 ∗ S2)) =
      (⌜φ1⌝ ∗ ⌜φ2⌝ ∗ (ptsTo src .full bs1 ∗ ptsTo (src + BitVec.ofNat 64 n1) .full bs2) ∗ (S1 ∗ S2)) := by
    intros; sep_perm
  rw [hp0]; refine pure_sepConj_elim_left fun ⟨hl1, hr1⟩ => pure_sepConj_elim_left fun ⟨hl2, hr2⟩ => ?_
  have h12 : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
    intro p; have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) h12).symm
    rwa [hl1] at ha
  have hpost_d : ∀ dst : BitVec 64, dst.toNat + (n1 + n2) ≤ 2 ^ 64 →
      (ptsTo dst .full (bs1 ++ bs2) ∗ (B1 ∗ B2) ⊢ P1 dst ∗ P2 (dst + BitVec.ofNat 64 n1)) := by
    intro dst hd
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hsum_eq dst]
    have hp2 : ((ptsTo dst .full bs1 ∗ ptsTo (dst + BitVec.ofNat 64 n1) .full bs2) ∗ (B1 ∗ B2)) =
        ((ptsTo dst .full bs1 ∗ B1) ∗ (ptsTo (dst + BitVec.ofNat 64 n1) .full bs2 ∗ B2)) := by sep_perm
    rw [hp2]; exact Entails.trans (sepConj_mono_left _ (hr1 dst (by omega))) (sepConj_mono_right _ (hr2 _ hdst2))
  refine Entails.trans ?_ (sepExists_intro (fun raw => ∃ₛ Bk : SepProp, _) (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (B1 ∗ B2))
  rw [hsum_eq src, pure_eq_emp ⟨by simp [hl1, hl2], hpost_d⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp)
    (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1))) (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 := by
  dsimp only [RustVecU8Own]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  let H := if cap = 0 then emp else (ptsTo bp .full bs ∗ if Dfrac.full = Dfrac.full then ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap else emp)
  have h := ireloc_frame_r H (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 bs.length)) src; dsimp only at h
  have ha : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ H) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ H) := by simp only [sepConj_assoc]
  rw [ha]; refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hle, hc63, hne, hbnd⟩, emp_sepConj]; exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc, H]; exact Entails.rfl)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 := by
  dsimp only [VecProtoMessageKeyOwn]; refine ireloc_exists fun cap => ireloc_exists fun bp => ?_
  intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4, h5, h6⟩ => ?_
  let H := if cap = 0 then emp else (ProtoMessageKeySliceOwn block bp .full mks ∗ if Dfrac.full = Dfrac.full then ptsToUninit (bp + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗ block bp (104 * cap) else emp)
  have h := ireloc_frame_r H (ireloc_hdr24 (BitVec.ofNat 64 cap) bp (BitVec.ofNat 64 mks.length)) src; dsimp only at h
  have ha : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 mks.length) ∗ H) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 mks.length)) ∗ H) := by simp only [sepConj_assoc]
  rw [ha]; refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
  rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, h1, h2, h3, h4, h5, h6⟩, emp_sepConj]; exact Entails.trans (hr dst hd) (by simp only [sepConj_assoc, H]; exact Entails.rfl)⟩, emp_sepConj]
  exact Entails.rfl

private theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => ?_
    intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hlen ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h
    refine Entails.trans h (sepExists_mono fun raw => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
    rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hlen⟩, emp_sepConj]; exact hr dst hd⟩, emp_sepConj]; exact Entails.rfl
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => ?_
    intro src; dsimp only; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index)) (hpad ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗ ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗ ptsTo ((p + 24#64) + 4#64) .full pad) := by
      intro p; rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    rw [heq src]
    refine Entails.trans h32 (sepExists_mono fun raw => sepExists_mono fun B => pure_sepConj_elim_left fun ⟨hl, hr⟩ => ?_)
    rw [pure_eq_emp ⟨hl, fun dst hd => by rw [pure_eq_emp ⟨hd, hpad⟩, emp_sepConj, heq dst]; exact hr dst hd⟩, emp_sepConj]; exact Entails.rfl

private theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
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
    refine Entails.trans ?_ (sepExists_intro (fun raw => ∃ₛ B : SepProp, _) [])
    refine Entails.trans ?_ (sepExists_intro _ emp)
    rw [pure_eq_emp ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩,
        emp_sepConj, ptsTo_nil, emp_sepConj]; exact Entails.rfl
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


end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b
