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
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3c
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3d
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3t

/-!
# `try_decrypt_with_state<Coins>` DH Ratchet Step (`Cli.HandshakeTryDecrypt3`)

Proves `+0x9e4..+0xc04 -> +0x3ec` (`dh_step_ensure_cap`, `dh_step_push_trim_finish`) and assembles
`try_decrypt_dh_ratchet_step` (`+0x4f8..+0xc04 -> +0x3ec`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsTo_nil ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right sepImp_mp ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey ChainKey
  RatchetState TripleRatchet MessageType)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte RustVecU8Own PublicKeyAt PrivateKeyAt IdentityKeyAt KeyPairAt ChainKeyAt
  OptSenderChainAt VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn RatchetStateOwn TripleRatchetOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom ptsToU64_pair_eq pack_rustVecU8Own_full_exact)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit SimdCsEq simdCsEq_v8_15
  alloc_u8_pure memcpy_u8_pure reloc_optChainKey ofNat64_toNat)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalDhRatchetStep tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx td_memcpy_uninit_ok TryDecSavedGprs)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3t (trim_loop_x29)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (simdCsEq_call leBytes32_word32_eq)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b (
  hrm_dealloc_no_refund_ok absorb_pts leBytes128_eq16 readSlice_16_eq ptsTo_split_16_16 ptsTo_split_16_4_12
  publicKey_serialize_len ireloc_protoChainSlice protoChainSlice_append_singleton)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3c (DhStep2Frame dh_step_create_chain1)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3d (
  dhClampPriv dhClampPub dhPrevCtr dh_step_clamp_and_chain2)
attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  ExtDepsProtocol3.chainKeyToPbSpec_frameX16 ExtDepsProtocol3.chainKeyToPbSpec_frameX30
  ExtDepsProtocol3.rawVecGrowOneSpec_frameX16 ExtDepsProtocol3.rawVecGrowOneSpec_frameX30

@[local simp] private theorem keyToBytes32_len (k) : (keyToBytes32 k).length = 32 := by simp [keyToBytes32]
@[local simp] private theorem leBytes128_len (w : BitVec 128) : (leBytes128 w).length = 16 := rfl

local syntax "r_abs" term:max term:max term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_absu" term:max term:max term:max term:max : tactic
local syntax "r_fgt" term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_fgtu" term:max term:max : tactic
local syntax "r_mrg" term:max term:max term:max term:max : tactic

macro_rules
  | `(tactic| r_abs $b $p $m $n ($hl)) =>
    `(tactic| refine absorb_pts $b $p $m $n (by decide) (by (try simp only [BitVec.add_assoc]); try rfl) (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_absu $b $p $m $n) =>
    `(tactic| refine absorb_pts $b $p $m $n (by decide) (by (try simp only [BitVec.add_assoc]); try rfl) (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.writeSlice, Carbon.Pure.readSlice]) ?_)
  | `(tactic| r_fgt $p $n ($hl)) =>
    `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_fgtu $p $n) =>
    `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.writeSlice, Carbon.Pure.readSlice]) ?_)
  | `(tactic| r_mrg $b $q $m $n) =>
    `(tactic| refine reaches_merge_uninit $b $m $n (by decide) (by rw [show $b + BitVec.ofNat 64 $m = $q by (try simp only [BitVec.add_assoc]); try rfl]; sep_frame; exact Entails.rfl) ?_)


/-! ## 3. Stage 3.3 (`+0x9e4..+0xc04 -> +0x3ec`) & Combined `try_decrypt_dh_ratchet_step` -/

set_option maxHeartbeats 400000 in
private theorem dh_step_ensure_cap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa_pb sa_pb stackCap : Nat) (hpl : CliHrmPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rb : MachineRegs) (spF : BitVec 64) (chs : List ProtoChainData)
    (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_top : spF.toNat + 1504 ≤ 2 ^ 64)
    (hcap_stk : pops.callStack ≤ stackCap) (hrc_max : chs.length ≤ 999)
    (hpa : pops.callPhys ≤ pa_pb) (hsa : pops.callSlots ≤ sa_pb)
    (hsp : rb.sp = spF) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ (cap' : Nat) (bufPtr' : BitVec 64) (pa3 sa3 : Nat) (rb' : MachineRegs),
      chs.length + 1 ≤ cap' → cap' < 2 ^ 63 → 104 * cap' < 2 ^ 63 →
      bufPtr' ≠ 0#64 → bufPtr'.toNat % 8 = 0 → bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64 →
      pa_pb - pops.callPhys ≤ pa3 → sa_pb - pops.callSlots ≤ sa3 →
      rb'.sp = spF → rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 →
      rb'.x26 = BitVec.ofNat 64 chs.length → rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      SimdCsEq rb0 rb' →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xaa8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow spF stackCap ∗
          ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 cap') ∗
          ptsToU64 (spF + 0x40#64) .full bufPtr' ∗
          ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 chs.length) ∗
          ProtoChainSliceOwn m.Block bufPtr' .full chs ∗
          ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap' - chs.length)) ∗
          m.Block bufPtr' (104 * cap') ∗ m.Heap pa3 sa3 ∗ KeepFrame) RetPost) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xa90#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF stackCap ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗ m.Heap pa_pb sa_pb ∗ KeepFrame) RetPost := by
  have hvenaa4 := hpl.no_veneers tryDecryptWithStateAtom.id 0xaa4
  have hr : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp ⊢; rw [hsp]
  conv => enter [3, 2, 1, 1]; rw [hr]
  dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨cap, bufPtr, _, hle_cap, hcap63, h104lt, hbnz, hbal, hbbnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  sym_steps to 0xa9c; sym_branch hb_ne
  · have hlt_cap : chs.length < cap := by
      refine Nat.lt_of_le_of_ne hle_cap fun heq => ?_; rw [heq] at hb_ne; simp at hb_ne
    have hcap_ne0 : cap ≠ 0 := by omega
    simp only [hcap_ne0, ↓reduceIte]; sym_bind_regs rb'
    refine Reaches.mono_pre (by sep_frame) (hk cap bufPtr pa_pb sa_pb rb' (by omega) hcap63 h104lt hbnz hbal hbbnd
      (Nat.sub_le _ _) (Nat.sub_le _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
  · have heq_cap : chs.length = cap := by
      rw [bne_eq_false_iff_eq] at hb_ne; have hsub := congrArg BitVec.toNat hb_ne
      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at hsub; exact hsub
    subst heq_cap; sym_steps to 0xaa4; have h_al38 : (spF + 56#64).toNat % 8 = 0 := by bv_omega
    cases chs with
    | nil =>
      simp only [List.length_nil, ↓reduceIte]; sym_call (pext.grow_one_chain_ok (spF + 56#64) bufPtr 0 [] pa_pb sa_pb (by decide))
      have hs_g := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨newCap, newBufPtr, pa3, sa3, hgt, hnc63, h104nc, hnbnz, hnbal, hnbbnd, hpa3, hsa3⟩
      sym_bind_regs rb'; rw [Nat.sub_zero]
      refine Reaches.mono_pre ?_ (hk newCap newBufPtr pa3 sa3 rb' (by simp; omega) hnc63 h104nc hnbnz hnbal hnbbnd hpa3 hsa3
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs_g)
      simp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, Nat.sub_zero, ptsTo_nil, emp_sepConj, BitVec.add_zero]; sep_frame
    | cons ch0 chsRest =>
      simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, Nat.mul_zero]; simp only [List.length_cons] at hrc_max
      have hmax62 : 104 * max 4 (2 * (chsRest.length + 1)) < 2 ^ 62 := by omega
      refine reaches_apply_sub (ireloc_protoChainSlice m.Block (ch0 :: chsRest) (by omega) bufPtr) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨usedBytes, B, hub_len, hub_pack⟩; simp only [List.length_cons] at hub_len
      rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * (chsRest.length + 1))) 0 =
            ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * (chsRest.length + 1) - usedBytes.length) by
          rw [hub_len, Nat.sub_self]]
      sym_call (pext.grow_one_chain_ok (spF + 56#64) bufPtr (chsRest.length + 1) usedBytes pa_pb sa_pb (by omega))
      have hs_g := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨newCap, newBufPtr, pa3, sa3, hgt, hnc63, h104nc, hnbnz, hnbal, hnbbnd, hpa3, hsa3⟩; sym_bind_regs rb'
      rw [hub_len, show 104 * newCap - 104 * (chsRest.length + 1) = 104 * (newCap - (chsRest.length + 1)) by omega]
      refine reaches_apply_sub (hub_pack newBufPtr (by simp only [List.length_cons]; omega)) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (by simp only [List.length_cons]; sep_frame)
        (hk newCap newBufPtr pa3 sa3 rb' (by simp only [List.length_cons]; omega)
          hnc63 h104nc hnbnz hnbal hnbbnd hpa3 hsa3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs_g)

private def dhNextRatchetState (rs : RatchetState) (theirEk newPub : PublicKey)
    (newPriv : PrivateKey) (recvCk sendCk : ChainKey) (rk2Bs : List (BitVec 8)) (prevCtr : BitVec 32) : RatchetState :=
  let appended := rs.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
  { rs with rootKey := bytesToKey32 rk2Bs, senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩,
            receiverChains := appended.drop (appended.length - 5), previousCounter := prevCtr }

private theorem add_offset_bound (p : BitVec 64) (off sz bound : Nat)
    (hp : p.toNat + bound ≤ 2 ^ 64) (hle : off + sz ≤ bound) (hsz : 0 < sz := by decide) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem pack_empty_vecU8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hbnd : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own block p .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, by decide, by decide, by decide⟩, emp_sepConj]; exact Entails.rfl

private theorem pack_empty_vecMk (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hbnd : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      VecProtoMessageKeyOwn block p .full [] := by
  unfold VecProtoMessageKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; exact Entails.rfl

private theorem pack_vecProtoChain_nonempty (block : BitVec 64 → Nat → SepProp)
    (p bufPtr : BitVec 64) (cap : Nat) (xs : List ProtoChainData)
    (hp : p.toNat + 24 ≤ 2 ^ 64) (hc_nz : cap ≠ 0) (hle : xs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (h104 : 104 * cap < 2 ^ 63) (hbnz : bufPtr ≠ 0#64) (hbal : bufPtr.toNat % 8 = 0) (hbbnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 xs.length) ∗ ProtoChainSliceOwn block bufPtr .full xs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * xs.length)) (104 * (cap - xs.length)) ∗
      block bufPtr (104 * cap)) ⊢ VecProtoChainOwn block p .full xs := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hc_nz, ↓reduceIte]; rw [pure_eq_emp ⟨hp, hle, hc63, h104, hbnz, hbal, hbbnd⟩, emp_sepConj]; exact Entails.rfl

private def DhStep2bFrame (block : BitVec 64 → Nat → SepProp)
    (spF sretPtr receiverPtr senderPtr : BitVec 64) (sp0_10 mid190 : SepProp) (chs : List ProtoChainData)
    (msgW24 smCtr prevCtr : BitVec 32) (tr : TripleRatchet (List (BitVec 8)))
    (padRs rk2Bs : List (BitVec 8)) (newPub : PublicKey) (newPriv : PrivateKey)
    (recvCk sendCk : ChainKey) (rb0 : MachineRegs) : SepProp :=
  ptsToUninit sretPtr 48 ∗ sp0_10 ∗
  ptsTo (spF + 0x10#64) .full (((keyToBytes32 sendCk.key).drop 16).take 4) ∗
  ptsToUninit (spF + 0x14#64) 8 ∗ ptsToU32 (spF + 0x1c#64) .full msgW24 ∗
  ptsToU64 (spF + 0x20#64) .full receiverPtr ∗ ptsToU32 (spF + 0x28#64) .full smCtr ∗
  ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToU64 (spF + 0x30#64) .full senderPtr ∗
  VecProtoChainOwn block (spF + 0x38#64) .full chs ∗
  ptsToUninit (spF + 0x50#64) 0x68 ∗ ptsTo (spF + 0xb8#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) ∗
  ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (spF + 0xe0#64) .full prevCtr ∗ ptsTo (spF + 0xe4#64) .full padRs ∗
  RustVecU8Own block (spF + 0xe8#64) .full tr.pqrState ∗
  IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗
  IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
  ptsToUninit (spF + 0x140#64) 0x50 ∗ mid190 ∗ ChainKeyAt (spF + 0x3d0#64) .full recvCk ∗
  ptsToUninit (spF + 0x3f4#64) 0x0c ∗ PublicKeyAt (spF + 0x400#64) .full newPub ∗
  PrivateKeyAt (spF + 0x420#64) .full newPriv ∗ ptsToUninit (spF + 0x440#64) 0x80 ∗
  ptsTo (spF + 0x4c0#64) .full (((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ++
    (keyToBytes32 recvCk.key).take 16) ∗
  ptsTo (spF + 0x4e0#64) .full (((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ++
    (keyToBytes32 sendCk.key).take 16) ∗
  ptsToUninit (spF + 0x500#64) 0x80 ∗ TryDecSavedGprs spF rb0

private def DhStepDoneCont {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (rb0 : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk newPub : PublicKey) (newPriv : PrivateKey)
    (recvCk sendCk : ChainKey) (rk2Bs : List (BitVec 8)) (smCtr prevCtr : BitVec 32)
    (msgType : MessageType) (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (pa_base sa_base : Nat) : Prop :=
  ∀ (pa3 sa3 : Nat) (rb4 : MachineRegs),
    pa_base ≤ pa3 → sa_base ≤ sa3 →
    rb4.sp = rb0.sp - 0x5e0#64 → rb4.x29 = (rb0.sp - 0x5e0#64) + 0x580#64 →
    rb4.x11 = (rb0.sp - 0x5e0#64) + 0x2c0#64 → rb4.x19 = sretPtr →
    rb4.x20 = (rb0.sp - 0x5e0#64) + 0x140#64 → rb4.x21 = statePtr → rb4.x22 = smPtr →
    rb4.x23 = (rb0.sp - 0x5e0#64) + 0x500#64 → rb4.x24.truncate 8 = messageTypeByte msgType →
    rb4.x25 = (rb0.sp - 0x5e0#64) + 0x190#64 →
    leBytes32 (rb4.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4 → SimdCsEq rb0 rb4 →
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x3ec#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow (rb0.sp - 0x5e0#64)
        (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
        ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 0x5e0#64) 0x20 ∗
        ptsToU64 ((rb0.sp - 0x5e0#64) + 0x20#64) .full receiverPtr ∗
        ptsToU32 ((rb0.sp - 0x5e0#64) + 0x28#64) .full smCtr ∗
        ptsToUninit ((rb0.sp - 0x5e0#64) + 0x2c#64) 4 ∗
        ptsToU64 ((rb0.sp - 0x5e0#64) + 0x30#64) .full senderPtr ∗
        TripleRatchetOwn m.Block ((rb0.sp - 0x5e0#64) + 0x38#64) .full
          { tr with ratchet := dhNextRatchetState tr.ratchet theirEk newPub newPriv recvCk sendCk rk2Bs prevCtr } ∗
        ptsToUninit ((rb0.sp - 0x5e0#64) + 0x140#64) 0x170 ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0x2b0#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo ((rb0.sp - 0x5e0#64) + 0x2c0#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit ((rb0.sp - 0x5e0#64) + 0x2d0#64) 0x2b0 ∗
        TryDecSavedGprs (rb0.sp - 0x5e0#64) rb0 ∗ m.Heap pa3 sa3 ∗ KeepFrame) RetPost

private theorem leBytes128_32_0 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 0) = xs.take 16 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
private theorem leBytes128_32_16 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 16) = xs.drop 16 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]

set_option maxHeartbeats 400000 in
private theorem dh_step_finish_to_3ec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (pa_base sa_base pa3 sa3 : Nat) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (rb0 rbT : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk newPub : PublicKey) (newPriv : PrivateKey)
    (recvCk sendCk : ChainKey) (padRs rk2Bs : List (BitVec 8))
    (smCtr prevCtr msgW24 : BitVec 32) (msgType : MessageType)
    (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (_hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0) (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64)
    (hpadRs : padRs.length = 4) (hpa3 : pa_base ≤ pa3) (hsa3 : sa_base ≤ sa3)
    (hmsg24 : msgW24.truncate 8 = messageTypeByte msgType)
    (hspT : rbT.sp = rb0.sp - 0x5e0#64) (h29T : rbT.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (h19T : rbT.x19 = sretPtr) (h20T : rbT.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (h21T : rbT.x21 = statePtr) (h22T : rbT.x22 = smPtr)
    (h23T : rbT.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (h25T : rbT.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hw28T : leBytes32 (rbT.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4) (hsT : SimdCsEq rb0 rbT)
    (hk_done : DhStepDoneCont pl ctx m pops rb0 sretPtr statePtr senderPtr receiverPtr smPtr
      tr theirEk newPub newPriv recvCk sendCk rk2Bs smCtr prevCtr msgType KeepFrame RetPost pa_base sa_base) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xba8#64)
      (ctx ∗ regsOwn rbT ∗ StackBelow (rb0.sp - 0x5e0#64)
        (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
        DhStep2bFrame m.Block (rb0.sp - 0x5e0#64) sretPtr receiverPtr senderPtr
          (ptsToUninit (rb0.sp - 0x5e0#64) 0x10) (ptsToUninit ((rb0.sp - 0x5e0#64) + 0x190#64) 0x240)
          ((dhNextRatchetState tr.ratchet theirEk newPub newPriv recvCk sendCk rk2Bs prevCtr).receiverChains.map .ofReceiverChain)
          msgW24 smCtr prevCtr tr padRs rk2Bs newPub newPriv recvCk sendCk rb0 ∗
        m.Heap pa3 sa3 ∗ KeepFrame) RetPost := by
  let spF := rb0.sp - 0x5e0#64
  dsimp only [DhStep2bFrame, ptsToU64]; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hrT : rbT =
      { rbT with
        sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr,
        x22 := smPtr, x23 := spF + 0x500#64, x25 := spF + 0x190#64, x29 := spF + 0x580#64 } := by
    rcases rbT with ⟨⟩; dsimp only at hspT h19T h20T h21T h22T h23T h25T h29T ⊢
    rw [hspT, h19T, h20T, h21T, h22T, h23T, h25T, h29T]
  rw [congrArg regsOwn hrT]
  dsimp only [PublicKeyAt, PrivateKeyAt]; sym_open_inv as ⟨_, _⟩
  have hnp32 := newPub.bytes.toList_length; have hns32 := newPriv.bytes.toList_length
  have hck32 : (keyToBytes32 recvCk.key).length = 32 := by simp [keyToBytes32]
  have hsck32 : (keyToBytes32 sendCk.key).length = 32 := by simp [keyToBytes32]
  r_mrg (spF + 0x140#64) (spF + 0x190#64) 0x50 0x240
  have hsplit_2b0 : ptsToUninit (spF + 0x140#64) 0x290 =
      (ptsToUninit (spF + 0x140#64) 0x170 ∗ ptsToUninit (spF + 0x2b0#64) 32 ∗ ptsToUninit (spF + 0x2d0#64) 0x100) := by
    rw [show (0x290 : Nat) = 0x170 + (32 + 0x100) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hsplit_440 : ptsToUninit (spF + 0x440#64) 0x80 =
      (ptsToUninit (spF + 0x440#64) 16 ∗ ptsToUninit (spF + 0x450#64) 32 ∗ ptsToUninit (spF + 0x470#64) 32 ∗
        ptsToUninit (spF + 0x490#64) 16 ∗ ptsToUninit (spF + 0x4a0#64) 32) := by
    rw [show (0x80 : Nat) = 16 + (32 + (32 + (16 + 32))) from rfl]; repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hsplit_2b0, Entails.of_eq hsplit_440]
  sym_steps to 0x3ec; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (repeat rw [Carbon.Pure.readSlice_zero_exact (by simp [hck32, hsck32])])
  (repeat rw [leBytes128_32_0 (by simp [hnp32, hns32, hck32, hsck32])])
  (repeat rw [leBytes128_32_16 (by simp [hnp32, hns32, hck32, hsck32])])
  (repeat rw [List.take_left' (by simp [hck32, hsck32])])
  (repeat rw [List.drop_left' (by simp [hck32, hsck32])])
  simp only [List.take_append_drop]
  rw [leBytes32_word32_eq (by simp [hsck32])]; sym_bind_regs rb4
  have hx24_4 : rb4.x24.truncate 8 = messageTypeByte msgType := by
    rw [show rb4.x24 = BitVec.zeroExtend 64 msgW24 from rfl, show (BitVec.zeroExtend 64 msgW24).truncate 8 = msgW24.truncate 8 by bv_omega]; exact hmsg24
  have hpack_sc : (ptsTo (spF + 0x50#64) .full (leBytes32 1#32) ∗
      ptsTo (spF + 0x54#64) .full (newPub.bytes.toList.take 16) ∗ ptsTo (spF + 0x64#64) .full (newPub.bytes.toList.drop 16) ∗
      ptsTo (spF + 0x74#64) .full (newPriv.bytes.toList.take 16) ∗ ptsTo (spF + 0x84#64) .full (newPriv.bytes.toList.drop 16) ∗
      ptsTo (spF + 0x94#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
      ptsTo (spF + 0xa4#64) .full (((keyToBytes32 sendCk.key).drop 16).take 4) ∗
      ptsTo (spF + 0xa8#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index)) ⊢
      OptSenderChainAt (spF + 0x50#64) .full (some ⟨⟨newPub, newPriv⟩, sendCk⟩) := by
    dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have s := ptsTo_append (addr := spF + 0xa8#64) (dq := .full) (bs1 := (keyToBytes32 sendCk.key).drop 20) (bs2 := leBytes32 sendCk.index) (by simp [hsck32])
    rw [show ((keyToBytes32 sendCk.key).drop 20).length = 12 by simp [hsck32], show (spF + 0xa8#64) + 12#64 = spF + 0xb4#64 by rw [BitVec.add_assoc]; rfl] at s
    rw [s, ptsTo_split_16_16 (spF + 0x54#64) .full newPub.bytes.toList hnp32 (add_offset_bound spF 0x54 32 1504 hsp_top (by decide)),
        ptsTo_split_16_16 (spF + 0x74#64) .full newPriv.bytes.toList hns32 (add_offset_bound spF 0x74 32 1504 hsp_top (by decide)),
        ptsTo_split_16_4_12 (spF + 0x94#64) .full (keyToBytes32 sendCk.key) hsck32 (add_offset_bound spF 0x94 32 1504 hsp_top (by decide))]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp (add_offset_bound spF 0x50 104 1504 hsp_top (by decide)), emp_sepConj,
        pure_eq_emp (add_offset_bound spF 0x54 64 1504 hsp_top (by decide)), emp_sepConj,
        pure_eq_emp (add_offset_bound spF 0x54 32 1504 hsp_top (by decide)), emp_sepConj,
        pure_eq_emp (add_offset_bound spF 0x74 32 1504 hsp_top (by decide)), emp_sepConj,
        pure_eq_emp (add_offset_bound spF 0x94 36 1504 hsp_top (by decide)), emp_sepConj]; sep_perm
  refine reaches_apply_sub hpack_sc (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨rs', hrs'⟩ : ∃ r, r = dhNextRatchetState tr.ratchet theirEk newPub newPriv recvCk sendCk rk2Bs prevCtr := ⟨_, rfl⟩; rw [← hrs']
  have hpack_tr : (VecProtoChainOwn m.Block (spF + 0x38#64) .full (rs'.receiverChains.map .ofReceiverChain) ∗
      OptSenderChainAt (spF + 0x50#64) .full (some ⟨⟨newPub, newPriv⟩, sendCk⟩) ∗
      ptsTo (spF + 0xb8#64) .full (keyToBytes32 (bytesToKey32 rk2Bs)) ∗
      ptsToU64 (spF + 0xd8#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (spF + 0xe0#64) .full prevCtr ∗ ptsTo (spF + 0xe4#64) .full padRs ∗
      RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
      IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn m.Block (spF + 0x38#64) .full { tr with ratchet := rs' } := by
    rw [hrs']; dsimp only [TripleRatchetOwn, RatchetStateOwn, dhNextRatchetState]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp (add_offset_bound spF 0x38 264 1504 hsp_top (by decide)), emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padRs))
    rw [pure_eq_emp ⟨add_offset_bound spF 0x38 176 1504 hsp_top (by decide), hpadRs⟩, emp_sepConj]; sep_perm
  refine reaches_apply_sub hpack_tr (by sep_frame; exact Entails.rfl) ?_
  dsimp only [ChainKeyAt, ptsToU32]; sym_open_inv as ⟨_⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  r_abs spF (spF + 0x10#64) 0x10 4 (simp [hsck32]); r_mrg spF (spF + 0x14#64) 0x14 8; r_abs spF (spF + 0x1c#64) 0x1c 4 (rfl)
  r_abs (spF + 0x2d0#64) (spF + 0x3d0#64) 0x100 32 (exact hck32); r_abs (spF + 0x2d0#64) (spF + 0x3f0#64) 0x120 4 (rfl)
  r_mrg (spF + 0x2d0#64) (spF + 0x3f4#64) 0x124 0x0c; r_abs (spF + 0x2d0#64) (spF + 0x400#64) 0x130 32 (exact hnp32)
  r_abs (spF + 0x2d0#64) (spF + 0x420#64) 0x150 32 (exact hns32); r_mrg (spF + 0x2d0#64) (spF + 0x440#64) 0x170 16
  r_abs (spF + 0x2d0#64) (spF + 0x450#64) 0x180 32 (exact hnp32); r_abs (spF + 0x2d0#64) (spF + 0x470#64) 0x1a0 32 (exact hns32)
  r_abs (spF + 0x2d0#64) (spF + 0x490#64) 0x1c0 16 (simp [hsck32]); r_mrg (spF + 0x2d0#64) (spF + 0x4a0#64) 0x1d0 32
  r_abs (spF + 0x2d0#64) (spF + 0x4c0#64) 0x1f0 32 (simp [hck32]); r_abs (spF + 0x2d0#64) (spF + 0x4e0#64) 0x210 32 (simp [hsck32])
  r_mrg (spF + 0x2d0#64) (spF + 0x500#64) 0x230 0x80
  rw [hrs']; exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_frame)
    (hk_done pa3 sa3 rb4 hpa3 hsa3 rfl rfl rfl rfl rfl rfl rfl rfl hx24_4 rfl hw28T (simdCsEq_v8_15 hsT))

set_option maxHeartbeats 400000 in
private theorem dh_step_push_after_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa_pb sa_pb : Nat) (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (rb0 rbPb : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr serPtr allocPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk newPub : PublicKey) (newPriv : PrivateKey)
    (recvCk sendCk : ChainKey) (padRs rk2Bs : List (BitVec 8))
    (smCtr prevCtr msgW24 : BitVec 32) (msgType : MessageType)
    (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0) (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64)
    (hrc_max : tr.ratchet.receiverChains.length ≤ 999)
    (hpadRs : padRs.length = 4) (hpa_pb : pops.callPhys ≤ pa_pb) (hsa_pb : pops.callSlots ≤ sa_pb)
    (hser_ne : serPtr ≠ 0#64) (halloc_ne : allocPtr ≠ 0#64) (halloc_bnd : allocPtr.toNat + 33 ≤ 2 ^ 64)
    (hmsg24 : msgW24.truncate 8 = messageTypeByte msgType)
    (hsp_pb : rbPb.sp = rb0.sp - 0x5e0#64) (hx29_pb : rbPb.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hx19_pb : rbPb.x19 = sretPtr) (hx20_pb : rbPb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx21_pb : rbPb.x21 = statePtr) (hx22_pb : rbPb.x22 = smPtr)
    (hx23_pb : rbPb.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hx24_pb : rbPb.x24 = 33#64)
    (hx25_pb : rbPb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx27_pb : rbPb.x27 = serPtr)
    (hw28_pb : leBytes32 (rbPb.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4)
    (hs_pb : SimdCsEq rb0 rbPb)
    (hk_done : DhStepDoneCont pl ctx m pops rb0 sretPtr statePtr senderPtr receiverPtr smPtr
      tr theirEk newPub newPriv recvCk sendCk rk2Bs smCtr prevCtr msgType KeepFrame RetPost
      (pa_pb - pops.callPhys) (sa_pb - pops.callSlots)) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xa90#64)
      (ctx ∗ regsOwn rbPb ∗ StackBelow (rb0.sp - 0x5e0#64)
        (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
        DhStep2bFrame m.Block (rb0.sp - 0x5e0#64) sretPtr receiverPtr senderPtr
          (ptsToUninit (rb0.sp - 0x5e0#64) 8 ∗ ptsToU64 ((rb0.sp - 0x5e0#64) + 8#64) .full allocPtr)
          (OptProtoChainKeyOwn m.Block ((rb0.sp - 0x5e0#64) + 0x190#64) .full (some (.ofChainKey recvCk)) ∗
            ptsToUninit ((rb0.sp - 0x5e0#64) + 0x1b0#64) 0x220)
          (tr.ratchet.receiverChains.map .ofReceiverChain)
          msgW24 smCtr prevCtr tr padRs rk2Bs newPub newPriv recvCk sendCk rb0 ∗
        ptsTo allocPtr .full theirEk.serialize ∗ m.Block allocPtr 33 ∗
        ptsTo serPtr .full theirEk.serialize ∗ m.Block serPtr 33 ∗
        m.Heap pa_pb sa_pb ∗ KeepFrame) RetPost := by
  let spF := rb0.sp - 0x5e0#64
  let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
  dsimp only [DhStep2bFrame, ptsToU64]; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hvenafc := hpl.no_veneers tryDecryptWithStateAtom.id 0xafc
  have hser_len := publicKey_serialize_len theirEk
  obtain ⟨chs, hchs⟩ : ∃ l, l = tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain := ⟨_, rfl⟩
  have hchs_len : chs.length = tr.ratchet.receiverChains.length := by rw [hchs]; exact List.length_map _
  refine Reaches.mono_pre ?hmono
    (dh_step_ensure_cap m F K pops pa_pb sa_pb innerNeed hpl hcode pext rb0 rbPb spF chs ?keep RetPost
      hsp_al hsp_top (by omega) (by rw [hchs_len]; exact hrc_max) hpa_pb hsa_pb hsp_pb hs_pb ?_)
  case hmono => refine sepConj_mono_right ctx ?_; rw [← hchs]; sep_frame; exact Entails.rfl
  intro cap' bufPtr' pa3 sa3 rbG hchle hcap63 h104lt hbnz hbal hbbnd hpa3 hsa3
    hspG h19G h20G h21G h22G h23G h24G h25G h26G h27G h28G h29G hsG
  have hrG : rbG =
      { rbG with
        sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr,
        x22 := smPtr, x23 := spF + 0x500#64, x24 := 33#64, x25 := spF + 0x190#64,
        x26 := BitVec.ofNat 64 chs.length, x27 := serPtr, x29 := spF + 0x580#64 } := by
    cases rbG; dsimp only at hspG h19G h20G h21G h22G h23G h24G h25G h26G h27G h29G ⊢
    rw [hspG, h19G, hx19_pb, h20G, hx20_pb, h21G, hx21_pb, h22G, hx22_pb, h23G, hx23_pb,
        h24G, hx24_pb, h25G, hx25_pb, h26G, h27G, hx27_pb, h29G, hx29_pb]
  conv => enter [3, 2, 1, 1]; rw [hrG]
  obtain ⟨elemPtr, helemPtr⟩ : ∃ p, p = bufPtr' + BitVec.ofNat 64 (104 * chs.length) := ⟨_, rfl⟩
  have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    rw [helemPtr, BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsplit_elem : ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap' - chs.length)) =
      (ptsToUninit elemPtr 104 ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (chs.length + 1))) (104 * (cap' - (chs.length + 1)))) := by
    rw [← helemPtr]
    have s := ptsToUninit_add (addr := elemPtr) (m := 104) (n := 104 * (cap' - (chs.length + 1))) (by omega)
    have ha : elemPtr + BitVec.ofNat 64 104 = bufPtr' + BitVec.ofNat 64 (104 * (chs.length + 1)) := by
      rw [helemPtr, BitVec.add_assoc]
      refine congrArg (bufPtr' + ·) (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (BitVec.ofNat 64 104).toNat = 104 from rfl,
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [show 104 * (cap' - chs.length) = 104 + 104 * (cap' - (chs.length + 1)) by omega, s, ha]
  sep_rw [Entails.of_eq hsplit_elem]
  refine reaches_apply_sub (reloc_optChainKey m.Block .full (some (.ofChainKey recvCk)) (spF + 0x190#64) (elemPtr + 72#64)
    (add_offset_bound elemPtr 72 32 104 helem_bnd (by decide)))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ckPbBs, hckPb32⟩
  rw [ptsTo_split_16_16 (spF + 0x190#64) .full ckPbBs hckPb32 (add_offset_bound spF 0x190 32 1504 hsp_top (by decide))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmadd_eq : bufPtr' + BitVec.ofNat 64 chs.length * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = elemPtr := by
    rw [helemPtr]; refine congrArg (bufPtr' + ·) (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_mul, ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
        ofNat64_toNat (by omega), Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hinc_eq : BitVec.ofNat 64 chs.length + 1#64 = BitVec.ofNat 64 (chs.length + 1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl,
        ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  sym_steps to 0xabc; simp only [hmadd_eq, hinc_eq]; sym_steps to 0xaec; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, hckPb32])]); (repeat rw [readSlice_16_eq (by simp [hckPb32])])
  sym_steps to 0xaf0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq elemPtr 33#64 allocPtr).symm,
          Entails.of_eq (ptsToU64_pair_eq (elemPtr + 16#64) 33#64 0#64).symm,
          Entails.of_eq (ptsToU64_pair_eq (elemPtr + 32#64) 1#64 0#64).symm,
          Entails.of_eq (ptsToU64_pair_eq (elemPtr + 48#64) 0#64 8#64).symm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨newCh, hnewCh⟩ : ∃ c, c = ProtoChainData.ofReceiverChain ⟨theirEk, some recvCk, []⟩ := ⟨_, rfl⟩
  have hpack_srk : (ptsToU64 elemPtr .full 33#64 ∗ ptsToU64 (elemPtr + 8#64) .full allocPtr ∗
      ptsToU64 (elemPtr + 16#64) .full 33#64 ∗ ptsTo allocPtr .full theirEk.serialize ∗ m.Block allocPtr 33) ⊢
      RustVecU8Own m.Block elemPtr .full newCh.senderRatchetKey := by
    rw [hnewCh]; dsimp only [ProtoChainData.ofReceiverChain]
    have h24 : elemPtr.toNat + 24 ≤ 2 ^ 64 := by omega
    have hpack := pack_rustVecU8Own_full_exact (block := m.Block) (hdrPtr := elemPtr)
      (bufPtr := allocPtr) (bs := theirEk.serialize)
      ⟨h24, Nat.le_refl _, by rw [hser_len]; decide, halloc_ne, by rw [hser_len]; exact halloc_bnd⟩
      (by rw [hser_len]; decide)
    simpa only [hser_len] using hpack
  have hpack_srkp : (ptsToU64 (elemPtr + 24#64) .full 0#64 ∗ ptsToU64 (elemPtr + 32#64) .full 1#64 ∗
      ptsToU64 (elemPtr + 40#64) .full 0#64) ⊢ RustVecU8Own m.Block (elemPtr + 24#64) .full newCh.senderRatchetKeyPrivate := by
    rw [hnewCh]; dsimp only [ProtoChainData.ofReceiverChain]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      pack_empty_vecU8 m.Block (elemPtr + 24#64) (add_offset_bound elemPtr 24 24 104 helem_bnd (by decide))
  have hpack_mks : (ptsToU64 (elemPtr + 48#64) .full 0#64 ∗ ptsToU64 (elemPtr + 56#64) .full 8#64 ∗
      ptsToU64 (elemPtr + 64#64) .full 0#64) ⊢ VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full newCh.messageKeys := by
    rw [hnewCh]; dsimp only [ProtoChainData.ofReceiverChain, List.map]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      pack_empty_vecMk m.Block (elemPtr + 48#64) (add_offset_bound elemPtr 48 24 104 helem_bnd (by decide))
  have hpack_ckpb : (ptsTo (elemPtr + 72#64) .full (ckPbBs.take 16) ∗ ptsTo (elemPtr + 88#64) .full (ckPbBs.drop 16) ∗
      (ptsTo (elemPtr + 72#64) .full ckPbBs -∗ OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey recvCk)))) ⊢
      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full newCh.chainKey := by
    rw [hnewCh]; dsimp only [ProtoChainData.ofReceiverChain, Option.map]
    have hsp := ptsTo_split_16_16 (elemPtr + 72#64) .full ckPbBs hckPb32
      (add_offset_bound elemPtr 72 32 104 helem_bnd (by decide))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
    rw [← sepConj_assoc, ← hsp, sepConj_comm]; exact sepImp_mp _ _
  refine reaches_apply_sub hpack_srk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_srkp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_mks (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub hpack_ckpb (by sep_frame; exact Entails.rfl) ?_
  have hpack_ch : (RustVecU8Own m.Block elemPtr .full newCh.senderRatchetKey ∗
      RustVecU8Own m.Block (elemPtr + 24#64) .full newCh.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn m.Block (elemPtr + 48#64) .full newCh.messageKeys ∗
      OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full newCh.chainKey) ⊢
      ProtoChainOwn m.Block elemPtr .full newCh := by
    dsimp only [ProtoChainOwn]; rw [pure_eq_emp helem_bnd, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hpack_ch (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (protoChainSlice_append_singleton m.Block chs bufPtr' newCh (by omega))
    (by rw [← helemPtr]; sep_frame; exact Entails.rfl) ?_
  have hpack_vec : (ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 cap') ∗ ptsToU64 (spF + 64#64) .full bufPtr' ∗
      ptsToU64 (spF + 72#64) .full (BitVec.ofNat 64 (chs.length + 1)) ∗
      ProtoChainSliceOwn m.Block bufPtr' .full (chs ++ [newCh]) ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (chs.length + 1))) (104 * (cap' - (chs.length + 1))) ∗
      m.Block bufPtr' (104 * cap')) ⊢ VecProtoChainOwn m.Block (spF + 0x38#64) .full (chs ++ [newCh]) := by
    simpa only [List.length_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
      pack_vecProtoChain_nonempty m.Block (spF + 0x38#64) bufPtr' cap' (chs ++ [newCh])
        (add_offset_bound spF 0x38 24 1504 hsp_top (by decide)) (by omega)
        (by simp only [List.length_append, List.length_singleton]; exact hchle)
        hcap63 h104lt hbnz hbal hbbnd
  refine reaches_forget_ptsTo serPtr 33 (by sep_frame; exact Entails.rfl) hser_len ?_
  sym_steps to 0xafc; sym_call (hrm_dealloc_no_refund_ok m serPtr 33 pa3 sa3 hpl hrt hm)
  have hcs_fr := ‹CalleeSavedPreserved _ _›; have hs_fr := simdCsEq_call (simdCsEq_v8_15 hsG) hcs_fr
  sym_steps to 0xb04
  refine reaches_apply_sub hpack_vec (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x190#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hckPb32]) ?_
  r_abs (spF + 0x190#64) (spF + 0x1a0#64) 16 16 (simp [hckPb32]); r_mrg (spF + 0x190#64) (spF + 0x1b0#64) 32 0x220
  have hsplit_trim190 : ptsToUninit (spF + 0x190#64) 0x240 = (ptsToUninit (spF + 0x190#64) 104 ∗ ptsToUninit (spF + 0x1f8#64) 0x1d8) := by
    rw [ptsToUninit_add (m := 104) (n := 0x1d8) (by decide), BitVec.add_assoc]; rfl
  have hsplit_trim500 : ptsToUninit (spF + 0x500#64) 0x80 = (ptsToUninit (spF + 0x500#64) 96 ∗ ptsToUninit (spF + 0x560#64) 0x20) := by
    rw [ptsToUninit_add (m := 96) (n := 0x20) (by decide), BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hsplit_trim190, Entails.of_eq hsplit_trim500]; sym_bind_regs rbTr0
  have hx26_tr0 : rbTr0.x26 = BitVec.ofNat 64 (chs ++ [newCh]).length := by dsimp [rbTr0]; simp only [List.length_append, List.length_singleton]
  have hx23_tr0 : rbTr0.x23 = spF + 0x500#64 := by dsimp [rbTr0]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (trim_loop_x29 m pa3 sa3 innerNeed hpl hndef_mc hctx hcode hrt hm spF (chs ++ [newCh]) rb0 rbTr0
      hsp_al (by omega) (by omega) rfl hx23_tr0 hx26_tr0 hs_fr) ?_
  sym_open_inv as ⟨rbT, hspT, h29T, h19T, h20T, h21T, h22T, h23T, h25T, h28T, hsT⟩
  have hw28T : leBytes32 (rbT.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4 := by
    rw [h28T]; dsimp [rbTr0]; rw [h28G]; exact hw28_pb
  r_abs spF (spF + 8#64) 8 8 (rfl); r_mrg (spF + 0x190#64) (spF + 0x1f8#64) 104 0x1d8; r_mrg (spF + 0x500#64) (spF + 0x560#64) 96 0x20
  have hmap_trim : (chs ++ [newCh]).drop ((chs ++ [newCh]).length - 5) =
      (dhNextRatchetState tr.ratchet theirEk newPub newPriv recvCk sendCk rk2Bs prevCtr).receiverChains.map .ofReceiverChain := by
    dsimp only [dhNextRatchetState]; rw [hchs, hnewCh, ← List.map_singleton, ← List.map_append, ← List.map_drop, List.length_map]
  rw [hmap_trim]; exact Reaches.mono_pre (by dsimp only [DhStep2bFrame, ptsToU64]; sep_frame)
    (dh_step_finish_to_3ec m pops (pa_pb - pops.callPhys) (sa_pb - pops.callSlots) pa3 sa3 hcode rb0 rbT
      sretPtr statePtr senderPtr receiverPtr smPtr tr theirEk newPub newPriv recvCk sendCk padRs rk2Bs
      smCtr prevCtr msgW24 msgType KeepFrame RetPost hsp_al hsp_top hpadRs hpa3 hsa3 hmsg24
      hspT h29T h19T h20T h21T h22T h23T h25T hw28T hsT hk_done)

set_option maxHeartbeats 400000 in
private theorem dh_step_push_trim_finish {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa_ser sa_ser : Nat) (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (rb0 rb2 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr serPtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk newPub : PublicKey) (newPriv : PrivateKey)
    (recvCk sendCk : ChainKey) (padRs rk2Bs : List (BitVec 8))
    (smCtr prevCtr msgW24 : BitVec 32) (msgType : MessageType)
    (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0) (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64)
    (hrc_max : tr.ratchet.receiverChains.length ≤ 999)
    (hpadRs : padRs.length = 4) (_hrk2 : rk2Bs.length = 32)
    (hpa_ser : mallocPhysCost 33 + mallocPhysCost 32 + pops.callPhys ≤ pa_ser)
    (hsa_ser : mallocSlotsCost 33 + mallocSlotsCost 32 + pops.callSlots ≤ sa_ser)
    (hser_ne : serPtr ≠ 0#64) (hser_bnd : serPtr.toNat + 33 ≤ 2 ^ 64)
    (hmsg24 : msgW24.truncate 8 = messageTypeByte msgType)
    (hsp : rb2.sp = rb0.sp - 0x5e0#64) (hx29 : rb2.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hx0 : rb2.x0 = serPtr) (hx24 : rb2.x24 = 33#64) (hx19 : rb2.x19 = sretPtr)
    (hx20 : rb2.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx21 : rb2.x21 = statePtr) (hx22 : rb2.x22 = smPtr)
    (hx23 : rb2.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hx25 : rb2.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hw26 : leBytes32 (rb2.x26.truncate 32) = ((keyToBytes32 sendCk.key).drop 16).take 4)
    (hw28 : leBytes32 (rb2.x28.truncate 32) = ((keyToBytes32 recvCk.key).drop 16).take 4)
    (hsimd : SimdCsEq rb0 rb2)
    (hk_done : DhStepDoneCont pl ctx m pops rb0 sretPtr statePtr senderPtr receiverPtr smPtr
      tr theirEk newPub newPriv recvCk sendCk rk2Bs smCtr prevCtr msgType KeepFrame RetPost
      (pa_ser - (mallocPhysCost 33 + mallocPhysCost 32 + pops.callPhys))
      (sa_ser - (mallocSlotsCost 33 + mallocSlotsCost 32 + pops.callSlots))) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x9e4#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 0x5e0#64)
        (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
        DhStep2Frame m.Block (rb0.sp - 0x5e0#64) sretPtr receiverPtr senderPtr
          msgW24 smCtr prevCtr tr padRs rk2Bs newPub newPriv recvCk sendCk rb0 ∗
        ptsTo serPtr .full theirEk.serialize ∗ m.Block serPtr 33 ∗
        m.Heap pa_ser sa_ser ∗ KeepFrame) RetPost := by
  let spF := rb0.sp - 0x5e0#64
  dsimp only [DhStep2Frame]; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven9f4 := hpl.no_veneers tryDecryptWithStateAtom.id 0x9f4
  have hvena04 := hpl.no_veneers tryDecryptWithStateAtom.id 0xa04
  have hvena1c := hpl.no_veneers tryDecryptWithStateAtom.id 0xa1c
  have hvena8c := hpl.no_veneers tryDecryptWithStateAtom.id 0xa8c
  have hr2 : rb2 =
      { rb2 with
        sp := spF, x29 := spF + 0x580#64, x0 := serPtr, x24 := 33#64,
        x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr, x22 := smPtr,
        x23 := spF + 0x500#64, x25 := spF + 0x190#64 } := by
    cases rb2; dsimp only at hsp hx29 hx0 hx24 hx19 hx20 hx21 hx22 hx23 hx25 ⊢
    rw [hsp, hx29, hx0, hx24, hx19, hx20, hx21, hx22, hx23, hx25]
  conv => enter [3, 2, 1, 1]; rw [hr2]
  have hsplit_sp0 : ptsToUninit spF 0x1c =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 0x10#64) 4 ∗ ptsToUninit (spF + 0x14#64) 8) := by
    rw [show (0x1c : Nat) = 8 + (8 + (4 + 8)) from rfl]; repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hsplit_sp0]
  sym_steps to 0x9f4; simp only [hw26]
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt)
  have hcs_sh := ‹CalleeSavedPreserved _ _›; have hs_sh := simdCsEq_call hsimd hcs_sh
  sym_steps to 0xa04
  have hpure_al := alloc_u8_pure (n := 33) (pa := pa_ser) (sa := sa_ser) (by decide) (by decide) (by omega) (by omega)
  sym_call (rust_alloc_in_runtime_ctx m pa_ser sa_ser hpl.runtime hrt hm)
  have hcs_al := ‹CalleeSavedPreserved _ _›; have hs_al := simdCsEq_call hs_sh hcs_al
  sym_bind_regs rbAl; let allocPtr := rbAl.x0
  sym_open_inv as ⟨halloc_ne, _, _, halloc_le⟩
  have halloc_bnd : allocPtr.toNat + 33 ≤ 2 ^ 64 := by dsimp [allocPtr, rbAl] at *; omega
  sym_steps to 0xa08; sym_branch hb_oom
  · exfalso; rw [beq_iff_eq] at hb_oom; exact halloc_ne hb_oom
  · sym_steps to 0xa1c
    have hser_len := publicKey_serialize_len theirEk
    have hmc_pure := memcpy_u8_pure (n := 33) (by decide) halloc_bnd hser_bnd
    rw [← hser_len] at hmc_pure ⊢; sym_call (td_memcpy_uninit_ok .full theirEk.serialize hpl hctx)
    have hcs_mc := ‹CalleeSavedPreserved _ _›; have hs_mc := simdCsEq_call hs_al hcs_mc
    rw [hser_len]
    have hsplit_pb : ptsToUninit (spF + 0x140#64) 0x290 =
        (ptsToUninit (spF + 0x140#64) 0x50 ∗ ptsToUninit (spF + 0x190#64) 32 ∗ ptsToUninit (spF + 0x1b0#64) 0x220) := by
      rw [show (0x290 : Nat) = 0x50 + (32 + 0x220) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hsplit_pb]; sym_steps to 0xa8c
    sym_call (pext.chain_key_to_pb_ok (spF + 0x190#64) (spF + 0x3d0#64) .full recvCk
      (pa_ser - mallocPhysCost 33) (sa_ser - mallocSlotsCost 33))
    have hcs_pb := ‹CalleeSavedPreserved _ _›; have hs_pb := simdCsEq_call hs_mc hcs_pb
    sym_bind_regs rbPb
    r_fgtu spF 8
    refine Reaches.mono_pre (by dsimp only [DhStep2bFrame, ptsToU64]; sep_frame)
      (dh_step_push_after_pb m F K pops
        (pa_ser - mallocPhysCost 33 - mallocPhysCost 32)
        (sa_ser - mallocSlotsCost 33 - mallocSlotsCost 32)
        hpl hndef_mc hctx hcode hrt hm pext rb0 rbPb sretPtr statePtr senderPtr receiverPtr smPtr serPtr allocPtr
        tr theirEk newPub newPriv recvCk sendCk padRs rk2Bs smCtr prevCtr msgW24 msgType KeepFrame RetPost
        hsp_al hsp_top hrc_max hpadRs (by omega) (by omega) hser_ne halloc_ne halloc_bnd hmsg24
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hw28 hs_pb ?_)
    intro pa3 sa3 rb4 hpa3 hsa3
    exact hk_done pa3 sa3 rb4 (by omega) (by omega)

/-- Complete Stage 3 (`+0x4f8..+0xc04 -> +0x3ec`): executes `evalDhRatchetStep`, either returning
an error via `RetPost` (`evalDhRatchetStep = none`) or jumping to `+0x3ec` with updated `(rs1, ck)`
(`evalDhRatchetStep = some (rs1, ck)`). -/
theorem try_decrypt_dh_ratchet_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa sa : Nat) (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (rb0 rb : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqSm dqTape : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk : PublicKey) (tape : List (BitVec 8))
    (smCtr : BitVec 32) (msgType : MessageType) (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrc_max : tr.ratchet.receiverChains.length ≤ 999)
    (htape32 : 32 ≤ tape.length)
    (hpa : 3 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 3 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx29 : rb.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hx11 : rb.x11 = (rb0.sp - 0x5e0#64) + 0x2c0#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx21 : rb.x21 = statePtr)
    (hx23 : rb.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hx24 : rb.x24.truncate 8 = messageTypeByte msgType)
    (hx25 : rb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx26 : rb.x26 = smPtr)
    (hx27 : rb.x27 = (rb0.sp - 0x5e0#64) + 0x38#64) (hsimd : SimdCsEq rb0 rb)
    (herr_post : evalDhRatchetStep pops tr.ratchet theirEk tape = none →
      ∀ pa' sa' np' tp', pa - (3 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
        sa - (3 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
        ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗
            (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ CoinsState pl dqTape np' tp' ∗ KeepFrame))) ⊢ RetPost pc')
    (hok_cont : ∀ (rs1 : RatchetState) (ck : ChainKey) (pa' sa' : Nat) (rb4 : MachineRegs),
      evalDhRatchetStep pops tr.ratchet theirEk tape = some (rs1, ck) →
      pa - (3 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
      sa - (3 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
      rb4.sp = rb0.sp - 0x5e0#64 → rb4.x29 = (rb0.sp - 0x5e0#64) + 0x580#64 →
      rb4.x11 = (rb0.sp - 0x5e0#64) + 0x2c0#64 → rb4.x19 = sretPtr →
      rb4.x20 = (rb0.sp - 0x5e0#64) + 0x140#64 → rb4.x21 = statePtr → rb4.x22 = smPtr →
      rb4.x23 = (rb0.sp - 0x5e0#64) + 0x500#64 → rb4.x24.truncate 8 = messageTypeByte msgType →
      rb4.x25 = (rb0.sp - 0x5e0#64) + 0x190#64 →
      leBytes32 (rb4.x28.truncate 32) = ((keyToBytes32 ck.key).drop 16).take 4 → SimdCsEq rb0 rb4 →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x3ec#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow (rb0.sp - 0x5e0#64)
          (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
          ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 0x5e0#64) 0x20 ∗
          ptsToU64 ((rb0.sp - 0x5e0#64) + 0x20#64) .full receiverPtr ∗
          ptsToU32 ((rb0.sp - 0x5e0#64) + 0x28#64) .full smCtr ∗ ptsToUninit ((rb0.sp - 0x5e0#64) + 0x2c#64) 4 ∗
          ptsToU64 ((rb0.sp - 0x5e0#64) + 0x30#64) .full senderPtr ∗
          TripleRatchetOwn m.Block ((rb0.sp - 0x5e0#64) + 0x38#64) .full { tr with ratchet := rs1 } ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x140#64) 0x170 ∗
          ptsTo ((rb0.sp - 0x5e0#64) + 0x2b0#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
          ptsTo ((rb0.sp - 0x5e0#64) + 0x2c0#64) .full ((keyToBytes32 ck.key).take 16) ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x2d0#64) 0x2b0 ∗
          TryDecSavedGprs (rb0.sp - 0x5e0#64) rb0 ∗ PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ m.Heap pa' sa' ∗ KeepFrame) RetPost) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x4f8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x5e0#64)
        (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
        ptsToUninit sretPtr 48 ∗ ptsToUninit (rb0.sp - 0x5e0#64) 0x20 ∗
        ptsToU64 ((rb0.sp - 0x5e0#64) + 0x20#64) .full receiverPtr ∗
        ptsToU32 ((rb0.sp - 0x5e0#64) + 0x28#64) .full smCtr ∗ ptsToUninit ((rb0.sp - 0x5e0#64) + 0x2c#64) 4 ∗
        ptsToU64 ((rb0.sp - 0x5e0#64) + 0x30#64) .full senderPtr ∗
        TripleRatchetOwn m.Block ((rb0.sp - 0x5e0#64) + 0x38#64) .full tr ∗
        ptsToUninit ((rb0.sp - 0x5e0#64) + 0x140#64) 0x440 ∗
        TryDecSavedGprs (rb0.sp - 0x5e0#64) rb0 ∗ PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗ KeepFrame) RetPost := by
  refine Reaches.mono_pre (by sep_frame) (dh_step_create_chain1 m F K pops pa sa hpl hctx hcode hrt hm pext rb0 rb
    sretPtr statePtr senderPtr receiverPtr smPtr dqSm tr theirEk smCtr msgType
    (CoinsState pl dqTape nextPtr tape ∗ KeepFrame) RetPost hsp_bound hsp_al hsp_top hsret48 (by omega) (by omega)
    hsp hx29 hx11 hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hsimd ?_ ?_)
  · intro pa' sa' hpa' hsa' hnone pc'
    have heval : evalDhRatchetStep pops tr.ratchet theirEk tape = none := by
      rcases hnone with hsc | ⟨oldSc, err1, hsc, hc1⟩ <;> simp [evalDhRatchetStep, *]
    exact Entails.trans (by sep_frame) (herr_post heval pa' sa' nextPtr tape (by omega) (by omega) pc')
  · intro oldSc rk1Bs recvCk padRs pa1 sa1 rb1 hsc hc1 hrk1 hpadRs hpa1 hsa1
      hsp1 h29_1 h0_1 h1_1 h19_1 h20_1 h21_1 h22_1 h23_1 h25_1 h26_1 h27_1 hw28_1 hs1
    refine Reaches.mono_pre (by sep_frame) (dh_step_clamp_and_chain2 m F K pops pa1 sa1 hpl hctx hcode hrt hm pext rb0 rb1
      sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqSm dqTape tr theirEk oldSc rk1Bs recvCk
      padRs tape smCtr (rb.x24.truncate 32) KeepFrame RetPost hsp_bound hsp_al hsp_top hsret48 hrk1 hpadRs htape32
      (by omega) (by omega) hsp1 h29_1 h0_1 h1_1 h19_1 h20_1 h21_1 h22_1 h23_1 h25_1 h26_1 h27_1 hw28_1 hs1 ?_ ?_)
    · intro pa2 sa2 err2 hpa2 hsa2 hc2 pc'
      have h32 : (tape.take 32).length = 32 := by simp [htape32]
      have heval : evalDhRatchetStep pops tr.ratchet theirEk tape = none := by
        simp [evalDhRatchetStep, hsc, hc1, h32]; rw [show ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = dhClampPriv tape htape32 from rfl, hc2]
      exact herr_post heval pa2 sa2 (nextPtr + 32#64) (tape.drop 32) (by omega) (by omega) pc'
    · intro rk2Bs sendCk serPtr pa2 sa2 rb2 hc2 hrk2 hpa2 hsa2 hpa2_33 hsa2_33 hser_ne hser_bnd
        hsp2 h29_2 h0_2 h24_2 h19_2 h20_2 h21_2 h22_2 h23_2 h25_2 hw26_2 _ hw28_2 hs2
      have hmsg24 : (rb.x24.truncate 32).truncate 8 = messageTypeByte msgType := by
        rw [show (rb.x24.truncate 32).truncate 8 = rb.x24.truncate 8 by bv_omega]; exact hx24
      refine Reaches.mono_pre (by sep_frame)
        (dh_step_push_trim_finish m F K pops (pa2 - mallocPhysCost 33) (sa2 - mallocSlotsCost 33)
          hpl hndef_mc hctx hcode hrt hm pext rb0 rb2 sretPtr statePtr senderPtr receiverPtr smPtr serPtr
          tr theirEk (dhClampPub tape htape32) (dhClampPriv tape htape32) recvCk sendCk padRs rk2Bs
          smCtr (dhPrevCtr oldSc.chainKey.index) (rb.x24.truncate 32) msgType
          (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗ KeepFrame)
          RetPost hsp_al hsp_top hrc_max hpadRs hrk2 (by omega) (by omega) hser_ne hser_bnd hmsg24
          hsp2 h29_2 h0_2 h24_2 h19_2 h20_2 h21_2 h22_2 h23_2 h25_2 hw26_2 hw28_2 hs2 ?_)
      intro pa3 sa3 rb4 hpa3 hsa3 hsp4 h29_4 h11_4 h19_4 h20_4 h21_4 h22_4 h23_4 h24_4 h25_4 hw28_4 hs4
      let rs1 := dhNextRatchetState tr.ratchet theirEk (dhClampPub tape htape32)
        (dhClampPriv tape htape32) recvCk sendCk rk2Bs (dhPrevCtr oldSc.chainKey.index)
      have h32 : (tape.take 32).length = 32 := by simp [htape32]
      have heval : evalDhRatchetStep pops tr.ratchet theirEk tape = some (rs1, recvCk) := by
        simp only [evalDhRatchetStep, hsc, hc1, h32, ↓reduceDIte]
        rw [show (⟨clampScalar ⟨tape.take 32, h32⟩⟩ : PrivateKey) = dhClampPriv tape htape32 from rfl, hc2]; rfl
      exact Reaches.mono_pre (by sep_frame) (hok_cont rs1 recvCk pa3 sa3 rb4 heval (by omega) (by omega)
        hsp4 h29_4 h11_4 h19_4 h20_4 h21_4 h22_4 h23_4 h24_4 h25_4 hw28_4 hs4)
end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3
