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
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3

/-!
# `try_decrypt_with_state<Coins>` Stage 2 (`+0x1e8..+0x3ec`) (`Cli.HandshakeTryDecrypt3e`)

Proves `reaches_prep_tr_for_err_cleanup`, `try_decrypt_tr_err` (`+0x1f4..+0x210 -> +0x37c..+0x38c`),
`try_decrypt_stage2_copy_tr` (`+0x1f4..+0x2b8`), and `try_decrypt_stage2` (`+0x1e8..+0x3ec`),
extracting `TripleRatchet`, finding or advancing the receiver `ChainKey`, and merging at `+0x3ec`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left sepExists_elim sepExists_mono sepImp_mp ptsTo_append ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey ChainKey RatchetState TripleRatchet
  MessageType SignalProtocolError)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord messageTypeByte SignalProtocolErrorOwn RustVecU8Own PublicKeyAt
  IdentityKeyAt ChainKeyAt ProtoChainData VecProtoChainOwn RatchetStateOwn TripleRatchetOwn
  TripleRatchetResultOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (FindRecvChainKeyResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit reaches_forget_reloc
  SimdCsEq simdCsEq_v8_15 ofNat64_toNat)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  evalDhRatchetStep tryDecryptStackNeed reloc_optSenderChain reloc_speOwn)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx TryDecSavedGprs try_decrypt_ret_epilogue)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2a (try_decrypt_err_from_2dc)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (
  simdCsEq_call tripleRatchetOwn_word0_and_tail256)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b (
  absorb_pts leBytes128_eq16 readSlice_16_eq ptsTo_split_16_4_12 zext64_trunc32 idKey_ptsTo)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3 (try_decrypt_dh_ratchet_step)

attribute [local simp]
  ExtDepsProtocol3.trFromSessionStateSpec_frameX16 ExtDepsProtocol3.trFromSessionStateSpec_frameX30
  ExtDepsProtocol3.ratchetFindRecvChainKeySpec_frameX16 ExtDepsProtocol3.ratchetFindRecvChainKeySpec_frameX30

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

/-! ## 1. Slice-Merging & `TripleRatchetOwn` Error-Cleanup Helpers -/

private theorem readSlice_merge (bs : List (BitVec 8)) (i m n : Nat) :
    Carbon.Pure.readSlice bs i m ++ Carbon.Pure.readSlice bs (i + m) n =
      Carbon.Pure.readSlice bs i (m + n) := by
  dsimp only [Carbon.Pure.readSlice]
  rw [← List.drop_drop, ← List.take_add]

private theorem ptsTo_merge_slice (a b : BitVec 64) (bs : List (BitVec 8)) (i m n : Nat)
    (h : i + m + n ≤ bs.length) (hab : a + BitVec.ofNat 64 m = b)
    (hbnd : a.toNat + (m + n) ≤ 2 ^ 64) :
    (ptsTo a .full (Carbon.Pure.readSlice bs i m) ∗
      ptsTo b .full (Carbon.Pure.readSlice bs (i + m) n)) =
    ptsTo a .full (Carbon.Pure.readSlice bs i (m + n)) := by
  have hm : (Carbon.Pure.readSlice bs i m).length = m := by simp [Carbon.Pure.readSlice]; omega
  have hn : (Carbon.Pure.readSlice bs (i + m) n).length = n := by simp [Carbon.Pure.readSlice]; omega
  have s := (ptsTo_append (addr := a) (dq := .full)
    (bs1 := Carbon.Pure.readSlice bs i m) (bs2 := Carbon.Pure.readSlice bs (i + m) n)
    (by rw [hm, hn]; omega)).symm
  rw [hm, hab, readSlice_merge] at s; exact s

private theorem leBytes128_pair_0 {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 0) = a := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb])]; simp [ha]

private theorem leBytes128_pair_16 {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 16) = b := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb])]; simp [ha, hb]

private theorem speOwn_to_pollNone {block : BitVec 64 → Nat → SepProp}
    (sretPtr : BitVec 64) (err : SignalProtocolError) :
    SignalProtocolErrorOwn block sretPtr .full err ⊢ PollReadyVecResultOwn block sretPtr none := by
  dsimp only [PollReadyVecResultOwn, SignalProtocolErrorOwn, LibsignalBinary.Proofs.Protocol.DefsLayout.SignalProtocolErrorAnyOwn]
  exact sepExists_mono fun _ => pure_sepConj_elim_left fun _ => Entails.rfl

/-- Unpacks `TripleRatchetOwn` at `spF + 0x38` into the exact `VecProtoChainOwn` + `0x98`-B uninit +
`RustVecU8Own` + `0x40`-B uninit layout expected by `try_decrypt_err_cleanup`. -/
theorem reaches_prep_tr_for_err_cleanup {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P Rest : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (tr : TripleRatchet (List (BitVec 8)))
    (hsp_top : spF.toNat + 1504 ≤ 2 ^ 64)
    (hperm : P ⊢ TripleRatchetOwn block (spF + 0x38#64) .full tr ∗ Rest)
    (hk : Reaches onExit pc
      ((VecProtoChainOwn block (spF + 0x38#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (spF + 0x50#64) 0x98 ∗
        RustVecU8Own block (spF + 0xe8#64) .full tr.pqrState ∗
        ptsToUninit (spF + 0x100#64) 0x40) ∗ Rest) post) :
    Reaches onExit pc P post := by
  have _ := hsp_top
  refine Reaches.mono_pre hperm ?_
  dsimp only [TripleRatchetOwn, RatchetStateOwn, ptsToU64, ptsToU32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, padRs, _, hpadRs⟩
  refine reaches_forget_reloc (reloc_optSenderChain .full tr.ratchet.senderChain)
    (spF + 0x50#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  r_abs (spF + 0x50#64) (spF + 0xb8#64) 104 32 (simp)
  r_abs (spF + 0x50#64) (spF + 0xd8#64) 136 8 (simp [leBytes64])
  r_abs (spF + 0x50#64) (spF + 0xe0#64) 144 4 (simp [leBytes32])
  r_abs (spF + 0x50#64) (spF + 0xe4#64) 148 4 (exact hpadRs)
  refine reaches_apply_sub (idKey_ptsTo (spF + 0x100#64) tr.localIdentityKey) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (idKey_ptsTo (spF + 0x120#64) tr.remoteIdentityKey) (by sep_frame; exact Entails.rfl) ?_
  r_fgt (spF + 0x100#64) 32 (exact tr.localIdentityKey.publicKey.bytes.toList_length)
  r_abs (spF + 0x100#64) (spF + 0x120#64) 32 32 (exact tr.remoteIdentityKey.publicKey.bytes.toList_length)
  exact Reaches.mono_pre (by sep_frame) hk

/-! ## 2. Stage 2 Error Branch (`+0x1f4..+0x210 -> +0x37c..+0x38c`) & 256-Byte Copy (`+0x1f4..+0x2b8`) -/

set_option maxHeartbeats 400000 in
private theorem try_decrypt_tr_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (rb0 rb : MachineRegs) (sretPtr senderPtr : BitVec 64) (err : SignalProtocolError)
    (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx23 : rb.x23 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (hsimd : SimdCsEq rb0 rb)
    (hret : ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
      (PollReadyVecResultOwn m.Block sretPtr none ∗ KeepPayload)) ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗ ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        TripleRatchetResultOwn m.Block (spF + 0x190#64) .full (.error err) ∗
        ptsToUninit (spF + 0x298#64) 0x2e8 ∗ TryDecSavedGprs spF rb0 ∗ KeepPayload) RetPost := by
  intro spF innerNeed; have _ := hsp_top
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x23 := spF + 0x500#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx23 ⊢; rw [hsp, hx19, hx20, hx23]
  conv => enter [3, 2, 1, 1]; rw [hr]
  dsimp only [TripleRatchetResultOwn, vecNoneNicheWord, ptsToU64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨tail208, _, ht208⟩
  refine reaches_apply_sub (reloc_speOwn m.Block .full err (spF + 0x198#64) sretPtr hsret48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨raw48, hr48⟩
  have hs_sret : ptsToUninit sretPtr 48 = (ptsToUninit sretPtr 32 ∗ ptsToUninit (sretPtr + 0x20#64) 16) :=
    ptsToUninit_add (addr := sretPtr) (m := 32) (n := 16) (by decide)
  have hs_500 : ptsToUninit (spF + 0x298#64) 0x2e8 =
      (ptsToUninit (spF + 0x298#64) 0x268 ∗ ptsToUninit (spF + 0x500#64) 32 ∗
        ptsToUninit (spF + 0x520#64) 16 ∗ ptsToUninit (spF + 0x530#64) 0x50) := by
    rw [show (0x2e8 : Nat) = 0x268 + (32 + (16 + 0x50)) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hs_sret, Entails.of_eq hs_500]
  sym_steps to 0x210
  sym_steps to 0x38c
  (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, hr48])])
  rw [readSlice_merge raw48 0 16 16]
  have hm_sret : (ptsTo sretPtr .full (Carbon.Pure.readSlice raw48 0 32) ∗
      ptsTo (sretPtr + 0x20#64) .full (Carbon.Pure.readSlice raw48 32 16)) =
      ptsTo sretPtr .full raw48 := by
    rw [ptsTo_merge_slice sretPtr (sretPtr + 0x20#64) raw48 0 32 16 (by omega) rfl hsret48,
        Carbon.Pure.readSlice_zero_exact hr48]
  have hpack_sret : (ptsTo sretPtr .full (Carbon.Pure.readSlice raw48 0 32) ∗
      ptsTo (sretPtr + 0x20#64) .full (Carbon.Pure.readSlice raw48 32 16) ∗
      (ptsTo sretPtr .full raw48 -∗ SignalProtocolErrorOwn m.Block sretPtr .full err)) ⊢
      PollReadyVecResultOwn m.Block sretPtr none := by
    rw [← sepConj_assoc, hm_sret, sepConj_comm]
    exact Entails.trans (sepImp_mp _ _) (speOwn_to_pollNone sretPtr err)
  refine reaches_apply_sub hpack_sret (by sep_frame; exact Entails.rfl) ?_
  r_fgt spF 8 (simp [leBytes64]); r_mrg spF (spF + 8#64) 8 0x28
  r_abs spF (spF + 0x30#64) 0x30 8 (simp [leBytes64]); r_mrg spF (spF + 0x38#64) 0x38 0x158
  r_abs spF (spF + 0x190#64) 0x190 8 (simp [leBytes64]); r_abs spF (spF + 0x198#64) 0x198 48 (exact hr48)
  r_abs spF (spF + 0x1c8#64) 0x1c8 208 (exact ht208); r_mrg spF (spF + 0x298#64) 0x298 0x268
  r_abs spF (spF + 0x500#64) 0x500 32 (simp [Carbon.Pure.readSlice, hr48])
  r_abs spF (spF + 0x520#64) 0x520 16 (simp [Carbon.Pure.readSlice, hr48])
  r_mrg spF (spF + 0x530#64) 0x530 0x50; sym_bind_regs rbRet
  rw [show (0x530 + 0x50 : Nat) = 0x580 from rfl]
  exact Reaches.mono_post hret
    (Reaches.mono_pre (by sep_frame)
      (try_decrypt_ret_epilogue m pops hcode rb0 rbRet
        (PollReadyVecResultOwn m.Block sretPtr none ∗ KeepPayload)
        hsp_bound hsp_al rfl (simdCsEq_v8_15 hsimd)))

private theorem merge_tail256_chunks (p : BitVec 64) (bs : List (BitVec 8))
    (h256 : bs.length = 256) (hbnd : p.toNat + 256 ≤ 2 ^ 64) :
    (ptsTo p .full (Carbon.Pure.readSlice bs 0 16 ++ Carbon.Pure.readSlice bs 16 16) ∗
      ptsTo (p + 0x20#64) .full (Carbon.Pure.readSlice bs 32 16 ++ Carbon.Pure.readSlice bs 48 16) ∗
      ptsTo (p + 0x40#64) .full (Carbon.Pure.readSlice bs 64 16 ++ Carbon.Pure.readSlice bs 80 16) ∗
      ptsTo (p + 0x60#64) .full (Carbon.Pure.readSlice bs 96 16 ++ Carbon.Pure.readSlice bs 112 16) ∗
      ptsTo (p + 0x80#64) .full (Carbon.Pure.readSlice bs 128 16) ∗
      ptsTo (p + 0x90#64) .full (Carbon.Pure.readSlice bs 144 16) ∗
      ptsTo (p + 0xa0#64) .full (Carbon.Pure.readSlice bs 160 16) ∗
      ptsTo (p + 0xb0#64) .full (Carbon.Pure.readSlice bs 176 16) ∗
      ptsTo (p + 0xc0#64) .full (Carbon.Pure.readSlice bs 192 16) ∗
      ptsTo (p + 0xd0#64) .full (Carbon.Pure.readSlice bs 208 16) ∗
      ptsTo (p + 0xe0#64) .full (Carbon.Pure.readSlice bs 224 16) ∗
      ptsTo (p + 0xf0#64) .full (Carbon.Pure.readSlice bs 240 16)) ⊢
    ptsTo p .full bs := by
  rw [readSlice_merge bs 0 16 16, readSlice_merge bs 32 16 16,
      readSlice_merge bs 64 16 16, readSlice_merge bs 96 16 16]
  have m10 := ptsTo_merge_slice (p + 0xe0#64) (p + 0xf0#64) bs 224 16 16 (by omega) (by bv_omega) (by bv_omega)
  have m9 := ptsTo_merge_slice (p + 0xd0#64) (p + 0xe0#64) bs 208 16 32 (by omega) (by bv_omega) (by bv_omega)
  have m8 := ptsTo_merge_slice (p + 0xc0#64) (p + 0xd0#64) bs 192 16 48 (by omega) (by bv_omega) (by bv_omega)
  have m7 := ptsTo_merge_slice (p + 0xb0#64) (p + 0xc0#64) bs 176 16 64 (by omega) (by bv_omega) (by bv_omega)
  have m6 := ptsTo_merge_slice (p + 0xa0#64) (p + 0xb0#64) bs 160 16 80 (by omega) (by bv_omega) (by bv_omega)
  have m5 := ptsTo_merge_slice (p + 0x90#64) (p + 0xa0#64) bs 144 16 96 (by omega) (by bv_omega) (by bv_omega)
  have m4 := ptsTo_merge_slice (p + 0x80#64) (p + 0x90#64) bs 128 16 112 (by omega) (by bv_omega) (by bv_omega)
  have m3 := ptsTo_merge_slice (p + 0x60#64) (p + 0x80#64) bs 96 32 128 (by omega) (by bv_omega) (by bv_omega)
  have m2 := ptsTo_merge_slice (p + 0x40#64) (p + 0x60#64) bs 64 32 160 (by omega) (by bv_omega) (by bv_omega)
  have m1 := ptsTo_merge_slice (p + 0x20#64) (p + 0x40#64) bs 32 32 192 (by omega) (by bv_omega) (by bv_omega)
  have m0 := ptsTo_merge_slice p (p + 0x20#64) bs 0 32 224 (by omega) (by bv_omega) (by bv_omega)
  rw [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0, Carbon.Pure.readSlice_zero_exact h256]
  exact Entails.rfl

set_option maxHeartbeats 400000 in
private theorem try_decrypt_stage2_copy_tr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (rb0 rb : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (smCtr : BitVec 32) (msgType : MessageType)
    (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0) (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64)
    (hsm68 : smPtr.toNat + 120 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx29 : rb.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx21 : rb.x21 = statePtr) (hx22 : rb.x22 = smPtr)
    (hx23 : rb.x23 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (hx24 : rb.x24.truncate 8 = messageTypeByte msgType) (hx28 : rb.x28 = receiverPtr)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rbF : MachineRegs,
      rbF.sp = rb0.sp - 0x5e0#64 → rbF.x29 = (rb0.sp - 0x5e0#64) + 0x580#64 →
      rbF.x8 = (rb0.sp - 0x5e0#64) + 0x190#64 → rbF.x0 = (rb0.sp - 0x5e0#64) + 0x38#64 →
      rbF.x1 = smPtr + 0x38#64 → rbF.x19 = sretPtr →
      rbF.x20 = (rb0.sp - 0x5e0#64) + 0x140#64 → rbF.x21 = statePtr →
      rbF.x22 = (rb0.sp - 0x5e0#64) + 0x2c0#64 → rbF.x23 = (rb0.sp - 0x5e0#64) + 0x500#64 →
      rbF.x24.truncate 8 = messageTypeByte msgType → rbF.x25 = (rb0.sp - 0x5e0#64) + 0x190#64 →
      rbF.x26 = smPtr → rbF.x27 = (rb0.sp - 0x5e0#64) + 0x38#64 → rbF.x28 = receiverPtr →
      SimdCsEq rb0 rbF →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x2b8#64)
        (ctx ∗ regsOwn rbF ∗ StackBelow (rb0.sp - 0x5e0#64)
          (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed) ∗
          ptsToUninit (rb0.sp - 0x5e0#64) 0x28 ∗
          ptsToU32 ((rb0.sp - 0x5e0#64) + 0x28#64) .full smCtr ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x2c#64) 4 ∗
          ptsToU64 ((rb0.sp - 0x5e0#64) + 0x30#64) .full senderPtr ∗
          TripleRatchetOwn m.Block ((rb0.sp - 0x5e0#64) + 0x38#64) .full tr ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x140#64) 0x50 ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x190#64) 40 ∗
          ptsToUninit ((rb0.sp - 0x5e0#64) + 0x1b8#64) 0x3c8 ∗
          ptsToU32 (smPtr + 0x68#64) dqSm smCtr ∗ TryDecSavedGprs (rb0.sp - 0x5e0#64) rb0 ∗ KeepFrame) RetPost) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗
        ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        TripleRatchetOwn m.Block (spF + 0x190#64) .full tr ∗
        ptsToUninit (spF + 0x298#64) 0x2e8 ∗
        ptsToU32 (smPtr + 0x68#64) dqSm smCtr ∗ TryDecSavedGprs spF rb0 ∗ KeepFrame) RetPost := by
  intro spF innerNeed; have _ := hsp_al; have _ := hsm68
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hr : rb = { rb with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64,
                           x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x28 := receiverPtr } := by
    cases rb; dsimp only at hsp hx29 hx19 hx20 hx21 hx22 hx23 hx28 ⊢
    rw [hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx28]
  conv => enter [3, 2, 1, 1]; rw [hr]
  refine reaches_apply_sub (tripleRatchetOwn_word0_and_tail256 (src := spF + 0x190#64) (dst := spF + 0x38#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, tail256, ht256, hw0_ne⟩
  dsimp only [ptsToU64, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs_08 : ptsToUninit (spF + 8#64) 0x28 =
      (ptsToUninit (spF + 8#64) 0x20 ∗ ptsToUninit (spF + 0x28#64) 4 ∗ ptsToUninit (spF + 0x2c#64) 4) := by
    have s1 := ptsToUninit_add (addr := spF + 8#64) (m := 0x20) (n := 8) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x28#64) (m := 4) (n := 4) (by decide)
    rw [show (spF + 8#64) + BitVec.ofNat 64 0x20 = spF + 0x28#64 by bv_omega] at s1
    rw [show (spF + 0x28#64) + BitVec.ofNat 64 4 = spF + 0x2c#64 by bv_omega] at s2
    rw [show (0x28 : Nat) = 0x20 + 8 from rfl, s1, s2]
  have hs_38 : ptsToUninit (spF + 0x38#64) 0x158 =
      (ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 32 ∗ ptsToUninit (spF + 0x60#64) 32 ∗
        ptsToUninit (spF + 0x80#64) 32 ∗ ptsToUninit (spF + 0xa0#64) 32 ∗
        ptsToUninit (spF + 0xc0#64) 16 ∗ ptsToUninit (spF + 0xd0#64) 16 ∗
        ptsToUninit (spF + 0xe0#64) 16 ∗ ptsToUninit (spF + 0xf0#64) 16 ∗
        ptsToUninit (spF + 0x100#64) 16 ∗ ptsToUninit (spF + 0x110#64) 16 ∗
        ptsToUninit (spF + 0x120#64) 16 ∗ ptsToUninit (spF + 0x130#64) 16 ∗
        ptsToUninit (spF + 0x140#64) 0x50) := by
    have s0 := ptsToUninit_add (addr := spF + 0x38#64) (m := 8) (n := 0x150) (by decide)
    have s1 := ptsToUninit_add (addr := spF + 0x40#64) (m := 32) (n := 0x130) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x60#64) (m := 32) (n := 0x110) (by decide)
    have s3 := ptsToUninit_add (addr := spF + 0x80#64) (m := 32) (n := 0xf0) (by decide)
    have s4 := ptsToUninit_add (addr := spF + 0xa0#64) (m := 32) (n := 0xd0) (by decide)
    have s5 := ptsToUninit_add (addr := spF + 0xc0#64) (m := 16) (n := 0xc0) (by decide)
    have s6 := ptsToUninit_add (addr := spF + 0xd0#64) (m := 16) (n := 0xb0) (by decide)
    have s7 := ptsToUninit_add (addr := spF + 0xe0#64) (m := 16) (n := 0xa0) (by decide)
    have s8 := ptsToUninit_add (addr := spF + 0xf0#64) (m := 16) (n := 0x90) (by decide)
    have s9 := ptsToUninit_add (addr := spF + 0x100#64) (m := 16) (n := 0x80) (by decide)
    have s10 := ptsToUninit_add (addr := spF + 0x110#64) (m := 16) (n := 0x70) (by decide)
    have s11 := ptsToUninit_add (addr := spF + 0x120#64) (m := 16) (n := 0x60) (by decide)
    have s12 := ptsToUninit_add (addr := spF + 0x130#64) (m := 16) (n := 0x50) (by decide)
    rw [show (spF + 0x38#64) + BitVec.ofNat 64 8 = spF + 0x40#64 by bv_omega] at s0
    rw [show (spF + 0x40#64) + BitVec.ofNat 64 32 = spF + 0x60#64 by bv_omega] at s1
    rw [show (spF + 0x60#64) + BitVec.ofNat 64 32 = spF + 0x80#64 by bv_omega] at s2
    rw [show (spF + 0x80#64) + BitVec.ofNat 64 32 = spF + 0xa0#64 by bv_omega] at s3
    rw [show (spF + 0xa0#64) + BitVec.ofNat 64 32 = spF + 0xc0#64 by bv_omega] at s4
    rw [show (spF + 0xc0#64) + BitVec.ofNat 64 16 = spF + 0xd0#64 by bv_omega] at s5
    rw [show (spF + 0xd0#64) + BitVec.ofNat 64 16 = spF + 0xe0#64 by bv_omega] at s6
    rw [show (spF + 0xe0#64) + BitVec.ofNat 64 16 = spF + 0xf0#64 by bv_omega] at s7
    rw [show (spF + 0xf0#64) + BitVec.ofNat 64 16 = spF + 0x100#64 by bv_omega] at s8
    rw [show (spF + 0x100#64) + BitVec.ofNat 64 16 = spF + 0x110#64 by bv_omega] at s9
    rw [show (spF + 0x110#64) + BitVec.ofNat 64 16 = spF + 0x120#64 by bv_omega] at s10
    rw [show (spF + 0x120#64) + BitVec.ofNat 64 16 = spF + 0x130#64 by bv_omega] at s11
    rw [show (spF + 0x130#64) + BitVec.ofNat 64 16 = spF + 0x140#64 by bv_omega] at s12
    rw [show (0x158 : Nat) = 8 + 0x150 from rfl, s0, show (0x150 : Nat) = 32 + 0x130 from rfl, s1,
        show (0x130 : Nat) = 32 + 0x110 from rfl, s2, show (0x110 : Nat) = 32 + 0xf0 from rfl, s3,
        show (0xf0 : Nat) = 32 + 0xd0 from rfl, s4, show (0xd0 : Nat) = 16 + 0xc0 from rfl, s5,
        show (0xc0 : Nat) = 16 + 0xb0 from rfl, s6, show (0xb0 : Nat) = 16 + 0xa0 from rfl, s7,
        show (0xa0 : Nat) = 16 + 0x90 from rfl, s8, show (0x90 : Nat) = 16 + 0x80 from rfl, s9,
        show (0x80 : Nat) = 16 + 0x70 from rfl, s10, show (0x70 : Nat) = 16 + 0x60 from rfl, s11,
        show (0x60 : Nat) = 16 + 0x50 from rfl, s12]
  have hs_298 : ptsToUninit (spF + 0x298#64) 0x2e8 =
      (ptsToUninit (spF + 0x298#64) 8 ∗ ptsToUninit (spF + 0x2a0#64) 8 ∗
        ptsToUninit (spF + 0x2a8#64) 4 ∗ ptsToUninit (spF + 0x2ac#64) 1 ∗
        ptsToUninit (spF + 0x2ad#64) 0x253 ∗ ptsToUninit (spF + 0x500#64) 32 ∗
        ptsToUninit (spF + 0x520#64) 16 ∗ ptsToUninit (spF + 0x530#64) 0x50) := by
    have s0 := ptsToUninit_add (addr := spF + 0x298#64) (m := 8) (n := 0x2e0) (by decide)
    have s1 := ptsToUninit_add (addr := spF + 0x2a0#64) (m := 8) (n := 0x2d8) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x2a8#64) (m := 4) (n := 0x2d4) (by decide)
    have s3 := ptsToUninit_add (addr := spF + 0x2ac#64) (m := 1) (n := 0x2d3) (by decide)
    have s4 := ptsToUninit_add (addr := spF + 0x2ad#64) (m := 0x253) (n := 0x80) (by decide)
    have s5 := ptsToUninit_add (addr := spF + 0x500#64) (m := 32) (n := 0x60) (by decide)
    have s6 := ptsToUninit_add (addr := spF + 0x520#64) (m := 16) (n := 0x50) (by decide)
    rw [show (spF + 0x298#64) + BitVec.ofNat 64 8 = spF + 0x2a0#64 by bv_omega] at s0
    rw [show (spF + 0x2a0#64) + BitVec.ofNat 64 8 = spF + 0x2a8#64 by bv_omega] at s1
    rw [show (spF + 0x2a8#64) + BitVec.ofNat 64 4 = spF + 0x2ac#64 by bv_omega] at s2
    rw [show (spF + 0x2ac#64) + BitVec.ofNat 64 1 = spF + 0x2ad#64 by bv_omega] at s3
    rw [show (spF + 0x2ad#64) + BitVec.ofNat 64 0x253 = spF + 0x500#64 by bv_omega] at s4
    rw [show (spF + 0x500#64) + BitVec.ofNat 64 32 = spF + 0x520#64 by bv_omega] at s5
    rw [show (spF + 0x520#64) + BitVec.ofNat 64 16 = spF + 0x530#64 by bv_omega] at s6
    rw [show (0x2e8 : Nat) = 8 + 0x2e0 from rfl, s0, show (0x2e0 : Nat) = 8 + 0x2d8 from rfl, s1,
        show (0x2d8 : Nat) = 4 + 0x2d4 from rfl, s2, show (0x2d4 : Nat) = 1 + 0x2d3 from rfl, s3,
        show (0x2d3 : Nat) = 0x253 + 0x80 from rfl, s4, show (0x80 : Nat) = 32 + 0x60 from rfl, s5,
        show (0x60 : Nat) = 16 + 0x50 from rfl, s6]
  sep_rw [Entails.of_eq hs_08, Entails.of_eq hs_38, Entails.of_eq hs_298]
  sym_steps to 0x210; sym_branch hcmn
  · exfalso; simp only [beq_iff_eq] at hcmn; exact hw0_ne (by bv_omega)
  · sym_steps to 0x2b8
    (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, ht256])])
    refine reaches_apply_sub (merge_tail256_chunks (spF + 0x40#64) tail256 ht256 (by bv_omega))
      (by sep_frame; exact Entails.rfl) ?_
    have hpack_tr : (ptsTo (spF + 0x38#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x40#64) .full tail256 ∗
        ((ptsTo (spF + 0x38#64) .full (leBytes64 w0) ∗ ptsTo (spF + 0x40#64) .full tail256) -∗
          TripleRatchetOwn m.Block (spF + 0x38#64) .full tr)) ⊢
        TripleRatchetOwn m.Block (spF + 0x38#64) .full tr := by
      rw [← sepConj_assoc, sepConj_comm]; exact sepImp_mp _ _
    refine reaches_apply_sub hpack_tr (by sep_frame; exact Entails.rfl) ?_
    r_fgt spF 8 (simp [leBytes64]); r_mrg spF (spF + 8#64) 8 0x20
    r_fgt (spF + 0x190#64) 8 (simp [leBytes64]); r_abs (spF + 0x190#64) (spF + 0x198#64) 8 256 (exact ht256)
    r_mrg (spF + 0x190#64) (spF + 0x298#64) 264 8; r_abs (spF + 0x190#64) (spF + 0x2a0#64) 272 8 (simp [leBytes64])
    r_mrg (spF + 0x190#64) (spF + 0x2a8#64) 280 4; r_abs (spF + 0x190#64) (spF + 0x2ac#64) 284 1 (rfl)
    r_mrg (spF + 0x190#64) (spF + 0x2ad#64) 285 0x253
    r_abs (spF + 0x190#64) (spF + 0x500#64) 0x370 32 (simp [Carbon.Pure.readSlice, ht256])
    r_abs (spF + 0x190#64) (spF + 0x520#64) 0x390 16 (simp [Carbon.Pure.readSlice, ht256])
    r_mrg (spF + 0x190#64) (spF + 0x530#64) 0x3a0 0x50
    have hs_190 : ptsToUninit (spF + 0x190#64) 0x3f0 =
        (ptsToUninit (spF + 0x190#64) 40 ∗ ptsToUninit (spF + 0x1b8#64) 0x3c8) := by
      have s := ptsToUninit_add (addr := spF + 0x190#64) (m := 40) (n := 0x3c8) (by decide)
      rw [show (spF + 0x190#64) + BitVec.ofNat 64 40 = spF + 0x1b8#64 by bv_omega] at s; exact s
    sep_rw [Entails.of_eq hs_190]; sym_bind_regs rbF
    refine Reaches.mono_pre ?_
      (hk rbF rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hx24 rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
    dsimp only [ptsToU64, ptsToU32]; sep_frame

/-! ## 3. Complete Stage 2 (`+0x1e8..+0x3ec`: `try_decrypt_stage2`) -/

set_option maxHeartbeats 400000 in
/-- Stage 2 (`+0x1e8..+0x3ec`): calls `TripleRatchet::from_session_state`, calls
`RatchetState::find_receiver_chain_key`, runs `try_decrypt_dh_ratchet_step` when `Ok(None)`, and
delivers the unified `+0x3ec` continuation on `(rs1, ck)`. -/
theorem try_decrypt_stage2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa sa : Nat) (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre) (rb0 rb1 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (selfS : Bool) (theirEk : PublicKey) (smCtr : BitVec 32)
    (msgType : MessageType) (tape : List (BitVec 8))
    (KeepFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64)
    (htr_bnd : ∀ tr, pops.trExtract sd selfS = .ok tr →
      (∃ rcs, sd.receiverChains = List.map ProtoChainData.ofReceiverChain rcs) ∧
      tr.ratchet.receiverChains.length ≤ 999 ∧
      ((tr.ratchet.findReceiverChainKey theirEk).toOption = some none → 32 ≤ tape.length))
    (hpa : 4 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 4 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hsp : rb1.sp = rb0.sp - 0x5e0#64) (hx29 : rb1.x29 = (rb0.sp - 0x5e0#64) + 0x580#64)
    (hx19 : rb1.x19 = sretPtr) (hx20 : rb1.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx21 : rb1.x21 = statePtr) (hx22 : rb1.x22 = smPtr)
    (hx23 : rb1.x23 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (hx24 : rb1.x24.truncate 8 = messageTypeByte msgType) (hx28 : rb1.x28 = receiverPtr)
    (hx1_self : (rb1.x1.truncate 32 != 0#32) = selfS) (hsimd : SimdCsEq rb0 rb1)
    (herr_post :
      ((∃ err, pops.trExtract sd selfS = .error err) ∨
        ∃ tr, pops.trExtract sd selfS = .ok tr ∧
          ((tr.ratchet.findReceiverChainKey theirEk).toOption = none ∨
            ((tr.ratchet.findReceiverChainKey theirEk).toOption = some none ∧
              evalDhRatchetStep pops tr.ratchet theirEk tape = none))) →
      ∀ pa' sa' np' tp',
        pa - (4 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
        sa - (4 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
        ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa' sa' ∗
            (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
              PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗
              ptsToU32 (smPtr + 0x68#64) dqSm smCtr ∗
              CoinsState pl dqTape np' tp' ∗ KeepFrame))) ⊢ RetPost pc')
    (hok_cont :
      ∀ (tr : TripleRatchet (List (BitVec 8))) (rs1 : RatchetState) (ck : ChainKey)
        (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)) (rb4 : MachineRegs),
        pops.trExtract sd selfS = .ok tr →
        (((tr.ratchet.findReceiverChainKey theirEk).toOption = some (some ck) ∧ rs1 = tr.ratchet) ∨
          ((tr.ratchet.findReceiverChainKey theirEk).toOption = some none ∧
            evalDhRatchetStep pops tr.ratchet theirEk tape = some (rs1, ck))) →
        pa - (4 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
        sa - (4 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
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
            ptsToU32 ((rb0.sp - 0x5e0#64) + 0x28#64) .full smCtr ∗
            ptsToUninit ((rb0.sp - 0x5e0#64) + 0x2c#64) 4 ∗
            ptsToU64 ((rb0.sp - 0x5e0#64) + 0x30#64) .full senderPtr ∗
            TripleRatchetOwn m.Block ((rb0.sp - 0x5e0#64) + 0x38#64) .full { tr with ratchet := rs1 } ∗
            ptsToUninit ((rb0.sp - 0x5e0#64) + 0x140#64) 0x170 ∗
            ptsTo ((rb0.sp - 0x5e0#64) + 0x2b0#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
            ptsTo ((rb0.sp - 0x5e0#64) + 0x2c0#64) .full ((keyToBytes32 ck.key).take 16) ∗
            ptsToUninit ((rb0.sp - 0x5e0#64) + 0x2d0#64) 0x2b0 ∗
            TryDecSavedGprs (rb0.sp - 0x5e0#64) rb0 ∗
            SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
            PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗
            ptsToU32 (smPtr + 0x68#64) dqSm smCtr ∗
            CoinsState pl dqTape np' tp' ∗ m.Heap pa' sa' ∗ KeepFrame) RetPost) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x1e8#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗ ptsToU64 spF .full 0#64 ∗ ptsToUninit (spF + 8#64) 0x28 ∗
        ptsToU64 (spF + 0x30#64) .full senderPtr ∗ ptsToUninit (spF + 0x38#64) 0x548 ∗
        TryDecSavedGprs spF rb0 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ ptsToU32 (smPtr + 0x68#64) dqSm smCtr ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗ KeepFrame) RetPost := by
  intro spF innerNeed
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven1f0 := hpl.no_veneers tryDecryptWithStateAtom.id 0x1f0
  have hven2b8 := hpl.no_veneers tryDecryptWithStateAtom.id 0x2b8
  have hr1 : rb1 = { rb1 with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64,
                              x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x28 := receiverPtr } := by
    cases rb1; dsimp only at hsp hx29 hx19 hx20 hx21 hx22 hx23 hx28 ⊢
    rw [hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx28]
  conv => enter [3, 2, 1, 1]; rw [hr1]
  have hs_548 : ptsToUninit (spF + 0x38#64) 0x548 =
      (ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 264 ∗ ptsToUninit (spF + 0x298#64) 0x2e8) := by
    have s1 := ptsToUninit_add (addr := spF + 0x38#64) (m := 0x158) (n := 0x3f0) (by decide)
    have s2 := ptsToUninit_add (addr := spF + 0x190#64) (m := 264) (n := 0x2e8) (by decide)
    rw [show (spF + 0x38#64) + BitVec.ofNat 64 0x158 = spF + 0x190#64 by bv_omega] at s1
    rw [show (spF + 0x190#64) + BitVec.ofNat 64 264 = spF + 0x298#64 by bv_omega] at s2
    rw [show (0x548 : Nat) = 0x158 + 0x3f0 from rfl, s1, show (0x3f0 : Nat) = 264 + 0x2e8 from rfl, s2]
  sep_rw [Entails.of_eq hs_548]; sym_steps to 0x1f0
  have h190_al : (spF + 400#64).toNat % 8 = 0 := by bv_omega
  have h190_bnd : (spF + 400#64).toNat + 264 ≤ 2 ^ 64 := by bv_omega
  sym_call (pext.tr_from_session_ok (spF + 400#64) statePtr sd selfS pa sa (fun ⟨tr, htr⟩ => (htr_bnd tr htr).1))
  have hcs_tr := ‹CalleeSavedPreserved _ _›; have hs_tr := simdCsEq_call hsimd hcs_tr
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩; sym_bind_regs rbTr
  have hx24_tr : rbTr.x24.truncate 8 = messageTypeByte msgType := by simpa [rbTr] using hx24
  cases htr : pops.trExtract sd selfS with
  | error err =>
    refine Reaches.mono_pre (by sep_frame)
      (try_decrypt_tr_err m pops hcode rb0 rbTr sretPtr senderPtr err
        (m.Heap pa1 sa1 ∗ (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ ptsToU32 (smPtr + 0x68#64) dqSm smCtr ∗
          CoinsState pl dqTape nextPtr tape ∗ KeepFrame)) RetPost
        hsp_bound hsp_al hsp_top hsret48 rfl rfl rfl rfl hs_tr ?_)
    intro pc'
    exact Entails.trans (by sep_frame)
      (herr_post (Or.inl ⟨err, htr⟩) pa1 sa1 nextPtr tape (by omega) (by omega) pc')
  | ok tr =>
    obtain ⟨_, hrc_max, htape_if_none⟩ := htr_bnd tr htr
    dsimp only [TripleRatchetResultOwn]
    refine Reaches.mono_pre (by sep_frame)
      (try_decrypt_stage2_copy_tr m pops hcode rb0 rbTr sretPtr statePtr senderPtr receiverPtr smPtr
        dqSm tr smCtr msgType
        (ptsToUninit sretPtr 48 ∗ SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗
          CoinsState pl dqTape nextPtr tape ∗ m.Heap pa1 sa1 ∗ KeepFrame) RetPost
        hsp_al hsp_top hsm120 rfl rfl rfl rfl rfl rfl rfl hx24_tr rfl hs_tr ?_)
    intro rbF hspF h29F hx8F hx0F hx1F h19F h20F h21F h22F h23F h24F h25F h26F h27F h28F hsF
    rw [show rb0.sp - 0x5e0#64 = spF from rfl]
    rw [show (4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed : Nat) = innerNeed from rfl]
    have hrF : rbF = { rbF with sp := spF, x29 := spF + 0x580#64, x8 := spF + 0x190#64,
                                x0 := spF + 0x38#64, x1 := smPtr + 0x38#64, x19 := sretPtr,
                                x20 := spF + 0x140#64, x21 := statePtr, x22 := spF + 0x2c0#64,
                                x23 := spF + 0x500#64, x25 := spF + 0x190#64, x26 := smPtr,
                                x27 := spF + 0x38#64, x28 := receiverPtr } := by
      cases rbF; dsimp only at hspF h29F hx8F hx0F hx1F h19F h20F h21F h22F h23F h25F h26F h27F h28F ⊢
      rw [hspF, h29F, hx8F, hx0F, hx1F, h19F, h20F, h21F, h22F, h23F, h25F, h26F, h27F, h28F]
    conv => enter [3, 2, 1, 1]; rw [hrF]
    dsimp only [TripleRatchetOwn]; sym_open_inv as ⟨htr264⟩
    have hfck_al : (spF + 0x190#64).toNat % 8 = 0 := by bv_omega
    have hfck_bnd : (spF + 0x190#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
    sym_call (pext.ratchet_find_recv_ck_ok (spF + 0x190#64) (spF + 0x38#64) (smPtr + 0x38#64)
      .full dqSm tr.ratchet theirEk)
    have hcs_fck := ‹CalleeSavedPreserved _ _›; have hs_fck := simdCsEq_call hsF hcs_fck
    sym_bind_regs rbK
    have hx24_k : rbK.x24.truncate 8 = messageTypeByte msgType := by simpa [rbK] using h24F
    have hrepack_tr : (RatchetStateOwn m.Block (spF + 0x38#64) .full tr.ratchet ∗
        RustVecU8Own m.Block ((spF + 0x38#64) + 0xb0#64) .full tr.pqrState ∗
        IdentityKeyAt ((spF + 0x38#64) + 0xc8#64) .full tr.localIdentityKey ∗
        IdentityKeyAt ((spF + 0x38#64) + 0xe8#64) .full tr.remoteIdentityKey) ⊢
        TripleRatchetOwn m.Block (spF + 0x38#64) .full tr := by
      dsimp only [TripleRatchetOwn]; rw [pure_eq_emp htr264, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hrepack_tr (by sep_frame; exact Entails.rfl) ?_
    cases hfck : (tr.ratchet.findReceiverChainKey theirEk).toOption with
    | none =>
      dsimp only [FindRecvChainKeyResultOwn, ptsToU32, ptsToU64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_open_inv as ⟨pad4, tail16, sPtr, sBs, _, hp4, ht16, _, _, _⟩
      have hdrop_disc : ptsTo sPtr .discarded sBs ⊢ emp := by sep_cancel
      refine reaches_apply_sub hdrop_disc (by sep_frame; exact Entails.rfl) ?_
      have hs_2c0 : ptsToUninit (spF + 0x1b8#64) 0x3c8 =
          (ptsToUninit (spF + 0x1b8#64) 0x108 ∗ ptsToUninit (spF + 0x2c0#64) 8 ∗
            ptsToUninit (spF + 0x2c8#64) 8 ∗ ptsToUninit (spF + 0x2d0#64) 0x2b0) := by
        have s1 := ptsToUninit_add (addr := spF + 0x1b8#64) (m := 0x108) (n := 0x2c0) (by decide)
        have s2 := ptsToUninit_add (addr := spF + 0x2c0#64) (m := 8) (n := 0x2b8) (by decide)
        have s3 := ptsToUninit_add (addr := spF + 0x2c8#64) (m := 8) (n := 0x2b0) (by decide)
        rw [show (spF + 0x1b8#64) + BitVec.ofNat 64 0x108 = spF + 0x2c0#64 by bv_omega] at s1
        rw [show (spF + 0x2c0#64) + BitVec.ofNat 64 8 = spF + 0x2c8#64 by bv_omega] at s2
        rw [show (spF + 0x2c8#64) + BitVec.ofNat 64 8 = spF + 0x2d0#64 by bv_omega] at s3
        rw [show (0x3c8 : Nat) = 0x108 + 0x2c0 from rfl, s1,
            show (0x2c0 : Nat) = 8 + 0x2b8 from rfl, s2,
            show (0x2b8 : Nat) = 8 + 0x2b0 from rfl, s3]
      sep_rw [Entails.of_eq hs_2c0]; sym_steps to 0x2dc
      refine reaches_prep_tr_for_err_cleanup spF tr hsp_top (by sep_frame; exact Entails.rfl) ?_
      r_abs spF (spF + 0x28#64) 0x28 4 (simp [leBytes32]); r_mrg spF (spF + 0x2c#64) 0x2c 4
      r_abs spF (spF + 0x30#64) 0x30 8 (simp [leBytes64])
      r_mrg (spF + 0x100#64) (spF + 0x140#64) 0x40 0x50
      r_abs (spF + 0x100#64) (spF + 0x190#64) 0x90 4 (simp [leBytes32])
      r_abs (spF + 0x100#64) (spF + 0x194#64) 0x94 4 (exact hp4)
      r_abs (spF + 0x100#64) (spF + 0x198#64) 0x98 8 (simp [leBytes64])
      r_abs (spF + 0x100#64) (spF + 0x1a0#64) 0xa0 8 (simp [leBytes64])
      r_abs (spF + 0x100#64) (spF + 0x1a8#64) 0xa8 16 (exact ht16)
      r_mrg (spF + 0x100#64) (spF + 0x1b8#64) 0xb8 0x108
      r_abs (spF + 0x100#64) (spF + 0x2c0#64) 0x1c0 8 (simp [leBytes64])
      r_abs (spF + 0x100#64) (spF + 0x2c8#64) 0x1c8 8 (simp [leBytes64])
      r_mrg (spF + 0x100#64) (spF + 0x2d0#64) 0x1d0 0x2b0; sym_bind_regs rb2dc
      refine Reaches.mono_post
        (herr_post (Or.inr ⟨tr, htr, Or.inl hfck⟩) pa1 sa1 nextPtr tape (by omega) (by omega))
        (Reaches.mono_pre ?_
          (try_decrypt_err_from_2dc m pops pa1 sa1 hpl hctx hcode hrt hm rb0 rb2dc sretPtr
            (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState
            (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
              PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ ptsToU32 (smPtr + 0x68#64) dqSm smCtr ∗
              CoinsState pl dqTape nextPtr tape ∗ KeepFrame)
            hsp_bound hsp_al hsret48 rfl rfl rfl rfl rfl (simdCsEq_v8_15 hs_fck)))
      dsimp only [ptsToU64, ptsToU32]; sep_frame
    | some optCk =>
      have hs_20 : ptsToUninit spF 0x28 = (ptsToUninit spF 0x20 ∗ ptsToUninit (spF + 0x20#64) 8) := by
        have s := ptsToUninit_add (addr := spF) (m := 0x20) (n := 8) (by decide)
        rw [show spF + BitVec.ofNat 64 0x20 = spF + 0x20#64 from rfl] at s; exact s
      sep_rw [Entails.of_eq hs_20]
      cases optCk with
      | none =>
        have htape32 := htape_if_none hfck
        dsimp only [FindRecvChainKeyResultOwn, ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_open_inv as ⟨tail36, _, ht36⟩
        have hs_380 : ptsToUninit (spF + 0x1b8#64) 0x3c8 =
            (ptsToUninit (spF + 0x1b8#64) 0x1c8 ∗ ptsToUninit (spF + 0x380#64) 16 ∗
              ptsToUninit (spF + 0x390#64) 0x1f0) := by
          have s1 := ptsToUninit_add (addr := spF + 0x1b8#64) (m := 0x1c8) (n := 0x200) (by decide)
          have s2 := ptsToUninit_add (addr := spF + 0x380#64) (m := 16) (n := 0x1f0) (by decide)
          rw [show (spF + 0x1b8#64) + BitVec.ofNat 64 0x1c8 = spF + 0x380#64 by bv_omega] at s1
          rw [show (spF + 0x380#64) + BitVec.ofNat 64 16 = spF + 0x390#64 by bv_omega] at s2
          rw [show (0x3c8 : Nat) = 0x1c8 + 0x200 from rfl, s1,
              show (0x200 : Nat) = 16 + 0x1f0 from rfl, s2]
        sep_rw [Entails.of_eq hs_380]; sym_steps to 0x4f8
        r_abs (spF + 0x140#64) (spF + 0x190#64) 0x50 4 (simp [leBytes32])
        r_abs (spF + 0x140#64) (spF + 0x194#64) 0x54 36 (exact ht36)
        r_mrg (spF + 0x140#64) (spF + 0x1b8#64) 0x78 0x1c8
        r_absu (spF + 0x140#64) (spF + 0x380#64) 0x240 16
        r_mrg (spF + 0x140#64) (spF + 0x390#64) 0x250 0x1f0; sym_bind_regs rbDh
        refine Reaches.mono_pre (by dsimp only [ptsToU64]; sep_frame)
          (try_decrypt_dh_ratchet_step m F K pops pa1 sa1 hpl hndef_mc hctx hcode hrt hm pext rb0 rbDh
            sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqSm dqTape tr theirEk tape smCtr msgType
            (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
              ptsToU32 (smPtr + 0x68#64) dqSm smCtr ∗ KeepFrame) RetPost
            hsp_bound hsp_al hsp_top hsret48 hrc_max htape32 (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl hx24_k rfl rfl rfl (simdCsEq_v8_15 hs_fck) ?_ ?_)
        · intro heval pa2 sa2 np2 tp2 hpa2 hsa2 pc'
          refine Entails.trans ?_
            (herr_post (Or.inr ⟨tr, htr, Or.inr ⟨hfck, heval⟩⟩) pa2 sa2 np2 tp2 (by omega) (by omega) pc')
          refine Carbon.sepConj_mono_right _ (sepExists_mono fun _ => ?_); sep_frame
        · intro rs1 ck pa2 sa2 rb4 heval hpa2 hsa2
            hsp4 h29_4 h11_4 h19_4 h20_4 h21_4 h22_4 h23_4 h24_4 h25_4 hw28_4 hs4
          exact Reaches.mono_pre (by sep_frame)
            (hok_cont tr rs1 ck pa2 sa2 (nextPtr + 32#64) (tape.drop 32) rb4
              htr (Or.inr ⟨hfck, heval⟩) (by omega) (by omega)
              hsp4 h29_4 h11_4 h19_4 h20_4 h21_4 h22_4 h23_4 h24_4 h25_4 hw28_4 hs4)
      | some ck =>
        dsimp only [FindRecvChainKeyResultOwn, ChainKeyAt, ptsToU32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_open_inv as ⟨_, _⟩
        have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
        rw [ptsTo_split_16_4_12 (spF + 0x194#64) .full (keyToBytes32 ck.key) hck32 (by bv_omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hm_a8 : (ptsTo (spF + 0x1a8#64) .full ((keyToBytes32 ck.key).drop 20) ∗
            ptsTo (spF + 0x1b4#64) .full (leBytes32 ck.index)) =
            ptsTo (spF + 0x1a8#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) := by
          have s := (ptsTo_append (addr := spF + 0x1a8#64) (dq := .full)
            (bs1 := (keyToBytes32 ck.key).drop 20) (bs2 := leBytes32 ck.index) (by simp [hck32])).symm
          rw [show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hck32],
              show (spF + 0x1a8#64) + 12#64 = spF + 0x1b4#64 by bv_omega] at s; exact s
        refine reaches_apply_sub (Entails.of_eq hm_a8) (by sep_frame; exact Entails.rfl) ?_
        have hs_2b0 : ptsToUninit (spF + 0x1b8#64) 0x3c8 =
            (ptsToUninit (spF + 0x1b8#64) 0xf8 ∗ ptsToUninit (spF + 0x2b0#64) 16 ∗
              ptsToUninit (spF + 0x2c0#64) 4 ∗ ptsToUninit (spF + 0x2c4#64) 8 ∗
              ptsToUninit (spF + 0x2cc#64) 4 ∗ ptsToUninit (spF + 0x2d0#64) 0xb0 ∗
              ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x390#64) 0x1f0) := by
          have s1 := ptsToUninit_add (addr := spF + 0x1b8#64) (m := 0xf8) (n := 0x2d0) (by decide)
          have s2 := ptsToUninit_add (addr := spF + 0x2b0#64) (m := 16) (n := 0x2c0) (by decide)
          have s3 := ptsToUninit_add (addr := spF + 0x2c0#64) (m := 4) (n := 0x2bc) (by decide)
          have s4 := ptsToUninit_add (addr := spF + 0x2c4#64) (m := 8) (n := 0x2b4) (by decide)
          have s5 := ptsToUninit_add (addr := spF + 0x2cc#64) (m := 4) (n := 0x2b0) (by decide)
          have s6 := ptsToUninit_add (addr := spF + 0x2d0#64) (m := 0xb0) (n := 0x200) (by decide)
          have s7 := ptsToUninit_add (addr := spF + 0x380#64) (m := 16) (n := 0x1f0) (by decide)
          rw [show (spF + 0x1b8#64) + BitVec.ofNat 64 0xf8 = spF + 0x2b0#64 by bv_omega] at s1
          rw [show (spF + 0x2b0#64) + BitVec.ofNat 64 16 = spF + 0x2c0#64 by bv_omega] at s2
          rw [show (spF + 0x2c0#64) + BitVec.ofNat 64 4 = spF + 0x2c4#64 by bv_omega] at s3
          rw [show (spF + 0x2c4#64) + BitVec.ofNat 64 8 = spF + 0x2cc#64 by bv_omega] at s4
          rw [show (spF + 0x2cc#64) + BitVec.ofNat 64 4 = spF + 0x2d0#64 by bv_omega] at s5
          rw [show (spF + 0x2d0#64) + BitVec.ofNat 64 0xb0 = spF + 0x380#64 by bv_omega] at s6
          rw [show (spF + 0x380#64) + BitVec.ofNat 64 16 = spF + 0x390#64 by bv_omega] at s7
          rw [show (0x3c8 : Nat) = 0xf8 + 0x2d0 from rfl, s1,
              show (0x2d0 : Nat) = 16 + 0x2c0 from rfl, s2,
              show (0x2c0 : Nat) = 4 + 0x2bc from rfl, s3,
              show (0x2bc : Nat) = 8 + 0x2b4 from rfl, s4,
              show (0x2b4 : Nat) = 4 + 0x2b0 from rfl, s5,
              show (0x2b0 : Nat) = 0xb0 + 0x200 from rfl, s6,
              show (0x200 : Nat) = 16 + 0x1f0 from rfl, s7]
        sep_rw [Entails.of_eq hs_2b0]; sym_steps to 0x3ec
        (repeat rw [leBytes128_eq16 (by simp [Carbon.Pure.readSlice, hck32])])
        rw [readSlice_16_eq (by simp [hck32])]
        have ht16 : ((keyToBytes32 ck.key).take 16).length = 16 := by simp [hck32]
        rw [HandshakeTryDecrypt3a.leBytes32_word32_eq (by simp [Carbon.Pure.readSlice, ht16]),
            HandshakeTryDecrypt3a.leBytes64_word64_eq (by simp [Carbon.Pure.readSlice, ht16]),
            HandshakeTryDecrypt3a.leBytes32_word32_eq (by simp [Carbon.Pure.readSlice, ht16])]
        have hm_2c0 :
            (ptsTo (spF + 0x2c0#64) .full (((Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 0 4).drop 0).take 4) ∗
              ptsTo (spF + 0x2c4#64) .full (((Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 4 8).drop 0).take 8) ∗
              ptsTo (spF + 0x2cc#64) .full (((Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 12 4).drop 0).take 4)) ⊢
            ptsTo (spF + 0x2c0#64) .full ((keyToBytes32 ck.key).take 16) := by
          have r0 : (((Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 0 4).drop 0).take 4) =
              Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 0 4 := by simp [Carbon.Pure.readSlice]
          have r1 : (((Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 4 8).drop 0).take 8) =
              Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 4 8 := by simp [Carbon.Pure.readSlice]
          have r2 : (((Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 12 4).drop 0).take 4) =
              Carbon.Pure.readSlice ((keyToBytes32 ck.key).take 16) 12 4 := by simp [Carbon.Pure.readSlice]
          rw [r0, r1, r2,
              ptsTo_merge_slice (spF + 0x2c4#64) (spF + 0x2cc#64) ((keyToBytes32 ck.key).take 16) 4 8 4 (by omega) (by bv_omega) (by bv_omega),
              ptsTo_merge_slice (spF + 0x2c0#64) (spF + 0x2c4#64) ((keyToBytes32 ck.key).take 16) 0 4 12 (by omega) (by bv_omega) (by bv_omega),
              Carbon.Pure.readSlice_zero_exact ht16]
          exact Entails.rfl
        refine reaches_apply_sub hm_2c0 (by sep_frame; exact Entails.rfl) ?_
        r_abs (spF + 0x140#64) (spF + 0x190#64) 0x50 4 (simp [leBytes32])
        r_abs (spF + 0x140#64) (spF + 0x194#64) 0x54 16 (exact ht16)
        r_abs (spF + 0x140#64) (spF + 0x1a4#64) 0x64 4 (simp [hck32])
        r_abs (spF + 0x140#64) (spF + 0x1a8#64) 0x68 16 (simp [hck32])
        r_mrg (spF + 0x140#64) (spF + 0x1b8#64) 0x78 0xf8
        r_absu (spF + 0x2d0#64) (spF + 0x380#64) 0xb0 16
        r_mrg (spF + 0x2d0#64) (spF + 0x390#64) 0xc0 0x1f0; sym_bind_regs rb4
        have hw28_4 : leBytes32 (rb4.x28.truncate 32) = ((keyToBytes32 ck.key).drop 16).take 4 := by
          have h4 : (((keyToBytes32 ck.key).drop 16).take 4).length = 4 := by simp [hck32]
          dsimp only [rb4]
          rw [zext64_trunc32, Carbon.Pure.readSlice_zero_exact h4,
              HandshakeTryDecrypt3a.leBytes32_word32_eq (by omega)]
          exact Carbon.Pure.readSlice_zero_exact h4
        refine Reaches.mono_pre ?_
          (hok_cont tr tr.ratchet ck pa1 sa1 nextPtr tape rb4
            htr (Or.inl ⟨hfck, rfl⟩) (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl hx24_k rfl hw28_4 (simdCsEq_v8_15 hs_fck))
        dsimp only [ptsToU64, ptsToU32]; sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3e
