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
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b

/-!
# `try_decrypt_with_state<Coins>` Stage 4 Commit Path (`Cli.HandshakeTryDecrypt3g`)

Proves `reaches_aes_dec_bound` and `try_decrypt_commit_ok` (`+0x6b8..+0x704 -> +0x4b0..+0x4f4 -> +0x38c`),
replacing `tr.pqrState`, committing the updated `TripleRatchet` to `SessionStructure`, clearing
unacknowledged prekey state, and writing `Poll::Ready(Ok(pt))` to `sretPtr` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3g

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  Reaches_ptsTo_va_bound Reaches_ptsToUninit_va_bound
  emp_sepConj sepConj_comm sepExists_intro sepImp_mp ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (bytesToBlock)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey RatchetState TripleRatchet aesCbcDecrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustVecU8Own IdentityKeyAt
  RatchetStateOwn TripleRatchetOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcDecResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  ofNat64_eq_zero_iff SimdCsEq simdCsEq_upd simdCsEq_v8_15 ofNat64_toNat)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptStackNeed reloc_tripleRatchet)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx td_memcpy_uninit_ok TryDecSavedGprs try_decrypt_ret_epilogue)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (simdCsEq_call)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b (hrm_dealloc_no_refund_ok absorb_pts)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  ExtDepsProtocol2.clearUnackPreKeyMsgSpec_frameX16 ExtDepsProtocol2.clearUnackPreKeyMsgSpec_frameX30
  ExtDepsProtocol3.trApplyToSessionStateSpec_frameX16 ExtDepsProtocol3.trApplyToSessionStateSpec_frameX30

local syntax "r_abs" term:max term:max term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_fgt" term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_mrg" term:max term:max term:max term:max : tactic

macro_rules
  | `(tactic| r_abs $b $p $m $n ($hl)) =>
    `(tactic| refine absorb_pts $b $p $m $n (by decide) (by (try simp only [BitVec.add_assoc]); try rfl) (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_fgt $p $n ($hl)) =>
    `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_mrg $b $q $m $n) =>
    `(tactic| refine reaches_merge_uninit $b $m $n (by decide) (by rw [show $b + BitVec.ofNat 64 $m = $q by (try simp only [BitVec.add_assoc]); try rfl]; sep_frame; exact Entails.rfl) ?_)

private theorem add_offset_bound (base : BitVec 64) (off sz lim : Nat)
    (hlim : base.toNat + lim ≤ 2 ^ 64) (hle : off + sz ≤ lim) (hsz : 0 < sz := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Extracts `outPtr.toNat + ctLen ≤ 2 ^ 64` from the decrypted buffer's `ptsTo` + `ptsToUninit` tail. -/
theorem reaches_aes_dec_bound {onExit : ProcessOutcome → Prop} {pc outPtr : BitVec 64}
    {pt : List (BitVec 8)} {ctLen : Nat} {P Rest : SepProp} {post : BitVec 64 → SepProp}
    (hlt : pt.length < ctLen)
    (hperm : P ⊢ (ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ∗ Rest)
    (hk : outPtr.toNat + ctLen ≤ 2 ^ 64 → Reaches onExit pc
      ((ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length)) ∗ Rest) post) :
    Reaches onExit pc P post := by
  have hva_lt : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  refine Reaches.mono_pre hperm ?_
  refine Reaches.mono_pre (P' := ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗
    (ptsTo outPtr .full pt ∗ Rest)) (by sep_perm) ?_
  refine Reaches_ptsToUninit_va_bound (by omega : 0 < ctLen - pt.length) fun hu => ?_
  cases pt with
  | nil =>
    have hbnd : outPtr.toNat + ctLen ≤ 2 ^ 64 := by
      simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero] at hu
      omega
    exact Reaches.mono_pre (by sep_perm) (hk hbnd)
  | cons b bs =>
    refine Reaches.mono_pre (P' := ptsTo outPtr .full (b :: bs) ∗
      (ptsToUninit (outPtr + BitVec.ofNat 64 (b :: bs).length) (ctLen - (b :: bs).length) ∗ Rest)) (by sep_perm) ?_
    refine Reaches_ptsTo_va_bound (List.cons_ne_nil b bs) fun hp => ?_
    have hbnd : outPtr.toNat + ctLen ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)] at hu; omega
    exact Reaches.mono_pre (by sep_perm) (hk hbnd)

set_option maxHeartbeats 400000 in
private theorem commit_from_6e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa sa : Nat) (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rbD : MachineRegs) (sretPtr statePtr outPtr spqrPtr : BitVec 64) (spqrCap : Nat)
    (rs2 : RatchetState) (spqrState : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (sdAfter : ProtoSessionData) (pt ct : List (BitVec 8))
    (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hct_lt63 : ct.length < 2 ^ 63) (hpt_lt : pt.length < ct.length)
    (hout_nz : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + ct.length ≤ 2 ^ 64)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsp : rbD.sp = rb0.sp - 0x5e0#64) (hx9 : rbD.x9 = (rb0.sp - 0x5e0#64) + 0x2c0#64)
    (hx19 : rbD.x19 = sretPtr) (hx20 : rbD.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx21 : rbD.x21 = statePtr) (hx24 : rbD.x24 = BitVec.ofNat 64 spqrState.length)
    (hsimd : SimdCsEq rb0 rbD)
    (hok_post : ∀ pa' sa', pa - pops.callPhys ≤ pa' → sa - pops.callSlots ≤ sa' →
      let tr' : TripleRatchet (List (BitVec 8)) :=
        { ratchet := rs2, pqrState := spqrState, localIdentityKey := localIk, remoteIdentityKey := remoteIk }
      let sd'' : ProtoSessionData :=
        { applyTrProto tr' sdAfter with pendingPreKey := none, pendingKyberPreKey := none }
      ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full sd'' ∗
          m.Heap pa' sa' ∗ KeepPayload)) ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x6e4#64)
      (ctx ∗ regsOwn rbD ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 8 ∗ ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToUninit (spF + 0x10#64) 0x18 ∗ ptsToU64 (spF + 0x28#64) .full spqrPtr ∗
        ptsToUninit (spF + 0x30#64) 8 ∗
        RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗
        ptsToUninit (spF + 0xe8#64) 24 ∗
        IdentityKeyAt (spF + 0x100#64) .full localIk ∗
        IdentityKeyAt (spF + 0x120#64) .full remoteIk ∗
        ptsToUninit (spF + 0x140#64) 0x1c0 ∗
        ptsTo (spF + 0x300#64) .full (leBytes64 (BitVec.ofNat 64 ct.length) ++ leBytes64 outPtr) ∗
        ptsTo (spF + 0x310#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)) ∗
        ptsToUninit (spF + 0x318#64) 0x268 ∗
        (if spqrCap = 0 then emp
         else ptsTo spqrPtr .full spqrState ∗
           ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
           m.Block spqrPtr spqrCap) ∗
        m.Block outPtr ct.length ∗ ptsTo outPtr .full pt ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length) ∗
        SessionStructureOwn m.Block statePtr .full sdAfter ∗
        TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF innerNeed
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven4d4 := hpl.no_veneers tryDecryptWithStateAtom.id 0x4d4
  have hven4e0 := hpl.no_veneers tryDecryptWithStateAtom.id 0x4e0
  have hven4e8 := hpl.no_veneers tryDecryptWithStateAtom.id 0x4e8
  have hrD : rbD =
      { rbD with sp := spF, x9 := spF + 0x2c0#64, x19 := sretPtr,
                 x20 := spF + 0x140#64, x21 := statePtr, x24 := BitVec.ofNat 64 spqrState.length } := by
    cases rbD; dsimp only at hsp hx9 hx19 hx20 hx21 hx24 ⊢; rw [hsp, hx9, hx19, hx20, hx21, hx24]
  rw [congrArg regsOwn hrD]; dsimp only [ptsToU64]
  have hs_e8 : ptsToUninit (spF + 0xe8#64) 24 = (ptsToUninit (spF + 0xe8#64) 16 ∗ ptsToUninit (spF + 0xf8#64) 8) := by
    rw [ptsToUninit_add (m := 16) (n := 8) (by decide), BitVec.add_assoc]; rfl
  have hs_140 : ptsToUninit (spF + 0x140#64) 0x1c0 =
      (ptsToUninit (spF + 0x140#64) 16 ∗ ptsToUninit (spF + 0x150#64) 8 ∗ ptsToUninit (spF + 0x158#64) 16 ∗
        ptsToUninit (spF + 0x168#64) 16 ∗ ptsToUninit (spF + 0x178#64) 8 ∗ ptsToUninit (spF + 0x180#64) 16 ∗
        ptsToUninit (spF + 0x190#64) 264 ∗ ptsToUninit (spF + 0x298#64) 0x68) := by
    rw [show (0x1c0 : Nat) = 16 + (8 + (16 + (16 + (8 + (16 + (264 + 0x68)))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hs_sret : ptsToUninit sretPtr 48 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗ ptsToUninit (sretPtr + 32#64) 16) := by
    rw [show (48 : Nat) = 8 + (16 + (8 + 16)) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hs_e8, Entails.of_eq hs_140, Entails.of_eq hs_sret]
  sym_steps to 0x4d4
  (repeat rw [Carbon.Pure.leBytes128_append])
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xe8#64) (BitVec.ofNat 64 spqrCap) spqrPtr).symm,
          Entails.of_eq (ptsToU64_pair_eq (sretPtr + 8#64) (BitVec.ofNat 64 ct.length) outPtr).symm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let tr' : TripleRatchet (List (BitVec 8)) :=
    { ratchet := rs2, pqrState := spqrState, localIdentityKey := localIk, remoteIdentityKey := remoteIk }
  have hpack_pqr : (ptsToU64 (spF + 0xe8#64) .full (BitVec.ofNat 64 spqrCap) ∗
      ptsToU64 (spF + 0xf0#64) .full spqrPtr ∗ ptsTo (spF + 0xf8#64) .full (leBytes64 (BitVec.ofNat 64 spqrState.length)) ∗
      (if spqrCap = 0 then emp
       else ptsTo spqrPtr .full spqrState ∗
         ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗ m.Block spqrPtr spqrCap)) ⊢
      RustVecU8Own m.Block (spF + 0xe8#64) .full spqrState := by
    dsimp only [RustVecU8Own, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ spqrCap); refine Entails.trans ?_ (sepExists_intro _ spqrPtr)
    rw [pure_eq_emp ⟨add_offset_bound spF 0xe8 24 1504 hsp_top (by decide), hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩, emp_sepConj]
    exact Entails.rfl
  refine reaches_apply_sub hpack_pqr (by sep_frame; exact Entails.rfl) ?_
  have hpack_tr : (RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗
      RustVecU8Own m.Block (spF + 0xe8#64) .full spqrState ∗
      IdentityKeyAt (spF + 0x100#64) .full localIk ∗
      IdentityKeyAt (spF + 0x120#64) .full remoteIk) ⊢
      TripleRatchetOwn m.Block (spF + 0x38#64) .full tr' := by
    dsimp only [TripleRatchetOwn, tr']; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp (add_offset_bound spF 0x38 264 1504 hsp_top (by decide)), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hpack_tr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_tripleRatchet m.Block .full tr' (spF + 0x38#64) (spF + 0x190#64)
    (add_offset_bound spF 0x190 264 1504 hsp_top (by decide))) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rawTr, hrawTr⟩
  have hmc_pure : (spF + 0x190#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 264#64)).toNat ≤ 2 ^ 64 ∧
      (spF + 0x38#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 264#64)).toNat ≤ 2 ^ 64 ∧
      rawTr.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 264#64)).toNat ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 264#64)).toNat < 2 ^ 63 :=
    ⟨add_offset_bound spF 0x190 264 1504 hsp_top (by decide),
     add_offset_bound spF 0x38 264 1504 hsp_top (by decide), hrawTr, by decide⟩
  obtain ⟨_, _, _, _⟩ := hmc_pure
  sym_call (td_memcpy_uninit_ok .full rawTr hpl hctx)
  have hs_mc := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
  have hrepack_tr190 : (ptsTo (spF + 0x190#64) .full rawTr ∗
      (ptsTo (spF + 0x190#64) .full rawTr -∗ TripleRatchetOwn m.Block (spF + 0x190#64) .full tr')) ⊢
      TripleRatchetOwn m.Block (spF + 0x190#64) .full tr' := by rw [sepConj_comm]; exact sepImp_mp _ _
  refine reaches_apply_sub hrepack_tr190 (by sep_frame; exact Entails.rfl) ?_
  r_fgt (spF + 0x38#64) 264 (exact hrawTr)
  sym_steps to 0x4e0
  sym_call (pext.tr_apply_to_session_ok (spF + 0x190#64) statePtr tr' sdAfter pa sa)
  have hs_ap := simdCsEq_call hs_mc ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  sym_steps to 0x4e8
  sym_call (pext.session_state_clear_unack_ok statePtr (applyTrProto tr' sdAfter) pa1 sa1)
  have hs_cl := simdCsEq_call hs_ap ‹CalleeSavedPreserved _ _›
  sym_steps to 0x38c
  refine reaches_mat_uninit (sretPtr + 32#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 ht16 => ?_
  have hpack_sret : (ptsTo sretPtr .full (leBytes64 resultOkNeg2Word) ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
      ptsToU64 (sretPtr + 16#64) .full outPtr ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)) ∗
      ptsTo outPtr .full pt ∗
      ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length) ∗
      m.Block outPtr ct.length ∗
      ptsTo (sretPtr + 32#64) .full tail16) ⊢
      PollReadyVecResultOwn m.Block sretPtr (some pt) := by
    have hvec : (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 ct.length) ∗
        ptsToU64 (sretPtr + 16#64) .full outPtr ∗
        ptsTo (sretPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)) ∗
        ptsTo outPtr .full pt ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length) ∗
        m.Block outPtr ct.length) ⊢
        RustVecU8Own m.Block (sretPtr + 8#64) .full pt := by
      have hct_nz : ct.length ≠ 0 := by omega
      dsimp only [RustVecU8Own, ptsToU64]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ ct.length)
      refine Entails.trans ?_ (sepExists_intro _ outPtr)
      simp only [hct_nz, ↓reduceIte]
      rw [pure_eq_emp ⟨add_offset_bound sretPtr 8 24 48 hsret48 (by decide), Nat.le_of_lt hpt_lt, hct_lt63, hout_nz, hout_bnd⟩, emp_sepConj]
      exact Entails.rfl
    dsimp only [PollReadyVecResultOwn, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ tail16)
    rw [pure_eq_emp ⟨hsret48, ht16⟩, emp_sepConj]
    sep_frame
    exact hvec
  refine reaches_apply_sub hpack_sret (by sep_frame; exact Entails.rfl) ?_
  r_abs spF (spF + 8#64) 8 8 (rfl); r_mrg spF (spF + 0x10#64) 0x10 0x18
  r_abs spF (spF + 0x28#64) 0x28 8 (rfl); r_mrg spF (spF + 0x30#64) 0x30 8
  r_mrg spF (spF + 0x38#64) 0x38 264
  r_abs spF (spF + 0x140#64) 0x140 16 (rfl); r_abs spF (spF + 0x150#64) 0x150 8 (rfl)
  r_mrg spF (spF + 0x158#64) 0x158 16
  r_abs spF (spF + 0x168#64) 0x168 16 (rfl); r_abs spF (spF + 0x178#64) 0x178 8 (rfl)
  r_mrg spF (spF + 0x180#64) 0x180 16; r_mrg spF (spF + 0x190#64) 0x190 264
  r_mrg spF (spF + 0x298#64) 0x298 0x68
  r_abs spF (spF + 0x300#64) 0x300 16 (rfl); r_abs spF (spF + 0x310#64) 0x310 8 (rfl)
  r_mrg spF (spF + 0x318#64) 0x318 0x268
  sym_bind_regs rbEnd
  refine Reaches.mono_post (hok_post pa1 sa1 hpa1 hsa1)
    (Reaches.mono_pre ?_
      (try_decrypt_ret_epilogue m pops hcode rb0 rbEnd _ hsp_bound hsp_al rfl (simdCsEq_upd hs_cl rfl)))
  sep_frame

set_option maxHeartbeats 400000 in
/-- Stage 4 commit path (`+0x6b8..+0x704 -> +0x4b0..+0x4f4 -> +0x38c`): frees old `tr.pqrState`,
installs `spqrState`, applies `tr'` to `SessionStructure`, clears unacknowledged prekeys, and
writes `Poll::Ready(Ok(pt))` to `sretPtr`. -/
theorem try_decrypt_commit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (pa sa : Nat) (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rb : MachineRegs) (sretPtr statePtr spqrPtr : BitVec 64) (spqrCap : Nat)
    (rs2 : RatchetState) (oldPqrState spqrState : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (sdAfter : ProtoSessionData) (keyBytes ivBytes ct pt : List (BitVec 8))
    (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hct_lt63 : ct.length < 2 ^ 63)
    (hdec : aesCbcDecrypt aes256Dec (bytesToKey keyBytes) (bytesToBlock ivBytes) ct = some pt)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx21 : rb.x21 = statePtr)
    (hx23 : rb.x23 = (rb0.sp - 0x5e0#64) + 0x3d0#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 spqrState.length) (hsimd : SimdCsEq rb0 rb)
    (hok_post : ∀ pa' sa', pa - pops.callPhys ≤ pa' → sa - pops.callSlots ≤ sa' →
      let tr' : TripleRatchet (List (BitVec 8)) :=
        { ratchet := rs2, pqrState := spqrState, localIdentityKey := localIk, remoteIdentityKey := remoteIk }
      let sd'' : ProtoSessionData :=
        { applyTrProto tr' sdAfter with pendingPreKey := none, pendingKyberPreKey := none }
      ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full sd'' ∗
          m.Heap pa' sa' ∗ KeepPayload)) ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x6b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 8 ∗ ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToUninit (spF + 0x10#64) 0x18 ∗ ptsToU64 (spF + 0x28#64) .full spqrPtr ∗
        ptsToUninit (spF + 0x30#64) 8 ∗
        RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗
        RustVecU8Own m.Block (spF + 0xe8#64) .full oldPqrState ∗
        IdentityKeyAt (spF + 0x100#64) .full localIk ∗
        IdentityKeyAt (spF + 0x120#64) .full remoteIk ∗
        ptsToUninit (spF + 0x140#64) 0x290 ∗
        AesCbcDecResultOwn pl m.Block (spF + 0x3d0#64) keyBytes ivBytes ct ∗
        ptsToUninit (spF + 0x3e8#64) 0x198 ∗
        (if spqrCap = 0 then emp
         else ptsTo spqrPtr .full spqrState ∗
           ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
           m.Block spqrPtr spqrCap) ∗
        SessionStructureOwn m.Block statePtr .full sdAfter ∗
        TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF innerNeed
  rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven6dc := hpl.no_veneers tryDecryptWithStateAtom.id 0x6dc
  have hr : rb =
      { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64,
                x21 := statePtr, x23 := spF + 0x3d0#64, x24 := BitVec.ofNat 64 spqrState.length } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx23 hx24 ⊢; rw [hsp, hx19, hx20, hx21, hx23, hx24]
  rw [congrArg regsOwn hr]
  sym_open_inv [RustVecU8Own] as ⟨oldCap, oldPtr, _, hold_le, hold_63, _, _⟩
  dsimp only [AesCbcDecResultOwn]; rw [hdec]; dsimp only
  sym_open_inv as ⟨outPtr, hout_nz, hpt_lt⟩
  refine reaches_aes_dec_bound hpt_lt (by sep_frame; exact Entails.rfl) fun hout_bnd => ?_
  have hs_300 : ptsToUninit (spF + 0x140#64) 0x290 =
      (ptsToUninit (spF + 0x140#64) 0x1c0 ∗ ptsToUninit (spF + 0x300#64) 16 ∗
        ptsToUninit (spF + 0x310#64) 8 ∗ ptsToUninit (spF + 0x318#64) 0xb8) := by
    rw [show (0x290 : Nat) = 0x1c0 + (16 + (8 + 0xb8)) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hs_300,
          Entails.of_eq (ptsToU64_pair_eq (spF + 0x3d0#64) (BitVec.ofNat 64 ct.length) outPtr)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]
  sym_steps to 0x6d0
  rw [Carbon.Pure.leBytes128_append]
  r_fgt (spF + 0x3d0#64) 16 (rfl); r_abs (spF + 0x3d0#64) (spF + 0x3e0#64) 16 8 (rfl)
  r_mrg (spF + 0x318#64) (spF + 0x3d0#64) 0xb8 24; r_mrg (spF + 0x318#64) (spF + 0x3e8#64) 0xd0 0x198
  sym_branch hold0
  · have hc0 : oldCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hold0
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    r_fgt (spF + 0xe8#64) 8 (rfl); r_abs (spF + 0xe8#64) (spF + 0xf0#64) 8 8 (rfl)
    r_abs (spF + 0xe8#64) (spF + 0xf8#64) 16 8 (rfl); sym_bind_regs rbD
    refine Reaches.mono_pre ?_
      (commit_from_6e4 m F K pops pa sa hpl hctx hcode pext rb0 rbD sretPtr statePtr outPtr spqrPtr spqrCap
        rs2 spqrState localIk remoteIk sdAfter pt ct KeepPayload RetPost
        hsp_bound hsp_al hsp_top hsret48 hpa hsa hct_lt63 hpt_lt hout_nz hout_bnd
        hspqr_le hspqr_63 hspqr_nz hspqr_bnd rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd) hok_post)
    dsimp only [ptsToU64]; sep_frame
  · have hc_ne : oldCap ≠ 0 := fun h0 => by subst h0; simp at hold0
    simp only [hc_ne, ↓reduceIte]; sym_steps to 0x6dc
    r_fgt oldPtr oldPqrState.length (rfl)
    refine reaches_merge_uninit oldPtr oldPqrState.length (oldCap - oldPqrState.length) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [Nat.add_sub_of_le hold_le]
    have htn : (BitVec.ofNat 64 oldCap).toNat = oldCap := ofNat64_toNat (by omega)
    sym_call (hrm_dealloc_no_refund_ok m oldPtr oldCap pa sa hpl hrt hm)
    have hs_fr := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x6e4
    r_fgt (spF + 0xe8#64) 8 (rfl); r_abs (spF + 0xe8#64) (spF + 0xf0#64) 8 8 (rfl)
    r_abs (spF + 0xe8#64) (spF + 0xf8#64) 16 8 (rfl); sym_bind_regs rbD
    refine Reaches.mono_pre ?_
      (commit_from_6e4 m F K pops pa sa hpl hctx hcode pext rb0 rbD sretPtr statePtr outPtr spqrPtr spqrCap
        rs2 spqrState localIk remoteIk sdAfter pt ct KeepPayload RetPost
        hsp_bound hsp_al hsp_top hsret48 hpa hsa hct_lt63 hpt_lt hout_nz hout_bnd
        hspqr_le hspqr_63 hspqr_nz hspqr_bnd rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hs_fr) hok_post)
    dsimp only [ptsToU64]; sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3g
