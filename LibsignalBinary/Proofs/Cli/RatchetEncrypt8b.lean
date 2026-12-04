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
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt6a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5a
import LibsignalBinary.Proofs.Cli.RatchetEncrypt6b
import LibsignalBinary.Proofs.Cli.RatchetEncrypt8a
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` `prev` Drop, OTR Error & `otr_from_session` (`Cli.RatchetEncrypt8b`)

Proves `encrypt_drop_prev_epilogue_57c` (`+0x57c..exit`), `encrypt_otr_err_22c` (`+0x22c..exit`),
and `encrypt_otr_from_20c` (`+0x20c..+0x2cc`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt8b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress SignalProtocolError)
open CryptoVerification.LibsignalSpqrV1 (MlKem sendPanicsB spqrDeps spqrHkdfWith spqrV1)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OutgoingTripleRatchetOwn OutgoingTripleRatchetResultOwn ProtoSessionData RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own SessionStructureOwn SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CiphertextMessageVal CliAddressOwn DirOwn PollReadyCiphertextResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto otrFromSessionStateSpec_frameX16 otrFromSessionStateSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliExtProtocol CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (BoxedFuture24AddrOwn DirValidRead DynFutureVtableLoaded identitiesDirBytes loadSessionFutVtAtom noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliExtStoresSpqr CliStoresSpqrOps coinsTapePad otrEncryptPure)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ctx_encrypt_code encryptAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq memcpy_in_hrm memcpy_u8_pure ofNat64_eq_zero_iff simdCsEq_step simdCsEq_upd simdCsEq_v8_15)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_hrm_ctx freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_forget_vecHdr24 reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30 drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 reaches_blr_call reaches_ptsTo_lt_pow64 relocHead_otr relocHead_speAny split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_boxed24 reaches_forget_ptsTo_len reaches_forget_u64 speOwn_to_any spe_sessionNotFound_some_own)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (EncryptLocals EncryptPollSlots encrypt_epilogue_err ptsToU128_pair_eq reaches_apply_sub readSlice_zero_leBytes128_pair sessionStructure_peek_cap ss_cap_ne_neg1 word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 word64OfBytesLE_append_prefix)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (neg3_add3_ne_zero_iff reaches_clean_ctx reaches_forget_pair24 reaches_pers_extract sepImp_mp_swap simdCsEq_trans_cs)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5a (split_ptsTo_48_hdr)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5 (EncryptExitPost)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6a (EncryptEvalHwand isVecCapWord_add_one_ne_zero ratchetEncFromUnack)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6b (add_off)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt8a (encrypt_remote_ik_from_2cc split_ptsTo_192_otr split_ptsTo_48_q3)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  otrFromSessionStateSpec_frameX16 otrFromSessionStateSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30

/-! ## 3. Shared `prev` Drop (`+0x57c`), OTR Error (`+0x4a4`), & `otr_from_session` (`+0x20c..+0x2cc`) -/

set_option maxHeartbeats 400000 in
theorem encrypt_drop_prev_epilogue_57c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr futVt wakerVt : BitVec 64}
    {bs40 : List (BitVec 8)} {SpeHeap Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = word64OfBytesLE bs40 0) (hx23 : rb.x23 = word64OfBytesLE (bs40.drop 8) 0)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hspe : (ptsToU64 (sretPtr + 8#64) .full rb.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ SpeHeap ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x57c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x58 ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ ptsToUninit (spF + 0x128#64) 832 ∗
        EncryptPollSlots spF 0#8 futPtr futVt wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 0x458 ∗
        ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
        ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ SpeHeap ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x5c8; have _ := hcode; have _ := hven; have _ := hrem
  intro spF; unfold EncryptExitPost
  have hr : rb = { rb with
      sp := spF, x19 := sretPtr, x21 := word64OfBytesLE bs40 0, x23 := word64OfBytesLE (bs40.drop 8) 0,
      x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 } := by
    cases rb; dsimp only at hsp hx19 hx21 hx23 hx26 hx28 ⊢; rw [hsp, hx19, hx21, hx23, hx26, hx28]
  rw [hr]; dsimp only [RustVecVecU8Own, RustVecU8SliceOwn, spF]
  sym_open_inv as ⟨prevCap, prevBuf, _, _, hpv63, _, hpvNe, _, _⟩
  simp only [List.length_nil, Nat.sub_zero, Nat.mul_zero, BitVec.add_zero]
  sym_steps to 0x5b4; sym_branch hpv0
  · have hc0 : prevCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hpv0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 ((rb0.sp - 3040#64) + 0x110#64) _ _ _ (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x110#64) 24 832 (by decide) (by rw [add_off _ 0x110#64 24#64 0x128#64]; sep_frame; exact Entails.rfl) ?_)
    sym_bind_regs r2; simp only [Nat.reduceAdd]
    exact Reaches.mono_pre (by sep_perm)
      (encrypt_epilogue_err (m := m) (rb := r2) (ptPtr := ptPtr) (ptLen := ptLen)
        (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (otrFlag := 0#8) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt)
        (SpeHeap := SpeHeap) (Frame := m.Heap pa sa ∗ Frame)
        hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl) hspe (by simpa only [sepConj_assoc] using hwand))
  · have hc_ne : prevCap ≠ 0 := fun h0 => by subst h0; simp at hpv0
    simp only [hc_ne, ↓reduceIte]; have _ := hpvNe
    sym_steps to 0x5c8
    sym_call (dealloc_no_refund_in_hrm_ctx m prevBuf (24 * prevCap) pa sa hpl hrt hm)
    have hcsPv := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_vecHdr24 ((rb0.sp - 3040#64) + 0x110#64) _ _ _ (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x110#64) 24 832 (by decide) (by rw [add_off _ 0x110#64 24#64 0x128#64]; sep_frame; exact Entails.rfl) ?_)
    sym_bind_regs r2; simp only [Nat.reduceAdd]
    exact Reaches.mono_pre (by sep_perm)
      (encrypt_epilogue_err (m := m) (rb := r2) (ptPtr := ptPtr) (ptLen := ptLen)
        (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (otrFlag := 0#8) (futPtr := futPtr) (futVt := futVt) (wakerVt := wakerVt)
        (SpeHeap := SpeHeap) (Frame := m.Heap pa sa ∗ Frame)
        hctx hsp0 hf_le hsret_al hsret_248 hl40 rfl rfl rfl rfl rfl rfl
        (by dsimp only [SimdCsEq, r2]; exact simdCsEq_trans_cs hsimd hcsPv ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        hspe (by simpa only [sepConj_assoc] using hwand))

set_option maxHeartbeats 400000 in
private theorem encrypt_otr_err_22c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {sdCur : ProtoSessionData} {err : SignalProtocolError}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = (rb0.sp - 3040#64) + 0x580#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x22c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ ptsToUninit (spF + 0x288#64) 480 ∗
        EncryptPollSlots spF 0#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        OutgoingTripleRatchetResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗ ptsToUninit (spF + 0x648#64) 0x538 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven_ss := hpl.no_veneers encryptAtom.id 0x578; have _ := hcode; have _ := hven_ss; intro spF
  refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64)
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun _ => ?_
  dsimp only [OutgoingTripleRatchetResultOwn]; sym_open_inv as ⟨tail144, _, htail144⟩
  refine reaches_apply_sub (Entails.trans (speOwn_to_any (err := err))
    (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) (by bv_omega)))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
  let bs48 := leBytes64 wSpe ++ bs40
  have hl48 : bs48.length = 48 := by simp [bs48, leBytes64, hl40]
  have hmerge48 : (ptsToU64 (spF + 0x588#64) .full wSpe ∗ ptsTo ((spF + 0x588#64) + 8#64) .full bs40) ⊢
      ptsTo (spF + 0x588#64) .full bs48 := by
    have happ := (ptsTo_append (addr := spF + 0x588#64) (dq := .full) (bs1 := leBytes64 wSpe) (bs2 := bs40) (by simp [leBytes64, hl40])).symm
    exact Entails.of_eq (by unfold ptsToU64; exact happ)
  refine reaches_apply_sub (Entails.trans hmerge48 (Entails.of_eq (split_ptsTo_48_q3 (spF + 0x588#64) hl48)))
    (by sep_frame; exact Entails.rfl) ?_
  have h648_sp : ptsToUninit (spF + 0x648#64) 0x538 =
      (ptsToUninit (spF + 0x648#64) 0x208 ∗ ptsToUninit (spF + 0x850#64) 16 ∗ ptsToUninit (spF + 0x860#64) 8 ∗
       ptsToUninit (spF + 0x868#64) 0x168 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗
       ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 8 ∗ ptsToUninit (spF + 0xab0#64) 32 ∗
       ptsToUninit (spF + 0xad0#64) 16 ∗ ptsToUninit (spF + 0xae0#64) 0xa0) := by
    rw [ptsToUninit_add (m := 0x208) (n := 0x330) (by decide), add_off spF 0x648#64 0x208#64 0x850#64,
      ptsToUninit_add (addr := spF + 0x850#64) (m := 16) (n := 0x320) (by decide), add_off spF 0x850#64 16#64 0x860#64,
      ptsToUninit_add (addr := spF + 0x860#64) (m := 8) (n := 0x318) (by decide), add_off spF 0x860#64 8#64 0x868#64,
      ptsToUninit_add (addr := spF + 0x868#64) (m := 0x168) (n := 0x1b0) (by decide), add_off spF 0x868#64 0x168#64 0x9d0#64,
      ptsToUninit_add (addr := spF + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), add_off spF 0x9d0#64 16#64 0x9e0#64,
      ptsToUninit_add (addr := spF + 0x9e0#64) (m := 8) (n := 0x198) (by decide), add_off spF 0x9e0#64 8#64 0x9e8#64,
      ptsToUninit_add (addr := spF + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), add_off spF 0x9e8#64 192#64 0xaa8#64,
      ptsToUninit_add (addr := spF + 0xaa8#64) (m := 8) (n := 0xd0) (by decide), add_off spF 0xaa8#64 8#64 0xab0#64,
      ptsToUninit_add (addr := spF + 0xab0#64) (m := 32) (n := 0xb0) (by decide), add_off spF 0xab0#64 32#64 0xad0#64,
      ptsToUninit_add (addr := spF + 0xad0#64) (m := 16) (n := 0xa0) (by decide), add_off spF 0xad0#64 16#64 0xae0#64]
  refine reaches_apply_sub (Entails.of_eq h648_sp) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = { rb with
      sp := spF, x19 := sretPtr, x21 := spF + 0x580#64, x25 := spF + 0x580#64,
      x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; dsimp only at hsp hx19 hx21 hx25 hx26 hx28 hx29 ⊢; rw [hsp, hx19, hx21, hx25, hx26, hx28, hx29]
  rw [hr]; dsimp only [EncryptPollSlots, spF]; sym_steps to 0x544
  repeat rw [← ptsToU128_pair_eq]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hab0_hdr : (ptsToU128 ((rb0.sp - 3040#64) + 0xab0#64) .full (word128OfBytesLE bs48 0) ∗
      ptsToU128 ((rb0.sp - 3040#64) + 0xac0#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
      ptsToU128 ((rb0.sp - 3040#64) + 0xad0#64) .full (word128OfBytesLE (bs48.drop 32) 0)) ⊢
      (ptsToU64 ((rb0.sp - 3040#64) + 0xab0#64) .full wSpe ∗
       ptsToU64 ((rb0.sp - 3040#64) + 0xab8#64) .full (word64OfBytesLE bs40 0) ∗
       ptsToU64 ((rb0.sp - 3040#64) + 0xac0#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
       ptsToU128 ((rb0.sp - 3040#64) + 0xac8#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
       ptsToU64 ((rb0.sp - 3040#64) + 0xad8#64) .full (word64OfBytesLE (bs40.drop 32) 0)) := by
    have hq3 := (split_ptsTo_48_q3 ((rb0.sp - 3040#64) + 0xab0#64) hl48).symm
    have hhdr := split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0xab0#64) hl48
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq3 hhdr
    have hw0 : word64OfBytesLE bs48 0 = wSpe := by
      dsimp only [bs48]; rw [word64OfBytesLE_append_prefix (by simp [leBytes64]), Carbon.Pure.word64OfBytesLE_leBytes64]
    have hd8 : bs48.drop 8 = bs40 := by simp [bs48, leBytes64]
    have hd16 : bs48.drop 16 = bs40.drop 8 := by rw [show (16 : Nat) = 8 + 8 from rfl, ← List.drop_drop, hd8]
    have hd24 : bs48.drop 24 = bs40.drop 16 := by rw [show (24 : Nat) = 8 + 16 from rfl, ← List.drop_drop, hd8]
    have hd40 : bs48.drop 40 = bs40.drop 32 := by rw [show (40 : Nat) = 8 + 32 from rfl, ← List.drop_drop, hd8]
    rw [hw0, hd8, hd16, hd24, hd40] at hhdr; exact Entails.of_eq (hq3.trans hhdr)
  have h588_pack : (ptsToU128 ((rb0.sp - 3040#64) + 0x588#64) .full (word128OfBytesLE bs48 0) ∗
      ptsToU128 ((rb0.sp - 3040#64) + 0x598#64) .full (word128OfBytesLE (bs48.drop 16) 0) ∗
      ptsToU128 ((rb0.sp - 3040#64) + 0x5a8#64) .full (word128OfBytesLE (bs48.drop 32) 0)) ⊢
      ptsTo ((rb0.sp - 3040#64) + 0x588#64) .full bs48 := by
    have hq3 := (split_ptsTo_48_q3 ((rb0.sp - 3040#64) + 0x588#64) hl48).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq3; exact Entails.of_eq hq3
  refine reaches_apply_sub hab0_hdr (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub h588_pack (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) ((rb0.sp - 3040#64) + 0x128#64) sdCur) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  sym_steps to 0x570; sym_branch hcmn
  · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp hcmn))
  · have hrestore_ss : (ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) ∗
        ((ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗ SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sdCur) ⊢
        SessionStructureOwn m.Block ((rb0.sp - 3040#64) + 0x128#64) .full sdCur :=
      sepImp_mp_swap (ptsToU64 ((rb0.sp - 3040#64) + 0x128#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) _
    refine reaches_apply_sub hrestore_ss (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x578
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_frame))
    sym_call (drop_glue_session_structure_atom_ok m ((rb0.sp - 3040#64) + 0x128#64) sdCur pa sa hpl hctx hs.runtimeCtx hm)
    have hcsSs := ‹CalleeSavedPreserved _ _›; sym_bind_regs r57c
    have hab0_pack : (ptsToU64 ((rb0.sp - 3040#64) + 0xab0#64) .full wSpe ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0xab8#64) .full (word64OfBytesLE bs40 0) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0xac0#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
        ptsToU128 ((rb0.sp - 3040#64) + 0xac8#64) .full (word128OfBytesLE (bs40.drop 16) 0) ∗
        ptsToU64 ((rb0.sp - 3040#64) + 0xad8#64) .full (word64OfBytesLE (bs40.drop 32) 0)) ⊢
        ptsTo ((rb0.sp - 3040#64) + 0xab0#64) .full bs48 := by
      have hhdr := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0xab0#64) hl48).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hhdr
      have hw0 : word64OfBytesLE bs48 0 = wSpe := by
        dsimp only [bs48]; rw [word64OfBytesLE_append_prefix (by simp [leBytes64]), Carbon.Pure.word64OfBytesLE_leBytes64]
      have hd8 : bs48.drop 8 = bs40 := by simp [bs48, leBytes64]
      have hd16 : bs48.drop 16 = bs40.drop 8 := by rw [show (16 : Nat) = 8 + 8 from rfl, ← List.drop_drop, hd8]
      have hd24 : bs48.drop 24 = bs40.drop 16 := by rw [show (24 : Nat) = 8 + 16 from rfl, ← List.drop_drop, hd8]
      have hd40 : bs48.drop 40 = bs40.drop 32 := by rw [show (40 : Nat) = 8 + 32 from rfl, ← List.drop_drop, hd8]
      rw [hw0, hd8, hd16, hd24, hd40] at hhdr; exact Entails.of_eq hhdr
    refine reaches_apply_sub hab0_pack (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x50#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x280#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x588#64) 48 hl48 (by sep_frame; exact Entails.rfl) ?_)))
    refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5b8#64) 144 htail144 (by sep_frame; exact Entails.rfl)
      (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x850#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xab0#64) 48 hl48 (by sep_frame; exact Entails.rfl) ?_))
    refine reaches_merge_uninit (rb0.sp - 3040#64) 0x50 8 (by decide) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x128#64) 344 8 (by decide) (by rw [add_off _ 0x128#64 344#64 0x280#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x128#64) 352 480 (by decide) (by rw [add_off _ 0x128#64 352#64 0x288#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 8 (by decide) (by rw [add_off _ 0x578#64 8#64 0x580#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 16 48 (by decide) (by rw [add_off _ 0x578#64 16#64 0x588#64]; sep_frame; exact Entails.rfl) ?_))))
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 64 144 (by decide) (by rw [add_off _ 0x578#64 64#64 0x5b8#64]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 208 0x208 (by decide) (by rw [add_off _ 0x578#64 208#64 0x648#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x2d8 24 (by decide) (by rw [add_off _ 0x578#64 0x2d8#64 0x850#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 0x2f0 0x168 (by decide) (by rw [add_off _ 0x578#64 0x2f0#64 0x868#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 8 48 (by decide) (by rw [add_off _ 0xaa8#64 8#64 0xab0#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 56 0xa0 (by decide) (by rw [add_off _ 0xaa8#64 56#64 0xae0#64]; sep_frame; exact Entails.rfl) ?_)))))
    simp only [Nat.reduceAdd]
    have hsimd' : SimdCsEq rb0 r57c := by
      dsimp only [SimdCsEq, r57c]; exact simdCsEq_trans_cs hsimd hcsSs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full
    exact Reaches.mono_pre (by dsimp only [EncryptPollSlots, SpeHeap]; sep_frame)
      (encrypt_drop_prev_epilogue_57c (rb0 := rb0) (rb := r57c) (rem := rem) (pa := pa) (sa := sa)
        (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0) (wakerVt := wakerVt)
        (bs40 := bs40) (SpeHeap := SpeHeap) (Frame := Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsret_al hsret_248 hl40
        rfl rfl rfl rfl rfl rfl hsimd'
        (sepImp_mp_swap (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) _) hwand)

set_option maxHeartbeats 400000 in
theorem encrypt_otr_from_20c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)}
    {sd : ProtoSessionData} {evTop : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hloc_ne : localPtr ≠ 0#64) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hrName_le : rName.length ≤ 8180) (hlName_le : lName.length ≤ 8180)
    (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hrik_lt : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hppk_ts : ∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)
    (hotr_dom : ∀ otr, pops.otrExtract sd = .ok otr → ¬ sd.remoteIdentityPublic.isEmpty ∧ otr.pqrState.length ≤ 300000 ∧
      (∀ serAddrs sm otr',
        otrEncryptPure F K otr ptext serAddrs (coinsTapePad tape) = .ok (sm, otr') →
        sops.sessSerBounded [] (some (applyOtrProto otr' (pops.otrSessionAfter sd))) ∧
        sops.sessSerBounded [] (some (applyOtrProto otr' sd)) ∧
        ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
          pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
          (∀ a, serAddrs = some a → a.length ≤ 64) →
          PksmNewBounded (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) sm))
    (hpan_dom : ∀ otr, pops.otrExtract sd = .ok otr → sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true))
    (hunack_dom : ∀ opkId kpkId tvSec tvNsec bk kyberCtOpt spkId,
      pops.unackEval sd = some (some (opkId, kpkId, tvSec, tvNsec, bk, kyberCtOpt, spkId)) →
      0 ≤ tvSec.toInt ∧ tvSec.toInt + 2592000 < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧ (∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536))
    (hev_eq : evTop = match pops.otrExtract sd with
      | .error _ => .err
      | .ok otr =>
        match if sd.remoteIdentityPublic.isEmpty then .ok none else (decodeIdentityKey sd.remoteIdentityPublic).map some with
        | .error _ => .err
        | .ok none => .panic
        | .ok (some remoteIk) => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk)
    (hpa : 6630000 + 2 * pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa)
    (hsa : 384 + 2 * pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa)
    (hpa_orig : paOrig ≤ pa - (6630000 + 2 * pops.callPhys + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length))
    (hsa_orig : saOrig ≤ sa - (384 + 2 * pops.callSlots + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx21 : rb.x21 = (rb0.sp - 3040#64) + 0x128#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64)
    (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : evTop.isPanic = false → EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out evTop) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x20c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sd ∗
        ptsToUninit (spF + 0x280#64) 488 ∗ EncryptPollSlots spF 0#8 futPtr0 futVt0 wakerVt ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗ ptsToUninit (spF + 0x580#64) 0x600 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ m.Heap pa sa ∗ (if evTop.isPanic then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x228; have _ := hcode; have _ := hven; intro spF
  have h280_sp : ptsToUninit (spF + 0x280#64) 488 = (ptsToUninit (spF + 0x280#64) 8 ∗ ptsToUninit (spF + 0x288#64) 480) := by
    rw [ptsToUninit_add (m := 8) (n := 480) (by decide), add_off spF 0x280#64 8#64 0x288#64]
  have h580_sp : ptsToUninit (spF + 0x580#64) 0x600 = (ptsToUninit (spF + 0x580#64) 200 ∗ ptsToUninit (spF + 0x648#64) 0x538) := by
    rw [ptsToUninit_add (m := 200) (n := 0x538) (by decide), add_off spF 0x580#64 200#64 0x648#64]
  refine reaches_apply_sub (Entails.of_eq h280_sp) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq h580_sp) (by sep_frame; exact Entails.rfl) ?_)
  have hr : rb = { rb with
      sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x21 := spF + 0x128#64,
      x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx25 hx26 hx28 hx29 ⊢; rw [hsp, hx19, hx20, hx21, hx25, hx26, hx28, hx29]
  rw [hr]; dsimp only [spF]; sym_steps
  sym_call (hproto.otr_from_session_ok ((rb0.sp - 3040#64) + 0x580#64) ((rb0.sp - 3040#64) + 0x128#64) sd pa sa)
  have hcs := ‹CalleeSavedPreserved _ _›
  have hsimd_c := simdCsEq_trans_cs hsimd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩; sym_bind_regs r22c
  cases hotr : pops.otrExtract sd with
  | error err =>
    rw [hev_eq] at hwand ⊢; rw [hotr] at hwand ⊢; have hwand := hwand rfl; dsimp only [EncryptEvalHwand] at hwand
    simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]
    exact Reaches.mono_pre (by sep_frame)
      (encrypt_otr_err_22c (rb0 := rb0) (rb := r22c) (rem := rem) (pa := pa1) (sa := sa1)
        (ptPtr := ptPtr) (ptLen := BitVec.ofNat 64 ptext.length) (remotePtr := remotePtr) (localPtr := localPtr)
        (sessPtr := sessPtr) (idPtr := idPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
        (sdCur := pops.otrSessionAfter sd) (err := err)
        (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248
        rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [SimdCsEq, r22c]; exact hsimd_c)
        (Entails.trans (by sep_perm) (hwand pa1 sa1 chIdOwn chIdPeers chSess nextPtr tape (by omega) (by omega))))
  | ok otr =>
    obtain ⟨hrik_ne, hpqr_le, hotr_post_full⟩ := hotr_dom otr hotr
    have hev_eq' : evTop = match decodeIdentityKey sd.remoteIdentityPublic with
        | .error _ => .err
        | .ok remoteIk => ratchetEncFromUnack F K pops sops entries ptext rName rDev lName lDev chIdOwn chIdPeers chSess tape sd otr remoteIk := by
      rw [hev_eq, hotr, Bool.eq_false_iff.mpr hrik_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases decodeIdentityKey sd.remoteIdentityPublic <;> rfl
    dsimp only [OutgoingTripleRatchetResultOwn]
    let p0 := rb0.sp - 3040#64
    refine reaches_apply_sub (relocHead_otr m.Block otr (p0 + 0x580#64) (p0 + 0x288#64) (by dsimp only [p0]; clear * - hf_le; bv_omega))
      (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, hw0, hl192⟩
    refine reaches_apply_sub (Entails.of_eq (split_ptsTo_192_otr (p0 + 0x588#64) hl192))
      (by dsimp only [p0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have h288_sp : ptsToUninit (p0 + 0x288#64) 480 =
        (ptsToUninit (p0 + 0x288#64) 8 ∗ ptsToUninit (p0 + 0x290#64) 16 ∗ ptsToUninit (p0 + 0x2a0#64) 8 ∗
         ptsToUninit (p0 + 0x2a8#64) 16 ∗ ptsToUninit (p0 + 0x2b8#64) 8 ∗ ptsToUninit (p0 + 0x2c0#64) 32 ∗
         ptsToUninit (p0 + 0x2e0#64) 32 ∗ ptsToUninit (p0 + 0x300#64) 32 ∗ ptsToUninit (p0 + 0x320#64) 32 ∗
         ptsToUninit (p0 + 0x340#64) 16 ∗ ptsToUninit (p0 + 0x350#64) 280) := by
      rw [ptsToUninit_add (m := 8) (n := 472) (by decide), add_off p0 0x288#64 8#64 0x290#64,
        ptsToUninit_add (addr := p0 + 0x290#64) (m := 16) (n := 456) (by decide), add_off p0 0x290#64 16#64 0x2a0#64,
        ptsToUninit_add (addr := p0 + 0x2a0#64) (m := 8) (n := 448) (by decide), add_off p0 0x2a0#64 8#64 0x2a8#64,
        ptsToUninit_add (addr := p0 + 0x2a8#64) (m := 16) (n := 432) (by decide), add_off p0 0x2a8#64 16#64 0x2b8#64,
        ptsToUninit_add (addr := p0 + 0x2b8#64) (m := 8) (n := 424) (by decide), add_off p0 0x2b8#64 8#64 0x2c0#64,
        ptsToUninit_add (addr := p0 + 0x2c0#64) (m := 32) (n := 392) (by decide), add_off p0 0x2c0#64 32#64 0x2e0#64,
        ptsToUninit_add (addr := p0 + 0x2e0#64) (m := 32) (n := 360) (by decide), add_off p0 0x2e0#64 32#64 0x300#64,
        ptsToUninit_add (addr := p0 + 0x300#64) (m := 32) (n := 328) (by decide), add_off p0 0x300#64 32#64 0x320#64,
        ptsToUninit_add (addr := p0 + 0x320#64) (m := 32) (n := 296) (by decide), add_off p0 0x320#64 32#64 0x340#64,
        ptsToUninit_add (addr := p0 + 0x340#64) (m := 16) (n := 280) (by decide), add_off p0 0x340#64 16#64 0x350#64]
    have h648_sp : ptsToUninit (p0 + 0x648#64) 0x538 =
        (ptsToUninit (p0 + 0x648#64) 0x208 ∗ ptsToUninit (p0 + 0x850#64) 16 ∗ ptsToUninit (p0 + 0x860#64) 8 ∗
         ptsToUninit (p0 + 0x868#64) 0xe8 ∗ ptsToUninit (p0 + 0x950#64) 16 ∗ ptsToUninit (p0 + 0x960#64) 8 ∗
         ptsToUninit (p0 + 0x968#64) 0x218) := by
      rw [ptsToUninit_add (m := 0x208) (n := 0x330) (by decide), add_off p0 0x648#64 0x208#64 0x850#64,
        ptsToUninit_add (addr := p0 + 0x850#64) (m := 16) (n := 0x320) (by decide), add_off p0 0x850#64 16#64 0x860#64,
        ptsToUninit_add (addr := p0 + 0x860#64) (m := 8) (n := 0x318) (by decide), add_off p0 0x860#64 8#64 0x868#64,
        ptsToUninit_add (addr := p0 + 0x868#64) (m := 0xe8) (n := 0x230) (by decide), add_off p0 0x868#64 0xe8#64 0x950#64,
        ptsToUninit_add (addr := p0 + 0x950#64) (m := 16) (n := 0x220) (by decide), add_off p0 0x950#64 16#64 0x960#64,
        ptsToUninit_add (addr := p0 + 0x960#64) (m := 8) (n := 0x218) (by decide), add_off p0 0x960#64 8#64 0x968#64]
    refine reaches_apply_sub (Entails.of_eq h288_sp) (by dsimp only [p0]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq h648_sp) (by dsimp only [p0]; sep_frame; exact Entails.rfl) ?_)
    dsimp only [EncryptPollSlots, p0, r22c]
    sym_steps to 0x234; sym_branch hcmn
    · exact False.elim (isVecCapWord_add_one_ne_zero hw0 (beq_iff_eq.mp hcmn))
    · sym_steps to 0x2cc; sym_bind_regs r2cc
      repeat rw [← ptsToU128_pair_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hpack_290 : (ptsToU128 ((rb0.sp - 3040#64) + 0x290#64) .full (word128OfBytesLE bsTail 0) ∗
          ptsToU64 ((rb0.sp - 3040#64) + 0x2a0#64) .full (word64OfBytesLE (bsTail.drop 0x10) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x2a8#64) .full (word128OfBytesLE (bsTail.drop 0x18) 0) ∗
          ptsToU64 ((rb0.sp - 3040#64) + 0x2b8#64) .full (word64OfBytesLE (bsTail.drop 0x28) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x2c0#64) .full (word128OfBytesLE (bsTail.drop 0x30) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x2d0#64) .full (word128OfBytesLE (bsTail.drop 0x40) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x2e0#64) .full (word128OfBytesLE (bsTail.drop 0x50) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x2f0#64) .full (word128OfBytesLE (bsTail.drop 0x60) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x300#64) .full (word128OfBytesLE (bsTail.drop 0x70) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x310#64) .full (word128OfBytesLE (bsTail.drop 0x80) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x320#64) .full (word128OfBytesLE (bsTail.drop 0x90) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x330#64) .full (word128OfBytesLE (bsTail.drop 0xa0) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x340#64) .full (word128OfBytesLE (bsTail.drop 0xb0) 0)) ⊢
          ptsTo ((rb0.sp - 3040#64) + 0x290#64) .full bsTail := by
        have hs1 := (split_ptsTo_192_otr ((rb0.sp - 3040#64) + 0x290#64) hl192).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs1; exact Entails.of_eq hs1
      have hpack_588 : (ptsToU128 ((rb0.sp - 3040#64) + 0x588#64) .full (word128OfBytesLE bsTail 0) ∗
          ptsToU64 ((rb0.sp - 3040#64) + 0x598#64) .full (word64OfBytesLE (bsTail.drop 0x10) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x5a0#64) .full (word128OfBytesLE (bsTail.drop 0x18) 0) ∗
          ptsToU64 ((rb0.sp - 3040#64) + 0x5b0#64) .full (word64OfBytesLE (bsTail.drop 0x28) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x5b8#64) .full (word128OfBytesLE (bsTail.drop 0x30) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x5c8#64) .full (word128OfBytesLE (bsTail.drop 0x40) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x5d8#64) .full (word128OfBytesLE (bsTail.drop 0x50) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x5e8#64) .full (word128OfBytesLE (bsTail.drop 0x60) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x5f8#64) .full (word128OfBytesLE (bsTail.drop 0x70) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x608#64) .full (word128OfBytesLE (bsTail.drop 0x80) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x618#64) .full (word128OfBytesLE (bsTail.drop 0x90) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x628#64) .full (word128OfBytesLE (bsTail.drop 0xa0) 0) ∗
          ptsToU128 ((rb0.sp - 3040#64) + 0x638#64) .full (word128OfBytesLE (bsTail.drop 0xb0) 0)) ⊢
          ptsTo ((rb0.sp - 3040#64) + 0x588#64) .full bsTail := by
        have hs1 := (split_ptsTo_192_otr ((rb0.sp - 3040#64) + 0x588#64) hl192).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs1; exact Entails.of_eq hs1
      refine reaches_apply_sub hpack_290 (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub hpack_588 (by sep_frame; exact Entails.rfl) ?_)
      have hotr_own : (ptsToU64 ((rb0.sp - 3040#64) + 0x288#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x290#64) .full bsTail) ∗
          ((ptsToU64 ((rb0.sp - 3040#64) + 0x288#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x290#64) .full bsTail) -∗
            OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x288#64) .full otr) ⊢
          OutgoingTripleRatchetOwn m.Block ((rb0.sp - 3040#64) + 0x288#64) .full otr :=
        sepImp_mp_swap _ _
      refine reaches_apply_sub hotr_own (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x588#64) 192 hl192 (by sep_frame; exact Entails.rfl)
          (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x850#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
            (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x950#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)))
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 192 (by decide) (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 200 0x208 (by decide) (by rw [add_off _ 0x580#64 200#64 0x648#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x2d0 24 (by decide) (by rw [add_off _ 0x580#64 0x2d0#64 0x850#64]; sep_frame; exact Entails.rfl) ?_))
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x2e8 0xe8 (by decide) (by rw [add_off _ 0x580#64 0x2e8#64 0x868#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x3d0 24 (by decide) (by rw [add_off _ 0x580#64 0x3d0#64 0x950#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x3e8 0x218 (by decide) (by rw [add_off _ 0x580#64 0x3e8#64 0x968#64]; sep_frame; exact Entails.rfl) ?_))
      simp only [Nat.reduceAdd, show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
      exact Reaches.mono_pre (by dsimp only [EncryptPollSlots, ptsToU64]; sep_frame)
        (encrypt_remote_ik_from_2cc (rb0 := rb0) (rb := r2cc) (rem := rem) (pa := pa1) (sa := sa1) (paOrig := paOrig) (saOrig := saOrig)
          (sretPtr := sretPtr) (ptPtr := ptPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
          (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt)
          (sd := sd) (otr := otr) (evTop := evTop) (Frame := Frame)
          hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hloc_ne hid_80 hpt_lt hpqr_le hrName_le hlName_le
          hval_id hch_peers hch_sess hrik_lt hrik_ne hppk_ts (fun serAddrs sm otr' h => (hotr_post_full serAddrs sm otr' h).2)
          (hpan_dom otr hotr) hunack_dom hev_eq'
          (by omega) (by omega) (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by dsimp only [SimdCsEq, r2cc]; exact hsimd_c) hwand)



/-! ## 4. Post-`poll_load_session` Copy/Drop (`+0x0ac..+0x158`) & SNF Helpers -/

private theorem reaches_opt_drop_134 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P Frame : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dropFn : BitVec 64} {rem : Nat} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec)
    (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn) (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' → Reaches onExit (pl.atomAddr encryptAtom.id + 0x144#64) (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x138#64) P post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; refine Reaches.mono_pre hpre ?_
  have hr : rb = { rb with x8 := dropFn } := by cases rb; dsimp only at hx8 ⊢; rw [hx8]
  rw [hr]; sym_branch hdz
  · sym_bind_regs r0
    exact hcont r0 (by dsimp only [r0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · sym_steps; sym_step; sym_bind_regs rC
    refine reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem) (nextPc := pl.atomAddr encryptAtom.id + 0x144#64)
      hdrop (by dsimp only [rC]; exact hsp) rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; exact Entails.rfl)
        (hcont rb' (CalleeSavedPreserved.trans (by dsimp only [rC]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcs))

set_option maxHeartbeats 400000 in
theorem encrypt_after_poll_0ac_to_158 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr sessPtr remotePtr futPtr0 wakerVt w24 w27 w21 w23 w5b0 : BitVec 64} {q5a0 : BitVec 128}
    {bs312 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hne3 : w24 ≠ (-3#64 : BitVec 64)) (hl312 : bs312.length = 312)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x580#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r158 : MachineRegs,
      r158.sp = rb0.sp - 3040#64 → r158.x19 = sretPtr → r158.x21 = w21 → r158.x23 = w23 → r158.x24 = w24 →
      r158.x25 = (rb0.sp - 3040#64) + 0x580#64 → r158.x27 = w27 → r158.x28 = (rb0.sp - 3040#64) + 0x4a0#64 →
      r158.x29 = (rb0.sp - 3040#64) + 0xb80#64 → SimdCsEq rb0 r158 →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x158#64)
        (ctx ∗ regsOwn r158 ∗ StackBelow spF rem ∗ EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗
          ptsToUninit (spF + 0x580#64) 0x178 ∗ ptsTo (spF + 0x6f8#64) .full bs312 ∗
          ptsToU128 (spF + 0x830#64) .full q5a0 ∗ ptsToU64 (spF + 0x840#64) .full w5b0 ∗
          ptsToUninit (spF + 0x848#64) 0x338 ∗ m.Heap pa sa ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x0ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ EncryptPollSlots spF 0#8 futPtr0 (pl.atomAddr loadSessionFutVtAtom.id) wakerVt ∗
        BoxedFuture24AddrOwn m.Block futPtr0 sessPtr remotePtr 1#8 ∗
        ptsToU64 (spF + 0x580#64) .full w24 ∗ ptsToU64 (spF + 0x588#64) .full w27 ∗
        ptsToU64 (spF + 0x590#64) .full w21 ∗ ptsToU64 (spF + 0x598#64) .full w23 ∗
        ptsToU128 (spF + 0x5a0#64) .full q5a0 ∗ ptsToU64 (spF + 0x5b0#64) .full w5b0 ∗
        ptsTo (spF + 0x5b8#64) .full bs312 ∗ ptsToUninit (spF + 0x6f0#64) 0x490 ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven_mc := hpl.no_veneers encryptAtom.id 0x128
  have hven_fr := hpl.no_veneers encryptAtom.id 0x154; have _ := hcode; have _ := hven_mc; have _ := hven_fr; have _ := hrem
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hf_le; bv_omega
  have h6f0_sp : ptsToUninit (spF + 0x6f0#64) 0x490 =
      (ptsToUninit (spF + 0x6f0#64) 8 ∗ ptsToUninit (spF + 0x6f8#64) 312 ∗
       ptsToUninit (spF + 0x830#64) 16 ∗ ptsToUninit (spF + 0x840#64) 8 ∗ ptsToUninit (spF + 0x848#64) 0x338) := by
    rw [ptsToUninit_add (m := 8) (n := 0x488) (by decide), add_off spF 0x6f0#64 8#64 0x6f8#64,
      ptsToUninit_add (addr := spF + 0x6f8#64) (m := 312) (n := 0x350) (by decide), add_off spF 0x6f8#64 312#64 0x830#64,
      ptsToUninit_add (addr := spF + 0x830#64) (m := 16) (n := 0x340) (by decide), add_off spF 0x830#64 16#64 0x840#64,
      ptsToUninit_add (addr := spF + 0x840#64) (m := 8) (n := 0x338) (by decide), add_off spF 0x840#64 8#64 0x848#64]
  refine reaches_apply_sub (Entails.of_eq h6f0_sp) (by sep_frame; exact Entails.rfl) ?_
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x580#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx29 ⊢; rw [hsp, hx19, hx20, hx29]
  rw [hr]; dsimp only [EncryptPollSlots, spF]
  sym_steps to 0x0b4; sym_branch hpend
  · sym_steps to 0x128
    have hmc_pure := memcpy_u8_pure (n := 312) (dst := (rb0.sp - 3040#64) + 0x6f8#64) (src := (rb0.sp - 3040#64) + 0x5b8#64)
      (by decide) (by clear * - hf_le; bv_omega) (by clear * - hf_le; bv_omega)
    have _ := hl312; have _ := hmc_pure.1; have _ := hmc_pure.2.1; have _ := hmc_pure.2.2
    rw [← hl312]
    sym_call (memcpy_in_hrm .full bs312 hpl hctx)
    have hcsMc := ‹CalleeSavedPreserved _ _›
    refine reaches_pers_extract hs.vt_load_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
    sym_steps to 0x138; sym_bind_regs rPreD
    refine reaches_opt_drop_134 (rb := rPreD) (rem := rem) hctx hs.fut_drop_noop_ok
      (by dsimp only [rPreD]; exact hspF_al) rfl
      (by sep_frame; exact Entails.rfl) fun rPostD hcsD => ?_
    rw [show rPreD.sp = rb0.sp - 3040#64 from rfl]
    refine reaches_forget_boxed24 futPtr0 sessPtr remotePtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
    have _ := hfut_ne
    have hd_sp : rPostD.sp = rb0.sp - 3040#64 := hcsD.sp_eq
    have hd_19 : rPostD.x19 = sretPtr := hcsD.x19_eq
    have hd_20 : rPostD.x20 = futPtr0 := hcsD.x20_eq
    have hd_21 : rPostD.x21 = w21 := hcsD.x21_eq
    have hd_22 : rPostD.x22 = pl.atomAddr loadSessionFutVtAtom.id := hcsD.x22_eq
    have hd_23 : rPostD.x23 = w23 := hcsD.x23_eq
    have hd_24 : rPostD.x24 = w24 := hcsD.x24_eq
    have hd_25 : rPostD.x25 = (rb0.sp - 3040#64) + 0x580#64 := hcsD.x25_eq
    have hd_27 : rPostD.x27 = w27 := hcsD.x27_eq
    have hd_28 : rPostD.x28 = (rb0.sp - 3040#64) + 0x4a0#64 := hcsD.x28_eq
    have hd_29 : rPostD.x29 = (rb0.sp - 3040#64) + 0xb80#64 := hcsD.x29_eq
    have hrD : rPostD = { rPostD with
        sp := rb0.sp - 3040#64, x19 := sretPtr, x20 := futPtr0, x21 := w21,
        x22 := pl.atomAddr loadSessionFutVtAtom.id, x23 := w23, x24 := w24, x25 := (rb0.sp - 3040#64) + 0x580#64,
        x27 := w27, x28 := (rb0.sp - 3040#64) + 0x4a0#64, x29 := (rb0.sp - 3040#64) + 0xb80#64 } := by
      cases rPostD; dsimp only at hd_sp hd_19 hd_20 hd_21 hd_22 hd_23 hd_24 hd_25 hd_27 hd_28 hd_29 ⊢
      rw [hd_sp, hd_19, hd_20, hd_21, hd_22, hd_23, hd_24, hd_25, hd_27, hd_28, hd_29]
    rw [hrD]; sym_steps to 0x154
    (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_frame))
    sym_call (dealloc_no_refund_in_hrm_ctx m futPtr0 24 pa sa hpl hs.runtimeCtx hm)
    have hcsFr := ‹CalleeSavedPreserved _ _›; sym_bind_regs r158
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x598#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_pair24 ((rb0.sp - 3040#64) + 0x5a0#64) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5b8#64) 312 hl312 (by sep_frame; exact Entails.rfl) ?_)))))
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 16 8 (by decide) (by rw [add_off _ 0x580#64 16#64 0x590#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 24 8 (by decide) (by rw [add_off _ 0x580#64 24#64 0x598#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 32 24 (by decide) (by rw [add_off _ 0x580#64 32#64 0x5a0#64]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 56 312 (by decide) (by rw [add_off _ 0x580#64 56#64 0x5b8#64]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 368 8 (by decide) (by rw [add_off _ 0x580#64 368#64 0x6f0#64]; sep_frame; exact Entails.rfl) ?_)))))
    simp only [Nat.reduceAdd]
    have hsimd1 : SimdCsEq rb0 r158 := by
      dsimp only [SimdCsEq, r158]
      exact simdCsEq_trans_cs (simdCsEq_trans_cs (simdCsEq_trans_cs hsimd hcsMc ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        hcsD ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hcsFr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact Reaches.mono_pre (by dsimp only [EncryptPollSlots]; sep_frame)
      (hcont r158 rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd1)
  · exact False.elim (neg3_add3_ne_zero_iff hne3 (bne_eq_false_iff_eq.mp hpend))

theorem snf_spe_pack {block : BitVec 64 → Nat → SepProp} {sretPtr wVec0 vtDisp : BitVec 64}
    {rName bsVec16 pad7 : List (BitVec 8)} {rDev : BitVec 8}
    (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hlVec16 : bsVec16.length = 16) (hpad7 : pad7.length = 7) :
    let tail16 := [rDev] ++ pad7 ++ leBytes64 vtDisp
    let bs40 := bsVec16 ++ tail16 ++ leBytes64 15#64
    let WandVec := (ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16) -∗
      RustVecU8Own block (sretPtr + 8#64) .full rName
    bs40.length = 40 ∧
    word64OfBytesLE bs40 0 = word64OfBytesLE bsVec16 0 ∧
    word64OfBytesLE (bs40.drop 8) 0 = word64OfBytesLE (bsVec16.drop 8) 0 ∧
    word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE tail16 0 ∧
    word64OfBytesLE (bs40.drop 32) 0 = 15#64 ∧
    ((ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ WandVec ⊢
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full) := by
  intro tail16 bs40 WandVec
  have hlT16 : tail16.length = 16 := by simp [tail16, hpad7, leBytes64]
  have hl40 : bs40.length = 40 := by simp [bs40, hlVec16, hlT16, leBytes64]
  have hb0 : word64OfBytesLE bs40 0 = word64OfBytesLE bsVec16 0 := by
    rw [show bs40 = bsVec16 ++ (tail16 ++ leBytes64 15#64) by simp [bs40, List.append_assoc],
      word64OfBytesLE_append_prefix (by omega)]
  have hb8 : word64OfBytesLE (bs40.drop 8) 0 = word64OfBytesLE (bsVec16.drop 8) 0 := by
    have hd8 : bs40.drop 8 = bsVec16.drop 8 ++ (tail16 ++ leBytes64 15#64) := by
      rw [show bs40 = bsVec16 ++ (tail16 ++ leBytes64 15#64) by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by omega)]
    rw [hd8, word64OfBytesLE_append_prefix (by simp [hlVec16])]
  have hb16 : word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE tail16 0 := by
    have hd16 : bs40.drop 16 = tail16 ++ leBytes64 15#64 := by
      rw [show bs40 = bsVec16 ++ (tail16 ++ leBytes64 15#64) by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    have hle : leBytes128 (word128OfBytesLE (bs40.drop 16) 0) = leBytes128 (word128OfBytesLE tail16 0) := by
      rw [hd16, Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hlT16, leBytes64]),
        Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hlT16])]
      simp only [List.drop_zero, List.take_append_of_le_length (by omega : 16 ≤ tail16.length)]
    simpa only [Carbon.Pure.word128OfBytesLE_leBytes128] using congrArg (fun x => word128OfBytesLE x 0) hle
  have hb32 : word64OfBytesLE (bs40.drop 32) 0 = 15#64 := by
    have hd32 : bs40.drop 32 = leBytes64 15#64 := by
      rw [show bs40 = (bsVec16 ++ tail16) ++ leBytes64 15#64 by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by simp [hlVec16, hlT16]),
        List.drop_eq_nil_of_le (by simp [hlVec16, hlT16]), List.nil_append]
    rw [hd32, Carbon.Pure.word64OfBytesLE_leBytes64]
  refine ⟨hl40, hb0, hb8, hb16, hb32, ?_⟩
  have hsplit : ptsTo (sretPtr + 16#64) .full bs40 =
      (ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16 ∗ ptsTo ((sretPtr + 8#64) + 24#64) .full (tail16 ++ leBytes64 15#64)) := by
    rw [show bs40 = bsVec16 ++ (tail16 ++ leBytes64 15#64) by simp [bs40, List.append_assoc]]
    have happ := ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := bsVec16) (bs2 := tail16 ++ leBytes64 15#64)
      (by simp [hlVec16, hlT16, leBytes64])
    rw [show BitVec.ofNat 64 bsVec16.length = 16#64 by simp [hlVec16],
      show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega,
      show ((sretPtr + 8#64) + 8#64) + 16#64 = (sretPtr + 8#64) + 24#64 by bv_omega] at happ
    rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]; exact happ
  rw [hsplit]
  refine Entails.trans (by dsimp only [WandVec]; sep_perm :
      _ ⊢ ((ptsToU64 (sretPtr + 8#64) .full wVec0 ∗ ptsTo ((sretPtr + 8#64) + 8#64) .full bsVec16) ∗ WandVec) ∗
          ptsTo ((sretPtr + 8#64) + 24#64) .full (tail16 ++ leBytes64 15#64)) ?_
  exact Entails.trans (sepConj_mono_left _ (sepImp_mp_swap _ _))
    (spe_sessionNotFound_some_own block (sretPtr + 8#64) rName (tail16 ++ leBytes64 15#64) (by bv_omega) (by simp [hlT16, leBytes64]))

theorem merge_snf_tail16 (p : BitVec 64) (rDev : BitVec 8) {pad7 : List (BitVec 8)} (vtDisp : BitVec 64)
    (hpad7 : pad7.length = 7) :
    (ptsToU8 p .full rDev ∗ ptsTo (p + 1#64) .full pad7 ∗ ptsToU64 (p + 8#64) .full vtDisp) ⊢
      ptsToU128 p .full (word128OfBytesLE ([rDev] ++ pad7 ++ leBytes64 vtDisp) 0) := by
  have ha1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [rDev]) (bs2 := pad7) (by simp [hpad7])).symm
  have ha2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [rDev] ++ pad7) (bs2 := leBytes64 vtDisp) (by simp [hpad7, leBytes64])).symm
  rw [show ([rDev] : List (BitVec 8)).length = 1 from rfl] at ha1
  rw [show ([rDev] ++ pad7).length = 8 by simp [hpad7]] at ha2
  have h16 := split_ptsTo_word128 p (bs := [rDev] ++ pad7 ++ leBytes64 vtDisp) (n := 0) (by simp [hpad7, leBytes64])
  rw [show ([rDev] ++ pad7 ++ leBytes64 vtDisp).drop 16 = [] by apply List.eq_nil_of_length_eq_zero; simp [hpad7, leBytes64],
    Carbon.ptsTo_nil, sepConj_emp] at h16
  exact Entails.of_eq (by dsimp only [ptsToU8, ptsToU64]; rw [← sepConj_assoc, ha1, ha2, h16])

theorem enc_stack_init_split (rb0 : MachineRegs) (spF : BitVec 64)
    (hspF : spF = rb0.sp - 3040#64) (_hf_le : 3040 ≤ rb0.sp.toNat) :
    ptsToUninit spF 3040 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x50 ∗
        ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x60#64) 4 ∗ ptsToUninit (spF + 0x64#64) 4 ∗
        ptsToUninit (spF + 0x68#64) 16 ∗ ptsToUninit (spF + 0x78#64) 16 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        ptsToUninit (spF + 0x98#64) 16 ∗ ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0xb8#64) 16 ∗
        ptsToUninit (spF + 0xc8#64) 16 ∗ ptsToUninit (spF + 0xd8#64) 16 ∗ ptsToUninit (spF + 0xe8#64) 16 ∗
        ptsToUninit (spF + 0xf8#64) 4 ∗ ptsToUninit (spF + 0xfc#64) 4 ∗ ptsToUninit (spF + 0x100#64) 16 ∗
        ptsToUninit (spF + 0x110#64) 0x358 ∗ ptsToUninit (spF + 0x468#64) 2 ∗ ptsToUninit (spF + 0x46a#64) 6 ∗
        ptsToUninit (spF + 0x470#64) 8 ∗ ptsToUninit (spF + 0x478#64) 8 ∗ ptsToUninit (spF + 0x480#64) 8 ∗
        ptsToUninit (spF + 0x488#64) 8 ∗ ptsToUninit (spF + 0x490#64) 8 ∗ ptsToUninit (spF + 0x498#64) 8 ∗
        ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x580#64) 368 ∗ ptsToUninit (spF + 0x6f0#64) 0x490 ∗
        ptsToUninit (rb0.sp - 0x60#64) 16 ∗ ptsToUninit ((rb0.sp - 0x60#64) + 0x10#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x60#64) + 0x20#64) 16 ∗ ptsToUninit ((rb0.sp - 0x60#64) + 0x30#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x60#64) + 0x40#64) 16 ∗ ptsToUninit ((rb0.sp - 0x60#64) + 0x50#64) 16) := by
  have heq60 : spF + 0xb80#64 = rb0.sp - 0x60#64 := by subst hspF; bv_omega
  rw [ptsToUninit_add (m := 8) (n := 0xbd8) (by decide),
      ptsToUninit_add (addr := spF + 0x08#64) (m := 0x50) (n := 0xb88) (by decide), add_off spF 0x08#64 0x50#64 0x58#64,
      ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 0xb80) (by decide), add_off spF 0x58#64 8#64 0x60#64,
      ptsToUninit_add (addr := spF + 0x60#64) (m := 4) (n := 0xb7c) (by decide), add_off spF 0x60#64 4#64 0x64#64,
      ptsToUninit_add (addr := spF + 0x64#64) (m := 4) (n := 0xb78) (by decide), add_off spF 0x64#64 4#64 0x68#64,
      ptsToUninit_add (addr := spF + 0x68#64) (m := 16) (n := 0xb68) (by decide), add_off spF 0x68#64 16#64 0x78#64,
      ptsToUninit_add (addr := spF + 0x78#64) (m := 16) (n := 0xb58) (by decide), add_off spF 0x78#64 16#64 0x88#64,
      ptsToUninit_add (addr := spF + 0x88#64) (m := 16) (n := 0xb48) (by decide), add_off spF 0x88#64 16#64 0x98#64,
      ptsToUninit_add (addr := spF + 0x98#64) (m := 16) (n := 0xb38) (by decide), add_off spF 0x98#64 16#64 0xa8#64,
      ptsToUninit_add (addr := spF + 0xa8#64) (m := 16) (n := 0xb28) (by decide), add_off spF 0xa8#64 16#64 0xb8#64,
      ptsToUninit_add (addr := spF + 0xb8#64) (m := 16) (n := 0xb18) (by decide), add_off spF 0xb8#64 16#64 0xc8#64,
      ptsToUninit_add (addr := spF + 0xc8#64) (m := 16) (n := 0xb08) (by decide), add_off spF 0xc8#64 16#64 0xd8#64,
      ptsToUninit_add (addr := spF + 0xd8#64) (m := 16) (n := 0xaf8) (by decide), add_off spF 0xd8#64 16#64 0xe8#64,
      ptsToUninit_add (addr := spF + 0xe8#64) (m := 16) (n := 0xae8) (by decide), add_off spF 0xe8#64 16#64 0xf8#64,
      ptsToUninit_add (addr := spF + 0xf8#64) (m := 4) (n := 0xae4) (by decide), add_off spF 0xf8#64 4#64 0xfc#64,
      ptsToUninit_add (addr := spF + 0xfc#64) (m := 4) (n := 0xae0) (by decide), add_off spF 0xfc#64 4#64 0x100#64,
      ptsToUninit_add (addr := spF + 0x100#64) (m := 16) (n := 0xad0) (by decide), add_off spF 0x100#64 16#64 0x110#64,
      ptsToUninit_add (addr := spF + 0x110#64) (m := 0x358) (n := 0x778) (by decide), add_off spF 0x110#64 0x358#64 0x468#64,
      ptsToUninit_add (addr := spF + 0x468#64) (m := 2) (n := 0x776) (by decide), add_off spF 0x468#64 2#64 0x46a#64,
      ptsToUninit_add (addr := spF + 0x46a#64) (m := 6) (n := 0x770) (by decide), add_off spF 0x46a#64 6#64 0x470#64,
      ptsToUninit_add (addr := spF + 0x470#64) (m := 8) (n := 0x768) (by decide), add_off spF 0x470#64 8#64 0x478#64,
      ptsToUninit_add (addr := spF + 0x478#64) (m := 8) (n := 0x760) (by decide), add_off spF 0x478#64 8#64 0x480#64,
      ptsToUninit_add (addr := spF + 0x480#64) (m := 8) (n := 0x758) (by decide), add_off spF 0x480#64 8#64 0x488#64,
      ptsToUninit_add (addr := spF + 0x488#64) (m := 8) (n := 0x750) (by decide), add_off spF 0x488#64 8#64 0x490#64,
      ptsToUninit_add (addr := spF + 0x490#64) (m := 8) (n := 0x748) (by decide), add_off spF 0x490#64 8#64 0x498#64,
      ptsToUninit_add (addr := spF + 0x498#64) (m := 8) (n := 0x740) (by decide), add_off spF 0x498#64 8#64 0x4a0#64,
      ptsToUninit_add (addr := spF + 0x4a0#64) (m := 216) (n := 0x668) (by decide), add_off spF 0x4a0#64 216#64 0x578#64,
      ptsToUninit_add (addr := spF + 0x578#64) (m := 8) (n := 0x660) (by decide), add_off spF 0x578#64 8#64 0x580#64,
      ptsToUninit_add (addr := spF + 0x580#64) (m := 368) (n := 0x4f0) (by decide), add_off spF 0x580#64 368#64 0x6f0#64,
      ptsToUninit_add (addr := spF + 0x6f0#64) (m := 0x490) (n := 0x60) (by decide), add_off spF 0x6f0#64 0x490#64 0xb80#64,
      heq60,
      ptsToUninit_add (addr := rb0.sp - 0x60#64) (m := 16) (n := 0x50) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x60#64) + 16#64) (m := 16) (n := 0x40) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x60#64) + 16#64) + 16#64) (m := 16) (n := 0x30) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x60#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x20) (by decide),
      ptsToUninit_add (addr := ((((rb0.sp - 0x60#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]


end LibsignalBinary.Proofs.Cli.RatchetEncrypt8b
