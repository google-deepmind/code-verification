/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b
import LibsignalBinary.Proofs.Protocol.CodecsPksm2b
import LibsignalBinary.Proofs.Protocol.CodecsPksm2c

/-!
# `P028` (`PreKeySignalMessage::try_from`) Cleanups & Post-Decode Error Epilogues (`Protocol.CodecsPksm3b`)

Proves the `+0xaac / +0xab0 / +0xac0 / +0xaa4` cleanup ladders, the `+0x8ac` post-decode validation
continuation (`PksmAt8acStack`, `PksmAt8acCont`), and the post-decode error epilogues (`+0x624`,
`+0x67c`, `+0x7a0`, `+0xa1c`, `+0x828`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3b

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  StackBelow emp false_elim regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  ptsToUninit_add ptsToUninit_zero bupd_intro sepConj_assoc emp_sepConj sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro pers_dup pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey SignalProtocolError preKyberVersion currentVersion)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProto kyberOk kyberPayloadOf pksmParse)
open LibsignalBinary.Generated.Protocol (cst16_off560Atom cst16_off570Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx ro_alias_cst16_off560)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (Simd9To15Eq)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom PreKeySignalMessageOptOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (PksmCalleeSavedArea PksmPostLoopRegs
  simd9To15Eq_after_call sub1_cmn3_hi_pos sub1_cmn2_hs_niche sub1_cmn2_hs_zero sub1_cmn2_hs_pos
  reaches_with_roData pksmOptNone_of_copyTag pksmOptNone_of_string24)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (reaches_with_regs)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (add_off_bd pksm_epilogue_at_51c)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3a (OptVecHeapOwn CleanupVecOwn SomeCleanupVecOwn
  OptBoxSliceRegOwn PksmFrameAt84c PksmFrameAtAac PksmCleanupEnv reaches_rw_regs
  reaches_entails_rest reaches_forget_bytes_r reaches_forget_u64_r reaches_merge_uninit_r reaches_cleanup_r
  reaches_someCleanup_r bv64_ne_zero_of_pos simd9To15_of_v9_15 simd9To15_of_simd_eq
  simd9To15_after_call_simd sub1_cmn3_hi_zero_or_niche frame84c_to_496_r
  pksm_dealloc_at_888_to_51c pksm_cleanup_from_6c0 pksm_cleanup_from_84c pksm_cleanup_from_83c)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

attribute [local irreducible] PreKeySignalMessageOptOwn PksmCalleeSavedArea

/-! ## 1. Pure `pksmParse` Lemmas, `+0xaac..+0xac0` Cleanups, & `+0x8ac` Continuation -/

theorem pksmParse_none_of_missing {vb : BitVec 8} {body : List (BitVec 8)} {p : ProtoPreKeySignalMessage}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hmiss : p.baseKey = none ∨ p.identityKey = none ∨ p.message = none ∨ p.signedPreKeyId = none) :
    pksmParse (vb :: body) = none := by
  have hv : ¬ (vb >>> 4 < preKyberVersion ∨ currentVersion < vb >>> 4) := fun h => h.elim hlo hhi
  unfold pksmParse; simp only [hv, ↓reduceIte, hdec]; rcases hmiss with h | h | h | h <;> simp [h]

theorem pksmParse_none_of_deser_err {vb : BitVec 8} {body bk ik msg : List (BitVec 8)}
    {sid : BitVec 32} {p : ProtoPreKeySignalMessage} {err : SignalProtocolError}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg)
    (hsid : p.signedPreKeyId = some sid) (herr : PublicKey.deserialize bk = .error err) :
    pksmParse (vb :: body) = none := by
  have hv : ¬ (vb >>> 4 < preKyberVersion ∨ currentVersion < vb >>> 4) := fun h => h.elim hlo hhi
  unfold pksmParse; simp only [hv, ↓reduceIte, hdec, hbk, hik, hmsg, hsid, herr]; split <;> rfl

theorem pksmParse_none_of_kyber_false {vb : BitVec 8} {body bk ik msg : List (BitVec 8)}
    {sid : BitVec 32} {p : ProtoPreKeySignalMessage}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg)
    (hsid : p.signedPreKeyId = some sid) (hkyb : kyberOk (vb >>> 4) p = false) :
    pksmParse (vb :: body) = none := by
  have hv : ¬ (vb >>> 4 < preKyberVersion ∨ currentVersion < vb >>> 4) := fun h => h.elim hlo hhi
  unfold pksmParse; simp only [hv, ↓reduceIte, hdec, hbk, hik, hmsg, hsid, hkyb, Bool.false_eq_true]

theorem pksm_cleanup_from_ac0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (ptrBk ptrMsg ptrIk : BitVec 64)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hsimd : Simd9To15Eq e.rb0 r)
    (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0xac0#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗
        m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hvad0 := e.hpl.no_veneers pksmTryFromAtom.id 0xad0; have hsp608 := e.sp608_bd; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  have hb50 : (e.spF + 0x50#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x50) (by omega)
  have hb1f8 : (e.spF + 0x1f8#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x1f8) (by omega)
  have hoff1f8 : (e.spF + 0x200#64) - 0x8#64 = e.spF + 0x1f8#64 := by bv_omega
  unfold PksmFrameAtAac; refine reaches_forget_u64_r (e.spF + 0x58#64) ptrMsg (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_r (e.spF + 0x58#64) 8 400 (by decide)
    (by rw [show (e.spF + 0x58#64) + 8#64 = e.spF + 0x60#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  suffices had4 : ∀ r1 : MachineRegs, r1.sp = e.spF → r1.x23 = r.x23 → Simd9To15Eq e.rb0 r1 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0xad4#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow e.spF (e.stackCap - 608) ∗ PksmFrameAt84c e.spF ptrBk ptrIk ∗
          PksmCalleeSavedArea e.spF e.rb0 ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ m.Heap e.pa e.sa ∗ Out) e.retPost by
    refine reaches_someCleanup_r m.Block r.x26 ptrIk (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capIk h1 h63 hcw hnz _ => ?_)
    · sym_branch hb
      · exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by unfold PksmFrameAt84c; sep_perm)
          (had4 r1 (by rw [hr1]; exact hsp_r) (by rw [hr1]) (simd9To15_of_simd_eq hsimd (by rw [hr1])))
      · simp [h0] at hb
    · sym_branch hb
      · rw [hcw, bv64_ne_zero_of_pos h1 h63] at hb; cases hb
      · refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, sp := e.spF } by cases r; dsimp at hx29 hsp_r; subst hx29 hsp_r; rfl) ?_
        sym_steps to 0xad0; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrIk capIk e.pa e.sa e.hpl e.hrt e.hm)
        have hcs : CalleeSavedPreserved _ _ := ‹_›
        exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by unfold PksmFrameAt84c; sep_perm)
          (had4 r1 (by rw [hr1]) (by rw [hr1]) (simd9To15_after_call_simd hsimd hcs rfl (by rw [hr1])))
  intro r1 hsp1 hx23_1 hsimd1
  refine reaches_someCleanup_r m.Block r.x23 ptrBk (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capBk h1 h63 hcw hnz _ => ?_)
  · refine frame84c_to_496_r e.spF ptrBk ptrIk (by sep_frame; exact Entails.rfl) ?_; sym_branch hb
    · exact reaches_with_regs fun rEnd hrEnd => Reaches.mono_pre (by dsimp [PksmCleanupEnv.spF]; sep_perm)
        (pksm_epilogue_at_51c (Out := Out ∗ m.Heap e.pa e.sa) e.rb0 rEnd e.stackCap
          e.hcodecs e.hsp_al e.h608_sp e.h608_cap (by rw [hrEnd]; exact hsp1) (simd9To15_of_simd_eq hsimd1 (by rw [hrEnd])) hOut)
    · simp [hx23_1, h0] at hb
  · sym_branch hb
    · rw [hx23_1, hcw, bv64_ne_zero_of_pos h1 h63] at hb; cases hb
    · unfold PksmFrameAt84c
      refine reaches_rw_regs (show r1 = { r1 with x23 := r.x23, sp := e.spF } by cases r1; dsimp at hx23_1 hsp1; subst hx23_1 hsp1; rfl) ?_
      sym_steps to 0x888; refine frame84c_to_496_r e.spF ptrBk ptrIk (by unfold PksmFrameAt84c; sep_frame; exact Entails.rfl) ?_
      exact reaches_with_regs fun rEnd hrEnd => Reaches.mono_pre (by sep_perm)
        (pksm_dealloc_at_888_to_51c e rEnd ptrBk capBk (by rw [hrEnd])
          (simd9To15_of_simd_eq hsimd1 (by rw [hrEnd])) (by rw [hrEnd]) (by rw [hrEnd]; exact hcw) hnz hOut)

theorem pksm_cleanup_from_ab0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (ptrBk ptrMsg ptrIk : BitVec 64) (capMsg : Nat)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hx22 : r.x22 = BitVec.ofNat 64 capMsg)
    (hnz : ptrMsg ≠ 0#64) (hsimd : Simd9To15Eq e.rb0 r) (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0xab0#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit ptrMsg capMsg ∗ m.Block ptrMsg capMsg ∗
        SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗
        m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hvabc := e.hpl.no_veneers pksmTryFromAtom.id 0xabc; have hsp608 := e.sp608_bd; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  have hb58 : (e.spF + 0x58#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x58) (by omega)
  unfold PksmFrameAtAac
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x22 := BitVec.ofNat 64 capMsg, sp := e.spF } by
    cases r; dsimp at hx29 hx22 hsp_r; subst hx29 hx22 hsp_r; rfl) ?_
  sym_steps to 0xabc; sym_call (dealloc_no_refund_in_runtime_ctx m ptrMsg capMsg e.pa e.sa e.hpl e.hrt e.hm)
  have hcs : CalleeSavedPreserved _ _ := ‹_›; refine reaches_with_regs fun r1 hr1 => ?_
  rw [show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
  exact Reaches.mono_pre (by unfold PksmFrameAtAac; sep_perm)
    (pksm_cleanup_from_ac0 e r1 ptrBk ptrMsg ptrIk (by rw [hr1]) (by rw [hr1]) (simd9To15_after_call_simd hsimd hcs rfl (by rw [hr1])) hOut)

theorem pksm_cleanup_from_aac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (ptrBk ptrMsg ptrIk : BitVec 64)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hsimd : Simd9To15Eq e.rb0 r)
    (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0xaac#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗
        SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  refine reaches_someCleanup_r m.Block r.x22 ptrMsg (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capMsg h1 h63 hcw hnz _ => ?_)
  · sym_branch hb
    · refine reaches_with_regs fun r1 hr1 => ?_
      rw [show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm)
        (pksm_cleanup_from_ac0 e r1 ptrBk ptrMsg ptrIk (by rw [hr1]; exact hsp_r) (by rw [hr1]; exact hx29) (simd9To15_of_simd_eq hsimd (by rw [hr1])) hOut)
    · simp [h0] at hb
  · sym_branch hb
    · rw [hcw, bv64_ne_zero_of_pos h1 h63] at hb; cases hb
    · refine reaches_with_regs fun r1 hr1 => ?_
      rw [show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm)
        (pksm_cleanup_from_ab0 e r1 ptrBk ptrMsg ptrIk capMsg (by rw [hr1]; exact hsp_r)
          (by rw [hr1]; exact hx29) (by rw [hr1]; exact hcw) hnz (simd9To15_of_simd_eq hsimd (by rw [hr1])) hOut)

theorem pksm_dealloc_at_aa4_to_aac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (bufPtr ptrBk ptrMsg ptrIk : BitVec 64) (allocCap : Nat)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hx0 : r.x0 = bufPtr)
    (hx1 : r.x1 = BitVec.ofNat 64 allocCap) (hnz : bufPtr ≠ 0#64) (hsimd : Simd9To15Eq e.rb0 r)
    (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0xaa4#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit bufPtr allocCap ∗ m.Block bufPtr allocCap ∗
        SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗
        SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hvaa8 := e.hpl.no_veneers pksmTryFromAtom.id 0xaa8; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x0 := bufPtr, x1 := BitVec.ofNat 64 allocCap, sp := e.spF } by
    cases r; dsimp at hx29 hx0 hx1 hsp_r; subst hx29 hx0 hx1 hsp_r; rfl) ?_
  sym_steps to 0xaa8; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr allocCap e.pa e.sa e.hpl e.hrt e.hm)
  have hcs : CalleeSavedPreserved _ _ := ‹_›; refine reaches_with_regs fun r1 hr1 => ?_
  rw [show r.x22 = r1.x22 by rw [hr1], show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
  exact Reaches.mono_pre (by sep_perm)
    (pksm_cleanup_from_aac e r1 ptrBk ptrMsg ptrIk (by rw [hr1]) (by rw [hr1]) (simd9To15_after_call_simd hsimd hcs rfl (by rw [hr1])) hOut)

@[expose] def PksmBaseKeySpill (spF : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU32 (spF + 0x0c#64) .full ((bs.getD 7 0#8).zeroExtend 32) ∗
  ptsToU32 (spF + 0x44#64) .full ((bs.getD 8 0#8).zeroExtend 32) ∗
  ptsTo (spF + 0x48#64) .full ((bs.drop 15).take 8) ∗
  ptsTo (spF + 0x60#64) .full ((bs.drop 23).take 8) ∗
  ptsTo (spF + 0x68#64) .full ((bs.drop 31).take 1) ∗
  ptsTo (spF + 0x70#64) .full ((bs.drop 9).take 4) ∗
  ptsTo (spF + 0x74#64) .full ((bs.drop 13).take 2) ∗
  ptsTo (spF + 0x78#64) .full (bs.take 7)

@[expose] def PksmAt8acStack (spF : BitVec 64) (pOut : ProtoPreKeySignalMessage)
    (kpkVal pkVal sid regVal : BitVec 32) (ikLen msgLen : Nat)
    (ptrBk ptrMsg ptrIk : BitVec 64) (baseKey : PublicKey) : SepProp :=
  ptsToUninit spF 12 ∗ ptsToU32 (spF + 0x10#64) .full kpkVal ∗
  ptsToU32 (spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗ ptsToU32 (spF + 0x18#64) .full pkVal ∗
  ptsToU32 (spF + 0x1c#64) .full sid ∗ ptsToU64 (spF + 0x20#64) .full (BitVec.ofNat 64 msgLen) ∗
  ptsToUninit (spF + 0x28#64) 8 ∗ ptsToU32 (spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗
  ptsToU32 (spF + 0x34#64) .full regVal ∗ ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 ikLen) ∗
  ptsToUninit (spF + 0x40#64) 4 ∗ ptsToU64 (spF + 0x50#64) .full ptrBk ∗
  ptsToU64 (spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (spF + 0x69#64) 7 ∗
  ptsToUninit (spF + 0x76#64) 2 ∗ ptsToUninit (spF + 0x7f#64) 1 ∗
  ptsToUninit (spF + 0x80#64) 368 ∗ ptsToU64 (spF + 0x1f8#64) .full ptrIk ∗
  PksmBaseKeySpill spF baseKey.bytes.toList

@[expose] def PksmAt8acCont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (spF sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (vb : BitVec 8) (protoBs : List (BitVec 8))
    (pOut : ProtoPreKeySignalMessage) (subStack smPhys smSlots extraPhys extraSlots : Nat)
    (PostRest : SepProp) (retPost : BitVec 64 → SepProp) : Prop :=
  ∀ (r : MachineRegs) (bkBs ikBs msgBs : List (BitVec 8)) (sid kpkVal pkVal regVal : BitVec 32)
    (capBk ptrBk capIk ptrIk capMsg ptrMsg : BitVec 64) (baseKey : PublicKey) (pa sa : Nat),
    PksmPostLoopRegs rb0 r spF sretPtr slicePtr (vb :: protoBs).length vb →
    r.x22 = capMsg → r.x23 = capBk → r.x24 = spF + 0x128#64 → r.x26 = capIk →
    pOut.baseKey = some bkBs → pOut.identityKey = some ikBs →
    pOut.message = some msgBs → pOut.signedPreKeyId = some sid →
    kyberOk (vb >>> 4) pOut = true → PublicKey.deserialize bkBs = .ok baseKey →
    (∀ k, pOut.kyberPreKeyId = some k → kpkVal = k) →
    (∀ v, pOut.preKeyId = some v → pkVal = v) →
    (∀ v, pOut.registrationId = some v → regVal = v) →
    mallocPhysCost (vb :: protoBs).length + smPhys + extraPhys ≤ pa →
    mallocSlotsCost (vb :: protoBs).length + smSlots + extraSlots ≤ sa →
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x8ac#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF subStack ∗
        PksmAt8acStack spF pOut kpkVal pkVal sid regVal ikBs.length msgBs.length ptrBk ptrMsg ptrIk baseKey ∗
        PksmCalleeSavedArea spF rb0 ∗ ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice (vb :: protoBs) ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ OptVecHeapOwn m.Block capIk ptrIk (some ikBs) ∗
        OptVecHeapOwn m.Block capMsg ptrMsg (some msgBs) ∗
        OptBoxSliceRegOwn m.Block r.x28 r.x25 (kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext) ∗
        m.Heap pa sa ∗ PostRest)
      retPost

/-! ## 2. `sret` Packers & Post-Decode Error Epilogues (`+0x624`, `+0x67c`, `+0x7a0`, `+0xa1c`) -/

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) : Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

theorem reaches_materialize_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat) (hperm : Rest ⊢ ptsToUninit addr len ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post :=
  Reaches.mono_pre
    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _ hperm))
      (show ctx ∗ regsOwn r ∗ (ptsToUninit addr len ∗ F) ⊢ ptsToUninit addr len ∗ (ctx ∗ regsOwn r ∗ F) by sep_perm))
    (Reaches.materialize_uninit addr len fun bs hbs =>
      Reaches.mono_pre (show ptsTo addr .full bs ∗ (ctx ∗ regsOwn r ∗ F) ⊢ ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ F) by sep_perm)
        (hk bs hbs))

theorem reaches_ro_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx ro : SepProp}
    {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc ((ctx ∗ ro) ∗ regsOwn r ∗ Rest) post) :
    Reaches onExit pc ((ctx ∗ regsOwn r ∗ Rest) ∗ ro) post :=
  Reaches.mono_pre (by sep_perm) hk

theorem pack_cst16_560_sret {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    {tail232 : List (BitVec 8)} (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (ht : tail232.length = 232) :
    (ptsTo sretPtr .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice cst16_off560Atom.bytes 0 16) 0)) ∗
      ptsTo (sretPtr + 16#64) .full tail232) ⊢ PreKeySignalMessageOptOwn block sretPtr none := by
  have hcst : Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice cst16_off560Atom.bytes 0 16) 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64) := by decide
  have ht_eq : tail232 = tail232.take 40 ++ tail232.drop 40 := (List.take_append_drop 40 tail232).symm
  rw [hcst, ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  conv => lhs; arg 2; rw [ht_eq]
  rw [ptsTo_append (by simp [ht]), show (tail232.take 40).length = 40 by simp [ht],
      show (sretPtr + 16#64) + 40#64 = sretPtr + 0x38#64 by bv_omega]
  simp only [sepConj_assoc]
  exact pksmOptNone_of_copyTag block sretPtr 2 (tail232.take 40) (tail232.drop 40) hsret (by decide) (by simp [ht]) (by simp [ht])

private theorem pack_cst16_570_sret {block : BitVec 64 → Nat → SepProp} {sretPtr bufPtr : BitVec 64}
    {strBs tail15 tail192 : List (BitVec 8)} (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hstr_pos : 1 ≤ strBs.length) (hstr63 : strBs.length < 2 ^ 63)
    (hnz : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + strBs.length ≤ 2 ^ 64)
    (ht15 : tail15.length = 15) (ht192 : tail192.length = 192) :
    (ptsTo sretPtr .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice cst16_off570Atom.bytes 0 16) 0)) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 strBs.length) ++ leBytes64 bufPtr) ∗
      ptsTo (sretPtr + 0x20#64) .full (leBytes64 (BitVec.ofNat 64 strBs.length)) ∗
      ptsTo (sretPtr + 0x28#64) .full [3#8] ∗ ptsTo (sretPtr + 0x29#64) .full tail15 ∗
      ptsTo (sretPtr + 0x38#64) .full tail192 ∗
      ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ⊢ PreKeySignalMessageOptOwn block sretPtr none := by
  have hcst : Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice cst16_off570Atom.bytes 0 16) 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64) := by decide
  rw [hcst, ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 vecNoneNicheWord).length = 8 from rfl,
      ptsTo_append (addr := sretPtr + 0x10#64) (by dsimp [leBytes64]; omega), show (leBytes64 (BitVec.ofNat 64 strBs.length)).length = 8 from rfl]
  have h28 : (ptsTo (sretPtr + 0x28#64) .full [3#8] ∗ ptsTo (sretPtr + 0x29#64) .full tail15) = ptsTo (sretPtr + 40#64) .full (3#8 :: tail15) := by
    have h := (ptsTo_append (addr := sretPtr + 0x28#64) (dq := .full) (bs1 := [3#8]) (bs2 := tail15) (by simp [ht15])).symm
    rwa [show ([3#8] : List (BitVec 8)).length = 1 from rfl, show (sretPtr + 0x28#64) + 1#64 = sretPtr + 0x29#64 by bv_omega] at h
  have hvec : (ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗ ptsToU64 (sretPtr + 24#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 strBs.length) ∗ ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ⊢
      RustVecU8Own block (sretPtr + 16#64) .full strBs := by
    dsimp only [RustVecU8Own]
    let V : Nat → BitVec 64 → SepProp := fun c p =>
      ⌜(sretPtr + 16#64).toNat + 24 ≤ 2 ^ 64 ∧ strBs.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((sretPtr + 16#64) + 8#64) .full p ∗
      ptsToU64 ((sretPtr + 16#64) + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗
      (if c = 0 then emp else ptsTo p .full strBs ∗ (if (Dfrac.full : Dfrac) = .full then ptsToUninit (p + BitVec.ofNat 64 strBs.length) (c - strBs.length) ∗ block p c else emp))
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (V strBs.length) bufPtr) (sepExists_intro (fun c => sepExists (V c)) strBs.length))
    dsimp only [V]; simp only [show ¬(strBs.length = 0) by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    rw [show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega, show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨add_off_bd (off := 16) (by omega), Nat.le_refl _, hstr63, hnz, hbnd⟩ (by sep_frame)
  refine Entails.trans (show _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
      (ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗ ptsToU64 (sretPtr + 24#64) .full bufPtr ∗
       ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 strBs.length) ∗ ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ∗
      (ptsTo (sretPtr + 0x28#64) .full [3#8] ∗ ptsTo (sretPtr + 0x29#64) .full tail15) ∗ ptsTo (sretPtr + 0x38#64) .full tail192 by
      dsimp only [ptsToU64]; rw [show (sretPtr + 0x10#64) + 8#64 = sretPtr + 24#64 by bv_omega]; sep_perm) ?_
  rw [h28]; sep_rw [hvec]; exact Entails.trans (by sep_perm) (pksmOptNone_of_string24 block sretPtr strBs (3#8 :: tail15) tail192 hsret (by simp [ht15]) ht192)

private theorem simd9To15_call_v9_15 {rb0 r rPre rb_ret r' : MachineRegs}
    (hcs : CalleeSavedPreserved rPre rb_ret) (hs : Simd9To15Eq rb0 r)
    (hpre : rPre.simd.v9 = r.simd.v9 ∧ rPre.simd.v10 = r.simd.v10 ∧ rPre.simd.v11 = r.simd.v11 ∧
      rPre.simd.v12 = r.simd.v12 ∧ rPre.simd.v13 = r.simd.v13 ∧ rPre.simd.v14 = r.simd.v14 ∧ rPre.simd.v15 = r.simd.v15)
    (hpost : r'.simd.v9 = rb_ret.simd.v9 ∧ r'.simd.v10 = rb_ret.simd.v10 ∧ r'.simd.v11 = rb_ret.simd.v11 ∧
      r'.simd.v12 = rb_ret.simd.v12 ∧ r'.simd.v13 = rb_ret.simd.v13 ∧ r'.simd.v14 = rb_ret.simd.v14 ∧ r'.simd.v15 = rb_ret.simd.v15) :
    Simd9To15Eq rb0 r' :=
  simd9To15_of_v9_15 (simd9To15Eq_after_call (simd9To15_of_v9_15 hs hpre) hcs) hpost

theorem pksm_missing_bk_at_624 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrIk : BitVec 64) (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hx19 : r.x19 = sretPtr) (hsimd : Simd9To15Eq e.rb0 r)
    (hPost : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x624#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        ptsToUninit e.spF 496 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit sretPtr 248 ∗ CleanupVecOwn m.Block r.x28 r.x25 ∗ CleanupVecOwn m.Block r.x26 ptrIk ∗
        CleanupVecOwn m.Block r.x22 r.x0 ∗ m.Heap e.pa e.sa ∗ PostRest) e.retPost := by
  have hcode0 : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro560 : ctx ⊢ RODataAtomLoaded cst16_off560Atom pl :=
    Entails.trans (Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)) (ro_alias_cst16_off560 e.hpl)
  have hv64c := e.hpl.no_veneers pksmTryFromAtom.id 0x64c; have hv670 := e.hpl.no_veneers pksmTryFromAtom.id 0x670
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  have hb1f8 : (e.spF + 0x1f8#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x1f8) (by omega)
  have hoff1f8 : (e.spF + 0x200#64) - 0x8#64 = e.spF + 0x1f8#64 := by bv_omega
  have hPost' : (PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody := by rw [sepConj_assoc]; exact hPost
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide)]
  refine reaches_materialize_r (sretPtr + 16#64) 232 (by sep_frame; exact Entails.rfl) fun tail232 ht232 => ?_
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, sp := e.spF } by
    cases r; dsimp at hx29 hx19 hsp_r; subst hx29 hx19 hsp_r; rfl) ?_
  refine reaches_with_roData hcode0 hro560 rfl rfl (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm)) fun hsub hcode' _ => reaches_ro_front ?_
  let e' : PksmCleanupEnv _ m := { e with hcodecs := Entails.trans hsub e.hcodecs, hrt := Entails.trans hsub e.hrt, hm := Entails.trans hsub e.hm }
  let Cont62 (off : BitVec 64) (rK : MachineRegs) (Extra : SepProp) : Prop :=
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + off)
      ((ctx ∗ ptsTo (pl.atomAddr cst16_off560Atom.id) .discarded cst16_off560Atom.bytes) ∗ regsOwn rK ∗
        StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 496 ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        PreKeySignalMessageOptOwn m.Block sretPtr none ∗ CleanupVecOwn m.Block r.x22 r.x0 ∗ m.Heap e.pa e.sa ∗ PostRest ∗ Extra) e.retPost
  suffices h654 : ∀ r1 : MachineRegs, r1.sp = e.spF → r1.x29 = e.spF + 0x200#64 → r1.x26 = r.x26 → r1.x22 = r.x22 → r1.x0 = r.x0 → Simd9To15Eq e.rb0 r1 →
      Cont62 0x654#64 r1 (ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ CleanupVecOwn m.Block r.x26 ptrIk) by
    refine reaches_cleanup_r m.Block r.x28 r.x25 (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capKct h1 h63 hcw hnz _ => ?_)
    · sym_steps to 0x638; sym_branch hb
      · refine reaches_with_regs fun r1 hr1 => ?_
        exact Reaches.mono_pre (by sep_rw [pack_cst16_560_sret (block := m.Block) hsret ht232]; sep_perm)
          (h654 r1 (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_of_v9_15 hsimd (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      · rw [sub1_cmn3_hi_zero_or_niche h0] at hb; cases hb
    · sym_steps to 0x638; sym_branch hb
      · rw [hcw, sub1_cmn3_hi_pos h1 h63] at hb; cases hb
      · sym_steps to 0x64c; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m r.x25 capKct e.pa e.sa e.hpl e'.hrt e'.hm)
        have hcs : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0x654
        refine reaches_with_regs fun r1 hr1 => ?_
        exact Reaches.mono_pre (by sep_rw [pack_cst16_560_sret (block := m.Block) hsret ht232]; sep_perm)
          (h654 r1 (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1])
            (simd9To15_call_v9_15 hcs hsimd ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
  intro r1 hsp1 hx29_1 hx26_1 hx22_1 hx0_1 hsimd1; dsimp only [Cont62]
  refine reaches_rw_regs (show r1 = { r1 with x29 := e.spF + 0x200#64, x26 := r.x26, x22 := r.x22, x0 := r.x0, sp := e.spF } by
    cases r1; dsimp at hx29_1 hx26_1 hx22_1 hx0_1 hsp1; subst hx29_1 hx26_1 hx22_1 hx0_1 hsp1; rfl) ?_
  refine reaches_cleanup_r m.Block r.x26 ptrIk (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capIk h1 h63 hcw hnz _ => ?_)
  · refine reaches_forget_u64_r (e.spF + 0x1f8#64) ptrIk (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x65c; sym_branch hb
    · refine reaches_with_regs fun r2 hr2 => ?_; rw [show r.x22 = r2.x22 by rw [hr2], show r.x0 = r2.x0 by rw [hr2]]
      exact Reaches.mono_pre (by sep_perm) (pksm_cleanup_from_6c0 (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) e' r2 (by rw [hr2]; rfl) (simd9To15_of_simd_eq hsimd1 (by rw [hr2])) hPost')
    · rw [sub1_cmn3_hi_zero_or_niche h0] at hb; cases hb
  · sym_steps to 0x65c; sym_branch hb
    · rw [hcw, sub1_cmn3_hi_pos h1 h63] at hb; cases hb
    · sym_steps to 0x670; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrIk capIk e.pa e.sa e.hpl e'.hrt e'.hm)
      have hcs : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0x6c0
      refine reaches_forget_u64_r (e.spF + 0x1f8#64) ptrIk (by sep_frame; exact Entails.rfl) ?_
      refine reaches_with_regs fun r2 hr2 => ?_; rw [show r.x22 = r2.x22 by rw [hr2], show r.x0 = r2.x0 by rw [hr2]]
      exact Reaches.mono_pre (by sep_perm) (pksm_cleanup_from_6c0 (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) e' r2 (by rw [hr2]; rfl) (simd9To15_after_call_simd hsimd1 hcs rfl (by rw [hr2])) hPost')

theorem pksm_missing_ik_at_67c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk : BitVec 64)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hsp_r : r.sp = e.spF) (hx19 : r.x19 = sretPtr) (hsimd : Simd9To15Eq e.rb0 r)
    (hPost : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x67c#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit sretPtr 248 ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗
        CleanupVecOwn m.Block r.x28 r.x25 ∗ CleanupVecOwn m.Block r.x22 ptrMsg ∗ m.Heap e.pa e.sa ∗ PostRest) e.retPost := by
  have hcode0 : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro560 : ctx ⊢ RODataAtomLoaded cst16_off560Atom pl :=
    Entails.trans (Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)) (ro_alias_cst16_off560 e.hpl)
  have hv698 := e.hpl.no_veneers pksmTryFromAtom.id 0x698; have hv6b8 := e.hpl.no_veneers pksmTryFromAtom.id 0x6b8
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  have hb50 : (e.spF + 0x50#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x50) (by omega)
  have hb58 : (e.spF + 0x58#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x58) (by omega)
  have hPost' : (PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody := by rw [sepConj_assoc]; exact hPost
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide)]
  refine reaches_materialize_r (sretPtr + 16#64) 232 (by sep_frame; exact Entails.rfl) fun tail232 ht232 => ?_
  refine reaches_rw_regs (show r = { r with x19 := sretPtr, sp := e.spF } by cases r; dsimp at hx19 hsp_r; subst hx19 hsp_r; rfl) ?_
  refine reaches_with_roData hcode0 hro560 rfl rfl (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm)) fun hsub hcode' _ => reaches_ro_front ?_
  let e' : PksmCleanupEnv _ m := { e with hcodecs := Entails.trans hsub e.hcodecs, hrt := Entails.trans hsub e.hrt, hm := Entails.trans hsub e.hm }
  unfold PksmFrameAtAac
  let Cont67 (off : BitVec 64) (rK : MachineRegs) : Prop :=
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + off)
      ((ctx ∗ ptsTo (pl.atomAddr cst16_off560Atom.id) .discarded cst16_off560Atom.bytes) ∗ regsOwn rK ∗
        StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 80 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗
        ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗ ptsToUninit (e.spF + 0x60#64) 400 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗
        PksmCalleeSavedArea e.spF e.rb0 ∗ PreKeySignalMessageOptOwn m.Block sretPtr none ∗
        CleanupVecOwn m.Block r.x28 r.x25 ∗ CleanupVecOwn m.Block r.x22 ptrMsg ∗ m.Heap e.pa e.sa ∗ PostRest) e.retPost
  suffices h69c : ∀ r1 : MachineRegs, r1.sp = e.spF → r1.x28 = r.x28 → r1.x25 = r.x25 → r1.x22 = r.x22 → Simd9To15Eq e.rb0 r1 → Cont67 0x69c#64 r1 by
    refine reaches_someCleanup_r m.Block r.x23 ptrBk (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capBk h1 h63 hcw hnz _ => ?_)
    · sym_steps to 0x688; sym_branch hb
      · refine reaches_with_regs fun r1 hr1 => ?_
        exact Reaches.mono_pre (by sep_rw [pack_cst16_560_sret (block := m.Block) hsret ht232]; sep_perm)
          (h69c r1 (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_of_v9_15 hsimd (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      · simp [h0] at hb
    · sym_steps to 0x688; sym_branch hb
      · rw [hcw, bv64_ne_zero_of_pos h1 h63] at hb; cases hb
      · sym_steps to 0x698; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrBk capBk e.pa e.sa e.hpl e'.hrt e'.hm)
        have hcs : CalleeSavedPreserved _ _ := ‹_›
        refine Reaches.mono_pre (by rw [← sepConj_assoc]; exact Entails.rfl) ?_
        refine reaches_with_regs fun r1 hr1 => ?_
        exact Reaches.mono_pre (by sep_rw [pack_cst16_560_sret (block := m.Block) hsret ht232]; sep_perm)
          (h69c r1 (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1])
            (simd9To15_call_v9_15 hcs hsimd ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
  intro r1 hsp1 hx28_1 hx25_1 hx22_1 hsimd1; dsimp only [Cont67]
  refine reaches_rw_regs (show r1 = { r1 with x28 := r.x28, x25 := r.x25, x22 := r.x22, sp := e.spF } by
    cases r1; dsimp at hx28_1 hx25_1 hx22_1 hsp1; subst hx28_1 hx25_1 hx22_1 hsp1; rfl) ?_
  refine reaches_cleanup_r m.Block r.x28 r.x25 (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capKct h1 h63 hcw hnz _ => ?_)
  · sym_steps to 0x6a8; sym_branch hb
    · refine reaches_forget_u64_r (e.spF + 0x58#64) ptrMsg (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_r (e.spF + 0x58#64) 8 400 (by decide) (by rw [show (e.spF + 0x58#64) + 8#64 = e.spF + 0x60#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine frame84c_to_496_r e.spF ptrBk ptrIk (by unfold PksmFrameAt84c; sep_frame; exact Entails.rfl) ?_
      refine reaches_with_regs fun r2 hr2 => ?_; rw [show r.x22 = r2.x22 by rw [hr2], show ptrMsg = r2.x0 by rw [hr2]]
      exact Reaches.mono_pre (by sep_perm)
        (pksm_cleanup_from_6c0 (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) e' r2 (by rw [hr2]; rfl) (simd9To15_of_simd_eq hsimd1 (by rw [hr2])) hPost')
    · rw [sub1_cmn3_hi_zero_or_niche h0] at hb; cases hb
  · sym_steps to 0x6a8; sym_branch hb
    · rw [hcw, sub1_cmn3_hi_pos h1 h63] at hb; cases hb
    · sym_steps to 0x6b8; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m r.x25 capKct e.pa e.sa e.hpl e'.hrt e'.hm)
      have hcs : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0x6c0
      refine reaches_forget_u64_r (e.spF + 0x58#64) ptrMsg (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_r (e.spF + 0x58#64) 8 400 (by decide) (by rw [show (e.spF + 0x58#64) + 8#64 = e.spF + 0x60#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine frame84c_to_496_r e.spF ptrBk ptrIk (by unfold PksmFrameAt84c; sep_frame; exact Entails.rfl) ?_
      refine reaches_with_regs fun r2 hr2 => ?_; rw [show r.x22 = r2.x22 by rw [hr2], show ptrMsg = r2.x0 by rw [hr2]]
      exact Reaches.mono_pre (by sep_perm)
        (pksm_cleanup_from_6c0 (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) e' r2 (by rw [hr2]; rfl) (simd9To15_after_call_simd hsimd1 hcs rfl (by rw [hr2])) hPost')

set_option maxHeartbeats 300000 in
theorem pksm_err_68_at_7a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk : BitVec 64)
    (paIn saIn : Nat) (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hmalloc_stk : m.mallocStackNeed ≤ e.stackCap - 608)
    (hpa : mallocPhysCost 68 + e.pa ≤ paIn) (hsa : mallocSlotsCost 68 + e.sa ≤ saIn)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hx19 : r.x19 = sretPtr)
    (hsimd : Simd9To15Eq e.rb0 r)
    (hPost : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x7a0#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit sretPtr 248 ∗ CleanupVecOwn m.Block r.x28 r.x25 ∗
        SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗
        SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ m.Heap paIn saIn ∗ PostRest) e.retPost := by
  have hcode0 : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro573 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom pl :=
    Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro570 : ctx ⊢ RODataAtomLoaded cst16_off570Atom pl :=
    Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv7a0 := e.hpl.no_veneers pksmTryFromAtom.id 0x7a0; have hv7ac := e.hpl.no_veneers pksmTryFromAtom.id 0x7ac
  have hspF_al := e.spF_al
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, sp := e.spF } by
    cases r; dsimp at hx29 hx19 hsp_r; subst hx29 hx19 hsp_r; rfl) ?_
  sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) e.hpl.runtime e.hrt)
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0x7ac
  have hpure_al : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 68#64)).toNat ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 68#64)).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 68#64)).toNat ∧
      mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 68#64)).toNat ≤ paIn ∧
      mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 68#64)).toNat ≤ saIn :=
    ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 68 ≤ paIn; omega, by change mallocSlotsCost 68 ≤ saIn; omega⟩
  sym_call (rust_alloc_in_runtime_ctx m paIn saIn e.hpl.runtime e.hrt e.hm)
  have hcs2 : CalleeSavedPreserved _ _ := ‹_›; sym_branch hoom
  · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 68#64)).toNat = 68 from rfl]
    have hPost' : (PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody := by rw [sepConj_assoc]; exact hPost
    apply Reaches.assert_pure (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
        rb_ret.x0.toNat + 68 ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + 68 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨hbufNe, _, _, hbufBnd⟩
    have hheap_sub : m.Heap (paIn - mallocPhysCost 68) (saIn - mallocSlotsCost 68) ⊢ m.Heap e.pa e.sa :=
      m.Heap_mono (by omega) (by omega)
    refine reaches_entails_rest (by sep_rw [hheap_sub]; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := rb_ret.x0) (m := 32) (n := 36) (by decide),
        ptsToUninit_add (addr := rb_ret.x0 + 32#64) (m := 32) (n := 4) (by decide),
        show (rb_ret.x0 + 32#64) + 32#64 = rb_ret.x0 + 64#64 by bv_omega,
        ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 216) (by decide),
        ptsToUninit_add (addr := (sretPtr + 16#64) + 16#64) (m := 8) (n := 208) (by decide),
        ptsToUninit_add (addr := ((sretPtr + 16#64) + 16#64) + 8#64) (m := 1) (n := 207) (by decide),
        ptsToUninit_add (addr := (((sretPtr + 16#64) + 16#64) + 8#64) + 1#64) (m := 15) (n := 192) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_materialize_r (sretPtr + 0x29#64) 15 (by sep_frame; exact Entails.rfl) fun tail15 ht15 => ?_
    refine reaches_materialize_r (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun tail192 ht192 => ?_
    have hsimd1 : Simd9To15Eq e.rb0 _ := simd9To15_after_call_simd hsimd hcs1 rfl rfl
    have hsimdA : Simd9To15Eq e.rb0 rb_ret := simd9To15_call_v9_15 hcs2 hsimd1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine reaches_with_roData hcode0 hro573 rfl rfl (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm)) fun hsub1 hcode1 _ => reaches_ro_front ?_
    refine reaches_with_roData hcode1 (Entails.trans hsub1 hro570) rfl rfl
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup (ctx ∗ _)))) (by sep_perm)) fun hsub2 hcode2 _ => reaches_ro_front ?_
    have hsub : _ ⊢ ctx := Entails.trans hsub2 hsub1
    let e' : PksmCleanupEnv _ m := { e with hcodecs := Entails.trans hsub e.hcodecs, hrt := Entails.trans hsub e.hrt, hm := Entails.trans hsub e.hm }
    let raw573 := lanon_c518ed943afc4d1f65a73b0e5cb56628_573Atom.bytes
    let c0 := Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice raw573 0 32) 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice raw573 0 32) 16)
    let c1 := Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice raw573 32 32) 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice raw573 32 32) 16)
    let c2 := Arm64.leBytes32 (BitVec.truncate 32 (((BitVec.zeroExtend 64 25971#16) &&& 0xffffffff0000ffff#64) ||| (BitVec.zeroExtend 64 29806#16 <<< 16)))
    have hjoin : (ptsTo rb_ret.x0 .full c0 ∗ ptsTo (rb_ret.x0 + 32#64) .full c1 ∗ ptsTo (rb_ret.x0 + 64#64) .full c2) =
        ptsTo rb_ret.x0 .full (c0 ++ c1 ++ c2) := by
      have l0 : c0.length = 32 := rfl
      have l01 : (c0 ++ c1).length = 64 := rfl
      have a1' := (ptsTo_append (addr := rb_ret.x0) (dq := .full) (bs1 := c0) (bs2 := c1) (by rw [l0, show c1.length = 32 from rfl]; omega)).symm
      rw [l0] at a1'
      have a2 := (ptsTo_append (addr := rb_ret.x0) (dq := .full) (bs1 := c0 ++ c1) (bs2 := c2) (by rw [l01, show c2.length = 4 from rfl]; omega)).symm
      rw [l01] at a2; rw [← sepConj_assoc, a1', a2]
    have hlen68 : (c0 ++ c1 ++ c2).length = 68 := rfl
    sym_steps to 0x800
    have hp570 := pack_cst16_570_sret (block := m.Block) (sretPtr := sretPtr) (bufPtr := rb_ret.x0)
      (strBs := c0 ++ c1 ++ c2) (tail15 := tail15) (tail192 := tail192) hsret
      (by rw [hlen68]; decide) (by rw [hlen68]; decide) hbufNe (by rw [hlen68]; exact hbufBnd) ht15 ht192
    rw [hlen68] at hp570
    refine reaches_entails_rest (by sep_rw [Entails.of_eq hjoin]; sep_rw [hp570]; exact Entails.rfl) ?_
    refine reaches_cleanup_r m.Block r.x28 r.x25 (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capKct h1 h63 hcw hnz _ => ?_)
    · sym_branch hb
      · refine reaches_with_regs fun rEnd hrEnd => ?_
        rw [show r.x22 = rEnd.x22 by rw [hrEnd], show r.x26 = rEnd.x26 by rw [hrEnd], show r.x23 = rEnd.x23 by rw [hrEnd]]
        exact Reaches.mono_pre (by sep_perm)
          (pksm_cleanup_from_aac (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) e' rEnd ptrBk ptrMsg ptrIk (by rw [hrEnd]; rfl) (by rw [hrEnd]; rfl)
            (simd9To15_of_v9_15 hsimdA (by rw [hrEnd]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hPost')
      · exfalso; rcases h0 with h0 | h0 <;> (rw [h0] at hb; revert hb; decide)
    · sym_branch hb
      · exfalso; rw [hcw] at hb
        have hlt : ¬ (18446744073709551614 ≤ (BitVec.ofNat 64 capKct - 1#64).toNat) := by bv_omega
        exact hlt (of_decide_eq_true hb)
      · sym_steps to 0xaa4; refine reaches_with_regs fun rEnd hrEnd => ?_
        rw [show r.x22 = rEnd.x22 by rw [hrEnd], show r.x26 = rEnd.x26 by rw [hrEnd], show r.x23 = rEnd.x23 by rw [hrEnd]]
        exact Reaches.mono_pre (by sep_perm)
          (pksm_dealloc_at_aa4_to_aac (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) e' rEnd r.x25 ptrBk ptrMsg ptrIk capKct
            (by rw [hrEnd]; rfl) (by rw [hrEnd]; rfl) (by rw [hrEnd]) (by rw [hrEnd]; exact hcw) hnz
            (simd9To15_of_v9_15 hsimdA (by rw [hrEnd]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hPost')

set_option maxHeartbeats 300000 in
theorem pksm_err_54_at_a1c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk : BitVec 64)
    (paIn saIn : Nat) (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hmalloc_stk : m.mallocStackNeed ≤ e.stackCap - 608)
    (hpa : mallocPhysCost 54 + e.pa ≤ paIn) (hsa : mallocSlotsCost 54 + e.sa ≤ saIn)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hx19 : r.x19 = sretPtr)
    (hsimd : Simd9To15Eq e.rb0 r)
    (hPost : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0xa1c#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit sretPtr 248 ∗ SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗
        SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗
        m.Heap paIn saIn ∗ PostRest) e.retPost := by
  have hcode0 : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro572 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom pl :=
    Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro570 : ctx ⊢ RODataAtomLoaded cst16_off570Atom pl :=
    Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hva1c := e.hpl.no_veneers pksmTryFromAtom.id 0xa1c; have hva28 := e.hpl.no_veneers pksmTryFromAtom.id 0xa28
  have hspF_al := e.spF_al
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, sp := e.spF } by
    cases r; dsimp at hx29 hx19 hsp_r; subst hx29 hx19 hsp_r; rfl) ?_
  sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) e.hpl.runtime e.hrt)
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0xa28
  have hpure_al : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 54#64)).toNat ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 54#64)).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 54#64)).toNat ∧
      mallocPhysCost (BitVec.zeroExtend 64 (BitVec.truncate 32 54#64)).toNat ≤ paIn ∧
      mallocSlotsCost (BitVec.zeroExtend 64 (BitVec.truncate 32 54#64)).toNat ≤ saIn :=
    ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 54 ≤ paIn; omega, by change mallocSlotsCost 54 ≤ saIn; omega⟩
  sym_call (rust_alloc_in_runtime_ctx m paIn saIn e.hpl.runtime e.hrt e.hm)
  have hcs2 : CalleeSavedPreserved _ _ := ‹_›; sym_branch hoom
  · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 54#64)).toNat = 54 from rfl]
    have hPost' : (PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody := by rw [sepConj_assoc]; exact hPost
    apply Reaches.assert_pure (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
        rb_ret.x0.toNat + 54 ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + 54 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨hbufNe, _, _, hbufBnd⟩
    have hheap_sub : m.Heap (paIn - mallocPhysCost 54) (saIn - mallocSlotsCost 54) ⊢ m.Heap e.pa e.sa :=
      m.Heap_mono (by omega) (by omega)
    refine reaches_entails_rest (by sep_rw [hheap_sub]; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := rb_ret.x0) (m := 32) (n := 22) (by decide),
        ptsToUninit_add (addr := rb_ret.x0 + 32#64) (m := 16) (n := 6) (by decide),
        show (rb_ret.x0 + 32#64) + 16#64 = rb_ret.x0 + 48#64 by bv_omega,
        ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 216) (by decide),
        ptsToUninit_add (addr := (sretPtr + 16#64) + 16#64) (m := 8) (n := 208) (by decide),
        ptsToUninit_add (addr := ((sretPtr + 16#64) + 16#64) + 8#64) (m := 1) (n := 207) (by decide),
        ptsToUninit_add (addr := (((sretPtr + 16#64) + 16#64) + 8#64) + 1#64) (m := 15) (n := 192) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_materialize_r (sretPtr + 0x29#64) 15 (by sep_frame; exact Entails.rfl) fun tail15 ht15 => ?_
    refine reaches_materialize_r (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun tail192 ht192 => ?_
    have hsimd1 : Simd9To15Eq e.rb0 _ := simd9To15_after_call_simd hsimd hcs1 rfl rfl
    have hsimdA : Simd9To15Eq e.rb0 rb_ret := simd9To15_call_v9_15 hcs2 hsimd1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine reaches_with_roData hcode0 hro572 rfl rfl (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm)) fun hsub1 hcode1 _ => reaches_ro_front ?_
    refine reaches_with_roData hcode1 (Entails.trans hsub1 hro570) rfl rfl
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup (ctx ∗ _)))) (by sep_perm)) fun hsub2 hcode2 _ => reaches_ro_front ?_
    have hsub : _ ⊢ ctx := Entails.trans hsub2 hsub1
    let e' : PksmCleanupEnv _ m := { e with hcodecs := Entails.trans hsub e.hcodecs, hrt := Entails.trans hsub e.hrt, hm := Entails.trans hsub e.hm }
    let raw572 := lanon_c518ed943afc4d1f65a73b0e5cb56628_572Atom.bytes
    let d0 := Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice raw572 0 32) 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice raw572 0 32) 16)
    let b16_572 := Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice raw572 32 16) 0)
    let d2 := Arm64.leBytes64 (Arm64.word64OfBytesLE (Carbon.Pure.readSlice raw572 46 8) 0)
    sym_steps to 0xa54
    have hsplit16 : ptsTo (rb_ret.x0 + 32#64) .full b16_572 =
        (ptsTo (rb_ret.x0 + 32#64) .full (b16_572.take 14) ∗ ptsTo (rb_ret.x0 + 46#64) .full (b16_572.drop 14)) := by
      have lt14 : (b16_572.take 14).length = 14 := rfl
      have ld14 : (b16_572.drop 14).length = 2 := rfl
      conv => lhs; rw [← List.take_append_drop 14 b16_572]
      rw [ptsTo_append (by rw [lt14, ld14]; omega), lt14, show (rb_ret.x0 + 32#64) + 14#64 = rb_ret.x0 + 46#64 by bv_omega]
    refine reaches_entails_rest (by sep_rw [Entails.of_eq hsplit16]; exact Entails.rfl) ?_
    refine reaches_forget_bytes_r (rb_ret.x0 + 46#64) (b16_572.drop 14) 2 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_r (rb_ret.x0 + 46#64) 2 6 (by decide)
      (by rw [show (rb_ret.x0 + 46#64) + 2#64 = rb_ret.x0 + 48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0xaac
    refine reaches_with_regs fun rEnd hrEnd => ?_
    have hjoin : (ptsTo rb_ret.x0 .full d0 ∗ ptsTo (rb_ret.x0 + 32#64) .full (b16_572.take 14) ∗ ptsTo (rb_ret.x0 + 46#64) .full d2) =
        ptsTo rb_ret.x0 .full (d0 ++ b16_572.take 14 ++ d2) := by
      have l0 : d0.length = 32 := rfl
      have l1 : (b16_572.take 14).length = 14 := rfl
      have l01 : (d0 ++ b16_572.take 14).length = 46 := rfl
      have a1 := (ptsTo_append (addr := rb_ret.x0) (dq := .full) (bs1 := d0) (bs2 := b16_572.take 14) (by rw [l0, l1]; omega)).symm
      rw [l0] at a1
      have a2 := (ptsTo_append (addr := rb_ret.x0) (dq := .full) (bs1 := d0 ++ b16_572.take 14) (bs2 := d2) (by rw [l01, show d2.length = 8 from rfl]; omega)).symm
      rw [l01] at a2; rw [← sepConj_assoc, a1, a2]
    have hlen54 : (d0 ++ b16_572.take 14 ++ d2).length = 54 := rfl
    rw [show r.x22 = rEnd.x22 by rw [hrEnd], show r.x26 = rEnd.x26 by rw [hrEnd], show r.x23 = rEnd.x23 by rw [hrEnd]]
    refine Reaches.mono_pre ?_ (pksm_cleanup_from_aac (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) e' rEnd ptrBk ptrMsg ptrIk (by rw [hrEnd]; rfl) (by rw [hrEnd]; rfl)
      (simd9To15_of_v9_15 hsimdA (by rw [hrEnd]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hPost')
    sep_rw [Entails.of_eq hjoin]
    have hp570 := pack_cst16_570_sret (block := m.Block) (sretPtr := sretPtr) (bufPtr := rb_ret.x0)
      (strBs := d0 ++ b16_572.take 14 ++ d2) (tail15 := tail15) (tail192 := tail192) hsret
      (by rw [hlen54]; decide) (by rw [hlen54]; decide) hbufNe (by rw [hlen54]; exact hbufBnd) ht15 ht192
    rw [hlen54] at hp570; sep_rw [hp570]; sep_perm

theorem pksm_finish_deser_err_at_828 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk : BitVec 64) (tag : Nat)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hx19 : r.x19 = sretPtr)
    (hx0 : r.x0 = ptrMsg) (hx9 : r.x9 = speTagBaseWord + BitVec.ofNat 64 tag) (hsimd : Simd9To15Eq e.rb0 r)
    (hPost : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x828#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAt84c e.spF ptrBk ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit sretPtr 248 ∗ SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗
        SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗
        CleanupVecOwn m.Block r.x28 r.x25 ∗ m.Heap e.pa e.sa ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hPost' : (PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) ∗ m.Heap e.pa e.sa ⊢ e.PostBody := by rw [sepConj_assoc]; exact hPost
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 240) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 224) (by decide),
      ptsToUninit_add (addr := (sretPtr + 8#64) + 16#64) (m := 32) (n := 192) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_materialize_r (sretPtr + 24#64) 32 (by sep_frame; exact Entails.rfl) fun tail32 ht32 => ?_
  refine reaches_materialize_r (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun tail192 ht192 => ?_
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, x0 := ptrMsg, x9 := speTagBaseWord + BitVec.ofNat 64 tag, sp := e.spF } by
    cases r; dsimp at hx29 hx19 hx0 hx9 hsp_r; subst hx29 hx19 hx0 hx9 hsp_r; rfl) ?_
  sym_steps to 0x83c; refine reaches_with_regs fun r1 hr1 => ?_
  have hp8 : ∀ w : BitVec 64, (ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w) ∗
      ptsTo (sretPtr + 24#64) .full tail32) =
      (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w ++ tail32)) := fun w => by
    rw [ptsTo_append (addr := sretPtr + 8#64) (by dsimp [leBytes64]; omega), show (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)).length = 8 from rfl,
        show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega, sepConj_assoc]
    have hm := (ptsTo_append (addr := sretPtr + 16#64) (dq := .full) (bs1 := leBytes64 w) (bs2 := tail32) (by simp [leBytes64, ht32])).symm
    rw [show (leBytes64 w).length = 8 from rfl, show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega] at hm
    rw [hm]; rfl
  rw [show r.x22 = r1.x22 by rw [hr1], show ptrMsg = r1.x0 by rw [hr1], show r.x26 = r1.x26 by rw [hr1],
      show r.x23 = r1.x23 by rw [hr1], show r.x28 = r1.x28 by rw [hr1], show r.x25 = r1.x25 by rw [hr1]]
  refine Reaches.mono_pre ?_ (pksm_cleanup_from_83c (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ PostRest) e r1 ptrBk ptrIk (by rw [hr1]) (by rw [hr1])
    (simd9To15_of_simd_eq hsimd (by rw [hr1])) hPost')
  sep_rw [Entails.of_eq (hp8 (r.x8 ||| (r.x10 &&& 255#64)))]
  have hnone : ptsTo sretPtr .full (leBytes64 (-1#64)) = ptsToU64 sretPtr .full vecNoneNicheWord := rfl
  sep_rw [Entails.of_eq hnone]
  sep_rw [pksmOptNone_of_copyTag m.Block sretPtr tag (leBytes64 (r.x8 ||| (r.x10 &&& 255#64)) ++ tail32) tail192
    hsret hcopy (by rw [List.length_append, show (leBytes64 (r.x8 ||| (r.x10 &&& 255#64))).length = 8 from rfl, ht32]) ht192]
  sep_perm

end LibsignalBinary.Proofs.Protocol.CodecsPksm3b
