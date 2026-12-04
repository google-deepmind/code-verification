/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` `Some` Exits & Init (`PolyDecodedMsgExit`)

Proves the `Some(out)` / `Some([])` drop-entry blocks (`0x608`, `0x640`), the shared scan frame
and `None` exit adapter (`scan_ret_none_from_120`), and the `[Option<Poly>; 16]` + `out`
initialization (`0x160 .. 0x204`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgExit

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  Reaches_ptsToUninit_va_bound sepConj_assoc sepConj_emp emp_sepConj sepConj_mono
  sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro bupd_mono bupd_sepConj
  bupd_frame_l bupd_frame_r ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocSpec_frameX16 unifiedRdlDeallocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (Poly PolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn
  SortedSetSliceOwn)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (bupd_rest lsl1_cap_toNat)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (SpqrPolyDecodedMsgPlacement SpqrDecodedMsgDeps
  SortedSetSliceWithPtrs sortedSetSliceWithPtrs_to_own PtRefSliceOwn OptPolyOwn OptPolySliceOwn
  optPolySliceOwn_to_ready_gen OptPolySliceReady d8To15 d8To15_of_cs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (out_q0_split u64_pair_eq bv_add_ofNat_add
  ptRefSliceOwn_to_uninit SavedRegs720 AbiPostGoal reaches_frame_regs epilogue_ret_none_from_120
  unpack_optPolySlotReady merge_opt_slot_cap0 merge_opt_slot_capPos DropFrameTail
  drop_opt_poly_from_658)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocSpec_frameX16 unifiedRdlDeallocSpec_frameX30

/-! ## 1. `Some(out)` and `Some([])` Drop-Entry Blocks (`0x608`, `0x640`) -/

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} (h : P ⊢ ⌜False⌝) : Reaches onExit pc P Q :=
  Reaches.assert_pure h False.elim

private theorem reclaim_out_tail_78 (spF w0 w1 w2 : BitVec 64) :
    (ptsTo (spF + 0x1f8#64) .full (leBytes128 (w1 ++ w0)) ∗
      ptsToU64 (spF + 0x208#64) .full w2 ∗ ptsToUninit (spF + 0x210#64) 0x60) ⊢
    |==> ptsToUninit (spF + 0x1f8#64) 0x78 := by
  have hu0 : ptsTo (spF + 0x1f8#64) .full (leBytes128 (w1 ++ w0)) ⊢
      |==> ptsToUninit (spF + 0x1f8#64) 16 := ptsTo_uninit_of_full _ _
  have hu2 : ptsToU64 (spF + 0x208#64) .full w2 ⊢ |==> ptsToUninit (spF + 0x208#64) 8 :=
    ptsTo_uninit_of_full _ _
  refine Entails.trans
    (sepConj_mono hu0 (Entails.trans (sepConj_mono_left _ hu2) (bupd_frame_r _ _)))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  have ha208 : spF + 0x208#64 = (spF + 0x1f8#64) + BitVec.ofNat 64 16 := by rw [bv_add_ofNat_add]
  have ha210 : spF + 0x210#64 = (spF + 0x208#64) + BitVec.ofNat 64 8 := by rw [bv_add_ofNat_add]
  change (ptsToUninit (spF + 0x1f8#64) 16 ∗ (ptsToUninit (spF + 0x208#64) 8 ∗
    ptsToUninit (spF + 0x210#64) 0x60)) ⊢ ptsToUninit (spF + 0x1f8#64) 0x78
  rw [ha210, ← ptsToUninit_add (by decide : 8 + 0x60 ≤ 2 ^ 64),
    ha208, ← ptsToUninit_add (by decide : 16 + 0x68 ≤ 2 ^ 64)]; exact Entails.rfl

private theorem with_uninit24_va {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (ptr : BitVec 64) {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ptr.toNat + 24 ≤ USER_VA_LIMIT →
      Reaches onExit pc (A ∗ B ∗ (ptsToUninit ptr 24 ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ (ptsToUninit ptr 24 ∗ rest)) post :=
  Reaches.mono_pre (P' := ptsToUninit ptr 24 ∗ (A ∗ B ∗ rest)) (by sep_perm)
    (Reaches_ptsToUninit_va_bound (by decide : 0 < 24) fun hva =>
      Reaches.mono_pre (by sep_perm) (hk hva))

set_option maxHeartbeats 300000 in
/-- `Some(out)` exit from `0x608` (`ptsNeeded > 0`). -/
theorem exit_some_from_608 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (sretPtr pvBufPtr outBufPtr : BitVec 64)
    (polys : List (Option Poly)) (out : List (BitVec 8))
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (restPost : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (_hsret_align : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64) (hpolys16 : polys.length = 16)
    (hout_pos : 1 ≤ out.length) (hout_max : out.length < 2 ^ 63)
    (hout_ne : outBufPtr ≠ 0#64) (hout_bnd : outBufPtr.toNat + out.length ≤ 2 ^ 64)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur)
    (hx29 : rb_cur.x29 = rb0.sp - 96#64) (hsp_cur : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : d8To15 rb_cur = d8To15 rb0) :
    let spF := rb0.sp - 720#64
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x608)
      (ctx ∗ regsOwn rb_cur ∗
        (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
          ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
          ptsToU64 (spF + 0x70#64) .full 16#64 ∗ OptPolySliceOwn A.Block (spF + 0x78#64) polys ∗
          ptsToU64 (spF + 0x1f8#64) .full (BitVec.ofNat 64 out.length) ∗
          ptsToU64 (spF + 0x200#64) .full outBufPtr ∗
          ptsToU64 (spF + 0x208#64) .full (BitVec.ofNat 64 out.length) ∗
          ptsToUninit (spF + 0x210#64) 0x60 ∗ SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗
          ptsToUninit sretPtr 24 ∗ ptsTo outBufPtr .full out ∗ A.Block outBufPtr out.length ∗
          ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost))
      (AbiPostGoal rb0 (720 + stackRem)
        (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full (some out) ∗ restPost)) := by
  intro spF
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hx29_sub78 : (rb0.sp - 96#64) - 0x78#64 = spF + 0x1f8#64 := by
    dsimp only [spF]; rw [BitVec.sub_eq_add_neg (rb0.sp - 96#64), BitVec.sub_eq_add_neg rb0.sp 96#64,
      BitVec.sub_eq_add_neg rb0.sp 720#64, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hx29_sub68 : (rb0.sp - 96#64) - 0x68#64 = spF + 0x208#64 := by
    dsimp only [spF]; rw [BitVec.sub_eq_add_neg (rb0.sp - 96#64), BitVec.sub_eq_add_neg rb0.sp 96#64,
      BitVec.sub_eq_add_neg rb0.sp 720#64, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hout_q0 : (ptsToU64 (spF + 0x1f8#64) .full (BitVec.ofNat 64 out.length) ∗
      ptsToU64 (spF + 0x200#64) .full outBufPtr) =
      ptsTo (spF + 0x1f8#64) .full (leBytes128 (outBufPtr ++ BitVec.ofNat 64 out.length)) := by
    rw [out_q0_split, bv_add_ofNat_add]
  have hready_bupd : OptPolySliceOwn A.Block (spF + 0x78#64) polys ⊢
      |==> OptPolySliceReady A.Block (spF + 0x78#64) 16 := by
    simpa [hpolys16] using optPolySliceOwn_to_ready_gen A.Block polys (spF + 0x78#64)
  refine bupd_rest
    (ptsToUninit sretPtr 24 ∗
      (StackBelow spF stackRem ∗ ptsToUninit spF 0x58 ∗
        OptPolySliceReady A.Block (spF + 0x78#64) 16 ∗
        ptsToU64 (spF + 0x58#64) .full sretPtr ∗
        ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
        ptsToU64 (spF + 0x70#64) .full 16#64 ∗
        ptsTo ((rb0.sp - 96#64) - 0x78#64) .full (leBytes128 (outBufPtr ++ BitVec.ofNat 64 out.length)) ∗
        ptsToU64 ((rb0.sp - 96#64) - 0x68#64) .full (BitVec.ofNat 64 out.length) ∗
        ptsToUninit (spF + 0x210#64) 0x60 ∗ SavedRegs720 rb0 ∗
        ptsTo outBufPtr .full out ∗ A.Block outBufPtr out.length ∗
        ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost))
    (by
      sep_rw [hout_q0]; rw [← hx29_sub78, ← hx29_sub68]
      refine Entails.trans
        (by sep_perm : _ ⊢ OptPolySliceOwn A.Block (spF + 0x78#64) polys ∗
          (ptsToUninit sretPtr 24 ∗ StackBelow spF stackRem ∗ ptsToUninit spF 0x58 ∗
            ptsToU64 (spF + 0x58#64) .full sretPtr ∗ ptsToU64 (spF + 0x60#64) .full 16#64 ∗
            ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗ ptsToU64 (spF + 0x70#64) .full 16#64 ∗
            ptsTo ((rb0.sp - 96#64) - 0x78#64) .full (leBytes128 (outBufPtr ++ BitVec.ofNat 64 out.length)) ∗
            ptsToU64 ((rb0.sp - 96#64) - 0x68#64) .full (BitVec.ofNat 64 out.length) ∗
            ptsToUninit (spF + 0x210#64) 0x60 ∗ SavedRegs720 rb0 ∗
            ptsTo outBufPtr .full out ∗ A.Block outBufPtr out.length ∗
            ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost))
        (Entails.trans (sepConj_mono_left _ hready_bupd)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      sep_perm) ?_
  refine with_uninit24_va sretPtr fun _hsret_va => ?_
  rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)]
  have hrb_eq : rb_cur = { rb_cur with x29 := rb0.sp - 96#64, sp := spF } := by
    dsimp only [spF] at hsp_cur ⊢; cases rb_cur; simp at hx29 hsp_cur; subst hx29 hsp_cur; rfl
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn { rb_cur with x29 := rb0.sp - 96#64, sp := spF } ∗
      StackBelow spF stackRem ∗ ptsToUninit spF 0x58 ∗
      OptPolySliceReady A.Block (spF + 0x78#64) (15 + 1) ∗
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
        ptsToU64 (spF + 0x58#64) .full sretPtr ∗ ptsToU64 (spF + 0x60#64) .full 16#64 ∗
        ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗ ptsToU64 (spF + 0x70#64) .full 16#64 ∗
        ptsTo ((rb0.sp - 96#64) - 0x78#64) .full (leBytes128 (outBufPtr ++ BitVec.ofNat 64 out.length)) ∗
        ptsToU64 ((rb0.sp - 96#64) - 0x68#64) .full (BitVec.ofNat 64 out.length) ∗
        ptsToUninit (spF + 0x210#64) 0x60 ∗ SavedRegs720 rb0 ∗
        ptsTo outBufPtr .full out ∗ A.Block outBufPtr out.length ∗
        ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost))
    (by rw [← hrb_eq]; sep_perm) ?_
  refine unpack_optPolySlotReady fun w0 cap0 bufPtr0 _h24 hcases0 => ?_
  have hsp80 : (spF + 0x78#64) + 8#64 = spF + 0x80#64 := by rw [bv_add_ofNat_add]
  have hpack_some :
      (ptsTo sretPtr .full (leBytes128 (outBufPtr ++ BitVec.ofNat 64 out.length)) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 out.length)) ∗
        ptsTo outBufPtr .full out ∗ A.Block outBufPtr out.length) ⊢
      SpqrOptByteVecOwn A.Block sretPtr .full (some out) := by
    rw [out_q0_split]; unfold SpqrOptByteVecOwn SpqrByteVecOwn ptsToU64
    refine Entails.trans ?_ (sepExists_intro _ out.length)
    refine Entails.trans ?_ (sepExists_intro _ outBufPtr)
    simp only [show out.length ≠ 0 by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    exact pure_sepConj_intro_left ⟨hsret_bnd, Nat.le_refl _, hout_max, hout_ne, hout_bnd⟩ (by sep_perm)
  have h658 := drop_opt_poly_from_658 A rb0 sretPtr pvBufPtr 16#64 physFloor slotsFloor slotsCur
    stackRem (SpqrOptByteVecOwn A.Block sretPtr .full (some out) ∗ restPost)
    hpl hcode hsp0_align hsp0_bnd hst_dealloc hpv_ne hslots_fl
  sym_steps; sym_branch hlt1
  · rcases hcases0 with ⟨hcap0, _⟩ | ⟨_, _, _, hslt_f, _⟩
    · subst hcap0; simp only [↓reduceIte]
      have hm0 := merge_opt_slot_cap0 (spF + 0x78#64) (spF + 0x78#64) w0 0 24 (by simp) rfl (by omega)
      rw [ptsToUninit_zero, emp_sepConj] at hm0
      have hout_rec := reclaim_out_tail_78 spF (BitVec.ofNat 64 out.length) outBufPtr (BitVec.ofNat 64 out.length)
      refine bupd_rest
        (StackBelow spF stackRem ∗ ptsToUninit (spF + 0x78#64) 24 ∗
          OptPolySliceReady A.Block ((spF + 0x78#64) + BitVec.ofNat 64 24) 15 ∗
          (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretPtr pvBufPtr 16#64
            (SpqrOptByteVecOwn A.Block sretPtr .full (some out) ∗ restPost)))
        (by
          dsimp only [DropFrameTail, spF] at hm0 hout_rec ⊢
          rw [hx29_sub78, hx29_sub68]; dsimp only [spF]
          sep_rw [hpack_some]
          refine Entails.trans
            (by sep_perm : _ ⊢ ((ptsToU64 ((rb0.sp - 720#64) + 0x78#64) .full w0 ∗
              ptsToUninit (((rb0.sp - 720#64) + 0x78#64) + 8#64) 16) ∗
              (ptsTo ((rb0.sp - 720#64) + 0x1f8#64) .full (leBytes128 (outBufPtr ++ BitVec.ofNat 64 out.length)) ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 out.length) ∗
                ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60)) ∗
              (StackBelow (rb0.sp - 720#64) stackRem ∗
                OptPolySliceReady A.Block (((rb0.sp - 720#64) + 0x78#64) + 24#64) 15 ∗
                A.Heap physCur slotsCur ∗ ptsToUninit (rb0.sp - 720#64) 0x58 ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full sretPtr ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
                SavedRegs720 rb0 ∗ ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗
                SpqrOptByteVecOwn A.Block sretPtr .full (some out) ∗ restPost))
            (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hm0 hout_rec) (bupd_sepConj _ _)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          sep_perm)
        (h658 _ physCur rfl hd8 hphys_fl)
    · rw [hslt_f] at hlt1; exact Bool.noConfusion hlt1
  · rcases hcases0 with ⟨_, hslt_t⟩ | ⟨hcap1, hreq63, hw0, _, hne0⟩
    · rw [hslt_t] at hlt1; exact Bool.noConfusion hlt1
    · have hcap_ne0 : cap0 ≠ 0 := by omega
      simp only [hcap_ne0, ↓reduceIte]; subst hw0; rw [hsp80]
      have _hven638 : pl.veneerAt polyDecoderDecodedMsgAtom.id 0x638 = none :=
        hpl.ven_decoded_msg 0x638 (by decide)
      sym_steps
      have _hlsl : _ = cap0 * 2 := lsl1_cap_toNat hreq63
      have hdealloc := A.dealloc_ok bufPtr0 (cap0 * 2) physCur slotsCur
      sym_call hdealloc
      have hcs1 := ‹CalleeSavedPreserved _ _›
      have hd1 := (d8To15_of_cs hcs1).trans hd8
      sym_steps
      have hm0 := merge_opt_slot_capPos (spF + 0x78#64) (spF + 0x78#64)
        (BitVec.ofNat 64 cap0) bufPtr0 0 24 (by simp) rfl (by omega)
      rw [ptsToUninit_zero, emp_sepConj] at hm0
      have hout_rec := reclaim_out_tail_78 spF (BitVec.ofNat 64 out.length) outBufPtr (BitVec.ofNat 64 out.length)
      refine bupd_rest
        (StackBelow spF stackRem ∗ ptsToUninit (spF + 0x78#64) 24 ∗
          OptPolySliceReady A.Block ((spF + 0x78#64) + BitVec.ofNat 64 24) 15 ∗
          (A.Heap (physCur + A.freeRefund (cap0 * 2)) slotsCur ∗
            DropFrameTail A.Block rb0 sretPtr pvBufPtr 16#64
              (SpqrOptByteVecOwn A.Block sretPtr .full (some out) ∗ restPost)))
        (by
          rw [← hsp80, hx29_sub78, hx29_sub68]
          dsimp only [DropFrameTail, spF] at hm0 hout_rec ⊢
          sep_rw [hpack_some]
          refine Entails.trans
            (by sep_perm : _ ⊢ ((ptsToU64 ((rb0.sp - 720#64) + 0x78#64) .full (BitVec.ofNat 64 cap0) ∗
              ptsToU64 (((rb0.sp - 720#64) + 0x78#64) + 8#64) .full bufPtr0 ∗
              ptsToUninit (((rb0.sp - 720#64) + 0x78#64) + 16#64) 8) ∗
              (ptsTo ((rb0.sp - 720#64) + 0x1f8#64) .full (leBytes128 (outBufPtr ++ BitVec.ofNat 64 out.length)) ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 out.length) ∗
                ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60)) ∗
              (StackBelow (rb0.sp - 720#64) stackRem ∗
                OptPolySliceReady A.Block (((rb0.sp - 720#64) + 0x78#64) + 24#64) 15 ∗
                A.Heap (physCur + A.freeRefund (cap0 * 2)) slotsCur ∗
                ptsToUninit (rb0.sp - 720#64) 0x58 ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full sretPtr ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
                SavedRegs720 rb0 ∗ ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗
                SpqrOptByteVecOwn A.Block sretPtr .full (some out) ∗ restPost))
            (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hm0 hout_rec) (bupd_sepConj _ _)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          sep_perm)
        (h658 _ (physCur + A.freeRefund (cap0 * 2)) rfl hd1 (by omega))

set_option maxHeartbeats 300000 in
/-- `Some([])` exit from `0x640` (`ptsNeeded = 0`). -/
theorem exit_empty_from_640 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (sretPtr pvBufPtr : BitVec 64)
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (restPost : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (_hsret_align : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur)
    (hx29 : rb_cur.x29 = rb0.sp - 96#64) (hsp_cur : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : d8To15 rb_cur = d8To15 rb0) :
    let spF := rb0.sp - 720#64
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x640)
      (ctx ∗ regsOwn rb_cur ∗
        (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
          ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
          ptsToU64 (spF + 0x70#64) .full 16#64 ∗
          OptPolySliceOwn A.Block (spF + 0x78#64) (List.replicate 16 none) ∗
          ptsToU64 (spF + 0x1f8#64) .full 0#64 ∗ ptsToU64 (spF + 0x200#64) .full 1#64 ∗
          ptsToU64 (spF + 0x208#64) .full 0#64 ∗ ptsToUninit (spF + 0x210#64) 0x60 ∗
          SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗ ptsToUninit sretPtr 24 ∗
          ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost))
      (AbiPostGoal rb0 (720 + stackRem)
        (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full (some []) ∗ restPost)) := by
  intro spF
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hx29_sub78 : (rb0.sp - 96#64) - 0x78#64 = spF + 0x1f8#64 := by
    dsimp only [spF]; rw [BitVec.sub_eq_add_neg (rb0.sp - 96#64), BitVec.sub_eq_add_neg rb0.sp 96#64,
      BitVec.sub_eq_add_neg rb0.sp 720#64, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hx29_sub68 : (rb0.sp - 96#64) - 0x68#64 = spF + 0x208#64 := by
    dsimp only [spF]; rw [BitVec.sub_eq_add_neg (rb0.sp - 96#64), BitVec.sub_eq_add_neg rb0.sp 96#64,
      BitVec.sub_eq_add_neg rb0.sp 720#64, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hout_q0 : (ptsToU64 (spF + 0x1f8#64) .full 0#64 ∗ ptsToU64 (spF + 0x200#64) .full 1#64) =
      ptsTo (spF + 0x1f8#64) .full (leBytes128 (1#64 ++ 0#64)) := by rw [out_q0_split, bv_add_ofNat_add]
  have hslot0_bupd : OptPolyOwn A.Block (spF + 0x78#64) none ⊢
      |==> ptsToUninit (spF + 0x78#64) 24 := by
    unfold OptPolyOwn; apply pure_sepConj_elim_left; intro _
    have hm0 := merge_opt_slot_cap0 (spF + 0x78#64) (spF + 0x78#64) vecNoneNicheWord 0 24
      (by simp) rfl (by omega)
    rw [ptsToUninit_zero, emp_sepConj] at hm0; exact hm0
  have htail15_bupd : OptPolySliceOwn A.Block ((spF + 0x78#64) + 24#64) (List.replicate 15 none) ⊢
      |==> OptPolySliceReady A.Block ((spF + 0x78#64) + BitVec.ofNat 64 24) 15 := by
    simpa using optPolySliceOwn_to_ready_gen A.Block (List.replicate 15 none) ((spF + 0x78#64) + 24#64)
  have hrb_eq : rb_cur = { rb_cur with x29 := rb0.sp - 96#64, sp := spF } := by
    dsimp only [spF] at hsp_cur ⊢; cases rb_cur; simp at hx29 hsp_cur; subst hx29 hsp_cur; rfl
  have hrep16 : List.replicate 16 (none : Option Poly) = none :: List.replicate 15 none := rfl
  rw [hrep16]; dsimp only [OptPolySliceOwn]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn { rb_cur with x29 := rb0.sp - 96#64, sp := spF } ∗
      (ptsToUninit sretPtr 24 ∗
        (ptsTo ((rb0.sp - 96#64) - 0x78#64) .full (leBytes128 (1#64 ++ 0#64)) ∗
          ptsToU64 ((rb0.sp - 96#64) - 0x68#64) .full 0#64 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
          ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x60#64) .full 16#64 ∗
          ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗ ptsToU64 (spF + 0x70#64) .full 16#64 ∗
          OptPolyOwn A.Block (spF + 0x78#64) none ∗
          OptPolySliceOwn A.Block ((spF + 0x78#64) + 24#64) (List.replicate 15 none) ∗
          ptsToUninit (spF + 0x210#64) 0x60 ∗ SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗
          ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost)))
    (by rw [← hrb_eq]; sep_rw [hout_q0]; rw [← hx29_sub78, ← hx29_sub68]; sep_perm) ?_
  refine with_uninit24_va sretPtr fun _hsret_va => ?_
  rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)]
  sym_steps to 0x658
  have hpack_empty :
      (ptsTo sretPtr .full (leBytes128 (1#64 ++ 0#64)) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 0#64)) ⊢
      SpqrOptByteVecOwn A.Block sretPtr .full (some []) := by
    rw [out_q0_split]; unfold SpqrOptByteVecOwn SpqrByteVecOwn ptsToU64
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [↓reduceIte, List.length_nil]
    exact pure_sepConj_intro_left ⟨hsret_bnd, Nat.le_refl _, by decide, by decide, by omega⟩ (by sep_perm)
  have h658 := drop_opt_poly_from_658 A rb0 sretPtr pvBufPtr 16#64 physFloor slotsFloor slotsCur
    stackRem (SpqrOptByteVecOwn A.Block sretPtr .full (some []) ∗ restPost)
    hpl hcode hsp0_align hsp0_bnd hst_dealloc hpv_ne hslots_fl
  have hout_rec := reclaim_out_tail_78 spF 0#64 1#64 0#64
  refine bupd_rest
    (StackBelow spF stackRem ∗ ptsToUninit (spF + 0x78#64) 24 ∗
      OptPolySliceReady A.Block ((spF + 0x78#64) + BitVec.ofNat 64 24) 15 ∗
      (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretPtr pvBufPtr 16#64
        (SpqrOptByteVecOwn A.Block sretPtr .full (some []) ∗ restPost)))
    (by
      rw [hx29_sub78, hx29_sub68]
      dsimp only [DropFrameTail, spF] at hslot0_bupd htail15_bupd hout_rec ⊢
      sep_rw [hpack_empty]
      refine Entails.trans
        (by sep_perm : _ ⊢ (OptPolyOwn A.Block ((rb0.sp - 720#64) + 0x78#64) none ∗
          OptPolySliceOwn A.Block (((rb0.sp - 720#64) + 0x78#64) + 24#64) (List.replicate 15 none) ∗
          (ptsTo ((rb0.sp - 720#64) + 0x1f8#64) .full (leBytes128 (1#64 ++ 0#64)) ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full 0#64 ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60)) ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗ A.Heap physCur slotsCur ∗
            ptsToUninit (rb0.sp - 720#64) 0x58 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full sretPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
            SavedRegs720 rb0 ∗ ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗
            SpqrOptByteVecOwn A.Block sretPtr .full (some []) ∗ restPost))
        (Entails.trans (sepConj_mono_left _
          (Entails.trans (sepConj_mono hslot0_bupd (Entails.trans (sepConj_mono htail15_bupd hout_rec) (bupd_sepConj _ _)))
            (bupd_sepConj _ _)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      sep_perm)
    (h658 _ physCur rfl hd8 hphys_fl)

/-! ## 2. Shared Scan Frame, `None` Exit Adapter, & `0x160 .. 0x204` Init -/

structure ScanConstRegs (rb0 rb : MachineRegs) (selfPtr pvBufPtr : BitVec 64) (ptsNeeded : Nat) : Prop where
  hx0 : rb.x0 = pvBufPtr
  hx19 : rb.x19 = BitVec.ofNat 64 (ptsNeeded / 16)
  hx20 : rb.x20 = selfPtr
  hx22 : rb.x22 = BitVec.ofNat 64 (ptsNeeded % 16)
  hx23 : rb.x23 = selfPtr + 0x28#64
  hx24 : rb.x24 = 24#64
  hx29 : rb.x29 = rb0.sp - 96#64
  hsp : rb.sp = rb0.sp - 720#64
  hd8 : d8To15 rb = d8To15 rb0

@[expose] def ScanFrame (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (rb0 : MachineRegs)
    (selfPtr sretPtr pvBufPtr : BitVec 64) (dqDec : Dfrac) (dec : PolyDecoder)
    (bps : List (BitVec 64)) (pvRefs : List (BitVec 64 × Nat))
    (physCur slotsCur stackRem : Nat) (restPost : SepProp) : SepProp :=
  let spF := rb0.sp - 720#64
  ptsToUninit spF 0x40 ∗
  ptsToU64 (spF + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
  ptsToUninit (spF + 0x48#64) 0x10 ∗
  ptsToU64 (spF + 0x58#64) .full sretPtr ∗
  ptsToU64 (spF + 0x60#64) .full 16#64 ∗
  ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
  ptsToU64 (spF + 0x70#64) .full (BitVec.ofNat 64 pvRefs.length) ∗
  ptsToUninit (spF + 0x78#64) 0x1f8 ∗
  SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗
  ptsToUninit sretPtr 24 ∗
  PtRefSliceOwn pvBufPtr pvRefs ∗
  ptsToUninit (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)) ((16 - pvRefs.length) * 16) ∗
  block pvBufPtr 256 ∗
  SortedSetSliceWithPtrs block selfPtr dqDec dec.pts bps ∗
  heap physCur slotsCur ∗ restPost

theorem reclaim_sp58_from_40 (spF w40 : BitVec 64) :
    (ptsToUninit spF 0x40 ∗ ptsToU64 (spF + 0x40#64) .full w40 ∗ ptsToUninit (spF + 0x48#64) 0x10) ⊢
      |==> ptsToUninit spF 0x58 := by
  have hu40 := ptsTo_uninit_of_full (spF + 0x40#64) (leBytes64 w40)
  refine Entails.trans
    (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu40) (bupd_frame_r _ _)))
    (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  have ha48 : spF + 0x48#64 = (spF + 0x40#64) + BitVec.ofNat 64 8 := by rw [bv_add_ofNat_add]
  change (ptsToUninit spF 0x40 ∗ (ptsToUninit (spF + BitVec.ofNat 64 0x40) 8 ∗
    ptsToUninit (spF + 0x48#64) 0x10)) ⊢ ptsToUninit spF 0x58
  rw [ha48, ← ptsToUninit_add (by decide : 8 + 0x10 ≤ 2 ^ 64),
    ← ptsToUninit_add (by decide : 0x40 + 0x18 ≤ 2 ^ 64)]; exact Entails.rfl

theorem scan_ret_none_from_120 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (selfPtr sretPtr pvBufPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (bps : List (BitVec 64)) (pvRefs : List (BitVec 64 × Nat))
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (restPost : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hsret_align : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64) (hpv_bnd : pvBufPtr.toNat + 256 ≤ 2 ^ 64)
    (h16 : dec.pts.length = 16) (hbp16 : bps.length = 16) (hpv_le : pvRefs.length ≤ 16)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur)
    (hsp_cur : rb_cur.sp = rb0.sp - 720#64) (hd8 : d8To15 rb_cur = d8To15 rb0) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x120)
      (ctx ∗ regsOwn rb_cur ∗
        ScanFrame A.Heap A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs physCur slotsCur stackRem restPost)
      (AbiPostGoal rb0 (720 + stackRem)
        (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full none ∗
          SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost)) := by
  let spF := rb0.sp - 720#64
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hpv_rec : (PtRefSliceOwn pvBufPtr pvRefs ∗
      ptsToUninit (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)) ((16 - pvRefs.length) * 16)) ⊢
      |==> ptsToUninit pvBufPtr 256 := by
    have h := ptRefSliceOwn_to_uninit pvRefs pvBufPtr (16 - pvRefs.length) (by omega)
    simpa [show (pvRefs.length + (16 - pvRefs.length)) * 16 = 256 by omega] using h
  have hsp58_rec := reclaim_sp58_from_40 spF (BitVec.ofNat 64 dec.ptsNeeded)
  have hss_own := sortedSetSliceWithPtrs_to_own A.Block dqDec dec.pts bps selfPtr (by omega)
  refine bupd_rest
    (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
      ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
      ptsToU64 (spF + 0x70#64) .full (BitVec.ofNat 64 pvRefs.length) ∗
      ptsToUninit (spF + 0x78#64) 0x1f8 ∗ SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗
      ptsToUninit sretPtr 24 ∗ ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗
      A.Heap physCur slotsCur ∗ (SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost))
    (by
      dsimp only [ScanFrame, spF] at hsp58_rec ⊢
      sep_rw [hss_own]
      refine Entails.trans
        (by sep_perm : _ ⊢ ((ptsToUninit (rb0.sp - 720#64) 0x40 ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10) ∗
          (PtRefSliceOwn pvBufPtr pvRefs ∗
            ptsToUninit (pvBufPtr + BitVec.ofNat 64 (pvRefs.length * 16)) ((16 - pvRefs.length) * 16))) ∗
          (ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full sretPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full (BitVec.ofNat 64 pvRefs.length) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 0x1f8 ∗ SavedRegs720 rb0 ∗
            StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit sretPtr 24 ∗ A.Block pvBufPtr 256 ∗
            A.Heap physCur slotsCur ∗ SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost))
        (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hsp58_rec hpv_rec) (bupd_sepConj _ _)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      sep_perm)
    (epilogue_ret_none_from_120 A rb0 rb_cur sretPtr pvBufPtr (BitVec.ofNat 64 pvRefs.length)
      physCur slotsCur physFloor slotsFloor stackRem
      (SortedSetSliceOwn A.Block selfPtr dqDec dec.pts ∗ restPost)
      hpl hcode hsp0_align hsp0_bnd hsret_align hsret_bnd hst_dealloc hpv_ne
      hphys_fl hslots_fl hsp_cur hd8)

@[expose] def PolysUninitSlots (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => ptsToUninit basePtr 8 ∗ ptsToUninit (basePtr + 8#64) 16 ∗ PolysUninitSlots (basePtr + 24#64) k

private theorem ptsToUninit_eq_polysUninitSlots :
    ∀ (k : Nat) (basePtr : BitVec 64),
      basePtr.toNat + k * 24 ≤ 2 ^ 64 →
      ptsToUninit basePtr (k * 24) = PolysUninitSlots basePtr k
  | 0, _, _ => by simp [PolysUninitSlots, ptsToUninit_zero]
  | k + 1, basePtr, hbnd => by
    have hbnd' : (basePtr + 24#64).toNat + k * 24 ≤ 2 ^ 64 := by
      by_cases hk0 : k = 0
      · subst hk0; have := (basePtr + 24#64).isLt; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (k + 1) * 24 = 24 + k * 24 by omega,
      ptsToUninit_add (addr := basePtr) (m := 24) (n := k * 24) (by omega),
      show (24 : Nat) = 8 + 16 from rfl,
      ptsToUninit_add (addr := basePtr) (m := 8) (n := 16) (by decide),
      ptsToUninit_eq_polysUninitSlots k (basePtr + 24#64) hbnd']
    simp only [PolysUninitSlots, sepConj_assoc]

@[expose] def PolysWrittenNoneSlots (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 =>
    ptsTo basePtr .full (leBytes64 vecNoneNicheWord) ∗ ptsToUninit (basePtr + 8#64) 16 ∗
      PolysWrittenNoneSlots (basePtr + 24#64) k

private theorem pack_polys_written_none (block : BitVec 64 → Nat → SepProp) :
    ∀ (k : Nat) (basePtr : BitVec 64),
      basePtr.toNat + k * 24 ≤ 2 ^ 64 →
      PolysWrittenNoneSlots basePtr k ⊢ OptPolySliceOwn block basePtr (List.replicate k none)
  | 0, _, _ => Entails.rfl
  | k + 1, basePtr, hbnd => by
    have hbnd' : (basePtr + 24#64).toNat + k * 24 ≤ 2 ^ 64 := by
      by_cases hk0 : k = 0
      · subst hk0; have := (basePtr + 24#64).isLt; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    dsimp only [PolysWrittenNoneSlots, List.replicate_succ, OptPolySliceOwn, OptPolyOwn]
    have hhead : (ptsTo basePtr .full (leBytes64 vecNoneNicheWord) ∗ ptsToUninit (basePtr + 8#64) 16) ⊢
        (⌜basePtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 basePtr .full vecNoneNicheWord ∗
          ptsToUninit (basePtr + 8#64) 16) :=
      pure_sepConj_intro_left (by omega) Entails.rfl
    exact Entails.trans
      (by sep_perm : _ ⊢
        (ptsTo basePtr .full (leBytes64 vecNoneNicheWord) ∗ ptsToUninit (basePtr + 8#64) 16) ∗
        PolysWrittenNoneSlots (basePtr + 24#64) k)
      (sepConj_mono hhead (pack_polys_written_none block k (basePtr + 24#64) hbnd'))

set_option maxHeartbeats 350000 in
/-- Initializes `polys = [None; 16]` and `out = Vec::with_capacity(2 * ptsNeeded)` (`0x160 .. 0x204`). -/
theorem init_polys16_and_out_from_160 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (selfPtr sretPtr pvBufPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (bps : List (BitVec 64)) (pvRefs : List (BitVec 64 × Nat))
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (restPost : SepProp) (optMsg : Option (List (BitVec 8)))
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hsret_align : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_alloc : D.A.allocStackNeed ≤ stackRem) (hst_dealloc : D.A.freeStackNeed ≤ stackRem)
    (hpv_ne : pvBufPtr ≠ 0#64) (hpv_bnd : pvBufPtr.toNat + 256 ≤ 2 ^ 64)
    (h16 : dec.pts.length = 16) (hbp16 : bps.length = 16) (hpv16 : pvRefs.length = 16)
    (hreqA : 2 * dec.ptsNeeded ≤ D.A.maxReq)
    (hphys_alloc : D.A.allocPhys (2 * dec.ptsNeeded) ≤ physCur)
    (hslots_alloc : D.A.allocSlots (2 * dec.ptsNeeded) ≤ slotsCur)
    (hphys_fl_0 : physFloor ≤ physCur) (hslots_fl_0 : slotsFloor ≤ slotsCur)
    (hempty_eq : dec.ptsNeeded = 0 → optMsg = some [])
    (hc : ScanConstRegs rb0 rb_cur selfPtr pvBufPtr dec.ptsNeeded)
    (h_loop : 1 ≤ dec.ptsNeeded → ∀ (outBufPtr : BitVec 64) (rb_loop : MachineRegs),
      outBufPtr ≠ 0#64 → outBufPtr.toNat + 2 * dec.ptsNeeded ≤ 2 ^ 64 →
      rb_loop.x20 = selfPtr → rb_loop.x22 = 0#64 → rb_loop.x23 = 0#64 →
      rb_loop.x24 = BitVec.ofNat 64 dec.ptsNeeded → rb_loop.x25 = 24#64 →
      rb_loop.x26 = (rb0.sp - 720#64) + 0x78#64 →
      rb_loop.x29 = rb0.sp - 96#64 → rb_loop.sp = rb0.sp - 720#64 →
      d8To15 rb_loop = d8To15 rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x224)
        (ctx ∗ regsOwn rb_loop ∗
          (let spF := rb0.sp - 720#64
           ptsToUninit spF 0x40 ∗
           ptsToU64 (spF + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
           ptsToUninit (spF + 0x48#64) 0x10 ∗
           ptsToU64 (spF + 0x58#64) .full sretPtr ∗
           ptsToU64 (spF + 0x60#64) .full 16#64 ∗
           ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
           ptsToU64 (spF + 0x70#64) .full 16#64 ∗
           OptPolySliceOwn D.A.Block (spF + 0x78#64) (List.replicate 16 none) ∗
           ptsToU64 (spF + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
           ptsToU64 (spF + 0x200#64) .full outBufPtr ∗
           ptsToU64 (spF + 0x208#64) .full 0#64 ∗
           ptsToUninit (spF + 0x210#64) 0x60 ∗
           SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗ ptsToUninit sretPtr 24 ∗
           ptsToUninit outBufPtr (2 * dec.ptsNeeded) ∗ D.A.Block outBufPtr (2 * dec.ptsNeeded) ∗
           PtRefSliceOwn pvBufPtr pvRefs ∗ D.A.Block pvBufPtr 256 ∗
           SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps ∗
           D.A.Heap (physCur - D.A.allocPhys (2 * dec.ptsNeeded))
             (slotsCur - D.A.allocSlots (2 * dec.ptsNeeded)) ∗ restPost))
        (AbiPostGoal rb0 (720 + stackRem)
          (D.A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn D.A.Block sretPtr .full optMsg ∗
            SortedSetSliceOwn D.A.Block selfPtr dqDec dec.pts ∗ restPost))) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x160)
      (ctx ∗ regsOwn rb_cur ∗
        ScanFrame D.A.Heap D.A.Block rb0 selfPtr sretPtr pvBufPtr dqDec dec bps pvRefs physCur slotsCur stackRem restPost)
      (AbiPostGoal rb0 (720 + stackRem)
        (D.A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn D.A.Block sretPtr .full optMsg ∗
          SortedSetSliceOwn D.A.Block selfPtr dqDec dec.pts ∗ restPost)) := by
  have hreq : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ := Nat.le_trans hreqA D.A.maxReq_le
  let spF := rb0.sp - 720#64
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ]; decide
  have hpts_b63 : (BitVec.ofNat 64 dec.ptsNeeded).getLsbD 63 = false := by
    rw [BitVec.getLsbD_ofNat]; exact Bool.and_eq_false_imp.mpr fun _ => Nat.testBit_lt_two_pow (by omega)
  have hlsl_pts : (BitVec.ofNat 64 dec.ptsNeeded) <<< 1 = BitVec.ofNat 64 (2 * dec.ptsNeeded) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : dec.ptsNeeded < 2 ^ 64), Nat.shiftLeft_eq,
      show dec.ptsNeeded * 2 ^ 1 = 2 * dec.ptsNeeded by omega,
      Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)]
  have hlsl_b63 : (BitVec.ofNat 64 (2 * dec.ptsNeeded)).getLsbD 63 = false := by
    rw [BitVec.getLsbD_ofNat]; exact Bool.and_eq_false_imp.mpr fun _ => Nat.testBit_lt_two_pow (by omega)
  have hx29_sub78 : (rb0.sp - 96#64) - 0x78#64 = spF + 0x1f8#64 := by
    dsimp only [spF]; rw [BitVec.sub_eq_add_neg (rb0.sp - 96#64), BitVec.sub_eq_add_neg rb0.sp 96#64,
      BitVec.sub_eq_add_neg rb0.sp 720#64, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hx29_sub68 : (rb0.sp - 96#64) - 0x68#64 = spF + 0x208#64 := by
    dsimp only [spF]; rw [BitVec.sub_eq_add_neg (rb0.sp - 96#64), BitVec.sub_eq_add_neg rb0.sp 96#64,
      BitVec.sub_eq_add_neg rb0.sp 720#64, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have h78_split : ptsToUninit (spF + 0x78#64) 0x1f8 =
      (PolysUninitSlots (spF + 0x78#64) 16 ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x78#64) 16 ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x68#64) 8 ∗
        ptsToUninit (spF + 0x210#64) 0x60) := by
    have hpb : (spF + 0x78#64).toNat + 384 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [show (0x1f8 : Nat) = 16 * 24 + (16 + (8 + 0x60)) from rfl,
      ptsToUninit_add (by omega), ptsToUninit_eq_polysUninitSlots 16 (spF + 0x78#64) hpb,
      bv_add_ofNat_add, show 0x78 + 16 * 24 = 0x1f8 from rfl,
      ptsToUninit_add (by omega), bv_add_ofNat_add, show 0x1f8 + 16 = 0x208 from rfl,
      ptsToUninit_add (by omega), bv_add_ofNat_add, show 0x208 + 8 = 0x210 from rfl,
      ← hx29_sub78, ← hx29_sub68]
  have hpack_polys : PolysWrittenNoneSlots (spF + 0x78#64) 16 ⊢
      OptPolySliceOwn D.A.Block (spF + 0x78#64) (List.replicate 16 none) := by
    refine pack_polys_written_none D.A.Block 16 (spF + 0x78#64) ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rcases hc with ⟨_, _, hx20, _, _, _, hx29, hsp, hd8⟩
  have hrb_eq : rb_cur = { rb_cur with x20 := selfPtr, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    cases rb_cur; simp_all
  dsimp only [ScanFrame, spF] at hspF_toNat hspF_align h78_split hpack_polys ⊢
  rw [hrb_eq, hpv16, show (16 - 16) * 16 = 0 from rfl, ptsToUninit_zero, h78_split]
  dsimp only [PolysUninitSlots]; simp only [bv_add_ofNat_add]
  sym_steps to 0x1b0
  rw [hlsl_pts]
  sym_steps to 0x1c4
  let spB := rb0.sp - 720#64
  have hp_pack_step :
      (ptsTo (spB + 0x78#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 128#64) 16 ∗
        ptsTo (spB + 144#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 152#64) 16 ∗
        ptsTo (spB + 168#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 176#64) 16 ∗
        ptsTo (spB + 192#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 200#64) 16 ∗
        ptsTo (spB + 216#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 224#64) 16 ∗
        ptsTo (spB + 240#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 248#64) 16 ∗
        ptsTo (spB + 264#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 272#64) 16 ∗
        ptsTo (spB + 288#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 296#64) 16 ∗
        ptsTo (spB + 312#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 320#64) 16 ∗
        ptsTo (spB + 336#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 344#64) 16 ∗
        ptsTo (spB + 360#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 368#64) 16 ∗
        ptsTo (spB + 384#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 392#64) 16 ∗
        ptsTo (spB + 408#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 416#64) 16 ∗
        ptsTo (spB + 432#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 440#64) 16 ∗
        ptsTo (spB + 456#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 464#64) 16 ∗
        ptsTo (spB + 480#64) .full (leBytes64 (-1#64)) ∗ ptsToUninit (spB + 488#64) 16) ⊢
      OptPolySliceOwn D.A.Block (spB + 0x78#64) (List.replicate 16 none) := by
    refine Entails.trans ?_ hpack_polys
    dsimp only [PolysWrittenNoneSlots, vecNoneNicheWord, spB]; simp only [bv_add_ofNat_add, sepConj_emp]; sep_perm
  dsimp only [spB] at hp_pack_step
  by_cases hpts0 : dec.ptsNeeded = 0
  · have hopt0 := hempty_eq hpts0
    rw [hpts0] at hphys_alloc hslots_alloc ⊢
    sym_steps to 0x640
    rw [hopt0, hx29_sub78, hx29_sub68]; dsimp only [spF]
    have hu_hdr : ptsTo ((rb0.sp - 720#64) + 0x1f8#64) .full (leBytes64 0#64 ++ leBytes64 1#64) =
        (ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full 0#64 ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full 1#64) := by rw [u64_pair_eq, bv_add_ofNat_add]
    have hpv_rec : PtRefSliceOwn pvBufPtr pvRefs ⊢ |==> ptsToUninit pvBufPtr 256 := by
      simpa [hpv16, ptsToUninit_zero, sepConj_emp] using
        ptRefSliceOwn_to_uninit pvRefs pvBufPtr 0 (by simpa [hpv16] using hpv_bnd)
    have hsp58_rec := reclaim_sp58_from_40 (rb0.sp - 720#64) 0#64
    have hss_own := sortedSetSliceWithPtrs_to_own D.A.Block dqDec dec.pts bps selfPtr (by omega)
    refine bupd_rest
      (ptsToUninit (rb0.sp - 720#64) 0x58 ∗ ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full sretPtr ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
        OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) (List.replicate 16 none) ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full 0#64 ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full 1#64 ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full 0#64 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗
        SavedRegs720 rb0 ∗ StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit sretPtr 24 ∗
        ptsToUninit pvBufPtr 256 ∗ D.A.Block pvBufPtr 256 ∗ D.A.Heap physCur slotsCur ∗
        (SortedSetSliceOwn D.A.Block selfPtr dqDec dec.pts ∗ restPost))
      (by
        sep_rw [hp_pack_step, hu_hdr, hss_own]
        refine Entails.trans
          (by sep_perm : _ ⊢ ((ptsToUninit (rb0.sp - 720#64) 0x40 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full 0#64 ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10) ∗ PtRefSliceOwn pvBufPtr pvRefs) ∗
            (ptsToU64 ((rb0.sp - 720#64) + 0x58#64) .full sretPtr ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x60#64) .full 16#64 ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
              OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) (List.replicate 16 none) ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full 0#64 ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full 1#64 ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full 0#64 ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗
              SavedRegs720 rb0 ∗ StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit sretPtr 24 ∗
              D.A.Block pvBufPtr 256 ∗ D.A.Heap physCur slotsCur ∗
              SortedSetSliceOwn D.A.Block selfPtr dqDec dec.pts ∗ restPost))
          (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hsp58_rec hpv_rec) (bupd_sepConj _ _)))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        sep_perm)
      (exit_empty_from_640 D.A rb0 _ sretPtr pvBufPtr physCur slotsCur physFloor slotsFloor
        stackRem (SortedSetSliceOwn D.A.Block selfPtr dqDec dec.pts ∗ restPost)
        hpl hcode hsp0_align hsp0_bnd hsret_align hsret_bnd hst_dealloc hpv_ne
        hphys_fl_0 hslots_fl_0 rfl rfl hd8)
  · have hpts_pos : 1 ≤ dec.ptsNeeded := by omega
    have hpts_ne0 : BitVec.ofNat 64 dec.ptsNeeded ≠ 0#64 := by
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change dec.ptsNeeded = 0 at ht; omega
    have h2_ne0 : BitVec.ofNat 64 (2 * dec.ptsNeeded) ≠ 0#64 := by
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change 2 * dec.ptsNeeded = 0 at ht; omega
    have _hven1c8 : pl.veneerAt polyDecoderDecodedMsgAtom.id 0x1c8 = none :=
      hpl.ven_decoded_msg 0x1c8 (by decide)
    have _hven1d8 : pl.veneerAt polyDecoderDecodedMsgAtom.id 0x1d8 = none :=
      hpl.ven_decoded_msg 0x1d8 (by decide)
    refine reaches_frame_regs (by sep_rw [hp_pack_step]; exact Entails.rfl) ?_
    sym_branch hbr_cbz21
    · exact False.elim (h2_ne0 (by simpa using hbr_cbz21))
    · sym_call D.shim_ok
      have hcs_s := ‹CalleeSavedPreserved _ _›
      have hd_s := (d8To15_of_cs hcs_s).trans hd8
      sym_steps to 0x1d8
      have hreq_toNat : (BitVec.ofNat 64 (2 * dec.ptsNeeded)).toNat = 2 * dec.ptsNeeded := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hpure_alloc : 1 ≤ (BitVec.ofNat 64 (2 * dec.ptsNeeded)).toNat ∧
          (BitVec.ofNat 64 (2 * dec.ptsNeeded)).toNat ≤ D.A.maxReq ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 (2 * dec.ptsNeeded)).toNat ∧
          D.A.allocPhys (BitVec.ofNat 64 (2 * dec.ptsNeeded)).toNat ≤ physCur ∧
          D.A.allocSlots (BitVec.ofNat 64 (2 * dec.ptsNeeded)).toNat ≤ slotsCur := by
        rw [hreq_toNat]; change _ ∧ _ ∧ 1 ≤ 16 ∧ 1 ≤ 2 * dec.ptsNeeded ∧ _
        exact ⟨by omega, hreqA, by omega, by omega, hphys_alloc, hslots_alloc⟩
      sym_call (D.A.alloc_ok physCur slotsCur)
      have hcs_a := ‹CalleeSavedPreserved _ _›
      have hd_a := (d8To15_of_cs hcs_a).trans hd_s
      rw [hreq_toNat]; sym_branch hbr_cbnz0
      · refine reaches_pure_4th fun ⟨hout_ne, _hout_al1, _, hout_bnd⟩ => ?_
        sym_steps; sym_branch hbr_cbz24
        · exact False.elim (hpts_ne0 (by simpa using hbr_cbz24))
        · sym_steps to 0x224
          rw [hx29_sub78, hx29_sub68]; dsimp only [spF]
          have hu_out_hdr (outP : BitVec 64) :
              ptsTo ((rb0.sp - 720#64) + 0x1f8#64) .full
                (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outP) =
              (ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
                ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outP) := by
            rw [u64_pair_eq, bv_add_ofNat_add]
          refine reaches_frame_regs ?_
            (h_loop hpts_pos _ _ hout_ne hout_bnd rfl rfl rfl rfl rfl rfl rfl rfl hd_a)
          sep_rw [hu_out_hdr]; unfold ptsToU64; dsimp only; sep_perm
      · refine reaches_pure_4th fun ⟨hout_ne, _, _, _⟩ =>
          False.elim (hout_ne (by simpa using hbr_cbnz0))

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgExit
