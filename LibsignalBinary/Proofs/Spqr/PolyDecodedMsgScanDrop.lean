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
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Epilogues & 16-Slot Drop (`PolyDecodedMsgScanDrop`)

Proves the shared epilogues (`0x140`, `0x130`, `0x120`) and the 16-slot `[Option<Poly>; 16]` +
`points_vecs` drop epilogues (`0x608 .. 0x804 -> 0x130 .. 0x15c` and `0x640 .. 0x804`) for
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono
  sepConj_mono_left sepConj_mono_right sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro sepExists_sepConj_left bupd_intro
  bupd_mono bupd_sepConj bupd_frame_l bupd_frame_r ptsTo_uninit_of_full ptsToUninit_zero
  ptsToUninit_add ptsTo_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface
  unifiedRdlDeallocSpec_frameX16 unifiedRdlDeallocSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrOptByteVecOwn)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (bupd_rest lsl1_cap_toNat)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (SpqrPolyDecodedMsgPlacement PtRefSliceOwn
  OptPolySlotReady OptPolySliceReady d8To15 d8To15_of_cs cs_of_d8To15)

attribute [local simp] unifiedRdlDeallocSpec_frameX16 unifiedRdlDeallocSpec_frameX30

/-! ## 1. Stack Frame Saved Registers & Shared Epilogues (`0x140`, `0x130`, `0x120`) -/

@[local simp] theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl

theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_leBytes64_pair]; simp

theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_leBytes64_pair]; simp

theorem leBytes128_pair64 (lo hi : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  unfold leBytes128; rw [hlo, hhi]

theorem out_q0_split (addr w0 w1 : BitVec 64) :
    ptsTo addr .full (leBytes128 (w1 ++ w0)) =
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  rw [leBytes128_pair64]; unfold ptsToU64
  rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl

theorem u64_pair_eq (addr w0 w1 : BitVec 64) :
    ptsTo addr .full (leBytes64 w0 ++ leBytes64 w1) =
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  unfold ptsToU64; rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl

theorem sp_sub96_sub624_eq (x : BitVec 64) : (x - 96#64) - 0x270#64 = x - 720#64 := by
  rw [BitVec.sub_eq_add_neg (x - 96#64), BitVec.sub_eq_add_neg x 96#64,
    BitVec.sub_eq_add_neg x 720#64, BitVec.add_assoc]; rfl

theorem bv_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem ptRefSliceOwn_to_uninit :
    ∀ (xs : List (BitVec 64 × Nat)) (basePtr : BitVec 64) (rem : Nat),
      basePtr.toNat + (xs.length + rem) * 16 ≤ 2 ^ 64 →
      (PtRefSliceOwn basePtr xs ∗
        ptsToUninit (basePtr + BitVec.ofNat 64 (xs.length * 16)) (rem * 16)) ⊢
      |==> ptsToUninit basePtr ((xs.length + rem) * 16)
  | [], _, _, _ => by
    dsimp only [PtRefSliceOwn, List.length_nil]
    rw [Nat.zero_mul, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj]
    exact bupd_intro _
  | (p, n) :: xs, basePtr, rem, hbnd => by
    have hlen_c : ((p, n) :: xs).length = xs.length + 1 := rfl
    rw [hlen_c] at hbnd ⊢; dsimp only [PtRefSliceOwn]
    have h16 : (ptsToU64 basePtr .full p ∗ ptsToU64 (basePtr + 8#64) .full (BitVec.ofNat 64 n)) ⊢
        |==> ptsToUninit basePtr 16 := by
      refine Entails.trans (Entails.trans (sepConj_mono (ptsTo_uninit_of_full basePtr (leBytes64 p))
        (ptsTo_uninit_of_full (basePtr + 8#64) (leBytes64 (BitVec.ofNat 64 n)))) (bupd_sepConj _ _))
        (bupd_mono ?_)
      change (ptsToUninit basePtr 8 ∗ ptsToUninit (basePtr + BitVec.ofNat 64 8) 8) ⊢ ptsToUninit basePtr 16
      rw [← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]; exact Entails.rfl
    by_cases hempty : xs.length + rem = 0
    · have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hr : rem = 0 := by omega
      subst hx hr; dsimp only [PtRefSliceOwn, List.length_nil]
      rw [Nat.zero_add, Nat.one_mul, Nat.zero_mul, ptsToUninit_zero, sepConj_emp, sepConj_emp]
      exact h16
    · have hbnd' : (basePtr + 16#64).toNat + (xs.length + rem) * 16 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      have ha : basePtr + BitVec.ofNat 64 ((xs.length + 1) * 16) =
          (basePtr + 16#64) + BitVec.ofNat 64 (xs.length * 16) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1; omega
      rw [ha]
      have ih := ptRefSliceOwn_to_uninit xs (basePtr + 16#64) rem hbnd'
      refine Entails.trans
        (Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 basePtr .full p ∗ ptsToU64 (basePtr + 8#64) .full (BitVec.ofNat 64 n)) ∗
          (PtRefSliceOwn (basePtr + 16#64) xs ∗
            ptsToUninit ((basePtr + 16#64) + BitVec.ofNat 64 (xs.length * 16)) (rem * 16)))
          (Entails.trans (sepConj_mono h16 ih) (bupd_sepConj _ _))) (bupd_mono ?_)
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← ptsToUninit_add (by omega : 16 + (xs.length + rem) * 16 ≤ 2 ^ 64),
        show 16 + (xs.length + rem) * 16 = (xs.length + 1 + rem) * 16 by omega]; exact Entails.rfl

@[expose] def SavedRegs720 (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 720#64) + 0x280#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo ((rb.sp - 720#64) + 0x290#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo ((rb.sp - 720#64) + 0x2a0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 720#64) + 0x2b0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 720#64) + 0x2c0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def AbiPostGoal (rb0 : MachineRegs) (stackTotal : Nat) (postSep : SepProp) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackTotal ∗ postSep

/-- Shared epilogue at `0x140 .. 0x15c` (`add sp, sp, #0x270; ldp ...; ret`). -/
theorem epilogue_from_140 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (rb0 rb_cur : MachineRegs)
    (stackRem : Nat) (postR postGoalSep : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hsp_cur : rb_cur.sp = rb0.sp - 720#64) (hd8 : d8To15 rb_cur = d8To15 rb0)
    (hpost_bupd : postR ⊢ |==> postGoalSep) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x140)
      (ctx ∗ regsOwn rb_cur ∗
        (ptsToUninit (rb0.sp - 720#64) 0x270 ∗ SavedRegs720 rb0 ∗
          StackBelow (rb0.sp - 720#64) stackRem ∗ postR))
      (AbiPostGoal rb0 (720 + stackRem) postGoalSep) := by
  have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
  have hspF_bnd : (rb0.sp - 720#64).toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hrb_eq : rb_cur = { rb_cur with sp := rb0.sp - 720#64 } := by
    cases rb_cur; simp at hsp_cur; subst hsp_cur; rfl
  refine bupd_rest
    (ptsToUninit (rb0.sp - 720#64) 0x270 ∗ SavedRegs720 rb0 ∗
      StackBelow (rb0.sp - 720#64) stackRem ∗ postGoalSep)
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpost_bupd)))
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
        (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)))) ?_
  rw [hrb_eq]; dsimp only [SavedRegs720, AbiPostGoal]
  sym_steps
  simp only [ldp_pair_fst, ldp_pair_snd]
  sym_stack_free
  rw [Nat.add_comm stackRem 720]
  set rb_fin : MachineRegs := {
    rb_cur with
    x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
    x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
    x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
  have hcs : CalleeSavedPreserved rb0 rb_fin := cs_of_d8To15 hd8
  refine Reaches.mono_pre ?_
    (Reaches.refl (onExit := onExit) (pc := rb0.x30)
      (∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (720 + stackRem) ∗ postGoalSep))
  refine Entails.trans ?_ (sepExists_intro _ rb_fin)
  refine pure_sepConj_intro_left hcs ?_
  exact Entails.trans
    (by sep_perm : _ ⊢ (regsOwn rb_fin ∗ StackBelow rb0.sp (720 + stackRem) ∗ postGoalSep) ∗ ctx)
    (sepConj_elim_left _ _)

theorem reaches_frame_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {rest rest' : SepProp} {post : BitVec 64 → SepProp}
    (h_ent : rest ⊢ rest')
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest') post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ h_ent)) hk

/-- Shared `points_vecs` deallocation + epilogue at `0x130 .. 0x15c`. -/
theorem epilogue_dealloc_pv_from_130 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (pvBufPtr pvLenWord sretW : BitVec 64)
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (postR : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur)
    (hx8 : rb_cur.x8 = 16#64) (hsp_cur : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : d8To15 rb_cur = d8To15 rb0) :
    let spF := rb0.sp - 720#64
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x130)
      (ctx ∗ regsOwn rb_cur ∗
        (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretW ∗
          ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
          ptsToU64 (spF + 0x70#64) .full pvLenWord ∗ ptsToUninit (spF + 0x78#64) 0x1f8 ∗
          SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗
          ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗
          A.Heap physCur slotsCur ∗ postR))
      (AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)) := by
  intro spF
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hven13c : pl.veneerAt polyDecoderDecodedMsgAtom.id 0x13c = none :=
    hpl.ven_decoded_msg 0x13c (by decide)
  have hrb_eq : rb_cur = { rb_cur with x8 := 16#64, sp := spF } := by
    dsimp only [spF] at hsp_cur ⊢; cases rb_cur; simp at hx8 hsp_cur; subst hx8 hsp_cur; rfl
  rw [hrb_eq]; sym_steps
  have hdealloc := A.dealloc_ok pvBufPtr 256 physCur slotsCur
  sym_call hdealloc
  have hcs1 := ‹CalleeSavedPreserved _ _›
  have hd1 := (d8To15_of_cs hcs1).trans hd8
  have hm := A.Heap_mono (pa := physCur + A.freeRefund 256) (pa' := physFloor)
    (sa := slotsCur) (sa' := slotsFloor) (by omega) hslots_fl
  have hstack_reclaim :
      (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretW ∗
        ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
        ptsToU64 (spF + 0x70#64) .full pvLenWord ∗ ptsToUninit (spF + 0x78#64) 0x1f8) ⊢
      |==> ptsToUninit spF 0x270 := by
    have step {A A' B B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
        (A ∗ B) ⊢ |==> (A' ∗ B') := Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
    refine Entails.trans
      (step (bupd_intro _) (step (ptsTo_uninit_of_full _ _) (step (ptsTo_uninit_of_full _ _)
        (step (ptsTo_uninit_of_full _ _) (step (ptsTo_uninit_of_full _ _) (bupd_intro _))))))
      (bupd_mono ?_)
    have hm_u (o n : Nat) (h : o + n ≤ 0x270) :
        (ptsToUninit spF o ∗ ptsToUninit (spF + BitVec.ofNat 64 o) n) = ptsToUninit spF (o + n) :=
      (ptsToUninit_add (addr := spF) (m := o) (n := n) (by omega)).symm
    change (ptsToUninit spF 0x58 ∗ ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
      ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x70#64) 8 ∗
      ptsToUninit (spF + 0x78#64) 0x1f8) ⊢ ptsToUninit spF 0x270
    rw [← sepConj_assoc, hm_u 0x58 8 (by decide), ← sepConj_assoc, hm_u 0x60 8 (by decide),
      ← sepConj_assoc, hm_u 0x68 8 (by decide), ← sepConj_assoc, hm_u 0x70 8 (by decide),
      hm_u 0x78 0x1f8 (by decide)]; exact Entails.rfl
  refine bupd_rest
    (ptsToUninit spF 0x270 ∗ SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗
      (A.Heap physFloor slotsFloor ∗ postR))
    (by
      sep_rw [hm]
      refine Entails.trans
        (by sep_perm : _ ⊢ (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretW ∗
          ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
          ptsToU64 (spF + 0x70#64) .full pvLenWord ∗ ptsToUninit (spF + 0x78#64) 0x1f8) ∗
          (SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗ (A.Heap physFloor slotsFloor ∗ postR)))
        (Entails.trans (sepConj_mono_left _ hstack_reclaim) (bupd_frame_r _ _))) ?_
  exact epilogue_from_140 rb0 _ stackRem (A.Heap physFloor slotsFloor ∗ postR)
    (A.Heap physFloor slotsFloor ∗ postR) hcode hsp0_align hsp0_bnd rfl hd1 (bupd_intro _)

/-- `retNone` exit at `0x120 .. 0x15c`: writes `None` to `sretPtr`, frees `points_vecs`, and returns. -/
theorem epilogue_ret_none_from_120 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (sretPtr pvBufPtr pvLenWord : BitVec 64)
    (physCur slotsCur physFloor slotsFloor stackRem : Nat)
    (restPost : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (_hsret_align : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur)
    (hsp_cur : rb_cur.sp = rb0.sp - 720#64) (hd8 : d8To15 rb_cur = d8To15 rb0) :
    let spF := rb0.sp - 720#64
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x120)
      (ctx ∗ regsOwn rb_cur ∗
        (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretPtr ∗
          ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
          ptsToU64 (spF + 0x70#64) .full pvLenWord ∗ ptsToUninit (spF + 0x78#64) 0x1f8 ∗
          SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗ ptsToUninit sretPtr 24 ∗
          ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗
          A.Heap physCur slotsCur ∗ restPost))
      (AbiPostGoal rb0 (720 + stackRem)
        (A.Heap physFloor slotsFloor ∗ SpqrOptByteVecOwn A.Block sretPtr .full none ∗ restPost)) := by
  intro spF
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hs58_pair : (ptsToU64 (spF + 0x58#64) .full sretPtr ∗ ptsToU64 (spF + 0x60#64) .full 16#64) =
      ptsTo (spF + 0x58#64) .full (leBytes64 sretPtr ++ leBytes64 16#64) := by
    rw [u64_pair_eq, BitVec.add_assoc]; rfl
  rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (addr := sretPtr) (m := 8) (n := 16) (by decide)]
  refine Reaches.mono_pre (P' := ptsToUninit (sretPtr + 8#64) 16 ∗
      (ctx ∗ regsOwn rb_cur ∗ ptsToUninit spF 0x58 ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 sretPtr ++ leBytes64 16#64) ∗
        ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗ ptsToU64 (spF + 0x70#64) .full pvLenWord ∗
        ptsToUninit (spF + 0x78#64) 0x1f8 ∗ SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗
        ptsToUninit sretPtr 8 ∗ ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗
        A.Heap physCur slotsCur ∗ restPost))
    (by sep_rw [hs58_pair]; sep_perm) ?_
  refine Reaches.materialize_uninit (sretPtr + 8#64) 16 fun tailBs htail16 => ?_
  have hrb_eq : rb_cur = { rb_cur with sp := spF } := by
    dsimp only [spF] at hsp_cur ⊢; cases rb_cur; simp at hsp_cur; subst hsp_cur; rfl
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn { rb_cur with sp := spF } ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 sretPtr ++ leBytes64 16#64) ∗
      ptsToUninit sretPtr 8 ∗
      (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
        ptsToU64 (spF + 0x70#64) .full pvLenWord ∗ ptsToUninit (spF + 0x78#64) 0x1f8 ∗
        SavedRegs720 rb0 ∗ StackBelow spF stackRem ∗ ptsTo (sretPtr + 8#64) .full tailBs ∗
        ptsToUninit pvBufPtr 256 ∗ A.Block pvBufPtr 256 ∗ A.Heap physCur slotsCur ∗ restPost))
    (by rw [← hrb_eq]; sep_perm) ?_
  sym_steps to 0x130
  have hnone_pack :
      (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (sretPtr + 8#64) .full tailBs) ⊢
      SpqrOptByteVecOwn A.Block sretPtr .full none := by
    unfold SpqrOptByteVecOwn ptsToU64
    refine Entails.trans ?_ (sepExists_intro _ tailBs)
    exact pure_sepConj_intro_left ⟨hsret_bnd, htail16⟩ Entails.rfl
  refine reaches_frame_regs ?_
    (epilogue_dealloc_pv_from_130 A rb0 _ pvBufPtr pvLenWord sretPtr
      physCur slotsCur physFloor slotsFloor stackRem
      (SpqrOptByteVecOwn A.Block sretPtr .full none ∗ restPost)
      hpl hcode hsp0_align hsp0_bnd hst_dealloc hpv_ne hphys_fl hslots_fl rfl rfl hd8)
  dsimp only [spF, vecNoneNicheWord] at hnone_pack ⊢
  sep_rw [← hs58_pair, hnone_pack]; sep_perm

/-! ## 2. `[Option<Poly>; 16]` Drop Epilogues (`0x658 .. 0x804 -> 0x130 .. 0x15c`) -/

theorem unpack_optPolySlotReady {onExit : ProcessOutcome → Prop} {pc slotPtr : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {rem : Nat}
    {A1 A2 A3 A4 R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (w0 : BitVec 64) (cap : Nat) (bufPtr : BitVec 64),
      slotPtr.toNat + 24 ≤ 2 ^ 64 →
      ((cap = 0 ∧ BitVec.slt w0 1#64 = true) ∨
       (1 ≤ cap ∧ cap * 2 < 2 ^ 63 ∧ w0 = BitVec.ofNat 64 cap ∧
        BitVec.slt w0 1#64 = false ∧ bufPtr ≠ 0#64)) →
      Reaches onExit pc
        (A1 ∗ A2 ∗ A3 ∗ A4 ∗ ptsToU64 slotPtr .full w0 ∗
          (if cap = 0 then ptsToUninit (slotPtr + 8#64) 16
           else ptsToU64 (slotPtr + 8#64) .full bufPtr ∗ ptsToUninit (slotPtr + 16#64) 8 ∗
             ptsToUninit bufPtr (cap * 2) ∗ block bufPtr (cap * 2)) ∗
          OptPolySliceReady block (slotPtr + 24#64) rem ∗ R) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ A4 ∗ OptPolySliceReady block slotPtr (rem + 1) ∗ R) post := by
  unfold OptPolySliceReady
  refine Reaches.mono_pre (P' := OptPolySlotReady block slotPtr ∗
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ OptPolySliceReady block (slotPtr + 24#64) rem ∗ R)) (by sep_perm) ?_
  unfold OptPolySlotReady
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun w0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left fun ⟨h24, hcases⟩ =>
    Reaches.mono_pre (by sep_perm) (hk w0 cap bufPtr h24 hcases)

theorem merge_opt_slot_cap0 (basePtr slotPtr w0 : BitVec 64) (off nextOff : Nat)
    (hslot : slotPtr = basePtr + BitVec.ofNat 64 off) (hnext : off + 24 = nextOff)
    (hbnd : basePtr.toNat + nextOff ≤ 2 ^ 64) :
    (ptsToUninit basePtr off ∗ ptsToU64 slotPtr .full w0 ∗ ptsToUninit (slotPtr + 8#64) 16) ⊢
      |==> ptsToUninit basePtr nextOff := by
  subst hnext hslot
  have hu0 : ptsToU64 (basePtr + BitVec.ofNat 64 off) .full w0 ⊢
      |==> ptsToUninit (basePtr + BitVec.ofNat 64 off) 8 := ptsTo_uninit_of_full _ _
  refine Entails.trans
    (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu0) (bupd_frame_r _ _)))
    (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  have hm1 := (ptsToUninit_add (addr := basePtr + BitVec.ofNat 64 off) (m := 8) (n := 16) (by decide)).symm
  have hm2 := (ptsToUninit_add (addr := basePtr) (m := off) (n := 24) (by omega)).symm
  change (ptsToUninit basePtr off ∗ (ptsToUninit (basePtr + BitVec.ofNat 64 off) 8 ∗
    ptsToUninit ((basePtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 8) 16)) ⊢ ptsToUninit basePtr (off + 24)
  rw [hm1, hm2]; exact Entails.rfl

theorem merge_opt_slot_capPos (basePtr slotPtr w0 bufPtr : BitVec 64) (off nextOff : Nat)
    (hslot : slotPtr = basePtr + BitVec.ofNat 64 off) (hnext : off + 24 = nextOff)
    (hbnd : basePtr.toNat + nextOff ≤ 2 ^ 64) :
    (ptsToUninit basePtr off ∗ ptsToU64 slotPtr .full w0 ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
      ptsToUninit (slotPtr + 16#64) 8) ⊢ |==> ptsToUninit basePtr nextOff := by
  subst hnext hslot
  set slotP := basePtr + BitVec.ofNat 64 off
  have hu0 : ptsToU64 slotP .full w0 ⊢ |==> ptsToUninit slotP 8 := ptsTo_uninit_of_full _ _
  have hu1 : ptsToU64 (slotP + 8#64) .full bufPtr ⊢ |==> ptsToUninit (slotP + 8#64) 8 :=
    ptsTo_uninit_of_full _ _
  refine Entails.trans
    (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu0)
      (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu1)
        (bupd_frame_r _ _))) (bupd_sepConj _ _))))
    (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  have ha16 : slotP + 16#64 = (slotP + 8#64) + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc slotP 8#64]; rfl
  rw [ha16, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64),
    ← ptsToUninit_add (by omega : off + 24 ≤ 2 ^ 64)]
  exact Entails.rfl

@[expose] def DropFrameTail (block : BitVec 64 → Nat → SepProp) (rb0 : MachineRegs)
    (sretW pvBufPtr pvLenWord : BitVec 64) (postR : SepProp) : SepProp :=
  let spF := rb0.sp - 720#64
  ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full sretW ∗
  ptsToU64 (spF + 0x60#64) .full 16#64 ∗ ptsToU64 (spF + 0x68#64) .full pvBufPtr ∗
  ptsToU64 (spF + 0x70#64) .full pvLenWord ∗ ptsToUninit (spF + 0x1f8#64) 0x78 ∗
  SavedRegs720 rb0 ∗ ptsToUninit pvBufPtr 256 ∗ block pvBufPtr 256 ∗ postR

set_option hygiene false in
local macro "join_drop_opt_slot" offLit:num "," nextOffLit:num "," remLit:num ","
    nextPcLit:num "," venOff:num : tactic =>
  `(tactic| (
    suffices hnext : ∀ (rb_next : MachineRegs) (physN : Nat),
        rb_next.sp = spF → d8To15 rb_next = d8To15 rb0 → physFloor ≤ physN →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 $nextPcLit)
          (ctx ∗ regsOwn rb_next ∗ StackBelow spF stackRem ∗
            ptsToUninit polysBase $nextOffLit ∗
            OptPolySliceReady A.Block (polysBase + BitVec.ofNat 64 $nextOffLit) $remLit ∗
            (A.Heap physN slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR))
          postGoal by
      intro rb_cur physCur hsp_cur hd8_cur hphys_cur
      have hrb_eq : rb_cur = { rb_cur with sp := spF } := by
        cases rb_cur; simp at hsp_cur; subst hsp_cur; rfl
      rw [hrb_eq]
      refine unpack_optPolySlotReady fun w0 cap bufPtr _h24 hcases => ?_
      have hnext_addr :
          (polysBase + BitVec.ofNat 64 $offLit) + 24#64 = polysBase + BitVec.ofNat 64 $nextOffLit := by
        rw [BitVec.add_assoc]; rfl
      have hslot_sp : polysBase + BitVec.ofNat 64 $offLit = spF + BitVec.ofNat 64 (0x78 + $offLit) := by
        dsimp only [polysBase]; rw [bv_add_ofNat_add]
      have hslot_sp8 :
          (polysBase + BitVec.ofNat 64 $offLit) + 8#64 = spF + BitVec.ofNat 64 (0x78 + $offLit + 8) := by
        rw [hslot_sp, bv_add_ofNat_add]
      rw [hnext_addr, hslot_sp]; sym_steps; sym_branch hlt1
      · rcases hcases with ⟨hcap0, _⟩ | ⟨_, _, _, hslt_f, _⟩
        · subst hcap0; simp only [↓reduceIte]
          refine bupd_rest
            (StackBelow spF stackRem ∗ ptsToUninit polysBase $nextOffLit ∗
              OptPolySliceReady A.Block (polysBase + BitVec.ofNat 64 $nextOffLit) $remLit ∗
              (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR))
            (by
              rw [← hslot_sp]
              sep_rw [merge_opt_slot_cap0 polysBase (polysBase + BitVec.ofNat 64 $offLit) w0
                $offLit $nextOffLit rfl (by decide) (by omega)]
              sep_frame)
            (hnext _ physCur rfl hd8_cur hphys_cur)
        · rw [hslt_f] at hlt1; exact Bool.noConfusion hlt1
      · rcases hcases with ⟨_, hslt_t⟩ | ⟨hcap1, hreq63, hw0, _, hne⟩
        · rw [hslt_t] at hlt1; exact Bool.noConfusion hlt1
        · have hcap_ne0 : cap ≠ 0 := by omega
          simp only [hcap_ne0, ↓reduceIte]; subst hw0
          rw [← hslot_sp, hslot_sp8, hslot_sp]
          have _hven : pl.veneerAt polyDecoderDecodedMsgAtom.id $venOff = none :=
            hpl.ven_decoded_msg $venOff (by decide)
          sym_steps
          have _hlsl : _ = cap * 2 := lsl1_cap_toNat hreq63
          have hdealloc := A.dealloc_ok bufPtr (cap * 2) physCur slotsCur
          sym_call hdealloc
          have hcs1 := ‹CalleeSavedPreserved _ _›
          have hd1 := (d8To15_of_cs hcs1).trans hd8_cur
          refine bupd_rest
            (StackBelow spF stackRem ∗ ptsToUninit polysBase $nextOffLit ∗
              OptPolySliceReady A.Block (polysBase + BitVec.ofNat 64 $nextOffLit) $remLit ∗
              (A.Heap (physCur + A.freeRefund (cap * 2)) slotsCur ∗
                DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR))
            (by
              rw [← hslot_sp, ← hslot_sp8]
              sep_rw [merge_opt_slot_capPos polysBase (polysBase + BitVec.ofNat 64 $offLit)
                (BitVec.ofNat 64 cap) bufPtr $offLit $nextOffLit rfl (by decide) (by omega)]
              sep_frame)
            (hnext _ (physCur + A.freeRefund (cap * 2)) rfl hd1 (by omega))
  ))

set_option maxHeartbeats 250000 in
private theorem drop_opt_poly_tail4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx) (rb0 : MachineRegs)
    (sretW pvBufPtr pvLenWord : BitVec 64)
    (physFloor slotsFloor slotsCur stackRem : Nat) (postR : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64) (hslots_fl : slotsFloor ≤ slotsCur) :
    ∀ (rb_cur : MachineRegs) (physCur : Nat),
      rb_cur.sp = rb0.sp - 720#64 → d8To15 rb_cur = d8To15 rb0 → physFloor ≤ physCur →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x78c)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb0.sp - 720#64) stackRem ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 288 ∗
          OptPolySliceReady A.Block (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 288) 4 ∗
          (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR))
        (AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)) := by
  let spF := rb0.sp - 720#64; let polysBase := spF + 0x78#64
  let postGoal := AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hpb_bnd : polysBase.toNat + 384 ≤ 2 ^ 64 := by
    dsimp only [polysBase]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  change ∀ (rb_cur : MachineRegs) (physCur : Nat),
    rb_cur.sp = spF → d8To15 rb_cur = d8To15 rb0 → physFloor ≤ physCur →
    Reaches onExit _ (ctx ∗ regsOwn rb_cur ∗ StackBelow spF stackRem ∗ ptsToUninit polysBase 288 ∗
      OptPolySliceReady A.Block (polysBase + BitVec.ofNat 64 288) 4 ∗
      (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR)) postGoal
  join_drop_opt_slot 288, 312, 3, 0x7a8, 0x7a4
  join_drop_opt_slot 312, 336, 2, 0x7c4, 0x7c0
  join_drop_opt_slot 336, 360, 1, 0x7e0, 0x7dc
  join_drop_opt_slot 360, 384, 0, 0x7fc, 0x7f8
  intro rb_end physEnd hsp_end hd8_end hphys_end
  have hrb_eq : rb_end = { rb_end with sp := spF } := by
    cases rb_end; simp at hsp_end; subst hsp_end; rfl
  rw [hrb_eq]; dsimp only [OptPolySliceReady, DropFrameTail, polysBase, spF]; sym_steps to 0x130
  have hm_1f8 : (ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 384 ∗
      ptsToUninit ((rb0.sp - 720#64) + 0x1f8#64) 0x78) =
      ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 0x1f8 := by
    have ha : (rb0.sp - 720#64) + 0x1f8#64 = ((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 384 := by
      rw [bv_add_ofNat_add]
    rw [ha, ← ptsToUninit_add (by decide : 384 + 0x78 ≤ 2 ^ 64)]
  refine reaches_frame_regs ?_
    (epilogue_dealloc_pv_from_130 A rb0 _ pvBufPtr pvLenWord sretW
      physEnd slotsCur physFloor slotsFloor stackRem postR
      hpl hcode hsp0_align hsp0_bnd hst_dealloc hpv_ne hphys_end hslots_fl rfl rfl hd8_end)
  sep_rw [hm_1f8]; sep_perm

set_option maxHeartbeats 250000 in
private theorem drop_opt_poly_mid8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx) (rb0 : MachineRegs)
    (sretW pvBufPtr pvLenWord : BitVec 64)
    (physFloor slotsFloor slotsCur stackRem : Nat) (postR : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64) (hslots_fl : slotsFloor ≤ slotsCur) :
    ∀ (rb_cur : MachineRegs) (physCur : Nat),
      rb_cur.sp = rb0.sp - 720#64 → d8To15 rb_cur = d8To15 rb0 → physFloor ≤ physCur →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x71c)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb0.sp - 720#64) stackRem ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 192 ∗
          OptPolySliceReady A.Block (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 192) 8 ∗
          (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR))
        (AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)) := by
  let spF := rb0.sp - 720#64; let polysBase := spF + 0x78#64
  let postGoal := AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hpb_bnd : polysBase.toNat + 384 ≤ 2 ^ 64 := by
    dsimp only [polysBase]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  change ∀ (rb_cur : MachineRegs) (physCur : Nat),
    rb_cur.sp = spF → d8To15 rb_cur = d8To15 rb0 → physFloor ≤ physCur →
    Reaches onExit _ (ctx ∗ regsOwn rb_cur ∗ StackBelow spF stackRem ∗ ptsToUninit polysBase 192 ∗
      OptPolySliceReady A.Block (polysBase + BitVec.ofNat 64 192) 8 ∗
      (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR)) postGoal
  join_drop_opt_slot 192, 216, 7, 0x738, 0x734
  join_drop_opt_slot 216, 240, 6, 0x754, 0x750
  join_drop_opt_slot 240, 264, 5, 0x770, 0x76c
  join_drop_opt_slot 264, 288, 4, 0x78c, 0x788
  exact drop_opt_poly_tail4 A rb0 sretW pvBufPtr pvLenWord physFloor slotsFloor slotsCur
    stackRem postR hpl hcode hsp0_align hsp0_bnd hst_dealloc hpv_ne hslots_fl

set_option maxHeartbeats 250000 in
private theorem drop_opt_poly_mid12 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx) (rb0 : MachineRegs)
    (sretW pvBufPtr pvLenWord : BitVec 64)
    (physFloor slotsFloor slotsCur stackRem : Nat) (postR : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64) (hslots_fl : slotsFloor ≤ slotsCur) :
    ∀ (rb_cur : MachineRegs) (physCur : Nat),
      rb_cur.sp = rb0.sp - 720#64 → d8To15 rb_cur = d8To15 rb0 → physFloor ≤ physCur →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x6ac)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb0.sp - 720#64) stackRem ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 96 ∗
          OptPolySliceReady A.Block (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 96) 12 ∗
          (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR))
        (AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)) := by
  let spF := rb0.sp - 720#64; let polysBase := spF + 0x78#64
  let postGoal := AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hpb_bnd : polysBase.toNat + 384 ≤ 2 ^ 64 := by
    dsimp only [polysBase]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  change ∀ (rb_cur : MachineRegs) (physCur : Nat),
    rb_cur.sp = spF → d8To15 rb_cur = d8To15 rb0 → physFloor ≤ physCur →
    Reaches onExit _ (ctx ∗ regsOwn rb_cur ∗ StackBelow spF stackRem ∗ ptsToUninit polysBase 96 ∗
      OptPolySliceReady A.Block (polysBase + BitVec.ofNat 64 96) 12 ∗
      (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR)) postGoal
  join_drop_opt_slot 96, 120, 11, 0x6c8, 0x6c4
  join_drop_opt_slot 120, 144, 10, 0x6e4, 0x6e0
  join_drop_opt_slot 144, 168, 9, 0x700, 0x6fc
  join_drop_opt_slot 168, 192, 8, 0x71c, 0x718
  exact drop_opt_poly_mid8 A rb0 sretW pvBufPtr pvLenWord physFloor slotsFloor slotsCur
    stackRem postR hpl hcode hsp0_align hsp0_bnd hst_dealloc hpv_ne hslots_fl

set_option maxHeartbeats 250000 in
theorem drop_opt_poly_from_658 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx) (rb0 : MachineRegs)
    (sretW pvBufPtr pvLenWord : BitVec 64)
    (physFloor slotsFloor slotsCur stackRem : Nat) (postR : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_dealloc : A.freeStackNeed ≤ stackRem) (hpv_ne : pvBufPtr ≠ 0#64) (hslots_fl : slotsFloor ≤ slotsCur) :
    ∀ (rb_cur : MachineRegs) (physCur : Nat),
      rb_cur.sp = rb0.sp - 720#64 → d8To15 rb_cur = d8To15 rb0 → physFloor ≤ physCur →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x658)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb0.sp - 720#64) stackRem ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x78#64) 24 ∗
          OptPolySliceReady A.Block (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 24) 15 ∗
          (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR))
        (AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)) := by
  let spF := rb0.sp - 720#64; let polysBase := spF + 0x78#64
  let postGoal := AbiPostGoal rb0 (720 + stackRem) (A.Heap physFloor slotsFloor ∗ postR)
  have hspF_toNat : spF.toNat = rb0.sp.toNat - 720 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : spF.toNat % 16 = 0 := by omega
  have hspF_bnd : spF.toNat + 720 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hpb_bnd : polysBase.toNat + 384 ≤ 2 ^ 64 := by
    dsimp only [polysBase]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  change ∀ (rb_cur : MachineRegs) (physCur : Nat),
    rb_cur.sp = spF → d8To15 rb_cur = d8To15 rb0 → physFloor ≤ physCur →
    Reaches onExit _ (ctx ∗ regsOwn rb_cur ∗ StackBelow spF stackRem ∗ ptsToUninit polysBase 24 ∗
      OptPolySliceReady A.Block (polysBase + BitVec.ofNat 64 24) 15 ∗
      (A.Heap physCur slotsCur ∗ DropFrameTail A.Block rb0 sretW pvBufPtr pvLenWord postR)) postGoal
  join_drop_opt_slot 24, 48, 14, 0x674, 0x670
  join_drop_opt_slot 48, 72, 13, 0x690, 0x68c
  join_drop_opt_slot 72, 96, 12, 0x6ac, 0x6a8
  exact drop_opt_poly_mid12 A rb0 sretW pvBufPtr pvLenWord physFloor slotsFloor slotsCur
    stackRem postR hpl hcode hsp0_align hsp0_bnd hst_dealloc hpv_ne hslots_fl

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop
