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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::from_pb` Deallocation & `.ok` Relocation Epilogues (`PolyCodecDecFromPbExit`)

Proves the `pb.pts` inner/outer deallocation epilogues (`0x31c..0x368`, `0x4dc..0x4f8`) and the
`.ok` `memcpy` + 16-slot `pb.pts` cleanup epilogue (`0x36c..0x4d8 -> 0x33c`) for
`PolyDecoder::from_pb` (`polyDecoderFromPbAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_intro pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_r bupd_frame_l bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open CryptoVerification.LibsignalSpqrV1 (PolyDecoder ProtoPolynomialDecoder PolynomialError)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn ptListLeBytes SortedSetSliceOwn PolyDecoderOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderFromPbAtom PolyDecoderWf PolyDecoderResOwn
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  FlatVecSliceOwn sortedSetSliceOwn_eq_flatVecSliceOwn DropSliceReady dropSliceReady_zero
  byteVecSliceOwn_to_dropSliceReady_gen hdr24_to_uninit merge_slot_uninit join_slot_bupd bupd_rest
  unpack_dropSlotReady5 cap_ofNat64_eq_zero_iff callee_saved_regs_eq mul24_cap_toNat
)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrFromPbDeps decFromPbExactCost
  mono_rest add_ofNat_bound bv_add_ofNat_add flatVecSliceOwn_reloc
  proto_dec_hdr40_to_uninit reaches_materialize_2nd
  SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans simdCalleeSaved_of_cs
)

attribute [local simp]
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30

/-! ## 1. Stack-Frame Definitions & Reclamation Helpers -/

@[expose] def polyDecoderFromPbStackNeed (allocSN deallocSN : Nat) : Nat :=
  0x220 + Nat.max allocSN (32 + deallocSN)

@[expose] def SavedRegsDecOwn (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 544#64) + 0x1d0#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo ((rb.sp - 544#64) + 0x1e0#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo ((rb.sp - 544#64) + 0x1f0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 544#64) + 0x200#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 544#64) + 0x210#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def ProtoDecFieldsOwn (pbPtr outerBuf : BitVec 64) (outerCap : Nat)
    (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8)) : SepProp :=
  (ptsToU64 pbPtr .full (BitVec.ofNat 64 outerCap) ∗ ptsToU64 (pbPtr + 8#64) .full outerBuf ∗
    ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length)) ∗
    ptsToU32 (pbPtr + 0x18#64) .full pb.ptsNeeded ∗ ptsToU32 (pbPtr + 0x1c#64) .full pb.polys ∗
    ptsToU8 (pbPtr + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
    ptsTo (pbPtr + 0x21#64) .full pad7

theorem reclaim_dec_spFrame_uninit (spFrame outPtr pbPtr outerBuf : BitVec 64)
    (hbnd : spFrame.toNat + 0x1c0 ≤ 2 ^ 64) :
    (ptsToUninit spFrame 8 ∗
      (ptsToU64 (spFrame + 8#64) .full outPtr ∗ ptsToU64 (spFrame + 16#64) .full pbPtr ∗
        ptsToU64 (spFrame + 24#64) .full outerBuf) ∗
      ptsToUninit (spFrame + 32#64) 384 ∗ ptsToUninit (spFrame + 0x1a0#64) 32) ⊢
      |==> ptsToUninit spFrame 0x1c0 := by
  have h8_bnd : (spFrame + 8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)
  have hu24 := hdr24_to_uninit (spFrame + 8#64) outPtr pbPtr outerBuf h8_bnd
  rw [bv_add_ofNat_add spFrame 8 8, bv_add_ofNat_add spFrame 8 16] at hu24
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hu24)
    (bupd_frame_r _ _))) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  rw [show spFrame + 0x1a0#64 = (spFrame + 32#64) + BitVec.ofNat 64 384 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 384 + 32 ≤ 2 ^ 64),
    show spFrame + 32#64 = (spFrame + 8#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 24 + 416 ≤ 2 ^ 64),
    show spFrame + 8#64 = spFrame + BitVec.ofNat 64 8 from rfl,
    ← ptsToUninit_add (by decide : 8 + 440 ≤ 2 ^ 64)]
  exact Entails.rfl

/-! ## 2. Shared Error & `.ok` Deallocation Tails (`0x31c..0x368`, `0x4dc..0x4f8`) -/

theorem dec_tail_dealloc_33c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (pbPtr outerBuf : BitVec 64)
    (outerCap : Nat) (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8))
    (res : Except PolynomialError PolyDecoder)
    (outPtr : BitVec 64) (physAvail slotsAvail remP remS : Nat)
    (rb rb_cur : MachineRegs) (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_bound : polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hpb_bnd : pbPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (_hc0 : outerCap ≠ 0) (hcap24 : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerBuf ≠ 0#64)
    (hp_ge : physAvail - decFromPbExactCost D.A.allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost D.A.allocSlots pb ≤ remS)
    (hx8 : rb_cur.x8 = BitVec.ofNat 64 outerCap) (hx21 : rb_cur.x21 = outerBuf)
    (hsp_c : rb_cur.sp = rb.sp - 544#64) (hsimd : SimdCalleeSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x33c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb.sp - 544#64) (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit (rb.sp - 544#64) 0x1c0 ∗ SavedRegsDecOwn rb ∗
      ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        ptsToUninit outerBuf (outerCap * 24) ∗ D.A.Block outerBuf (outerCap * 24) ∗
        PolyDecoderResOwn D.A.Block outPtr res ∗ D.A.Heap remP remS)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        (PolyDecoderResOwn D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
          D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - decFromPbExactCost D.A.allocSlots pb))) := by
  have h544 : 544 ≤ rb.sp.toNat := by unfold polyDecoderFromPbStackNeed at hsp_bound; omega
  have hrb_norm : rb_cur = { rb_cur with
      x8 := BitVec.ofNat 64 outerCap, x21 := outerBuf, sp := rb.sp - 544#64 } := by
    cases rb_cur; simp at hx8 hx21 hsp_c; subst hx8 hx21 hsp_c; rfl
  rw [hrb_norm]; clear hrb_norm
  have _hv368 := hpl.ven_dec_from_pb 0x368 (by decide)
  have hmul24 := mul24_cap_toNat hcap24
  unfold SavedRegsDecOwn; sym_steps to 0x368
  refine bupd_rest
    (StackBelow (rb.sp - 544#64) (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
      ptsToUninit (rb.sp - 544#64) 0x1c0 ∗ SavedRegsDecOwn rb ∗
      ptsToUninit outerBuf (outerCap * 24) ∗ D.A.Block outerBuf (outerCap * 24) ∗
      ptsToUninit pbPtr 0x28 ∗ PolyDecoderResOwn D.A.Block outPtr res ∗ D.A.Heap remP remS)
    (by unfold SavedRegsDecOwn ProtoDecFieldsOwn
        sep_rw [proto_dec_hdr40_to_uninit pbPtr (BitVec.ofNat 64 outerCap) outerBuf
          (BitVec.ofNat 64 pb.pts.length) pb.ptsNeeded pb.polys
          (if pb.isComplete then 1#8 else 0#8) pad7 hpad7 hpb_bnd]; sep_frame) ?_
  unfold SavedRegsDecOwn polyDecoderFromPbStackNeed; sym_stack_free
  have _ := hmul24; have _ := hsimd.cs
  sym_call (D.A.dealloc_noRefund_ok outerBuf (outerCap * 24) remP remS)
  sep_rw [D.A.Heap_mono hp_ge hs_ge]; sep_frame

theorem dec_tail_outer_free_334 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (spFrame pbPtr outerBuf : BitVec 64)
    (outerCap : Nat) (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8))
    (res : Except PolynomialError PolyDecoder)
    (outPtr : BitVec 64) (physAvail slotsAvail remP remS : Nat)
    (rb rb_cur : MachineRegs) (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_bound : polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 544#64) (hpb_bnd : pbPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hcap24 : outerCap * 24 < 2 ^ 63) (hbuf_ne : outerBuf ≠ 0#64)
    (hp_ge : physAvail - decFromPbExactCost D.A.allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost D.A.allocSlots pb ≤ remS)
    (hx20 : rb_cur.x20 = pbPtr) (hx21 : rb_cur.x21 = outerBuf)
    (hsp_c : rb_cur.sp = spFrame) (hsimd : SimdCalleeSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x334)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit spFrame 0x1c0 ∗ SavedRegsDecOwn rb ∗
      ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        (if outerCap = 0 then emp else ptsToUninit outerBuf (outerCap * 24) ∗ D.A.Block outerBuf (outerCap * 24)) ∗
        PolyDecoderResOwn D.A.Block outPtr res ∗ D.A.Heap remP remS)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        (PolyDecoderResOwn D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
          D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - decFromPbExactCost D.A.allocSlots pb))) := by
  subst hspFrame_eq
  have h544 : 544 ≤ rb.sp.toNat := by unfold polyDecoderFromPbStackNeed at hsp_bound; omega
  have hrb_norm : rb_cur = { rb_cur with x20 := pbPtr, x21 := outerBuf, sp := rb.sp - 544#64 } := by
    cases rb_cur; simp at hx20 hx21 hsp_c; subst hx20 hx21 hsp_c; rfl
  rw [hrb_norm]; clear hrb_norm
  unfold ProtoDecFieldsOwn; sym_steps; sym_branch hcbz
  · have hc0 : outerCap = 0 := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz
    subst hc0; simp only [↓reduceIte, emp_sepConj]; unfold SavedRegsDecOwn; sym_steps
    refine bupd_rest
      (StackBelow (rb.sp - 544#64) (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit (rb.sp - 544#64) 0x1c0 ∗ SavedRegsDecOwn rb ∗ ptsToUninit pbPtr 0x28 ∗
        PolyDecoderResOwn D.A.Block outPtr res ∗
        D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
          (slotsAvail - decFromPbExactCost D.A.allocSlots pb))
      (by unfold SavedRegsDecOwn
          sep_rw [proto_dec_hdr40_to_uninit pbPtr 0#64 outerBuf (BitVec.ofNat 64 pb.pts.length)
            pb.ptsNeeded pb.polys (if pb.isComplete then 1#8 else 0#8) pad7 hpad7 hpb_bnd,
            D.A.Heap_mono hp_ge hs_ge]; sep_frame) ?_
    unfold SavedRegsDecOwn polyDecoderFromPbStackNeed; sym_stack_free
    have _ := hsimd.cs; sym_ret
  · have hc0 : outerCap ≠ 0 := by rintro rfl; simp at hcbz
    simp only [hc0, ↓reduceIte]
    exact mono_rest (dec_tail_dealloc_33c D pbPtr outerBuf outerCap pb pad7 res outPtr
      physAvail slotsAvail remP remS rb _ hpl hcode
      hsp_align hsp_bound hpb_bnd hpad7 hc0 hcap24 hbuf_ne hp_ge hs_ge rfl rfl rfl
      (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) (by unfold ProtoDecFieldsOwn; sep_perm)

theorem dec_free_pb_pts_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb : MachineRegs) (spFrame pbPtr outerBuf : BitVec 64)
    (totalN remP remS stackMax : Nat)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hsp_fr_al : spFrame.toNat % 16 = 0) (hdealloc_le : D.A.freeStackNeed ≤ stackMax)
    (hbnd_tot : outerBuf.toNat + totalN * 24 ≤ 2 ^ 64) (htot63 : totalN < 2 ^ 63) :
    ∀ (n_rem k : Nat) (rb_cur : MachineRegs),
      k + (n_rem + 1) = totalN → SimdCalleeSaved rb rb_cur →
      rb_cur.x19 = (outerBuf + BitVec.ofNat 64 (k * 24)) + 8#64 →
      rb_cur.x20 = pbPtr → rb_cur.x21 = outerBuf →
      rb_cur.x24 = BitVec.ofNat 64 (n_rem + 1) → rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs, SimdCalleeSaved rb rb_done →
        rb_done.x20 = pbPtr → rb_done.x21 = outerBuf → rb_done.sp = spFrame →
        Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x334)
          (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame stackMax ∗
            ptsToUninit outerBuf (totalN * 24) ∗ D.A.Heap remP remS ∗ frameR) postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x31c)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackMax ∗ ptsToUninit outerBuf (k * 24) ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 (k * 24)) (n_rem + 1) ∗
          D.A.Heap remP remS ∗ frameR) postGoal := by
  intro n_rem; induction n_rem using Nat.strongRecOn with
  | ind n_rem ih =>
    intro k rb_cur hk_tot hsimd hx19 hx20 hx21 hx24 hsp_c hdone
    have hk1_le : k + 1 ≤ totalN := by clear hbnd_tot; omega
    have hnext_addr : (outerBuf + BitVec.ofNat 64 (k * 24)) + 24#64 =
        outerBuf + BitVec.ofNat 64 ((k + 1) * 24) := by
      rw [bv_add_ofNat_add, show k * 24 + 24 = (k + 1) * 24 by rw [Nat.add_mul, Nat.one_mul]]
    generalize hsl : outerBuf + BitVec.ofNat 64 (k * 24) = slotPtr at hx19 hnext_addr ⊢
    suffices h_at_310 : ∀ rb_j : MachineRegs, SimdCalleeSaved rb rb_j →
        rb_j.x19 = slotPtr + 8#64 → rb_j.x20 = pbPtr → rb_j.x21 = outerBuf →
        rb_j.x24 = BitVec.ofNat 64 (n_rem + 1) → rb_j.sp = spFrame →
        Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x310)
          (ctx ∗ regsOwn rb_j ∗ StackBelow spFrame stackMax ∗ ptsToUninit outerBuf ((k + 1) * 24) ∗
            DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) n_rem ∗
            D.A.Heap remP remS ∗ frameR) postGoal by
      have hrb_norm : rb_cur = { rb_cur with
          x19 := slotPtr + 8#64, x20 := pbPtr, x21 := outerBuf,
          x24 := BitVec.ofNat 64 (n_rem + 1), sp := spFrame } := by
        cases rb_cur; simp at hx19 hx20 hx21 hx24 hsp_c; subst hx19 hx20 hx21 hx24 hsp_c; rfl
      rw [hrb_norm]; clear hrb_norm
      refine mono_rest ?_ (by sep_perm : _ ⊢ StackBelow spFrame stackMax ∗ ptsToUninit outerBuf (k * 24) ∗
        DropSliceReady D.A.Block 1 slotPtr (n_rem + 1) ∗ (D.A.Heap remP remS ∗ frameR))
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 _hreq63 hne => ?_
      clear _h24 _hreq63; rw [hnext_addr]; sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
        subst hc0; simp only [↓reduceIte, emp_sepConj]
        refine bupd_rest
          (StackBelow spFrame stackMax ∗ ptsToUninit outerBuf ((k + 1) * 24) ∗
            DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) n_rem ∗
            D.A.Heap remP remS ∗ frameR)
          (by
            have hk24_le : outerBuf.toNat + (k + 1) * 24 ≤ 2 ^ 64 :=
              Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hk1_le) _) hbnd_tot
            sep_rw [merge_slot_uninit outerBuf slotPtr 0#64 bufPtr lenWord (k * 24) ((k + 1) * 24)
              hsl.symm (by rw [Nat.add_mul, Nat.one_mul]) hk24_le]; sep_frame) ?_
        exact h_at_310 _ (simdCalleeSaved_trans hsimd simdCalleeSaved_eq) rfl rfl rfl rfl rfl
      · have hc0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc0, ↓reduceIte]; have _hv32c := hpl.ven_dec_from_pb 0x32c (by decide); sym_steps
        have hcap1_toNat : (BitVec.ofNat 64 cap).toNat = cap * 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mul_one]
        have hk24_le : outerBuf.toNat + (k + 1) * 24 ≤ 2 ^ 64 :=
          Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hk1_le) _) hbnd_tot
        clear hbnd_tot; sym_call (D.A.dealloc_noRefund_ok bufPtr (cap * 1) remP remS); sym_steps to 0x310
        refine bupd_rest
          (StackBelow spFrame stackMax ∗ ptsToUninit outerBuf ((k + 1) * 24) ∗
            DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) n_rem ∗
            D.A.Heap remP remS ∗ frameR)
          (by
            sep_rw [merge_slot_uninit outerBuf slotPtr (BitVec.ofNat 64 cap) bufPtr lenWord
                (k * 24) ((k + 1) * 24) hsl.symm (by rw [Nat.add_mul, Nat.one_mul]) hk24_le]; sep_frame) ?_
        have hcs_d := ‹CalleeSavedPreserved _ _›
        exact h_at_310 _ (simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_d) simdCalleeSaved_eq)
          rfl rfl rfl rfl rfl
    intro rb_j hsimd_j hx19_j hx20_j hx21_j hx24_j hsp_j
    have hrb_j : rb_j = { rb_j with
        x19 := slotPtr + 8#64, x20 := pbPtr, x21 := outerBuf,
        x24 := BitVec.ofNat 64 (n_rem + 1), sp := spFrame } := by
      cases rb_j; simp at hx19_j hx20_j hx21_j hx24_j hsp_j; subst hx19_j hx20_j hx21_j hx24_j hsp_j; rfl
    rw [hrb_j]; clear hrb_j
    cases n_rem with
    | zero =>
      have hk1_eq : k + 1 = totalN := by clear hbnd_tot; omega
      rw [hk1_eq, dropSliceReady_zero]; clear hbnd_tot; sym_steps
      exact mono_rest (hdone _ (simdCalleeSaved_trans hsimd_j simdCalleeSaved_eq) rfl rfl rfl) (by sep_perm)
    | succ n' =>
      have hn_lt : n' + 2 < 2 ^ 64 := by clear hbnd_tot; omega
      have hsub1 : BitVec.ofNat 64 (n' + 2) - 1#64 = BitVec.ofNat 64 (n' + 1) := by
        rw [show n' + 2 = (n' + 1) + 1 by rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have hne1 : BitVec.ofNat 64 (n' + 2) ≠ 1#64 := by
        clear hbnd_tot; intro heq1; have htn := congrArg BitVec.toNat heq1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt] at htn; simp at htn
      have hadd19 : slotPtr + BitVec.ofNat 64 (8 + 24) = (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) + 8#64 := by
        rw [← hnext_addr, show BitVec.ofNat 64 (8 + 24) = 24#64 + 8#64 from rfl, ← BitVec.add_assoc]
      sym_steps; sym_branch hbeq
      · exact absurd (by simpa using hbeq) hne1
      · exact ih n' (Nat.lt_succ_self n') (k + 1) _ (by clear hbnd_tot; omega)
          (simdCalleeSaved_trans hsimd_j simdCalleeSaved_eq) hadd19 rfl rfl hsub1 rfl hdone

/-! ## 3. `.ok` `memcpy` & 16-Slot `pb.pts` Cleanup (`0x36c..0x4d8 -> 0x33c`) -/

set_option hygiene false in
local macro "prove_dec_ok_cs" : tactic =>
  `(tactic| (
    repeat (cases ‹CalleeSavedPreserved _ _›)
    constructor <;> first | rfl | (try dsimp only [rb_frame] at *; simp only [*])))

set_option hygiene false in
local macro "dec_ok_slot" offLit:num "," nextOffLit:num "," remLit:num ","
    nextPcLit:num "," venOff:num : tactic =>
  `(tactic| (
    suffices hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
        Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 $nextPcLit)
          (ctx ∗ regsOwn rb_next ∗ stackSlots ∗
            ptsToUninit outerBuf $nextOffLit ∗
            DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 $nextOffLit) $remLit ∗
            D.A.Heap remP remS ∗ tailResOwn)
          postGoal by
      intro rb_cur hcs_cur
      rw [← callee_saved_regs_eq hcs_cur]
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 _hreq63 hne => ?_
      clear _h24 _hreq63
      have hnext_addr : (outerBuf + BitVec.ofNat 64 $offLit) + 24#64 =
          outerBuf + BitVec.ofNat 64 $nextOffLit := by rw [BitVec.add_assoc]; rfl
      rw [hnext_addr]; sym_steps; sym_branch hcbz
      · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
        subst hcap0; simp only [↓reduceIte, emp_sepConj]
        refine join_slot_bupd (by prove_dec_ok_cs) hnext ?_
        have hnoff_bnd : outerBuf.toNat + $nextOffLit ≤ 2 ^ 64 :=
          Nat.le_trans (Nat.add_le_add_left (by decide : ($nextOffLit : Nat) ≤ 384) _) hbnd384
        sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 $offLit) 0#64 bufPtr lenWord
          $offLit $nextOffLit rfl (by decide) hnoff_bnd]; sep_frame
      · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hcap0, ↓reduceIte]
        have _hven := hpl.ven_dec_from_pb $venOff (by decide)
        dsimp only [stackSlots]; sym_steps
        have _hcap1 : (BitVec.ofNat 64 cap).toNat = cap * 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mul_one]
        sym_call (D.A.dealloc_noRefund_ok bufPtr (cap * 1) remP remS)
        refine join_slot_bupd (by prove_dec_ok_cs) hnext ?_
        have hnoff_bnd : outerBuf.toNat + $nextOffLit ≤ 2 ^ 64 :=
          Nat.le_trans (Nat.add_le_add_left (by decide : ($nextOffLit : Nat) ≤ 384) _) hbnd384
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 $offLit) (BitVec.ofNat 64 cap)
            bufPtr lenWord $offLit $nextOffLit rfl (by decide) hnoff_bnd]; sep_frame
    ))

private abbrev DecTailResOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (D : SpqrFromPbDeps onExit pl ctx) (rb : MachineRegs)
    (spFrame outPtr pbPtr outerBuf : BitVec 64)
    (outerCap : Nat) (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8)) (dec : PolyDecoder) : SepProp :=
  ptsToUninit spFrame 0x1c0 ∗ SavedRegsDecOwn rb ∗
  ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
  ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
  D.A.Block outerBuf (outerCap * 24) ∗ PolyDecoderResOwn D.A.Block outPtr (.ok dec)

private abbrev DecPostGoal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (D : SpqrFromPbDeps onExit pl ctx) (rb : MachineRegs)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder) (dec : PolyDecoder)
    (physAvail slotsAvail : Nat) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
    (PolyDecoderResOwn D.A.Block outPtr (.ok dec) ∗ ptsToUninit pbPtr 0x28 ∗
      D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
        (slotsAvail - decFromPbExactCost D.A.allocSlots pb))

set_option maxHeartbeats 350000 in
private theorem dec_ok_exit_tail8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_base : MachineRegs) (outPtr pbPtr outerBuf : BitVec 64)
    (outerCap : Nat) (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8))
    (dec : PolyDecoder) (physAvail slotsAvail remP remS : Nat)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_bound : polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hsp_fr_al : (rb.sp - 544#64).toNat % 16 = 0)
    (hpb_bnd : pbPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hp_ge : physAvail - decFromPbExactCost D.A.allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost D.A.allocSlots pb ≤ remS)
    (hsimd_base : SimdCalleeSaved rb rb_base) :
    let spFrame := rb.sp - 544#64
    let rb_frame : MachineRegs := { rb_base with x19 := pbPtr, x21 := outerBuf, sp := spFrame }
    let stackSlots : SepProp := StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed))
    let tailResOwn : SepProp := DecTailResOwn D rb spFrame outPtr pbPtr outerBuf outerCap pb pad7 dec
    let postGoal := DecPostGoal D rb outPtr pbPtr pb dec physAvail slotsAvail
    ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x434)
        (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit outerBuf 192 ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 192) 8 ∗
          D.A.Heap remP remS ∗ tailResOwn) postGoal := by
  intro spFrame rb_frame stackSlots tailResOwn postGoal
  have hbnd384 : outerBuf.toNat + 384 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hle16) _) hbuf_bnd
  have hdealloc_le : D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_trans (Nat.le_add_left _ 32) (Nat.le_max_right _ _)
  dec_ok_slot 192, 216, 7, 0x448, 0x444
  dec_ok_slot 216, 240, 6, 0x45c, 0x458
  dec_ok_slot 240, 264, 5, 0x470, 0x46c
  dec_ok_slot 264, 288, 4, 0x484, 0x480
  dec_ok_slot 288, 312, 3, 0x498, 0x494
  dec_ok_slot 312, 336, 2, 0x4ac, 0x4a8
  dec_ok_slot 336, 360, 1, 0x4c0, 0x4bc
  dec_ok_slot 360, 384, 0, 0x4d4, 0x4d0
  intro rb_end hcs_end
  rw [← callee_saved_regs_eq hcs_end, dropSliceReady_zero]
  dsimp only [stackSlots, tailResOwn, DecTailResOwn, ProtoDecFieldsOwn, spFrame]
  have hmerge_outer : (ptsToUninit outerBuf 384 ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24)) =
      ptsToUninit outerBuf (outerCap * 24) := by
    have hsum : 384 + (outerCap - 16) * 24 = outerCap * 24 := by
      have : 16 * 24 + (outerCap - 16) * 24 = outerCap * 24 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hle16]
      exact this
    rw [← ptsToUninit_add (by rw [hsum]; exact Nat.le_trans (Nat.le_add_left _ _) hbuf_bnd), hsum]
  sym_steps; sym_branch hcbnz
  · have hc_ne : outerCap ≠ 0 := by omega
    refine mono_rest (dec_tail_dealloc_33c D pbPtr outerBuf outerCap pb pad7 (.ok dec) outPtr
      physAvail slotsAvail remP remS rb _ hpl hcode
      hsp_align hsp_bound hpb_bnd hpad7 hc_ne hcap24 hbuf_ne hp_ge hs_ge rfl rfl rfl
      (simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_base hcs_end) simdCalleeSaved_eq)) ?_
    rw [← hmerge_outer]; unfold ProtoDecFieldsOwn; sep_perm
  · exfalso
    have hc0 : outerCap = 0 := by
      rw [bne_eq_false_iff_eq] at hcbnz
      have ht := congrArg BitVec.toNat hcbnz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outerCap < 2 ^ 64)] at ht; exact ht
    omega

set_option maxHeartbeats 300000 in
private theorem dec_ok_exit_mid5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_base : MachineRegs) (outPtr pbPtr outerBuf : BitVec 64)
    (outerCap : Nat) (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8))
    (dec : PolyDecoder) (physAvail slotsAvail remP remS : Nat)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_bound : polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hsp_fr_al : (rb.sp - 544#64).toNat % 16 = 0)
    (hpb_bnd : pbPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hp_ge : physAvail - decFromPbExactCost D.A.allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost D.A.allocSlots pb ≤ remS)
    (hsimd_base : SimdCalleeSaved rb rb_base) :
    let spFrame := rb.sp - 544#64
    let rb_frame : MachineRegs := { rb_base with x19 := pbPtr, x21 := outerBuf, sp := spFrame }
    let stackSlots : SepProp := StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed))
    let tailResOwn : SepProp := DecTailResOwn D rb spFrame outPtr pbPtr outerBuf outerCap pb pad7 dec
    let postGoal := DecPostGoal D rb outPtr pbPtr pb dec physAvail slotsAvail
    ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x3d0)
        (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit outerBuf 72 ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 72) 13 ∗
          D.A.Heap remP remS ∗ tailResOwn) postGoal := by
  intro spFrame rb_frame stackSlots tailResOwn postGoal
  have hbnd384 : outerBuf.toNat + 384 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hle16) _) hbuf_bnd
  have hdealloc_le : D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_trans (Nat.le_add_left _ 32) (Nat.le_max_right _ _)
  dec_ok_slot 72, 96, 12, 0x3e4, 0x3e0
  dec_ok_slot 96, 120, 11, 0x3f8, 0x3f4
  dec_ok_slot 120, 144, 10, 0x40c, 0x408
  dec_ok_slot 144, 168, 9, 0x420, 0x41c
  dec_ok_slot 168, 192, 8, 0x434, 0x430
  exact dec_ok_exit_tail8 D rb rb_base outPtr pbPtr outerBuf outerCap pb pad7 dec
    physAvail slotsAvail remP remS hpl hcode
    hsp_align hsp_bound hsp_fr_al hpb_bnd hpad7 hle16 hcap24 hbuf_ne hbuf_bnd hp_ge hs_ge hsimd_base

set_option maxHeartbeats 380000 in
theorem dec_ok_exit_36c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_cur : MachineRegs) (spFrame outPtr pbPtr outerBuf : BitVec 64)
    (outerCap : Nat) (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8))
    (dec : PolyDecoder) (physAvail slotsAvail remP remS : Nat)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_bound : polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 544#64) (hsp_fr_al : spFrame.toNat % 16 = 0)
    (hsp_fr_bnd : spFrame.toNat + 0x1c0 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpb_bnd : pbPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hpb16 : pb.pts.length = 16) (hdec_pts16 : dec.pts.length = 16)
    (hdec_need : dec.ptsNeeded = pb.ptsNeeded.toNat) (hdec_comp : dec.isComplete = pb.isComplete)
    (hwf_dec : PolyDecoderWf dec)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64)
    (hp_ge : physAvail - decFromPbExactCost D.A.allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - decFromPbExactCost D.A.allocSlots pb ≤ remS)
    (hx21 : rb_cur.x21 = outerBuf) (hsp_c : rb_cur.sp = spFrame) (hsimd : SimdCalleeSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x36c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        (ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
          ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
          SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full dec.pts ∗
          ptsToUninit (spFrame + 0x1a0#64) 32) ∗
        SavedRegsDecOwn rb ∗ ptsToUninit outPtr 0x190 ∗
      ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        (SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
          D.A.Block outerBuf (outerCap * 24)) ∗
        D.A.Heap remP remS)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        (PolyDecoderResOwn D.A.Block outPtr (.ok dec) ∗ ptsToUninit pbPtr 0x28 ∗
          D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - decFromPbExactCost D.A.allocSlots pb))) := by
  subst hspFrame_eq
  set spFrame := rb.sp - 544#64
  have hbnd384 : outerBuf.toNat + 384 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hle16) _) hbuf_bnd
  have hdealloc_le : D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_trans (Nat.le_add_left _ 32) (Nat.le_max_right _ _)
  have hsp32_bnd : (spFrame + 32#64).toNat + 384 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 32) (n2 := 384) (by omega)
  set bss := dec.pts.map fun s => ptListLeBytes s.vec
  have hbss16 : bss.length = 16 := by simp [bss, hdec_pts16]
  rw [sortedSetSliceOwn_eq_flatVecSliceOwn]
  have hreloc := flatVecSliceOwn_reloc (block := D.A.Block) (elemSize := 4) (elemAlign := 2)
    bss (spFrame + 32#64) (by rw [hbss16]; exact hsp32_bnd)
  refine mono_rest ?_ (by
    sep_rw [hreloc]
    sep_perm : _ ⊢ (∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
      ⌜hdrBs.length = 24 * bss.length ∧
        (∀ dst : BitVec 64, dst.toNat + 24 * bss.length ≤ 2 ^ 64 →
          (ptsTo dst .full hdrBs ∗ H) ⊢ FlatVecSliceOwn D.A.Block 4 2 dst bss)⌝ ∗
      ptsTo (spFrame + 32#64) .full hdrBs ∗ H) ∗
      (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
        ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
        ptsToUninit (spFrame + 0x1a0#64) 32 ∗ SavedRegsDecOwn rb ∗ ptsToUninit outPtr 0x190 ∗
      ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
        D.A.Block outerBuf (outerCap * 24) ∗ D.A.Heap remP remS))
  have hfront_ex : ∀ (P R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x36c)
        (P ∗ (ctx ∗ regsOwn rb_cur ∗ R)) post →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x36c)
        (ctx ∗ regsOwn rb_cur ∗ (P ∗ R)) post :=
    fun _ _ _ h => Reaches.mono_pre (by sep_perm) h
  apply hfront_ex; clear hfront_ex
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun hdrBs => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
  rw [sepConj_assoc, sepConj_assoc]; refine Reaches.pure_left fun ⟨hhdr_len, hrec⟩ => ?_
  rw [hbss16] at hhdr_len hrec
  have hpair_sp8 : (ptsToU64 (spFrame + 8#64) .full outPtr ∗ ptsToU64 (spFrame + 16#64) .full pbPtr) =
      ptsTo (spFrame + 8#64) .full (leBytes64 outPtr ++ leBytes64 pbPtr) := by
    unfold ptsToU64
    rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 outPtr).length = 8#64 from rfl,
      bv_add_ofNat_add spFrame 8 8]
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 384 ∗ ptsToUninit (outPtr + 0x180#64) 16) := by
    change ptsToUninit outPtr (384 + 16) = _
    exact ptsToUninit_add (addr := outPtr) (m := 384) (n := 16) (by decide)
  refine Reaches.mono_pre (by
    rw [← sepConj_assoc (ptsToU64 (spFrame + 8#64) _ _), hpair_sp8, hout_split]
    sep_perm : _ ⊢ (ctx ∗ regsOwn rb_cur) ∗ ptsToUninit (outPtr + 0x180#64) 16 ∗
      (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit outPtr 384 ∗ ptsTo (spFrame + 32#64) .full hdrBs ∗ H ∗
        ptsToUninit spFrame 8 ∗ ptsTo (spFrame + 8#64) .full (leBytes64 outPtr ++ leBytes64 pbPtr) ∗
        ptsToU64 (spFrame + 24#64) .full outerBuf ∗ ptsToUninit (spFrame + 0x1a0#64) 32 ∗
        SavedRegsDecOwn rb ∗
      ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
        SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
        ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
        D.A.Block outerBuf (outerCap * 24) ∗ D.A.Heap remP remS)) ?_
  refine reaches_materialize_2nd (outPtr + 0x180#64) 16 fun tail16 htail16 => ?_
  rw [sepConj_assoc ctx]
  refine bupd_rest
    (ptsTo (outPtr + 0x180#64) .full tail16 ∗
      StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
      ptsToUninit outPtr 384 ∗ ptsTo (spFrame + 32#64) .full hdrBs ∗ H ∗
      ptsToUninit spFrame 8 ∗ ptsTo (spFrame + 8#64) .full (leBytes64 outPtr ++ leBytes64 pbPtr) ∗
      ptsToU64 (spFrame + 24#64) .full outerBuf ∗ ptsToUninit (spFrame + 0x1a0#64) 32 ∗
      SavedRegsDecOwn rb ∗
      ((ptsToU64 pbPtr .full (BitVec.ofNat 64 outerCap) ∗ ptsToU64 (pbPtr + 8#64) .full outerBuf ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length)) ∗
        ptsToU32 (pbPtr + 0x18#64) .full pb.ptsNeeded ∗ ptsToU32 (pbPtr + 0x1c#64) .full pb.polys ∗
        ptsToU8 (pbPtr + 0x20#64) .full (if pb.isComplete then 1#8 else 0#8) ∗
        ptsTo (pbPtr + 0x21#64) .full pad7) ∗
      ptsToUninit outerBuf 0 ∗ DropSliceReady D.A.Block 1 outerBuf 16 ∗
      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
      D.A.Block outerBuf (outerCap * 24) ∗ D.A.Heap remP remS)
    (by
      dsimp only [ProtoDecFieldsOwn]
      rw [ptsToUninit_zero outerBuf, ← hpb16]
      sep_rw [byteVecSliceOwn_to_dropSliceReady_gen D.A.Block outerBuf pb.pts]; sep_frame) ?_
  have hrb_norm : rb_cur = { rb_cur with x21 := outerBuf, sp := spFrame } := by
    cases rb_cur; simp at hx21 hsp_c; subst hx21 hsp_c; rfl
  rw [hrb_norm]; clear hrb_norm
  have _hv384 := hpl.ven_dec_from_pb 0x384 (by decide)
  sym_steps
  have _hmc_len : hdrBs.length = (384#64 : BitVec 64).toNat := hhdr_len
  have _hmc_dst : outPtr.toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
    change outPtr.toNat + 384 ≤ _; omega
  have _hmc_src : (spFrame + 32#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 := hsp32_bnd
  sym_call (D.memcpy_ok .full hdrBs)
  have hcs_mc := ‹CalleeSavedPreserved _ _›
  have hsimd_mc := simdCalleeSaved_of_cs hsimd hcs_mc
  rw [← sepConj_assoc (StackBelow _ _), ← sepConj_assoc (StackBelow _ _ ∗ _)]
  refine reaches_pull_pure_4 fun _ => ?_
  rw [sepConj_assoc (StackBelow _ _ ∗ _), sepConj_assoc (StackBelow _ _)]
  have ht8 : (tail16.take 8).length = 8 := List.length_take_of_le (by omega)
  have ht1 : ((tail16.drop 8).take 1).length = 1 := List.length_take_of_le (by simp [htail16])
  have ht7 : (tail16.drop 9).length = 7 := by simp [htail16]
  have htail16_split : ptsTo (outPtr + 0x180#64) .full tail16 =
      (ptsTo (outPtr + 0x180#64) .full (tail16.take 8) ∗
        ptsTo (outPtr + 0x188#64) .full ((tail16.drop 8).take 1) ∗
        ptsTo (outPtr + 0x189#64) .full (tail16.drop 9)) := by
    conv_lhs => rw [← List.take_append_drop 8 tail16, ← List.take_append_drop 1 (tail16.drop 8)]
    rw [List.drop_drop, ptsTo_append (by simp [ht8, ht1, ht7]), ht8,
      show outPtr + 0x180#64 + 8#64 = outPtr + 0x188#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_append (by simp [ht1, ht7]), ht1,
      show outPtr + 0x188#64 + 1#64 = outPtr + 0x189#64 by rw [BitVec.add_assoc]; rfl]
  rw [htail16_split, ← hpair_sp8]
  set postGoal := DecPostGoal D rb outPtr pbPtr pb dec physAvail slotsAvail
  set pbAndTailOwn : SepProp :=
    SavedRegsDecOwn rb ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
    ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
    D.A.Block outerBuf (outerCap * 24)
  -- Assemble `PolyDecoderResOwn D.A.Block outPtr (.ok dec)` helper after `38c..390` stores:
  have hneed_eq : BitVec.zeroExtend 64 pb.ptsNeeded = BitVec.ofNat 64 dec.ptsNeeded := by
    rw [hdec_need]; apply BitVec.eq_of_toNat_eq; simp
  have hcomp_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (if pb.isComplete then 1#8 else 0#8)) =
      (if dec.isComplete then 1#8 else 0#8) := by rw [hdec_comp]; cases pb.isComplete <;> rfl
  have hfold_res : (ptsTo outPtr .full hdrBs ∗ H ∗
      ptsTo (outPtr + 0x180#64) .full (leBytes64 (BitVec.zeroExtend 64 pb.ptsNeeded)) ∗
      ptsTo (outPtr + 0x188#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (if pb.isComplete then 1#8 else 0#8))] ∗
      ptsTo (outPtr + 0x189#64) .full (tail16.drop 9)) ⊢
      PolyDecoderResOwn D.A.Block outPtr (.ok dec) := by
    dsimp only [PolyDecoderResOwn]
    have hslice : (ptsTo outPtr .full hdrBs ∗ H) ⊢ SortedSetSliceOwn D.A.Block outPtr .full dec.pts := by
      rw [sortedSetSliceOwn_eq_flatVecSliceOwn]; exact hrec outPtr (by omega)
    have hown : (SortedSetSliceOwn D.A.Block outPtr .full dec.pts ∗
        ptsTo (outPtr + 0x180#64) .full (leBytes64 (BitVec.zeroExtend 64 pb.ptsNeeded)) ∗
        ptsTo (outPtr + 0x188#64) .full
          [BitVec.truncate 8 (BitVec.zeroExtend 64 (if pb.isComplete then 1#8 else 0#8))] ∗
        ptsTo (outPtr + 0x189#64) .full (tail16.drop 9)) ⊢
        PolyDecoderOwn D.A.Block outPtr .full dec := by
      unfold PolyDecoderOwn
      refine Entails.trans ?_ (sepExists_intro _ (tail16.drop 9))
      refine pure_sepConj_intro_left ⟨hout_bnd, hdec_pts16,
        by rw [hdec_need]; exact Nat.lt_trans pb.ptsNeeded.isLt (by decide : (2 ^ 32 : Nat) < 2 ^ 64), ht7⟩ ?_
      change _ ⊢ SortedSetSliceOwn D.A.Block outPtr .full dec.pts ∗
        ptsTo (outPtr + 0x180#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) ∗
        ptsTo (outPtr + 0x188#64) .full [if dec.isComplete then 1#8 else 0#8] ∗
        ptsTo (outPtr + 0x189#64) .full (tail16.drop 9)
      rw [hneed_eq, hcomp_eq]; sep_cancel
    exact Entails.trans (by rw [← sepConj_assoc (ptsTo outPtr _ _)]; sep_perm)
      (Entails.trans (sepConj_mono_left _ hslice)
        (Entails.trans hown (Entails.trans (Entails.of_eq (emp_sepConj _).symm)
          (Entails.trans (sepConj_mono_left _ (pure_intro hwf_dec)) (by sep_perm)))))
  let stackSlots : SepProp := StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed))
  let spLiveOwn : SepProp :=
    ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
    ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
    ptsTo (spFrame + 32#64) .full hdrBs ∗ ptsToUninit (spFrame + 0x1a0#64) 32
  -- Slot 0 (`0x388..0x3a4`, also stores `ptsNeeded` and `isComplete` at `outPtr + 0x180..0x189`):
  suffices hslot1 : ∀ rb1 : MachineRegs, rb1.x21 = outerBuf → rb1.sp = spFrame →
      SimdCalleeSaved rb rb1 →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x3a4)
        (ctx ∗ regsOwn rb1 ∗ stackSlots ∗ ptsToUninit outerBuf 24 ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 24) 15 ∗
          D.A.Heap remP remS ∗ spLiveOwn ∗ pbAndTailOwn ∗ PolyDecoderResOwn D.A.Block outPtr (.ok dec))
        postGoal by
    refine mono_rest ?_ (by
      dsimp only [stackSlots, spLiveOwn, pbAndTailOwn, ProtoDecFieldsOwn]
      sep_perm : _ ⊢ stackSlots ∗ ptsToUninit outerBuf 0 ∗ DropSliceReady D.A.Block 1 outerBuf 16 ∗
        (D.A.Heap remP remS ∗ spLiveOwn ∗ pbAndTailOwn ∗
          ptsTo outPtr .full hdrBs ∗ H ∗
          ptsTo (outPtr + 0x180#64) .full (tail16.take 8) ∗
          ptsTo (outPtr + 0x188#64) .full ((tail16.drop 8).take 1) ∗
          ptsTo (outPtr + 0x189#64) .full (tail16.drop 9)))
    refine unpack_dropSlotReady5 fun cap0 buf0 lw0 _ hcap0_63 _ hne0 => ?_
    have hcs_sp_mc : _ = spFrame := hcs_mc.sp_eq; have hcs21_mc : _ = outerBuf := hcs_mc.x21_eq
    have hcs22_mc : _ = outPtr := hcs_mc.x22_eq
    have hcs19_mc : _ = BitVec.zeroExtend 64 pb.ptsNeeded := hcs_mc.x19_eq
    have hcs20_mc : _ = BitVec.zeroExtend 64 (if pb.isComplete then 1#8 else 0#8) := hcs_mc.x20_eq
    sym_steps; sym_branch hcbz0
    · have hc0 : cap0 = 0 := (cap_ofNat64_eq_zero_iff hcap0_63).mp hcbz0
      subst hc0; simp only [↓reduceIte, emp_sepConj]
      refine bupd_rest
        (stackSlots ∗ ptsToUninit outerBuf 24 ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 24) 15 ∗
          D.A.Heap remP remS ∗ spLiveOwn ∗ pbAndTailOwn ∗ PolyDecoderResOwn D.A.Block outPtr (.ok dec))
        (by
          sep_rw [merge_slot_uninit outerBuf outerBuf 0#64 buf0 lw0 0 24 (by simp) rfl
            (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 384) _) hbnd384),
            Entails.trans hfold_res (bupd_intro _)]; sep_frame) ?_
      exact hslot1 _ rfl rfl (simdCalleeSaved_trans hsimd_mc simdCalleeSaved_eq)
    · have hc0 : cap0 ≠ 0 := by rintro rfl; simp at hcbz0
      simp only [hc0, ↓reduceIte]
      have _hv3a0 := hpl.ven_dec_from_pb 0x3a0 (by decide)
      dsimp only [stackSlots]; sym_steps
      have _hc1 : (BitVec.ofNat 64 cap0).toNat = cap0 * 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap0 < 2 ^ 64), Nat.mul_one]
      sym_call (D.A.dealloc_noRefund_ok buf0 (cap0 * 1) remP remS)
      have hcs_d0 := ‹CalleeSavedPreserved _ _›
      refine bupd_rest
        (stackSlots ∗ ptsToUninit outerBuf 24 ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 24) 15 ∗
          D.A.Heap remP remS ∗ spLiveOwn ∗ pbAndTailOwn ∗ PolyDecoderResOwn D.A.Block outPtr (.ok dec))
        (by
          dsimp only [stackSlots]
          sep_rw [merge_slot_uninit outerBuf outerBuf (BitVec.ofNat 64 cap0) buf0 lw0 0 24 (by simp) rfl
              (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 384) _) hbnd384),
            Entails.trans hfold_res (bupd_intro _)]; sep_frame) ?_
      exact hslot1 _ rfl rfl (simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_mc hcs_d0) simdCalleeSaved_eq)
  -- Slot 1 (`0x3a4..0x3b8`):
  suffices hslot2 : ∀ rb2 : MachineRegs, rb2.x21 = outerBuf → rb2.sp = spFrame →
      SimdCalleeSaved rb rb2 →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x3b8)
        (ctx ∗ regsOwn rb2 ∗ stackSlots ∗ ptsToUninit outerBuf 48 ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 48) 14 ∗
          D.A.Heap remP remS ∗ spLiveOwn ∗ pbAndTailOwn ∗ PolyDecoderResOwn D.A.Block outPtr (.ok dec))
        postGoal by
    intro rb1 h21_1 hsp_1 hsimd_1
    have hn1 : rb1 = { rb1 with x21 := outerBuf, sp := spFrame } := by
      cases rb1; simp at h21_1 hsp_1; subst h21_1 hsp_1; rfl
    rw [hn1]; clear hn1
    refine unpack_dropSlotReady5 fun cap1 buf1 lw1 _ hcap1_63 _ hne1 => ?_
    rw [show (outerBuf + BitVec.ofNat 64 24) + 24#64 = outerBuf + BitVec.ofNat 64 48 by
      rw [BitVec.add_assoc]; rfl]
    sym_steps; sym_branch hcbz1
    · have hc1 : cap1 = 0 := (cap_ofNat64_eq_zero_iff hcap1_63).mp hcbz1
      subst hc1; simp only [↓reduceIte, emp_sepConj]
      refine bupd_rest
        (stackSlots ∗ ptsToUninit outerBuf 48 ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 48) 14 ∗
          D.A.Heap remP remS ∗ spLiveOwn ∗ pbAndTailOwn ∗ PolyDecoderResOwn D.A.Block outPtr (.ok dec))
        (by
          sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 24) 0#64 buf1 lw1 24 48 rfl
            (by decide) (Nat.le_trans (Nat.add_le_add_left (by decide : 48 ≤ 384) _) hbnd384)]; sep_frame) ?_
      exact hslot2 _ rfl rfl (simdCalleeSaved_trans hsimd_1 simdCalleeSaved_eq)
    · have hc1 : cap1 ≠ 0 := by rintro rfl; simp at hcbz1
      simp only [hc1, ↓reduceIte]
      have _hv3b4 := hpl.ven_dec_from_pb 0x3b4 (by decide)
      dsimp only [stackSlots]; sym_steps
      have _hc1n : (BitVec.ofNat 64 cap1).toNat = cap1 * 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap1 < 2 ^ 64), Nat.mul_one]
      sym_call (D.A.dealloc_noRefund_ok buf1 (cap1 * 1) remP remS)
      have hcs_d1 := ‹CalleeSavedPreserved _ _›
      refine bupd_rest
        (stackSlots ∗ ptsToUninit outerBuf 48 ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 48) 14 ∗
          D.A.Heap remP remS ∗ spLiveOwn ∗ pbAndTailOwn ∗ PolyDecoderResOwn D.A.Block outPtr (.ok dec))
        (by
          dsimp only [stackSlots]
          sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 24) (BitVec.ofNat 64 cap1)
              buf1 lw1 24 48 rfl (by decide)
              (Nat.le_trans (Nat.add_le_add_left (by decide : 48 ≤ 384) _) hbnd384)]; sep_frame) ?_
      exact hslot2 _ rfl rfl (simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_1 hcs_d1) simdCalleeSaved_eq)
  -- Slot 2 (`0x3b8..0x3d0`, loads `x19 := pbPtr` and reclaims `spFrame` into `ptsToUninit spFrame 0x1c0`):
  intro rb2 h21_2 hsp_2 hsimd_2
  let rb_frame : MachineRegs := { rb2 with x19 := pbPtr, x21 := outerBuf, sp := spFrame }
  let tailResOwn : SepProp := DecTailResOwn D rb spFrame outPtr pbPtr outerBuf outerCap pb pad7 dec
  have hslot3 := dec_ok_exit_mid5 D rb rb2 outPtr pbPtr outerBuf outerCap pb pad7 dec
    physAvail slotsAvail remP remS hpl hcode
    hsp_align hsp_bound hsp_fr_al hpb_bnd hpad7 hle16 hcap24 hbuf_ne hbuf_bnd hp_ge hs_ge hsimd_2
  have hn2 : rb2 = { rb2 with x21 := outerBuf, sp := spFrame } := by
    cases rb2; simp at h21_2 hsp_2; subst h21_2 hsp_2; rfl
  rw [hn2]; clear hn2
  refine unpack_dropSlotReady5 fun cap2 buf2 lw2 _ hcap2_63 _ hne2 => ?_
  rw [show (outerBuf + BitVec.ofNat 64 48) + 24#64 = outerBuf + BitVec.ofNat 64 72 by
    rw [BitVec.add_assoc]; rfl]
  dsimp only [spLiveOwn]
  sym_steps; sym_branch hcbz2
  · have hc2 : cap2 = 0 := (cap_ofNat64_eq_zero_iff hcap2_63).mp hcbz2
    subst hc2; simp only [↓reduceIte, emp_sepConj]
    refine join_slot_bupd (by constructor <;> rfl) hslot3 ?_
    dsimp only [tailResOwn, DecTailResOwn, pbAndTailOwn]
    have hu384 : ptsTo (spFrame + 32#64) .full hdrBs ⊢ |==> ptsToUninit (spFrame + 32#64) 384 := by
      simpa [hhdr_len] using ptsTo_uninit_of_full (spFrame + 32#64) hdrBs
    sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 48) 0#64 buf2 lw2 48 72 rfl
        (by decide) (Nat.le_trans (Nat.add_le_add_left (by decide : 72 ≤ 384) _) hbnd384),
      hu384, reclaim_dec_spFrame_uninit spFrame outPtr pbPtr outerBuf hsp_fr_bnd]; sep_frame
  · have hc2 : cap2 ≠ 0 := by rintro rfl; simp at hcbz2
    simp only [hc2, ↓reduceIte]
    have _hv3cc := hpl.ven_dec_from_pb 0x3cc (by decide)
    dsimp only [stackSlots]; sym_steps
    have _hc2n : (BitVec.ofNat 64 cap2).toNat = cap2 * 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap2 < 2 ^ 64), Nat.mul_one]
    sym_call (D.A.dealloc_noRefund_ok buf2 (cap2 * 1) remP remS)
    refine join_slot_bupd (by prove_dec_ok_cs) hslot3 ?_
    dsimp only [stackSlots, tailResOwn, DecTailResOwn, pbAndTailOwn]
    have hu384 : ptsTo (spFrame + 32#64) .full hdrBs ⊢ |==> ptsToUninit (spFrame + 32#64) 384 := by
      simpa [hhdr_len] using ptsTo_uninit_of_full (spFrame + 32#64) hdrBs
    sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 48) (BitVec.ofNat 64 cap2)
        buf2 lw2 48 72 rfl (by decide)
        (Nat.le_trans (Nat.add_le_add_left (by decide : 72 ≤ 384) _) hbnd384),
      hu384, reclaim_dec_spFrame_uninit spFrame outPtr pbPtr outerBuf hsp_fr_bnd]; sep_frame

end LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit
