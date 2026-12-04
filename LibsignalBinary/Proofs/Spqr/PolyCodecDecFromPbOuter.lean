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
public import LibsignalBinary.Proofs.Spqr.PolyDrop16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::from_pb` 16-Bucket Outer Loop (`PolyCodecDecFromPbOuter`)

Proves the 16-bucket outer deserialization loop (`0xcc..0x2c4 -> 0xac..0xc8`) and aligned/unaligned
error exits (`0x2e4..0x30c`) for `PolyDecoder::from_pb` (`polyDecoderFromPbAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbOuter

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
  bupd_intro ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open Carbon.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  optAllocCost
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt SortedSetPt PolyDecoder ProtoPolynomialDecoder PolynomialError u16FromBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrFlatVecOwn SpqrByteVecOwn SpqrByteVecSliceOwn
  ptListLeBytes ptListLeBytes_length SortedSetPtOwn SortedSetSliceOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGlueSortedSet16Atom polyDecoderFromPbAtom
  SortedSetPtWf PolyDecoderWf polyErrorByte PolyDecoderErrOwn PolyDecoderResOwn ptListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  sortedSetSliceOwn_eq_flatVecSliceOwn
  DropSliceReady byteVecSliceOwn_to_dropSliceReady_gen bupd_rest cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (drop_glue_sorted_set16_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrFromPbDeps
  pushChunksExact4Val pushChunksExact4Val_wf decodeDecoderPbPtsVal
  optAllocPhys decFromPbPhysCost decFromPbExactCost PolyDecFromPbMaxOk
  req_le_max_of_cost mono_rest add_ofNat_bound bv_add_ofNat_add
  flatVecSliceOwn_append byteVecSliceOwn_append flatVecOwn_reloc sortedSetPt_push_len_le
  SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans simdCalleeSaved_of_cs
  ZeroHdr24SliceOwn zeroHdr24SliceOwn_to_sortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbLoop (DecBufState dec_inner_chunk_loop)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit (
  polyDecoderFromPbStackNeed SavedRegsDecOwn ProtoDecFieldsOwn
  reclaim_dec_spFrame_uninit dec_tail_outer_free_334 dec_free_pb_pts_loop dec_ok_exit_36c
)

attribute [local simp]
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30

/-! ## 1. Pure & Error-Layout Helpers -/

theorem sortedSetSliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (xs ys : List SortedSetPt) (basePtr : BitVec 64) :
    SortedSetSliceOwn block basePtr .full (xs ++ ys) =
      (SortedSetSliceOwn block basePtr .full xs ∗
        SortedSetSliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 24)) .full ys) := by
  rw [sortedSetSliceOwn_eq_flatVecSliceOwn, List.map_append, flatVecSliceOwn_append,
    List.length_map, ← sortedSetSliceOwn_eq_flatVecSliceOwn, ← sortedSetSliceOwn_eq_flatVecSliceOwn]

private theorem pushChunksExact4Val_len_le :
    ∀ (bs : List (BitVec 8)) (v : SortedSetPt),
      (pushChunksExact4Val bs v).vec.length ≤ v.vec.length + bs.length / 4
  | [], _ => by simp [pushChunksExact4Val]
  | [_], _ => by simp [pushChunksExact4Val]
  | [_, _], _ => by simp [pushChunksExact4Val]
  | [_, _, _], _ => by simp [pushChunksExact4Val]
  | b0 :: b1 :: b2 :: b3 :: rest, v => by
    dsimp only [pushChunksExact4Val]
    set pt : Pt := { x := GF16.new (u16FromBeBytes b0 b1), y := GF16.new (u16FromBeBytes b2 b3) }
    have hstep := sortedSetPt_push_len_le v pt
    have hrec := pushChunksExact4Val_len_le rest (v.push pt).1
    simp only [List.length_cons]; omega

private theorem take_succ_split {α : Type} {xs : List α} {i : Nat} {x : α} {tail : List α}
    (hi : i ≤ xs.length) (h : xs = xs.take i ++ (x :: tail)) :
    xs = xs.take (i + 1) ++ tail := by
  have hlen : (xs.take i).length = i := List.length_take_of_le hi
  have htk : xs.take (i + 1) = xs.take i ++ [x] := by
    conv_lhs => rw [h]
    rw [show i + 1 = (xs.take i).length + 1 by omega, List.take_append,
      List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl
  rw [htk, List.append_assoc]; exact h

private theorem and3_eq_mod4 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 3#64 = BitVec.ofNat 64 (n % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n % 4 < 2 ^ 64),
    show 3 % 2 ^ 64 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem and_neg4_of_mul4 {n : Nat} (_hn : n * 4 < 2 ^ 64) :
    BitVec.ofNat 64 (n * 4) &&& 0xfffffffffffffffc#64 = BitVec.ofNat 64 (n * 4) := by
  have hmask : ∀ j < 64, 2 ≤ j → (0xfffffffffffffffc#64 : BitVec 64).getLsbD j = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and]
  by_cases hj2 : 2 ≤ j
  · simp [hmask j hj hj2]
  · have h0 : (BitVec.ofNat 64 (n * 4)).getLsbD j = false := by
      rw [BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp <;> omega
    simp [h0]

private theorem lsr2_of_mul4 {n : Nat} (hn : n * 4 < 2 ^ 64) :
    (BitVec.ofNat 64 (n * 4)) >>> 2 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, show n * 4 / 2 ^ 2 = n by omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem fold_dec_err_own (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (hbnd : outPtr.toNat + 0x190 ≤ 2 ^ 64) :
    (ptsTo outPtr .full (leBytes64 (-1#64)) ∗
      ptsTo (outPtr + 8#64) .full [2#8] ∗
      ptsToUninit (outPtr + 9#64) (0x190 - 9)) ⊢
      PolyDecoderResOwn block outPtr (.error .serializationInvalid) := by
  dsimp only [PolyDecoderResOwn, PolyDecoderErrOwn, polyErrorByte]
  rw [show (-1#64 : BitVec 64) = vecNoneNicheWord by decide]
  exact pure_sepConj_intro_left hbnd (by unfold ptsToU64 ptsToU8; sep_cancel)

theorem cost_phys_le_max {pb : ProtoPolynomialDecoder} {physAvail : Nat}
    (hcost : decFromPbPhysCost pb ≤ physAvail)
    (hmax : PolyDecFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) :
    ∀ bs ∈ pb.pts, bs.length ≤ MAX_MALLOC_REQ := by
  intro bs hbs
  rcases hmax with hall | hpa
  · exact hall bs hbs
  · by_cases h0 : bs.length = 0
    · omega
    · have hle_sum : optAllocPhys bs.length ≤ decFromPbPhysCost pb :=
        List.le_sum_of_mem (List.mem_map_of_mem hbs)
      unfold optAllocPhys at hle_sum; simp only [h0, ↓reduceIte] at hle_sum
      exact req_le_max_of_cost (Nat.le_trans hle_sum hcost) (Or.inr hpa)

/-! ## 2. Outer 16-Bucket Loop (`0xcc..0x2c4 -> 0xac..0xc8`) -/

set_option maxHeartbeats 400000 in
theorem dec_outer_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb : MachineRegs) (spFrame outPtr pbPtr outerBuf : BitVec 64)
    (outerCap : Nat) (pb : ProtoPolynomialDecoder) (pad7 : List (BitVec 8))
    (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl)
    (hcode_s16 : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_bound : polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 544#64) (hsp_fr_al : spFrame.toNat % 16 = 0)
    (hsp_fr_bnd : spFrame.toNat + 0x1c0 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64) (hpb_bnd : pbPtr.toNat + 0x28 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hpb16 : pb.pts.length = 16)
    (hall_max : ∀ bs ∈ pb.pts, bs.length ≤ D.A.maxReq)
    (hle16 : 16 ≤ outerCap) (hcap24 : outerCap * 24 < 2 ^ 63)
    (hbuf_ne : outerBuf ≠ 0#64) (hbuf_bnd : outerBuf.toNat + outerCap * 24 ≤ 2 ^ 64) :
    ∀ (r_rem i : Nat) (accSets : List SortedSetPt) (remPts : List (List (BitVec 8)))
      (remP remS : Nat) (rb_cur : MachineRegs),
      i + (r_rem + 1) = 16 → accSets.length = i →
      pb.pts = pb.pts.take i ++ remPts → remPts.length = r_rem + 1 →
      (match decodeDecoderPbPtsVal remPts with
       | .error e => res = .error e
       | .ok tail => res = .ok { ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete,
                                  pts := accSets ++ tail }) →
      (∀ s ∈ accSets, SortedSetPtWf s) →
      physAvail - decFromPbExactCost D.A.allocPhys pb +
        (remPts.map fun bs => optAllocCost D.A.allocPhys bs.length).sum ≤ remP →
      slotsAvail - decFromPbExactCost D.A.allocSlots pb +
        (remPts.map fun bs => optAllocCost D.A.allocSlots bs.length).sum ≤ remS →
      rb_cur.x19 = 24#64 → rb_cur.x21 = outerBuf → rb_cur.x24 = 16#64 →
      rb_cur.x25 = BitVec.ofNat 64 i → rb_cur.x29 = (spFrame + 0x1a0#64) + 0x20#64 →
      rb_cur.sp = spFrame → SimdCalleeSaved rb rb_cur →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0xcc)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
          (ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
            ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
            SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full accSets ∗
            ZeroHdr24SliceOwn ((spFrame + 32#64) + BitVec.ofNat 64 (i * 24)) (r_rem + 1) ∗
            ptsToUninit (spFrame + 0x1a0#64) 24 ∗ ptsToUninit (spFrame + 0x1b8#64) 8) ∗
          SavedRegsDecOwn rb ∗ ptsToUninit outPtr 0x190 ∗
          ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
          (SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
            D.A.Block outerBuf (outerCap * 24)) ∗
          D.A.Heap remP remS)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
          (PolyDecoderResOwn D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
            D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
              (slotsAvail - decFromPbExactCost D.A.allocSlots pb))) := by
  have hbnd384 : outerBuf.toNat + 384 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hle16) _) hbuf_bnd
  have halloc_le : D.A.allocStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) := Nat.le_max_left _ _
  have hdrop16_le : 32 + D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) := Nat.le_max_right _ _
  have hdealloc_le : D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_trans (Nat.le_add_left _ 32) hdrop16_le
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
      (PolyDecoderResOwn D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
        D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
          (slotsAvail - decFromPbExactCost D.A.allocSlots pb))
  set hdrPtr := spFrame + 0x1a0#64
  have hhdr24_bnd : hdrPtr.toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x1a0) (n2 := 24) (by clear hbuf_bnd hcap24; omega)
  have hsp32_bnd : (spFrame + 32#64).toNat + 384 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 32) (n2 := 384) (by clear hbuf_bnd hcap24; omega)
  intro r_rem; induction r_rem using Nat.strongRecOn with
  | ind r_rem ih =>
    intro i accSets remPts remP remS rb_cur hi_sum hacc_len hpb_split hrem_len hres_rel hwf_acc
      hp_inv hs_inv hx19 hx21 hx24 hx25 hx29 hsp_c hsimd
    match remPts, hrem_len with
    | [], h => simp at h
    | pts_i :: tailPts, hrem_len =>
      have htail_len : tailPts.length = r_rem := by
        clear hbuf_bnd hcap24; simp [List.length_cons] at hrem_len; omega
      have htk_len : (pb.pts.take i).length = i :=
        List.length_take_of_le (by clear hbuf_bnd hcap24; omega)
      have hpts_mem : pts_i ∈ pb.pts := by
        rw [hpb_split]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hi_max : pts_i.length ≤ D.A.maxReq := hall_max pts_i hpts_mem
      have hi_lt63 : pts_i.length < 2 ^ 63 := by
        clear hbuf_bnd hcap24; have := D.A.maxReq_le; dsimp [MAX_MALLOC_REQ] at this; omega
      set inSlot := outerBuf + BitVec.ofNat 64 (i * 24)
      have hslice_split : SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts =
          (SpqrByteVecSliceOwn D.A.Block outerBuf .full (pb.pts.take i) ∗
            SpqrByteVecOwn D.A.Block inSlot .full pts_i ∗
            SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts) := by
        conv_lhs => rw [hpb_split]
        rw [byteVecSliceOwn_append, htk_len]; rfl
      rw [hslice_split]
      have hfront_ex : ∀ (P R : SepProp),
          Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0xcc)
            (P ∗ (ctx ∗ regsOwn rb_cur ∗ R)) postGoal →
          Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0xcc)
            (ctx ∗ regsOwn rb_cur ∗ (P ∗ R)) postGoal :=
        fun _ _ h => Reaches.mono_pre (by sep_perm) h
      refine mono_rest ?_ (by
        sep_perm : _ ⊢ SpqrByteVecOwn D.A.Block inSlot .full pts_i ∗
          (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
            ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
            ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
            SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full accSets ∗
            ZeroHdr24SliceOwn ((spFrame + 32#64) + BitVec.ofNat 64 (i * 24)) (r_rem + 1) ∗
            ptsToUninit hdrPtr 24 ∗ ptsToUninit (spFrame + 0x1b8#64) 8 ∗
            SavedRegsDecOwn rb ∗ ptsToUninit outPtr 0x190 ∗
            ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
            SpqrByteVecSliceOwn D.A.Block outerBuf .full (pb.pts.take i) ∗
            SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
            D.A.Block outerBuf (outerCap * 24) ∗ D.A.Heap remP remS))
      apply hfront_ex; clear hfront_ex
      unfold SpqrByteVecOwn
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap_i => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun buf_i => ?_
      rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hin24, hle_capi, hcapi63, hbufi_ne, hbufi_bnd⟩ => ?_
      simp only [↓reduceIte]
      have hrepack_all : (SpqrByteVecSliceOwn D.A.Block outerBuf .full (pb.pts.take i) ∗
          (ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
            ptsToU64 (inSlot + 8#64) .full buf_i ∗
            ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 pts_i.length) ∗
            (if cap_i = 0 then emp
             else ptsTo buf_i .full pts_i ∗
               (ptsToUninit (buf_i + BitVec.ofNat 64 pts_i.length) (cap_i - pts_i.length) ∗
                 D.A.Block buf_i cap_i))) ∗
          SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts) ⊢
          SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts := by
        rw [hslice_split]
        refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
        unfold SpqrByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ cap_i)
        refine Entails.trans ?_ (sepExists_intro _ buf_i)
        simp only [↓reduceIte]
        exact pure_sepConj_intro_left ⟨hin24, hle_capi, hcapi63, hbufi_ne, hbufi_bnd⟩ (by sep_cancel)
      have hrb_norm : rb_cur = { rb_cur with
          x19 := 24#64, x21 := outerBuf, x24 := 16#64,
          x25 := BitVec.ofNat 64 i, x29 := hdrPtr + 0x20#64, sp := spFrame } := by
        cases rb_cur; simp at hx19 hx21 hx24 hx25 hx29 hsp_c
        subst hx19 hx21 hx24 hx25 hx29 hsp_c; rfl
      rw [hrb_norm]; clear hrb_norm
      have hmadd_in : outerBuf + BitVec.ofNat 64 i * 24#64 = inSlot := by
        dsimp only [inSlot]; rw [← BitVec.ofNat_mul]
      sym_step; simp only [hmadd_in]; sym_steps
      simp only [and3_eq_mod4 (Nat.lt_trans hi_lt63 (by decide))]
      sym_branch hbne_mod4
      · -- Error branch `0x2e4`: `pts_i.length % 4 ≠ 0`
        have hmod4_ne : pts_i.length % 4 ≠ 0 := by intro h0; simp [h0] at hbne_mod4
        have hres_err : res = .error .serializationInvalid := by
          dsimp only [decodeDecoderPbPtsVal] at hres_rel
          simp [hmod4_ne] at hres_rel; exact hres_rel
        subst hres_err
        have hout_err_split : ptsToUninit outPtr 0x190 =
            (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
              ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
          change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
          rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 1 + (0x190 - 9)) (by decide),
            ptsToUninit_add (addr := outPtr + 8#64) (m := 1) (n := 0x190 - 9) (by decide),
            show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
        set fullSets := accSets ++ List.replicate (r_rem + 1) SortedSetPt.new
        have hfull16 : fullSets.length = 16 := by
          clear hbuf_bnd hcap24 hin24 hbufi_bnd; simp [fullSets, hacc_len, hi_sum]
        have hmerge_sets : (SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full accSets ∗
            ZeroHdr24SliceOwn ((spFrame + 32#64) + BitVec.ofNat 64 (i * 24)) (r_rem + 1)) ⊢
            SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full fullSets := by
          dsimp only [fullSets]
          rw [sortedSetSliceOwn_append, hacc_len]
          exact sepConj_mono_right _ (zeroHdr24SliceOwn_to_sortedSetSliceOwn D.A.Block (r_rem + 1) _)
        have hmerge_hdr32 : (ptsToUninit hdrPtr 24 ∗ ptsToUninit (spFrame + 0x1b8#64) 8) =
            ptsToUninit hdrPtr 32 := by
          dsimp only [hdrPtr]
          rw [show spFrame + 0x1b8#64 = (spFrame + 0x1a0#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (addr := spFrame + 0x1a0#64) (m := 24) (n := 8) (by decide)]
        refine mono_rest ?_ (by
          rw [hout_err_split]
          sep_rw [hmerge_sets, hrepack_all, hmerge_hdr32]
          sep_perm : _ ⊢ ptsToU64 (spFrame + 8#64) .full outPtr ∗
            ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
            ptsToUninit (outPtr + 9#64) (0x190 - 9) ∗
            StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
            SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full fullSets ∗
            D.A.Heap remP remS ∗
            (ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 16#64) .full pbPtr ∗
              ptsToU64 (spFrame + 24#64) .full outerBuf ∗ ptsToUninit hdrPtr 32 ∗
              SavedRegsDecOwn rb ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
              SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
              ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
              D.A.Block outerBuf (outerCap * 24)))
        have _hv2fc := hpl.ven_dec_from_pb 0x2fc (by decide)
        sym_steps to 0x2fc
        have hdrop := drop_glue_sorted_set16_unified_atom_ok D.A.Heap D.A.Block (spFrame + 32#64) fullSets
          remP remS D.A.freeStackNeed hpl.drop_pl hcode_s16 D.A.dealloc_noRefund_ok
        have _h16 := hfull16; have _hb32 := hsp32_bnd
        sym_call hdrop
        have hcs_drop := ‹CalleeSavedPreserved _ _›
        have hsimd_drop := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_drop) simdCalleeSaved_eq
        sym_steps to 0x31c
        refine bupd_rest
          (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
            ptsToUninit outerBuf (0 * 24) ∗
            DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 (0 * 24)) (15 + 1) ∗
            D.A.Heap remP remS ∗
            (ptsToUninit spFrame 0x1c0 ∗ SavedRegsDecOwn rb ∗
              ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
              ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
              D.A.Block outerBuf (outerCap * 24) ∗
              PolyDecoderResOwn D.A.Block outPtr (.error .serializationInvalid)))
          (by
            rw [show 0 * 24 = 0 from rfl, ptsToUninit_zero outerBuf,
              show outerBuf + BitVec.ofNat 64 0 = outerBuf by simp,
              show 15 + 1 = pb.pts.length from hpb16.symm]
            sep_rw [byteVecSliceOwn_to_dropSliceReady_gen D.A.Block outerBuf pb.pts,
              Entails.trans (fold_dec_err_own D.A.Block outPtr hout_bnd) (bupd_intro _),
              reclaim_dec_spFrame_uninit spFrame outPtr pbPtr outerBuf hsp_fr_bnd]
            sep_frame) ?_
        refine dec_free_pb_pts_loop D rb spFrame pbPtr outerBuf 16 remP remS
          (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) _ postGoal
          hpl hcode hsp_fr_al hdealloc_le hbnd384 (by decide)
          15 0 _ rfl (simdCalleeSaved_trans hsimd_drop simdCalleeSaved_eq)
          (by simp) rfl rfl rfl rfl ?_
        intro rb_done hsimd_done hx20_done hx21_done hsp_done
        have hmerge_outer : (ptsToUninit outerBuf (16 * 24) ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24)) =
            ptsToUninit outerBuf (outerCap * 24) := by
          have hsum : 384 + (outerCap - 16) * 24 = outerCap * 24 := by
            have : 16 * 24 + (outerCap - 16) * 24 = outerCap * 24 := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hle16]
            exact this
          change ptsToUninit outerBuf 384 ∗ _ = _
          rw [← ptsToUninit_add (by rw [hsum]; exact Nat.le_trans (Nat.le_add_left _ _) hbuf_bnd), hsum]
        have hc_ne : outerCap ≠ 0 := by clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega
        refine mono_rest (dec_tail_outer_free_334 D spFrame pbPtr outerBuf outerCap pb pad7
          (.error .serializationInvalid) outPtr physAvail slotsAvail remP remS
          rb rb_done hpl hcode hsp_align hsp_bound
          hspFrame_eq hpb_bnd hpad7 hcap24 hbuf_ne
          (by clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega)
          (by clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega)
          hx20_done hx21_done hsp_done hsimd_done) ?_
        simp only [hc_ne, ↓reduceIte, ← hmerge_outer]; sep_perm
      · -- Valid 4-byte-aligned bucket: `pts_i.length % 4 = 0`
        have hmod4_eq : pts_i.length % 4 = 0 := by
          clear hbuf_bnd hcap24 hin24 hbufi_bnd
          rw [bne_eq_false_iff_eq] at hbne_mod4
          have ht := congrArg BitVec.toNat hbne_mod4
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts_i.length % 4 < 2 ^ 64)] at ht
          exact ht
        set s_i := pushChunksExact4Val pts_i SortedSetPt.new
        have hwf_si : SortedSetPtWf s_i := pushChunksExact4Val_wf pts_i SortedSetPt.new List.Pairwise.nil
        suffices h_at_2a0 : ∀ (remP' remS' : Nat) (rb_a : MachineRegs),
            physAvail - decFromPbExactCost D.A.allocPhys pb +
              (tailPts.map fun bs => optAllocCost D.A.allocPhys bs.length).sum ≤ remP' →
            slotsAvail - decFromPbExactCost D.A.allocSlots pb +
              (tailPts.map fun bs => optAllocCost D.A.allocSlots bs.length).sum ≤ remS' →
            rb_a.x24 = 16#64 → rb_a.x25 = BitVec.ofNat 64 i →
            rb_a.x29 = hdrPtr + 0x20#64 → rb_a.sp = spFrame → SimdCalleeSaved rb rb_a →
            Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x2a0)
              (ctx ∗ regsOwn rb_a ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                (ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
                  ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
                  SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full accSets ∗
                  ZeroHdr24SliceOwn ((spFrame + 32#64) + BitVec.ofNat 64 (i * 24)) (r_rem + 1) ∗
                  SortedSetPtOwn D.A.Block hdrPtr .full s_i ∗ ptsToUninit (spFrame + 0x1b8#64) 8) ∗
                SavedRegsDecOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
                SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
                ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
                D.A.Block outerBuf (outerCap * 24) ∗ D.A.Heap remP' remS') postGoal by
          sym_branch hcbz23
          · -- Empty bucket (`pts_i = []`, `0x294..0x2a0`):
            have hpts_len0 : pts_i.length = 0 := (cap_ofNat64_eq_zero_iff hi_lt63).mp hcbz23
            have hpts_nil : pts_i = [] := List.eq_nil_of_length_eq_zero hpts_len0
            have hsi_new : s_i = SortedSetPt.new := by simp [s_i, hpts_nil, pushChunksExact4Val]
            have hhdr_split : ptsToUninit hdrPtr 24 =
                (ptsToUninit hdrPtr 16 ∗ ptsToUninit (hdrPtr + 16#64) 8) :=
              ptsToUninit_add (addr := hdrPtr) (m := 16) (n := 8) (by decide)
            have hfold_empty : (ptsTo hdrPtr .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
                ptsTo (hdrPtr + 16#64) .full (leBytes64 0#64)) ⊢
                SortedSetPtOwn D.A.Block hdrPtr .full s_i := by
              rw [hsi_new]; unfold SortedSetPtOwn SpqrFlatVecOwn
              dsimp only [SortedSetPt.new]; rw [ptListLeBytes_nil, ptsTo_append (by simp)]
              refine Entails.trans ?_ (sepExists_intro _ 0)
              refine Entails.trans ?_ (sepExists_intro _ 2#64)
              simp only [List.length_nil, Nat.zero_div, Nat.zero_mul, ↓reduceIte]
              exact pure_sepConj_intro_left ⟨hhdr24_bnd, trivial, Nat.le_refl 0, by decide, by decide,
                by decide, by decide, by have := (2#64 : BitVec 64).isLt; clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega⟩
                (by unfold ptsToU64; sep_cancel)
            rw [hhdr_split]
            sym_steps to 0x2a0
            refine mono_rest (h_at_2a0 remP remS _
              (by
                clear hbuf_bnd hcap24 hin24 hbufi_bnd
                simp only [hpts_nil, List.map_cons, List.sum_cons, List.length_nil,
                  optAllocCost, ↓reduceIte, Nat.zero_add] at hp_inv
                exact hp_inv)
              (by
                clear hbuf_bnd hcap24 hin24 hbufi_bnd
                simp only [hpts_nil, List.map_cons, List.sum_cons, List.length_nil,
                  optAllocCost, ↓reduceIte, Nat.zero_add] at hs_inv
                exact hs_inv)
              rfl rfl rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)) ?_
            sep_rw [hfold_empty, hrepack_all]; sep_perm
          · -- Non-empty bucket (`pts_i.length = (k0 + 1) * 4`, `0xe0..0x11c -> 0x130 -> 0x2a0`):
            have hpts_ne0 : pts_i.length ≠ 0 := by intro h0; simp [h0] at hcbz23
            have hcapi_ne0 : cap_i ≠ 0 := by clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega
            obtain ⟨k0, hk0⟩ : ∃ k0, pts_i.length = (k0 + 1) * 4 := by
              clear hbuf_bnd hcap24 hin24 hbufi_bnd
              obtain ⟨m0, hm0⟩ : ∃ m0, pts_i.length / 4 = m0 + 1 :=
                Nat.exists_eq_succ_of_ne_zero (by omega)
              exact ⟨m0, by omega⟩
            simp only [hcapi_ne0, ↓reduceIte]
            have _hve0 := hpl.ven_dec_from_pb 0xe0 (by decide)
            have _hvec := hpl.ven_dec_from_pb 0xec (by decide)
            sym_call D.shim_ok
            have hcs_sh := ‹CalleeSavedPreserved _ _›
            have hsimd_sh := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_sh) simdCalleeSaved_eq
            clear hcs_sh
            sym_steps
            have hreq_nat : (BitVec.ofNat 64 pts_i.length).toNat = pts_i.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi_lt63 (by decide))]
            have hp_cost : D.A.allocPhys pts_i.length ≤ remP := by
              clear hbuf_bnd hcap24 hin24 hbufi_bnd
              simp only [List.map_cons, List.sum_cons, optAllocCost, hpts_ne0, ↓reduceIte] at hp_inv
              omega
            have hs_cost : D.A.allocSlots pts_i.length ≤ remS := by
              clear hbuf_bnd hcap24 hin24 hbufi_bnd
              simp only [List.map_cons, List.sum_cons, optAllocCost, hpts_ne0, ↓reduceIte] at hs_inv
              omega
            have _ha1 : 1 ≤ (BitVec.ofNat 64 pts_i.length).toNat := by
              clear hbuf_bnd hcap24 hin24 hbufi_bnd; rw [hreq_nat]; omega
            have _ha2 : (BitVec.ofNat 64 pts_i.length).toNat ≤ D.A.maxReq := by
              rw [hreq_nat]; exact hi_max
            have _ha3 : (2#64 : BitVec 64).toNat ≤ 16 := by decide
            have _ha4 : (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 pts_i.length).toNat := by
              clear hbuf_bnd hcap24 hin24 hbufi_bnd; rw [hreq_nat, hk0]; change 2 ≤ (k0 + 1) * 4; omega
            have _ha5 : D.A.allocPhys (BitVec.ofNat 64 pts_i.length).toNat ≤ remP := by
              rw [hreq_nat]; exact hp_cost
            have _ha6 : D.A.allocSlots (BitVec.ofNat 64 pts_i.length).toNat ≤ remS := by
              rw [hreq_nat]; exact hs_cost
            sym_call (D.A.alloc_ok remP remS)
            have hcs_al := ‹CalleeSavedPreserved _ _›
            have hsimd_al := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_sh hcs_al) simdCalleeSaved_eq
            clear hcs_al
            rw [hreq_nat]
            refine reaches_pull_pure_4 fun ⟨hnew_ne, hnew_al16, _hnew_va, hnew_bnd⟩ => ?_
            let newBuf := (fun {p : BitVec 64} (_ : p ≠ 0#64) => p) hnew_ne
            sym_branch hcbz_new
            · exfalso; exact hnew_ne (beq_iff_eq.mp hcbz_new)
            · have hhdr_split : ptsToUninit hdrPtr 24 =
                  (ptsToUninit hdrPtr 16 ∗ ptsToUninit (hdrPtr + 16#64) 8) :=
                ptsToUninit_add (addr := hdrPtr) (m := 16) (n := 8) (by decide)
              rw [hhdr_split]
              have hk0_lt64 : (k0 + 1) * 4 < 2 ^ 64 := by
                rw [← hk0]; exact Nat.lt_trans hi_lt63 (by decide)
              sym_steps
              simp only [hk0, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
                lsr2_of_mul4 hk0_lt64, and_neg4_of_mul4 hk0_lt64]
              sym_branch hbeq_zero
              · exfalso
                have hb0 : BitVec.ofNat 64 ((k0 + 1) * 4) = 0#64 := by simpa using hbeq_zero
                have htn := congrArg BitVec.toNat hb0
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0_lt64] at htn
                change (k0 + 1) * 4 = 0 at htn
                clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega
              · sym_steps to 0x130
                have hinit_dec : ∀ nb : BitVec 64,
                    (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 (k0 + 1)) ++ leBytes64 nb) ∗
                      ptsTo (hdrPtr + 16#64) .full (leBytes64 0#64) ∗
                      ptsToUninit nb ((k0 + 1) * 4)) ⊢
                      DecBufState hdrPtr nb (k0 + 1) SortedSetPt.new := by
                  intro nb; unfold DecBufState; dsimp only [SortedSetPt.new]
                  rw [ptListLeBytes_nil, Carbon.ptsTo_nil, emp_sepConj, ptsTo_append (by simp)]
                  simp only [Carbon.Pure.leBytes64_length, List.length_nil, Nat.zero_mul,
                    Nat.sub_zero, BitVec.add_zero]
                  unfold ptsToU64; sep_cancel
                set remP' := remP - D.A.allocPhys ((k0 + 1) * 4)
                set remS' := remS - D.A.allocSlots ((k0 + 1) * 4)
                refine mono_rest ?_ (by
                  sep_rw [hinit_dec newBuf]
                  sep_perm : _ ⊢ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                    ptsTo buf_i .full pts_i ∗
                    DecBufState hdrPtr newBuf (k0 + 1) SortedSetPt.new ∗
                    (D.A.Block newBuf ((k0 + 1) * 4) ∗
                      ptsToUninit (buf_i + BitVec.ofNat 64 ((k0 + 1) * 4)) (cap_i - (k0 + 1) * 4) ∗
                      D.A.Block buf_i cap_i ∗
                      ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
                      ptsToU64 (inSlot + 8#64) .full buf_i ∗
                      ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 ((k0 + 1) * 4)) ∗
                      SpqrByteVecSliceOwn D.A.Block outerBuf .full (pb.pts.take i) ∗
                      SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts ∗
                      ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
                      ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
                      SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full accSets ∗
                      ZeroHdr24SliceOwn ((spFrame + 32#64) + BitVec.ofNat 64 (i * 24)) (r_rem + 1) ∗
                      ptsToUninit (spFrame + 0x1b8#64) 8 ∗ SavedRegsDecOwn rb ∗
                      ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
                      ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
                      D.A.Block outerBuf (outerCap * 24) ∗ D.A.Heap remP' remS'))
                refine dec_inner_chunk_loop D rb spFrame hdrPtr newBuf (k0 + 1)
                  (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) postGoal
                  hpl hcode hsp_fr_al (by clear hbuf_bnd hcap24 hin24; omega)
                  (by rw [← hk0]; exact hi_lt63) (by rw [← hk0]; exact hnew_bnd)
                  k0 buf_i pts_i SortedSetPt.new _ _ hk0
                  (by clear hbuf_bnd hcap24 hin24; omega)
                  List.Pairwise.nil (by simp [SortedSetPt.new])
                  rfl rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans hsimd_al simdCalleeSaved_eq) ?_
                intro rb_done hd24 hd25 hd29 hdsp hdsimd
                have hfold_si : ∀ nb : BitVec 64, nb ≠ 0#64 → nb.toNat % 16 = 0 →
                    nb.toNat + (k0 + 1) * 4 ≤ 2 ^ 64 →
                    (DecBufState hdrPtr nb (k0 + 1) s_i ∗ D.A.Block nb ((k0 + 1) * 4)) ⊢
                    SortedSetPtOwn D.A.Block hdrPtr .full s_i := by
                  intro nb hnb_ne hnb_al16 hnb_bnd
                  unfold DecBufState SortedSetPtOwn SpqrFlatVecOwn
                  have hsi_le : s_i.vec.length ≤ k0 + 1 := by
                    have h := pushChunksExact4Val_len_le pts_i SortedSetPt.new
                    dsimp only [s_i, SortedSetPt.new] at h ⊢
                    clear hbuf_bnd hcap24 hin24 hbufi_bnd; simp [hk0] at h; omega
                  refine Entails.trans ?_ (sepExists_intro _ (k0 + 1))
                  refine Entails.trans ?_ (sepExists_intro _ nb)
                  have hlen_div : (ptListLeBytes s_i.vec).length / 4 = s_i.vec.length := by
                    clear hbuf_bnd hcap24 hin24 hbufi_bnd; rw [ptListLeBytes_length]; omega
                  simp only [hlen_div, show k0 + 1 ≠ 0 by clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega, ↓reduceIte]
                  refine pure_sepConj_intro_left ⟨hhdr24_bnd, ptListLeBytes_length s_i.vec,
                    hsi_le, by clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega,
                    by rw [← hk0]; exact hi_lt63, hnb_ne,
                    by clear hbuf_bnd hcap24 hin24 hbufi_bnd; omega, hnb_bnd⟩ ?_
                  sep_cancel
                have hp_next : physAvail - decFromPbExactCost D.A.allocPhys pb +
                    (tailPts.map fun bs => optAllocCost D.A.allocPhys bs.length).sum ≤ remP' := by
                  have hopt_hd : optAllocCost D.A.allocPhys pts_i.length = D.A.allocPhys ((k0 + 1) * 4) := by
                    unfold optAllocCost; simp [hk0]
                  clear hbuf_bnd hcap24 hin24 hbufi_bnd; dsimp only [remP']
                  rw [List.map_cons, List.sum_cons, hopt_hd] at hp_inv; omega
                have hs_next : slotsAvail - decFromPbExactCost D.A.allocSlots pb +
                    (tailPts.map fun bs => optAllocCost D.A.allocSlots bs.length).sum ≤ remS' := by
                  have hopt_hd : optAllocCost D.A.allocSlots pts_i.length = D.A.allocSlots ((k0 + 1) * 4) := by
                    unfold optAllocCost; simp [hk0]
                  clear hbuf_bnd hcap24 hin24 hbufi_bnd; dsimp only [remS']
                  rw [List.map_cons, List.sum_cons, hopt_hd] at hs_inv; omega
                refine mono_rest (h_at_2a0 remP' remS' rb_done hp_next hs_next
                  hd24 hd25 hd29 hdsp hdsimd) ?_
                have hrepack_k0 : (SpqrByteVecSliceOwn D.A.Block outerBuf .full (pb.pts.take i) ∗
                    (ptsToU64 inSlot .full (BitVec.ofNat 64 cap_i) ∗
                      ptsToU64 (inSlot + 8#64) .full buf_i ∗
                      ptsToU64 (inSlot + 16#64) .full (BitVec.ofNat 64 ((k0 + 1) * 4)) ∗
                      (ptsTo buf_i .full pts_i ∗
                        (ptsToUninit (buf_i + BitVec.ofNat 64 ((k0 + 1) * 4)) (cap_i - (k0 + 1) * 4) ∗
                          D.A.Block buf_i cap_i))) ∗
                    SpqrByteVecSliceOwn D.A.Block (inSlot + 24#64) .full tailPts) ⊢
                    SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts := by
                  simpa only [hk0, hcapi_ne0, ↓reduceIte] using hrepack_all
                sep_rw [hfold_si _ hnew_ne hnew_al16 (by rwa [← hk0]), hrepack_k0]; sep_perm
        -- Continuation from `0x2a0`: relocate `s_i` into `(spFrame + 32#64) + BitVec.ofNat 64 (i * 24)`
        clear hin24 hbufi_bnd hrepack_all
        intro remP' remS' rb_a hp_a hs_a ha24 ha25 ha29 hasp hasimd
        set outSlot := (spFrame + 32#64) + BitVec.ofNat 64 (i * 24)
        have hfront_a : ∀ (P R : SepProp),
            Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x2a0)
              (P ∗ (ctx ∗ regsOwn rb_a ∗ R)) postGoal →
            Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id + BitVec.ofNat 64 0x2a0)
              (ctx ∗ regsOwn rb_a ∗ (P ∗ R)) postGoal :=
          fun _ _ h => Reaches.mono_pre (by sep_perm) h
        unfold SortedSetPtOwn
        refine mono_rest ?_ (by
          sep_rw [flatVecOwn_reloc]
          sep_perm : _ ⊢ (∃ₛ hdrBs : List (BitVec 8), ∃ₛ H : SepProp,
            ⌜hdrBs.length = 24 ∧ (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
              (ptsTo dst .full hdrBs ∗ H) ⊢
                SpqrFlatVecOwn D.A.Block 4 2 dst .full (ptListLeBytes s_i.vec))⌝ ∗
            ptsTo hdrPtr .full hdrBs ∗ H) ∗
            (ZeroHdr24SliceOwn outSlot (r_rem + 1) ∗
              StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
              ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
              ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
              SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full accSets ∗
              ptsToUninit (spFrame + 0x1b8#64) 8 ∗ SavedRegsDecOwn rb ∗
              ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
              SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
              ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
              D.A.Block outerBuf (outerCap * 24) ∗ D.A.Heap remP' remS'))
        apply hfront_a; clear hfront_a
        rw [sepExists_sepConj_left]; refine Reaches.exists_left fun hdrBs => ?_
        rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
        rw [sepConj_assoc, sepConj_assoc]; refine Reaches.pure_left fun ⟨hhdr_len, hrec_si⟩ => ?_
        dsimp only [ZeroHdr24SliceOwn]
        refine Reaches.mono_pre (by
          sep_perm : _ ⊢ ⌜outSlot.toNat + 24 ≤ 2 ^ 64⌝ ∗
            (ctx ∗ regsOwn rb_a ∗
              (ptsTo hdrPtr .full hdrBs ∗ H ∗
                ptsToU64 outSlot .full 0#64 ∗ ptsToU64 (outSlot + 8#64) .full 2#64 ∗
                ptsToU64 (outSlot + 16#64) .full 0#64 ∗
                ZeroHdr24SliceOwn (outSlot + 24#64) r_rem ∗
                StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
                ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
                SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full accSets ∗
                ptsToUninit (spFrame + 0x1b8#64) 8 ∗ SavedRegsDecOwn rb ∗
                ptsToUninit outPtr 0x190 ∗ ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
                SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
                ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
                D.A.Block outerBuf (outerCap * 24) ∗ D.A.Heap remP' remS'))) ?_
        refine Reaches.pure_left fun houtSlot24 => ?_
        have hrb_a : rb_a = { rb_a with
            x24 := 16#64, x25 := BitVec.ofNat 64 i, x29 := hdrPtr + 0x20#64, sp := spFrame } := by
          cases rb_a; simp at ha24 ha25 ha29 hasp; subst ha24 ha25 ha29 hasp; rfl
        rw [hrb_a]; clear hrb_a
        have hx19_24 : BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 := rfl
        have hmadd_out : (spFrame + 32#64) + BitVec.ofNat 64 i * 24#64 = outSlot := by
          dsimp only [outSlot]; rw [← BitVec.ofNat_mul]
        sym_step; sym_step; sym_step; simp only [hx19_24, hmadd_out]; sym_steps to 0xac
        have hhdr_split16 : ptsTo hdrPtr .full hdrBs =
            (ptsTo hdrPtr .full (hdrBs.take 16) ∗ ptsTo (hdrPtr + 16#64) .full (hdrBs.drop 16)) := by
          conv_lhs => rw [← List.take_append_drop 16 hdrBs]
          rw [ptsTo_append (by simp [hhdr_len]), List.length_take_of_le (by clear hbuf_bnd hcap24 houtSlot24; omega)]
        have hout_pair16 : (ptsToU64 outSlot .full 0#64 ∗ ptsToU64 (outSlot + 8#64) .full 2#64) ⊢
            ptsTo outSlot .full (leBytes64 0#64 ++ leBytes64 2#64) := by
          unfold ptsToU64; rw [ptsTo_append (by simp)]; exact Entails.rfl
        have ht16 : (hdrBs.take 16).length = 16 :=
          List.length_take_of_le (by clear hbuf_bnd hcap24 houtSlot24; omega)
        have hd8 : (hdrBs.drop 16).length = 8 := by simp [hhdr_len]
        rw [hhdr_split16]; sep_rw [hout_pair16]
        sym_steps
        have hw128 : leBytes128 (word128OfBytesLE (hdrBs.take 16) 0) = hdrBs.take 16 := by
          clear hbuf_bnd hcap24 houtSlot24
          rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
        have hw64_pts : ptsToU64 (outSlot + 16#64) .full (word64OfBytesLE (hdrBs.drop 16) 0) =
            ptsTo (outSlot + 16#64) .full (hdrBs.drop 16) := by
          unfold ptsToU64; clear hbuf_bnd hcap24 houtSlot24
          rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
        simp only [hw128, hw64_pts, show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
          rw [BitVec.ofNat_add]]
        have hfold_acc' : (SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full accSets ∗
            (ptsTo outSlot .full (hdrBs.take 16) ∗
              ptsTo (outSlot + 16#64) .full (hdrBs.drop 16) ∗ H)) ⊢
            SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full (accSets ++ [s_i]) := by
          rw [sortedSetSliceOwn_append, hacc_len]
          dsimp only [SortedSetSliceOwn]; rw [sepConj_emp]
          refine sepConj_mono_right _ ?_
          have hm16 : (ptsTo outSlot .full (hdrBs.take 16) ∗
              ptsTo (outSlot + 16#64) .full (hdrBs.drop 16)) = ptsTo outSlot .full hdrBs := by
            conv_rhs => rw [← List.take_append_drop 16 hdrBs]
            rw [ptsTo_append (by simp [hhdr_len]), ht16]
          rw [← sepConj_assoc, hm16]; exact hrec_si outSlot houtSlot24
        have hreclaim_hdr : (ptsTo hdrPtr .full (hdrBs.take 16) ∗
            ptsTo (hdrPtr + 16#64) .full (hdrBs.drop 16)) ⊢ |==> ptsToUninit hdrPtr 24 := by
          have hm16 : (ptsTo hdrPtr .full (hdrBs.take 16) ∗
              ptsTo (hdrPtr + 16#64) .full (hdrBs.drop 16)) = ptsTo hdrPtr .full hdrBs := by
            conv_rhs => rw [← List.take_append_drop 16 hdrBs]
            rw [ptsTo_append (by simp [hhdr_len]), ht16]
          rw [hm16]; simpa [hhdr_len] using ptsTo_uninit_of_full hdrPtr hdrBs
        sym_branch hbeq16
        · cases r_rem with
          | succ r' =>
            exfalso; clear hbuf_bnd hcap24 houtSlot24
            have htn := congrArg BitVec.toNat (show BitVec.ofNat 64 (i + 1) = 16#64 by simpa using hbeq16)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
            change i + 1 = 16 at htn; omega
          | zero =>
            have htail_nil : tailPts = [] := List.eq_nil_of_length_eq_zero htail_len
            subst htail_nil
            have hdec_eq : res = .ok {
                ptsNeeded := pb.ptsNeeded.toNat,
                isComplete := pb.isComplete,
                pts := accSets ++ [s_i] } := by
              dsimp only [decodeDecoderPbPtsVal] at hres_rel
              simp [hmod4_eq] at hres_rel; exact hres_rel
            subst hdec_eq
            set dec : PolyDecoder :=
              { ptsNeeded := pb.ptsNeeded.toNat, isComplete := pb.isComplete, pts := accSets ++ [s_i] }
            have hwf_dec : PolyDecoderWf dec := by
              intro s hs; rcases List.mem_append.mp hs with ha | hsi
              · exact hwf_acc s ha
              · simp at hsi; subst hsi; exact hwf_si
            refine bupd_rest
              (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                (ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
                  ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
                  SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full dec.pts ∗
                  ptsToUninit hdrPtr 32) ∗
                SavedRegsDecOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
                (SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
                  ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
                  D.A.Block outerBuf (outerCap * 24)) ∗
                D.A.Heap remP' remS')
              (by
                have hm32 : (ptsToUninit hdrPtr 24 ∗ ptsToUninit (spFrame + 0x1b8#64) 8) =
                    ptsToUninit hdrPtr 32 := by
                  dsimp only [hdrPtr]
                  rw [show spFrame + 0x1b8#64 = (spFrame + 0x1a0#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
                    ← ptsToUninit_add (addr := spFrame + 0x1a0#64) (m := 24) (n := 8) (by decide)]
                dsimp only [ZeroHdr24SliceOwn, dec]
                rw [← hm32]
                sep_rw [Entails.trans hfold_acc' (bupd_intro _), hreclaim_hdr]; sep_frame) ?_
            exact dec_ok_exit_36c D rb _ spFrame outPtr pbPtr outerBuf outerCap pb pad7 dec
              physAvail slotsAvail remP' remS' hpl hcode
              hsp_align hsp_bound hspFrame_eq hsp_fr_al hsp_fr_bnd hout_bnd hpb_bnd hpad7
              hpb16 (by clear hbuf_bnd hcap24 houtSlot24; simp [dec, hacc_len]; omega) rfl rfl hwf_dec
              hle16 hcap24 hbuf_ne hbuf_bnd
              (by simpa only [List.map_nil, List.sum_nil, Nat.add_zero] using hp_a)
              (by simpa only [List.map_nil, List.sum_nil, Nat.add_zero] using hs_a)
              rfl rfl (simdCalleeSaved_trans hasimd simdCalleeSaved_eq)
        · cases r_rem with
          | zero =>
            exfalso
            have hi1_eq : i + 1 = 16 := by clear hbuf_bnd hcap24 houtSlot24; omega
            simp [hi1_eq] at hbeq16
          | succ r' =>
            have houtSlot_next : outSlot + 24#64 = (spFrame + 32#64) + BitVec.ofNat 64 ((i + 1) * 24) := by
              dsimp only [outSlot]
              rw [bv_add_ofNat_add, show i * 24 + 24 = (i + 1) * 24 by clear hbuf_bnd hcap24 houtSlot24; omega]
            refine bupd_rest
              (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
                (ptsToUninit spFrame 8 ∗ ptsToU64 (spFrame + 8#64) .full outPtr ∗
                  ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf ∗
                  SortedSetSliceOwn D.A.Block (spFrame + 32#64) .full (accSets ++ [s_i]) ∗
                  ZeroHdr24SliceOwn ((spFrame + 32#64) + BitVec.ofNat 64 ((i + 1) * 24)) (r' + 1) ∗
                  ptsToUninit hdrPtr 24 ∗ ptsToUninit (spFrame + 0x1b8#64) 8) ∗
                SavedRegsDecOwn rb ∗ ptsToUninit outPtr 0x190 ∗
                ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
                (SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
                  ptsToUninit (outerBuf + BitVec.ofNat 64 384) ((outerCap - 16) * 24) ∗
                  D.A.Block outerBuf (outerCap * 24)) ∗
                D.A.Heap remP' remS')
              (by
                rw [← houtSlot_next]
                sep_rw [Entails.trans hfold_acc' (bupd_intro _), hreclaim_hdr]; sep_frame) ?_
            refine ih r' (Nat.lt_succ_self r') (i + 1) (accSets ++ [s_i]) tailPts remP' remS' _
              (by clear hbuf_bnd hcap24 houtSlot24; omega) (by simp [hacc_len])
              (take_succ_split (by clear hbuf_bnd hcap24 houtSlot24; omega) hpb_split) htail_len
              ?_ ?_ hp_a hs_a rfl rfl rfl rfl rfl rfl
              (simdCalleeSaved_trans hasimd simdCalleeSaved_eq)
            · dsimp only [decodeDecoderPbPtsVal] at hres_rel
              simp only [hmod4_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hres_rel
              cases htail_val : decodeDecoderPbPtsVal tailPts with
              | error e => rw [htail_val] at hres_rel; exact hres_rel
              | ok tail =>
                rw [htail_val] at hres_rel; dsimp only; rw [List.append_assoc]; exact hres_rel
            · intro s hs; rcases List.mem_append.mp hs with ha | hsi
              · exact hwf_acc s ha
              · simp at hsi; subst hsi; exact hwf_si

end LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbOuter
