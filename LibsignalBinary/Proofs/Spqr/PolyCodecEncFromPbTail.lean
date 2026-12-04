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
public import LibsignalBinary.Proofs.Spqr.PolyDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` Epilogue & Relocation Tails (`PolyCodecEncFromPbTail`)

Defines `polyEncoderFromPbStackNeed` and `SavedRegsEncOwn`, and proves the shared epilogue
`enc_epilogue_590` (`0x590..0x5b0`), `EncoderState::Polys` error exit `enc_polys_err_5b4`
(`0x5b4..0x5d0 -> 0x590`), and `.ok` relocation tail `enc_finish_ok_600` (`0x600..0x624 -> 0x590`)
for `PolyEncoder::from_pb` (`polyEncoderFromPbAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono sepConj_mono_right pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_sepConj
  ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (
  Poly Point PolyEncoder ProtoPolynomialEncoder PolynomialError
)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes PolySliceOwn PointSliceOwn ProtoPolyEncoderOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGluePoly16Atom dropGlueProtoPolyEncoderAtom polyEncoderFromPbAtom
  polyErrorByte PolyEncoderErrOwn
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn bupd_rest
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (drop_glue_poly16_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyDrop (drop_glue_proto_poly_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrFromPbDeps
  optAllocPhys encFromPbPhysCost encFromPbExactCost
  PolyEncFromPbMaxOk req_le_max_of_cost PolyEncoderResTag64Own
  add_ofNat_bound reaches_materialize_2nd flatVecSliceOwn_append
  SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans simdCalleeSaved_of_cs
)

/-! ## 1. Stack-Frame Definitions, Pure Bit Helpers, & Slice Coercions -/

@[expose] def polyEncoderFromPbStackNeed (allocSN deallocSN : Nat) : Nat :=
  0x400 + Nat.max allocSN (32 + deallocSN)

@[expose] def SavedRegsEncOwn (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 1024#64) + 0x3b0#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo ((rb.sp - 1024#64) + 0x3c0#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo ((rb.sp - 1024#64) + 0x3d0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 1024#64) + 0x3e0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 1024#64) + 0x3f0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

theorem pointSliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (xs ys : List Point) (basePtr : BitVec 64) :
    PointSliceOwn block basePtr .full (xs ++ ys) =
      (PointSliceOwn block basePtr .full xs ∗
        PointSliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 24)) .full ys) := by
  rw [pointSliceOwn_eq_flatVecSliceOwn, List.map_append, flatVecSliceOwn_append,
    List.length_map, ← pointSliceOwn_eq_flatVecSliceOwn, ← pointSliceOwn_eq_flatVecSliceOwn]

theorem polySliceOwn_append (block : BitVec 64 → Nat → SepProp)
    (xs ys : List Poly) (basePtr : BitVec 64) :
    PolySliceOwn block basePtr .full (xs ++ ys) =
      (PolySliceOwn block basePtr .full xs ∗
        PolySliceOwn block (basePtr + BitVec.ofNat 64 (xs.length * 24)) .full ys) := by
  rw [polySliceOwn_eq_flatVecSliceOwn, List.map_append, flatVecSliceOwn_append,
    List.length_map, ← polySliceOwn_eq_flatVecSliceOwn, ← polySliceOwn_eq_flatVecSliceOwn]

theorem pointSliceOwn_to_polySliceOwn (block : BitVec 64 → Nat → SepProp)
    (pts : List Point) (basePtr : BitVec 64) :
    PointSliceOwn block basePtr .full pts =
      PolySliceOwn block basePtr .full (pts.map fun pt => { coefficients := pt.value }) := by
  rw [pointSliceOwn_eq_flatVecSliceOwn, polySliceOwn_eq_flatVecSliceOwn, List.map_map]; rfl

theorem fold_enc_err_own (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (hbnd : outPtr.toNat + 0x190 ≤ 2 ^ 64) :
    (ptsTo outPtr .full (leBytes64 2#64) ∗
      ptsTo (outPtr + 8#64) .full [2#8] ∗
      ptsToUninit (outPtr + 9#64) (0x190 - 9)) ⊢
      PolyEncoderResTag64Own block outPtr (.error .serializationInvalid) := by
  dsimp only [PolyEncoderResTag64Own, PolyEncoderErrOwn, polyErrorByte]
  exact pure_sepConj_intro_left hbnd (by unfold ptsToU64 ptsToU8; sep_cancel)

theorem cost_enc_le_max {pb : ProtoPolynomialEncoder} {physAvail : Nat}
    (hcost : encFromPbPhysCost pb ≤ physAvail)
    (hmax : PolyEncFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) :
    (∀ bs ∈ pb.pts, 2 * bs.length ≤ MAX_MALLOC_REQ) ∧
      (∀ bs ∈ pb.polys, bs.length ≤ MAX_MALLOC_REQ) := by
  rcases hmax with hall | hpa
  · exact hall
  · refine ⟨fun bs hbs => ?_, fun bs hbs => ?_⟩
    · by_cases h0 : bs.length = 0
      · omega
      · have hle_sum : optAllocPhys (2 * bs.length) ≤
            (pb.pts.map fun b => optAllocPhys (2 * b.length)).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hbs)
        have hle_tot : optAllocPhys (2 * bs.length) ≤ physAvail := by
          unfold encFromPbPhysCost at hcost; omega
        unfold optAllocPhys at hle_tot
        simp only [show 2 * bs.length ≠ 0 by omega, ↓reduceIte] at hle_tot
        exact req_le_max_of_cost hle_tot (Or.inr hpa)
    · by_cases h0 : bs.length = 0
      · omega
      · have hle_sum : optAllocPhys bs.length ≤
            (pb.polys.map fun b => optAllocPhys b.length).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hbs)
        have hle_tot : optAllocPhys bs.length ≤ physAvail := by
          unfold encFromPbPhysCost at hcost; omega
        unfold optAllocPhys at hle_tot; simp only [h0, ↓reduceIte] at hle_tot
        exact req_le_max_of_cost hle_tot (Or.inr hpa)

theorem getLsbD0_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).getLsbD 0 = decide (n % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]

theorem take_succ_split_enc {α : Type} {xs : List α} {i : Nat} {x : α} {tail : List α}
    (hi : i ≤ xs.length) (h : xs = xs.take i ++ (x :: tail)) :
    xs = xs.take (i + 1) ++ tail := by
  have hlen : (xs.take i).length = i := List.length_take_of_le hi
  have htk : xs.take (i + 1) = xs.take i ++ [x] := by
    conv_lhs => rw [h]
    rw [show i + 1 = (xs.take i).length + 1 by omega, List.take_append,
      List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl
  rw [htk, List.append_assoc]; exact h

theorem reclaim_enc_spFrame_uninit (spFrame outPtr : BitVec 64) :
    (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
      ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
      ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsToUninit (spFrame + 0x1e0#64) 384 ∗
      ptsToUninit (spFrame + 0x360#64) 64) ⊢ |==> ptsToUninit spFrame 0x3a0 := by
  have hu38 : ptsToU64 (spFrame + 0x38#64) .full outPtr ⊢ |==> ptsToUninit (spFrame + 0x38#64) 8 :=
    ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono (bupd_intro _) (sepConj_mono hu38 (bupd_intro _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [show spFrame + 0x360#64 = (spFrame + 0x1e0#64) + 384#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 384 + 64 ≤ 2 ^ 64),
    show spFrame + 0x1e0#64 = (spFrame + 0x1c8#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 24 + 448 ≤ 2 ^ 64),
    show spFrame + 0x1c8#64 = (spFrame + 0x48#64) + 384#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 384 + 472 ≤ 2 ^ 64),
    show spFrame + 0x48#64 = (spFrame + 0x40#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 8 + 856 ≤ 2 ^ 64),
    show spFrame + 0x40#64 = (spFrame + 0x38#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (by decide : 8 + 864 ≤ 2 ^ 64),
    ← ptsToUninit_add (by decide : 0x38 + 872 ≤ 2 ^ 64)]
  exact Entails.rfl

/-! ## 2. Shared Epilogue (`0x590..0x5b0`) & `.ok` Relocation Tail (`0x600..0x624`) -/

theorem enc_epilogue_590 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (spFrame outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail remP remS : Nat)
    (rb rb_cur : MachineRegs)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_need : polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 1024#64)
    (hp_ge : physAvail - encFromPbExactCost D.A.allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost D.A.allocSlots pb ≤ remS)
    (hx1 : rb_cur.x1 = pbPtr) (hsp_c : rb_cur.sp = spFrame)
    (hsimd : SimdCalleeSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x590)
      (ctx ∗ regsOwn rb_cur ∗
        StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit spFrame 0x3a0 ∗ SavedRegsEncOwn rb ∗
        ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
        PolyEncoderResTag64Own D.A.Block outPtr res ∗
        D.A.Heap remP remS)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        (PolyEncoderResTag64Own D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗
          D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - encFromPbExactCost D.A.allocSlots pb))) := by
  subst hspFrame_eq
  have h1024 : 1024 ≤ rb.sp.toNat := by unfold polyEncoderFromPbStackNeed at hsp_need; omega
  have hrb_norm : rb_cur = { rb_cur with x1 := pbPtr, sp := rb.sp - 1024#64 } := by
    cases rb_cur; simp at hx1 hsp_c; subst hx1 hsp_c; rfl
  rw [hrb_norm]; clear hrb_norm
  have _hv5b0 := hpl.ven_enc_from_pb 0x5b0 (by decide)
  have _hdrop_sn : 48 + D.A.freeStackNeed ≤ polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed :=
    Nat.le_trans (by omega : 48 + D.A.freeStackNeed ≤ 0x400 + (32 + D.A.freeStackNeed))
      (Nat.add_le_add_left (Nat.le_max_right D.A.allocStackNeed (32 + D.A.freeStackNeed)) 0x400)
  unfold SavedRegsEncOwn polyEncoderFromPbStackNeed
  sym_steps to 0x5b0
  sym_stack_free
  have _ := hsimd.cs
  have hdrop := drop_glue_proto_poly_encoder_unified_atom_ok D.A.Heap D.A.Block pbPtr pb remP remS
    D.A.freeStackNeed hpl.drop_pl hcode_drop_pb D.A.dealloc_noRefund_ok
  sym_call hdrop
  sep_rw [D.A.Heap_mono hp_ge hs_ge]
  sep_frame

set_option maxHeartbeats 350000 in
theorem enc_finish_ok_600 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_cur : MachineRegs)
    (spFrame outPtr pbPtr tagW : BitVec 64)
    (pb : ProtoPolynomialEncoder) (enc : PolyEncoder)
    (hdrBs : List (BitVec 8)) (H pbRest : SepProp)
    (physAvail slotsAvail remP remS : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_need : polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 1024#64)
    (hsp_fr_al : spFrame.toNat % 16 = 0) (hsp_fr_bnd : spFrame.toNat + 0x3a0 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hhdr_len : hdrBs.length = 384)
    (hrepack_pb : (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest) ⊢
      ProtoPolyEncoderOwn D.A.Block pbPtr .full pb)
    (hfold_enc : ∀ pad1 : List (BitVec 8), pad1.length = 4 →
      (ptsTo outPtr .full (leBytes64 tagW) ∗ ptsTo (outPtr + 8#64) .full hdrBs ∗ H ∗
        ptsTo (outPtr + 0x188#64) .full (leBytes32 pb.idx) ∗
        ptsTo (outPtr + 0x18c#64) .full pad1) ⊢
        PolyEncoderResTag64Own D.A.Block outPtr (.ok enc))
    (hp_ge : physAvail - encFromPbExactCost D.A.allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost D.A.allocSlots pb ≤ remS)
    (hx8 : rb_cur.x8 = tagW) (hx20 : rb_cur.x20 = pbPtr) (hsp_c : rb_cur.sp = spFrame)
    (hsimd : SimdCalleeSaved rb rb_cur) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x600)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
          ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsTo (spFrame + 0x48#64) .full hdrBs ∗
          ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsTo (spFrame + 0x1e0#64) .full hdrBs ∗
          ptsToUninit (spFrame + 0x360#64) 64) ∗
        SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRest ∗ H ∗ D.A.Heap remP remS)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        (PolyEncoderResTag64Own D.A.Block outPtr (.ok enc) ∗ ptsToUninit pbPtr 0x38 ∗
          D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - encFromPbExactCost D.A.allocSlots pb))) := by
  have hout_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 384 ∗
        ptsToUninit (outPtr + 0x188#64) 4 ∗ ptsToUninit (outPtr + 0x18c#64) 4) := by
    change ptsToUninit outPtr (8 + (384 + (4 + 4))) = _
    rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 384 + (4 + 4)) (by decide),
      ptsToUninit_add (addr := outPtr + 8#64) (m := 384) (n := 4 + 4) (by decide),
      show outPtr + 8#64 + 384#64 = outPtr + 0x188#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := outPtr + 0x188#64) (m := 4) (n := 4) (by decide),
      show outPtr + 0x188#64 + 4#64 = outPtr + 0x18c#64 by rw [BitVec.add_assoc]; rfl]
  rw [hout_split]
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢ ctx ∗ ptsToUninit (outPtr + 0x18c#64) 4 ∗
      (regsOwn rb_cur ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 384 ∗
        ptsToUninit (outPtr + 0x188#64) 4 ∗
        ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        ptsTo (spFrame + 0x48#64) .full hdrBs ∗
        ptsToUninit spFrame 0x38 ∗ ptsToUninit (spFrame + 0x40#64) 8 ∗
        ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsTo (spFrame + 0x1e0#64) .full hdrBs ∗
        ptsToUninit (spFrame + 0x360#64) 64 ∗
        SavedRegsEncOwn rb ∗ pbRest ∗ H ∗ D.A.Heap remP remS)) ?_
  refine reaches_materialize_2nd (outPtr + 0x18c#64) 4 fun pad1 hpad1 => ?_
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢ ctx ∗ regsOwn rb_cur ∗
      (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 384 ∗
        ptsToUninit (outPtr + 0x188#64) 4 ∗ ptsTo (outPtr + 0x18c#64) .full pad1 ∗
        ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        ptsTo (spFrame + 0x48#64) .full hdrBs ∗
        ptsToUninit spFrame 0x38 ∗ ptsToUninit (spFrame + 0x40#64) 8 ∗
        ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsTo (spFrame + 0x1e0#64) .full hdrBs ∗
        ptsToUninit (spFrame + 0x360#64) 64 ∗
        SavedRegsEncOwn rb ∗ pbRest ∗ H ∗ D.A.Heap remP remS)) ?_
  have hrb_norm : rb_cur = { rb_cur with x8 := tagW, x20 := pbPtr, sp := spFrame } := by
    cases rb_cur; simp at hx8 hx20 hsp_c; subst hx8 hx20 hsp_c; rfl
  rw [hrb_norm]; clear hrb_norm
  have _hv618 := hpl.ven_enc_from_pb 0x618 (by decide)
  have _hmc_sn : 16 ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_trans (by omega : 16 ≤ 32 + D.A.freeStackNeed) (Nat.le_max_right _ _)
  sym_steps
  have _hmc_len : hdrBs.length = (384#64 : BitVec 64).toNat := hhdr_len
  have _hmc_dst : (outPtr + 8#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 384) (by omega)
  have _hmc_src : (spFrame + 0x48#64).toNat + (384#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x48) (n2 := 384) (by omega)
  sym_call (D.memcpy_ok .full hdrBs)
  have hcs_mc := ‹CalleeSavedPreserved _ _›
  have hsimd_mc := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_mc) simdCalleeSaved_eq
  clear hcs_mc
  rw [← sepConj_assoc (StackBelow _ _), ← sepConj_assoc (StackBelow _ _ ∗ _)]
  refine reaches_pull_pure_4 fun _ => ?_
  rw [sepConj_assoc (StackBelow _ _ ∗ _), sepConj_assoc (StackBelow _ _)]
  sym_steps to 0x590
  have hrecl48 : ptsTo (spFrame + 0x48#64) .full hdrBs ⊢ |==> ptsToUninit (spFrame + 0x48#64) 384 := by
    simpa [hhdr_len] using ptsTo_uninit_of_full (spFrame + 0x48#64) hdrBs
  have hrecl1e0 : ptsTo (spFrame + 0x1e0#64) .full hdrBs ⊢ |==> ptsToUninit (spFrame + 0x1e0#64) 384 := by
    simpa [hhdr_len] using ptsTo_uninit_of_full (spFrame + 0x1e0#64) hdrBs
  refine bupd_rest
    (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
      (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
        ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
        ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsToUninit (spFrame + 0x1e0#64) 384 ∗
        ptsToUninit (spFrame + 0x360#64) 64) ∗
      SavedRegsEncOwn rb ∗ ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
      PolyEncoderResTag64Own D.A.Block outPtr (.ok enc) ∗ D.A.Heap remP remS)
    (by
      sep_rw [hrecl48, hrecl1e0,
        Entails.trans (hfold_enc pad1 hpad1) (bupd_intro _),
        Entails.trans hrepack_pb (bupd_intro _)]
      sep_frame) ?_
  refine bupd_rest
    (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
      ptsToUninit spFrame 0x3a0 ∗ SavedRegsEncOwn rb ∗
      ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
      PolyEncoderResTag64Own D.A.Block outPtr (.ok enc) ∗ D.A.Heap remP remS)
    (by sep_rw [reclaim_enc_spFrame_uninit spFrame outPtr]; sep_frame) ?_
  exact enc_epilogue_590 D spFrame outPtr pbPtr pb (.ok enc) physAvail slotsAvail remP remS
    rb _ hpl hcode hcode_drop_pb hsp_align hsp_need hspFrame_eq
    hp_ge hs_ge rfl rfl (simdCalleeSaved_trans hsimd_mc simdCalleeSaved_eq)

theorem merge_scratch64 (spFrame pbPtr : BitVec 64) :
    (ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗
      ptsToUninit (spFrame + 0x360#64) 32 ∗
      ptsToUninit (spFrame + 0x380#64) 24 ∗
      ptsToUninit (spFrame + 0x398#64) 8) ⊢
      |==> (ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x360#64) 64) := by
  have hu40 : ptsToU64 (spFrame + 0x40#64) .full pbPtr ⊢ |==> ptsToUninit (spFrame + 0x40#64) 8 :=
    ptsTo_uninit_of_full _ _
  have hm64 : (ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x380#64) 24 ∗
      ptsToUninit (spFrame + 0x398#64) 8) = ptsToUninit (spFrame + 0x360#64) 64 := by
    rw [show spFrame + 0x398#64 = (spFrame + 0x380#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64),
      show spFrame + 0x380#64 = (spFrame + 0x360#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 32 + 32 ≤ 2 ^ 64)]
  rw [hm64]
  exact Entails.trans (sepConj_mono hu40 (bupd_intro _)) (bupd_sepConj _ _)

set_option maxHeartbeats 300000 in
theorem enc_polys_err_5b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_err : MachineRegs)
    (spFrame outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (fullPolys : List Poly)
    (physAvail slotsAvail remP remS : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hcode_p16 : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_need : polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 1024#64)
    (hsp_fr_al : spFrame.toNat % 16 = 0) (hsp_fr_bnd : spFrame.toNat + 0x3a0 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hfull16 : fullPolys.length = 16)
    (hp_ge : physAvail - encFromPbExactCost D.A.allocPhys pb ≤ remP)
    (hs_ge : slotsAvail - encFromPbExactCost D.A.allocSlots pb ≤ remS)
    (hx19 : rb_err.x19 = 2#64) (hsp_c : rb_err.sp = spFrame)
    (hsimd : SimdCalleeSaved rb rb_err) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x5b4)
      (ctx ∗ regsOwn rb_err ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
          ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
          ptsToUninit (spFrame + 0x1c8#64) 24 ∗
          PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full fullPolys ∗
          ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x380#64) 24 ∗
          ptsToUninit (spFrame + 0x398#64) 8) ∗
        SavedRegsEncOwn rb ∗ ptsToUninit outPtr 0x190 ∗
        ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗ D.A.Heap remP remS)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        (PolyEncoderResTag64Own D.A.Block outPtr (.error .serializationInvalid) ∗
          ptsToUninit pbPtr 0x38 ∗
          D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - encFromPbExactCost D.A.allocSlots pb))) := by
  have _ := hsp_fr_al
  have _hsp1e0_bnd : (spFrame + 0x1e0#64).toNat + 384 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x1e0) (n2 := 384) (by omega)
  have _hdrop16_le : 32 + D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_max_right _ _
  have hout_err_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 1 + (0x190 - 9)) (by decide),
      ptsToUninit_add (addr := outPtr + 8#64) (m := 1) (n := 0x190 - 9) (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
  set fullBss := fullPolys.map fun p => gf16ListLeBytes p.coefficients
  have _hfull_bss16 : fullBss.length = 16 := by simp [fullBss, hfull16]
  have hrb_norm : rb_err = { rb_err with x19 := 2#64, sp := spFrame } := by
    cases rb_err; simp at hx19 hsp_c; subst hx19 hsp_c; rfl
  rw [hrb_norm, hout_err_split, polySliceOwn_eq_flatVecSliceOwn]; clear hrb_norm
  have _hv5c8 := hpl.ven_enc_from_pb 0x5c8 (by decide)
  sym_steps
  sym_call (drop_glue_poly16_unified_atom_ok D.A.Heap D.A.Block (spFrame + 0x1e0#64) fullBss remP remS
    D.A.freeStackNeed hpl.drop_pl hcode_p16 D.A.dealloc_noRefund_ok)
  have hcs_d16 := ‹CalleeSavedPreserved _ _›
  have hsimd_d16 := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd hcs_d16) simdCalleeSaved_eq
  clear hcs_d16
  sym_steps to 0x590
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl,
    show BitVec.truncate 8 2#64 = 2#8 from rfl]
  refine bupd_rest
    (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
      (ptsToUninit spFrame 0x38 ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
        ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
        ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsToUninit (spFrame + 0x1e0#64) 384 ∗
        ptsToUninit (spFrame + 0x360#64) 64) ∗
      SavedRegsEncOwn rb ∗ ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
      PolyEncoderResTag64Own D.A.Block outPtr (.error .serializationInvalid) ∗
      D.A.Heap remP remS)
    (by
      sep_rw [merge_scratch64 spFrame pbPtr,
        Entails.trans (fold_enc_err_own D.A.Block outPtr hout_bnd) (bupd_intro _)]
      sep_frame) ?_
  refine bupd_rest
    (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
      ptsToUninit spFrame 0x3a0 ∗ SavedRegsEncOwn rb ∗
      ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
      PolyEncoderResTag64Own D.A.Block outPtr (.error .serializationInvalid) ∗
      D.A.Heap remP remS)
    (by sep_rw [reclaim_enc_spFrame_uninit spFrame outPtr]; sep_frame) ?_
  exact enc_epilogue_590 D spFrame outPtr pbPtr pb (.error .serializationInvalid)
    physAvail slotsAvail remP remS rb _ hpl hcode hcode_drop_pb
    hsp_align hsp_need hspFrame_eq hp_ge hs_ge
    rfl rfl (simdCalleeSaved_trans hsimd_d16 simdCalleeSaved_eq)

end LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail
