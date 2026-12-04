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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbOuter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbPolys -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb`)

Proves the `0-sorry` `AbiCallOk` contracts `poly_encoder_from_pb_tag64_atom_ok` and
`poly_encoder_from_pb_atom_ok` for `spqr::encoding::polynomial::PolyEncoder::from_pb(outPtr @ x0,
pbPtr @ x1)` (`polyEncoderFromPbAtom`), establishing `PolyEncoderResOwn m.Block outPtr res` and
consuming `ProtoPolyEncoderOwn m.Block pbPtr .full pb` into `ptsToUninit pbPtr 0x38`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder ProtoPolynomialEncoder PolynomialError
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  PointSliceOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGluePoly16Atom dropGlueProtoPolyEncoderAtom polyEncoderFromPbAtom SpqrPolyExtDeps
  PolyEncoderResOwn
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (SpqrDropCodeCtx bupd_rest)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrPolyFromPbCodeCtx SpqrFromPbDeps
  polyEncoderFromPbVal polyEncoder_fromPb_eq_ok
  encFromPbPhysCost encFromPbSlotsCost PolyEncFromPbMaxOk
  encFromPbExactCost PolyEncFromPbExactMaxOk
  encFromPbExactCost_le_mallocPhys encFromPbExactCost_le_mallocSlots
  polyEncFromPbExactMaxOk_of_malloc
  PolyEncoderResTag64Own polyEncoderResTag64Own_entails_resOwn
  mono_rest add_ofNat_bound bv_add_ofNat_add
  SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans
  ZeroHdr24SliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop (UninitSizes uninit_to_sizes)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbAlloc (enc_polys_alloc16)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail (
  polyEncoderFromPbStackNeed SavedRegsEncOwn
  fold_enc_err_own enc_epilogue_590
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbOuter (enc_pts_outer_loop)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbPolys (enc_polys_outer_loop)
open LibsignalBinary.Generated.Spqr (cst16_off180Atom)

export LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail (polyEncoderFromPbStackNeed)

/-! ## 1. ABI Specifications (`Tag64` & Standard `PolyEncoderResOwn`) -/

/-- Allocator-parametric `Tag64` ABI contract for `PolyEncoder::from_pb`. -/
@[expose] def polyEncoderFromPbTag64UnifiedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyEncoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    let costP := encFromPbExactCost allocPhys pb
    let costS := encFromPbExactCost allocSlots pb
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      PolyEncoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      PolyEncFromPbExactMaxOk maxReq pb ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ProtoPolyEncoderOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let costP := encFromPbExactCost allocPhys pb
    let costS := encFromPbExactCost allocSlots pb
    PolyEncoderResTag64Own block outPtr res ∗
    ptsToUninit pbPtr 0x38 ∗
    heap (physAvail - costP) (slotsAvail - costS)

/-- Stronger ABI contract for `PolyEncoder::from_pb` preserving the 64-bit discriminant word. -/
@[expose] def polyEncoderFromPbTag64Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyEncoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    let costP := encFromPbPhysCost pb
    let costS := encFromPbSlotsCost pb
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      PolyEncoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (PolyEncFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ProtoPolyEncoderOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let costP := encFromPbPhysCost pb
    let costS := encFromPbSlotsCost pb
    PolyEncoderResTag64Own block outPtr res ∗
    ptsToUninit pbPtr 0x38 ∗
    heap (physAvail - costP) (slotsAvail - costS)

/-- Rust internal ABI contract for `PolyEncoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def polyEncoderFromPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyEncoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    let costP := encFromPbPhysCost pb
    let costS := encFromPbSlotsCost pb
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      PolyEncoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (PolyEncFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) ∧
      costP ≤ physAvail ∧ costS ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ProtoPolyEncoderOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let costP := encFromPbPhysCost pb
    let costS := encFromPbSlotsCost pb
    PolyEncoderResOwn block outPtr res ∗
    ptsToUninit pbPtr 0x38 ∗
    heap (physAvail - costP) (slotsAvail - costS)

theorem polyEncoderFromPbTag64Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) :
    (polyEncoderFromPbTag64Spec heap block outPtr pbPtr pb res
      physAvail slotsAvail allocSN deallocSN).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem polyEncoderFromPbTag64Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) :
    (polyEncoderFromPbTag64Spec heap block outPtr pbPtr pb res
      physAvail slotsAvail allocSN deallocSN).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem polyEncoderFromPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) :
    (polyEncoderFromPbSpec heap block outPtr pbPtr pb res
      physAvail slotsAvail allocSN deallocSN).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem polyEncoderFromPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN : Nat) :
    (polyEncoderFromPbSpec heap block outPtr pbPtr pb res
      physAvail slotsAvail allocSN deallocSN).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Stack-Bound Duplication & Early Validation Error Exit (`0x584..0x58c -> 0x590`) -/

private def ZSlice (p : BitVec 64) (n : Nat) : SepProp := ZeroHdr24SliceOwn p n

private theorem zslice_zero (p : BitVec 64) : (emp : SepProp) = ZSlice p 0 := rfl

private theorem zslice_eq (p : BitVec 64) (n : Nat) : ZSlice p n = ZeroHdr24SliceOwn p n := rfl

private theorem zslice_step (spFrame : BitVec 64) (off off8 off16 off24 rem : Nat)
    (h1 : off + 8 = off8 := by decide) (h2 : off + 16 = off16 := by decide)
    (h3 : off + 24 = off24 := by decide) (hb24 : (spFrame + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (spFrame + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
      ptsTo (spFrame + BitVec.ofNat 64 off8) .full (leBytes64 2#64) ∗
      ptsTo (spFrame + BitVec.ofNat 64 off16) .full (leBytes64 0#64) ∗
      ZSlice (spFrame + BitVec.ofNat 64 off24) rem) ⊢
      ZSlice (spFrame + BitVec.ofNat 64 off) (rem + 1) := by
  subst h1 h2 h3; unfold ZSlice
  simpa only [ZeroHdr24SliceOwn, ptsToU64, bv_add_ofNat_add] using
    (pure_sepConj_intro_left hb24 Entails.rfl :
      (ptsTo (spFrame + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
        ptsTo ((spFrame + BitVec.ofNat 64 off) + 8#64) .full (leBytes64 2#64) ∗
        ptsTo ((spFrame + BitVec.ofNat 64 off) + 16#64) .full (leBytes64 0#64) ∗
        ZeroHdr24SliceOwn ((spFrame + BitVec.ofNat 64 off) + 24#64) rem) ⊢ _)

attribute [local irreducible] ZSlice

private theorem fold_zslice8 (spFrame : BitVec 64) (off rem : Nat)
    (hsp_bnd : spFrame.toNat + 0x3a0 ≤ 2 ^ 64) (ho : off + 192 ≤ 0x3a0 := by decide) :
    ((ptsTo (spFrame + BitVec.ofNat 64 (off + 0)) .full (leBytes64 0#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 8)) .full (leBytes64 2#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64)) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 24)) .full (leBytes64 0#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 32)) .full (leBytes64 2#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 40)) .full (leBytes64 0#64)) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 48)) .full (leBytes64 0#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 56)) .full (leBytes64 2#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 64)) .full (leBytes64 0#64)) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 72)) .full (leBytes64 0#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 80)) .full (leBytes64 2#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 88)) .full (leBytes64 0#64)) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 96)) .full (leBytes64 0#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 104)) .full (leBytes64 2#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 112)) .full (leBytes64 0#64)) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 120)) .full (leBytes64 0#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 128)) .full (leBytes64 2#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 136)) .full (leBytes64 0#64)) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 144)) .full (leBytes64 0#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 152)) .full (leBytes64 2#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 160)) .full (leBytes64 0#64)) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 168)) .full (leBytes64 0#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 176)) .full (leBytes64 2#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 184)) .full (leBytes64 0#64)) ∗
      ZSlice (spFrame + BitVec.ofNat 64 (off + 192)) rem) ⊢
      ZSlice (spFrame + BitVec.ofNat 64 (off + 0)) (rem + 8) := by
  have hs (d r : Nat) (hd : d + 24 ≤ 192 := by decide) :
      ((ptsTo (spFrame + BitVec.ofNat 64 (off + d)) .full (leBytes64 0#64) ∗
          ptsTo (spFrame + BitVec.ofNat 64 (off + (d + 8))) .full (leBytes64 2#64) ∗
          ptsTo (spFrame + BitVec.ofNat 64 (off + (d + 16))) .full (leBytes64 0#64)) ∗
        ZSlice (spFrame + BitVec.ofNat 64 (off + (d + 24))) r) ⊢
        ZSlice (spFrame + BitVec.ofNat 64 (off + d)) (r + 1) := by
    rw [sepConj_assoc, sepConj_assoc]
    exact zslice_step spFrame (off + d) (off + (d + 8)) (off + (d + 16)) (off + (d + 24)) r
      (by omega) (by omega) (by omega)
      (add_ofNat_bound (n1 := off + d) (n2 := 24) (by omega))
  refine Entails.trans (sepConj_mono_right _ ?_) (hs 0 (rem + 7))
  refine Entails.trans (sepConj_mono_right _ ?_) (hs 24 (rem + 6))
  refine Entails.trans (sepConj_mono_right _ ?_) (hs 48 (rem + 5))
  refine Entails.trans (sepConj_mono_right _ ?_) (hs 72 (rem + 4))
  refine Entails.trans (sepConj_mono_right _ ?_) (hs 96 (rem + 3))
  refine Entails.trans (sepConj_mono_right _ ?_) (hs 120 (rem + 2))
  refine Entails.trans (sepConj_mono_right _ ?_) (hs 144 (rem + 1))
  exact hs 168 rem

private theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow; apply pure_sepConj_elim_left; intro h
  exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

private theorem enc_early_err_584 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_err : MachineRegs)
    (spFrame outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialEncoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hsp_need : polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat)
    (hspFrame_eq : spFrame = rb.sp - 1024#64)
    (hout_bnd : outPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hx0 : rb_err.x0 = outPtr) (hx1 : rb_err.x1 = pbPtr) (hsp_c : rb_err.sp = spFrame)
    (hsimd : SimdCalleeSaved rb rb_err) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x584)
      (ctx ∗ regsOwn rb_err ∗ StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit spFrame 0x3a0 ∗ SavedRegsEncOwn rb ∗
        ptsToUninit outPtr 0x190 ∗ ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
        D.A.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        (PolyEncoderResTag64Own D.A.Block outPtr (.error .serializationInvalid) ∗
          ptsToUninit pbPtr 0x38 ∗
          D.A.Heap (physAvail - encFromPbExactCost D.A.allocPhys pb)
            (slotsAvail - encFromPbExactCost D.A.allocSlots pb))) := by
  have hout_err_split : ptsToUninit outPtr 0x190 =
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
        ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
    change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
    rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 1 + (0x190 - 9)) (by decide),
      ptsToUninit_add (addr := outPtr + 8#64) (m := 1) (n := 0x190 - 9) (by decide),
      show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
  have hrb_norm : rb_err = { rb_err with x0 := outPtr, x1 := pbPtr, sp := spFrame } := by
    cases rb_err; simp at hx0 hx1 hsp_c; subst hx0 hx1 hsp_c; rfl
  rw [hrb_norm, hout_err_split]; clear hrb_norm
  sym_steps to 0x590
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl,
    show BitVec.truncate 8 2#64 = 2#8 from rfl]
  refine bupd_rest
    (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
      ptsToUninit spFrame 0x3a0 ∗ SavedRegsEncOwn rb ∗
      ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
      PolyEncoderResTag64Own D.A.Block outPtr (.error .serializationInvalid) ∗
      D.A.Heap physAvail slotsAvail)
    (by sep_rw [Entails.trans (fold_enc_err_own D.A.Block outPtr hout_bnd) (bupd_intro _)]; sep_frame) ?_
  exact enc_epilogue_590 D spFrame outPtr pbPtr pb (.error .serializationInvalid)
    physAvail slotsAvail physAvail slotsAvail rb _
    hpl hcode hcode_drop_pb hsp_align hsp_need hspFrame_eq
    (Nat.sub_le _ _) (Nat.sub_le _ _) rfl rfl (simdCalleeSaved_trans hsimd simdCalleeSaved_eq)

/-! ## 3. Top-Level `AbiCallOk` Theorems (`poly_encoder_from_pb_tag64_unified_atom_ok` & Legacy Wrappers) -/

set_option maxHeartbeats 400000 in
/-- Allocator-parametric `Tag64` `AbiCallOk` contract for `PolyEncoder::from_pb`. -/
theorem poly_encoder_from_pb_tag64_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbTag64UnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
        outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hcode_p16 : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  have hcode_drop_pb : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb hsp_align
  dsimp only [polyEncoderFromPbTag64UnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hfrom_pb, hout_bnd, hpb_bnd, hmax_ok, hp_cost, hs_cost⟩ => ?_
  have hres_val : polyEncoderFromPbVal pb = res := by
    rw [polyEncoder_fromPb_eq_ok] at hfrom_pb; exact Except.ok.inj hfrom_pb
  have hdup_sp : ∀ (R : SepProp) (post : BitVec 64 → SepProp),
      (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat →
        Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id)
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗ R) post) →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗ R) post := by
    intro R post hk
    refine Reaches.mono_pre (by
      sep_rw [stackBelow_dup_bound rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed)]
      sep_perm : _ ⊢ ⌜polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗ R)) ?_
    exact Reaches.pure_left hk
  apply hdup_sp; clear hdup_sp; intro hsp_need
  -- Unpack `ProtoPolyEncoderOwn D.A.Block pbPtr .full pb`:
  have hex_front : ∀ (P R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id) (P ∗ (ctx ∗ regsOwn rb ∗ R)) post →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id) (ctx ∗ regsOwn rb ∗ (P ∗ R)) post :=
    fun _ _ _ h => Reaches.mono_pre (by sep_perm) h
  refine mono_rest (hex_front _ _ _ ?_) (by
    sep_perm : _ ⊢ ProtoPolyEncoderOwn D.A.Block pbPtr .full pb ∗
      (StackBelow rb.sp (polyEncoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        ptsToUninit outPtr 0x190 ∗ D.A.Heap physAvail slotsAvail))
  clear hex_front
  unfold ProtoPolyEncoderOwn
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad4 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hpad4⟩ => ?_
  have hex_n1 : ∀ (P Q R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id) (P ∗ (ctx ∗ regsOwn rb ∗ (Q ∗ R))) post →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id) ((P ∗ Q) ∗ (ctx ∗ regsOwn rb ∗ R)) post :=
    fun _ _ _ _ h => Reaches.mono_pre (by sep_perm) h
  apply hex_n1; clear hex_n1
  unfold SpqrNestedByteVecOwn
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ptsCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ptsOuterBuf => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hpb0_24, hpts_le_cap, hpts_cap63, hpts_ne, hpts_al, hpts_bnd⟩ => ?_
  have hex_n2 : ∀ (P Q R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id) (Q ∗ (ctx ∗ regsOwn rb ∗ (P ∗ R))) post →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id) (P ∗ (ctx ∗ regsOwn rb ∗ (Q ∗ R))) post :=
    fun _ _ _ _ h => Reaches.mono_pre (by sep_perm) h
  apply hex_n2; clear hex_n2
  have hex_n3 : ∀ (P Q R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id) (P ∗ (ctx ∗ regsOwn rb ∗ (Q ∗ R))) post →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id) ((P ∗ Q) ∗ (ctx ∗ regsOwn rb ∗ R)) post :=
    fun _ _ _ _ h => Reaches.mono_pre (by sep_perm) h
  apply hex_n3; clear hex_n3
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun polysCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun polysOuterBuf => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left
    fun ⟨hpb24_24, hpolys_le_cap, hpolys_cap63, hpolys_ne, hpolys_al, hpolys_bnd⟩ => ?_
  simp only [↓reduceIte, bv_add_ofNat_add, Nat.reduceAdd]
  have hpts_len63 : pb.pts.length < 2 ^ 63 := by
    clear hpb0_24 hpb24_24 hpts_bnd hpolys_bnd hpts_cap63 hpolys_cap63; omega
  have hpolys_len63 : pb.polys.length < 2 ^ 63 := by
    clear hpb0_24 hpb24_24 hpts_bnd hpolys_bnd hpts_cap63 hpolys_cap63; omega
  set ptsTailOwn : SepProp :=
    if ptsCap = 0 then emp
    else SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
      (ptsToUninit (ptsOuterBuf + BitVec.ofNat 64 (pb.pts.length * 24))
          ((ptsCap - pb.pts.length) * 24) ∗
        D.A.Block ptsOuterBuf (ptsCap * 24))
  set polysTailOwn : SepProp :=
    if polysCap = 0 then emp
    else SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
      (ptsToUninit (polysOuterBuf + BitVec.ofNat 64 (pb.polys.length * 24))
          ((polysCap - pb.polys.length) * 24) ∗
        D.A.Block polysOuterBuf (polysCap * 24))
  have hfold_pts_nested :
      (ptsToU64 pbPtr .full (BitVec.ofNat 64 ptsCap) ∗
        ptsToU64 (pbPtr + 8#64) .full ptsOuterBuf ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗ ptsTailOwn) ⊢
        SpqrNestedByteVecOwn D.A.Block pbPtr .full pb.pts := by
    unfold SpqrNestedByteVecOwn; dsimp only [ptsTailOwn]
    refine Entails.trans ?_ (sepExists_intro _ ptsCap)
    refine Entails.trans ?_ (sepExists_intro _ ptsOuterBuf)
    simp only [↓reduceIte]
    exact pure_sepConj_intro_left ⟨hpb0_24, hpts_le_cap, hpts_cap63, hpts_ne, hpts_al, hpts_bnd⟩
      (by sep_cancel)
  have hfold_polys_nested :
      (ptsToU64 (pbPtr + 24#64) .full (BitVec.ofNat 64 polysCap) ∗
        ptsToU64 (pbPtr + 32#64) .full polysOuterBuf ∗
        ptsToU64 (pbPtr + 40#64) .full (BitVec.ofNat 64 pb.polys.length) ∗ polysTailOwn) ⊢
        SpqrNestedByteVecOwn D.A.Block (pbPtr + 0x18#64) .full pb.polys := by
    unfold SpqrNestedByteVecOwn; dsimp only [polysTailOwn]
    refine Entails.trans ?_ (sepExists_intro _ polysCap)
    refine Entails.trans ?_ (sepExists_intro _ polysOuterBuf)
    simp only [↓reduceIte, bv_add_ofNat_add, Nat.reduceAdd]
    exact pure_sepConj_intro_left
      ⟨hpb24_24, hpolys_le_cap, hpolys_cap63, hpolys_ne, hpolys_al, hpolys_bnd⟩ (by sep_cancel)
  have hrepack_pb_all :
      (ptsToU64 pbPtr .full (BitVec.ofNat 64 ptsCap) ∗
        ptsToU64 (pbPtr + 8#64) .full ptsOuterBuf ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗ ptsTailOwn ∗
        ptsToU64 (pbPtr + 24#64) .full (BitVec.ofNat 64 polysCap) ∗
        ptsToU64 (pbPtr + 32#64) .full polysOuterBuf ∗
        ptsToU64 (pbPtr + 40#64) .full (BitVec.ofNat 64 pb.polys.length) ∗ polysTailOwn ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ ptsTo (pbPtr + 0x34#64) .full pad4) ⊢
        ProtoPolyEncoderOwn D.A.Block pbPtr .full pb := by
    sep_rw [hfold_pts_nested, hfold_polys_nested]
    unfold ProtoPolyEncoderOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    exact pure_sepConj_intro_left ⟨hpb_bnd, hpad4⟩ (by sep_cancel)
  clear hpb0_24 hpb24_24 hpts_bnd hpolys_bnd hpts_cap63 hpolys_cap63
  -- Allocate `1024` (`0x400`) bytes of stack frame: `0x3a0` locals + `96` saved regs
  have h1024 : 1024 ≤ rb.sp.toNat := by unfold polyEncoderFromPbStackNeed at hsp_need; omega
  unfold polyEncoderFromPbStackNeed
  sym_stack_alloc 1024
  rw [Nat.add_sub_cancel_left]
  set spFrame := rb.sp - 1024#64
  have hsp_fr_nat : spFrame.toNat = rb.sp.toNat - 1024 := by
    dsimp only [spFrame]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h1024)]; rfl
  have hsp_fr_al : spFrame.toNat % 16 = 0 := by rw [hsp_fr_nat]; omega
  have hsp_fr_bnd : spFrame.toNat + 0x3a0 ≤ 2 ^ 64 := by have := rb.sp.isLt; rw [hsp_fr_nat]; omega
  have hsp_split1024 : ptsToUninit spFrame 1024 =
      (ptsToUninit spFrame 0x3a0 ∗ UninitSizes (rb.sp - 96#64) [16, 16, 16, 16, 16, 16]) := by
    change ptsToUninit spFrame (0x3a0 + 96) = _
    rw [ptsToUninit_add (addr := spFrame) (m := 0x3a0) (n := 96) (by decide),
      show spFrame + 0x3a0#64 = rb.sp - 96#64 by
        dsimp only [spFrame]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    congr 1
    simpa using uninit_to_sizes [16, 16, 16, 16, 16, 16] (rb.sp - 96#64) (by decide)
  rw [hsp_split1024]; dsimp only [UninitSizes]
  simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
  have hrb01 : regsOwn rb = regsOwn { rb with x0 := outPtr, x1 := pbPtr } := by
    congr 1; cases rb; simp at hx0 hx1; subst hx0 hx1; rfl
  rw [hrb01]; clear hrb01
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢ ctx ∗ regsOwn { rb with x0 := outPtr, x1 := pbPtr } ∗
      (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
        ptsToUninit spFrame 0x3a0 ∗
        (ptsToUninit (rb.sp - 96#64) 16 ∗ ptsToUninit (rb.sp - 96#64 + 16#64) 16 ∗
          ptsToUninit (rb.sp - 96#64 + 32#64) 16 ∗ ptsToUninit (rb.sp - 96#64 + 48#64) 16 ∗
          ptsToUninit (rb.sp - 96#64 + 64#64) 16 ∗ ptsToUninit (rb.sp - 96#64 + 80#64) 16) ∗
        ptsToU64 pbPtr .full (BitVec.ofNat 64 ptsCap) ∗
        ptsToU64 (pbPtr + 8#64) .full ptsOuterBuf ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗ ptsTailOwn ∗
        ptsToU64 (pbPtr + 24#64) .full (BitVec.ofNat 64 polysCap) ∗
        ptsToU64 (pbPtr + 32#64) .full polysOuterBuf ∗
        ptsToU64 (pbPtr + 40#64) .full (BitVec.ofNat 64 pb.polys.length) ∗ polysTailOwn ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ ptsTo (pbPtr + 0x34#64) .full pad4 ∗
        ptsToUninit outPtr 0x190 ∗ D.A.Heap physAvail slotsAvail)) ?_
  sym_steps to 0x28
  have hoff (a b : BitVec 64) (h : -96#64 + a = -1024#64 + b) :
      rb.sp - 96#64 + a = (rb.sp - 1024#64) + b := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, h]
  have hsp_norm_cur : rb.sp - 96#64 - 0x3a0#64 = spFrame := by
    dsimp only [spFrame]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hx29_norm : rb.sp - 96#64 = spFrame + 0x3a0#64 := by
    dsimp only [spFrame]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [hoff 16#64 0x3b0#64 rfl, hoff 32#64 0x3c0#64 rfl, hoff 48#64 0x3d0#64 rfl,
    hoff 64#64 0x3e0#64 rfl, hoff 80#64 0x3f0#64 rfl]
  simp only [hsp_norm_cur]
  sym_branch hcbz_pts
  · -- `pb.pts = []` (`28: cbz x8, 0x224`):
    have hpts_len0 : pb.pts.length = 0 := by
      have htn := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_pts)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpts_len63 (by decide))] at htn
      exact htn
    have hpts_nil : pb.pts = [] := List.eq_nil_of_length_eq_zero hpts_len0
    sym_steps
    sym_branch hbne_polys16
    · -- `pb.polys.length ≠ 16` (`228: b.ne 0x584`):
      have hpolys_ne16 : pb.polys.length ≠ 16 := by intro h16; simp [h16] at hbne_polys16
      have hres_err : res = .error .serializationInvalid := by
        rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_nil, hpolys_ne16]
      subst hres_err
      refine mono_rest (enc_early_err_584 D rb _ spFrame outPtr pbPtr pb
        physAvail slotsAvail hpl hcode hcode_drop_pb
        hsp_align hsp_need rfl hout_bnd rfl rfl rfl simdCalleeSaved_eq) ?_
      sep_rw [hrepack_pb_all]; unfold SavedRegsEncOwn; sep_perm
    · -- `pb.polys.length = 16` (`0x22c..0x490 -> enc_polys_outer_loop`):
      have hpolys16 : pb.polys.length = 16 := by
        rw [bne_eq_false_iff_eq] at hbne_polys16
        have htn := congrArg BitVec.toNat hbne_polys16
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpolys_len63 (by decide))] at htn
        exact htn
      obtain ⟨h2_max, hall_polys_max⟩ := hmax_ok.2 (by simp [hpts_nil]) hpolys16
      have hpolys_cap_ne0 : polysCap ≠ 0 := by omega
      have hsp_split_polys : ptsToUninit spFrame 0x3a0 =
          (ptsToUninit spFrame 0x38 ∗ ptsToUninit (spFrame + 0x38#64) 16 ∗
            ptsToUninit (spFrame + 0x48#64) 384 ∗ ptsToUninit (spFrame + 0x1c8#64) 24 ∗
            ptsToUninit (spFrame + 0x1e0#64) 384 ∗ ptsToUninit (spFrame + 0x360#64) 32 ∗
            ptsToUninit (spFrame + 0x380#64) 24 ∗ ptsToUninit (spFrame + 0x398#64) 8) := by
        have hs : ptsToUninit spFrame 0x3a0 =
            UninitSizes spFrame [0x38, 16, 384, 24, 384, 32, 24, 8] := by
          simpa using uninit_to_sizes [0x38, 16, 384, 24, 384, 32, 24, 8] spFrame (by decide)
        rw [hs]; dsimp only [UninitSizes]; simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
      rw [hsp_split_polys]
      dsimp only [polysTailOwn]; simp only [hpolys_cap_ne0, ↓reduceIte]
      let pbRestPolys : SepProp :=
        SpqrNestedByteVecOwn D.A.Block pbPtr .full pb.pts ∗
        ptsToU64 (pbPtr + 24#64) .full (BitVec.ofNat 64 polysCap) ∗
        ptsToU64 (pbPtr + 32#64) .full polysOuterBuf ∗
        ptsToU64 (pbPtr + 40#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
        (ptsToUninit (polysOuterBuf + BitVec.ofNat 64 (pb.polys.length * 24))
            ((polysCap - pb.polys.length) * 24) ∗
          D.A.Block polysOuterBuf (polysCap * 24)) ∗
        ptsTo (pbPtr + 0x34#64) .full pad4
      have hrepack_polys : (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
          ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRestPolys) ⊢
          ProtoPolyEncoderOwn D.A.Block pbPtr .full pb := by
        dsimp only [pbRestPolys]
        have hf2 : (ptsToU64 (pbPtr + 24#64) .full (BitVec.ofNat 64 polysCap) ∗
            ptsToU64 (pbPtr + 32#64) .full polysOuterBuf ∗
            ptsToU64 (pbPtr + 40#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
            (SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
              (ptsToUninit (polysOuterBuf + BitVec.ofNat 64 (pb.polys.length * 24))
                  ((polysCap - pb.polys.length) * 24) ∗
                D.A.Block polysOuterBuf (polysCap * 24)))) ⊢
            SpqrNestedByteVecOwn D.A.Block (pbPtr + 0x18#64) .full pb.polys := by
          simpa only [polysTailOwn, hpolys_cap_ne0, ↓reduceIte] using hfold_polys_nested
        sep_rw [hf2]
        unfold ProtoPolyEncoderOwn
        refine Entails.trans ?_ (sepExists_intro _ pad4)
        exact pure_sepConj_intro_left ⟨hpb_bnd, hpad4⟩ (by sep_cancel)
      have hp16 : 16 * D.A.allocPhys 2 ≤ physAvail := by
        unfold encFromPbExactCost at hp_cost
        simp only [hpts_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hpolys16, beq_self_eq_true] at hp_cost; omega
      have hs16 : 16 * D.A.allocSlots 2 ≤ slotsAvail := by
        unfold encFromPbExactCost at hs_cost
        simp only [hpts_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hpolys16, beq_self_eq_true] at hs_cost; omega
      let frameAlloc : SepProp :=
        ptsToUninit (spFrame + 0x48#64) 384 ∗ ptsToUninit (spFrame + 0x1c8#64) 24 ∗
        ptsToUninit (spFrame + 0x360#64) 32 ∗ ptsToUninit (spFrame + 0x380#64) 24 ∗
        ptsToUninit (spFrame + 0x398#64) 8 ∗ SavedRegsEncOwn rb ∗
        ptsToUninit outPtr 0x190 ∗
        SpqrByteVecSliceOwn D.A.Block polysOuterBuf .full pb.polys ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        SpqrNestedByteVecOwn D.A.Block pbPtr .full pb.pts ∗
        ptsToU64 (pbPtr + 24#64) .full (BitVec.ofNat 64 polysCap) ∗
        ptsToU64 (pbPtr + 40#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
        (ptsToUninit (polysOuterBuf + BitVec.ofNat 64 (pb.polys.length * 24))
            ((polysCap - pb.polys.length) * 24) ∗
          D.A.Block polysOuterBuf (polysCap * 24)) ∗
        ptsTo (pbPtr + 0x34#64) .full pad4
      refine mono_rest (enc_polys_alloc16 D rb _ spFrame outPtr pbPtr polysOuterBuf
        physAvail slotsAvail (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed))
        frameAlloc _ hpl hcode hro hsp_fr_al hsp_fr_bnd (Nat.le_max_left _ _)
        h2_max hp16 hs16 rfl rfl hx29_norm rfl simdCalleeSaved_eq ?_) (by
        sep_rw [hfold_pts_nested]; dsimp only [frameAlloc]; unfold SavedRegsEncOwn; sep_perm)
      intro rb_loop hl22 hl23 hl24 hl28 hl29 hlsp hlsimd
      refine mono_rest (enc_polys_outer_loop D rb spFrame outPtr pbPtr polysOuterBuf pb res
        pbRestPolys physAvail slotsAvail
        hpl hcode hcode_p16 hcode_drop_pb hsp_align hsp_need rfl hsp_fr_al hsp_fr_bnd
        hout_bnd hall_polys_max hrepack_polys
        15 0 [] (List.replicate 16 { coefficients := [] }) pb.polys
        (physAvail - 16 * D.A.allocPhys 2) (slotsAvail - 16 * D.A.allocSlots 2) rb_loop
        rfl rfl rfl (by simp) hpolys16
        (by
          rw [← hres_val]; unfold polyEncoderFromPbVal
          simp only [hpts_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hpolys16, beq_self_eq_true, List.nil_append]
          cases CryptoVerification.LibsignalSpqrV1.PolyEncoder.decodePbPolys pb.polys <;>
            cases PolyCodecFromPbBase.decodePbPolysVal pb.polys <;> rfl)
        (by
          unfold encFromPbExactCost at hp_cost ⊢
          simp only [hpts_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hpolys16, beq_self_eq_true] at hp_cost ⊢; omega)
        (by
          unfold encFromPbExactCost at hs_cost ⊢
          simp only [hpts_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hpolys16, beq_self_eq_true] at hs_cost ⊢; omega)
        hl22 hl23 hl24 hl28 hl29 hlsp hlsimd) ?_
      dsimp only [frameAlloc, pbRestPolys, List.nil_append]; sep_perm
  · -- `pb.pts ≠ []` (`2c: cbnz x9, 0x584`):
    have hpts_ne0 : pb.pts.length ≠ 0 := by intro h0; simp [h0] at hcbz_pts
    have hpts_not_empty : (!pb.pts.isEmpty) = true := by
      simp [List.eq_nil_iff_length_eq_zero.not.mpr hpts_ne0]
    sym_branch hcbnz_polys
    · -- `pb.polys ≠ []` (`2c -> 0x584`):
      have hpolys_ne0 : pb.polys.length ≠ 0 := by intro h0; simp [h0] at hcbnz_polys
      have hpolys_not_empty : (!pb.polys.isEmpty) = true := by
        simp [List.eq_nil_iff_length_eq_zero.not.mpr hpolys_ne0]
      have hres_err : res = .error .serializationInvalid := by
        rw [← hres_val]; unfold polyEncoderFromPbVal; simp [hpts_not_empty, hpolys_not_empty]
      subst hres_err
      refine mono_rest (enc_early_err_584 D rb _ spFrame outPtr pbPtr pb
        physAvail slotsAvail hpl hcode hcode_drop_pb
        hsp_align hsp_need rfl hout_bnd rfl rfl rfl simdCalleeSaved_eq) ?_
      sep_rw [hrepack_pb_all]; unfold SavedRegsEncOwn; sep_perm
    · -- `pb.polys = []` (`30: cmp x8, #0x10; 34: b.ne 0x584`):
      have hpolys_len0 : pb.polys.length = 0 := by
        rw [bne_eq_false_iff_eq] at hcbnz_polys
        have htn := congrArg BitVec.toNat hcbnz_polys
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpolys_len63 (by decide))] at htn
        exact htn
      have hpolys_nil : pb.polys = [] := List.eq_nil_of_length_eq_zero hpolys_len0
      sym_steps
      sym_branch hbne_pts16
      · -- `pb.pts.length ≠ 16` (`34 -> 0x584`):
        have hpts_ne16 : pb.pts.length ≠ 16 := by intro h16; simp [h16] at hbne_pts16
        have hres_err : res = .error .serializationInvalid := by
          rw [← hres_val]; unfold polyEncoderFromPbVal
          simp [hpts_not_empty, hpolys_nil, hpts_ne16]
        subst hres_err
        refine mono_rest (enc_early_err_584 D rb _ spFrame outPtr pbPtr pb
          physAvail slotsAvail hpl hcode hcode_drop_pb
          hsp_align hsp_need rfl hout_bnd rfl rfl rfl simdCalleeSaved_eq) ?_
        sep_rw [hrepack_pb_all]; unfold SavedRegsEncOwn; sep_perm
      · -- `pb.pts.length = 16 ∧ pb.polys = []` (`0x38..0x100 -> enc_pts_outer_loop`):
        have hpts16 : pb.pts.length = 16 := by
          rw [bne_eq_false_iff_eq] at hbne_pts16
          have htn := congrArg BitVec.toNat hbne_pts16
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpts_len63 (by decide))] at htn
          exact htn
        have hall_pts_max := hmax_ok.1 hpts_not_empty (by simp [hpolys_nil]) hpts16
        have hpts_cap_ne0 : ptsCap ≠ 0 := by omega
        have hsp_split_pts : ptsToUninit spFrame 0x3a0 =
            (ptsToUninit spFrame 0x38 ∗ ptsToUninit (spFrame + 0x38#64) 8 ∗
              ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
              ptsToUninit (spFrame + 0x1c8#64) 24 ∗ ptsToUninit (spFrame + 0x1e0#64) 384 ∗
              ptsToUninit (spFrame + 0x360#64) 64) := by
          have hs : ptsToUninit spFrame 0x3a0 =
              UninitSizes spFrame [0x38, 8, 8, 384, 24, 384, 64] := by
            simpa using uninit_to_sizes [0x38, 8, 8, 384, 24, 384, 64] spFrame (by decide)
          rw [hs]; dsimp only [UninitSizes]; simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
        have h384_pts_grid : ptsToUninit (spFrame + 0x1e0#64) 384 =
            UninitSizes (spFrame + 0x1e0#64) ([16, 16] ++ List.replicate 44 8) := by
          rw [show (384 : Nat) = ([16, 16] ++ List.replicate 44 8).sum by decide]
          exact uninit_to_sizes ([16, 16] ++ List.replicate 44 8) (spFrame + 0x1e0#64) (by decide)
        rw [hsp_split_pts, h384_pts_grid]
        dsimp only [List.replicate, List.cons_append, List.nil_append, UninitSizes]
        simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
        sym_steps to 0x104
        simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl,
          show BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 from rfl]
        have hsp480 : ptsTo (spFrame + 480#64) .full (leBytes64 0#64 ++ leBytes64 2#64) =
            (ptsTo (spFrame + 480#64) .full (leBytes64 0#64) ∗
              ptsTo (spFrame + 488#64) .full (leBytes64 2#64)) := by
          rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length, bv_add_ofNat_add]
        have hsp496 : ptsTo (spFrame + 496#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
            (ptsTo (spFrame + 496#64) .full (leBytes64 0#64) ∗
              ptsTo (spFrame + 504#64) .full (leBytes64 0#64)) := by
          rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length, bv_add_ofNat_add]
        rw [hsp480, hsp496]
        have hz_hi8 := fold_zslice8 spFrame 672 0 hsp_fr_bnd
        have hz_lo8 := fold_zslice8 spFrame 480 8 hsp_fr_bnd
        simp only [Nat.reduceAdd] at hz_hi8 hz_lo8
        dsimp only [ptsTailOwn]; simp only [hpts_cap_ne0, ↓reduceIte]
        let pbRestPts : SepProp :=
          ptsToU64 pbPtr .full (BitVec.ofNat 64 ptsCap) ∗
          ptsToU64 (pbPtr + 8#64) .full ptsOuterBuf ∗
          ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
          (ptsToUninit (ptsOuterBuf + BitVec.ofNat 64 (pb.pts.length * 24))
              ((ptsCap - pb.pts.length) * 24) ∗
            D.A.Block ptsOuterBuf (ptsCap * 24)) ∗
          SpqrNestedByteVecOwn D.A.Block (pbPtr + 0x18#64) .full pb.polys ∗
          ptsTo (pbPtr + 0x34#64) .full pad4
        have hrepack_pts : (SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
            ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ pbRestPts) ⊢
            ProtoPolyEncoderOwn D.A.Block pbPtr .full pb := by
          dsimp only [pbRestPts]
          have hf1 : (ptsToU64 pbPtr .full (BitVec.ofNat 64 ptsCap) ∗
              ptsToU64 (pbPtr + 8#64) .full ptsOuterBuf ∗
              ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
              (SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
                (ptsToUninit (ptsOuterBuf + BitVec.ofNat 64 (pb.pts.length * 24))
                    ((ptsCap - pb.pts.length) * 24) ∗
                  D.A.Block ptsOuterBuf (ptsCap * 24)))) ⊢
              SpqrNestedByteVecOwn D.A.Block pbPtr .full pb.pts := by
            simpa only [ptsTailOwn, hpts_cap_ne0, ↓reduceIte] using hfold_pts_nested
          sep_rw [hf1]
          unfold ProtoPolyEncoderOwn
          refine Entails.trans ?_ (sepExists_intro _ pad4)
          exact pure_sepConj_intro_left ⟨hpb_bnd, hpad4⟩ (by sep_cancel)
        refine mono_rest (enc_pts_outer_loop D rb spFrame outPtr pbPtr ptsOuterBuf pb res
          pbRestPts physAvail slotsAvail
          hpl hcode hcode_p16 hcode_drop_pb hsp_align hsp_need rfl hsp_fr_al hsp_fr_bnd
          hout_bnd hall_pts_max hrepack_pts
          15 0 [] pb.pts physAvail slotsAvail _
          rfl rfl (by simp) hpts16
          (by
            rw [← hres_val]; unfold polyEncoderFromPbVal
            simp only [hpts_not_empty, ↓reduceIte, hpolys_nil, List.isEmpty_nil, Bool.not_true,
              hpts16, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, List.nil_append]
            cases PolyCodecFromPbBase.decodePbPointsVal pb.pts <;> rfl)
          (by
            unfold encFromPbExactCost at hp_cost ⊢
            simp only [hpts_not_empty, ↓reduceIte, hpolys_nil, List.isEmpty_nil,
              hpts16, beq_self_eq_true, Bool.and_self] at hp_cost ⊢; omega)
          (by
            unfold encFromPbExactCost at hs_cost ⊢
            simp only [hpts_not_empty, ↓reduceIte, hpolys_nil, List.isEmpty_nil,
              hpts16, beq_self_eq_true, Bool.and_self] at hs_cost ⊢; omega)
          rfl rfl rfl rfl rfl rfl simdCalleeSaved_eq) ?_
        dsimp only [PointSliceOwn, pbRestPts]
        sep_rw [hfold_polys_nested]
        rw [emp_sepConj, show (spFrame + 0x1e0#64) + BitVec.ofNat 64 (0 * 24) = spFrame + 480#64 by
          simp, ← zslice_eq]
        refine Entails.trans
          (Entails.of_eq ((sepConj_emp _).symm.trans (congrArg _ (zslice_zero (spFrame + 864#64))))) ?_
        refine Entails.trans (by
          unfold ptsToU64 ptsToU32 SavedRegsEncOwn
          sep_perm : _ ⊢
            ((ptsTo (spFrame + 480#64) .full (leBytes64 0#64) ∗
                ptsTo (spFrame + 488#64) .full (leBytes64 2#64) ∗
                ptsTo (spFrame + 496#64) .full (leBytes64 0#64)) ∗
              (ptsTo (spFrame + 504#64) .full (leBytes64 0#64) ∗
                ptsTo (spFrame + 512#64) .full (leBytes64 2#64) ∗
                ptsTo (spFrame + 520#64) .full (leBytes64 0#64)) ∗
              (ptsTo (spFrame + 528#64) .full (leBytes64 0#64) ∗
                ptsTo (spFrame + 536#64) .full (leBytes64 2#64) ∗
                ptsTo (spFrame + 544#64) .full (leBytes64 0#64)) ∗
              (ptsTo (spFrame + 552#64) .full (leBytes64 0#64) ∗
                ptsTo (spFrame + 560#64) .full (leBytes64 2#64) ∗
                ptsTo (spFrame + 568#64) .full (leBytes64 0#64)) ∗
              (ptsTo (spFrame + 576#64) .full (leBytes64 0#64) ∗
                ptsTo (spFrame + 584#64) .full (leBytes64 2#64) ∗
                ptsTo (spFrame + 592#64) .full (leBytes64 0#64)) ∗
              (ptsTo (spFrame + 600#64) .full (leBytes64 0#64) ∗
                ptsTo (spFrame + 608#64) .full (leBytes64 2#64) ∗
                ptsTo (spFrame + 616#64) .full (leBytes64 0#64)) ∗
              (ptsTo (spFrame + 624#64) .full (leBytes64 0#64) ∗
                ptsTo (spFrame + 632#64) .full (leBytes64 2#64) ∗
                ptsTo (spFrame + 640#64) .full (leBytes64 0#64)) ∗
              (ptsTo (spFrame + 648#64) .full (leBytes64 0#64) ∗
                ptsTo (spFrame + 656#64) .full (leBytes64 2#64) ∗
                ptsTo (spFrame + 664#64) .full (leBytes64 0#64)) ∗
              ((ptsTo (spFrame + 672#64) .full (leBytes64 0#64) ∗
                  ptsTo (spFrame + 680#64) .full (leBytes64 2#64) ∗
                  ptsTo (spFrame + 688#64) .full (leBytes64 0#64)) ∗
                (ptsTo (spFrame + 696#64) .full (leBytes64 0#64) ∗
                  ptsTo (spFrame + 704#64) .full (leBytes64 2#64) ∗
                  ptsTo (spFrame + 712#64) .full (leBytes64 0#64)) ∗
                (ptsTo (spFrame + 720#64) .full (leBytes64 0#64) ∗
                  ptsTo (spFrame + 728#64) .full (leBytes64 2#64) ∗
                  ptsTo (spFrame + 736#64) .full (leBytes64 0#64)) ∗
                (ptsTo (spFrame + 744#64) .full (leBytes64 0#64) ∗
                  ptsTo (spFrame + 752#64) .full (leBytes64 2#64) ∗
                  ptsTo (spFrame + 760#64) .full (leBytes64 0#64)) ∗
                (ptsTo (spFrame + 768#64) .full (leBytes64 0#64) ∗
                  ptsTo (spFrame + 776#64) .full (leBytes64 2#64) ∗
                  ptsTo (spFrame + 784#64) .full (leBytes64 0#64)) ∗
                (ptsTo (spFrame + 792#64) .full (leBytes64 0#64) ∗
                  ptsTo (spFrame + 800#64) .full (leBytes64 2#64) ∗
                  ptsTo (spFrame + 808#64) .full (leBytes64 0#64)) ∗
                (ptsTo (spFrame + 816#64) .full (leBytes64 0#64) ∗
                  ptsTo (spFrame + 824#64) .full (leBytes64 2#64) ∗
                  ptsTo (spFrame + 832#64) .full (leBytes64 0#64)) ∗
                (ptsTo (spFrame + 840#64) .full (leBytes64 0#64) ∗
                  ptsTo (spFrame + 848#64) .full (leBytes64 2#64) ∗
                  ptsTo (spFrame + 856#64) .full (leBytes64 0#64)) ∗
                ZSlice (spFrame + 864#64) 0)) ∗
            (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
              ptsToUninit spFrame 0x38 ∗ ptsTo (spFrame + 56#64) .full (leBytes64 outPtr) ∗
              ptsToUninit (spFrame + 0x40#64) 8 ∗ ptsToUninit (spFrame + 0x48#64) 384 ∗
              ptsToUninit (spFrame + 0x1c8#64) 24 ∗
              ptsToUninit (spFrame + 0x360#64) 64 ∗ SavedRegsEncOwn rb ∗
              ptsToUninit outPtr 0x190 ∗
              SpqrByteVecSliceOwn D.A.Block ptsOuterBuf .full pb.pts ∗
              ptsTo (pbPtr + 0x30#64) .full (leBytes32 pb.idx) ∗
              (ptsTo pbPtr .full (leBytes64 (BitVec.ofNat 64 ptsCap)) ∗
                ptsTo (pbPtr + 8#64) .full (leBytes64 ptsOuterBuf) ∗
                ptsTo (pbPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 pb.pts.length)) ∗
                (ptsToUninit (ptsOuterBuf + BitVec.ofNat 64 (pb.pts.length * 24))
                    ((ptsCap - pb.pts.length) * 24) ∗
                  D.A.Block ptsOuterBuf (ptsCap * 24)) ∗
                SpqrNestedByteVecOwn D.A.Block (pbPtr + 0x18#64) .full pb.polys ∗
                ptsTo (pbPtr + 0x34#64) .full pad4) ∗
              D.A.Heap physAvail slotsAvail)) ?_
        have hz16 : _ ⊢ ZSlice (spFrame + 480#64) 16 :=
          Entails.trans
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ hz_hi8))))))))
            hz_lo8
        refine Entails.trans (sepConj_mono hz16 Entails.rfl) ?_
        unfold ptsToU64 ptsToU32; sep_perm

/-- Atom-level `Tag64` `AbiCallOk` contract for `PolyEncoder::from_pb` (`polyEncoderFromPbAtom`). -/
theorem poly_encoder_from_pb_tag64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbTag64Spec m.Heap m.Block outPtr pbPtr pb res
        physAvail slotsAvail allocSN deallocSN) := by
  let D := SpqrFromPbDeps.ofPolyExtDeps hdeps
  have hraw := poly_encoder_from_pb_tag64_unified_atom_ok D outPtr pbPtr pb res physAvail slotsAvail hpl hctx
  refine AbiCallOk.conseq
    (spec := polyEncoderFromPbTag64UnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
      outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hraw
  · dsimp only [polyEncoderFromPbTag64Spec, polyEncoderFromPbTag64UnifiedSpec, D,
      SpqrFromPbDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfrom, hout_b, hpb_b, hmax, hp, hs⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hfrom, hout_b, hpb_b,
      polyEncFromPbExactMaxOk_of_malloc hmax hp,
      Nat.le_trans (encFromPbExactCost_le_mallocPhys pb) hp,
      Nat.le_trans (encFromPbExactCost_le_mallocSlots pb) hs⟩ Entails.rfl
  · dsimp only [polyEncoderFromPbTag64Spec, polyEncoderFromPbTag64UnifiedSpec, D,
      SpqrFromPbDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface]
    exact sepConj_mono_right _ (sepConj_mono_right _
      (m.Heap_mono
        (Nat.sub_le_sub_left (encFromPbExactCost_le_mallocPhys pb) physAvail)
        (Nat.sub_le_sub_left (encFromPbExactCost_le_mallocSlots pb) slotsAvail)))

/-- Atom-level `AbiCallOk` contract for `PolyEncoder::from_pb` (`polyEncoderFromPbAtom`). -/
theorem poly_encoder_from_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbSpec m.Heap m.Block outPtr pbPtr pb res
        physAvail slotsAvail allocSN deallocSN) := by
  intro rb cap hsp_al hcap
  have htag := poly_encoder_from_pb_tag64_atom_ok m outPtr pbPtr pb res
    physAvail slotsAvail allocSN deallocSN reallocSN hpl hctx hdeps rb cap hsp_al hcap
  refine Reaches.mono_post ?_ htag
  intro pc'
  refine sepConj_mono_right _ ?_
  apply sepExists_elim; intro rb'
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (polyEncoderResTag64Own_entails_resOwn m.Block outPtr res))))

end LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb
