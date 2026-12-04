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
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbOuter -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::from_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb`)

Proves the `0-sorry` `AbiCallOk` contract `poly_decoder_from_pb_atom_ok` for
`spqr::encoding::polynomial::PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`
(`polyDecoderFromPbAtom`), establishing `PolyDecoderResOwn m.Block outPtr res` (including
`⌜PolyDecoderWf dec⌝` on `.ok dec`) and consuming `ProtoPolyDecoderOwn m.Block pbPtr .full pb`
into `ptsToUninit pbPtr 0x28`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_right
  sepExists_sepConj_left pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_append ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder ProtoPolynomialDecoder PolynomialError
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn SortedSetSliceOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGlueSortedSet16Atom polyDecoderFromPbAtom SpqrPolyExtDeps PolyDecoderResOwn
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropCodeCtx DropSliceReady byteVecSliceOwn_to_dropSliceReady_gen bupd_rest cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrPolyFromPbCodeCtx SpqrFromPbDeps
  decodeDecoderPbPtsVal polyDecoderFromPbVal polyDecoder_fromPb_eq_ok
  decFromPbPhysCost decFromPbSlotsCost PolyDecFromPbMaxOk
  decFromPbExactCost PolyDecFromPbExactMaxOk
  decFromPbExactCost_le_mallocPhys decFromPbExactCost_le_mallocSlots
  polyDecFromPbExactMaxOk_of_malloc
  mono_rest add_ofNat_bound bv_add_ofNat_add
  simdCalleeSaved_eq ZeroHdr24SliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit (
  polyDecoderFromPbStackNeed SavedRegsDecOwn ProtoDecFieldsOwn
  dec_tail_outer_free_334 dec_free_pb_pts_loop
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbOuter (
  fold_dec_err_own dec_outer_loop
)

export LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPbExit (polyDecoderFromPbStackNeed)

/-! ## 1. Specification & Stack-Grid Helpers -/

/-- Allocator-parametric ABI contract for `PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def polyDecoderFromPbUnifiedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyDecoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧ PolyDecoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      PolyDecFromPbExactMaxOk maxReq pb ∧
      decFromPbExactCost allocPhys pb ≤ physAvail ∧ decFromPbExactCost allocSlots pb ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗ ProtoPolyDecoderOwn block pbPtr .full pb ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyDecoderResOwn block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
    heap (physAvail - decFromPbExactCost allocPhys pb) (slotsAvail - decFromPbExactCost allocSlots pb)

/-- Rust internal ABI contract for `PolyDecoder::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def polyDecoderFromPbSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := polyDecoderFromPbStackNeed allocSN deallocSN
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧ PolyDecoder.fromPb pb = .ok res ∧
      outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      (PolyDecFromPbMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) ∧
      decFromPbPhysCost pb ≤ physAvail ∧ decFromPbSlotsCost pb ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗ ProtoPolyDecoderOwn block pbPtr .full pb ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    PolyDecoderResOwn block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
    heap (physAvail - decFromPbPhysCost pb) (slotsAvail - decFromPbSlotsCost pb)

theorem polyDecoderFromPbSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (pA sA aSN dSN : Nat) :
    (polyDecoderFromPbSpec heap block outPtr pbPtr pb res pA sA aSN dSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem polyDecoderFromPbSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (pA sA aSN dSN : Nat) :
    (polyDecoderFromPbSpec heap block outPtr pbPtr pb res pA sA aSN dSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow; apply pure_sepConj_elim_left; intro h
  exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

private def Uninit16Grid (p : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => ptsToUninit p 16 ∗ Uninit16Grid (p + 16#64) k

private theorem uninit_to_grid16 :
    ∀ (k : Nat) (p : BitVec 64), k * 16 < 2 ^ 64 → ptsToUninit p (k * 16) = Uninit16Grid p k
  | 0, _, _ => by simp [Uninit16Grid, ptsToUninit_zero]
  | k + 1, p, hk => by
    rw [show (k + 1) * 16 = 16 + k * 16 by omega,
      ptsToUninit_add (addr := p) (m := 16) (n := k * 16) (by omega),
      uninit_to_grid16 k (p + 16#64) (by omega)]; rfl

private def StpZeroGrid (p : BitVec 64) : Nat → SepProp
  | 0 => emp
  | m + 1 =>
    ptsTo p .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
    ptsTo (p + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
    ptsTo (p + 32#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
    StpZeroGrid (p + 48#64) m

private theorem stpZeroGrid_to_zeroHdr24 :
    ∀ (m : Nat) (p : BitVec 64), p.toNat + m * 48 ≤ 2 ^ 64 →
      StpZeroGrid p m ⊢ ZeroHdr24SliceOwn p (m * 2)
  | 0, _, _ => Entails.rfl
  | m + 1, p, hbnd => by
    have hp48 : p.toNat + 48 ≤ 2 ^ 64 := by omega
    have hp24 : (p + 24#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 24) (n2 := 24) hp48
    have hrem : (p + 48#64).toNat + m * 48 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 48) (n2 := m * 48) (by omega)
    have hih := stpZeroGrid_to_zeroHdr24 m (p + 48#64) hrem
    rw [show (m + 1) * 2 = m * 2 + 2 by omega]
    dsimp only [StpZeroGrid, ZeroHdr24SliceOwn]
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    change (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 2#64) ∗
      (ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 16#64 + 8#64) .full 0#64) ∗
      (ptsToU64 (p + 32#64) .full 2#64 ∗ ptsToU64 (p + 32#64 + 8#64) .full 0#64) ∗
      StpZeroGrid (p + 48#64) m ⊢ _
    rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 32#64 + 8#64 = (p + 24#64) + 16#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
      show p + 32#64 = (p + 24#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
      show (p + 24#64) + 24#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl]
    refine pure_sepConj_intro_left (by omega) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 2#64 ∗
      ptsToU64 (p + 16#64) .full 0#64 ∗
      (ptsToU64 (p + 24#64) .full 0#64 ∗ ptsToU64 ((p + 24#64) + 8#64) .full 2#64 ∗
        ptsToU64 ((p + 24#64) + 16#64) .full 0#64 ∗ StpZeroGrid (p + 48#64) m)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hp24
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hih))))))

/-! ## 2. Top-Level `AbiCallOk` Theorems (`poly_decoder_from_pb_{unified_,}atom_ok`) -/

set_option maxHeartbeats 400000 in
/-- Allocator-parametric atom-level `AbiCallOk` contract for `PolyDecoder::from_pb`
(`polyDecoderFromPbAtom`). -/
theorem poly_decoder_from_pb_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialDecoder) (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbUnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
        outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded polyDecoderFromPbAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx; sep_cancel)
  have hcode_s16 : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyFromPbCodeCtx SpqrDropCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb hsp_align
  dsimp only [polyDecoderFromPbUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hfrom_pb, hout_bnd, hpb_bnd, hmax_ok, hp_cost, hs_cost⟩ => ?_
  have hres_val : polyDecoderFromPbVal pb = res := by
    rw [polyDecoder_fromPb_eq_ok] at hfrom_pb; exact Except.ok.inj hfrom_pb
  have hdup_sp : ∀ (R : SepProp) (post : BitVec 64 → SepProp),
      (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat →
        Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id)
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗ R) post) →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗ R) post := by
    intro R post hk
    refine Reaches.mono_pre (by
      sep_rw [stackBelow_dup_bound rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed)]
      sep_perm : _ ⊢ ⌜polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed ≤ rb.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗ R)) ?_
    exact Reaches.pure_left hk
  apply hdup_sp; clear hdup_sp
  intro hsp_need
  -- Unpack `ProtoPolyDecoderOwn D.A.Block pbPtr .full pb`:
  have hex_front : ∀ (P R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id) (P ∗ (ctx ∗ regsOwn rb ∗ R)) post →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id) (ctx ∗ regsOwn rb ∗ (P ∗ R)) post :=
    fun _ _ _ h => Reaches.mono_pre (by sep_perm) h
  refine mono_rest ?_ (by
    sep_perm : _ ⊢ ProtoPolyDecoderOwn D.A.Block pbPtr .full pb ∗
      (StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
        ptsToUninit outPtr 0x190 ∗ D.A.Heap physAvail slotsAvail))
  apply hex_front; clear hex_front
  unfold ProtoPolyDecoderOwn
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad7 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hpad7⟩ => ?_
  unfold SpqrNestedByteVecOwn
  have hex_nested : ∀ (P Q R : SepProp) (post : BitVec 64 → SepProp),
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id) (P ∗ (ctx ∗ regsOwn rb ∗ (Q ∗ R))) post →
      Reaches onExit (pl.atomAddr polyDecoderFromPbAtom.id) ((P ∗ Q) ∗ (ctx ∗ regsOwn rb ∗ R)) post :=
    fun _ _ _ _ h => Reaches.mono_pre (by sep_perm) h
  apply hex_nested; clear hex_nested
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun outerCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun outerBuf => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hpts_le_cap, hcap24, hbuf_ne, _, hbuf_bnd⟩ => ?_
  simp only [↓reduceIte]
  have hlen63 : pb.pts.length < 2 ^ 63 := by clear hbuf_bnd; omega
  have hdealloc_le : D.A.freeStackNeed ≤ Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed) :=
    Nat.le_trans (Nat.le_add_left _ 32) (Nat.le_max_right _ _)
  -- Allocate `544` (`0x220`) bytes of stack frame: `0x1c0` locals + `96` saved regs
  unfold polyDecoderFromPbStackNeed
  sym_stack_alloc 544
  rw [Nat.add_sub_cancel_left]
  set spFrame := rb.sp - 544#64
  have h544 : 544 ≤ rb.sp.toNat := by clear hbuf_bnd hcap24; unfold polyDecoderFromPbStackNeed at hsp_need; omega
  have hsp_fr_nat : spFrame.toNat = rb.sp.toNat - 544 := by
    dsimp only [spFrame]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h544)]; rfl
  have hsp_fr_al : spFrame.toNat % 16 = 0 := by clear hbuf_bnd hcap24; rw [hsp_fr_nat]; omega
  have hsp_fr_bnd : spFrame.toNat + 0x1c0 ≤ 2 ^ 64 := by
    clear hbuf_bnd hcap24; have := rb.sp.isLt; rw [hsp_fr_nat]; omega
  have hsp_split544 : ptsToUninit spFrame 544 =
      (ptsToUninit spFrame 0x1c0 ∗ Uninit16Grid (rb.sp - 96#64) 6) := by
    change ptsToUninit spFrame (0x1c0 + 6 * 16) = _
    rw [ptsToUninit_add (addr := spFrame) (m := 0x1c0) (n := 6 * 16) (by decide),
      show spFrame + 0x1c0#64 = rb.sp - 96#64 by
        dsimp only [spFrame]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
      uninit_to_grid16 6 (rb.sp - 96#64) (by decide)]
  rw [hsp_split544]
  dsimp only [Uninit16Grid]; simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
  have hrb01 : regsOwn rb = regsOwn { rb with x0 := outPtr, x1 := pbPtr } := by
    congr 1; cases rb; simp at hx0 hx1; subst hx0 hx1; rfl
  rw [hrb01]; clear hrb01
  sym_steps to 0x2c
  have hfold_saved : (ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 96#64 + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
      ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) =
      SavedRegsDecOwn rb := by
    have hoff (a b : BitVec 64) (h : -96#64 + a = -544#64 + b) :
        rb.sp - 96#64 + a = (rb.sp - 544#64) + b := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, h]
    unfold SavedRegsDecOwn
    rw [hoff 16#64 0x1d0#64 rfl, hoff 32#64 0x1e0#64 rfl, hoff 48#64 0x1f0#64 rfl,
      hoff 64#64 0x200#64 rfl, hoff 80#64 0x210#64 rfl]
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (polyDecoderFromPbStackNeed D.A.allocStackNeed D.A.freeStackNeed) ∗
      (PolyDecoderResOwn D.A.Block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗
        D.A.Heap (physAvail - decFromPbExactCost D.A.allocPhys pb)
          (slotsAvail - decFromPbExactCost D.A.allocSlots pb))
  have hsp_norm_cur : rb.sp - 96#64 - 0x1c0#64 = spFrame := by
    dsimp only [spFrame]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  sym_branch hbne16
  · -- `pb.pts.length ≠ 16` (`0x2c8..0x30c -> 0x31c / 0x334`):
    have hne16 : pb.pts.length ≠ 16 := by intro h16; simp [h16] at hbne16
    have hres_err : res = .error .serializationInvalid := by
      rw [← hres_val]; unfold polyDecoderFromPbVal; simp [hne16]
    subst hres_err
    have hout_err_split : ptsToUninit outPtr 0x190 =
        (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗
          ptsToUninit (outPtr + 9#64) (0x190 - 9)) := by
      change ptsToUninit outPtr (8 + (1 + (0x190 - 9))) = _
      rw [ptsToUninit_add (addr := outPtr) (m := 8) (n := 1 + (0x190 - 9)) (by decide),
        ptsToUninit_add (addr := outPtr + 8#64) (m := 1) (n := 0x190 - 9) (by decide),
        show outPtr + 8#64 + 1#64 = outPtr + 9#64 by rw [BitVec.add_assoc]; rfl]
    rw [hout_err_split]
    sym_steps; sym_branch hcbnz24
    · -- `pb.pts.length > 0`: jump to `0x308 -> 0x31c` (`dec_free_pb_pts_loop`)
      have hlen_ne0 : pb.pts.length ≠ 0 := by intro h0; simp [h0] at hcbnz24
      have hc_ne0 : outerCap ≠ 0 := by clear hbuf_bnd hcap24; omega
      obtain ⟨r0, hr0⟩ : ∃ r0, pb.pts.length = r0 + 1 := Nat.exists_eq_succ_of_ne_zero hlen_ne0
      simp only [hc_ne0, ↓reduceIte]
      sym_steps to 0x31c
      refine bupd_rest
        (StackBelow spFrame (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) ∗
          ptsToUninit outerBuf (0 * 24) ∗
          DropSliceReady D.A.Block 1 (outerBuf + BitVec.ofNat 64 (0 * 24)) (r0 + 1) ∗
          D.A.Heap physAvail slotsAvail ∗
          (ptsToUninit spFrame 0x1c0 ∗ SavedRegsDecOwn rb ∗
            ProtoDecFieldsOwn pbPtr outerBuf outerCap pb pad7 ∗
            ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24))
              ((outerCap - pb.pts.length) * 24) ∗
            D.A.Block outerBuf (outerCap * 24) ∗
            PolyDecoderResOwn D.A.Block outPtr (.error .serializationInvalid)))
        (by
          unfold ProtoDecFieldsOwn; rw [← hfold_saved, show 0 * 24 = 0 from rfl,
            ptsToUninit_zero outerBuf, show outerBuf + BitVec.ofNat 64 0 = outerBuf by simp, ← hr0]
          sep_rw [byteVecSliceOwn_to_dropSliceReady_gen D.A.Block outerBuf pb.pts,
            Entails.trans (fold_dec_err_own D.A.Block outPtr hout_bnd) (bupd_intro _)]
          sep_frame) ?_
      have hbnd_len : outerBuf.toNat + pb.pts.length * 24 ≤ 2 ^ 64 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 24 hpts_le_cap) _) hbuf_bnd
      refine dec_free_pb_pts_loop D rb spFrame pbPtr outerBuf pb.pts.length physAvail slotsAvail
        (Nat.max D.A.allocStackNeed (32 + D.A.freeStackNeed)) _ postGoal
        hpl hcode hsp_fr_al hdealloc_le hbnd_len hlen63
        r0 0 _ (by clear hbuf_bnd hcap24 hbnd_len; omega) simdCalleeSaved_eq
        (by simp) rfl rfl (by simp [hr0]) hsp_norm_cur ?_
      intro rb_done hsimd_done hx20_done hx21_done hsp_done
      have hmerge_outer : (ptsToUninit outerBuf (pb.pts.length * 24) ∗
          ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24))
            ((outerCap - pb.pts.length) * 24)) =
          ptsToUninit outerBuf (outerCap * 24) := by
        have hsum : pb.pts.length * 24 + (outerCap - pb.pts.length) * 24 = outerCap * 24 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hpts_le_cap]
        rw [← ptsToUninit_add (by rw [hsum]; exact Nat.le_trans (Nat.le_add_left _ _) hbuf_bnd), hsum]
      refine mono_rest (dec_tail_outer_free_334 D spFrame pbPtr outerBuf outerCap pb pad7
        (.error .serializationInvalid) outPtr physAvail slotsAvail physAvail slotsAvail
        rb rb_done hpl hcode hsp_align hsp_need
        rfl hpb_bnd hpad7 hcap24 hbuf_ne
        (Nat.sub_le _ _) (Nat.sub_le _ _) hx20_done hx21_done hsp_done hsimd_done) ?_
      simp only [hc_ne0, ↓reduceIte, ← hmerge_outer]; sep_perm
    · -- `pb.pts.length = 0`: jump directly to `0x334` (`dec_tail_outer_free_334`)
      have hlen0 : pb.pts.length = 0 := by
        rw [bne_eq_false_iff_eq] at hcbnz24
        exact (cap_ofNat64_eq_zero_iff hlen63).mp (beq_iff_eq.mpr hcbnz24)
      have hpts_nil : pb.pts = [] := List.eq_nil_of_length_eq_zero hlen0
      have hconv_empty : (if outerCap = 0 then emp
          else SpqrByteVecSliceOwn D.A.Block outerBuf .full pb.pts ∗
            (ptsToUninit (outerBuf + BitVec.ofNat 64 (pb.pts.length * 24))
              ((outerCap - pb.pts.length) * 24) ∗ D.A.Block outerBuf (outerCap * 24))) =
          (if outerCap = 0 then emp
           else ptsToUninit outerBuf (outerCap * 24) ∗ D.A.Block outerBuf (outerCap * 24)) := by
        by_cases hc0 : outerCap = 0
        · simp [hc0]
        · simp [hc0, hpts_nil, SpqrByteVecSliceOwn, emp_sepConj]
      rw [hconv_empty]
      sym_steps to 0x334
      refine mono_rest (dec_tail_outer_free_334 D spFrame pbPtr outerBuf outerCap pb pad7
        (.error .serializationInvalid) outPtr physAvail slotsAvail physAvail slotsAvail
        rb _ hpl hcode hsp_align hsp_need
        rfl hpb_bnd hpad7 hcap24 hbuf_ne (Nat.sub_le _ _) (Nat.sub_le _ _)
        rfl rfl hsp_norm_cur simdCalleeSaved_eq) ?_
      unfold ProtoDecFieldsOwn; rw [← hfold_saved]
      sep_rw [fold_dec_err_own D.A.Block outPtr hout_bnd]; sep_perm
  · -- `pb.pts.length = 16` (`0x30..0xa8 -> 0xcc` -> `dec_outer_loop`):
    have hpb16 : pb.pts.length = 16 := by
      clear hbuf_bnd hcap24
      rw [bne_eq_false_iff_eq] at hbne16
      have htn := congrArg BitVec.toNat hbne16
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlen63 (by decide))] at htn
      exact htn
    have hall_max : ∀ bs ∈ pb.pts, bs.length ≤ D.A.maxReq := hmax_ok hpb16
    have hle16 : 16 ≤ outerCap := hpb16 ▸ hpts_le_cap
    have hc_ne0 : outerCap ≠ 0 := by clear hbuf_bnd hcap24; omega
    simp only [hc_ne0, ↓reduceIte]
    have hsp448_split : ptsToUninit spFrame 0x1c0 =
        (ptsToUninit spFrame 8 ∗ ptsToUninit (spFrame + 8#64) 8 ∗
          ptsToUninit (spFrame + 16#64) 16 ∗ Uninit16Grid (spFrame + 32#64) 24 ∗
          ptsToUninit (spFrame + 0x1a0#64) 24 ∗ ptsToUninit (spFrame + 0x1b8#64) 8) := by
      change ptsToUninit spFrame (8 + (8 + (16 + (24 * 16 + (24 + 8))))) = _
      rw [ptsToUninit_add (addr := spFrame) (m := 8) (n := 8 + (16 + (24 * 16 + (24 + 8)))) (by decide),
        ptsToUninit_add (addr := spFrame + 8#64) (m := 8) (n := 16 + (24 * 16 + (24 + 8))) (by decide),
        show spFrame + 8#64 + 8#64 = spFrame + 16#64 by rw [BitVec.add_assoc]; rfl,
        ptsToUninit_add (addr := spFrame + 16#64) (m := 16) (n := 24 * 16 + (24 + 8)) (by decide),
        show spFrame + 16#64 + 16#64 = spFrame + 32#64 by rw [BitVec.add_assoc]; rfl,
        ptsToUninit_add (addr := spFrame + 32#64) (m := 24 * 16) (n := 24 + 8) (by decide),
        show spFrame + 32#64 + 384#64 = spFrame + 0x1a0#64 by rw [BitVec.add_assoc]; rfl,
        ptsToUninit_add (addr := spFrame + 0x1a0#64) (m := 24) (n := 8) (by decide),
        show spFrame + 0x1a0#64 + 24#64 = spFrame + 0x1b8#64 by rw [BitVec.add_assoc]; rfl,
        uninit_to_grid16 24 (spFrame + 32#64) (by decide)]
    rw [hsp448_split]
    dsimp only [Uninit16Grid]; simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp, hsp_norm_cur]
    sym_steps to 0xcc
    simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
    have hsp32_bnd : (spFrame + 32#64).toNat + 8 * 48 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 32) (n2 := 384) (by clear hbuf_bnd hcap24; omega)
    have hpair16_sp : ptsTo (spFrame + 16#64) .full (leBytes64 pbPtr ++ leBytes64 outerBuf) =
        (ptsToU64 (spFrame + 16#64) .full pbPtr ∗ ptsToU64 (spFrame + 24#64) .full outerBuf) := by
      unfold ptsToU64
      rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length,
        show spFrame + 16#64 + BitVec.ofNat 64 8 = spFrame + 24#64 by rw [BitVec.add_assoc]; rfl]
    refine mono_rest (dec_outer_loop D rb spFrame outPtr pbPtr outerBuf outerCap pb pad7 res
      physAvail slotsAvail hpl hcode hcode_s16
      hsp_align hsp_need rfl hsp_fr_al hsp_fr_bnd hout_bnd hpb_bnd hpad7 hpb16 hall_max
      hle16 hcap24 hbuf_ne hbuf_bnd 15 0 [] pb.pts physAvail slotsAvail _
      rfl rfl rfl hpb16
      (by
        rw [← hres_val]; unfold polyDecoderFromPbVal
        simp only [hpb16, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases decodeDecoderPbPtsVal pb.pts <;> simp)
      (fun _ hm => nomatch hm)
      (by unfold decFromPbExactCost at hp_cost ⊢; simp only [hpb16, ↓reduceIte] at hp_cost ⊢; omega)
      (by unfold decFromPbExactCost at hs_cost ⊢; simp only [hpb16, ↓reduceIte] at hs_cost ⊢; omega)
      rfl rfl (by simp [hpb16]) rfl
      (by dsimp only [spFrame]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      rfl simdCalleeSaved_eq) ?_
    have hz16 := stpZeroGrid_to_zeroHdr24 8 (spFrame + 32#64) hsp32_bnd
    dsimp only [StpZeroGrid] at hz16
    simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp] at hz16
    rw [hpair16_sp, hpb16]
    unfold ProtoDecFieldsOwn SortedSetSliceOwn
    rw [← hfold_saved, emp_sepConj, show (spFrame + 32#64) + BitVec.ofNat 64 (0 * 24) = spFrame + 32#64 by simp]
    sep_rw [hz16]
    unfold ptsToU64; rw [hpb16]; sep_perm

/-- Atom-level `AbiCallOk` contract for `PolyDecoder::from_pb` (`polyDecoderFromPbAtom`). -/
theorem poly_decoder_from_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : ProtoPolynomialDecoder) (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbSpec m.Heap m.Block outPtr pbPtr pb res physAvail slotsAvail allocSN deallocSN) := by
  let D := SpqrFromPbDeps.ofPolyExtDeps hdeps
  have hraw := poly_decoder_from_pb_unified_atom_ok D outPtr pbPtr pb res physAvail slotsAvail hpl hctx
  refine AbiCallOk.conseq
    (spec := polyDecoderFromPbUnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys D.A.allocSlots
      outPtr pbPtr pb res physAvail slotsAvail D.A.allocStackNeed D.A.freeStackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hraw
  · dsimp only [polyDecoderFromPbSpec, polyDecoderFromPbUnifiedSpec, D,
      SpqrFromPbDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfrom, hout_b, hpb_b, hmax, hp, hs⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hfrom, hout_b, hpb_b,
      polyDecFromPbExactMaxOk_of_malloc hmax hp,
      Nat.le_trans (decFromPbExactCost_le_mallocPhys pb) hp,
      Nat.le_trans (decFromPbExactCost_le_mallocSlots pb) hs⟩ Entails.rfl
  · dsimp only [polyDecoderFromPbSpec, polyDecoderFromPbUnifiedSpec, D,
      SpqrFromPbDeps.ofPolyExtDeps, SpqrPolyExtDeps.toAllocIface]
    exact sepConj_mono_right _ (sepConj_mono_right _
      (m.Heap_mono
        (Nat.sub_le_sub_left (decFromPbExactCost_le_mallocPhys pb) physAvail)
        (Nat.sub_le_sub_left (decFromPbExactCost_le_mallocSlots pb) slotsAvail)))

end LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb
