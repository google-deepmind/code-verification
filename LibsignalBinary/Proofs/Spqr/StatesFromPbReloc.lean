/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase

/-!
# SPQR v1.6.0 `States::from_pb` Pointer-Independent Byte Relocation (`StatesFromPbReloc`)

Unpack and repack combinators decoupling in-memory byte slices (`ptsTo`) from heap block ownership
for `PolyEncoderTag64Own`, `PolyEncoderOwn`, `PolyDecoderOwn`, `ProtoPolyEncoderOwn`, and
`ProtoPolyDecoderOwn` across unaligned stack/sret byte shuffles in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbReloc

open Arm64
open AtomSep (SepProp Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_intro pure_elim pure_sepConj_elim_left pure_sepConj_intro_left assert_pure_left
  ptsTo_nil ptsTo_append ptsTo_va_bound sepConj_elim_right)
open CryptoVerification.LibsignalSpqrV1 (Poly SortedSetPt PolyEncoder ProtoPolynomialEncoder
  PolyDecoder ProtoPolynomialDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrFlatVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  PolyOwn PolySliceOwn PolyEncoderOwn ProtoPolyEncoderOwn SortedSetPtOwn SortedSetSliceOwn
  PolyDecoderOwn ProtoPolyDecoderOwn gf16ListLeBytes ptListLeBytes)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (add_ofNat_bound pointSliceOwn_eq_polySliceOwn
  leBytes64_length ptsTo_leBytes64_pair)

private theorem pure_sep_eq (φ : Prop) (Q : SepProp) : (⌜φ⌝ ∗ Q) = (∃ₛ _ : φ, Q) :=
  Entails.antisymm
    (pure_sepConj_elim_left fun h => sepExists_intro (fun _ : φ => Q) h)
    (sepExists_elim fun h => pure_sepConj_intro_left h Entails.rfl)

/-! ## 1. Generic `SpqrFlatVecOwn` & Slice Relocation (`PolySliceOwn`, `SortedSetSliceOwn`) -/

/-- Pointer-independent heap ownership of a single `SpqrFlatVecOwn` (`24` B header `hdrBs`). -/
@[expose] def FlatVecHeap (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (elemBytes hdrBs : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    let len := elemBytes.length / elemSize
    ⌜hdrBs = leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len)) ∧
      elemBytes.length = len * elemSize ∧
      len ≤ cap ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % elemAlign = 0 ∧
      bufPtr.toNat + cap * elemSize ≤ 2 ^ 64⌝ ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full elemBytes ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (len * elemSize)) ((cap - len) * elemSize) ∗
       block bufPtr (cap * elemSize))

theorem unpack_flatVec (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (ptr : BitVec 64) (elemBytes : List (BitVec 8)) :
    SpqrFlatVecOwn block elemSize elemAlign ptr .full elemBytes ⊢
      ∃ₛ hdrBs : List (BitVec 8),
        ⌜hdrBs.length = 24⌝ ∗ ptsTo ptr .full hdrBs ∗
        FlatVecHeap block elemSize elemAlign elemBytes hdrBs := by
  unfold SpqrFlatVecOwn FlatVecHeap
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_, hmul, hle, hc63, hcsz, hne, hal, hbnd⟩
  set len := elemBytes.length / elemSize
  set hdrBs := leBytes64 (BitVec.ofNat 64 cap) ++ (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len))
  have hpts : ((ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (ptr + 8#64) .full bufPtr) ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 len)) =
      ptsTo ptr .full hdrBs := by
    dsimp only [hdrBs]
    rw [sepConj_assoc, ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
      show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl]; rfl
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ hdrBs)
  refine pure_sepConj_intro_left (by simp [hdrBs]) ?_
  rw [← sepConj_assoc, ← sepConj_assoc, hpts]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨rfl, hmul, hle, hc63, hcsz, hne, hal, hbnd⟩ Entails.rfl

theorem repack_flatVec (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (dst : BitVec 64) (elemBytes hdrBs : List (BitVec 8))
    (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo dst .full hdrBs ∗ FlatVecHeap block elemSize elemAlign elemBytes hdrBs) ⊢
      SpqrFlatVecOwn block elemSize elemAlign dst .full elemBytes := by
  unfold FlatVecHeap
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_right]
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply sepExists_elim; intro ⟨hhdr, hmul, hle, hc63, hcsz, hne, hal, hbnd⟩
  subst hhdr; unfold SpqrFlatVecOwn
  rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
    show (dst + 8#64) + 8#64 = dst + 16#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hdst, hmul, hle, hc63, hcsz, hne, hal, hbnd⟩ (by sep_perm)

/-- Pointer-independent heap ownership for a slice of `SpqrFlatVecOwn` headers (`24 * items.length` B). -/
@[expose] def FlatSliceHeap (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) : List (List (BitVec 8)) → List (BitVec 8) → SepProp
  | [], bs => ⌜bs = []⌝
  | e :: es, bs =>
    FlatVecHeap block elemSize elemAlign e (bs.take 24) ∗
    FlatSliceHeap block elemSize elemAlign es (bs.drop 24)

private theorem unpack_flatSlice_step_helper {ptr : BitVec 64} {b0 bRest : List (BitVec 8)}
    (hb0 : b0.length = 24) :
    (ptsTo ptr .full b0 ∗ ptsTo (ptr + 24#64) .full bRest) ⊢
      ⌜b0.length + bRest.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full (b0 ++ bRest) := by
  have hva : (ptsTo ptr .full b0 ∗ ptsTo (ptr + 24#64) .full bRest) ⊢
      ⌜b0.length + bRest.length ≤ 2 ^ 64⌝ := by
    by_cases h0 : bRest = []
    · subst h0; exact pure_intro (by simp [hb0])
    · refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans (ptsTo_va_bound h0) ?_
      exact pure_elim fun h => pure_intro (by
        have huva : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
        omega)
  refine Entails.trans (assert_pure_left hva) ?_
  apply pure_sepConj_elim_left; intro hlen64
  have hm : ptsTo ptr .full (b0 ++ bRest) = (ptsTo ptr .full b0 ∗ ptsTo (ptr + 24#64) .full bRest) := by
    rw [ptsTo_append hlen64, hb0]
  rw [← hm]; exact pure_sepConj_intro_left hlen64 Entails.rfl

theorem unpack_polySlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (ps : List Poly) (ptr : BitVec 64),
      PolySliceOwn block ptr .full ps ⊢
        ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = 24 * ps.length⌝ ∗ ptsTo ptr .full bs ∗
          FlatSliceHeap block 2 2 (ps.map fun p => gf16ListLeBytes p.coefficients) bs
  | [], ptr => by
    dsimp only [PolySliceOwn, List.map_nil, FlatSliceHeap]
    refine Entails.trans ?_ (sepExists_intro _ [])
    rw [ptsTo_nil]; exact pure_sepConj_intro_left rfl (by rw [emp_sepConj]; exact pure_intro rfl)
  | p :: ps, ptr => by
    dsimp only [PolySliceOwn, PolyOwn]
    refine Entails.trans (sepConj_mono (unpack_flatVec block 2 2 ptr _) (unpack_polySlice block ps (ptr + 24#64))) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro b0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro bRest
    conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro hbr; apply sepExists_elim; intro hb0
    have hstep : (ptsTo ptr .full b0 ∗ FlatVecHeap block 2 2 (gf16ListLeBytes p.coefficients) b0) ∗
        (ptsTo (ptr + 24#64) .full bRest ∗
          FlatSliceHeap block 2 2 (ps.map fun p => gf16ListLeBytes p.coefficients) bRest) ⊢
        (ptsTo ptr .full b0 ∗ ptsTo (ptr + 24#64) .full bRest) ∗
        FlatVecHeap block 2 2 (gf16ListLeBytes p.coefficients) b0 ∗
        FlatSliceHeap block 2 2 (ps.map fun p => gf16ListLeBytes p.coefficients) bRest := by sep_perm
    refine Entails.trans hstep ?_
    sep_rw [unpack_flatSlice_step_helper hb0]
    apply pure_sepConj_elim_left; intro _
    refine Entails.trans ?_ (sepExists_intro _ (b0 ++ bRest))
    simp only [List.map_cons, FlatSliceHeap]
    have ht : (b0 ++ bRest).take 24 = b0 := by simp [List.take_append_of_le_length (Nat.le_of_eq hb0.symm), hb0]
    have hd : (b0 ++ bRest).drop 24 = bRest := by simp [List.drop_append_of_le_length (Nat.le_of_eq hb0.symm), hb0]
    rw [ht, hd]; exact pure_sepConj_intro_left (by simp [hb0, hbr]; omega) (by sep_perm)
theorem repack_polySlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (ps : List Poly) (dst : BitVec 64) (bs : List (BitVec 8)),
      dst.toNat + 24 * ps.length ≤ 2 ^ 64 → bs.length = 24 * ps.length →
      (ptsTo dst .full bs ∗ FlatSliceHeap block 2 2 (ps.map fun p => gf16ListLeBytes p.coefficients) bs) ⊢
        PolySliceOwn block dst .full ps
  | [], dst, bs, _, hlen => by
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hbs; dsimp only [PolySliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact pure_elim fun _ => Entails.rfl
  | p :: ps, dst, bs, hdst, hlen => by
    have hc : (p :: ps).length = ps.length + 1 := rfl
    rw [hc] at hdst hlen
    simp only [List.map_cons, FlatSliceHeap, PolySliceOwn, PolyOwn]
    have hsplit : bs = bs.take 24 ++ bs.drop 24 := (List.take_append_drop 24 bs).symm
    have ht24 : (bs.take 24).length = 24 := by simp [List.length_take]; omega
    have hd_len : (bs.drop 24).length = 24 * ps.length := by simp [List.length_drop]; omega
    conv in ptsTo dst .full bs => rw [hsplit]
    rw [ptsTo_append (by rw [ht24, hd_len]; omega), ht24, show BitVec.ofNat 64 24 = 24#64 from rfl]
    have h1 := repack_flatVec block 2 2 dst (gf16ListLeBytes p.coefficients) (bs.take 24) (by omega)
    have hdst2 : (dst + 24#64).toNat + 24 * ps.length ≤ 2 ^ 64 := by
      by_cases hp : ps.length = 0
      · simp [hp]; omega
      · rw [BitVec.toNat_add_of_lt (by change dst.toNat + 24 < 2 ^ 64; omega)]
        change dst.toNat + 24 + 24 * ps.length ≤ 2 ^ 64; omega
    have h2 := repack_polySlice block ps (dst + 24#64) (bs.drop 24) hdst2 hd_len
    refine Entails.trans (show _ ⊢
      (ptsTo dst .full (bs.take 24) ∗ FlatVecHeap block 2 2 (gf16ListLeBytes p.coefficients) (bs.take 24)) ∗
      (ptsTo (dst + 24#64) .full (bs.drop 24) ∗
        FlatSliceHeap block 2 2 (ps.map fun p => gf16ListLeBytes p.coefficients) (bs.drop 24)) by sep_perm) ?_
    exact sepConj_mono h1 h2
theorem unpack_sortedSetSlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (ss : List SortedSetPt) (ptr : BitVec 64),
      SortedSetSliceOwn block ptr .full ss ⊢
        ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = 24 * ss.length⌝ ∗ ptsTo ptr .full bs ∗
          FlatSliceHeap block 4 2 (ss.map fun s => ptListLeBytes s.vec) bs
  | [], ptr => by
    dsimp only [SortedSetSliceOwn, List.map_nil, FlatSliceHeap]
    refine Entails.trans ?_ (sepExists_intro _ [])
    rw [ptsTo_nil]; exact pure_sepConj_intro_left rfl (by rw [emp_sepConj]; exact pure_intro rfl)
  | s :: ss, ptr => by
    dsimp only [SortedSetSliceOwn, SortedSetPtOwn]
    refine Entails.trans (sepConj_mono (unpack_flatVec block 4 2 ptr _) (unpack_sortedSetSlice block ss (ptr + 24#64))) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro b0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro bRest
    conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_elim; intro hbr; apply sepExists_elim; intro hb0
    have hstep : (ptsTo ptr .full b0 ∗ FlatVecHeap block 4 2 (ptListLeBytes s.vec) b0) ∗
        (ptsTo (ptr + 24#64) .full bRest ∗
          FlatSliceHeap block 4 2 (ss.map fun s => ptListLeBytes s.vec) bRest) ⊢
        (ptsTo ptr .full b0 ∗ ptsTo (ptr + 24#64) .full bRest) ∗
        FlatVecHeap block 4 2 (ptListLeBytes s.vec) b0 ∗
        FlatSliceHeap block 4 2 (ss.map fun s => ptListLeBytes s.vec) bRest := by sep_perm
    refine Entails.trans hstep ?_
    sep_rw [unpack_flatSlice_step_helper hb0]
    apply pure_sepConj_elim_left; intro _
    refine Entails.trans ?_ (sepExists_intro _ (b0 ++ bRest))
    simp only [List.map_cons, FlatSliceHeap]
    have ht : (b0 ++ bRest).take 24 = b0 := by simp [List.take_append_of_le_length (Nat.le_of_eq hb0.symm), hb0]
    have hd : (b0 ++ bRest).drop 24 = bRest := by simp [List.drop_append_of_le_length (Nat.le_of_eq hb0.symm), hb0]
    rw [ht, hd]; exact pure_sepConj_intro_left (by simp [hb0, hbr]; omega) (by sep_perm)
theorem repack_sortedSetSlice (block : BitVec 64 → Nat → SepProp) :
    ∀ (ss : List SortedSetPt) (dst : BitVec 64) (bs : List (BitVec 8)),
      dst.toNat + 24 * ss.length ≤ 2 ^ 64 → bs.length = 24 * ss.length →
      (ptsTo dst .full bs ∗ FlatSliceHeap block 4 2 (ss.map fun s => ptListLeBytes s.vec) bs) ⊢
        SortedSetSliceOwn block dst .full ss
  | [], dst, bs, _, hlen => by
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hbs; dsimp only [SortedSetSliceOwn]; rw [ptsTo_nil, emp_sepConj]; exact pure_elim fun _ => Entails.rfl
  | s :: ss, dst, bs, hdst, hlen => by
    have hc : (s :: ss).length = ss.length + 1 := rfl
    rw [hc] at hdst hlen
    simp only [List.map_cons, FlatSliceHeap, SortedSetSliceOwn, SortedSetPtOwn]
    have hsplit : bs = bs.take 24 ++ bs.drop 24 := (List.take_append_drop 24 bs).symm
    have ht24 : (bs.take 24).length = 24 := by simp [List.length_take]; omega
    have hd_len : (bs.drop 24).length = 24 * ss.length := by simp [List.length_drop]; omega
    conv in ptsTo dst .full bs => rw [hsplit]
    rw [ptsTo_append (by rw [ht24, hd_len]; omega), ht24, show BitVec.ofNat 64 24 = 24#64 from rfl]
    have h1 := repack_flatVec block 4 2 dst (ptListLeBytes s.vec) (bs.take 24) (by omega)
    have hdst2 : (dst + 24#64).toNat + 24 * ss.length ≤ 2 ^ 64 := by
      by_cases hs : ss.length = 0
      · simp [hs]; omega
      · rw [BitVec.toNat_add_of_lt (by change dst.toNat + 24 < 2 ^ 64; omega)]
        change dst.toNat + 24 + 24 * ss.length ≤ 2 ^ 64; omega
    have h2 := repack_sortedSetSlice block ss (dst + 24#64) (bs.drop 24) hdst2 hd_len
    refine Entails.trans (show _ ⊢
      (ptsTo dst .full (bs.take 24) ∗ FlatVecHeap block 4 2 (ptListLeBytes s.vec) (bs.take 24)) ∗
      (ptsTo (dst + 24#64) .full (bs.drop 24) ∗
        FlatSliceHeap block 4 2 (ss.map fun s => ptListLeBytes s.vec) (bs.drop 24)) by sep_perm) ?_
    exact sepConj_mono h1 h2

/-! ## 2. `PolyEncoder` & `PolyDecoder` Byte Relocation (`0x190 = 400` B) -/

@[expose] def polyEncTag64 (enc : PolyEncoder) : BitVec 64 :=
  match enc.s with | .points _ => 0#64 | .polys _ => 1#64

@[expose] def polyEncTag32 (enc : PolyEncoder) : BitVec 32 :=
  match enc.s with | .points _ => 0#32 | .polys _ => 1#32

@[expose] def polyEncPolys (enc : PolyEncoder) : List Poly :=
  match enc.s with
  | .points pts => pts.map fun pt => { coefficients := pt.value }
  | .polys polys => polys

/-- Pointer-independent heap ownership for bytes `+0x08..+0x18c` (`388` B: `16` `Poly`s + `idx : u32`)
of `enc : PolyEncoder`. -/
@[expose] def PolyEncCoreHeap (block : BitVec 64 → Nat → SepProp)
    (enc : PolyEncoder) (core388 : List (BitVec 8)) : SepProp :=
  ⌜(polyEncPolys enc).length = 16 ∧ core388.drop 384 = leBytes32 enc.idx⌝ ∗
  FlatSliceHeap block 2 2 ((polyEncPolys enc).map fun p => gf16ListLeBytes p.coefficients)
    (core388.take 384)

theorem unpack_polyEncoderTag64 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ core388 pad4 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ core388.length = 388 ∧ pad4.length = 4⌝ ∗
        ptsToU64 ptr .full (polyEncTag64 enc) ∗
        ptsTo (ptr + 8#64) .full core388 ∗
        ptsTo (ptr + 0x18c#64) .full pad4 ∗
        PolyEncCoreHeap block enc core388 := by
  unfold PolyEncoderTag64Own PolyEncCoreHeap
  apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; intro ⟨hbnd, hpad1⟩
  have hsl : (match enc.s with
      | .points pts => ⌜pts.length = 16⌝ ∗ ptsToU64 ptr .full 0#64 ∗ Defs.PointSliceOwn block (ptr + 8#64) .full pts
      | .polys polys => ⌜polys.length = 16⌝ ∗ ptsToU64 ptr .full 1#64 ∗ PolySliceOwn block (ptr + 8#64) .full polys) ⊢
      ⌜(polyEncPolys enc).length = 16⌝ ∗ ptsToU64 ptr .full (polyEncTag64 enc) ∗
      PolySliceOwn block (ptr + 8#64) .full (polyEncPolys enc) := by
    cases hs : enc.s with
    | points pts =>
      simp only [polyEncPolys, polyEncTag64, hs]
      rw [pointSliceOwn_eq_polySliceOwn]
      apply pure_sepConj_elim_left; intro h16
      exact pure_sepConj_intro_left (by simp [h16]) Entails.rfl
    | polys polys => simp only [polyEncPolys, polyEncTag64, hs]; exact Entails.rfl
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hsl)) ?_
  sep_rw [unpack_polySlice block (polyEncPolys enc) (ptr + 8#64)]
  refine Entails.trans (show _ ⊢ ⌜(polyEncPolys enc).length = 16⌝ ∗
    (∃ₛ bs, ⌜bs.length = 24 * (polyEncPolys enc).length⌝ ∗ ptsTo (ptr + 8#64) .full bs ∗
      FlatSliceHeap block 2 2 ((polyEncPolys enc).map fun p => gf16ListLeBytes p.coefficients) bs) ∗
      ptsToU64 ptr .full (polyEncTag64 enc) ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
      ptsTo (ptr + 0x18c#64) .full pad1 by sep_perm) ?_
  apply pure_sepConj_elim_left; intro h16
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro sBs
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hsBs
  have hs384 : sBs.length = 384 := by rw [hsBs, h16]
  have hm : ptsTo (ptr + 8#64) .full (sBs ++ leBytes32 enc.idx) =
      (ptsTo (ptr + 8#64) .full sBs ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx) := by
    rw [ptsTo_append (by simp [hs384]), hs384]
    have ha : (ptr + 8#64) + BitVec.ofNat 64 384 = ptr + 0x188#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; rfl
  refine Entails.trans ?_ (sepExists_intro _ (sBs ++ leBytes32 enc.idx))
  refine Entails.trans ?_ (sepExists_intro _ pad1)
  have ht : (sBs ++ leBytes32 enc.idx).take 384 = sBs := by
    simp [List.take_append_of_le_length (Nat.le_of_eq hs384.symm), hs384]
  have hd : (sBs ++ leBytes32 enc.idx).drop 384 = leBytes32 enc.idx := by
    simp [List.drop_append_of_le_length (Nat.le_of_eq hs384.symm), hs384]
  rw [ht, hm]
  refine pure_sepConj_intro_left ⟨hbnd, by simp [hs384], hpad1⟩ ?_
  refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (polyEncTag64 enc) ∗
    (ptsTo (ptr + 8#64) .full sBs ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx) ∗
    ptsTo (ptr + 0x18c#64) .full pad1 ∗
    FlatSliceHeap block 2 2 ((polyEncPolys enc).map fun p => gf16ListLeBytes p.coefficients) sBs by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left ⟨h16, hd⟩ Entails.rfl

theorem extract_polySlice_from_core388 (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (enc : PolyEncoder) (core388 : List (BitVec 8))
    (hdst : dst.toNat + 0x184 ≤ 2 ^ 64) (hcore : core388.length = 388) :
    (ptsTo dst .full core388 ∗ PolyEncCoreHeap block enc core388) ⊢
      ⌜(polyEncPolys enc).length = 16⌝ ∗
      PolySliceOwn block dst .full (polyEncPolys enc) ∗
      ptsToU32 (dst + 0x180#64) .full enc.idx := by
  unfold PolyEncCoreHeap
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_right]
  apply sepExists_elim; intro ⟨h16, hd⟩
  have hsplit : core388 = core388.take 384 ++ leBytes32 enc.idx := by
    rw [← hd]; exact (List.take_append_drop 384 core388).symm
  have ht384 : (core388.take 384).length = 384 := by simp [List.length_take, hcore]
  conv in ptsTo dst .full core388 => rw [hsplit]
  rw [ptsTo_append (by simp [ht384]), ht384, show BitVec.ofNat 64 384 = 0x180#64 from rfl]
  have hrep := repack_polySlice block (polyEncPolys enc) dst (core388.take 384)
    (by rw [h16]; omega) (by rw [h16, ht384])
  refine pure_sepConj_intro_left h16 ?_
  refine Entails.trans (show _ ⊢
    (ptsTo dst .full (core388.take 384) ∗
      FlatSliceHeap block 2 2 ((polyEncPolys enc).map fun p => gf16ListLeBytes p.coefficients) (core388.take 384)) ∗
    ptsToU32 (dst + 0x180#64) .full enc.idx by sep_perm) ?_
  exact sepConj_mono_left _ hrep

theorem repack_polyEncoderTag64 (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64) (hcore : core388.length = 388) (hpad : pad4.length = 4) :
    (ptsToU64 dst .full (polyEncTag64 enc) ∗
      ptsTo (dst + 8#64) .full core388 ∗
      ptsTo (dst + 0x18c#64) .full pad4 ∗
      PolyEncCoreHeap block enc core388) ⊢
      PolyEncoderTag64Own block dst .full enc := by
  have hex := extract_polySlice_from_core388 block (dst + 8#64) enc core388
    (add_ofNat_bound hdst (by decide)) hcore
  have ha : (dst + 8#64) + 0x180#64 = dst + 0x188#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha] at hex; sep_rw [hex]
  refine Entails.trans (show _ ⊢ ⌜(polyEncPolys enc).length = 16⌝ ∗
    (ptsToU64 dst .full (polyEncTag64 enc) ∗ PolySliceOwn block (dst + 8#64) .full (polyEncPolys enc) ∗
      ptsToU32 (dst + 0x188#64) .full enc.idx ∗ ptsTo (dst + 0x18c#64) .full pad4) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro h16
  unfold PolyEncoderTag64Own
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
  cases hs : enc.s with
  | points pts =>
    simp only [polyEncPolys, polyEncTag64, hs] at h16 ⊢
    rw [pointSliceOwn_eq_polySliceOwn]
    have hp16 : pts.length = 16 := by simpa using h16
    refine Entails.trans (show _ ⊢ ptsToU32 (dst + 0x188#64) .full enc.idx ∗
      ptsTo (dst + 0x18c#64) .full pad4 ∗ (ptsToU64 dst .full 0#64 ∗ _) by sep_frame; exact Entails.rfl) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hp16 Entails.rfl))
  | polys polys =>
    simp only [polyEncPolys, polyEncTag64, hs] at h16 ⊢
    refine Entails.trans (show _ ⊢ ptsToU32 (dst + 0x188#64) .full enc.idx ∗
      ptsTo (dst + 0x18c#64) .full pad4 ∗ (ptsToU64 dst .full 1#64 ∗ _) by sep_frame; exact Entails.rfl) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left h16 Entails.rfl))

theorem repack_polyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (enc : PolyEncoder) (pad0 core388 pad4 : List (BitVec 8))
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64)
    (hp0 : pad0.length = 4) (hcore : core388.length = 388) (hpad : pad4.length = 4) :
    (ptsToU32 dst .full (polyEncTag32 enc) ∗
      ptsTo (dst + 4#64) .full pad0 ∗
      ptsTo (dst + 8#64) .full core388 ∗
      ptsTo (dst + 0x18c#64) .full pad4 ∗
      PolyEncCoreHeap block enc core388) ⊢
      PolyEncoderOwn block dst .full enc := by
  have hex := extract_polySlice_from_core388 block (dst + 8#64) enc core388
    (add_ofNat_bound hdst (by decide)) hcore
  have ha : (dst + 8#64) + 0x180#64 = dst + 0x188#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha] at hex; sep_rw [hex]
  refine Entails.trans (show _ ⊢ ⌜(polyEncPolys enc).length = 16⌝ ∗
    (ptsToU32 dst .full (polyEncTag32 enc) ∗ ptsTo (dst + 4#64) .full pad0 ∗
      PolySliceOwn block (dst + 8#64) .full (polyEncPolys enc) ∗
      ptsToU32 (dst + 0x188#64) .full enc.idx ∗ ptsTo (dst + 0x18c#64) .full pad4) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro h16
  unfold PolyEncoderOwn
  refine Entails.trans ?_ (sepExists_intro _ pad0)
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hdst, hp0, hpad⟩ ?_
  cases hs : enc.s with
  | points pts =>
    simp only [polyEncPolys, polyEncTag32, hs] at h16 ⊢
    rw [pointSliceOwn_eq_polySliceOwn]
    have hp16 : pts.length = 16 := by simpa using h16
    refine Entails.trans (show _ ⊢ ptsTo (dst + 4#64) .full pad0 ∗ ptsToU32 (dst + 0x188#64) .full enc.idx ∗
      ptsTo (dst + 0x18c#64) .full pad4 ∗ (ptsToU32 dst .full 0#32 ∗ _) by sep_frame; exact Entails.rfl) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hp16 Entails.rfl)))
  | polys polys =>
    simp only [polyEncPolys, polyEncTag32, hs] at h16 ⊢
    refine Entails.trans (show _ ⊢ ptsTo (dst + 4#64) .full pad0 ∗ ptsToU32 (dst + 0x188#64) .full enc.idx ∗
      ptsTo (dst + 0x18c#64) .full pad4 ∗ (ptsToU32 dst .full 1#32 ∗ _) by sep_frame; exact Entails.rfl) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left h16 Entails.rfl)))

/-- Pointer-independent heap ownership for `dec : PolyDecoder` (`cap0` at `+0x00` + `376` B `mid376`
at `+0x08..+0x180`). -/
@[expose] def PolyDecCoreHeap (block : BitVec 64 → Nat → SepProp)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) : SepProp :=
  ⌜dec.pts.length = 16 ∧ dec.ptsNeeded < 2 ^ 64 ∧ cap0 < 2 ^ 63⌝ ∗
  FlatSliceHeap block 4 2 (dec.pts.map fun s => ptListLeBytes s.vec)
    (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376)

theorem unpack_polyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      ∃ₛ cap0 : Nat, ∃ₛ mid376 pad7 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧ mid376.length = 376 ∧ pad7.length = 7⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
        ptsTo (ptr + 8#64) .full mid376 ∗
        ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo (ptr + 0x189#64) .full pad7 ∗
        PolyDecCoreHeap block dec cap0 mid376 := by
  unfold PolyDecoderOwn PolyDecCoreHeap
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; intro ⟨hbnd, h16, hpn, hpad7⟩
  cases hpts : dec.pts with
  | nil => simp [hpts] at h16
  | cons s0 sRest =>
    have hsRest : sRest.length = 15 := by simp [hpts] at h16; omega
    dsimp only [SortedSetSliceOwn, SortedSetPtOwn]
    unfold SpqrFlatVecOwn
    rw [sepConj_assoc]
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap0
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro buf0
    refine Entails.trans (show _ ⊢ ⌜_⌝ ∗ _ by simp only [sepConj_assoc]; exact Entails.rfl) ?_
    apply pure_sepConj_elim_left; intro ⟨_, hmul0, hle0, hc0_63, hcsz0, hne0, hal0, hbnd0⟩
    sep_rw [unpack_sortedSetSlice block sRest (ptr + 24#64)]
    refine Entails.trans (show _ ⊢ (∃ₛ bs, ⌜bs.length = 24 * sRest.length⌝ ∗
      ptsTo (ptr + 24#64) .full bs ∗
      FlatSliceHeap block 4 2 (sRest.map fun s => ptListLeBytes s.vec) bs) ∗ _ by
      sep_frame; exact Entails.rfl) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro rBs
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hrBs
    have hr360 : rBs.length = 360 := by rw [hrBs, hsRest]
    set len0 := (ptListLeBytes s0.vec).length / 4
    set mid376 := (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0)) ++ rBs
    have hmid_pts : ptsTo (ptr + 8#64) .full mid376 =
        (ptsToU64 (ptr + 8#64) .full buf0 ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 len0) ∗
          ptsTo (ptr + 24#64) .full rBs) := by
      dsimp only [mid376]
      rw [ptsTo_append (by rw [hr360]; simp), show (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0)).length = 16 by simp,
        ptsTo_leBytes64_pair, show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl,
        show (ptr + 8#64) + BitVec.ofNat 64 16 = ptr + 24#64 by rw [BitVec.add_assoc]; rfl, sepConj_assoc]
    simp only [↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ cap0)
    refine Entails.trans ?_ (sepExists_intro _ mid376)
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine pure_sepConj_intro_left ⟨hbnd, hc0_63, by simp [mid376, hr360], hpad7⟩ ?_
    rw [hmid_pts]
    have ht24 : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376).take 24 =
        leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0)) := by
      dsimp only [mid376]
      have ha : leBytes64 (BitVec.ofNat 64 cap0) ++ ((leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0)) ++ rBs) =
          (leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0))) ++ rBs := by
        simp [List.append_assoc]
      rw [ha, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hd24 : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376).drop 24 = rBs := by
      dsimp only [mid376]
      have ha : leBytes64 (BitVec.ofNat 64 cap0) ++ ((leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0)) ++ rBs) =
          (leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0))) ++ rBs := by
        simp [List.append_assoc]
      rw [ha, List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append]
    simp only [List.map_cons, FlatSliceHeap]; rw [ht24, hd24]
    have hf0 : (if cap0 = 0 then emp
        else ptsTo buf0 .full (ptListLeBytes s0.vec) ∗
          ptsToUninit (buf0 + BitVec.ofNat 64 (len0 * 4)) ((cap0 - len0) * 4) ∗
          block buf0 (cap0 * 4)) ⊢
        FlatVecHeap block 4 2 (ptListLeBytes s0.vec)
          (leBytes64 (BitVec.ofNat 64 cap0) ++ (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 len0))) := by
      unfold FlatVecHeap
      refine Entails.trans ?_ (sepExists_intro _ cap0)
      refine Entails.trans ?_ (sepExists_intro _ buf0)
      exact pure_sepConj_intro_left ⟨rfl, hmul0, hle0, hc0_63, hcsz0, hne0, hal0, hbnd0⟩ Entails.rfl
    sep_rw [hf0]
    refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
      (ptsToU64 (ptr + 8#64) .full buf0 ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 len0) ∗ ptsTo (ptr + 24#64) .full rBs) ∗
      ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (ptr + 0x189#64) .full pad7 ∗ _ by sep_frame; exact Entails.rfl) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    exact pure_sepConj_intro_left ⟨by simp [hsRest], hpn, hc0_63⟩ Entails.rfl
theorem repack_polyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dec : PolyDecoder) (cap0 : Nat) (mid376 pad7 : List (BitVec 8))
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64) (hmid : mid376.length = 376) (hpad : pad7.length = 7) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
      ptsTo (dst + 8#64) .full mid376 ∗
      ptsToU64 (dst + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (dst + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (dst + 0x189#64) .full pad7 ∗
      PolyDecCoreHeap block dec cap0 mid376) ⊢
      PolyDecoderOwn block dst .full dec := by
  unfold PolyDecCoreHeap PolyDecoderOwn
  refine Entails.trans (show _ ⊢ ⌜dec.pts.length = 16 ∧ dec.ptsNeeded < 2 ^ 64 ∧ cap0 < 2 ^ 63⌝ ∗
    ((ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗ ptsTo (dst + 8#64) .full mid376) ∗
      FlatSliceHeap block 4 2 (dec.pts.map fun s => ptListLeBytes s.vec)
        (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376) ∗
      ptsToU64 (dst + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (dst + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (dst + 0x189#64) .full pad7) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro ⟨h16, hpn, _⟩
  have hm : (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗ ptsTo (dst + 8#64) .full mid376) =
      ptsTo dst .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376) := by
    rw [ptsTo_append (by rw [hmid]; simp), leBytes64_length]; rfl
  rw [hm]
  have hrep := repack_sortedSetSlice block dec.pts dst (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376)
    (by rw [h16]; omega) (by simp [hmid, h16])
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hdst, h16, hpn, hpad⟩ ?_
  rw [← sepConj_assoc]; sep_rw [hrep]; sep_perm

/-! ## 3. `ProtoPolyEncoderOwn` (`0x38` B) & `ProtoPolyDecoderOwn` (`0x28` B) Relocation -/

/-- Pointer-independent heap ownership of `SpqrNestedByteVecOwn`. -/
@[expose] def NestedVecHeap (block : BitVec 64 → Nat → SepProp)
    (vecs : List (List (BitVec 8))) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
    bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
     block bufPtr (cap * 24))

/-- Pointer-independent heap ownership of `epb : ProtoPolynomialEncoder` (`cap0` at `+0x00`, `44` B
`mid44` at `+0x08..+0x34`). -/
@[expose] def ProtoPolyEncHeap (block : BitVec 64 → Nat → SepProp)
    (epb : ProtoPolynomialEncoder) (cap0 : Nat) (mid44 : List (BitVec 8)) : SepProp :=
  ∃ₛ buf0 : BitVec 64, ∃ₛ cap1 : Nat, ∃ₛ buf1 : BitVec 64,
    ⌜cap0 < 2 ^ 63 ∧
      mid44 = leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 epb.pts.length) ++
        leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 buf1 ++
        leBytes64 (BitVec.ofNat 64 epb.polys.length) ++ leBytes32 epb.idx⌝ ∗
    NestedVecHeap block epb.pts cap0 buf0 ∗
    NestedVecHeap block epb.polys cap1 buf1

theorem unpack_protoPolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (epb : ProtoPolynomialEncoder) :
    ProtoPolyEncoderOwn block ptr .full epb ⊢
      ∃ₛ cap0 : Nat, ∃ₛ mid44 pad4 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧ mid44.length = 44 ∧ pad4.length = 4⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
        ptsTo (ptr + 8#64) .full mid44 ∗
        ptsTo (ptr + 0x34#64) .full pad4 ∗
        ProtoPolyEncHeap block epb cap0 mid44 := by
  unfold ProtoPolyEncoderOwn SpqrNestedByteVecOwn
  apply sepExists_elim; intro pad4
  apply pure_sepConj_elim_left; intro ⟨hbnd, hpad4⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap0
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro buf0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, hle0, hc0_24, hne0, hal0, hb0⟩
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_elim; intro cap1
  apply sepExists_elim; intro buf1
  apply sepExists_elim; intro ⟨_, hle1, hc1_24, hne1, hal1, hb1⟩
  unfold ProtoPolyEncHeap NestedVecHeap
  have hc0_63 : cap0 < 2 ^ 63 := by omega
  set mid44 := leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 epb.pts.length) ++
    leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 buf1 ++
    leBytes64 (BitVec.ofNat 64 epb.polys.length) ++ leBytes32 epb.idx
  have hmid : ptsTo (ptr + 8#64) .full mid44 =
      (ptsToU64 (ptr + 8#64) .full buf0 ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 epb.pts.length) ∗
        ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 ((ptr + 0x18#64) + 8#64) .full buf1 ∗
        ptsToU64 ((ptr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 epb.polys.length) ∗
        ptsToU32 (ptr + 0x30#64) .full epb.idx) := by
    dsimp only [mid44]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), leBytes64_length]
    simp only [BitVec.add_assoc]; rfl
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine Entails.trans ?_ (sepExists_intro _ mid44)
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hbnd, hc0_63, by simp [mid44], hpad4⟩ ?_
  rw [hmid]
  refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
    (ptsToU64 (ptr + 8#64) .full buf0 ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 epb.pts.length) ∗
      ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 ((ptr + 0x18#64) + 8#64) .full buf1 ∗
      ptsToU64 ((ptr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 epb.polys.length) ∗
      ptsToU32 (ptr + 0x30#64) .full epb.idx) ∗
    ptsTo (ptr + 0x34#64) .full pad4 ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ buf0)
  refine Entails.trans ?_ (sepExists_intro _ cap1)
  refine Entails.trans ?_ (sepExists_intro _ buf1)
  refine pure_sepConj_intro_left ⟨hc0_63, rfl⟩ ?_
  exact sepConj_mono
    (pure_sepConj_intro_left ⟨hle0, hc0_24, hne0, hal0, hb0⟩ Entails.rfl)
    (pure_sepConj_intro_left ⟨hle1, hc1_24, hne1, hal1, hb1⟩ Entails.rfl)

theorem repack_protoPolyEncoderOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : ProtoPolynomialEncoder) (cap0 : Nat) (mid44 pad4 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (hpad : pad4.length = 4) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
      ptsTo (dst + 8#64) .full mid44 ∗
      ptsTo (dst + 0x34#64) .full pad4 ∗
      ProtoPolyEncHeap block epb cap0 mid44) ⊢
      ProtoPolyEncoderOwn block dst .full epb := by
  unfold ProtoPolyEncHeap NestedVecHeap
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_elim; intro buf0
  apply sepExists_elim; intro cap1
  apply sepExists_elim; intro buf1
  apply sepExists_elim; intro ⟨hle1, hc1_24, hne1, hal1, hb1⟩
  apply sepExists_elim; intro ⟨hle0, hc0_24, hne0, hal0, hb0⟩
  apply sepExists_elim; intro ⟨_, hmid_eq⟩
  subst hmid_eq
  unfold ProtoPolyEncoderOwn SpqrNestedByteVecOwn
  have hmid : ptsTo (dst + 8#64) .full
      (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 epb.pts.length) ++
        leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 buf1 ++
        leBytes64 (BitVec.ofNat 64 epb.polys.length) ++ leBytes32 epb.idx) =
      (ptsToU64 (dst + 8#64) .full buf0 ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 epb.pts.length) ∗
        ptsToU64 (dst + 0x18#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 ((dst + 0x18#64) + 8#64) .full buf1 ∗
        ptsToU64 ((dst + 0x18#64) + 16#64) .full (BitVec.ofNat 64 epb.polys.length) ∗
        ptsToU32 (dst + 0x30#64) .full epb.idx) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), leBytes64_length]
    simp only [BitVec.add_assoc]; rfl
  rw [hmid]; simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
  have hd24_0 : dst.toNat + 24 ≤ 2 ^ 64 := by omega
  have hd24_1 : (dst + 0x18#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hdst (by decide)
  refine Entails.trans (show _ ⊢
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗ ptsToU64 (dst + 8#64) .full buf0 ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 epb.pts.length) ∗
      (if cap0 = 0 then emp
       else SpqrByteVecSliceOwn block buf0 .full epb.pts ∗
         ptsToUninit (buf0 + BitVec.ofNat 64 (epb.pts.length * 24)) ((cap0 - epb.pts.length) * 24) ∗
         block buf0 (cap0 * 24))) ∗
    ((ptsToU64 (dst + 0x18#64) .full (BitVec.ofNat 64 cap1) ∗
      ptsToU64 ((dst + 0x18#64) + 8#64) .full buf1 ∗
      ptsToU64 ((dst + 0x18#64) + 16#64) .full (BitVec.ofNat 64 epb.polys.length) ∗
      (if cap1 = 0 then emp
       else SpqrByteVecSliceOwn block buf1 .full epb.polys ∗
         ptsToUninit (buf1 + BitVec.ofNat 64 (epb.polys.length * 24)) ((cap1 - epb.polys.length) * 24) ∗
         block buf1 (cap1 * 24))) ∗
      ptsToU32 (dst + 0x30#64) .full epb.idx ∗ ptsTo (dst + 0x34#64) .full pad4) by sep_perm) ?_
  refine sepConj_mono ?_ (sepConj_mono_left _ ?_)
  · refine Entails.trans ?_ (sepExists_intro _ cap0)
    refine Entails.trans ?_ (sepExists_intro _ buf0)
    exact pure_sepConj_intro_left ⟨hd24_0, hle0, hc0_24, hne0, hal0, hb0⟩ Entails.rfl
  · refine Entails.trans ?_ (sepExists_intro _ cap1)
    refine Entails.trans ?_ (sepExists_intro _ buf1)
    exact pure_sepConj_intro_left ⟨hd24_1, hle1, hc1_24, hne1, hal1, hb1⟩ Entails.rfl

/-- Pointer-independent heap ownership of `dpb : ProtoPolynomialDecoder` (`cap0` at `+0x00`, `25` B
`mid25` at `+0x08..+0x21`). -/
@[expose] def ProtoPolyDecHeap (block : BitVec 64 → Nat → SepProp)
    (dpb : ProtoPolynomialDecoder) (cap0 : Nat) (mid25 : List (BitVec 8)) : SepProp :=
  ∃ₛ buf0 : BitVec 64,
    ⌜cap0 < 2 ^ 63 ∧
      mid25 = leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
        leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys ++
        [if dpb.isComplete then 1#8 else 0#8]⌝ ∗
    NestedVecHeap block dpb.pts cap0 buf0

theorem unpack_protoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dpb : ProtoPolynomialDecoder) :
    ProtoPolyDecoderOwn block ptr .full dpb ⊢
      ∃ₛ cap0 : Nat, ∃ₛ mid25 pad7 : List (BitVec 8),
        ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧ mid25.length = 25 ∧ pad7.length = 7⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
        ptsTo (ptr + 8#64) .full mid25 ∗
        ptsTo (ptr + 0x21#64) .full pad7 ∗
        ProtoPolyDecHeap block dpb cap0 mid25 := by
  unfold ProtoPolyDecoderOwn SpqrNestedByteVecOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; intro ⟨hbnd, hpad7⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap0
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro buf0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, hle0, hc0_24, hne0, hal0, hb0⟩
  unfold ProtoPolyDecHeap NestedVecHeap
  have hc0_63 : cap0 < 2 ^ 63 := by omega
  set mid25 := leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
    leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys ++ [if dpb.isComplete then 1#8 else 0#8]
  have hmid : ptsTo (ptr + 8#64) .full mid25 =
      (ptsToU64 (ptr + 8#64) .full buf0 ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
        ptsToU32 (ptr + 0x18#64) .full dpb.ptsNeeded ∗
        ptsToU32 (ptr + 0x1c#64) .full dpb.polys ∗
        ptsToU8 (ptr + 0x20#64) .full (if dpb.isComplete then 1#8 else 0#8)) := by
    dsimp only [mid25]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), show (leBytes32 dpb.ptsNeeded).length = 4 from rfl,
      ptsTo_append (by simp), show (leBytes32 dpb.polys).length = 4 from rfl]
    simp only [BitVec.add_assoc]; rfl
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine Entails.trans ?_ (sepExists_intro _ mid25)
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hbnd, hc0_63, by simp [mid25], hpad7⟩ ?_
  rw [hmid]
  refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
    (ptsToU64 (ptr + 8#64) .full buf0 ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
      ptsToU32 (ptr + 0x18#64) .full dpb.ptsNeeded ∗ ptsToU32 (ptr + 0x1c#64) .full dpb.polys ∗
      ptsToU8 (ptr + 0x20#64) .full (if dpb.isComplete then 1#8 else 0#8)) ∗
    ptsTo (ptr + 0x21#64) .full pad7 ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ buf0)
  exact pure_sepConj_intro_left ⟨hc0_63, rfl⟩
    (pure_sepConj_intro_left ⟨hle0, hc0_24, hne0, hal0, hb0⟩ Entails.rfl)

theorem repack_protoPolyDecoderOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dpb : ProtoPolynomialDecoder) (cap0 : Nat) (mid25 pad7 : List (BitVec 8))
    (hdst : dst.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad7.length = 7) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
      ptsTo (dst + 8#64) .full mid25 ∗
      ptsTo (dst + 0x21#64) .full pad7 ∗
      ProtoPolyDecHeap block dpb cap0 mid25) ⊢
      ProtoPolyDecoderOwn block dst .full dpb := by
  unfold ProtoPolyDecHeap NestedVecHeap
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_elim; intro buf0
  apply sepExists_elim; intro ⟨hle0, hc0_24, hne0, hal0, hb0⟩
  apply sepExists_elim; intro ⟨_, hmid_eq⟩
  subst hmid_eq
  unfold ProtoPolyDecoderOwn SpqrNestedByteVecOwn
  have hmid : ptsTo (dst + 8#64) .full
      (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) ++
        leBytes32 dpb.ptsNeeded ++ leBytes32 dpb.polys ++ [if dpb.isComplete then 1#8 else 0#8]) =
      (ptsToU64 (dst + 8#64) .full buf0 ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
        ptsToU32 (dst + 0x18#64) .full dpb.ptsNeeded ∗
        ptsToU32 (dst + 0x1c#64) .full dpb.polys ∗
        ptsToU8 (dst + 0x20#64) .full (if dpb.isComplete then 1#8 else 0#8)) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), leBytes64_length,
      ptsTo_append (by simp), show (leBytes32 dpb.ptsNeeded).length = 4 from rfl,
      ptsTo_append (by simp), show (leBytes32 dpb.polys).length = 4 from rfl]
    simp only [BitVec.add_assoc]; rfl
  rw [hmid]; simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
  have hd24_0 : dst.toNat + 24 ≤ 2 ^ 64 := by omega
  refine Entails.trans (show _ ⊢
    (ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗ ptsToU64 (dst + 8#64) .full buf0 ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
      (if cap0 = 0 then emp
       else SpqrByteVecSliceOwn block buf0 .full dpb.pts ∗
         ptsToUninit (buf0 + BitVec.ofNat 64 (dpb.pts.length * 24)) ((cap0 - dpb.pts.length) * 24) ∗
         block buf0 (cap0 * 24))) ∗
    (ptsToU32 (dst + 0x18#64) .full dpb.ptsNeeded ∗ ptsToU32 (dst + 0x1c#64) .full dpb.polys ∗
      ptsToU8 (dst + 0x20#64) .full (if dpb.isComplete then 1#8 else 0#8) ∗
      ptsTo (dst + 0x21#64) .full pad7) by sep_perm) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine Entails.trans ?_ (sepExists_intro _ buf0)
  exact pure_sepConj_intro_left ⟨hd24_0, hle0, hc0_24, hne0, hal0, hb0⟩ Entails.rfl

end LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
