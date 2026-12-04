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
public import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRowsCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows30 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows34 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.Poly.NextChunk.RodataRows36 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDrop16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `<PolyEncoder as Encoder>::next_chunk` Pure Totality & Contracts (`PolyNextChunkPure`)

Establishes pure panic-freedom of `PolyEncoder.nextChunk` across `.polys` and `.points` (including
all precomputed `.rodata` complete-points tables `N ∈ {1, 3, 5, 30, 34, 36}` and general Lagrange
basis interpolation), intra-`Spqr` `SHF_MERGE` `.rodata` alias transfers, heap/stack resource
budgets, and the AAPCS64 `AbiSpec` contract for `polyEncoderNextChunkAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkPure

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsToU8 ptsToUninit sepConj_assoc sepConj_mono_left sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt Poly PolyConst Point EncoderState PolyEncoder Chunk
  NUM_POLYS constPolysToPolys
  COMPLETE_POINTS_POLYS_1 COMPLETE_POINTS_POLYS_3 COMPLETE_POINTS_POLYS_5
  COMPLETE_POINTS_POLYS_30 COMPLETE_POINTS_POLYS_34 COMPLETE_POINTS_POLYS_36
  parallelMult
)
open CryptoVerification.SpqrV1.Poly.NextChunk (
  completePointsPolys_eq_of_fast
  cp30Polys completePointsPolys30_eq
  cp34Polys completePointsPolys34_eq
  cp36Polys completePointsPolys36_eq
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrPolyEncoderNextChunkSym PolyEncoderOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (roDataAtomLoaded_of_eq_addr)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuCodeCtx)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (SpqrDropPlacement SpqrDropCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyEval (
  polyComputeAtVal polyComputeAt_eq_ok
  SpqrPolyEvalPlacement SpqrPolyEvalCodeCtx
  polyComputeAtPhysNeed polyComputeAtSlotsCost
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  polyLagrangePrepVal polyLagrangePrepVal_length lagrangeInterpolatePrepare_eq_ok
  SpqrPolyInterpPlacement SpqrPolyInterpCodeCtx
)
open LibsignalBinary.Proofs.Spqr.PolyInterp (
  polyLagrangeCompVal polyLagrangeCompVal_length lagrangeInterpolateComplete_eq_ok
)
open LibsignalBinary.Generated.Spqr (
  cst8_off28Atom cst8_off30Atom
  cst16_off130Atom cst16_off180Atom cst16_off1b0Atom
  cst16_off230Atom cst16_off240Atom cst16_off250Atom cst16_off260Atom
  cst16_off270Atom cst16_off280Atom cst16_off290Atom cst16_off2a0Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom
)

/-! ## 1. Precomputed Basis Tables `N ∈ {1, 3, 5}` & Pure Lagrange Basis Evaluators -/

@[expose] def cp1Polys : List (PolyConst 1) :=
  [⟨[⟨0x0001#16⟩]⟩]

theorem completePointsPolys1_eq : COMPLETE_POINTS_POLYS_1 = .ok cp1Polys :=
  completePointsPolys_eq_of_fast 1 cp1Polys (by decide +kernel)

@[expose] def cp3Polys : List (PolyConst 3) :=
  [ ⟨[⟨0x0001#16⟩, ⟨0x8804#16⟩, ⟨0x8805#16⟩]⟩,
    ⟨[⟨0x0000#16⟩, ⟨0xf007#16⟩, ⟨0xf006#16⟩]⟩,
    ⟨[⟨0x0000#16⟩, ⟨0x7803#16⟩, ⟨0x7803#16⟩]⟩ ]

theorem completePointsPolys3_eq : COMPLETE_POINTS_POLYS_3 = .ok cp3Polys :=
  completePointsPolys_eq_of_fast 3 cp3Polys (by decide +kernel)

@[expose] def cp5Polys : List (PolyConst 5) :=
  [ ⟨[⟨0x0001#16⟩, ⟨0xb405#16⟩, ⟨0x9605#16⟩, ⟨0x7803#16⟩, ⟨0x5a02#16⟩]⟩,
    ⟨[⟨0x0000#16⟩, ⟨0x5003#16⟩, ⟨0xc007#16⟩, ⟨0x7803#16⟩, ⟨0xe806#16⟩]⟩,
    ⟨[⟨0x0000#16⟩, ⟨0xf006#16⟩, ⟨0x1400#16⟩, ⟨0x7803#16⟩, ⟨0x9c05#16⟩]⟩,
    ⟨[⟨0x0000#16⟩, ⟨0x9b68#16⟩, ⟨0xf006#16⟩, ⟨0x7803#16⟩, ⟨0x136d#16⟩]⟩,
    ⟨[⟨0x0000#16⟩, ⟨0x8f68#16⟩, ⟨0xb204#16⟩, ⟨0x0000#16⟩, ⟨0x3d6c#16⟩]⟩ ]

theorem completePointsPolys5_eq : COMPLETE_POINTS_POLYS_5 = .ok cp5Polys :=
  completePointsPolys_eq_of_fast 5 cp5Polys (by decide +kernel)

/-- Total pure evaluator for `Poly.lagrangeInterpolatePt pts i`. -/
@[expose] def polyLagrangePtVal (pts : List Pt) (i : Nat) : Poly :=
  { coefficients := (polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients.tail }

theorem polyLagrangePtVal_length (pts : List Pt) (i : Nat) :
    (polyLagrangePtVal pts i).coefficients.length = pts.length := by
  simp [polyLagrangePtVal, polyLagrangeCompVal_length, polyLagrangePrepVal_length]

theorem lagrangeInterpolatePt_eq_ok {pts : List Pt} {i : Nat}
    (hi : i < pts.length) (hreq : 2 * (pts.length + 1) ≤ MAX_MALLOC_REQ) :
    Poly.lagrangeInterpolatePt pts i = .ok (polyLagrangePtVal pts i) := by
  simp only [Poly.lagrangeInterpolatePt, lagrangeInterpolatePrepare_eq_ok hreq, bind, Except.bind,
    lagrangeInterpolateComplete_eq_ok hi, polyLagrangePtVal, pure, Except.pure]
  have hlen : (polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients.length = pts.length + 1 := by
    rw [polyLagrangeCompVal_length, polyLagrangePrepVal_length]
  rcases hc : (polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients with _ | ⟨hd, tl⟩
  · rw [hc] at hlen; simp at hlen
  · rfl

/-! ## 2. Pure Totality of `fromCompletePoints`, `pointsToPolysLoop`, & `PolyEncoder.nextChunk` -/

theorem enumeratePts_length : ∀ (x : Nat) (ys : List GF16), (PolyEncoder.enumeratePts x ys).length = ys.length
  | _, [] => rfl
  | x, _ :: rest => by simp [PolyEncoder.enumeratePts, enumeratePts_length (x + 1) rest]

theorem checkCompletePoints_enumeratePts :
    ∀ (k : Nat) (ys : List GF16), Poly.checkCompletePoints k (PolyEncoder.enumeratePts k ys) = true
  | _, [] => rfl
  | k, _ :: rest => by
    simp [Poly.checkCompletePoints, PolyEncoder.enumeratePts, checkCompletePoints_enumeratePts (k + 1) rest]

/-- Pure basis polynomial list selected by `Poly.fromCompletePoints` on `pts` of length `n`. -/
@[expose] def completeBasisPolys (pts : List Pt) : List Poly :=
  let n := pts.length
  if n == 0 then []
  else if n == 1 then constPolysToPolys cp1Polys
  else if n == 3 then constPolysToPolys cp3Polys
  else if n == 5 then constPolysToPolys cp5Polys
  else if n == 30 then constPolysToPolys cp30Polys
  else if n == 34 then constPolysToPolys cp34Polys
  else if n == 36 then constPolysToPolys cp36Polys
  else
    let ones : List Pt := pts.map (fun pt => { x := pt.x, y := GF16.ONE })
    (List.range n).map (fun i => polyLagrangePtVal ones i)

private theorem mapM_range_lagrangePt_eq {ones : List Pt} {n : Nat}
    (hlen : ones.length = n) (hreq : 2 * (n + 1) ≤ MAX_MALLOC_REQ) :
    ∀ (xs : List Nat), (∀ i ∈ xs, i < n) →
      xs.mapM (fun i => Poly.lagrangeInterpolatePt ones i) =
        .ok (xs.map (fun i => polyLagrangePtVal ones i))
  | [], _ => rfl
  | i :: rest, hlt => by
    have hi : i < ones.length := by rw [hlen]; exact hlt i (.head _)
    have hreq' : 2 * (ones.length + 1) ≤ MAX_MALLOC_REQ := by rw [hlen]; exact hreq
    simp only [List.mapM_cons, lagrangeInterpolatePt_eq_ok hi hreq',
      mapM_range_lagrangePt_eq hlen hreq rest (fun j hj => hlt j (.tail _ hj)),
      bind, Except.bind, pure, Except.pure, List.map_cons]

/-- Total pure evaluator for `Poly.fromCompletePoints (PolyEncoder.enumeratePts 0 ys)`. -/
@[expose] def fromCompletePointsVal (ys : List GF16) : Poly :=
  let ptVec := PolyEncoder.enumeratePts 0 ys
  Poly.lagrangeSum ptVec (completeBasisPolys ptVec)

theorem fromCompletePoints_enumeratePts_eq_ok {ys : List GF16}
    (hmax : 24 * ys.length ≤ MAX_MALLOC_REQ) :
    Poly.fromCompletePoints (PolyEncoder.enumeratePts 0 ys) = .ok (.ok (fromCompletePointsVal ys)) := by
  have hchk := checkCompletePoints_enumeratePts 0 ys
  have hlen := enumeratePts_length 0 ys
  unfold Poly.fromCompletePoints fromCompletePointsVal completeBasisPolys
  simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (PolyEncoder.enumeratePts 0 ys).length == 0
  · simp [h0, bind, Except.bind, pure, Except.pure]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (PolyEncoder.enumeratePts 0 ys).length == 1
    · simp [h1, completePointsPolys1_eq, bind, Except.bind, pure, Except.pure]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (PolyEncoder.enumeratePts 0 ys).length == 3
      · simp [h3, completePointsPolys3_eq, bind, Except.bind, pure, Except.pure]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : (PolyEncoder.enumeratePts 0 ys).length == 5
        · simp [h5, completePointsPolys5_eq, bind, Except.bind, pure, Except.pure]
        · simp only [h5, Bool.false_eq_true, ↓reduceIte]
          by_cases h30 : (PolyEncoder.enumeratePts 0 ys).length == 30
          · simp [h30, completePointsPolys30_eq, bind, Except.bind, pure, Except.pure]
          · simp only [h30, Bool.false_eq_true, ↓reduceIte]
            by_cases h34 : (PolyEncoder.enumeratePts 0 ys).length == 34
            · simp [h34, completePointsPolys34_eq, bind, Except.bind, pure, Except.pure]
            · simp only [h34, Bool.false_eq_true, ↓reduceIte]
              by_cases h36 : (PolyEncoder.enumeratePts 0 ys).length == 36
              · simp [h36, completePointsPolys36_eq, bind, Except.bind, pure, Except.pure]
              · simp only [h36, Bool.false_eq_true, ↓reduceIte]
                have hn_pos : 1 ≤ (PolyEncoder.enumeratePts 0 ys).length := by
                  rcases Nat.eq_zero_or_pos (PolyEncoder.enumeratePts 0 ys).length with hz | hp
                  · exact absurd (beq_iff_eq.mpr hz) h0
                  · exact hp
                have hreq : 2 * ((PolyEncoder.enumeratePts 0 ys).length + 1) ≤ MAX_MALLOC_REQ := by omega
                rw [mapM_range_lagrangePt_eq (List.length_map _) hreq (List.range _)
                  (fun i hi => List.mem_range.mp hi)]
                rfl

theorem addAssignCoeffs_length_eq :
    ∀ (xs ys : List GF16), (xs.length = 0 ∨ xs.length = ys.length) →
      (Poly.addAssignCoeffs xs ys).length = ys.length
  | [], ys, _ => by cases ys <;> rfl
  | _ :: _, [], h => by simp at h
  | _ :: xs, _ :: ys, h => by
    have h' : xs.length = 0 ∨ xs.length = ys.length := by simp at h; omega
    simp [Poly.addAssignCoeffs, addAssignCoeffs_length_eq xs ys h']

theorem parallelMult_length (m : GF16) : ∀ (cs : List GF16), (parallelMult m cs).length = cs.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by simp [parallelMult, parallelMult_length m rest]

theorem completeBasisPolys_lengths (pts : List Pt) :
    (completeBasisPolys pts).length = pts.length ∧
    ∀ p ∈ completeBasisPolys pts, p.coefficients.length = pts.length := by
  unfold completeBasisPolys
  by_cases h0 : pts.length == 0
  · have hz := beq_iff_eq.mp h0; simp [hz]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : pts.length == 1
    · have he := beq_iff_eq.mp h1; simp [he, constPolysToPolys, cp1Polys, PolyConst.toPoly]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : pts.length == 3
      · have he := beq_iff_eq.mp h3; simp [he, constPolysToPolys, cp3Polys, PolyConst.toPoly]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : pts.length == 5
        · have he := beq_iff_eq.mp h5; simp [he, constPolysToPolys, cp5Polys, PolyConst.toPoly]
        · simp only [h5, Bool.false_eq_true, ↓reduceIte]
          by_cases h30 : pts.length == 30
          · have he := beq_iff_eq.mp h30
            refine ⟨by rw [he]; simp [constPolysToPolys, cp30Polys], ?_⟩
            simp only [h30, ↓reduceIte]
            have hdec : (constPolysToPolys cp30Polys).all (fun p => p.coefficients.length == 30) = true := by decide
            exact fun p hp => he ▸ beq_iff_eq.mp (List.all_eq_true.mp hdec p hp)
          · simp only [h30, Bool.false_eq_true, ↓reduceIte]
            by_cases h34 : pts.length == 34
            · have he := beq_iff_eq.mp h34
              refine ⟨by rw [he]; simp [constPolysToPolys, cp34Polys], ?_⟩
              simp only [h34, ↓reduceIte]
              have hdec : (constPolysToPolys cp34Polys).all (fun p => p.coefficients.length == 34) = true := by decide
              exact fun p hp => he ▸ beq_iff_eq.mp (List.all_eq_true.mp hdec p hp)
            · simp only [h34, Bool.false_eq_true, ↓reduceIte]
              by_cases h36 : pts.length == 36
              · have he := beq_iff_eq.mp h36
                refine ⟨by rw [he]; simp [constPolysToPolys, cp36Polys], ?_⟩
                simp only [h36, ↓reduceIte]
                have hdec : (constPolysToPolys cp36Polys).all (fun p => p.coefficients.length == 36) = true := by decide
                exact fun p hp => he ▸ beq_iff_eq.mp (List.all_eq_true.mp hdec p hp)
              · simp only [h36, Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range,
                  true_and, List.mem_map]
                rintro p ⟨i, _, rfl⟩
                rw [polyLagrangePtVal_length, List.length_map]

private theorem lagrangeSum_foldl_length (n : Nat) :
    ∀ (pairs : List (Pt × Poly)) (acc : Poly),
      (∀ pair ∈ pairs, pair.2.coefficients.length = n) →
      (acc.coefficients.length = 0 ∨ acc.coefficients.length = n) →
      pairs ≠ [] →
      ((pairs.foldl (fun out (pt, poly) => out.addAssign (poly.multAssign pt.y)) acc).coefficients.length = n)
  | [], _, _, _, hne => absurd rfl hne
  | [(pt, poly)], acc, hall, hacc, _ => by
    simp only [List.foldl_cons, List.foldl_nil, Poly.addAssign, Poly.multAssign]
    have hp : (parallelMult pt.y poly.coefficients).length = n := by
      rw [parallelMult_length]; exact hall (pt, poly) (.head _)
    rw [addAssignCoeffs_length_eq _ _ (hp ▸ hacc), hp]
  | (pt, poly) :: p2 :: rest, acc, hall, hacc, _ => by
    simp only [List.foldl_cons]
    have hp : (parallelMult pt.y poly.coefficients).length = n := by
      rw [parallelMult_length]; exact hall (pt, poly) (.head _)
    have hnext : ((acc.addAssign (poly.multAssign pt.y)).coefficients).length = n := by
      dsimp only [Poly.addAssign, Poly.multAssign]
      rw [addAssignCoeffs_length_eq _ _ (hp ▸ hacc), hp]
    exact lagrangeSum_foldl_length n (p2 :: rest) _
      (fun q hq => hall q (.tail _ hq)) (.inr hnext) (by simp)

theorem fromCompletePointsVal_length (ys : List GF16) :
    (fromCompletePointsVal ys).coefficients.length = ys.length := by
  unfold fromCompletePointsVal Poly.lagrangeSum
  let ptVec := PolyEncoder.enumeratePts 0 ys
  have hpt : ptVec.length = ys.length := enumeratePts_length 0 ys
  rcases completeBasisPolys_lengths ptVec with ⟨hlenB, hallB⟩
  rcases ys with _ | ⟨y0, yrest⟩
  · simp [PolyEncoder.enumeratePts, Poly.zero]
  · have hzip_ne : ptVec.zip (completeBasisPolys ptVec) ≠ [] := by
      intro hz
      have := congrArg List.length hz
      simp [hlenB, hpt] at this
    rw [← hpt]
    refine lagrangeSum_foldl_length ptVec.length _ _ ?_ (.inl rfl) hzip_ne
    intro pair hmem
    exact hallB pair.2 (List.of_mem_zip hmem).2

/-- Total pure evaluator for `PolyEncoder.pointsToPolysLoop pts 0 16 []`. -/
@[expose] def pointsToPolysVal (pts : List Point) : List Poly :=
  pts.map fun pt => fromCompletePointsVal pt.value

theorem pointsToPolysLoop_eq_ok {pts : List Point}
    (hmax : ∀ pt ∈ pts, 24 * pt.value.length ≤ MAX_MALLOC_REQ) :
    ∀ (i rem : Nat) (acc : List Poly), i + rem = pts.length →
      PolyEncoder.pointsToPolysLoop pts i rem acc =
        .ok (acc ++ (pts.drop i).map (fun pt => fromCompletePointsVal pt.value))
  | i, 0, acc, hsum => by
    rw [List.drop_of_length_le (by omega), List.map_nil, List.append_nil]; rfl
  | i, rem + 1, acc, hsum => by
    have hi : i < pts.length := by omega
    have hpt : pts[i]? = some pts[i] := List.getElem?_eq_getElem hi
    have hm : 24 * pts[i].value.length ≤ MAX_MALLOC_REQ := hmax pts[i] (List.getElem_mem hi)
    simp only [PolyEncoder.pointsToPolysLoop, hpt, fromCompletePoints_enumeratePts_eq_ok hm,
      bind, Except.bind, pointsToPolysLoop_eq_ok hmax (i + 1) rem _ (by omega),
      List.drop_eq_getElem_cons hi, List.map_cons, List.append_assoc, List.singleton_append]

/-- Well-formedness and allocation-ceiling invariant for `PolyEncoder.nextChunk`. -/
@[expose] def PolyEncoderNextChunkMaxOk (enc : PolyEncoder) : Prop :=
  match enc.s with
  | .points pts => pts.length = 16 ∧ ∀ pt ∈ pts, 24 * pt.value.length ≤ MAX_MALLOC_REQ
  | .polys polys => polys.length = 16 ∧ ∀ p ∈ polys, 2 * p.coefficients.length ≤ MAX_MALLOC_REQ

theorem polyEncoderNextChunkMaxOk_of_le_65536 {enc : PolyEncoder}
    (h : match enc.s with
      | .points pts => pts.length = 16 ∧ ∀ pt ∈ pts, pt.value.length ≤ 65536
      | .polys polys => polys.length = 16 ∧ ∀ p ∈ polys, p.coefficients.length ≤ 65536) :
    PolyEncoderNextChunkMaxOk enc := by
  unfold PolyEncoderNextChunkMaxOk
  cases hs : enc.s with
  | points pts =>
    rw [hs] at h; exact ⟨h.1, fun pt hpt => by have := h.2 pt hpt; dsimp [MAX_MALLOC_REQ]; omega⟩
  | polys polys =>
    rw [hs] at h; exact ⟨h.1, fun p hp => by have := h.2 p hp; dsimp [MAX_MALLOC_REQ]; omega⟩

/-- Total pure evaluator for `PolyEncoder.pointAt`. -/
@[expose] def pointAtVal (self : PolyEncoder) (poly idx : Nat) : PolyEncoder × GF16 :=
  match self.s with
  | .points pts =>
    let pt := pts.getD poly { value := [] }
    if h : idx < pt.value.length then
      (self, pt.value[idx])
    else
      let polys := pointsToPolysVal pts
      let self' : PolyEncoder := { self with s := .polys polys }
      (self', polyComputeAtVal (polys.getD poly Poly.zero) (GF16.new (BitVec.ofNat 16 idx)))
  | .polys polys =>
    (self, polyComputeAtVal (polys.getD poly Poly.zero) (GF16.new (BitVec.ofNat 16 idx)))

theorem pointAt_eq_ok {self : PolyEncoder} {poly idx : Nat}
    (hwf : PolyEncoderNextChunkMaxOk self) (hpoly : poly < 16) :
    self.pointAt poly idx = .ok (pointAtVal self poly idx) ∧
    PolyEncoderNextChunkMaxOk (pointAtVal self poly idx).1 ∧
    (pointAtVal self poly idx).1.idx = self.idx := by
  unfold PolyEncoder.pointAt pointAtVal
  unfold PolyEncoderNextChunkMaxOk at hwf
  cases hs : self.s with
  | polys polys =>
    rw [hs] at hwf; rcases hwf with ⟨hlen, hmax⟩
    have hp : polys[poly]? = some (polys[poly]'(by omega)) := List.getElem?_eq_getElem (by omega)
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp only [hs, List.getD_eq_getElem?_getD, hp, Option.getD_some, polyComputeAt_eq_ok,
      PolyEncoderNextChunkMaxOk]
    exact ⟨trivial, ⟨hlen, hmax⟩, trivial⟩
  | points pts =>
    rw [hs] at hwf; rcases hwf with ⟨hlen, hmax⟩
    have hpt : pts[poly]? = some (pts[poly]'(by omega)) := List.getElem?_eq_getElem (by omega)
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp only [List.getD_eq_getElem?_getD, hpt, Option.getD_some]
    by_cases hlt : idx < (pts[poly]'(by omega)).value.length
    · have hv : (pts[poly]'(by omega)).value[idx]? = some ((pts[poly]'(by omega)).value[idx]'hlt) :=
        List.getElem?_eq_getElem hlt
      simp only [hlt, ↓reduceDIte, hv, PolyEncoderNextChunkMaxOk, hs]
      exact ⟨trivial, ⟨hlen, hmax⟩, trivial⟩
    · have hv : (pts[poly]'(by omega)).value[idx]? = none :=
        List.getElem?_eq_none (by omega)
      have hnum : NUM_POLYS = 16 := rfl
      have hloop := pointsToPolysLoop_eq_ok hmax 0 NUM_POLYS [] (by rw [hnum]; omega)
      simp only [List.drop_zero, List.nil_append] at hloop
      have hp_get : (pts.map (fun pt => fromCompletePointsVal pt.value))[poly]? =
          some ((pts.map (fun pt => fromCompletePointsVal pt.value))[poly]'(by rw [List.length_map, hlen]; omega)) :=
        List.getElem?_eq_getElem (by rw [List.length_map, hlen]; omega)
      simp only [hlt, ↓reduceDIte, hv, hloop, pointsToPolysVal,
        hp_get, Option.getD_some, polyComputeAt_eq_ok, PolyEncoderNextChunkMaxOk,
        List.length_map, hlen, true_and, and_true, List.mem_map]
      rintro p ⟨pt, hmem, rfl⟩
      rw [fromCompletePointsVal_length]; have := hmax pt hmem; omega

/-- Total pure evaluator for `PolyEncoder.chunkAtLoop`. -/
@[expose] def chunkAtLoopVal (idx : BitVec 16) :
    (i rem : Nat) → PolyEncoder → PolyEncoder × List.Vector (BitVec 8) (2 * rem)
  | _, 0, self => (self, List.Vector.nil)
  | i, rem + 1, self =>
    let totalIdx := idx.toNat * 16 + i
    let (self', p) := pointAtVal self (totalIdx % 16) (totalIdx / 16)
    let (self'', tail) := chunkAtLoopVal idx (i + 1) rem self'
    ((self'', ((p.value >>> 8).setWidth 8) ::ᵥ (p.value.setWidth 8) ::ᵥ tail))

theorem chunkAtLoop_eq_ok (idx : BitVec 16) :
    ∀ (i rem : Nat) (self : PolyEncoder),
      i + rem = 16 → PolyEncoderNextChunkMaxOk self →
      PolyEncoder.chunkAtLoop idx i rem self = .ok (chunkAtLoopVal idx i rem self) ∧
      PolyEncoderNextChunkMaxOk (chunkAtLoopVal idx i rem self).1 ∧
      (chunkAtLoopVal idx i rem self).1.idx = self.idx
  | _, 0, self, _, hwf => ⟨rfl, hwf, rfl⟩
  | i, rem + 1, self, hsum, hwf => by
    have hmod : (idx.toNat * 16 + i) % 16 < 16 := Nat.mod_lt _ (by decide)
    rcases pointAt_eq_ok hwf hmod with ⟨hp_ok, hwf1, hidx1⟩
    rcases chunkAtLoop_eq_ok idx (i + 1) rem _ (by omega) hwf1 with ⟨htail_ok, hwf2, hidx2⟩
    dsimp only [PolyEncoder.chunkAtLoop, chunkAtLoopVal, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hp_ok]
    dsimp only
    rw [htail_ok]
    exact ⟨rfl, hwf2, hidx2.trans hidx1⟩

/-- Total pure `(enc', chunk)` output of `<PolyEncoder as Encoder>::next_chunk`. -/
@[expose] def polyNextChunkVal (self : PolyEncoder) : PolyEncoder × Chunk :=
  let idx16 := self.idx.setWidth 16
  let (self', data) := chunkAtLoopVal idx16 0 16 self
  ({ self' with idx := self'.idx + 1#32 }, { index := idx16, data := data })

theorem nextChunk_eq_ok {self : PolyEncoder} (hwf : PolyEncoderNextChunkMaxOk self) :
    self.nextChunk = .ok (polyNextChunkVal self) := by
  rcases chunkAtLoop_eq_ok (self.idx.setWidth 16) 0 16 self (by decide) hwf with ⟨hloop, _, _⟩
  simp [PolyEncoder.nextChunk, PolyEncoder.chunkAt, polyNextChunkVal, hloop, bind, Except.bind, pure, Except.pure]

theorem polyNextChunkVal_fst_maxOk {self : PolyEncoder} (hwf : PolyEncoderNextChunkMaxOk self) :
    PolyEncoderNextChunkMaxOk (polyNextChunkVal self).1 := by
  rcases chunkAtLoop_eq_ok (self.idx.setWidth 16) 0 16 self (by decide) hwf with ⟨_, hwf', _⟩
  simpa [polyNextChunkVal, PolyEncoderNextChunkMaxOk] using hwf'

/-! ## 3. Placement, `.rodata` Alias Transfers, Resource Budgets, & `AbiSpec` Contract -/

/-- All `bl` call-site offsets inside `polyEncoderNextChunkAtom`. -/
@[expose] def nextChunkCallOffsets : List Nat :=
  [ 0x38, 0x44, 0x94, 0xb0, 0xd8, 0x1d4, 0x1f8, 0x21c,
    0x26c, 0x278, 0x284, 0x290, 0x29c, 0x2a8, 0x2b4, 0x2c0,
    0x2cc, 0x2d8, 0x2e4, 0x2f0, 0x2fc, 0x308, 0x314, 0x320,
    0x32c, 0x338, 0x344, 0x350, 0x35c, 0x368, 0x374, 0x380,
    0x38c, 0x398, 0x3a4, 0x3b0, 0x3bc, 0x3c8, 0x3d4, 0x3e0,
    0x4cc, 0x4d8, 0x5ac, 0x5b8, 0x610, 0x61c, 0x658,
    0x680, 0x68c, 0x698, 0x6a4, 0x6cc, 0x6d8, 0x6f8, 0x704, 0x72c, 0x738,
    0x754, 0x760, 0x7b8, 0x7c4, 0x800, 0x820, 0x82c,
    0x860, 0x86c, 0x878, 0x884, 0x8b0, 0x8bc, 0x8e4, 0x8f0, 0x918, 0x924, 0x94c, 0x958, 0x984, 0x990,
    0x99c, 0x9a8, 0xa00, 0xa0c, 0xa48, 0xa90, 0xa9c, 0xaa8, 0xab4, 0xad4, 0xae0,
    0xb18, 0xb44, 0xb50, 0xb6c, 0xdbc, 0xe1c, 0xe84, 0xee4, 0xf00, 0xf78,
    0xfc0, 0xfe4, 0x1018, 0x1044,
    0x1260, 0x126c, 0x12b0, 0x12d0, 0x12f4, 0x1300, 0x1334, 0x134c, 0x13a0, 0x13b4, 0x13c0,
    0x13d8, 0x13e0, 0x13fc, 0x143c ]

/-- Placement obligations for `<PolyEncoder as Encoder>::next_chunk` (`polyEncoderNextChunkAtom`). -/
structure SpqrPolyNextChunkPlacement (pl : LinkPlacement) : Prop where
  eval : SpqrPolyEvalPlacement pl := by exact {}
  interp : SpqrPolyInterpPlacement pl := by exact {}
  drop : SpqrDropPlacement pl := by exact {}
  sym_next_chunk : pl.symAddr spqrPolyEncoderNextChunkSym = pl.atomAddr polyEncoderNextChunkAtom.id := by decide
  ven_next_chunk : ∀ off ∈ nextChunkCallOffsets, pl.veneerAt polyEncoderNextChunkAtom.id off = none := by decide
  eq_280_130 : pl.atomAddr cst16_off280Atom.id = pl.atomAddr cst16_off130Atom.id := by decide
  eq_230_180 : pl.atomAddr cst16_off230Atom.id = pl.atomAddr cst16_off180Atom.id := by decide
  eq_290_1b0 : pl.atomAddr cst16_off290Atom.id = pl.atomAddr cst16_off1b0Atom.id := by decide

/-- Persistent `.text` + `.rodata` bundle for `<PolyEncoder as Encoder>::next_chunk` (using only
primary `Spqr` `cfg.entries` atoms; `SHF_MERGE` aliases `cst16_off{230,280,290}` transfer via
`roDataAtomLoaded_of_eq_addr`). -/
@[expose] def SpqrPolyNextChunkCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded polyEncoderNextChunkAtom pl ∗
  SpqrPolyEvalCodeCtx pl ∗
  SpqrPolyInterpCodeCtx pl ∗
  SpqrDropCodeCtx pl ∗
  SpqrCpuCodeCtx pl ∗
  RODataAtomLoaded cst8_off28Atom pl ∗
  RODataAtomLoaded cst8_off30Atom pl ∗
  RODataAtomLoaded cst16_off130Atom pl ∗
  RODataAtomLoaded cst16_off180Atom pl ∗
  RODataAtomLoaded cst16_off1b0Atom pl ∗
  RODataAtomLoaded cst16_off240Atom pl ∗
  RODataAtomLoaded cst16_off250Atom pl ∗
  RODataAtomLoaded cst16_off260Atom pl ∗
  RODataAtomLoaded cst16_off270Atom pl ∗
  RODataAtomLoaded cst16_off2a0Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom pl ∗
  RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom pl

instance instSepPersistentSpqrPolyNextChunkCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrPolyNextChunkCodeCtx pl) := by
  unfold SpqrPolyNextChunkCodeCtx; infer_instance

theorem roData_cst16_off280 {pl : LinkPlacement} (hpl : SpqrPolyNextChunkPlacement pl) :
    RODataAtomLoaded cst16_off130Atom pl ⊢ RODataAtomLoaded cst16_off280Atom pl :=
  roDataAtomLoaded_of_eq_addr hpl.eq_280_130

theorem roData_cst16_off230 {pl : LinkPlacement} (hpl : SpqrPolyNextChunkPlacement pl) :
    RODataAtomLoaded cst16_off180Atom pl ⊢ RODataAtomLoaded cst16_off230Atom pl :=
  roDataAtomLoaded_of_eq_addr hpl.eq_230_180

theorem roData_cst16_off290 {pl : LinkPlacement} (hpl : SpqrPolyNextChunkPlacement pl) :
    RODataAtomLoaded cst16_off1b0Atom pl ⊢ RODataAtomLoaded cst16_off290Atom pl :=
  roDataAtomLoaded_of_eq_addr hpl.eq_290_1b0

/-- `O(1)` 6-tuple equality for `d8` + `d11..d15` (`d8..d10` are spilled to `[sp' + 0x530..0x550]`). -/
abbrev d11To15 (rb : MachineRegs) :=
  (rb.simd.v8.truncate 64, rb.simd.v11.truncate 64, rb.simd.v12.truncate 64,
   rb.simd.v13.truncate 64, rb.simd.v14.truncate 64, rb.simd.v15.truncate 64)

theorem d11To15_of_cs {rb rb' : MachineRegs} (h : CalleeSavedPreserved rb rb') :
    d11To15 rb' = d11To15 rb := by
  simp only [d11To15, h.d8_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq]

/-- Generous per-point physical heap budget dominating `fromCompletePoints` across all `n` branches. -/
@[expose] def pointInterpPhysNeed (n : Nat) : Nat :=
  2 * mallocPhysCost (4 * n) + mallocPhysCost (24 * n) + mallocPhysCost (2 * n) +
    n * (mallocPhysCost (2 * (n + 1)) + 2 * mallocPhysCost (2 * n))

/-- Generous per-point VA-slot budget dominating `fromCompletePoints` across all `n` branches. -/
@[expose] def pointInterpSlotsNeed (n : Nat) : Nat :=
  2 * mallocSlotsCost (4 * n) + mallocSlotsCost (24 * n) + mallocSlotsCost (2 * n) +
    n * (mallocSlotsCost (2 * (n + 1)) + 2 * mallocSlotsCost (2 * n))

/-- Physical heap budget for `<PolyEncoder as Encoder>::next_chunk`. -/
@[expose] def nextChunkPhysCost (enc : PolyEncoder) : Nat :=
  match enc.s with
  | .polys polys =>
    mallocPhysCost 32 + (polys.map fun p => polyComputeAtPhysNeed p.coefficients.length).sum
  | .points pts =>
    mallocPhysCost 32 + 16 * mallocPhysCost 2 +
      (pts.map fun pt =>
        pointInterpPhysNeed pt.value.length +
        polyComputeAtPhysNeed 0 + polyComputeAtPhysNeed pt.value.length).sum

/-- VA-slot budget for `<PolyEncoder as Encoder>::next_chunk`. -/
@[expose] def nextChunkSlotsCost (enc : PolyEncoder) : Nat :=
  match enc.s with
  | .polys polys =>
    mallocSlotsCost 32 + (polys.map fun p => polyComputeAtSlotsCost p.coefficients.length).sum
  | .points pts =>
    mallocSlotsCost 32 + 16 * mallocSlotsCost 2 +
      (pts.map fun pt =>
        pointInterpSlotsNeed pt.value.length +
        polyComputeAtSlotsCost 0 + polyComputeAtSlotsCost pt.value.length).sum

/-- Stack budget for `<PolyEncoder as Encoder>::next_chunk` (`0x5b0 = 1456` B frame + max callee). -/
@[expose] def nextChunkStackNeed (allocSN deallocSN reallocSN hwcapStackNeed : Nat) : Nat :=
  0x5b0 + (464 + hwcapStackNeed + allocSN + reallocSN + deallocSN)

/-- AAPCS64 contract for `<PolyEncoder as Encoder>::next_chunk(&mut self @ x0, sret @ x8)`. -/
@[expose] def polyEncoderNextChunkSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr⌝ ∗
    PolyEncoderOwn m.Block selfPtr .full enc ∗
    ptsToUninit sretPtr 0x22 ∗
    (⌜PolyEncoderNextChunkMaxOk enc ∧
      nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap physAvail slotsAvail)
  post := fun _ _ =>
    PolyEncoderOwn m.Block selfPtr .full (polyNextChunkVal enc).1 ∗
    ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
    (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc))

@[simp]
theorem polyEncoderNextChunkSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (polyEncoderNextChunkSpec m selfPtr sretPtr enc
      physAvail slotsAvail allocSN deallocSN reallocSN
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem polyEncoderNextChunkSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    (polyEncoderNextChunkSpec m selfPtr sretPtr enc
      physAvail slotsAvail allocSN deallocSN reallocSN
      lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Spqr.PolyNextChunkPure
