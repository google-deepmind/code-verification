/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Base Totality & Ownership (`PolyDecodedMsgBase`)

Pure totality of `Poly.lagrangeInterpolate` and `PolyDecoder.decodedMessage` under
`PolyDecoderWf`, linear heap/slot budget upper bounds, placement/context bundles, and
indexed ownership helpers (`SortedSetSliceWithPtrs`, `PtRefSliceOwn`, `OptPolySliceOwn`,
`OptPolySliceReady`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  sepExists_sepConj_left bupd_intro bupd_mono bupd_sepConj bupd_frame_l
  ptsTo_uninit_of_full ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memsetUninitSpec memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt SortedSetPt Poly PolyDecoder USIZE_MAX u16ToBeBytes)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrFlatVecOwn PolyOwn SortedSetPtOwn
  SortedSetSliceOwn gf16ListLeBytes ptListLeBytes ptListLeBytes_length spqrPolyDecoderDecodedMsgSym)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom SpqrPolyExtDeps SortedSetPtWf PolyDecoderWf
  hwBinarySearch_eq_spec reclaim_flatVec_buf_gen)
open LibsignalBinary.Proofs.Spqr.PolyEval (SpqrPolyEvalPlacement SpqrPolyEvalCodeCtx
  polyComputeAtVal polyComputeAt_eq_ok polyComputeAtPhysNeed)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (SpqrPolyInterpPlacement SpqrPolyInterpCodeCtx
  polyLagrangePrepVal polyLagrangePrepVal_length lagrangeInterpolatePrepare_eq_ok)
open LibsignalBinary.Proofs.Spqr.PolyInterp (polyLagrangeCompVal polyLagrangeCompVal_length
  lagrangeInterpolateComplete_eq_ok)

/-! ## 1. Pure Totality for `collectPointsVecs`, `lagrangeInterpolate`, & `decodedMessage` -/

@[expose] def collectPointsVecsPure (dec : PolyDecoder) :
    Nat → Nat → Bool → List (List Pt) → Bool × List (List Pt)
  | _, 0, retNone, acc => (retNone, acc)
  | i, rem + 1, retNone, acc =>
    let pts := dec.pts.getD i SortedSetPt.new; let nec := dec.necessaryPoints i
    if pts.len < nec then collectPointsVecsPure dec (i + 1) rem true acc
    else collectPointsVecsPure dec (i + 1) rem retNone (acc ++ [pts.asSlice.take nec])

@[expose] def expectedPointsVecs (dec : PolyDecoder) : Nat → Nat → List (List Pt)
  | _, 0 => []
  | i, rem + 1 => (dec.pts.getD i SortedSetPt.new).vec.take (dec.necessaryPoints i) :: expectedPointsVecs dec (i + 1) rem

theorem expectedPointsVecs_length (dec : PolyDecoder) : ∀ (rem i : Nat), (expectedPointsVecs dec i rem).length = rem
  | 0, _ => rfl
  | rem + 1, i => by simp [expectedPointsVecs, expectedPointsVecs_length dec rem (i + 1)]

theorem expectedPointsVecs_getD (dec : PolyDecoder) :
    ∀ (rem i k : Nat), k < rem →
      (expectedPointsVecs dec i rem).getD k [] = (dec.pts.getD (i + k) SortedSetPt.new).vec.take (dec.necessaryPoints (i + k))
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => by simp [expectedPointsVecs]
  | rem + 1, i, k + 1, hk => by
    simp only [expectedPointsVecs, List.getD_cons_succ]
    rw [expectedPointsVecs_getD dec rem (i + 1) k (by omega), show i + 1 + k = i + (k + 1) by omega]

theorem collectPointsVecs_eq_ok (dec : PolyDecoder) :
    ∀ (rem i : Nat) (retNone : Bool) (acc : List (List Pt)), i + rem ≤ dec.pts.length →
      dec.collectPointsVecs i rem retNone acc = .ok (collectPointsVecsPure dec i rem retNone acc)
  | 0, _, _, _, _ => rfl
  | rem + 1, i, retNone, acc, hbnd => by
    have hget : dec.pts[i]? = some (dec.pts[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    simp only [PolyDecoder.collectPointsVecs, collectPointsVecsPure, List.getD_eq_getElem?_getD, hget, Option.getD_some]
    split <;> exact collectPointsVecs_eq_ok dec rem (i + 1) _ _ (by omega)

theorem collectPointsVecsPure_true_fst (dec : PolyDecoder) :
    ∀ (rem i : Nat) (acc : List (List Pt)), (collectPointsVecsPure dec i rem true acc).1 = true
  | 0, _, _ => rfl
  | rem + 1, i, _ => by simp only [collectPointsVecsPure]; split <;> exact collectPointsVecsPure_true_fst dec rem (i + 1) _

theorem collectPointsVecsPure_false_spec {dec : PolyDecoder} (h16 : dec.pts.length = 16) :
    ∀ (rem i : Nat) (acc : List (List Pt)),
      i + rem = 16 →
      (collectPointsVecsPure dec i rem false acc).1 = false →
      (∀ k, i ≤ k → k < 16 →
        dec.necessaryPoints k ≤ (dec.pts.getD k SortedSetPt.new).vec.length) ∧
      (collectPointsVecsPure dec i rem false acc).2 = acc ++ expectedPointsVecs dec i rem
  | 0, _, acc, _, _ => ⟨fun _ hik hk16 => by omega, by simp [expectedPointsVecs, collectPointsVecsPure]⟩
  | rem + 1, i, acc, hsum, hfst => by
    simp only [collectPointsVecsPure, SortedSetPt.len, SortedSetPt.asSlice] at hfst ⊢
    by_cases hlt : (dec.pts.getD i SortedSetPt.new).vec.length < dec.necessaryPoints i
    · simp only [hlt, ↓reduceIte, collectPointsVecsPure_true_fst] at hfst
      exact Bool.noConfusion hfst
    · simp only [hlt, ↓reduceIte] at hfst ⊢
      obtain ⟨hge_rest, heq_rest⟩ :=
        collectPointsVecsPure_false_spec h16 rem (i + 1)
          (acc ++ [(dec.pts.getD i SortedSetPt.new).vec.take (dec.necessaryPoints i)])
          (by omega) hfst
      refine ⟨fun k hik hk16 => ?_, ?_⟩
      · by_cases hki : k = i
        · subst hki; omega
        · exact hge_rest k (by omega) hk16
      · rw [heq_rest, List.append_assoc, List.singleton_append]; rfl

theorem nec_bounds_of_idx_lt {dec : PolyDecoder} {idx : Nat}
    (hidx : idx < dec.ptsNeeded) (hreq : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ) :
    let poly := idx % 16
    let nec := dec.necessaryPoints poly
    1 ≤ nec ∧ idx / 16 < nec ∧ nec ≤ dec.ptsNeeded ∧
      2 * nec ≤ MAX_MALLOC_REQ ∧ 2 * (nec + 1) ≤ MAX_MALLOC_REQ := by
  dsimp only [PolyDecoder.necessaryPoints]
  have hmax : 4 ≤ MAX_MALLOC_REQ := by dsimp [MAX_MALLOC_REQ]; decide
  split <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- `Poly.lagrangeAccumulateCoeffs` computes `outCoeffs.take j ++ zipWith GF16.add (outCoeffs.drop j) (workTail.drop j)`. -/
theorem lagrangeAccumulateCoeffs_eq_ok :
    ∀ (rem j : Nat) (outCoeffs : List GF16) (w0 : GF16) (workTail : List GF16),
      j + rem = outCoeffs.length →
      workTail.length = outCoeffs.length →
      outCoeffs.length ≤ USIZE_MAX →
      Poly.lagrangeAccumulateCoeffs j rem outCoeffs (w0 :: workTail) =
        .ok (outCoeffs.take j ++ List.zipWith GF16.add (outCoeffs.drop j) (workTail.drop j))
  | 0, j, outCoeffs, _, _, hsum, _, _ => by
    have hj : j = outCoeffs.length := by omega
    subst hj; simp [Poly.lagrangeAccumulateCoeffs]
  | rem + 1, j, outCoeffs, w0, workTail, hsum, hlen, husz => by
    have hj_lt : j < outCoeffs.length := by omega
    have hj_w : j < workTail.length := by omega
    have hout : outCoeffs[j]? = some (outCoeffs[j]'hj_lt) := List.getElem?_eq_getElem hj_lt
    have hwork : (w0 :: workTail)[j + 1]? = some (workTail[j]'hj_w) := by
      simp [List.getElem?_cons_succ, List.getElem?_eq_getElem hj_w]
    have hn_ovf : ¬ (j + 1 > USIZE_MAX) := by omega
    simp only [Poly.lagrangeAccumulateCoeffs, hn_ovf, ↓reduceIte, hout, hwork]
    set v := GF16.add (outCoeffs[j]'hj_lt) (workTail[j]'hj_w)
    have hlen_set : (outCoeffs.set j v).length = outCoeffs.length := List.length_set
    rw [lagrangeAccumulateCoeffs_eq_ok rem (j + 1) (outCoeffs.set j v) w0 workTail
      (by rw [hlen_set]; omega) (by rw [hlen_set]; exact hlen) (by rw [hlen_set]; exact husz)]
    congr 1
    have htake : (outCoeffs.set j v).take (j + 1) = outCoeffs.take j ++ [v] := by
      rw [List.take_add_one, List.take_set_of_le (Nat.le_refl j),
        List.getElem?_set_self hj_lt, Option.toList_some]
    rw [htake, List.drop_set_of_lt (by omega), List.drop_eq_getElem_cons hj_lt,
      List.drop_eq_getElem_cons hj_w, List.zipWith_cons_cons, List.append_assoc,
      List.singleton_append]

/-- Pure loop value for `Poly.lagrangeInterpolateLoop`. -/
@[expose] def lagrangeInterpLoopPure (template : Poly) (pts : List Pt) :
    Nat → Nat → List GF16 → List GF16
  | _, 0, outCoeffs => outCoeffs
  | i, rem + 1, outCoeffs =>
    let wc := polyLagrangeCompVal template pts i
    lagrangeInterpLoopPure template pts (i + 1) rem
      (List.zipWith GF16.add outCoeffs (wc.coefficients.drop 1))

theorem lagrangeInterpLoopPure_length (template : Poly) {pts : List Pt}
    (htlen : template.coefficients.length = pts.length + 1) :
    ∀ (rem i : Nat) (outCoeffs : List GF16),
      outCoeffs.length = pts.length →
      (lagrangeInterpLoopPure template pts i rem outCoeffs).length = pts.length
  | 0, _, _, hout => hout
  | rem + 1, i, outCoeffs, hout => by
    simp only [lagrangeInterpLoopPure]
    apply lagrangeInterpLoopPure_length template htlen rem (i + 1)
    have hwc_len : ((polyLagrangeCompVal template pts i).coefficients.drop 1).length = pts.length := by
      rw [List.length_drop, polyLagrangeCompVal_length, htlen]; omega
    rw [List.length_zipWith, hout, hwc_len, Nat.min_self]

theorem lagrangeInterpolateLoop_eq_ok (template : Poly) {pts : List Pt}
    (htlen : template.coefficients.length = pts.length + 1)
    (hreq : 2 * (pts.length + 1) ≤ MAX_MALLOC_REQ) :
    ∀ (rem i : Nat) (outCoeffs : List GF16),
      i + rem = pts.length →
      outCoeffs.length = pts.length →
      Poly.lagrangeInterpolateLoop template pts i rem outCoeffs =
        .ok (lagrangeInterpLoopPure template pts i rem outCoeffs)
  | 0, _, _, _, _ => rfl
  | rem + 1, i, outCoeffs, hsum, hout_len => by
    have hwc_ok := lagrangeInterpolateComplete_eq_ok (self := template) (pts := pts) (i := i) (by omega)
    have hwc_len : (polyLagrangeCompVal template pts i).coefficients.length = pts.length + 1 := by
      rw [polyLagrangeCompVal_length, htlen]
    rcases hwc_cs : (polyLagrangeCompVal template pts i).coefficients with _ | ⟨w0, workTail⟩
    · rw [hwc_cs] at hwc_len; simp at hwc_len
    · have hwt_len : workTail.length = outCoeffs.length := by
        rw [hwc_cs, List.length_cons] at hwc_len; omega
      have husz : outCoeffs.length ≤ USIZE_MAX := by
        dsimp [MAX_MALLOC_REQ, USIZE_MAX] at hreq ⊢; omega
      have hacc := lagrangeAccumulateCoeffs_eq_ok outCoeffs.length 0 outCoeffs w0 workTail
        (Nat.zero_add _) hwt_len husz
      simp only [List.take_zero, List.drop_zero, List.nil_append] at hacc
      simp only [Poly.lagrangeInterpolateLoop, lagrangeInterpLoopPure]
      change (do
        let working ← template.lagrangeInterpolateComplete pts i
        let outCoeffs' ← Poly.lagrangeAccumulateCoeffs 0 outCoeffs.length outCoeffs working.coefficients
        Poly.lagrangeInterpolateLoop template pts (i + 1) rem outCoeffs') = _
      rw [hwc_ok]; dsimp only [bind, Except.bind]
      rw [hwc_cs, hacc]; dsimp only [bind, Except.bind, List.drop]
      exact lagrangeInterpolateLoop_eq_ok template htlen hreq rem (i + 1)
        (List.zipWith GF16.add outCoeffs workTail) (by omega)
        (by rw [List.length_zipWith, hwt_len, Nat.min_self]; exact hout_len)

/-- Total pure value of `Poly.lagrangeInterpolate pts`. -/
@[expose] def polyLagrangeInterpVal (pts : List Pt) : Poly :=
  if pts.isEmpty then Poly.zero pts.length
  else
    let template := polyLagrangePrepVal pts
    let rest0 := (polyLagrangeCompVal template pts 0).coefficients.drop 1
    { coefficients := lagrangeInterpLoopPure template pts 1 (pts.length - 1) rest0 }

theorem polyLagrangeInterpVal_length {pts : List Pt} (hne : 1 ≤ pts.length) :
    (polyLagrangeInterpVal pts).coefficients.length = pts.length := by
  have hisEmpty : pts.isEmpty = false := by cases pts with | nil => simp at hne | cons _ _ => rfl
  simp only [polyLagrangeInterpVal, hisEmpty, Bool.false_eq_true, ↓reduceIte]
  apply lagrangeInterpLoopPure_length _ (polyLagrangePrepVal_length pts)
  rw [List.length_drop, polyLagrangeCompVal_length, polyLagrangePrepVal_length]; omega

theorem lagrangeInterpolate_eq_ok {pts : List Pt}
    (hne : 1 ≤ pts.length) (hreq : 2 * (pts.length + 1) ≤ MAX_MALLOC_REQ) :
    Poly.lagrangeInterpolate pts = .ok (polyLagrangeInterpVal pts) := by
  have hisEmpty : pts.isEmpty = false := by cases pts with | nil => simp at hne | cons _ _ => rfl
  have hprep := lagrangeInterpolatePrepare_eq_ok hreq
  have htlen := polyLagrangePrepVal_length pts
  have hwc0_ok := lagrangeInterpolateComplete_eq_ok
    (self := polyLagrangePrepVal pts) (pts := pts) (i := 0) hne
  have hwc0_len : (polyLagrangeCompVal (polyLagrangePrepVal pts) pts 0).coefficients.length =
      pts.length + 1 := by rw [polyLagrangeCompVal_length, htlen]
  rcases hwc0_cs : (polyLagrangeCompVal (polyLagrangePrepVal pts) pts 0).coefficients with _ | ⟨w0, rest0⟩
  · rw [hwc0_cs] at hwc0_len; simp at hwc0_len
  · have hrest0_len : rest0.length = pts.length := by
      rw [hwc0_cs, List.length_cons] at hwc0_len; omega
    have hloop_ok := lagrangeInterpolateLoop_eq_ok (polyLagrangePrepVal pts) htlen hreq
      (pts.length - 1) 1 rest0 (by omega) hrest0_len
    simp only [Poly.lagrangeInterpolate, polyLagrangeInterpVal, hisEmpty, Bool.false_eq_true, ↓reduceIte]
    rw [hprep]; dsimp only [bind, Except.bind]
    rw [hwc0_ok]; dsimp only [bind, Except.bind]
    rw [hwc0_cs]; dsimp only [List.drop]
    rw [hloop_ok]; rfl

theorem decodedMessageLoop_exists_ok {dec : PolyDecoder} {pointsVecs : List (List Pt)}
    (h16 : dec.pts.length = 16) (hwf : PolyDecoderWf dec)
    (hreq : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ)
    (hpv16 : pointsVecs.length = 16)
    (hpv_eq : ∀ k, k < 16 →
      pointsVecs.getD k [] =
        (dec.pts.getD k SortedSetPt.new).vec.take (dec.necessaryPoints k) ∧
      dec.necessaryPoints k ≤ (dec.pts.getD k SortedSetPt.new).vec.length) :
    ∀ (rem idx : Nat) (polys : List (Option Poly)) (out : List (BitVec 8)),
      idx + rem = dec.ptsNeeded →
      polys.length = 16 →
      (∀ k, k < 16 → ∀ p : Poly,
        polys.getD k none = some p → p.coefficients.length = dec.necessaryPoints k) →
      ∃ (polys' : List (Option Poly)) (out' : List (BitVec 8)),
        dec.decodedMessageLoop pointsVecs idx rem polys out = .ok (polys', out') ∧
        out'.length = out.length + 2 * rem
  | 0, idx, polys, out, _, _, _ =>
    ⟨polys, out, by simp [PolyDecoder.decodedMessageLoop], by omega⟩
  | rem + 1, idx, polys, out, hsum, hpl16, hpl_inv => by
    simp only [PolyDecoder.decodedMessageLoop]
    set poly := idx % 16
    have hpoly16 : poly < 16 := Nat.mod_lt idx (by decide)
    have hpoly_pts : poly < dec.pts.length := by omega
    have hpts_get : dec.pts[poly]? = some (dec.pts[poly]'hpoly_pts) :=
      List.getElem?_eq_getElem hpoly_pts
    have hpts_getD : dec.pts.getD poly SortedSetPt.new = dec.pts[poly]'hpoly_pts := by
      rw [List.getD_eq_getElem?_getD, hpts_get]; rfl
    obtain ⟨hnec1, _, _, _, hnec_req1⟩ := nec_bounds_of_idx_lt (idx := idx) (by omega) hreq
    obtain ⟨hpv_k, hnec_vec⟩ := hpv_eq poly hpoly16
    rw [hpts_getD] at hpv_k hnec_vec
    have hwf_k : SortedSetPtWf (dec.pts[poly]'hpoly_pts) := hwf _ (List.getElem_mem hpoly_pts)
    have hvec_pos : 1 ≤ (dec.pts[poly]'hpoly_pts).vec.length := Nat.le_trans hnec1 hnec_vec
    set target : Pt := { x := GF16.new (BitVec.ofNat 16 (idx / 16)), y := GF16.ZERO }
    obtain ⟨hb, hbs_eq⟩ := hwBinarySearch_eq_spec hwf_k hvec_pos target
    set bIdx := PolyBase.hwBisectLoop (dec.pts[poly]'hpoly_pts).vec target.x.value 0 (dec.pts[poly]'hpoly_pts).vec.length
    set ptB : Pt := (dec.pts[poly]'hpoly_pts).vec[bIdx]'hb
    rw [hpts_get]; dsimp only
    by_cases hhit : ptB.x.value = target.x.value
    · simp only [hhit, ↓reduceIte] at hbs_eq
      have hvec_b : (dec.pts[poly]'hpoly_pts).vec[bIdx]? = some ptB := List.getElem?_eq_getElem hb
      rw [hbs_eq]; dsimp only; rw [hvec_b]; dsimp only [bind, Except.bind, pure, Except.pure]
      obtain ⟨pFin, oFin, hrec, hlen_rec⟩ := decodedMessageLoop_exists_ok h16 hwf hreq hpv16 hpv_eq
        rem (idx + 1) polys (out ++ u16ToBeBytes ptB.y.value) (by omega) hpl16 hpl_inv
      exact ⟨pFin, oFin, hrec, by simp [u16ToBeBytes] at hlen_rec; omega⟩
    · simp only [hhit, ↓reduceIte] at hbs_eq
      obtain ⟨e, he⟩ : ∃ e, (dec.pts[poly]'hpoly_pts).binarySearch target = .error e := by rw [hbs_eq]; split <;> exact ⟨_, rfl⟩
      have hpoly_pl : poly < polys.length := by omega
      have hpoly_opt : polys[poly]? = some (polys[poly]'hpoly_pl) := List.getElem?_eq_getElem hpoly_pl
      rw [he]; dsimp only; rw [hpoly_opt]; dsimp only
      rcases hp_cached : polys[poly]'hpoly_pl with _ | pCached
      · have hpoly_pv : poly < pointsVecs.length := by omega
        have hpv_opt : pointsVecs[poly]? = some (pointsVecs[poly]'hpoly_pv) := List.getElem?_eq_getElem hpoly_pv
        have hpv_getD : pointsVecs.getD poly [] = pointsVecs[poly]'hpoly_pv := by rw [List.getD_eq_getElem?_getD, hpv_opt]; rfl
        rw [hpv_getD] at hpv_k
        have hsl_len : (pointsVecs[poly]'hpoly_pv).length = dec.necessaryPoints poly := by rw [hpv_k, List.length_take_of_le hnec_vec]
        have hinterp_ok := lagrangeInterpolate_eq_ok (pts := pointsVecs[poly]'hpoly_pv) (by rw [hsl_len]; exact hnec1) (by rw [hsl_len]; exact hnec_req1)
        have hinterp_len := polyLagrangeInterpVal_length (pts := pointsVecs[poly]'hpoly_pv) (by rw [hsl_len]; exact hnec1)
        set interp := polyLagrangeInterpVal (pointsVecs[poly]'hpoly_pv)
        have hset_get : (polys.set poly (some interp))[poly]? = some (some interp) := List.getElem?_set_self hpoly_pl
        have heval_ok := polyComputeAt_eq_ok interp target.x
        dsimp only; rw [hpv_opt]; dsimp only [bind, Except.bind, pure, Except.pure]
        rw [hinterp_ok]; dsimp only [bind, Except.bind, pure, Except.pure]
        rw [hset_get]; dsimp only [bind, Except.bind, pure, Except.pure]
        rw [heval_ok]; dsimp only [bind, Except.bind, pure, Except.pure]
        obtain ⟨pFin, oFin, hrec, hlen_rec⟩ := decodedMessageLoop_exists_ok h16 hwf hreq hpv16 hpv_eq
          rem (idx + 1) (polys.set poly (some interp)) (out ++ u16ToBeBytes (polyComputeAtVal interp target.x).value)
          (by omega) (by simp [hpl16]) (fun k hk p hp => by
            rw [List.getD_eq_getElem?_getD] at hp
            by_cases hkp : k = poly
            · subst hkp; rw [List.getElem?_set_self hpoly_pl] at hp; injection hp with hp_eq; subst hp_eq; rw [hinterp_len, hsl_len]
            · rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD] at hp; exact hpl_inv k hk p hp)
        exact ⟨pFin, oFin, hrec, by simp [u16ToBeBytes] at hlen_rec; omega⟩
      · have hcached_get : polys[poly]? = some (some pCached) := by rw [hpoly_opt, hp_cached]
        have heval_ok := polyComputeAt_eq_ok pCached target.x
        dsimp only [bind, Except.bind, pure, Except.pure]
        rw [hcached_get]; dsimp only [bind, Except.bind, pure, Except.pure]
        rw [heval_ok]; dsimp only [bind, Except.bind, pure, Except.pure]
        obtain ⟨pFin, oFin, hrec, hlen_rec⟩ := decodedMessageLoop_exists_ok h16 hwf hreq hpv16 hpv_eq
          rem (idx + 1) polys (out ++ u16ToBeBytes (polyComputeAtVal pCached target.x).value) (by omega) hpl16 hpl_inv
        exact ⟨pFin, oFin, hrec, by simp [u16ToBeBytes] at hlen_rec; omega⟩

theorem decodedMessage_exists_ok {dec : PolyDecoder}
    (h16 : dec.pts.length = 16) (hwf : PolyDecoderWf dec) (hreq : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ) :
    ∃ optMsg : Option (List (BitVec 8)), dec.decodedMessage = .ok optMsg := by
  unfold PolyDecoder.decodedMessage
  by_cases hc : dec.isComplete
  · exact ⟨none, by simp [hc, pure, Except.pure]⟩
  · have hcol := collectPointsVecs_eq_ok dec 16 0 false [] (by omega)
    rw [h16]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; rw [hcol]; dsimp only [bind, Except.bind]
    rcases hpair : collectPointsVecsPure dec 0 16 false [] with ⟨retNone, pointsVecs⟩; dsimp only
    by_cases hrn : retNone
    · exact ⟨none, by simp [hrn, pure, Except.pure]⟩
    · have hfst : (collectPointsVecsPure dec 0 16 false []).1 = false := by simp [hpair, hrn]
      obtain ⟨hge_all, hpv_list⟩ := collectPointsVecsPure_false_spec h16 16 0 [] rfl hfst
      have hpv_eq_list : pointsVecs = expectedPointsVecs dec 0 16 := by
        have h2 := congrArg Prod.snd hpair; dsimp only at h2; rw [← h2, hpv_list, List.nil_append]
      have husz : ¬ (dec.ptsNeeded * 2 > USIZE_MAX) := by dsimp [MAX_MALLOC_REQ, USIZE_MAX] at hreq ⊢; omega
      obtain ⟨pFin, oFin, hloop, _⟩ := decodedMessageLoop_exists_ok (pointsVecs := pointsVecs) h16 hwf hreq
        (by rw [hpv_eq_list, expectedPointsVecs_length])
        (fun k hk => by rw [hpv_eq_list, expectedPointsVecs_getD dec 16 0 k hk, Nat.zero_add]; exact ⟨rfl, hge_all k (Nat.zero_le k) hk⟩)
        dec.ptsNeeded 0 (List.replicate 16 none) [] (Nat.zero_add _) (by simp)
        (fun k _ p hp => by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hp; split at hp <;> simp at hp)
      refine ⟨some oFin, ?_⟩
      simp only [hrn, Bool.false_eq_true, ↓reduceIte, husz]; rw [hloop]; dsimp only [bind, Except.bind, pure, Except.pure]

/-! ## 2. Heap & Slot Budgets, Callee-Saved SIMD Helper, & Placement -/

@[expose] def decodedMsgPhysNeed (ptsNeeded : Nat) : Nat :=
  60000000 + 1200000 * ptsNeeded

@[expose] def decodedMsgSlotsNeed (ptsNeeded : Nat) : Nat :=
  1664 + 68 * ptsNeeded

theorem mallocPhysCost_le_add (req : Nat) :
    mallocPhysCost req ≤ 1081344 + req := by
  unfold mallocPhysCost
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
  · dsimp [Arm64.Process.pageAlignUp, Arm64.Obj.pageSize]; omega

theorem mallocSlotsCost_le_32 (req : Nat) :
    mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split <;> decide

theorem polyComputeAtPhysNeed_le_add (len : Nat) :
    polyComputeAtPhysNeed len ≤ 3244032 + 2 * len := by
  rcases len with _ | _ | n
  · change mallocPhysCost 8 ≤ _; have := mallocPhysCost_le_add 8; omega
  · simp only [polyComputeAtPhysNeed, VerifiedLibraries.Mallocng.Pure.reallocPhysCost]
    have h1 := mallocPhysCost_le_add 2
    have h2 := mallocPhysCost_le_add 8
    omega
  · change mallocPhysCost (2 * (n + 2)) ≤ _
    have := mallocPhysCost_le_add (2 * (n + 2)); omega

abbrev d8To15 (r : MachineRegs) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (r.simd.v8.truncate 64, r.simd.v9.truncate 64, r.simd.v10.truncate 64, r.simd.v11.truncate 64,
   r.simd.v12.truncate 64, r.simd.v13.truncate 64, r.simd.v14.truncate 64, r.simd.v15.truncate 64)

theorem d8To15_of_cs {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    d8To15 post = d8To15 pre :=
  Prod.ext h.d8_eq (Prod.ext h.d9_eq (Prod.ext h.d10_eq (Prod.ext h.d11_eq
    (Prod.ext h.d12_eq (Prod.ext h.d13_eq (Prod.ext h.d14_eq h.d15_eq))))))

theorem cs_of_d8To15 {pre post : MachineRegs} (hd : d8To15 post = d8To15 pre)
    (hx19 : post.x19 = pre.x19 := by rfl) (hx20 : post.x20 = pre.x20 := by rfl)
    (hx21 : post.x21 = pre.x21 := by rfl) (hx22 : post.x22 = pre.x22 := by rfl)
    (hx23 : post.x23 = pre.x23 := by rfl) (hx24 : post.x24 = pre.x24 := by rfl)
    (hx25 : post.x25 = pre.x25 := by rfl) (hx26 : post.x26 = pre.x26 := by rfl)
    (hx27 : post.x27 = pre.x27 := by rfl) (hx28 : post.x28 = pre.x28 := by rfl)
    (hx29 : post.x29 = pre.x29 := by rfl) (hsp : post.sp = pre.sp := by rfl) :
    CalleeSavedPreserved pre post :=
  ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
   congrArg (·.1) hd, congrArg (·.2.1) hd, congrArg (·.2.2.1) hd, congrArg (·.2.2.2.1) hd,
   congrArg (·.2.2.2.2.1) hd, congrArg (·.2.2.2.2.2.1) hd,
   congrArg (·.2.2.2.2.2.2.1) hd, congrArg (·.2.2.2.2.2.2.2) hd⟩

@[expose] def decodedMsgCallOffsets : List Nat :=
  [0x3c, 0x48, 0x13c, 0x1c8, 0x1d8, 0x2c8, 0x2d4, 0x2f4, 0x308, 0x314, 0x330, 0x34c, 0x388,
   0x418, 0x42c, 0x520, 0x538, 0x59c, 0x638, 0x670, 0x68c, 0x6a8, 0x6c4, 0x6e0, 0x6fc, 0x718,
   0x734, 0x750, 0x76c, 0x788, 0x7a4, 0x7c0, 0x7dc, 0x7f8]

structure SpqrPolyDecodedMsgPlacement (pl : LinkPlacement) : Prop where
  interp : SpqrPolyInterpPlacement pl := by exact {}
  eval : SpqrPolyEvalPlacement pl := by exact {}
  sym_decoded_msg :
    pl.symAddr spqrPolyDecoderDecodedMsgSym = pl.atomAddr polyDecoderDecodedMsgAtom.id := by decide
  ven_decoded_msg :
    ∀ off ∈ decodedMsgCallOffsets, pl.veneerAt polyDecoderDecodedMsgAtom.id off = none := by decide

@[expose] def SpqrPolyDecodedMsgCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded polyDecoderDecodedMsgAtom pl ∗
  SpqrPolyInterpCodeCtx pl ∗
  SpqrPolyEvalCodeCtx pl

instance instSepPersistentSpqrPolyDecodedMsgCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrPolyDecodedMsgCodeCtx pl) := by
  unfold SpqrPolyDecodedMsgCodeCtx; infer_instance

/-! ## 3. Indexed Ownership Predicates (`SortedSetSliceWithPtrs`, `PtRefSliceOwn`, `OptPolySliceOwn`) -/

@[expose] def SortedSetPtWithPtr (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (s : SortedSetPt) (bufPtr : BitVec 64) : SepProp :=
  ∃ₛ cap : Nat,
    let len := s.vec.length
    ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ len ≤ cap ∧ cap < 2 ^ 63 ∧ cap * 4 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + cap * 4 ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (ptr + 8#64) dq bufPtr ∗
    ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 len) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq (ptListLeBytes s.vec) ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 4)) ((cap - len) * 4) ∗
          block bufPtr (cap * 4)
        else emp))

@[expose] def SortedSetSliceWithPtrs (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List SortedSetPt → List (BitVec 64) → SepProp
  | [], [] => emp
  | s :: ss, bp :: bps =>
    SortedSetPtWithPtr block basePtr dq s bp ∗
    SortedSetSliceWithPtrs block (basePtr + 24#64) dq ss bps
  | _, _ => ⌜False⌝

theorem sortedSetPtOwn_to_withPtr (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (s : SortedSetPt) :
    SortedSetPtOwn block ptr dq s ⊢ ∃ₛ bp : BitVec 64, SortedSetPtWithPtr block ptr dq s bp := by
  unfold SortedSetPtOwn SpqrFlatVecOwn SortedSetPtWithPtr
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bp
  have hlen : (ptListLeBytes s.vec).length / 4 = s.vec.length := by
    rw [ptListLeBytes_length]; omega
  simp only [hlen]
  apply pure_sepConj_elim_left; intro ⟨h1, _, h3, h4, h5, h6, h7, h8⟩
  refine Entails.trans ?_ (sepExists_intro _ bp)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  exact pure_sepConj_intro_left ⟨h1, h3, h4, h5, h6, h7, h8⟩ Entails.rfl

theorem sortedSetPtWithPtr_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (s : SortedSetPt) (bp : BitVec 64) :
    SortedSetPtWithPtr block ptr dq s bp ⊢ SortedSetPtOwn block ptr dq s := by
  unfold SortedSetPtWithPtr SortedSetPtOwn SpqrFlatVecOwn
  apply sepExists_elim; intro cap
  have hlen : (ptListLeBytes s.vec).length / 4 = s.vec.length := by
    rw [ptListLeBytes_length]; omega
  simp only [hlen]
  apply pure_sepConj_elim_left; intro ⟨h1, h3, h4, h5, h6, h7, h8⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bp)
  exact pure_sepConj_intro_left ⟨h1, ptListLeBytes_length s.vec, h3, h4, h5, h6, h7, h8⟩ Entails.rfl

theorem sortedSetSliceOwn_to_withPtrs (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (ss : List SortedSetPt) (basePtr : BitVec 64),
      SortedSetSliceOwn block basePtr dq ss ⊢
        ∃ₛ bps : List (BitVec 64),
          ⌜bps.length = ss.length⌝ ∗ SortedSetSliceWithPtrs block basePtr dq ss bps
  | [], _ => by
    simp only [SortedSetSliceOwn]
    refine Entails.trans ?_
      (sepExists_intro (fun bps : List (BitVec 64) =>
        ⌜bps.length = ([] : List SortedSetPt).length⌝ ∗
        SortedSetSliceWithPtrs block _ dq [] bps) [])
    exact pure_sepConj_intro_left rfl Entails.rfl
  | s :: ss, basePtr => by
    simp only [SortedSetSliceOwn]
    refine Entails.trans
      (sepConj_mono (sortedSetPtOwn_to_withPtr block basePtr dq s)
        (sortedSetSliceOwn_to_withPtrs block dq ss (basePtr + 24#64))) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro bp
    rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro bps
    rw [sepConj_comm]
    refine Entails.trans ?_
      (sepExists_intro (fun xs : List (BitVec 64) =>
        ⌜xs.length = (s :: ss).length⌝ ∗
        SortedSetSliceWithPtrs block basePtr dq (s :: ss) xs) (bp :: bps))
    rw [← sepConj_assoc, sepConj_comm (SortedSetPtWithPtr _ _ _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro hlen
    exact pure_sepConj_intro_left (by simp [hlen]) Entails.rfl

theorem sortedSetSliceWithPtrs_to_own (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (ss : List SortedSetPt) (bps : List (BitVec 64)) (basePtr : BitVec 64),
      bps.length = ss.length →
      SortedSetSliceWithPtrs block basePtr dq ss bps ⊢ SortedSetSliceOwn block basePtr dq ss
  | [], [], _ => fun _ => Entails.rfl
  | _ :: _, [], _ => fun h => by simp at h
  | [], _ :: _, _ => fun h => by simp at h
  | s :: ss, bp :: bps, basePtr => fun hlen => by
    simp only [SortedSetSliceWithPtrs, SortedSetSliceOwn]
    exact sepConj_mono (sortedSetPtWithPtr_to_own block basePtr dq s bp)
      (sortedSetSliceWithPtrs_to_own block dq ss bps (basePtr + 24#64) (by simp at hlen; exact hlen))

theorem sortedSetSliceWithPtrs_focus (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (ss : List SortedSetPt) (bps : List (BitVec 64)) (basePtr : BitVec 64) (idx : Nat),
      bps.length = ss.length → idx < ss.length → basePtr.toNat + ss.length * 24 ≤ 2 ^ 64 →
      SortedSetSliceWithPtrs block basePtr dq ss bps =
        (SortedSetSliceWithPtrs block basePtr dq (ss.take idx) (bps.take idx) ∗
          SortedSetPtWithPtr block (basePtr + BitVec.ofNat 64 (idx * 24)) dq
            (ss.getD idx SortedSetPt.new) (bps.getD idx 0#64) ∗
          SortedSetSliceWithPtrs block (basePtr + BitVec.ofNat 64 ((idx + 1) * 24)) dq
            (ss.drop (idx + 1)) (bps.drop (idx + 1)))
  | [], _, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | _ :: _, _ :: _, _, 0, _, _, _ => by simp [SortedSetSliceWithPtrs, emp_sepConj]
  | s :: ss, bp :: bps, basePtr, idx + 1, hlen, hlt, hbnd => by
    have hlt' : idx < ss.length := by simp at hlt; exact hlt
    have hbnd' : (basePtr + 24#64).toNat + ss.length * 24 ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hbnd
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    simp only [SortedSetSliceWithPtrs, List.take_succ_cons, List.drop_succ_cons, List.getD_cons_succ]
    rw [sortedSetSliceWithPtrs_focus block dq ss bps (basePtr + 24#64) idx
      (by simp at hlen; exact hlen) hlt' hbnd']
    have ha1 : (basePtr + 24#64) + BitVec.ofNat 64 (idx * 24) = basePtr + BitVec.ofNat 64 ((idx + 1) * 24) := by
      rw [BitVec.add_assoc]; congr 1; rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    have ha2 : (basePtr + 24#64) + BitVec.ofNat 64 ((idx + 1) * 24) = basePtr + BitVec.ofNat 64 ((idx + 2) * 24) := by
      rw [BitVec.add_assoc]; congr 1; rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [ha1, ha2, ← sepConj_assoc]

@[expose] def PtRefSliceOwn (basePtr : BitVec 64) : List (BitVec 64 × Nat) → SepProp
  | [] => emp
  | (p, n) :: rest =>
    ptsToU64 basePtr .full p ∗ ptsToU64 (basePtr + 8#64) .full (BitVec.ofNat 64 n) ∗ PtRefSliceOwn (basePtr + 16#64) rest

theorem ptRefSliceOwn_append :
    ∀ (xs ys : List (BitVec 64 × Nat)) (basePtr : BitVec 64),
      basePtr.toNat + (xs.length + ys.length) * 16 ≤ 2 ^ 64 →
      PtRefSliceOwn basePtr (xs ++ ys) =
        (PtRefSliceOwn basePtr xs ∗ PtRefSliceOwn (basePtr + BitVec.ofNat 64 (xs.length * 16)) ys)
  | [], _, _, _ => by simp [PtRefSliceOwn, emp_sepConj]
  | (p, n) :: xs, ys, basePtr, hbnd => by
    by_cases hempty : xs.length + ys.length = 0
    · have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx hy; simp [PtRefSliceOwn, sepConj_emp]
    · have hbnd' : (basePtr + 16#64).toNat + (xs.length + ys.length) * 16 ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbnd
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [List.cons_append, PtRefSliceOwn, List.length_cons]
      rw [ptRefSliceOwn_append xs ys (basePtr + 16#64) hbnd']
      have ha : (basePtr + 16#64) + BitVec.ofNat 64 (xs.length * 16) = basePtr + BitVec.ofNat 64 ((xs.length + 1) * 16) := by
        rw [BitVec.add_assoc]; congr 1; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1; omega
      rw [ha]; sep_perm

theorem ptRefSliceOwn_focus (xs : List (BitVec 64 × Nat)) (basePtr : BitVec 64) (idx : Nat)
    (hlt : idx < xs.length) (hbnd : basePtr.toNat + xs.length * 16 ≤ 2 ^ 64) :
    PtRefSliceOwn basePtr xs =
      (PtRefSliceOwn basePtr (xs.take idx) ∗
        ptsToU64 (basePtr + BitVec.ofNat 64 (idx * 16)) .full (xs.getD idx (0#64, 0)).1 ∗
        ptsToU64 (basePtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 (xs.getD idx (0#64, 0)).2) ∗
        PtRefSliceOwn (basePtr + BitVec.ofNat 64 ((idx + 1) * 16)) (xs.drop (idx + 1))) := by
  have hgd : xs.getD idx (0#64, 0) = xs[idx]'hlt := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  rw [hgd]; conv => lhs; rw [← List.take_append_drop idx xs, List.drop_eq_getElem_cons hlt]
  have hlt_len : (xs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt)
  rw [ptRefSliceOwn_append (xs.take idx) (xs[idx] :: xs.drop (idx + 1)) basePtr (by simp [hlt_len, List.length_drop]; omega), hlt_len]
  rcases xs[idx]'hlt with ⟨p, n⟩; simp only [PtRefSliceOwn]
  have ha : (basePtr + BitVec.ofNat 64 (idx * 16)) + 16#64 = basePtr + BitVec.ofNat 64 ((idx + 1) * 16) := by
    rw [BitVec.add_assoc]; congr 1; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [ha, ← sepConj_assoc, ← sepConj_assoc]

@[expose] def OptPolyOwn (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64) : Option Poly → SepProp
  | none => ⌜slotPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 slotPtr .full vecNoneNicheWord ∗ ptsToUninit (slotPtr + 8#64) 16
  | some p => PolyOwn block slotPtr .full p

@[expose] def OptPolySliceOwn (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) : List (Option Poly) → SepProp
  | [] => emp
  | opt :: rest => OptPolyOwn block basePtr opt ∗ OptPolySliceOwn block (basePtr + 24#64) rest

theorem optPolySliceOwn_focus (block : BitVec 64 → Nat → SepProp) :
    ∀ (opts : List (Option Poly)) (basePtr : BitVec 64) (idx : Nat),
      idx < opts.length → basePtr.toNat + opts.length * 24 ≤ 2 ^ 64 →
      OptPolySliceOwn block basePtr opts =
        (OptPolySliceOwn block basePtr (opts.take idx) ∗
          OptPolyOwn block (basePtr + BitVec.ofNat 64 (idx * 24)) (opts.getD idx none) ∗
          OptPolySliceOwn block (basePtr + BitVec.ofNat 64 ((idx + 1) * 24)) (opts.drop (idx + 1)))
  | [], _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => by simp [OptPolySliceOwn, emp_sepConj]
  | opt :: opts, basePtr, idx + 1, hlt, hbnd => by
    have hlt' : idx < opts.length := by simp at hlt; exact hlt
    have hbnd' : (basePtr + 24#64).toNat + opts.length * 24 ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hbnd
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [OptPolySliceOwn, List.take_succ_cons, List.drop_succ_cons, List.getD_cons_succ]
    rw [optPolySliceOwn_focus block opts (basePtr + 24#64) idx hlt' hbnd']
    have ha1 : (basePtr + 24#64) + BitVec.ofNat 64 (idx * 24) = basePtr + BitVec.ofNat 64 ((idx + 1) * 24) := by
      rw [BitVec.add_assoc]; congr 1; rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    have ha2 : (basePtr + 24#64) + BitVec.ofNat 64 ((idx + 1) * 24) = basePtr + BitVec.ofNat 64 ((idx + 2) * 24) := by
      rw [BitVec.add_assoc]; congr 1; rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [ha1, ha2, ← sepConj_assoc]

theorem optPolySliceOwn_unfocus_set (block : BitVec 64 → Nat → SepProp)
    (opts : List (Option Poly)) (basePtr : BitVec 64) (idx : Nat) (val : Option Poly)
    (hlt : idx < opts.length) (hbnd : basePtr.toNat + opts.length * 24 ≤ 2 ^ 64) :
    (OptPolySliceOwn block basePtr (opts.take idx) ∗
      OptPolyOwn block (basePtr + BitVec.ofNat 64 (idx * 24)) val ∗
      OptPolySliceOwn block (basePtr + BitVec.ofNat 64 ((idx + 1) * 24)) (opts.drop (idx + 1))) =
    OptPolySliceOwn block basePtr (opts.set idx val) := by
  have hgd : (opts.set idx val).getD idx none = val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt]; rfl
  rw [optPolySliceOwn_focus block (opts.set idx val) basePtr idx
      (by rw [List.length_set]; exact hlt) (by rw [List.length_set]; exact hbnd),
    List.take_set_of_le (Nat.le_refl idx), hgd, List.drop_set_of_lt (by omega)]

@[expose] def OptPolySlotReady (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64) : SepProp :=
  ∃ₛ w0 : BitVec 64, ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ((cap = 0 ∧ BitVec.slt w0 1#64 = true) ∨
       (1 ≤ cap ∧ cap * 2 < 2 ^ 63 ∧ w0 = BitVec.ofNat 64 cap ∧
        BitVec.slt w0 1#64 = false ∧ bufPtr ≠ 0#64))⌝ ∗
    ptsToU64 slotPtr .full w0 ∗
    (if cap = 0 then
       ptsToUninit (slotPtr + 8#64) 16
     else
       ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
       ptsToUninit (slotPtr + 16#64) 8 ∗
       ptsToUninit bufPtr (cap * 2) ∗
       block bufPtr (cap * 2))

@[expose] def OptPolySliceReady (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => OptPolySlotReady block basePtr ∗ OptPolySliceReady block (basePtr + 24#64) n

/-- Allocator-parametric external dependency bundle for `PolyDecoder::decoded_message`. -/
structure SpqrDecodedMsgDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  A : AllocIface onExit pl ctx
  shim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  memset_ok : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)

/-- Wraps legacy `SpqrPolyExtDeps` into `SpqrDecodedMsgDeps`. -/
@[expose] def SpqrDecodedMsgDeps.ofPolyExtDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {allocSN deallocSN reallocSN : Nat}
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN) :
    SpqrDecodedMsgDeps onExit pl ctx where
  A := hdeps.toAllocIface
  shim_ok := hdeps.shim_ok
  memset_ok := hdeps.memset_ok
  memcpy_ok := hdeps.memcpy_ok

theorem optPolyOwn_to_ready_gen (block : BitVec 64 → Nat → SepProp)
    (slotPtr : BitVec 64) (opt : Option Poly) :
    OptPolyOwn block slotPtr opt ⊢ |==> OptPolySlotReady block slotPtr := by
  cases opt with
  | none =>
    unfold OptPolyOwn OptPolySlotReady; apply pure_sepConj_elim_left; intro h24
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 1#64)
    refine pure_sepConj_intro_left ⟨h24, Or.inl ⟨rfl, by decide⟩⟩ ?_
    simp only [↓reduceIte]; exact Entails.rfl
  | some p =>
    unfold OptPolyOwn PolyOwn SpqrFlatVecOwn OptPolySlotReady
    apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
    apply pure_sepConj_elim_left; rintro ⟨h24, helem, hle, hcap63, hreq63, hne, _, _⟩
    by_cases hcap0 : cap = 0
    · subst hcap0; simp only [↓reduceIte, sepConj_emp]
      have hu1 : ptsToU64 (slotPtr + 8#64) .full bufPtr ⊢ |==> ptsToUninit (slotPtr + 8#64) 8 :=
        ptsTo_uninit_of_full (slotPtr + 8#64) (leBytes64 bufPtr)
      have hu2 : ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2)) ⊢
          |==> ptsToUninit (slotPtr + 16#64) 8 := ptsTo_uninit_of_full (slotPtr + 16#64) _
      have h12 : (ptsToU64 slotPtr .full 0#64 ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2))) ⊢
          |==> (ptsToU64 slotPtr .full 0#64 ∗ ptsToUninit (slotPtr + 8#64) 16) := by
        refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono hu1 hu2) (bupd_sepConj _ _)))
          (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
        have ha : slotPtr + 16#64 = (slotPtr + 8#64) + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
        rw [ha, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]; exact Entails.rfl
      refine Entails.trans h12 (bupd_mono ?_)
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine pure_sepConj_intro_left ⟨h24, Or.inl ⟨rfl, by decide⟩⟩ ?_
      simp only [↓reduceIte]; exact Entails.rfl
    · simp only [hcap0, ↓reduceIte]
      have hslt_false : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by
        rw [BitVec.slt_eq_decide]; apply decide_eq_false; unfold BitVec.toInt
        have hm : cap % 18446744073709551616 = cap := Nat.mod_eq_of_lt (by omega)
        have h2c : 2 * cap < 18446744073709551616 := by omega
        simp only [BitVec.toNat_ofNat, hm, h2c, show (1#64).toNat = 1 from rfl, ↓reduceIte]; omega
      have hrec := reclaim_flatVec_buf_gen (bufPtr := bufPtr) block helem hle hreq63
      have hu2 : ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2)) ⊢
          |==> ptsToUninit (slotPtr + 16#64) 8 := ptsTo_uninit_of_full (slotPtr + 16#64) _
      have hbupd : (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
            ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2)) ∗
            (ptsTo bufPtr .full (gf16ListLeBytes p.coefficients) ∗
              (ptsToUninit (bufPtr + BitVec.ofNat 64 ((gf16ListLeBytes p.coefficients).length / 2 * 2))
                ((cap - (gf16ListLeBytes p.coefficients).length / 2) * 2) ∗ block bufPtr (cap * 2)))) ⊢
          |==> (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ (ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
            ptsToUninit (slotPtr + 16#64) 8 ∗ ptsToUninit bufPtr (cap * 2) ∗ block bufPtr (cap * 2))) := by
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.trans (sepConj_mono hu2 hrec) (bupd_sepConj _ _))))
          (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)))
        sep_perm
      refine Entails.trans hbupd (bupd_mono ?_)
      refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      refine pure_sepConj_intro_left ⟨h24, Or.inr ⟨by omega, hreq63, rfl, hslt_false, hne⟩⟩ ?_
      simp only [hcap0, ↓reduceIte]; exact Entails.rfl

theorem optPolyOwn_to_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slotPtr : BitVec 64) (opt : Option Poly) :
    OptPolyOwn m.Block slotPtr opt ⊢ |==> OptPolySlotReady m.Block slotPtr :=
  optPolyOwn_to_ready_gen m.Block slotPtr opt

theorem optPolySliceOwn_to_ready_gen (block : BitVec 64 → Nat → SepProp) :
    ∀ (opts : List (Option Poly)) (basePtr : BitVec 64),
      OptPolySliceOwn block basePtr opts ⊢ |==> OptPolySliceReady block basePtr opts.length
  | [], _ => bupd_intro _
  | opt :: rest, basePtr =>
    Entails.trans (sepConj_mono (optPolyOwn_to_ready_gen block basePtr opt)
      (optPolySliceOwn_to_ready_gen block rest (basePtr + 24#64))) (bupd_sepConj _ _)

theorem optPolySliceOwn_to_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    ∀ (opts : List (Option Poly)) (basePtr : BitVec 64),
      OptPolySliceOwn m.Block basePtr opts ⊢ |==> OptPolySliceReady m.Block basePtr opts.length :=
  optPolySliceOwn_to_ready_gen m.Block

theorem countNone_set_some :
    ∀ (opts : List (Option Poly)) (idx : Nat) (p : Poly) (hidx : idx < opts.length),
      opts[idx]'hidx = none → 1 ≤ (opts.filter Option.isNone).length ∧
        ((opts.set idx (some p)).filter Option.isNone).length = (opts.filter Option.isNone).length - 1
  | [], _, _, hidx, _ => absurd hidx (Nat.not_lt_zero _)
  | _ :: rest, 0, _, _, h0 => by dsimp at h0; subst h0; simp
  | o :: rest, idx + 1, p, hidx, hget => by
    obtain ⟨_, heq⟩ := countNone_set_some rest idx p (by simp at hidx; exact hidx) (by simpa using hget)
    cases o <;> simp [heq] <;> omega

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase
