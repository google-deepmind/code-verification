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
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgSimd -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Outer Basis-Polynomial Loop (`PolyDecodedMsgAccum`)

Proves the outer basis-polynomial loop (`0x404 .. 0x4ac -> 0x500`) matching `lagrangeInterpLoopPure`
inside `<PolyDecoder as Decoder>::decoded_message` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono_left bupd_frame_r ptsTo_uninit_of_full)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom polyLagrangeCompAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (bupd_rest)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (polyLagrangePrepVal)
open LibsignalBinary.Proofs.Spqr.PolyInterp (polyLagrangeCompVal polyLagrangeCompVal_length)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (d8To15 d8To15_of_cs
  lagrangeInterpLoopPure SpqrPolyDecodedMsgPlacement)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (bv_add_ofNat_add reaches_frame_regs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgSimd (loopSaved
  ptsTo_gf16_head_tail interp_accum_simd_from_450 interp_accum_scalar_from_47c)

@[expose] def compStepAbiSpec (workPtr ptsPtr : BitVec 64) (dqDec : Dfrac)
    (pts : List Pt) (idx compSN : Nat) (storageInv : SepProp) : AbiSpec where
  stackNeed := compSN
  pre := fun rb =>
    ⌜rb.x0 = workPtr ∧ rb.x1 = BitVec.ofNat 64 (pts.length + 1) ∧ rb.x2 = ptsPtr ∧
      rb.x3 = BitVec.ofNat 64 pts.length ∧ rb.x4 = BitVec.ofNat 64 idx⌝ ∗
    ptsTo workPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
    ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv
  post := fun _ _ =>
    ptsTo workPtr .full
      (gf16ListLeBytes (polyLagrangeCompVal (polyLagrangePrepVal pts) pts idx).coefficients) ∗
    ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv

@[local simp] theorem compStepAbiSpec_frameX16 (wP pP : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (idx cSN : Nat) (sI : SepProp) :
    (compStepAbiSpec wP pP dq pts idx cSN sI).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] theorem compStepAbiSpec_frameX30 (wP pP : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (idx cSN : Nat) (sI : SepProp) :
    (compStepAbiSpec wP pP dq pts idx cSN sI).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def AccumStackSlots (rb0 : MachineRegs) (ptsPtr tmplPtr : BitVec 64)
    (n nVec : Nat) (ovf : Bool) : SepProp :=
  let spF := rb0.sp - 720#64
  ptsToU64 (spF + 0x10#64) .full (- BitVec.ofNat 64 nVec) ∗
  ptsToU64 (spF + 0x18#64) .full (BitVec.ofNat 64 nVec) ∗
  ptsToU32 (spF + 0x24#64) .full (if ovf then 1#32 else 0#32) ∗
  ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 n) ∗
  ptsTo (spF + 0x30#64) .full (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ∗
  ptsTo (spF + 0x48#64) .full (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (n + 1))))

set_option maxHeartbeats 350000 in
/-- Single iteration (`0x404 .. 0x4a4`) of the outer basis-polynomial loop. -/
private theorem interp_outer_iter_from_404 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (outPolyPtr tmplPtr workPtr ptsPtr : BitVec 64)
    (dqDec : Dfrac) (pts : List Pt) (i nVec : Nat) (ovf : Bool)
    (outCoeffs : List GF16) (prevWorkBs : List (BitVec 8)) (rb_cur : MachineRegs)
    (stackRem compSN : Nat) (storageInv rest : SepProp)
    (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hmemcpy_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hcomp_i : AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
      (compStepAbiSpec workPtr ptsPtr dqDec pts i compSN storageInv))
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_comp : compSN ≤ stackRem)
    (hn2 : 2 ≤ pts.length) (hn62 : 2 * (pts.length + 1) < 2 ^ 63)
    (hwork_bnd : workPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64)
    (htmpl_bnd : tmplPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64)
    (hnvec : 17 ≤ pts.length → ∃ kVec, 1 ≤ kVec ∧ nVec = 16 * kVec ∧ nVec < pts.length)
    (_hi_lt : i < pts.length) (hout_len : outCoeffs.length = pts.length)
    (hprev_len : prevWorkBs.length = 2 * (pts.length + 1))
    (hx19 : rb_cur.x19 = workPtr + 2#64)
    (hx21 : rb_cur.x21 = BitVec.ofNat 64 pts.length)
    (hx23 : rb_cur.x23 = BitVec.ofNat 64 pts.length)
    (hx24 : rb_cur.x24 = BitVec.ofNat 64 pts.length)
    (hx26 : rb_cur.x26 = workPtr) (hx27 : rb_cur.x27 = outPolyPtr)
    (hx28 : rb_cur.x28 = BitVec.ofNat 64 i)
    (hx29 : rb_cur.x29 = rb0.sp - 96#64) (hsp : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : loopSaved rb_cur = loopSaved rb0)
    (hcont : ∀ (nextWorkBs : List (BitVec 8)) (rb_a4 : MachineRegs),
      nextWorkBs.length = 2 * (pts.length + 1) →
      rb_a4.x19 = workPtr + 2#64 →
      rb_a4.x21 = BitVec.ofNat 64 pts.length →
      rb_a4.x23 = BitVec.ofNat 64 pts.length →
      rb_a4.x24 = BitVec.ofNat 64 pts.length →
      rb_a4.x26 = workPtr → rb_a4.x27 = outPolyPtr →
      rb_a4.x28 = BitVec.ofNat 64 (i + 1) →
      rb_a4.x29 = rb0.sp - 96#64 → rb_a4.sp = rb0.sp - 720#64 →
      loopSaved rb_a4 = loopSaved rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x4a4)
        (ctx ∗ regsOwn rb_a4 ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗
            AccumStackSlots rb0 ptsPtr tmplPtr pts.length nVec ovf ∗
            ptsTo outPolyPtr .full (gf16ListLeBytes
              (List.zipWith GF16.add outCoeffs
                (((polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients).drop 1))) ∗
            ptsTo workPtr .full nextWorkBs ∗
            ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
            ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest))
        postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x404)
      (ctx ∗ regsOwn rb_cur ∗
        (StackBelow (rb0.sp - 720#64) stackRem ∗
          AccumStackSlots rb0 ptsPtr tmplPtr pts.length nVec ovf ∗
          ptsTo outPolyPtr .full (gf16ListLeBytes outCoeffs) ∗
          ptsTo workPtr .full prevWorkBs ∗
          ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
          ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest))
      postGoal := by
  let n := pts.length
  let tmpl := polyLagrangePrepVal pts
  let tmplBs := gf16ListLeBytes tmpl.coefficients
  have htmpl_len : tmplBs.length = 2 * (n + 1) := by
    dsimp [tmplBs, tmpl]; rw [gf16ListLeBytes_length, PolyInterpPrep.polyLagrangePrepVal_length]; omega
  have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
  have _hven418 : pl.veneerAt polyDecoderDecodedMsgAtom.id 0x418 = none :=
    hpl.ven_decoded_msg 0x418 (by decide)
  have _hven42c : pl.veneerAt polyDecoderDecodedMsgAtom.id 0x42c = none :=
    hpl.ven_decoded_msg 0x42c (by decide)
  have hwork_uninit : ptsTo workPtr .full prevWorkBs ⊢ |==> ptsToUninit workPtr (2 * (n + 1)) := by
    simpa [hprev_len] using ptsTo_uninit_of_full workPtr prevWorkBs
  refine bupd_rest
    (StackBelow (rb0.sp - 720#64) stackRem ∗
      AccumStackSlots rb0 ptsPtr tmplPtr n nVec ovf ∗
      ptsTo outPolyPtr .full (gf16ListLeBytes outCoeffs) ∗
      ptsToUninit workPtr (2 * (n + 1)) ∗
      ptsTo tmplPtr .full tmplBs ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest)
    (by
      refine Entails.trans
        (by sep_perm : _ ⊢ ptsTo workPtr .full prevWorkBs ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗ AccumStackSlots rb0 ptsPtr tmplPtr n nVec ovf ∗
            ptsTo outPolyPtr .full (gf16ListLeBytes outCoeffs) ∗ ptsTo tmplPtr .full tmplBs ∗
            ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest))
        (Entails.trans (sepConj_mono_left _ hwork_uninit)
          (Entails.trans (bupd_frame_r _ _) (Carbon.bupd_mono ?_)))
      sep_perm) ?_
  have hx20_0 : rb_cur.x20 = rb0.x20 := congrArg Prod.fst hd8
  have hx22_0 : rb_cur.x22 = rb0.x22 := congrArg (Prod.fst ∘ Prod.snd) hd8
  have hd8_0 : d8To15 rb_cur = d8To15 rb0 := congrArg (Prod.snd ∘ Prod.snd) hd8
  have hrb_eq : rb_cur = { rb_cur with
      x19 := workPtr + 2#64, x21 := BitVec.ofNat 64 n, x23 := BitVec.ofNat 64 n,
      x24 := BitVec.ofNat 64 n, x26 := workPtr, x27 := outPolyPtr, x28 := BitVec.ofNat 64 i,
      x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    clear hd8 hx20_0 hx22_0 hd8_0 hcont; dsimp only [n] at hx21 hx23 hx24 ⊢
    cases rb_cur; dsimp only at hx19 hx21 hx23 hx24 hx26 hx27 hx28 hx29 hsp
    subst hx19 hx21 hx23 hx24 hx26 hx27 hx28 hx29 hsp; rfl
  rw [hrb_eq]; clear hrb_eq
  dsimp only [AccumStackSlots]
  sym_steps to 0x418
  have hreq_tmpl : (BitVec.ofNat 64 (2 * (n + 1))).toNat = tmplBs.length := by
    rw [htmpl_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmcpy := hmemcpy_ok .full tmplBs
  sym_call hmcpy
  have hcs1 := ‹CalleeSavedPreserved _ _›
  have hd1 := (d8To15_of_cs hcs1).trans hd8_0
  sym_steps to 0x42c
  sym_call hcomp_i
  have hcs2 := ‹CalleeSavedPreserved _ _›
  have hd2 := congr (congrArg Prod.mk hx20_0) (congr (congrArg Prod.mk hx22_0) ((d8To15_of_cs hcs2).trans hd1))
  let compCoeffs := (polyLagrangeCompVal tmpl pts i).coefficients
  have hcomp_len : compCoeffs.length = n + 1 := by
    dsimp [compCoeffs, tmpl]
    rw [polyLagrangeCompVal_length, PolyInterpPrep.polyLagrangePrepVal_length]
  rcases hcomp_cons : compCoeffs with _ | ⟨w0, workTail⟩
  · simp [hcomp_cons] at hcomp_len
  have hwt_len : workTail.length = n := by simp [hcomp_cons] at hcomp_len; omega
  have hdrop1_eq : ((polyLagrangeCompVal tmpl pts i).coefficients).drop 1 = workTail := by
    rw [show (polyLagrangeCompVal tmpl pts i).coefficients = w0 :: workTail from hcomp_cons]; rfl
  have hsplit_work := ptsTo_gf16_head_tail workPtr w0 workTail (by omega)
  have h28_next : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [← BitVec.ofNat_add]
  have hfinish_478 : ∀ (j0 : Nat) (rb_sc : MachineRegs),
      j0 < n →
      rb_sc.x8 = BitVec.ofNat 64 j0 → rb_sc.x19 = workPtr + 2#64 →
      rb_sc.x21 = BitVec.ofNat 64 n → rb_sc.x23 = BitVec.ofNat 64 n →
      rb_sc.x24 = BitVec.ofNat 64 n → rb_sc.x26 = workPtr →
      rb_sc.x27 = outPolyPtr → rb_sc.x28 = BitVec.ofNat 64 i →
      rb_sc.x29 = rb0.sp - 96#64 → rb_sc.sp = rb0.sp - 720#64 →
      loopSaved rb_sc = loopSaved rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x478)
        (ctx ∗ regsOwn rb_sc ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗
            AccumStackSlots rb0 ptsPtr tmplPtr n nVec ovf ∗
            ptsTo outPolyPtr .full (gf16ListLeBytes
              (List.zipWith GF16.add (outCoeffs.take j0) (workTail.take j0) ++ outCoeffs.drop j0)) ∗
            ptsToU16 workPtr .full w0.value ∗
            ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workTail) ∗
            ptsTo tmplPtr .full tmplBs ∗ ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest))
        postGoal := by
    intro j0 rb_sc hj0 hx8_sc h19_sc h21_sc h23_sc h24_sc h26_sc h27_sc h28_sc h29_sc hsp_sc hd8_sc
    have hrb_sc : rb_sc = { rb_sc with x28 := BitVec.ofNat 64 i } := by
      cases rb_sc; simp at h28_sc; subst h28_sc; rfl
    let scRest : SepProp :=
      StackBelow (rb0.sp - 720#64) stackRem ∗ AccumStackSlots rb0 ptsPtr tmplPtr n nVec ovf ∗
      ptsToU16 workPtr .full w0.value ∗ ptsTo tmplPtr .full tmplBs ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest
    rw [hrb_sc]; sym_steps to 0x47c
    refine reaches_frame_regs (by dsimp only [scRest]; sep_perm)
      (interp_accum_scalar_from_47c rb0 outPolyPtr workPtr outCoeffs workTail scRest postGoal
        hcode (by omega) (by omega) (n - 1 - j0) j0 _ (by omega) hx8_sc h19_sc
        (by simpa [hout_len] using h23_sc) (by simpa [hout_len] using h24_sc) h27_sc hd8_sc
        (fun rb_a4 h19_a4 h21_a4 h23_a4 h24_a4 h26_a4 h27_a4 h28_a4 h29_a4 hsp_a4 hd8_a4 => by
          refine reaches_frame_regs ?_
            (hcont (gf16ListLeBytes (w0 :: workTail)) rb_a4
              (by rw [gf16ListLeBytes_length, List.length_cons, hwt_len]; omega)
              h19_a4 (h21_a4.trans h21_sc) (by simpa [hout_len] using h23_a4)
              (by simpa [hout_len] using h24_a4) (h26_a4.trans h26_sc) h27_a4
              (h28_a4.trans h28_next) (h29_a4.trans h29_sc) (hsp_a4.trans hsp_sc) hd8_a4)
          dsimp only [scRest]; rw [hdrop1_eq, hsplit_work]; sep_perm))
  rw [show (polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients =
    w0 :: workTail from hcomp_cons]
  sep_rw [hsplit_work]
  by_cases hlt17 : n < 17
  · have hcset1 : decide (17#64 ≤ BitVec.ofNat 64 n) = false := by
      rw [decide_eq_false_iff_not]; simp only [BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega
    rw [hcset1]
    cases ovf <;>
      (sym_steps to 0x478
       refine reaches_frame_regs ?_
         (hfinish_478 0 _ (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd2)
       dsimp only [AccumStackSlots]
       simp only [List.take_zero, List.drop_zero, List.zipWith_nil_left, List.nil_append]
       sep_perm)
  · have hge17 : 17 ≤ n := by omega
    have hcset0 : decide (17#64 ≤ BitVec.ofNat 64 n) = true := by
      rw [decide_eq_true_eq]; simp only [BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; exact hge17
    rw [hcset0]
    cases ovf with
    | true =>
      sym_steps to 0x478
      refine reaches_frame_regs ?_
        (hfinish_478 0 _ (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd2)
      dsimp only [AccumStackSlots]; simp only [List.take_zero, List.drop_zero, List.zipWith_nil_left, List.nil_append]
      sep_perm
    | false =>
      obtain ⟨kVec, hk1, hnvec_eq, hnvec_lt⟩ := hnvec hge17
      subst hnvec_eq
      sym_steps to 0x450
      have ha8_0 : outPolyPtr + 0x10#64 = (outPolyPtr + BitVec.ofNat 64 (2 * (16 * 0))) + 0x10#64 := by simp
      have ha10_0 : workPtr + 0x12#64 = ((workPtr + 2#64) + BitVec.ofNat 64 (2 * (16 * 0))) + 0x10#64 := by
        change workPtr + 0x12#64 = ((workPtr + 2#64) + 0#64) + 0x10#64
        rw [BitVec.add_zero, BitVec.add_assoc]; rfl
      let spF := rb0.sp - 720#64
      let simdRest : SepProp :=
        StackBelow spF stackRem ∗
        ptsToU64 (spF + 0x10#64) .full (- BitVec.ofNat 64 (16 * kVec)) ∗
        ptsToU32 (spF + 0x24#64) .full 0#32 ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (spF + 0x30#64) .full (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ∗
        ptsTo (spF + 0x48#64) .full (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (n + 1)))) ∗
        ptsToU16 workPtr .full w0.value ∗ ptsTo tmplPtr .full tmplBs ∗
        ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest
      refine reaches_frame_regs (by simp only [simdRest, spF, ptsToU64, ptsToU32, Bool.false_eq_true, ↓reduceIte]; sep_cancel; exact Entails.rfl)
        (interp_accum_simd_from_450 rb0 outPolyPtr workPtr outCoeffs workTail kVec simdRest postGoal
          hcode hsp0_align hsp0_bnd (by omega) (by omega) (by rw [hout_len]; exact hnvec_lt)
          kVec 0 _ hk1 (Nat.zero_add kVec) ha8_0 rfl ha10_0 rfl hd2
          (fun rb_78 hx8_78 h19_78 h21_78 h23_78 h24_78 h26_78 h27_78 h28_78 h29_78 hsp_78 hd8_78 => by
            refine reaches_frame_regs ?_
              (hfinish_478 (16 * kVec) rb_78 hnvec_lt hx8_78 h19_78 h21_78 h23_78 h24_78
                h26_78 h27_78 h28_78 h29_78 hsp_78 hd8_78)
            dsimp only [AccumStackSlots, simdRest, spF, ptsToU64, ptsToU32]; sep_perm))

/-- Outer `1 .. n - 1` loop (`0x404 .. 0x4ac -> 0x500`) matching `lagrangeInterpLoopPure`. -/
theorem interp_outer_loop_from_404 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (outPolyPtr tmplPtr workPtr ptsPtr : BitVec 64)
    (dqDec : Dfrac) (pts : List Pt) (nVec : Nat) (ovf : Bool)
    (stackRem compSN : Nat) (storageInv rest : SepProp)
    (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hmemcpy_ok : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hcomp_ok : ∀ idx, idx < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts idx compSN storageInv))
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_comp : compSN ≤ stackRem)
    (hn2 : 2 ≤ pts.length) (hn62 : 2 * (pts.length + 1) < 2 ^ 63)
    (hwork_bnd : workPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64)
    (htmpl_bnd : tmplPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64)
    (hnvec : 17 ≤ pts.length → ∃ kVec, 1 ≤ kVec ∧ nVec = 16 * kVec ∧ nVec < pts.length) :
    ∀ (remI i : Nat) (outCoeffs : List GF16) (prevWorkBs : List (BitVec 8)) (rb_cur : MachineRegs),
      1 ≤ i → i + (remI + 1) = pts.length →
      outCoeffs.length = pts.length →
      prevWorkBs.length = 2 * (pts.length + 1) →
      rb_cur.x19 = workPtr + 2#64 →
      rb_cur.x21 = BitVec.ofNat 64 pts.length →
      rb_cur.x23 = BitVec.ofNat 64 pts.length →
      rb_cur.x24 = BitVec.ofNat 64 pts.length →
      rb_cur.x26 = workPtr → rb_cur.x27 = outPolyPtr →
      rb_cur.x28 = BitVec.ofNat 64 i →
      rb_cur.x29 = rb0.sp - 96#64 → rb_cur.sp = rb0.sp - 720#64 →
      loopSaved rb_cur = loopSaved rb0 →
      (∀ (finWorkBs : List (BitVec 8)) (rb_done : MachineRegs),
        finWorkBs.length = 2 * (pts.length + 1) →
        rb_done.x26 = workPtr → rb_done.x29 = rb0.sp - 96#64 →
        rb_done.sp = rb0.sp - 720#64 → loopSaved rb_done = loopSaved rb0 →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x500)
          (ctx ∗ regsOwn rb_done ∗
            (StackBelow (rb0.sp - 720#64) stackRem ∗
              AccumStackSlots rb0 ptsPtr tmplPtr pts.length nVec ovf ∗
              ptsTo outPolyPtr .full (gf16ListLeBytes
                (lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts i (remI + 1) outCoeffs)) ∗
              ptsTo workPtr .full finWorkBs ∗
              ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
              ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest))
          postGoal) →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x404)
        (ctx ∗ regsOwn rb_cur ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗
            AccumStackSlots rb0 ptsPtr tmplPtr pts.length nVec ovf ∗
            ptsTo outPolyPtr .full (gf16ListLeBytes outCoeffs) ∗
            ptsTo workPtr .full prevWorkBs ∗
            ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
            ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest))
        postGoal := by
  intro remI
  induction remI with
  | zero =>
    intro i outCoeffs prevWorkBs rb_cur h1i hsum hout_len hprev_len hx19 hx21 hx23 hx24 hx26 hx27 hx28 hx29 hsp hd8 hdone
    have hi_lt : i < pts.length := by omega
    refine interp_outer_iter_from_404 rb0 outPolyPtr tmplPtr workPtr ptsPtr dqDec pts i nVec ovf
      outCoeffs prevWorkBs rb_cur stackRem compSN storageInv rest postGoal
      hpl hcode hmemcpy_ok (hcomp_ok i hi_lt) hsp0_align hsp0_bnd hst_comp hn2 hn62 hwork_bnd htmpl_bnd hnvec
      hi_lt hout_len hprev_len hx19 hx21 hx23 hx24 hx26 hx27 hx28 hx29 hsp hd8
      (fun nextWorkBs rb_a4 hnext_len _ h21_a4 _ _ h26_a4 _ h28_a4 h29_a4 hsp_a4 hd8_a4 => ?_)
    have hi1_eq : i + 1 = pts.length := by omega
    rw [hi1_eq] at h28_a4
    have hrb_a4 : rb_a4 = { rb_a4 with
        x21 := BitVec.ofNat 64 pts.length, x28 := BitVec.ofNat 64 pts.length } := by
      cases rb_a4; simp at h21_a4 h28_a4; subst h21_a4 h28_a4; rfl
    rw [hrb_a4]; sym_steps to 0x500
    have hloop1 : lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts i 1 outCoeffs =
        List.zipWith GF16.add outCoeffs
          (((polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients).drop 1) := by
      rcases hc : (polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients with _ | ⟨w0, wt⟩
      · have hl := polyLagrangeCompVal_length (polyLagrangePrepVal pts) pts i
        rw [PolyInterpPrep.polyLagrangePrepVal_length, hc] at hl; simp at hl
      · dsimp only [lagrangeInterpLoopPure]; rw [hc]
    refine reaches_frame_regs ?_
      (hdone nextWorkBs _ hnext_len h26_a4 h29_a4 hsp_a4 hd8_a4)
    rw [hloop1]; sep_perm
  | succ remI' ih =>
    intro i outCoeffs prevWorkBs rb_cur h1i hsum hout_len hprev_len hx19 hx21 hx23 hx24 hx26 hx27 hx28 hx29 hsp hd8 hdone
    have hi_lt : i < pts.length := by omega
    refine interp_outer_iter_from_404 rb0 outPolyPtr tmplPtr workPtr ptsPtr dqDec pts i nVec ovf
      outCoeffs prevWorkBs rb_cur stackRem compSN storageInv rest postGoal
      hpl hcode hmemcpy_ok (hcomp_ok i hi_lt) hsp0_align hsp0_bnd hst_comp hn2 hn62 hwork_bnd htmpl_bnd hnvec
      hi_lt hout_len hprev_len hx19 hx21 hx23 hx24 hx26 hx27 hx28 hx29 hsp hd8
      (fun nextWorkBs rb_a4 hnext_len h19_a4 h21_a4 h23_a4 h24_a4 h26_a4 h27_a4 h28_a4 h29_a4 hsp_a4 hd8_a4 => ?_)
    have hne_i1n : BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 pts.length := by
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at ht; omega
    have hrb_a4 : rb_a4 = { rb_a4 with
        x21 := BitVec.ofNat 64 pts.length, x28 := BitVec.ofNat 64 (i + 1) } := by
      cases rb_a4; simp at h21_a4 h28_a4; subst h21_a4 h28_a4; rfl
    rw [hrb_a4]; sym_steps; sym_branch hbr_ne404
    · have hwt_len : (((polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients).drop 1).length =
          pts.length := by
        rw [List.length_drop, polyLagrangeCompVal_length, PolyInterpPrep.polyLagrangePrepVal_length]; omega
      have hloop_step : lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts i (remI' + 2) outCoeffs =
          lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts (i + 1) (remI' + 1)
            (List.zipWith GF16.add outCoeffs
              (((polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients).drop 1)) := by
        rcases hc : (polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients with _ | ⟨w0, wt⟩
        · have hl := polyLagrangeCompVal_length (polyLagrangePrepVal pts) pts i
          rw [PolyInterpPrep.polyLagrangePrepVal_length, hc] at hl; simp at hl
        · dsimp only [lagrangeInterpLoopPure]; rw [hc]
      refine reaches_frame_regs ?_
        (ih (i + 1)
          (List.zipWith GF16.add outCoeffs
            (((polyLagrangeCompVal (polyLagrangePrepVal pts) pts i).coefficients).drop 1))
          nextWorkBs _ (by omega) (by omega)
          (by rw [List.length_zipWith, hout_len, hwt_len, Nat.min_self]) hnext_len
          h19_a4 rfl h23_a4 h24_a4 h26_a4 h27_a4 rfl h29_a4 hsp_a4 hd8_a4
          (fun finW rb_f hfinW h26f h29f hspf hd8f => by
            rw [← hloop_step]; exact hdone finW rb_f hfinW h26f h29f hspf hd8f))
      sep_perm
    · exact False.elim (hne_i1n (by simpa using hbr_ne404))

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum
