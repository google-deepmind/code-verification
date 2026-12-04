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
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgSimd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterpClean -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Cache-Miss Lagrange Interpolation (`PolyDecodedMsgInterp`)

Proves the cache-miss Lagrange interpolation block (`0x2a4 .. 0x594`) inside
`<PolyDecoder as Decoder>::decoded_message` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterp

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_mono bupd_sepConj bupd_frame_l bupd_frame_r ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom polyLagrangePrepAtom
  polyLagrangeCompAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (bupd_rest)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (polyLagrangePrepVal polyLagrangePrepVal_length
  PolyLagrangePrepRawPostGen lsl1_ofNat_eq)
open LibsignalBinary.Proofs.Spqr.PolyInterp (polyLagrangeCompVal polyLagrangeCompVal_length)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (d8To15 d8To15_of_cs
  lagrangeInterpLoopPure polyLagrangeInterpVal
  SpqrPolyDecodedMsgPlacement SpqrDecodedMsgDeps
  PtRefSliceOwn ptRefSliceOwn_focus OptPolyOwn OptPolySliceOwn optPolySliceOwn_focus
  optPolySliceOwn_unfocus_set)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (u64_pair_eq bv_add_ofNat_add
  reaches_frame_regs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgSimd (loopSaved ptsTo_gf16_head_tail)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum (compStepAbiSpec AccumStackSlots
  interp_outer_loop_from_404)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterpClean (prepRawAbiSpec
  prepRawAbiSpec_frameX16 prepRawAbiSpec_frameX30 step_atom_ccmp_3e4
  ands_15_ofNat mvn_sub1_add_tc_eq tail_vec_bounds interp_cleanup_from_500)

attribute [local simp] prepRawAbiSpec_frameX16 prepRawAbiSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

/-! ## 3. Loop Setup (`0x3a0 .. 0x500` for `n ≥ 2`) & Full Cache-Miss Block (`0x2a4 .. 0x594`) -/

private theorem reaches_set_x9 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {v : BitVec 64} {post : BitVec 64 → SepProp}
    (hx9 : rb.x9 = v)
    (h : Reaches onExit pc (ctx ∗ regsOwn { rb with x9 := v } ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  have hrb : rb = { rb with x9 := v } := by cases rb; dsimp only at hx9; subst hx9; rfl
  rwa [hrb]

set_option maxHeartbeats 350000 in
private theorem interp_setup_loop_from_3a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (outPolyPtr tmplPtr workPtr ptsPtr : BitVec 64)
    (dqDec : Dfrac) (pts : List Pt) (outCoeffs0 : List GF16) (workBs0 : List (BitVec 8))
    (stackRem compSN : Nat) (storageInv rest : SepProp)
    (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hcomp_ok : ∀ idx, idx < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts idx compSN storageInv))
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_comp : compSN ≤ stackRem)
    (hn2 : 2 ≤ pts.length) (hreq_n1 : 2 * (pts.length + 1) ≤ D.A.maxReq)
    (hwork_bnd : workPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64)
    (htmpl_bnd : tmplPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64)
    (hout0_len : outCoeffs0.length = pts.length)
    (hw0_len : workBs0.length = 2 * (pts.length + 1))
    (hx8 : rb_cur.x8 = 0#64) (hx19 : rb_cur.x19 = BitVec.ofNat 64 pts.length)
    (hx21 : rb_cur.x21 = BitVec.ofNat 64 pts.length)
    (hx23 : rb_cur.x23 = BitVec.ofNat 64 pts.length)
    (hx24 : rb_cur.x24 = BitVec.ofNat 64 pts.length)
    (hx26 : rb_cur.x26 = workPtr) (hx27 : rb_cur.x27 = outPolyPtr)
    (hx29 : rb_cur.x29 = rb0.sp - 96#64) (hsp : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : loopSaved rb_cur = loopSaved rb0)
    (hdone500 : ∀ (finWorkBs : List (BitVec 8)) (rb_done : MachineRegs),
      finWorkBs.length = 2 * (pts.length + 1) →
      rb_done.x26 = workPtr → rb_done.x29 = rb0.sp - 96#64 →
      rb_done.sp = rb0.sp - 720#64 → loopSaved rb_done = loopSaved rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x500)
        (ctx ∗ regsOwn rb_done ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
            ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
              (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (pts.length + 1))) ∗
            ptsTo ((rb0.sp - 720#64) + 0x48#64) .full
              (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (pts.length + 1)))) ∗
            ptsTo outPolyPtr .full (gf16ListLeBytes
              (lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts 1 (pts.length - 1) outCoeffs0)) ∗
            ptsTo workPtr .full finWorkBs ∗
            ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
            ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest))
        postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x3a0)
      (ctx ∗ regsOwn rb_cur ∗
        (StackBelow (rb0.sp - 720#64) stackRem ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
          ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
            (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (pts.length + 1))) ∗
          ptsTo ((rb0.sp - 720#64) + 0x48#64) .full
            (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (pts.length + 1)))) ∗
          ptsTo outPolyPtr .full (gf16ListLeBytes outCoeffs0) ∗
          ptsTo workPtr .full workBs0 ∗
          ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
          ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest))
      postGoal := by
  let n := pts.length
  have hreq_n1_max : 2 * (n + 1) ≤ MAX_MALLOC_REQ := Nat.le_trans hreq_n1 D.A.maxReq_le
  have hn63 : 2 * (n + 1) < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ, n] at hreq_n1_max ⊢; omega
  have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
  have hn_ne0 : BitVec.ofNat 64 n ≠ 0#64 := by
    intro h0; have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n = 0 at ht; omega
  have h10_split :
      ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 =
      (ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 16 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x20#64) 4 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x24#64) 4 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x28#64) 8) := by
    rw [ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64), bv_add_ofNat_add,
      ptsToUninit_add (by decide : 20 + 4 ≤ 2 ^ 64), bv_add_ofNat_add,
      ptsToUninit_add (by decide : 16 + 4 ≤ 2 ^ 64), bv_add_ofNat_add]
    simp only [sepConj_assoc]
  have hrb_eq : rb_cur = { rb_cur with
      x8 := 0#64, x19 := BitVec.ofNat 64 n, x21 := BitVec.ofNat 64 n,
      x23 := BitVec.ofNat 64 n, x24 := BitVec.ofNat 64 n, x26 := workPtr,
      x27 := outPolyPtr, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    clear hd8 hdone500; dsimp only [n] at hx19 hx21 hx23 hx24 ⊢; cases rb_cur
    dsimp only at hx8 hx19 hx21 hx23 hx24 hx26 hx27 hx29 hsp
    subst hx8 hx19 hx21 hx23 hx24 hx26 hx27 hx29 hsp; rfl
  rw [hrb_eq, h10_split]; clear hrb_eq
  sym_branch hbr_cbz3a0
  · exact False.elim (hn_ne0 (by simpa using hbr_cbz3a0))
  · have hadd1 : BitVec.ofNat 64 (n - 1) + 1#64 = BitVec.ofNat 64 n := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        show n - 1 + 1 = n by omega]
    have hsub1 : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
      rw [← hadd1, BitVec.add_sub_cancel]
    sym_steps to 0x3b4
    rw [hsub1]
    sym_steps to 0x3c8
    have hcc_lo : decide (BitVec.ofNat 64 (n - 1) < BitVec.ofNat 64 n) = true := by
      rw [decide_eq_true_eq]; simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    rw [hcc_lo]; simp only [↓reduceIte]; rw [hadd1]
    sym_steps to 0x3e4
    refine step_atom_ccmp_3e4 hcode fun ps3e4 => ?_
    let ovf := !Arm64.ConditionHolds .CS ps3e4
    let tc := if n % 16 = 0 then 16 else n % 16
    let nVec := n - tc
    have htc_le : tc ≤ n := by
      by_cases h16 : n < 16
      · have hm : n % 16 = n := Nat.mod_eq_of_lt h16
        dsimp [tc]; rw [hm]; simp [show n ≠ 0 by omega]
      · dsimp [tc]; split <;> omega
    have hands := ands_15_ofNat (n := n) (by omega)
    have hbeq_tc : (BitVec.ofNat 64 (n % 16) == 0#64) = decide (n % 16 = 0) := by
      by_cases hm0 : n % 16 = 0
      · simp [hm0]
      · simp only [hm0, decide_false, beq_eq_false_iff_ne]
        intro h0; have ht := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hm0 ht
    have hsub_tc : BitVec.ofNat 64 n - BitVec.ofNat 64 tc = BitVec.ofNat 64 nVec := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact htc_le),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmvn_tc : ~~~ (BitVec.ofNat 64 (n - 1)) + BitVec.ofNat 64 tc = - BitVec.ofNat 64 nVec :=
      mvn_sub1_add_tc_eq (by omega) htc_le (by omega)
    sym_steps to 0x3f4
    rw [hands]
    sym_steps to 0x3f8
    refine reaches_set_x9 (v := BitVec.ofNat 64 tc) ?_ ?_
    · dsimp only
      by_cases hm0 : n % 16 = 0
      · simp only [hm0, tc, decide_true, ↓reduceIte]; rfl
      · simp only [hm0, tc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x404
    rw [hsub_tc, hmvn_tc,
      u64_pair_eq ((rb0.sp - 720#64) + 0x10#64) (- BitVec.ofNat 64 nVec) (BitVec.ofNat 64 nVec),
      bv_add_ofNat_add]
    have hw9_trunc :
        BitVec.truncate 32
          (if Arm64.ConditionHolds .CS ps3e4
           then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
           else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
        if ovf then 1#32 else 0#32 := by
      dsimp only [ovf]
      by_cases hcs : Arm64.ConditionHolds .CS ps3e4 <;> simp [hcs]
    change Reaches _ _ (ctx ∗ regsOwn _ ∗ _) _
    refine reaches_frame_regs
      (by
        dsimp only [AccumStackSlots, ovf, n, ptsToU64, ptsToU32]
        rw [hw9_trunc]; sep_perm)
      (interp_outer_loop_from_404 rb0 outPolyPtr tmplPtr workPtr ptsPtr dqDec pts nVec ovf
        stackRem compSN storageInv
        (ptsToUninit ((rb0.sp - 720#64) + 0x20#64) 4 ∗ rest) postGoal
        hpl hcode D.memcpy_ok hcomp_ok hsp0_align hsp0_bnd hst_comp hn2 hn63 hwork_bnd htmpl_bnd
        (fun hge17 => tail_vec_bounds hge17)
        (n - 2) 1 outCoeffs0 workBs0 _ (Nat.le_refl 1) (by omega) hout0_len hw0_len
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8
        (fun finW rb_f hfinW h26f h29f hspf hd8f => ?_))
    have hrec10 :
        (AccumStackSlots rb0 ptsPtr tmplPtr n nVec ovf ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x20#64) 4) ⊢
        |==> (ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
          ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
            (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ∗
          ptsTo ((rb0.sp - 720#64) + 0x48#64) .full
            (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (n + 1))))) := by
      dsimp only [AccumStackSlots, ptsToU64, ptsToU32]
      have hu10 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x10#64) (leBytes64 (- BitVec.ofNat 64 nVec))
      have hu18 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x18#64) (leBytes64 (BitVec.ofNat 64 nVec))
      have hu24 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x24#64) (leBytes32 (if ovf then 1#32 else 0#32))
      have hu28 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x28#64) (leBytes64 (BitVec.ofNat 64 n))
      have h16_eq : (ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 8 ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x18#64) 8) =
          ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 16 := by
        rw [ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64), bv_add_ofNat_add]
      sep_rw [hu10, hu18, hu24, hu28]
      simp only [show (leBytes64 (- BitVec.ofNat 64 nVec)).length = 8 from rfl,
        show (leBytes64 (BitVec.ofNat 64 nVec)).length = 8 from rfl,
        show (leBytes32 (if ovf then 1#32 else 0#32)).length = 4 from rfl,
        show (leBytes64 (BitVec.ofNat 64 n)).length = 8 from rfl]
      rw [h10_split]; sep_rw [h16_eq]
      exact Entails.trans (by sep_perm) (Carbon.bupd_intro _)
    let tailRest : SepProp :=
      StackBelow (rb0.sp - 720#64) stackRem ∗
      ptsTo outPolyPtr .full (gf16ListLeBytes
        (lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts 1 (n - 1) outCoeffs0)) ∗
      ptsTo workPtr .full finW ∗
      ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest
    refine bupd_rest
      (StackBelow (rb0.sp - 720#64) stackRem ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
        ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
          (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ∗
        ptsTo ((rb0.sp - 720#64) + 0x48#64) .full
          (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (n + 1)))) ∗
        ptsTo outPolyPtr .full (gf16ListLeBytes
          (lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts 1 (n - 1) outCoeffs0)) ∗
        ptsTo workPtr .full finW ∗
        ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
        ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest)
      (by
        rw [show pts.length - 2 + 1 = n - 1 by omega]
        refine Entails.trans
          (by dsimp only [tailRest, n]; sep_perm : _ ⊢
            (AccumStackSlots rb0 ptsPtr tmplPtr n nVec ovf ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x20#64) 4) ∗ tailRest)
          (Entails.trans (sepConj_mono_left _ hrec10)
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        dsimp only [tailRest]; sep_perm) ?_
    exact hdone500 finW rb_f hfinW h26f h29f hspf hd8f

private theorem with_prepRawPost {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (pts : List Pt)
    {ctx : SepProp} {rb : MachineRegs} {R frame : SepProp} {post : BitVec 64 → SepProp}
    (hpre : R ⊢ PolyLagrangePrepRawPostGen block sretPtr pts ∗ frame)
    (hk : ∀ tmplPtr : BitVec 64,
      (sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ tmplPtr ≠ 0#64 ∧
        tmplPtr.toNat % 16 = 0 ∧ tmplPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsToU64 (sretPtr + 8#64) .full tmplPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsTo tmplPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
          block tmplPtr (2 * (pts.length + 1)) ∗ frame)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  refine Reaches.mono_pre (P' := PolyLagrangePrepRawPostGen block sretPtr pts ∗ (ctx ∗ regsOwn rb ∗ frame))
    (by sep_rw [hpre]; sep_perm) ?_
  unfold PolyLagrangePrepRawPostGen
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tmplPtr => ?_
  refine Reaches.assert_pure
    (Entails.trans (Carbon.sepConj_elim_left _ _) (Carbon.sepConj_elim_left _ _))
    fun hpure => ?_
  have hdrop : (⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ tmplPtr ≠ 0#64 ∧
      tmplPtr.toNat % 16 = 0 ∧ tmplPtr.toNat + 2 * (pts.length + 1) ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1))) ⊢
      ptsToU64 sretPtr .full (BitVec.ofNat 64 (pts.length + 1)) := Carbon.sepConj_elim_right _ _
  exact Reaches.mono_pre (by sep_rw [hdrop]; sep_perm) (hk tmplPtr hpure)

set_option maxHeartbeats 400000 in
/-- Full cache-miss Lagrange interpolation block (`0x2a4 .. 0x594`). -/
theorem interp_cache_miss_from_2a4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (pvBufPtr ptsPtr : BitVec 64)
    (dqDec : Dfrac) (poly decPtsNeeded : Nat)
    (pvRefs : List (BitVec 64 × Nat)) (polys : List (Option Poly)) (pts : List Pt)
    (physCur slotsCur physNext slotsNext interpPhysStep interpSlotsStep stackRem prepSN compSN : Nat)
    (storageInv rest : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hprep_ok : ∀ pa sa,
      AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
        (prepRawAbiSpec D.A ((rb0.sp - 720#64) + 0x240#64) ptsPtr dqDec pts pa sa prepSN storageInv))
    (hcomp_ok : ∀ workPtr idx, idx < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts idx compSN storageInv))
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_alloc : D.A.allocStackNeed ≤ stackRem) (hst_dealloc : D.A.freeStackNeed ≤ stackRem)
    (hst_prep : prepSN ≤ stackRem) (hst_comp : compSN ≤ stackRem)
    (hpv_bnd : pvBufPtr.toNat + 256 ≤ 2 ^ 64)
    (hpoly16 : poly < 16) (hpv16 : pvRefs.length = 16) (hpl16 : polys.length = 16)
    (hpv_get : pvRefs.getD poly (0#64, 0) = (ptsPtr, pts.length))
    (hpoly_none : polys.getD poly none = none)
    (hn1 : 1 ≤ pts.length) (hreq_n1 : 2 * (pts.length + 1) ≤ D.A.maxReq)
    (hinterp_p : D.A.allocPhys (2 * pts.length) + D.A.allocPhys (2 * (pts.length + 1)) +
      D.A.allocPhys (2 * (pts.length + 1)) ≤ interpPhysStep)
    (hinterp_s : D.A.allocSlots (2 * pts.length) + D.A.allocSlots (2 * (pts.length + 1)) +
      D.A.allocSlots (2 * (pts.length + 1)) ≤ interpSlotsStep)
    (hphys_bud : physNext + interpPhysStep ≤ physCur)
    (hslots_bud : slotsNext + interpSlotsStep ≤ slotsCur)
    (hx0 : rb_cur.x0 = BitVec.ofNat 64 poly)
    (hx19 : rb_cur.x19 = ((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24))
    (hx29 : rb_cur.x29 = rb0.sp - 96#64) (hsp : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : loopSaved rb_cur = loopSaved rb0)
    (hcont : ∀ rb_done : MachineRegs,
      rb_done.x19 = ((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24) →
      rb_done.x24 = BitVec.ofNat 64 decPtsNeeded →
      rb_done.x25 = 24#64 →
      rb_done.x26 = (rb0.sp - 720#64) + 0x78#64 →
      rb_done.x29 = rb0.sp - 96#64 → rb_done.sp = rb0.sp - 720#64 →
      loopSaved rb_done = loopSaved rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x594)
        (ctx ∗ regsOwn rb_done ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗
            ptsToUninit (rb0.sp - 720#64) 0x40 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
            OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64)
              (polys.set poly (some (polyLagrangeInterpVal pts))) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗
            PtRefSliceOwn pvBufPtr pvRefs ∗
            ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
            storageInv ∗ D.A.Heap physNext slotsNext ∗ rest))
        postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x2a4)
      (ctx ∗ regsOwn rb_cur ∗
        (StackBelow (rb0.sp - 720#64) stackRem ∗
          ptsToUninit (rb0.sp - 720#64) 0x40 ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
          OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗
          PtRefSliceOwn pvBufPtr pvRefs ∗
          ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
          storageInv ∗ D.A.Heap physCur slotsCur ∗ rest))
      postGoal := by
  let n := pts.length
  let slotPtr := ((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)
  have hreq_n1_max : 2 * (n + 1) ≤ MAX_MALLOC_REQ := Nat.le_trans hreq_n1 D.A.maxReq_le
  have hn63 : 2 * (n + 1) < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ, n] at hreq_n1_max ⊢; omega
  have hreq_n : 2 * n ≤ D.A.maxReq := by dsimp [n] at hreq_n1 ⊢; omega
  have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
  have _hven2c8 := hpl.ven_decoded_msg 0x2c8 (by decide)
  have _hven2d4 := hpl.ven_decoded_msg 0x2d4 (by decide)
  have _hven2f4 := hpl.ven_decoded_msg 0x2f4 (by decide)
  have _hven308 := hpl.ven_decoded_msg 0x308 (by decide)
  have _hven314 := hpl.ven_decoded_msg 0x314 (by decide)
  have _hven330 := hpl.ven_decoded_msg 0x330 (by decide)
  have _hven34c := hpl.ven_decoded_msg 0x34c (by decide)
  have _hven388 := hpl.ven_decoded_msg 0x388 (by decide)
  have h78_bnd : ((rb0.sp - 720#64) + 0x78#64).toNat + polys.length * 24 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    rw [hpl16, BitVec.toNat_add, hspF_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hpv_foc := ptRefSliceOwn_focus pvRefs pvBufPtr poly
    (by omega) (by rw [hpv16]; exact hpv_bnd)
  rw [hpv_get, bv_add_ofNat_add] at hpv_foc
  have hpl_foc := optPolySliceOwn_focus D.A.Block polys ((rb0.sp - 720#64) + 0x78#64) poly
    (by omega) h78_bnd
  rw [hpoly_none] at hpl_foc
  have h40_split :
      ptsToUninit (rb0.sp - 720#64) 0x40 =
      (ptsToUninit (rb0.sp - 720#64) 8 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x8#64) 8 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x30#64) 8 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x38#64) 8) := by
    rw [show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ptsToUninit_add (by decide : 8 + 0x38 ≤ 2 ^ 64),
      ptsToUninit_add (by decide : 8 + 0x30 ≤ 2 ^ 64), bv_add_ofNat_add,
      ptsToUninit_add (by decide : 0x20 + 0x10 ≤ 2 ^ 64), bv_add_ofNat_add,
      ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64), bv_add_ofNat_add]
  have h48_split :
      ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 =
      (ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 8 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x50#64) 8) := by
    rw [ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64), bv_add_ofNat_add]
  have h210_split :
      ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 =
      (ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 24 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x228#64) 16 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x238#64) 8 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x240#64) 24 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24) := by
    rw [ptsToUninit_add (by decide : 24 + 72 ≤ 2 ^ 64), bv_add_ofNat_add,
      ptsToUninit_add (by decide : 16 + 56 ≤ 2 ^ 64), bv_add_ofNat_add,
      ptsToUninit_add (by decide : 8 + 48 ≤ 2 ^ 64), bv_add_ofNat_add,
      ptsToUninit_add (by decide : 24 + 24 ≤ 2 ^ 64), bv_add_ofNat_add]
  have hlsl4_poly : (BitVec.ofNat 64 poly) <<< 4 = BitVec.ofNat 64 (poly * 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hn_ne0 : BitVec.ofNat 64 n ≠ 0#64 := by
    intro h0; have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n = 0 at ht; omega
  have hlsl_n : (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) := lsl1_ofNat_eq (by omega)
  have hx20_0 : rb_cur.x20 = rb0.x20 := congrArg Prod.fst hd8
  have hx22_0 : rb_cur.x22 = rb0.x22 := congrArg (Prod.fst ∘ Prod.snd) hd8
  have hd8_0 : d8To15 rb_cur = d8To15 rb0 := congrArg (Prod.snd ∘ Prod.snd) hd8
  have hrb_eq : rb_cur = { rb_cur with
      x0 := BitVec.ofNat 64 poly, x19 := slotPtr,
      x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    clear hd8 hx20_0 hx22_0 hd8_0 hcont; dsimp only [slotPtr] at hx19 ⊢; cases rb_cur
    dsimp only at hx0 hx19 hx29 hsp; subst hx0 hx19 hx29 hsp; rfl
  rw [hrb_eq, hpv_foc, hpl_foc, h40_split, h48_split, h210_split]; clear hrb_eq
  sym_steps; sym_branch hbr_hs2ac
  · have hle : 16#64 ≤ BitVec.ofNat 64 poly := by simpa using hbr_hs2ac
    simp only [BitVec.le_def, BitVec.toNat_ofNat] at hle; omega
  · sym_steps to 0x2b8
    rw [hlsl4_poly]
    sym_steps; sym_branch hbr_cbz2bc
    · exact False.elim (hn_ne0 (by simpa using hbr_cbz2bc))
    · sym_steps to 0x2c8
      rw [hlsl_n]
      sym_call D.shim_ok
      have hcs_sh1 := ‹CalleeSavedPreserved _ _›
      have hd_sh1 := (d8To15_of_cs hcs_sh1).trans hd8_0
      sym_steps to 0x2d4
      have hreq_2n : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hpure_a1 : 1 ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧
          (BitVec.ofNat 64 (2 * n)).toNat ≤ D.A.maxReq ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).toNat ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧
          D.A.allocPhys (BitVec.ofNat 64 (2 * n)).toNat ≤ physCur ∧
          D.A.allocSlots (BitVec.ofNat 64 (2 * n)).toNat ≤ slotsCur := by
        rw [hreq_2n]; change _ ∧ _ ∧ 2 ≤ 16 ∧ 2 ≤ 2 * n ∧ _
        exact ⟨by omega, hreq_n, by omega, by omega,
          by dsimp only [n] at hinterp_p ⊢; omega,
          by dsimp only [n] at hinterp_s ⊢; omega⟩
      sym_call (D.A.alloc_ok physCur slotsCur)
      have hcs_a1 := ‹CalleeSavedPreserved _ _›
      have hd_a1 := (d8To15_of_cs hcs_a1).trans hd_sh1
      rw [hreq_2n]; sym_branch hbr_cbz2d8
      · refine reaches_pure_4th fun ⟨hout_ne, _, _, _⟩ =>
          False.elim (hout_ne (by simpa using hbr_cbz2d8))
      · refine reaches_pure_4th fun ⟨hout_ne, hout_align, _, hout_bnd⟩ => ?_
        let outPolyPtr : BitVec 64 := (fun {a b : BitVec 64} (_ : a ≠ b) => a) hout_ne
        let phys1 := physCur - D.A.allocPhys (2 * n)
        let slots1 := slotsCur - D.A.allocSlots (2 * n)
        sym_steps to 0x2f4
        have hx29_sub30 : (rb0.sp - 96#64) - 0x30#64 = (rb0.sp - 720#64) + 0x240#64 := by
          rw [BitVec.sub_sub, show (96#64 : BitVec 64) + 0x30#64 = 144#64 from rfl]
          apply BitVec.eq_of_toNat_eq
          have h144 : 144 ≤ rb0.sp.toNat := by omega
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h144),
            BitVec.toNat_add, hspF_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by have := rb0.sp.isLt; omega)]; omega
        rw [hx29_sub30]
        have hpure_prep : 2 * (pts.length + 1) ≤ D.A.maxReq ∧
            D.A.allocPhys (2 * (pts.length + 1)) ≤ phys1 ∧
            D.A.allocSlots (2 * (pts.length + 1)) ≤ slots1 :=
          ⟨hreq_n1, by dsimp [phys1, n] at hinterp_p ⊢; omega,
           by dsimp [slots1, n] at hinterp_s ⊢; omega⟩
        sym_call (hprep_ok phys1 slots1)
        have hcs_pr := ‹CalleeSavedPreserved _ _›
        have hd_pr := (d8To15_of_cs hcs_pr).trans hd_a1
        let phys2 := phys1 - D.A.allocPhys (2 * (n + 1))
        let slots2 := slots1 - D.A.allocSlots (2 * (n + 1))
        refine with_prepRawPost D.A.Block ((rb0.sp - 720#64) + 0x240#64) pts
          (by sep_cancel; exact Entails.rfl)
          fun tmplPtr ⟨_, htmpl_ne, _, htmpl_bnd⟩ => ?_
        have ha248 : ((rb0.sp - 720#64) + 0x240#64) + 8#64 = (rb0.sp - 720#64) + 0x248#64 := by
          rw [bv_add_ofNat_add]
        have ha250 : ((rb0.sp - 720#64) + 0x240#64) + 16#64 = (rb0.sp - 720#64) + 0x250#64 := by
          rw [bv_add_ofNat_add]
        rw [ha248, ha250]
        have hn1_ne0 : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
          intro h0; have ht := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n + 1 = 0 at ht; omega
        have hlsl_n1 : (BitVec.ofNat 64 (n + 1)) <<< 1 = BitVec.ofNat 64 (2 * (n + 1)) :=
          lsl1_ofNat_eq (by omega)
        sym_steps; sym_branch hbr_cbz2fc
        · exact False.elim (hn1_ne0 (by simpa using hbr_cbz2fc))
        · sym_steps to 0x308
          rw [hlsl_n1]
          sym_call D.shim_ok
          have hcs_sh2 := ‹CalleeSavedPreserved _ _›
          have hd_sh2 := (d8To15_of_cs hcs_sh2).trans hd_pr
          sym_steps to 0x314
          have hreq_2n1 : (BitVec.ofNat 64 (2 * (n + 1))).toNat = 2 * (n + 1) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hpure_a2 : 1 ≤ (BitVec.ofNat 64 (2 * (n + 1))).toNat ∧
              (BitVec.ofNat 64 (2 * (n + 1))).toNat ≤ D.A.maxReq ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).toNat ≤ 16 ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).toNat ≤ (BitVec.ofNat 64 (2 * (n + 1))).toNat ∧
              D.A.allocPhys (BitVec.ofNat 64 (2 * (n + 1))).toNat ≤ phys2 ∧
              D.A.allocSlots (BitVec.ofNat 64 (2 * (n + 1))).toNat ≤ slots2 := by
            rw [hreq_2n1]; change _ ∧ _ ∧ 2 ≤ 16 ∧ 2 ≤ 2 * (n + 1) ∧ _
            exact ⟨by omega, hreq_n1, by omega, by omega,
              by dsimp [phys2, phys1, n] at hinterp_p ⊢; omega,
              by dsimp [slots2, slots1, n] at hinterp_s ⊢; omega⟩
          sym_call (D.A.alloc_ok phys2 slots2)
          have hcs_a2 := ‹CalleeSavedPreserved _ _›
          have hd_a2 := (d8To15_of_cs hcs_a2).trans hd_sh2
          rw [hreq_2n1]; sym_branch hbr_cbz318
          · refine reaches_pure_4th fun ⟨hw_ne, _, _, _⟩ =>
              False.elim (hw_ne (by simpa using hbr_cbz318))
          · refine reaches_pure_4th fun ⟨hwork_ne, _, _, hwork_bnd⟩ => ?_
            let workPtr : BitVec 64 := (fun {a b : BitVec 64} (_ : a ≠ b) => a) hwork_ne
            let physMid := phys2 - D.A.allocPhys (2 * (n + 1))
            let slotsMid := slots2 - D.A.allocSlots (2 * (n + 1))
            let tmpl := polyLagrangePrepVal pts
            let tmplBs := gf16ListLeBytes tmpl.coefficients
            have htmpl_len : tmplBs.length = 2 * (n + 1) := by
              dsimp [tmplBs, tmpl]; rw [gf16ListLeBytes_length, polyLagrangePrepVal_length]; omega
            sym_steps to 0x330
            have hreq_mc1 : (BitVec.ofNat 64 (2 * (n + 1))).toNat = tmplBs.length := by
              rw [htmpl_len, hreq_2n1]
            rw [← htmpl_len]
            sym_call (D.memcpy_ok .full tmplBs)
            have hcs_mc1 := ‹CalleeSavedPreserved _ _›
            have hd_mc1 := (d8To15_of_cs hcs_mc1).trans hd_a2
            rw [htmpl_len]; dsimp only [tmplBs, tmpl]
            sym_steps to 0x34c
            sym_call (hcomp_ok workPtr 0 hn1)
            have hcs_c0 := ‹CalleeSavedPreserved _ _›
            have hd_c0 := (d8To15_of_cs hcs_c0).trans hd_mc1
            let comp0 := (polyLagrangeCompVal tmpl pts 0).coefficients
            have hcomp0_len : comp0.length = n + 1 := by
              dsimp [comp0, tmpl]; rw [polyLagrangeCompVal_length, polyLagrangePrepVal_length]
            rcases hcomp0_cs : comp0 with _ | ⟨w0, outCoeffs0⟩
            · simp [hcomp0_cs] at hcomp0_len
            have hout0_len : outCoeffs0.length = n := by simp [hcomp0_cs] at hcomp0_len; omega
            have hsplit_w0 := ptsTo_gf16_head_tail workPtr w0 outCoeffs0 (by omega)
            have hsub_n1 : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
              rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 by
                    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add],
                BitVec.add_sub_cancel]
            have hand_7f : ∀ {m_n : Nat}, m_n < 2 ^ 63 →
                BitVec.ofNat 64 m_n &&& 0x7fffffffffffffff#64 = BitVec.ofNat 64 m_n := by
              intro m_n hmn; apply BitVec.eq_of_getLsbD_eq; intro k hk
              by_cases hk63 : k = 63
              · subst hk63
                have h0 : (0x7fffffffffffffff#64).getLsbD 63 = false := by decide
                simp only [BitVec.getLsbD_and, h0, Bool.and_false, BitVec.getLsbD_ofNat,
                  Nat.testBit_lt_two_pow hmn]
              · have h1 : (0x7fffffffffffffff#64).getLsbD k = true := by revert k hk hk63; decide
                simp only [BitVec.getLsbD_and, h1, Bool.and_true]
            have hand_n := hand_7f (m_n := n) (by omega)
            have hand_n1 := hand_7f (m_n := n + 1) (by omega)
            have hn1_ne1 : BitVec.ofNat 64 (n + 1) ≠ 1#64 := by
              intro h1; have ht := congrArg BitVec.toNat h1
              simp only [BitVec.toNat_ofNat] at ht; omega
            sym_steps to 0x358
            rw [hsub_n1]
            sym_steps to 0x360
            rw [hand_n]
            sym_steps; sym_branch hbr_hi364
            · dsimp only [n] at hbr_hi364; simp at hbr_hi364
            · sym_steps to 0x370
              rw [hand_n1]
              sym_steps; sym_branch hbr_eq378
              · exact False.elim (hn1_ne1 (by simpa using hbr_eq378))
              · sym_steps to 0x388
                rw [hlsl_n,
                  show (polyLagrangeCompVal tmpl pts 0).coefficients = w0 :: outCoeffs0 from hcomp0_cs]
                sep_rw [hsplit_w0]
                have hout0_bs_len : (gf16ListLeBytes outCoeffs0).length = 2 * n := by
                  rw [gf16ListLeBytes_length, hout0_len]; omega
                have hreq_mc2 : (BitVec.ofNat 64 (2 * n)).toNat = (gf16ListLeBytes outCoeffs0).length := by
                  rw [hout0_bs_len, hreq_2n]
                rw [← hout0_bs_len]
                sym_call (D.memcpy_ok .full (gf16ListLeBytes outCoeffs0))
                have hcs_mc2 := ‹CalleeSavedPreserved _ _›
                have hd_mc2 := congr (congrArg Prod.mk hx20_0) (congr (congrArg Prod.mk hx22_0) ((d8To15_of_cs hcs_mc2).trans hd_c0))
                rw [hout0_bs_len]
                sym_steps to 0x39c
                have hpair_30 :
                    (ptsToU64 ((rb0.sp - 720#64) + 0x30#64) .full ptsPtr ∗
                      ptsToU64 ((rb0.sp - 720#64) + 0x38#64) .full (BitVec.ofNat 64 (n + 1))) =
                    ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
                      (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) := by
                  rw [u64_pair_eq, bv_add_ofNat_add]
                have hpair_48 :
                    (ptsToU64 ((rb0.sp - 720#64) + 0x48#64) .full tmplPtr ∗
                      ptsToU64 ((rb0.sp - 720#64) + 0x50#64) .full (BitVec.ofNat 64 (2 * (n + 1)))) =
                    ptsTo ((rb0.sp - 720#64) + 0x48#64) .full
                      (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (n + 1)))) := by
                  rw [u64_pair_eq, bv_add_ofNat_add]
                have hinterp_coeffs :
                    (polyLagrangeInterpVal pts).coefficients =
                      lagrangeInterpLoopPure tmpl pts 1 (n - 1) outCoeffs0 := by
                  have hisEmpty : pts.isEmpty = false := by
                    cases pts with | nil => simp at hn1 | cons _ _ => rfl
                  have hdrop : (polyLagrangeCompVal tmpl pts 0).coefficients.drop 1 = outCoeffs0 := by
                    rw [show (polyLagrangeCompVal tmpl pts 0).coefficients = w0 :: outCoeffs0 from hcomp0_cs]; rfl
                  simp only [polyLagrangeInterpVal, hisEmpty, Bool.false_eq_true, ↓reduceIte]
                  rw [hdrop]
                let cleanRest : SepProp :=
                  OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) (polys.take poly) ∗
                  OptPolySliceOwn D.A.Block
                    (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 ((poly + 1) * 24))
                    (polys.drop (poly + 1)) ∗
                  ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
                  ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
                  PtRefSliceOwn pvBufPtr pvRefs ∗
                  ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ storageInv ∗ rest
                have hfinish_500 : ∀ (finWorkBs : List (BitVec 8)) (rb_500 : MachineRegs),
                    finWorkBs.length = 2 * (n + 1) →
                    rb_500.x26 = workPtr → rb_500.x29 = rb0.sp - 96#64 →
                    rb_500.sp = rb0.sp - 720#64 → loopSaved rb_500 = loopSaved rb0 →
                    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x500)
                      (ctx ∗ regsOwn rb_500 ∗
                        (StackBelow (rb0.sp - 720#64) stackRem ∗
                          ptsToUninit (rb0.sp - 720#64) 8 ∗
                          ptsToU64 ((rb0.sp - 720#64) + 0x8#64) .full slotPtr ∗
                          ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
                          ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
                            (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ∗
                          ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
                          ptsTo ((rb0.sp - 720#64) + 0x48#64) .full
                            (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (n + 1)))) ∗
                          ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 24 ∗
                          ptsTo ((rb0.sp - 720#64) + 0x228#64) .full
                            (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
                          ptsToU64 ((rb0.sp - 720#64) + 0x238#64) .full (BitVec.ofNat 64 n) ∗
                          ptsToU64 ((rb0.sp - 720#64) + 0x240#64) .full (BitVec.ofNat 64 (n + 1)) ∗
                          ptsToU64 ((rb0.sp - 720#64) + 0x248#64) .full tmplPtr ∗
                          ptsToU64 ((rb0.sp - 720#64) + 0x250#64) .full (BitVec.ofNat 64 (n + 1)) ∗
                          ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24 ∗
                          OptPolyOwn D.A.Block slotPtr none ∗
                          ptsTo outPolyPtr .full
                            (gf16ListLeBytes (lagrangeInterpLoopPure tmpl pts 1 (n - 1) outCoeffs0)) ∗
                          D.A.Block outPolyPtr (2 * n) ∗
                          ptsTo workPtr .full finWorkBs ∗ D.A.Block workPtr (2 * (n + 1)) ∗
                          ptsTo tmplPtr .full tmplBs ∗ D.A.Block tmplPtr (2 * (n + 1)) ∗
                          D.A.Heap physMid slotsMid ∗ cleanRest))
                      postGoal := by
                  intro finWorkBs rb_500 hfw h26_5 h29_5 hsp_5 hd8_5
                  rw [← hinterp_coeffs]
                  exact interp_cleanup_from_500 D.A rb0 rb_500 slotPtr outPolyPtr tmplPtr workPtr ptsPtr
                    pts decPtsNeeded finWorkBs tmplBs physMid slotsMid physNext slotsNext
                    stackRem cleanRest postGoal
                    hpl hcode hsp0_align hsp0_bnd hst_dealloc hn1 hreq_n1
                    hout_ne (by dsimp [outPolyPtr]; omega) hout_bnd hwork_ne htmpl_ne hfw htmpl_len
                    (by dsimp [physMid, phys2, phys1, n] at hinterp_p ⊢; omega)
                    (by dsimp [slotsMid, slots2, slots1, n] at hinterp_s ⊢; omega)
                    h26_5 h29_5 hsp_5 hd8_5
                    (fun rb_d h19d h24d h25d h26d h29d hspd hd8d => by
                      have hunfoc := optPolySliceOwn_unfocus_set D.A.Block polys
                        ((rb0.sp - 720#64) + 0x78#64) poly (some (polyLagrangeInterpVal pts))
                        (by omega) h78_bnd
                      refine reaches_frame_regs ?_
                        (hcont rb_d h19d h24d h25d h26d h29d hspd hd8d)
                      dsimp only [slotPtr, cleanRest]; sep_rw [hunfoc]; sep_perm)
                sym_branch hbr_eq39c
                · have hn_eq1 : n = 1 := by
                    have hb : BitVec.ofNat 64 n = 1#64 := by simpa using hbr_eq39c
                    have ht := congrArg BitVec.toNat hb
                    simp only [BitVec.toNat_ofNat] at ht; omega
                  have hloop0 : outCoeffs0 = lagrangeInterpLoopPure tmpl pts 1 (n - 1) outCoeffs0 := by
                    rw [hn_eq1]; rfl
                  refine reaches_frame_regs ?_
                    (hfinish_500 (gf16ListLeBytes (w0 :: outCoeffs0)) _
                      (by rw [gf16ListLeBytes_length, List.length_cons, hout0_len]; omega)
                      rfl rfl rfl hd_mc2)
                  dsimp only [workPtr, outPolyPtr, cleanRest, tmplBs, tmpl] at hsplit_w0 ⊢
                  rw [← hloop0]
                  sep_rw [← hsplit_w0, ← hpv_foc]
                  unfold ptsToU64 at hpair_30 hpair_48 ⊢
                  sep_rw [hpair_30, hpair_48]; sep_perm
                · have hn_ge2 : 2 ≤ n := by
                    have hne1 : BitVec.ofNat 64 n ≠ 1#64 := by simpa using hbr_eq39c
                    by_contra hlt2
                    exact hne1 (by rw [show n = 1 by omega])
                  let setupRest : SepProp :=
                    ptsToUninit (rb0.sp - 720#64) 8 ∗
                    ptsToU64 ((rb0.sp - 720#64) + 0x8#64) .full slotPtr ∗
                    ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
                    ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 24 ∗
                    ptsTo ((rb0.sp - 720#64) + 0x228#64) .full
                      (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
                    ptsToU64 ((rb0.sp - 720#64) + 0x238#64) .full (BitVec.ofNat 64 n) ∗
                    ptsToU64 ((rb0.sp - 720#64) + 0x240#64) .full (BitVec.ofNat 64 (n + 1)) ∗
                    ptsToU64 ((rb0.sp - 720#64) + 0x248#64) .full tmplPtr ∗
                    ptsToU64 ((rb0.sp - 720#64) + 0x250#64) .full (BitVec.ofNat 64 (n + 1)) ∗
                    ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24 ∗
                    OptPolyOwn D.A.Block slotPtr none ∗
                    D.A.Block outPolyPtr (2 * n) ∗ D.A.Block workPtr (2 * (n + 1)) ∗
                    D.A.Block tmplPtr (2 * (n + 1)) ∗ D.A.Heap physMid slotsMid ∗
                    OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) (polys.take poly) ∗
                    OptPolySliceOwn D.A.Block
                      (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 ((poly + 1) * 24))
                      (polys.drop (poly + 1)) ∗
                    ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
                    ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
                    PtRefSliceOwn pvBufPtr pvRefs ∗ rest
                  refine reaches_frame_regs
                    (by
                      dsimp only [n, slotPtr, physMid, phys2, phys1, slotsMid, slots2, slots1,
                        workPtr, outPolyPtr, setupRest, tmplBs, tmpl]
                        at hsplit_w0 hpair_30 hpair_48 ⊢
                      sep_rw [← hsplit_w0, ← hpv_foc]
                      unfold ptsToU64 at hpair_30 hpair_48 ⊢
                      sep_rw [hpair_30, hpair_48]; sep_perm)
                    (interp_setup_loop_from_3a0 D rb0 _ outPolyPtr tmplPtr workPtr ptsPtr dqDec pts
                      outCoeffs0 (gf16ListLeBytes (w0 :: outCoeffs0))
                      stackRem compSN storageInv setupRest postGoal
                      hpl hcode (hcomp_ok workPtr) hsp0_align hsp0_bnd hst_comp hn_ge2 hreq_n1
                      hwork_bnd htmpl_bnd hout0_len
                      (by rw [gf16ListLeBytes_length, List.length_cons, hout0_len]; omega)
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl hd_mc2
                      (fun finW rb_500 hfw h26_5 h29_5 hsp_5 hd8_5 => by
                        refine reaches_frame_regs
                          (by dsimp only [setupRest, cleanRest, n, tmplBs, tmpl]; sep_perm)
                          (hfinish_500 finW rb_500 hfw h26_5 h29_5 hsp_5 hd8_5)))

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterp
