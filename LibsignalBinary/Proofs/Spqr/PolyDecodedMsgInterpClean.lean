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
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Cache-Miss Lagrange Interpolation (`PolyDecodedMsgInterpClean`)

Proves the cache-miss Lagrange interpolation block (`0x2a4 .. 0x594`) inside
`<PolyDecoder as Decoder>::decoded_message`, populating `polys[poly] = Some(polyLagrangeInterpVal pts)`
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterpClean

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim sepExists_intro
  bupd_mono bupd_sepConj bupd_frame_l bupd_frame_r ptsTo_uninit_of_full
  ptsToUninit_zero ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface
  unifiedRdlDeallocSpec_frameX16 unifiedRdlDeallocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord gf16ListLeBytes gf16ListLeBytes_length
  ptListLeBytes PolyOwn SpqrFlatVecOwn)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom polyLagrangePrepAtom
  polyLagrangeCompAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (bupd_rest)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (polyLagrangePrepVal polyLagrangePrepVal_length
  PolyLagrangePrepRawPostGen lsl1_ofNat_eq)
open LibsignalBinary.Proofs.Spqr.PolyInterp (polyLagrangeCompVal polyLagrangeCompVal_length)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (d8To15 d8To15_of_cs
  lagrangeInterpLoopPure polyLagrangeInterpVal
  polyLagrangeInterpVal_length
  SpqrPolyDecodedMsgPlacement PtRefSliceOwn ptRefSliceOwn_focus
  OptPolyOwn OptPolySliceOwn optPolySliceOwn_focus optPolySliceOwn_unfocus_set)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (leBytes128_pair64 u64_pair_eq
  bv_add_ofNat_add reaches_frame_regs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgSimd (loopSaved ptsTo_gf16_head_tail)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum (compStepAbiSpec AccumStackSlots
  interp_outer_loop_from_404)

attribute [local simp] unifiedRdlDeallocSpec_frameX16 unifiedRdlDeallocSpec_frameX30

/-! ## 1. Parametric `prepare` Contract, `ccmp` Stepper, & Pure Arithmetic Helpers -/

@[expose] def prepRawAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (sretPtr ptsPtr : BitVec 64) (dqDec : Dfrac)
    (pts : List Pt) (physAvail slotsAvail prepSN : Nat) (storageInv : SepProp) : AbiSpec where
  stackNeed := prepSN
  pre := fun rb =>
    let req := 2 * (pts.length + 1)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = ptsPtr ∧ rb.x2 = BitVec.ofNat 64 pts.length ∧
      req ≤ A.maxReq ∧ A.allocPhys req ≤ physAvail ∧ A.allocSlots req ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
    A.Heap physAvail slotsAvail ∗ storageInv
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyLagrangePrepRawPostGen A.Block sretPtr pts ∗ ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
    A.Heap (physAvail - A.allocPhys req) (slotsAvail - A.allocSlots req) ∗ storageInv

@[local simp] theorem prepRawAbiSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (sP pP : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (pA sA pSN : Nat) (sI : SepProp) :
    (prepRawAbiSpec A sP pP dq pts pA sA pSN sI).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] theorem prepRawAbiSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (sP pP : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (pA sA pSN : Nat) (sI : SepProp) :
    (prepRawAbiSpec A sP pP dq pts pA sA pSN sI).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Steps `0x3e4: fa493262 ccmp x19, x9, #0x2, lo` inside `polyDecoderDecodedMsgAtom`. -/
theorem step_atom_ccmp_3e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hcont : ∀ ps' : PState,
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x3e8)
        (ctx ∗ regsOwn (rb.setPState ps') ∗ R) post) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x3e4)
      (ctx ∗ regsOwn rb ∗ R) post := by
  let pc := pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x3e4
  let word := Arm64.word32OfBytesLE polyDecoderDecodedMsgAtom.bytes 0x3e4
  let ps' : PState := if Arm64.ConditionHolds .CC rb.pstate then
    Carbon.subPState rb.x19 rb.x9 else PState.ofBits4 2#4
  have hw := Entails.trans hcode
    (Carbon.ObjLink.codeAtomLoaded_word_noReloc (off := 0x3e4)
      (by atom_decide) (by atom_decide) (by atom_decide) (by atom_decide))
  have hpure : (ctx ∗ regsOwn rb ∗ R) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (Carbon.sepConj_elim_left ctx _) (Entails.trans hw (Carbon.sepConj_elim_left _ _))
  have hcode_at : ctx ⊢ Carbon.codeAt pc (Arm64.leBytes32 word) :=
    Entails.trans hw (Carbon.sepConj_elim_right _ _)
  refine Reaches.assert_pure hpure fun halign => ?_
  have hw_eq : word = 0xfa493262#32 := by dsimp [word]; atom_decide
  have hdec : Arm64.decode 0xfa493262#32 =
      some (.condCompareReg .W64 true (.gpr 19#5) (.gpr 9#5) 2#4 .CC) := by decide
  rw [hw_eq] at hcode_at
  have hpre : (ctx ∗ regsOwn rb ∗ R) =
      ((Carbon.codeAt pc (Arm64.leBytes32 0xfa493262#32) ∗ regsOwn rb) ∗ (ctx ∗ R)) := by
    (conv_lhs => rw [Carbon.extract_pers_eq hcode_at]); simp only [sepConj_assoc]
    rw [Carbon.sepConj_left_comm ctx (regsOwn rb)]
  have hstep : Carbon.ReachesAt onExit pc (pc + 4#64)
      (Carbon.codeAt pc (Arm64.leBytes32 0xfa493262#32) ∗ regsOwn rb) (regsOwn (rb.setPState ps')) := by
    refine Reaches.step_pure_instr halign hdec fun s hrun hpc hrb => ?_
    have heq : Program.pureMem.evalInst
        (.condCompareReg .W64 true (.gpr 19#5) (.gpr 9#5) 2#4 .CC) s =
        ((rb.setPState ps').applyToState s).setPC (pc + 4#64) := by
      (conv_lhs => rw [← Carbon.MachineRegs.applyToState_ofState s, hrb])
      dsimp only [CpuProgram.evalInst, execInstWithSvc, execCondCompare]
      change (if Arm64.ConditionHolds .CC rb.pstate then
          let (_, optPs) := Arm64.evalAddSub .W64 .SUBS rb.x19 rb.x9 none
          let s1 := match optPs with | some ps => (rb.applyToState s).setPState ps | none => rb.applyToState s
          s1.advancePC
        else ((rb.applyToState s).setPState (PState.ofBits4 2#4)).advancePC) = _
      rw [← Carbon.evalAddSubNoCarry_eq]; dsimp only [Carbon.evalAddSubNoCarry, ps']
      by_cases hcc : Arm64.ConditionHolds .CC rb.pstate <;>
        simp only [hcc, Bool.false_eq_true, ↓reduceIte, ← Carbon.MachineRegs.applyToState_setPState,
          Carbon.MachineRegs.advancePC_applyToState _ s hpc]
    generalize hrb' : rb.setPState ps' = rb' at heq ⊢
    dsimp only; rw [heq]; simp [hrun]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hpre]; refine Carbon.ReachesAt.to_reaches (Carbon.ReachesAt.frame (ctx ∗ R) hstep) ?_
  rw [Carbon.sepConj_left_comm (regsOwn (rb.setPState ps')) ctx R,
    show pc + 4#64 = pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x3e8 by
      dsimp [pc]; rw [BitVec.add_assoc]; rfl]
  exact hcont ps'

theorem ands_15_ofNat {n : Nat} (_hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0xf#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h15 : (0xf#64).getLsbD k = decide (k < 4) := by revert k hk; decide
  rw [BitVec.getLsbD_and, h15, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    show n % 16 = n % 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
  simp [hk, Bool.and_comm]

theorem mvn_sub1_add_tc_eq {n tc : Nat} (hn1 : 1 ≤ n) (htc : tc ≤ n) (hn64 : n < 2 ^ 64) :
    ~~~ (BitVec.ofNat 64 (n - 1)) + BitVec.ofNat 64 tc = - BitVec.ofNat 64 (n - tc) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_neg, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : tc < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n - tc < 2 ^ 64)]
  exact congrArg (· % 2 ^ 64) (by omega)

theorem tail_vec_bounds {n : Nat} (hge17 : 17 ≤ n) :
    let tc := if n % 16 = 0 then 16 else n % 16
    ∃ kVec, 1 ≤ kVec ∧ n - tc = 16 * kVec ∧ n - tc < n := by
  intro tc
  by_cases hm0 : n % 16 = 0
  · refine ⟨n / 16 - 1, by omega, ?_, ?_⟩ <;> dsimp [tc] <;> simp [hm0] <;> omega
  · refine ⟨n / 16, by omega, ?_, ?_⟩ <;> dsimp [tc] <;> simp [hm0] <;> omega

private theorem pack_optPolyOwn_some
    (block : BitVec 64 → Nat → SepProp) (slotPtr outPolyPtr : BitVec 64) (p : Poly)
    (hs24 : slotPtr.toNat + 24 ≤ 2 ^ 64) (hn1 : 1 ≤ p.coefficients.length)
    (hreq : 2 * p.coefficients.length ≤ MAX_MALLOC_REQ)
    (hne : outPolyPtr ≠ 0#64) (hal : outPolyPtr.toNat % 2 = 0)
    (hbnd : outPolyPtr.toNat + 2 * p.coefficients.length ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 p.coefficients.length) ∗
      ptsToU64 (slotPtr + 8#64) .full outPolyPtr ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 p.coefficients.length) ∗
      ptsTo outPolyPtr .full (gf16ListLeBytes p.coefficients) ∗
      block outPolyPtr (2 * p.coefficients.length)) ⊢
    OptPolyOwn block slotPtr (some p) := by
  let n := p.coefficients.length
  unfold OptPolyOwn PolyOwn SpqrFlatVecOwn
  have hlen_bs : (gf16ListLeBytes p.coefficients).length = n * 2 := gf16ListLeBytes_length p.coefficients
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ outPolyPtr)
  simp only [show (gf16ListLeBytes p.coefficients).length / 2 = n by rw [hlen_bs]; omega,
    show n ≠ 0 by omega, ↓reduceIte, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero,
    show n * 2 = 2 * n by omega]
  exact pure_sepConj_intro_left
    ⟨hs24, by rw [hlen_bs]; omega, Nat.le_refl n,
     by dsimp [MAX_MALLOC_REQ] at hreq; omega,
     by dsimp [MAX_MALLOC_REQ] at hreq; omega,
     hne, hal, hbnd⟩
    (by dsimp only [n]; sep_perm)

/-! ## 2. Cleanup & Cache-Store Block (`0x500 .. 0x594`) -/

set_option maxHeartbeats 350000 in
theorem interp_cleanup_from_500 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (slotPtr outPolyPtr tmplPtr workPtr ptsPtr : BitVec 64)
    (pts : List Pt) (decPtsNeeded : Nat) (finWorkBs tmplBs : List (BitVec 8))
    (physMid slotsMid physNext slotsNext stackRem : Nat)
    (rest : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hst_dealloc : A.freeStackNeed ≤ stackRem)
    (hn1 : 1 ≤ pts.length) (hreq_n1 : 2 * (pts.length + 1) ≤ A.maxReq)
    (hout_ne : outPolyPtr ≠ 0#64) (hout_align : outPolyPtr.toNat % 2 = 0)
    (hout_bnd : outPolyPtr.toNat + 2 * pts.length ≤ 2 ^ 64)
    (hwork_ne : workPtr ≠ 0#64) (htmpl_ne : tmplPtr ≠ 0#64)
    (hfw_len : finWorkBs.length = 2 * (pts.length + 1))
    (htmpl_len : tmplBs.length = 2 * (pts.length + 1))
    (hphys_next : physNext ≤ physMid) (hslots_next : slotsNext ≤ slotsMid)
    (hx26 : rb_cur.x26 = workPtr) (hx29 : rb_cur.x29 = rb0.sp - 96#64)
    (hsp : rb_cur.sp = rb0.sp - 720#64) (hd8 : loopSaved rb_cur = loopSaved rb0)
    (hcont : ∀ rb_done : MachineRegs,
      rb_done.x19 = slotPtr →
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
            ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗
            OptPolyOwn A.Block slotPtr (some (polyLagrangeInterpVal pts)) ∗
            A.Heap physNext slotsNext ∗ rest))
        postGoal) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x500)
      (ctx ∗ regsOwn rb_cur ∗
        (StackBelow (rb0.sp - 720#64) stackRem ∗
          ptsToUninit (rb0.sp - 720#64) 8 ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x8#64) .full slotPtr ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
          ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
            (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (pts.length + 1))) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
          ptsTo ((rb0.sp - 720#64) + 0x48#64) .full
            (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (pts.length + 1)))) ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 24 ∗
          ptsTo ((rb0.sp - 720#64) + 0x228#64) .full
            (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 outPolyPtr) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x238#64) .full (BitVec.ofNat 64 pts.length) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x240#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x248#64) .full tmplPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x250#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24 ∗
          OptPolyOwn A.Block slotPtr none ∗
          ptsTo outPolyPtr .full (gf16ListLeBytes (polyLagrangeInterpVal pts).coefficients) ∗
          A.Block outPolyPtr (2 * pts.length) ∗
          ptsTo workPtr .full finWorkBs ∗ A.Block workPtr (2 * (pts.length + 1)) ∗
          ptsTo tmplPtr .full tmplBs ∗ A.Block tmplPtr (2 * (pts.length + 1)) ∗
          A.Heap physMid slotsMid ∗ rest))
      postGoal := by
  let n := pts.length
  have hreq_n1_max : 2 * (n + 1) ≤ MAX_MALLOC_REQ := Nat.le_trans hreq_n1 A.maxReq_le
  have hn63 : 2 * (n + 1) < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ, n] at hreq_n1_max ⊢; omega
  have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
  have _hven520 : pl.veneerAt polyDecoderDecodedMsgAtom.id 0x520 = none :=
    hpl.ven_decoded_msg 0x520 (by decide)
  have _hven538 : pl.veneerAt polyDecoderDecodedMsgAtom.id 0x538 = none :=
    hpl.ven_decoded_msg 0x538 (by decide)
  have h48_split :
      ptsTo ((rb0.sp - 720#64) + 0x48#64) .full
        (leBytes64 tmplPtr ++ leBytes64 (BitVec.ofNat 64 (2 * (n + 1)))) =
      (ptsToU64 ((rb0.sp - 720#64) + 0x48#64) .full tmplPtr ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x50#64) .full (BitVec.ofNat 64 (2 * (n + 1)))) := by
    rw [u64_pair_eq, bv_add_ofNat_add]
  have h210_split :
      ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 24 =
      (ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 16 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x220#64) 8) := by
    rw [ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64), bv_add_ofNat_add]
  have hu_w : ptsTo workPtr .full finWorkBs ⊢ |==> ptsToUninit workPtr (2 * (n + 1)) := by
    simpa [hfw_len] using ptsTo_uninit_of_full workPtr finWorkBs
  have hu_t : ptsTo tmplPtr .full tmplBs ⊢ |==> ptsToUninit tmplPtr (2 * (n + 1)) := by
    simpa [htmpl_len] using ptsTo_uninit_of_full tmplPtr tmplBs
  refine bupd_rest
    (StackBelow (rb0.sp - 720#64) stackRem ∗
      ptsToUninit (rb0.sp - 720#64) 8 ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x8#64) .full slotPtr ∗
      ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
      ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
        (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x48#64) .full tmplPtr ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x50#64) .full (BitVec.ofNat 64 (2 * (n + 1))) ∗
      ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 16 ∗
      ptsToUninit ((rb0.sp - 720#64) + 0x220#64) 8 ∗
      ptsTo ((rb0.sp - 720#64) + 0x228#64) .full
        (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x238#64) .full (BitVec.ofNat 64 n) ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x240#64) .full (BitVec.ofNat 64 (n + 1)) ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x248#64) .full tmplPtr ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x250#64) .full (BitVec.ofNat 64 (n + 1)) ∗
      ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24 ∗
      OptPolyOwn A.Block slotPtr none ∗
      ptsTo outPolyPtr .full (gf16ListLeBytes (polyLagrangeInterpVal pts).coefficients) ∗
      A.Block outPolyPtr (2 * n) ∗
      ptsToUninit workPtr (2 * (n + 1)) ∗ A.Block workPtr (2 * (n + 1)) ∗
      ptsToUninit tmplPtr (2 * (n + 1)) ∗ A.Block tmplPtr (2 * (n + 1)) ∗
      A.Heap physMid slotsMid ∗ rest)
    (by
      dsimp only [n] at h48_split ⊢; rw [h48_split, h210_split]
      sep_rw [hu_w, hu_t]
      exact Entails.trans (by sep_perm) (Carbon.bupd_intro _)) ?_
  have hx20_0 : rb_cur.x20 = rb0.x20 := congrArg Prod.fst hd8
  have hx22_0 : rb_cur.x22 = rb0.x22 := congrArg (Prod.fst ∘ Prod.snd) hd8
  have hd8_0 : d8To15 rb_cur = d8To15 rb0 := congrArg (Prod.snd ∘ Prod.snd) hd8
  have hrb_eq : rb_cur = { rb_cur with
      x26 := workPtr, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    clear hd8 hx20_0 hx22_0 hd8_0 hcont; cases rb_cur; dsimp only at hx26 hx29 hsp; subst hx26 hx29 hsp; rfl
  rw [hrb_eq]; clear hrb_eq
  sym_steps to 0x520
  sym_call (A.dealloc_ok workPtr (2 * (n + 1)) physMid slotsMid)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  have hd1 := (d8To15_of_cs hcs1).trans hd8_0
  have hn1_ne0 : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
    intro h0; have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change n + 1 = 0 at ht; omega
  have hlsl_n1 : (BitVec.ofNat 64 (n + 1)) <<< 1 = BitVec.ofNat 64 (2 * (n + 1)) :=
    lsl1_ofNat_eq (by omega)
  sym_steps; sym_branch hbr_cbz528
  · exact False.elim (hn1_ne0 (by simpa using hbr_cbz528))
  · sym_steps to 0x538
    rw [hlsl_n1]
    sym_call (A.dealloc_ok tmplPtr (2 * (n + 1)) (physMid + A.freeRefund (2 * (n + 1))) slotsMid)
    have hcs2 := ‹CalleeSavedPreserved _ _›
    have hd2 := congr (congrArg Prod.mk hx20_0) (congr (congrArg Prod.mk hx22_0) ((d8To15_of_cs hcs2).trans hd1))
    let physAfter := physMid + A.freeRefund (2 * (n + 1)) + A.freeRefund (2 * (n + 1))
    have h240_uninit :
        (ptsToU64 ((rb0.sp - 720#64) + 0x240#64) .full (BitVec.ofNat 64 (n + 1)) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x248#64) .full tmplPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x250#64) .full (BitVec.ofNat 64 (n + 1))) ⊢
        |==> (ptsToUninit ((rb0.sp - 720#64) + 0x240#64) 16 ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x250#64) 8) := by
      have hu1 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x240#64) (leBytes64 (BitVec.ofNat 64 (n + 1)))
      have hu2 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x248#64) (leBytes64 tmplPtr)
      have hu3 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x250#64) (leBytes64 (BitVec.ofNat 64 (n + 1)))
      refine Entails.trans
        (sepConj_mono hu1 (Entails.trans (sepConj_mono hu2 hu3) (bupd_sepConj _ _)))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
      have ha248 : (rb0.sp - 720#64) + 0x248#64 = ((rb0.sp - 720#64) + 0x240#64) + BitVec.ofNat 64 8 := by
        rw [bv_add_ofNat_add]
      change (ptsToUninit ((rb0.sp - 720#64) + 0x240#64) 8 ∗
        (ptsToUninit ((rb0.sp - 720#64) + 0x248#64) 8 ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x250#64) 8)) ⊢ _
      rw [← sepConj_assoc, ha248, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]
      exact Entails.rfl
    dsimp only [OptPolyOwn]
    refine Reaches.assert_pure
      (φ := slotPtr.toNat + 24 ≤ 2 ^ 64)
      (Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ⌜slotPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _)
        (Carbon.sepConj_elim_left _ _))
      fun hslot24 => ?_
    refine bupd_rest
      (StackBelow (rb0.sp - 720#64) stackRem ∗
        ptsToUninit (rb0.sp - 720#64) 8 ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x8#64) .full slotPtr ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
        ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
          (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x48#64) .full tmplPtr ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x50#64) .full (BitVec.ofNat 64 (2 * (n + 1))) ∗
        ptsTo ((rb0.sp - 720#64) + 0x210#64) .full
          (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x220#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo ((rb0.sp - 720#64) + 0x228#64) .full
          (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x238#64) .full (BitVec.ofNat 64 n) ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x240#64) 16 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x250#64) 8 ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24 ∗
        ptsToU64 slotPtr .full vecNoneNicheWord ∗
        ptsToUninit (slotPtr + 8#64) 16 ∗
        ptsTo outPolyPtr .full (gf16ListLeBytes (polyLagrangeInterpVal pts).coefficients) ∗
        A.Block outPolyPtr (2 * n) ∗
        A.Heap physNext slotsNext ∗ rest)
      (by
        rw [leBytes128_pair64]
        have hhm := A.Heap_mono (pa := physAfter) (pa' := physNext)
          (sa := slotsMid) (sa' := slotsNext) (by dsimp [physAfter]; omega) hslots_next
        have hdrop_pure : (⌜slotPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 slotPtr .full vecNoneNicheWord) ⊢
            ptsToU64 slotPtr .full vecNoneNicheWord := Carbon.sepConj_elim_right _ _
        sep_rw [hdrop_pure, hhm, h240_uninit]
        exact Entails.trans (by sep_perm) (Carbon.bupd_intro _)) ?_
    sym_steps to 0x564
    rw [leBytes128_pair64]
    sym_branch hbr_lt564
    · have hslot_uninit :
          (ptsTo slotPtr .full (leBytes64 vecNoneNicheWord) ∗ ptsToUninit (slotPtr + 8#64) 16) ⊢
          |==> (ptsToUninit slotPtr 16 ∗ ptsToUninit (slotPtr + 16#64) 8) := by
        have hu0 := ptsTo_uninit_of_full slotPtr (leBytes64 vecNoneNicheWord)
        refine Entails.trans (sepConj_mono_left _ hu0)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        have ha8 : slotPtr + 8#64 = slotPtr + BitVec.ofNat 64 8 := rfl
        have ha16 : slotPtr + 16#64 = slotPtr + BitVec.ofNat 64 16 := rfl
        change (ptsToUninit slotPtr 8 ∗ ptsToUninit (slotPtr + 8#64) 16) ⊢ _
        rw [ha8, ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64),
          ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64), ← ha16]
        exact Entails.rfl
      refine bupd_rest
        (StackBelow (rb0.sp - 720#64) stackRem ∗
          ptsToUninit (rb0.sp - 720#64) 8 ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x8#64) .full slotPtr ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
          ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
            (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x48#64) .full tmplPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x50#64) .full (BitVec.ofNat 64 (2 * (n + 1))) ∗
          ptsTo ((rb0.sp - 720#64) + 0x210#64) .full
            (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x220#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo ((rb0.sp - 720#64) + 0x228#64) .full
            (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x238#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo ((rb0.sp - 720#64) + 0x240#64) .full
            (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x250#64) .full (BitVec.ofNat 64 n) ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24 ∗
          ptsToUninit slotPtr 16 ∗ ptsToUninit (slotPtr + 16#64) 8 ∗
          ptsTo outPolyPtr .full (gf16ListLeBytes (polyLagrangeInterpVal pts).coefficients) ∗
          A.Block outPolyPtr (2 * n) ∗
          A.Heap physNext slotsNext ∗ rest)
        (by
          sep_rw [hslot_uninit]
          exact Entails.trans (by sep_perm) (Carbon.bupd_intro _)) ?_
      sym_steps to 0x584
      rw [leBytes128_pair64,
        u64_pair_eq slotPtr (BitVec.ofNat 64 n) outPolyPtr]
      sym_steps
      have hn_cmn : BitVec.ofNat 64 n + 1#64 ≠ 0#64 := by
        intro h0; have ht := congrArg BitVec.toNat h0
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
        change n + 1 = 0 at ht; omega
      sym_branch hbr_cmn590
      · exact False.elim (hn_cmn (by simpa using hbr_cmn590))
      · have hrec_sp40 :
            (ptsToUninit (rb0.sp - 720#64) 8 ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x8#64) .full slotPtr ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
              ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
                (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1)))) ⊢
            |==> ptsToUninit (rb0.sp - 720#64) 0x40 := by
          have hu8 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x8#64) (leBytes64 slotPtr)
          have hu30 : ptsTo ((rb0.sp - 720#64) + 0x30#64) .full
              (leBytes64 ptsPtr ++ leBytes64 (BitVec.ofNat 64 (n + 1))) ⊢
              |==> ptsToUninit ((rb0.sp - 720#64) + 0x30#64) 16 :=
            ptsTo_uninit_of_full _ _
          refine Entails.trans
            (sepConj_mono_right _ (Entails.trans
              (sepConj_mono hu8 (Entails.trans (sepConj_mono_right _ hu30) (bupd_frame_l _ _)))
              (bupd_sepConj _ _)))
            (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
          change (ptsToUninit (rb0.sp - 720#64) 8 ∗
            (ptsToUninit ((rb0.sp - 720#64) + 0x8#64) 8 ∗
              (ptsToUninit ((rb0.sp - 720#64) + 0x10#64) 0x20 ∗
                ptsToUninit ((rb0.sp - 720#64) + 0x30#64) 16))) ⊢ _
          have ha30 : (rb0.sp - 720#64) + 0x30#64 = ((rb0.sp - 720#64) + 0x10#64) + BitVec.ofNat 64 0x20 := by
            rw [bv_add_ofNat_add]
          have ha10 : (rb0.sp - 720#64) + 0x10#64 = ((rb0.sp - 720#64) + 0x8#64) + BitVec.ofNat 64 8 := by
            rw [bv_add_ofNat_add]
          rw [ha30, ← ptsToUninit_add (by decide : 0x20 + 16 ≤ 2 ^ 64),
            ha10, ← ptsToUninit_add (by decide : 8 + 0x30 ≤ 2 ^ 64),
            show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            ← ptsToUninit_add (by decide : 8 + 0x38 ≤ 2 ^ 64)]
          exact Entails.rfl
        have hrec_sp48 :
            (ptsToU64 ((rb0.sp - 720#64) + 0x48#64) .full tmplPtr ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x50#64) .full (BitVec.ofNat 64 (2 * (n + 1)))) ⊢
            |==> ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 := by
          have hu48 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x48#64) (leBytes64 tmplPtr)
          have hu50 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x50#64) (leBytes64 (BitVec.ofNat 64 (2 * (n + 1))))
          refine Entails.trans (Entails.trans (sepConj_mono hu48 hu50) (bupd_sepConj _ _)) (bupd_mono ?_)
          have ha50 : (rb0.sp - 720#64) + 0x50#64 = ((rb0.sp - 720#64) + 0x48#64) + BitVec.ofNat 64 8 := by
            rw [bv_add_ofNat_add]
          change (ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 8 ∗ ptsToUninit ((rb0.sp - 720#64) + 0x50#64) 8) ⊢ _
          rw [ha50, ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]; exact Entails.rfl
        have hrec_sp210 :
            (ptsTo ((rb0.sp - 720#64) + 0x210#64) .full
                (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x220#64) .full (BitVec.ofNat 64 n) ∗
              ptsTo ((rb0.sp - 720#64) + 0x228#64) .full
                (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x238#64) .full (BitVec.ofNat 64 n) ∗
              ptsTo ((rb0.sp - 720#64) + 0x240#64) .full
                (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x250#64) .full (BitVec.ofNat 64 n) ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24) ⊢
            |==> ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 := by
          have hu1 : ptsTo ((rb0.sp - 720#64) + 0x210#64) .full
              (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ⊢
              |==> ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 16 := ptsTo_uninit_of_full _ _
          have hu2 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x220#64) (leBytes64 (BitVec.ofNat 64 n))
          have hu3 : ptsTo ((rb0.sp - 720#64) + 0x228#64) .full
              (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ⊢
              |==> ptsToUninit ((rb0.sp - 720#64) + 0x228#64) 16 := ptsTo_uninit_of_full _ _
          have hu4 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x238#64) (leBytes64 (BitVec.ofNat 64 n))
          have hu5 : ptsTo ((rb0.sp - 720#64) + 0x240#64) .full
              (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 outPolyPtr) ⊢
              |==> ptsToUninit ((rb0.sp - 720#64) + 0x240#64) 16 := ptsTo_uninit_of_full _ _
          have hu6 := ptsTo_uninit_of_full ((rb0.sp - 720#64) + 0x250#64) (leBytes64 (BitVec.ofNat 64 n))
          refine Entails.trans
            (sepConj_mono hu1 (Entails.trans (sepConj_mono hu2 (Entails.trans (sepConj_mono hu3
              (Entails.trans (sepConj_mono hu4 (Entails.trans (sepConj_mono hu5
                (Entails.trans (sepConj_mono_left _ hu6) (bupd_frame_r _ _))) (bupd_sepConj _ _)))
                (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _)))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
          change (ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 16 ∗
            (ptsToUninit ((rb0.sp - 720#64) + 0x220#64) 8 ∗
            (ptsToUninit ((rb0.sp - 720#64) + 0x228#64) 16 ∗
            (ptsToUninit ((rb0.sp - 720#64) + 0x238#64) 8 ∗
            (ptsToUninit ((rb0.sp - 720#64) + 0x240#64) 16 ∗
            (ptsToUninit ((rb0.sp - 720#64) + 0x250#64) 8 ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x258#64) 24)))))) ⊢ _
          have ha258 : (rb0.sp - 720#64) + 0x258#64 = ((rb0.sp - 720#64) + 0x250#64) + BitVec.ofNat 64 8 := by rw [bv_add_ofNat_add]
          have ha250 : (rb0.sp - 720#64) + 0x250#64 = ((rb0.sp - 720#64) + 0x240#64) + BitVec.ofNat 64 16 := by rw [bv_add_ofNat_add]
          have ha240 : (rb0.sp - 720#64) + 0x240#64 = ((rb0.sp - 720#64) + 0x238#64) + BitVec.ofNat 64 8 := by rw [bv_add_ofNat_add]
          have ha238 : (rb0.sp - 720#64) + 0x238#64 = ((rb0.sp - 720#64) + 0x228#64) + BitVec.ofNat 64 16 := by rw [bv_add_ofNat_add]
          have ha228 : (rb0.sp - 720#64) + 0x228#64 = ((rb0.sp - 720#64) + 0x220#64) + BitVec.ofNat 64 8 := by rw [bv_add_ofNat_add]
          have ha220 : (rb0.sp - 720#64) + 0x220#64 = ((rb0.sp - 720#64) + 0x210#64) + BitVec.ofNat 64 16 := by rw [bv_add_ofNat_add]
          rw [ha258, ← ptsToUninit_add (by decide : 8 + 24 ≤ 2 ^ 64),
            ha250, ← ptsToUninit_add (by decide : 16 + 32 ≤ 2 ^ 64),
            ha240, ← ptsToUninit_add (by decide : 8 + 48 ≤ 2 ^ 64),
            ha238, ← ptsToUninit_add (by decide : 16 + 56 ≤ 2 ^ 64),
            ha228, ← ptsToUninit_add (by decide : 8 + 72 ≤ 2 ^ 64),
            ha220, ← ptsToUninit_add (by decide : 16 + 80 ≤ 2 ^ 64)]
          exact Entails.rfl
        have hlen_interp : (polyLagrangeInterpVal pts).coefficients.length = n :=
          polyLagrangeInterpVal_length hn1
        have hpack_opt := pack_optPolyOwn_some A.Block slotPtr outPolyPtr (polyLagrangeInterpVal pts)
          hslot24 (by rw [hlen_interp]; exact hn1)
          (by rw [hlen_interp]; dsimp [MAX_MALLOC_REQ, n] at hreq_n1_max ⊢; omega)
          hout_ne hout_align (by rw [hlen_interp]; exact hout_bnd)
        rw [hlen_interp] at hpack_opt
        refine bupd_rest
          (StackBelow (rb0.sp - 720#64) stackRem ∗
            ptsToUninit (rb0.sp - 720#64) 0x40 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 decPtsNeeded) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗
            OptPolyOwn A.Block slotPtr (some (polyLagrangeInterpVal pts)) ∗
            A.Heap physNext slotsNext ∗ rest)
          (by
            unfold ptsToU64 at hrec_sp40 hrec_sp48 hrec_sp210 hpack_opt ⊢
            sep_rw [hpack_opt, hrec_sp40, hrec_sp48, hrec_sp210]
            exact Entails.trans (by sep_perm) (Carbon.bupd_intro _)) ?_
        exact hcont _ rfl rfl rfl rfl rfl rfl hd2

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterpClean
