/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::into_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb`)

Proves the `0-sorry` `AbiCallOk` (`Reaches`) contract for
`spqr::encoding::polynomial::PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_mono_right sepConj_mono_left
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
  bupd_mono bupd_sepConj
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  Pt PolyDecoder
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  SortedSetSliceOwn PolyDecoderOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderIntoPbAtom dropGlueSortedSet16Atom
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  bupd_rest callee_saved_regs_eq dealloc_noRefund_of_mallocng
)
open LibsignalBinary.Proofs.Spqr.PolyDrop (
  drop_glue_sorted_set16_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen intoPbPhysCost intoPbSlotsCost intoPbPhysCost_eq_gen intoPbSlotsCost_eq_gen
  decIntoPbReqs DecIntoPbPlacement
  mono_rest reaches_contradict_false
  leBytes128_pair64 leBytes64_pair32 leBytes64_u8_pad7
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop (
  dec_outer_bucket_loop_unified ptrOfNeZero d8To15_of_cs cs_of_d8To15
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

export LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbPhysCost intoPbSlotsCost decIntoPbReqs DecIntoPbPlacement
)

/-! ## 1. Top-Level `PolyDecoder::into_pb` Contract (`polyDecoderIntoPbAtom`) -/

/-- Parametric AAPCS64/Rust contract for `PolyDecoder::into_pb(self) -> pqrpb::PolynomialDecoder`
(`polyDecoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyDecoderIntoPbUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 160 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      (∀ s ∈ dec.pts, s.vec.length * 4 ≤ maxReq) ∧
      allocPhys 384 + intoPbCostGen allocPhys (decIntoPbReqs dec.pts) ≤ physAvail ∧
      allocSlots 384 + intoPbCostGen allocSlots (decIntoPbReqs dec.pts) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x28 ∗
    PolyDecoderOwn Block selfPtr .full dec ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyDecoderOwn Block outPtr .full dec.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    Heap (physAvail - (allocPhys 384 + intoPbCostGen allocPhys (decIntoPbReqs dec.pts)))
      (slotsAvail - (allocSlots 384 + intoPbCostGen allocSlots (decIntoPbReqs dec.pts)))

/-- AAPCS64/Rust contract for `PolyDecoder::into_pb(self) -> pqrpb::PolynomialDecoder`
(`polyDecoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyDecoderIntoPbSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 160 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      (∀ s ∈ dec.pts, s.vec.length * 4 ≤ MAX_MALLOC_REQ) ∧
      mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts) ≤ physAvail ∧
      mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x28 ∗
    PolyDecoderOwn m.Block selfPtr .full dec ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyDecoderOwn m.Block outPtr .full dec.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    m.Heap (physAvail - (mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts)))
      (slotsAvail - (mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts)))

theorem polyDecoderIntoPbSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) :
    (polyDecoderIntoPbSpec m outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem polyDecoderIntoPbSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat) :
    (polyDecoderIntoPbSpec m outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
/-- Atom-level `AbiCallOk` for `PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`). -/
theorem poly_decoder_into_pb_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (h384 : 384 ≤ maxReq)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
        outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [polyDecoderIntoPbUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hout_bnd, hmax, hphys, hslots⟩ => ?_
  subst hx0 hx1
  set outPtr := rb.x0
  set selfPtr := rb.x1
  let postPhys := physAvail - (allocPhys 384 + intoPbCostGen allocPhys (decIntoPbReqs dec.pts))
  let postSlots := slotsAvail - (allocSlots 384 + intoPbCostGen allocSlots (decIntoPbReqs dec.pts))
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (160 + max allocSN (32 + deallocSN)) ∗
      (ProtoPolyDecoderOwn Block outPtr .full dec.intoPb ∗
        ptsToUninit selfPtr 0x190 ∗
        Heap postPhys postSlots)
  have hfront :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (160 + max allocSN (32 + deallocSN)) ∗
        (ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn Block selfPtr .full dec ∗
          Heap physAvail slotsAvail)) =
      (PolyDecoderOwn Block selfPtr .full dec ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (160 + max allocSN (32 + deallocSN)) ∗
          ptsToUninit outPtr 0x28 ∗ Heap physAvail slotsAvail)) := by
    sep_perm
  rw [hfront]; clear hfront
  unfold PolyDecoderOwn
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun decPad => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hself_bnd, hpts_len16, hptsNeeded64, hdecPad7⟩ => ?_
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (160 + max allocSN (32 + deallocSN)) ∗
      ptsToUninit outPtr 0x28 ∗
      SortedSetSliceOwn Block selfPtr .full dec.pts ∗
      ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 (selfPtr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo (selfPtr + 0x189#64) .full decPad ∗
      Heap physAvail slotsAvail)
    (by sep_perm) ?_
  have hven30 : pl.veneerAt polyDecoderIntoPbAtom.id 0x30 = none := hpl.ven_dec_into_pb 0x30 (by decide)
  have hven3c : pl.veneerAt polyDecoderIntoPbAtom.id 0x3c = none := hpl.ven_dec_into_pb 0x3c (by decide)
  have hvena4 : pl.veneerAt polyDecoderIntoPbAtom.id 0xa4 = none := hpl.ven_dec_into_pb 0xa4 (by decide)
  have hvenb0 : pl.veneerAt polyDecoderIntoPbAtom.id 0xb0 = none := hpl.ven_dec_into_pb 0xb0 (by decide)
  have hven15c : pl.veneerAt polyDecoderIntoPbAtom.id 0x15c = none := hpl.ven_dec_into_pb 0x15c (by decide)
  sym_stack_alloc 160
  rw [Nat.add_sub_cancel_left]
  let spFrame : BitVec 64 := rb.sp - 160#64
  have hsp_frame : spFrame.toNat % 16 = 0 := by
    dsimp only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 160) % 16 = 0
    omega
  have hsp_scratch_bnd : (spFrame + 0x28#64).toNat + 24 ≤ 2 ^ 64 := by
    have hlt := rb.sp.isLt
    dsimp only [spFrame]
    have hsub : (rb.sp - 160#64).toNat = rb.sp.toNat - 160 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
    rw [BitVec.toNat_add, hsub, show (0x28#64 : BitVec 64).toNat = 40 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  sym_steps
  sym_call hshim_ok
  have hcs0 := ‹CalleeSavedPreserved _ _›
  sym_steps
  have halloc384_pre :
      1 ≤ (384#64 : BitVec 64).toNat ∧
        (384#64 : BitVec 64).toNat ≤ maxReq ∧
        (8#64 : BitVec 64).toNat ≤ 16 ∧
        (8#64 : BitVec 64).toNat ≤ (384#64 : BitVec 64).toNat ∧
        allocPhys (384#64 : BitVec 64).toNat ≤ physAvail ∧
        allocSlots (384#64 : BitVec 64).toNat ≤ slotsAvail := by
    change 1 ≤ 384 ∧ 384 ≤ maxReq ∧ 8 ≤ 16 ∧ 8 ≤ 384 ∧
      allocPhys 384 ≤ physAvail ∧ allocSlots 384 ≤ slotsAvail
    exact ⟨by decide, h384, by decide, by decide,
      by omega, by omega⟩
  have halloc0 := halloc_ok physAvail slotsAvail
  sym_call halloc0
  have hcs1 := ‹CalleeSavedPreserved _ _›
  sym_branch hcbz_outer
  · simp only [beq_iff_eq] at hcbz_outer
    simp only [hcbz_outer, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · refine reaches_pure_4th fun ⟨hne_out, hal16_out, _huva_out, hbnd_out⟩ => ?_
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 384#64)).toNat = 384 from rfl] at hbnd_out ⊢
    let outerBuf := ptrOfNeZero hne_out
    have hal8_out : outerBuf.toNat % 8 = 0 := by dsimp only [outerBuf, ptrOfNeZero]; omega
    sym_steps to 0x94
    obtain ⟨s0, rest15, hpts_cons⟩ : ∃ s0 rest15, dec.pts = s0 :: rest15 := by
      cases h : dec.pts with
      | nil => simp [h] at hpts_len16
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hrest15_len : 0 + rest15.length + 1 = 16 := by
      rw [hpts_cons, List.length_cons] at hpts_len16; omega
    have hmax_cons : ∀ b ∈ (s0 :: rest15), b.vec.length * 4 ≤ maxReq := by
      rwa [← hpts_cons]
    have hphys_rem :
        intoPbCostGen allocPhys (decIntoPbReqs (s0 :: rest15)) ≤ physAvail - allocPhys 384 := by
      rw [← hpts_cons]; omega
    have hslots_rem :
        intoPbCostGen allocSlots (decIntoPbReqs (s0 :: rest15)) ≤ slotsAvail - allocSlots 384 := by
      rw [← hpts_cons]; omega
    let stackSavedDec : SepProp :=
      ptsTo (spFrame + 0x40#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsToU64 (spFrame + 0x50#64) .full rb.x27 ∗
      ptsToUninit (spFrame + 0x58#64) 8 ∗
      ptsTo (spFrame + 0x60#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo (spFrame + 0x70#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (spFrame + 0x80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (spFrame + 0x90#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
    let isCompByte : BitVec 8 := if dec.isComplete then 1#8 else 0#8
    have htrunc_pts :
        (BitVec.ofNat 64 dec.ptsNeeded).truncate 32 = BitVec.ofNat 32 dec.ptsNeeded := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have htrunc_comp : (isCompByte.zeroExtend 64).truncate 8 = isCompByte := by
      dsimp only [isCompByte]; split <;> rfl
    refine mono_rest
      (dec_outer_bucket_loop_unified Heap Block maxReq allocPhys allocSlots selfPtr outPtr outerBuf spFrame allocSN
        (max allocSN (32 + deallocSN))
        postGoal hvena4 hvenb0 hcode hshim_ok halloc_ok
        (Nat.le_max_left _ _) hbnd_out hsp_frame hsp_scratch_bnd
        rest15 s0 0 (physAvail - allocPhys 384) (slotsAvail - allocSlots 384)
        (ptsTo (spFrame + 0x18#64) .full
            (leBytes32 (BitVec.ofNat 32 dec.ptsNeeded) ++ leBytes32 16#32) ∗
          ptsToU8 (spFrame + 0x20#64) .full isCompByte ∗
          ptsToUninit (spFrame + 0x21#64) 7 ∗
          stackSavedDec ∗
          ptsToUninit outPtr 0x28 ∗
          ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗
          ptsTo (selfPtr + 0x189#64) .full decPad ∗
          Block outerBuf 384)
        _
        hrest15_len hmax_cons hphys_rem hslots_rem
        rfl rfl rfl rfl rfl rfl rfl ?_)
      (by
        dsimp only [stackSavedDec, spFrame, isCompByte, outerBuf, ptrOfNeZero]
        have hu31 : ptsToUninit (rb.sp - 160#64 + 32#64 + 1#64) 31 =
            (ptsToUninit (rb.sp - 160#64 + 0x21#64) 7 ∗
              ptsToUninit (rb.sp - 160#64 + 0x28#64) 24) := by
          rw [show (31 : Nat) = 7 + 24 from rfl, ptsToUninit_add (by decide : 7 + 24 ≤ 2 ^ 64)]
          simp only [BitVec.add_assoc]; rfl
        rw [hu31, hpts_cons, show (rest15.length + 1) * 24 = 384 by omega]
        simp only [Nat.zero_mul, BitVec.add_zero, BitVec.add_assoc]
        rw [htrunc_pts, htrunc_comp]
        unfold ptsToU8 ptsToU64
        sep_perm)
    intro rb148 hcs148
    have hd0 := d8To15_of_cs hcs0
    have hd1 := d8To15_of_cs hcs1
    have hd148 := d8To15_of_cs hcs148
    have hcs_rb148 : CalleeSavedPreserved
        { rb with
          x19 := rb148.x19, x20 := rb148.x20, x21 := rb148.x21, x22 := rb148.x22,
          x23 := rb148.x23, x24 := rb148.x24, x25 := rb148.x25, x26 := rb148.x26,
          x27 := rb148.x27, x29 := rb148.x29, sp := rb148.sp }
        rb148 :=
      cs_of_d8To15 (hd148.trans (hd1.trans hd0)) (hx28 := hcs148.x28_eq)
    rw [← callee_saved_regs_eq hcs148, ← hpts_cons]
    simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_sub]
    have hmat_pull :
        (ctx ∗ regsOwn { rb148 with
            x19 := selfPtr, x20 := outPtr,
            x22 := 16#64, x23 := 24#64, x24 := 1#64, x28 := rb.x28,
            x29 := spFrame + 0x40#64, sp := spFrame } ∗
          StackBelow spFrame (max allocSN (32 + deallocSN)) ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
          ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗
          ptsToUninit (spFrame + 0x28#64) 24 ∗
          SortedSetSliceOwn Block selfPtr .full dec.pts ∗
          SpqrByteVecSliceOwn Block outerBuf .full
            (dec.pts.map (fun b => b.vec.flatMap Pt.serialize)) ∗
          Heap postPhys postSlots ∗
          (ptsTo (spFrame + 0x18#64) .full
              (leBytes32 (BitVec.ofNat 32 dec.ptsNeeded) ++ leBytes32 16#32) ∗
            ptsToU8 (spFrame + 0x20#64) .full isCompByte ∗
            ptsToUninit (spFrame + 0x21#64) 7 ∗
            stackSavedDec ∗
            ptsToUninit outPtr 0x28 ∗
            ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗
            ptsTo (selfPtr + 0x189#64) .full decPad ∗
            Block outerBuf 384)) =
        (ptsToUninit (spFrame + 0x21#64) 7 ∗
          (ctx ∗ regsOwn { rb148 with
              x19 := selfPtr, x20 := outPtr,
              x22 := 16#64, x23 := 24#64, x24 := 1#64, x28 := rb.x28,
              x29 := spFrame + 0x40#64, sp := spFrame } ∗
            StackBelow spFrame (max allocSN (32 + deallocSN)) ∗
            ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
            ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗
            ptsTo (spFrame + 0x18#64) .full
              (leBytes32 (BitVec.ofNat 32 dec.ptsNeeded) ++ leBytes32 16#32) ∗
            ptsToU8 (spFrame + 0x20#64) .full isCompByte ∗
            ptsToUninit (spFrame + 0x28#64) 24 ∗
            stackSavedDec ∗
            ptsToUninit outPtr 0x28 ∗
            SortedSetSliceOwn Block selfPtr .full dec.pts ∗
            ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗
            ptsTo (selfPtr + 0x189#64) .full decPad ∗
            SpqrByteVecSliceOwn Block outerBuf .full
              (dec.pts.map (fun b => b.vec.flatMap Pt.serialize)) ∗
            Block outerBuf 384 ∗
            Heap postPhys postSlots)) := by
      dsimp only [postPhys, postSlots]; sep_perm
    rw [hmat_pull]; clear hmat_pull
    refine Reaches.materialize_uninit (spFrame + 0x21#64) 7 fun pad7 hpad7 => ?_
    obtain ⟨wTail, hwTail⟩ := leBytes64_u8_pad7 isCompByte pad7 hpad7
    let q0Val : BitVec 128 := outerBuf ++ 16#64
    let q1Val : BitVec 128 := ((16#32 : BitVec 32) ++ BitVec.ofNat 32 dec.ptsNeeded) ++ 16#64
    have hsp_hdr32 :
        ptsTo spFrame .full (leBytes128 q0Val ++ leBytes128 q1Val) =
          (ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 outerBuf) ∗
            ptsToU64 (spFrame + 0x10#64) .full 16#64 ∗
            ptsTo (spFrame + 0x18#64) .full
              (leBytes32 (BitVec.ofNat 32 dec.ptsNeeded) ++ leBytes32 16#32)) := by
      dsimp only [q0Val, q1Val]
      rw [leBytes128_pair64, leBytes128_pair64, leBytes64_pair32]
      rw [ptsTo_append (by change 16 + 16 ≤ 2 ^ 64; decide),
        show (leBytes64 16#64 ++ leBytes64 outerBuf).length = 16 from rfl,
        show BitVec.ofNat 64 16 = 0x10#64 from rfl]
      congr 1
      rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
        show (leBytes64 16#64).length = 8 from rfl, BitVec.add_assoc]
      rfl
    have hsp_tail8 :
        ptsToU64 (spFrame + 0x20#64) .full wTail =
          (ptsToU8 (spFrame + 0x20#64) .full isCompByte ∗
            ptsTo (spFrame + 0x21#64) .full pad7) := by
      unfold ptsToU64 ptsToU8
      rw [← hwTail]
      change ptsTo (spFrame + 0x20#64) .full ([isCompByte] ++ pad7) = _
      rw [ptsTo_append (by rw [List.length_singleton, hpad7]; decide),
        List.length_singleton, BitVec.add_assoc]
      rfl
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn { rb148 with
          x19 := selfPtr, x20 := outPtr,
          x22 := 16#64, x23 := 24#64, x24 := 1#64, x28 := rb.x28,
          x29 := spFrame + 0x40#64, sp := spFrame } ∗
        StackBelow spFrame (max allocSN (32 + deallocSN)) ∗
        ptsTo spFrame .full (leBytes128 q0Val ++ leBytes128 q1Val) ∗
        ptsToU64 (spFrame + 0x20#64) .full wTail ∗
        ptsToUninit (spFrame + 0x28#64) 24 ∗
        stackSavedDec ∗
        ptsToUninit outPtr 0x28 ∗
        SortedSetSliceOwn Block selfPtr .full dec.pts ∗
        ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗
        ptsTo (selfPtr + 0x189#64) .full decPad ∗
        SpqrByteVecSliceOwn Block outerBuf .full
          (dec.pts.map (fun b => b.vec.flatMap Pt.serialize)) ∗
        Block outerBuf 384 ∗
        Heap postPhys postSlots)
      (by rw [hsp_hdr32, hsp_tail8]; sep_perm) ?_
    sym_steps
    have hdrop16 := drop_glue_sorted_set16_unified_atom_ok Heap Block selfPtr
      dec.pts postPhys postSlots deallocSN hpl.toSpqrDropPlacement
      hcode_drop hdealloc_ok
    sym_call hdrop16
    dsimp only [stackSavedDec, spFrame]
    sym_steps
    refine bupd_rest
      (StackBelow spFrame (max allocSN (32 + deallocSN)) ∗
        ptsTo spFrame .full (leBytes128 q0Val ++ leBytes128 q1Val) ∗
        ptsToU64 (spFrame + 0x20#64) .full wTail ∗
        ptsToUninit (spFrame + 0x28#64) 24 ∗
        ptsTo (spFrame + 0x40#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsToU64 (spFrame + 0x50#64) .full rb.x27 ∗
        ptsToUninit (spFrame + 0x58#64) 8 ∗
        ptsTo (spFrame + 0x60#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (spFrame + 0x70#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (spFrame + 0x80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (spFrame + 0x90#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ProtoPolyDecoderOwn Block outPtr .full dec.intoPb ∗
        ptsToUninit selfPtr 0x190 ∗
        Heap postPhys postSlots) ?_ ?_
    · have hself_tail16 :
          (ptsToU64 (selfPtr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗
            ptsTo (selfPtr + 0x189#64) .full decPad) ⊢
            |==> ptsToUninit (selfPtr + 0x180#64) 16 := by
        obtain ⟨wDecTail, hwDecTail⟩ := leBytes64_u8_pad7 isCompByte decPad hdecPad7
        have h8_eq :
            (ptsToU8 (selfPtr + 0x188#64) .full isCompByte ∗
              ptsTo (selfPtr + 0x189#64) .full decPad) =
            ptsToU64 (selfPtr + 0x188#64) .full wDecTail := by
          unfold ptsToU64 ptsToU8
          rw [← hwDecTail]
          change _ = ptsTo (selfPtr + 0x188#64) .full ([isCompByte] ++ decPad)
          rw [ptsTo_append (by rw [List.length_singleton, hdecPad7]; decide),
            List.length_singleton, BitVec.add_assoc]
          rfl
        rw [h8_eq]
        have hu0 := ptsTo_uninit_of_full (selfPtr + 0x180#64) (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))
        have hu1 := ptsTo_uninit_of_full (selfPtr + 0x188#64) (leBytes64 wDecTail)
        refine Entails.trans (Entails.trans (sepConj_mono_left _ hu0)
          (Entails.trans (sepConj_mono_right _ hu1) (bupd_sepConj _ _))) (bupd_mono ?_)
        have ha188 : selfPtr + 0x188#64 = (selfPtr + 0x180#64) + BitVec.ofNat 64 8 := by
          rw [BitVec.add_assoc]; rfl
        rw [ha188, show (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)).length = 8 from rfl,
          show (leBytes64 wDecTail).length = 8 from rfl,
          ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64)]
        exact Entails.rfl
      have hout_hdr32 :
          ptsTo outPtr .full (leBytes128 q0Val ++ leBytes128 q1Val) =
            (ptsToU64 outPtr .full 16#64 ∗
              ptsToU64 (outPtr + 8#64) .full outerBuf ∗
              ptsToU64 (outPtr + 16#64) .full 16#64 ∗
              ptsToU32 (outPtr + 0x18#64) .full (BitVec.ofNat 32 dec.ptsNeeded) ∗
              ptsToU32 (outPtr + 0x1c#64) .full 16#32) := by
        dsimp only [q0Val, q1Val]
        rw [leBytes128_pair64, leBytes128_pair64, leBytes64_pair32]
        rw [ptsTo_append (by change 16 + 16 ≤ 2 ^ 64; decide),
          show (leBytes64 16#64 ++ leBytes64 outerBuf).length = 16 from rfl,
          show BitVec.ofNat 64 16 = 16#64 from rfl]
        unfold ptsToU64 ptsToU32
        rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
          ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
          ptsTo_append (by change 4 + 4 ≤ 2 ^ 64; decide)]
        simp only [BitVec.add_assoc, sepConj_assoc]
        rfl
      have hout_tail8 :
          ptsToU64 (outPtr + 0x20#64) .full wTail =
            (ptsToU8 (outPtr + 0x20#64) .full isCompByte ∗
              ptsTo (outPtr + 0x21#64) .full pad7) := by
        unfold ptsToU64 ptsToU8
        rw [← hwTail]
        change ptsTo (outPtr + 0x20#64) .full ([isCompByte] ++ pad7) = _
        rw [ptsTo_append (by rw [List.length_singleton, hpad7]; decide),
          List.length_singleton, BitVec.add_assoc]
        rfl
      have hproto_fold :
          (ptsTo outPtr .full (leBytes128 q0Val ++ leBytes128 q1Val) ∗
            ptsToU64 (outPtr + 0x20#64) .full wTail ∗
            SpqrByteVecSliceOwn Block outerBuf .full
              (dec.pts.map (fun b => b.vec.flatMap Pt.serialize)) ∗
            Block outerBuf 384) ⊢
            ProtoPolyDecoderOwn Block outPtr .full dec.intoPb := by
        rw [hout_hdr32, hout_tail8]
        unfold ProtoPolyDecoderOwn PolyDecoder.intoPb SpqrNestedByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ pad7)
        refine pure_sepConj_intro_left ⟨hout_bnd, hpad7⟩ ?_
        have hnested :
            (ptsToU64 outPtr .full 16#64 ∗
              ptsToU64 (outPtr + 8#64) .full outerBuf ∗
              ptsToU64 (outPtr + 16#64) .full 16#64 ∗
              SpqrByteVecSliceOwn Block outerBuf .full
                (dec.pts.map (fun b => b.vec.flatMap Pt.serialize)) ∗
              Block outerBuf 384) ⊢
            (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
              ⌜outPtr.toNat + 24 ≤ 2 ^ 64 ∧
                (dec.pts.map (fun s => s.vec.flatMap Pt.serialize)).length ≤ cap ∧
                cap * 24 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
                bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
              ptsToU64 outPtr .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (outPtr + 8#64) .full bufPtr ∗
              ptsToU64 (outPtr + 16#64) .full
                (BitVec.ofNat 64 (dec.pts.map (fun s => s.vec.flatMap Pt.serialize)).length) ∗
              (if cap = 0 then emp
               else SpqrByteVecSliceOwn Block bufPtr .full
                   (dec.pts.map (fun s => s.vec.flatMap Pt.serialize)) ∗
                 (if Carbon.Dfrac.full = .full then
                   ptsToUninit
                     (bufPtr + BitVec.ofNat 64 ((dec.pts.map (fun s => s.vec.flatMap Pt.serialize)).length * 24))
                     ((cap - (dec.pts.map (fun s => s.vec.flatMap Pt.serialize)).length) * 24) ∗
                   Block bufPtr (cap * 24)
                  else emp))) := by
          refine Entails.trans ?_ (sepExists_intro _ 16)
          refine Entails.trans ?_ (sepExists_intro _ outerBuf)
          simp only [List.length_map, hpts_len16, show (16 : Nat) ≠ 0 by decide, ↓reduceIte,
            Nat.sub_self, Nat.zero_mul, show 16 * 24 = 384 from rfl,
            ptsToUninit_zero, emp_sepConj]
          refine pure_sepConj_intro_left
            ⟨by omega, Nat.le_refl 16, by decide, hne_out, hal8_out, hbnd_out⟩
            (by sep_perm)
        dsimp only [isCompByte]
        sep_rw [hnested]
        sep_perm
      dsimp only [spFrame]
      rw [show ptsToUninit selfPtr 0x190 =
          (ptsToUninit selfPtr 384 ∗ ptsToUninit (selfPtr + 0x180#64) 16) from
        ptsToUninit_add (by decide : 384 + 16 ≤ 2 ^ 64)]
      sep_rw [hproto_fold, hself_tail16]
      sep_frame
    · cases hcs_rb148
      dsimp only [postGoal, spFrame]
      sym_stack_free
      sym_ret

/-- `AllocIface`-parameterized `PolyDecoder::into_pb` contract. -/
theorem poly_decoder_into_pb_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail : Nat)
    (h384 : 384 ≤ A.maxReq)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        outPtr selfPtr dec physAvail slotsAvail A.allocStackNeed A.freeStackNeed) :=
  poly_decoder_into_pb_unified_atom_ok A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
    outPtr selfPtr dec physAvail slotsAvail A.allocStackNeed A.freeStackNeed
    h384 hpl hcode hcode_drop hshim_ok A.alloc_ok A.dealloc_noRefund_ok

/-- Atom-level `AbiCallOk` for `PolyDecoder::into_pb` (`polyDecoderIntoPbAtom`). -/
theorem poly_decoder_into_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (hpl : DecIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbSpec m outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN) := by
  have h := poly_decoder_into_pb_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN
    (by dsimp [MAX_MALLOC_REQ]; decide) hpl hcode hcode_drop hshim_ok halloc_ok
    (dealloc_noRefund_of_mallocng m hdealloc_ok)
  refine AbiCallOk.conseq
    (spec := polyDecoderIntoPbUnifiedSpec m.Heap m.Block MAX_MALLOC_REQ
      mallocPhysCost mallocSlotsCost outPtr selfPtr dec physAvail slotsAvail allocSN deallocSN)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) h
  · dsimp only [polyDecoderIntoPbSpec, polyDecoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl
  · dsimp only [polyDecoderIntoPbSpec, polyDecoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb
