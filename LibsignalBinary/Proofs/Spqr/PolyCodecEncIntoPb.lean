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
public import LibsignalBinary.Proofs.Spqr.PolyDrop16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbPolys -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbPts -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::into_pb` (`LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb`)

Proves the `0-sorry` `AbiCallOk` (`Reaches`) contract for
`spqr::encoding::polynomial::PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
  bupd_mono bupd_sepConj pers_dup
  ptsTo_append ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_noRelocs roDataAtomLoaded_bounds
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Poly Point PolyEncoder ProtoPolynomialEncoder
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn gf16ListLeBytes
  PointSliceOwn PolySliceOwn PolyEncoderOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderIntoPbAtom dropGluePoly16Atom
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  bupd_rest callee_saved_regs_eq pair_u32_pad4_to_uninit8 dealloc_noRefund_of_mallocng
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (
  drop_glue_poly16_unified_atom_ok
  dropGlueFlat16UnifiedSpec_frameX16 dropGlueFlat16UnifiedSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen intoPbPhysCost intoPbSlotsCost intoPbPhysCost_eq_gen intoPbSlotsCost_eq_gen
  mono_rest reaches_contradict_false leBytes128_pair64 leBytes64_u32_pad4
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPbLoop (
  out_q0_split ptrOfNeZero d8To15_of_cs cs_of_d8To15
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (
  encIntoPbReqs EncIntoPbPlacement Gf16VecSliceOwn gf16SerializeBe
  polySliceOwn_eq_gf16VecSliceOwn pointSliceOwn_eq_gf16VecSliceOwn
  flatVecSliceOwn_eq_gf16VecSliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbPolys (enc_polys_outer_loop_unified)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbPts (enc_pts_outer_loop_unified)
open LibsignalBinary.Generated.Spqr (cst16_off190Atom)

export LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (
  encIntoPbReqs EncIntoPbPlacement
)

attribute [local simp]
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  dropGlueFlat16UnifiedSpec_frameX16 dropGlueFlat16UnifiedSpec_frameX30

/-! ## 1. Shared `0x270 .. 0x2ac` Epilogue & `SpqrNestedByteVecOwn` Folding -/

private theorem fold_nested_cap16 (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8)))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle16 : vecs.length ≤ 16)
    (hne : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0)
    (hbnd : bufPtr.toNat + 384 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 16#64 ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
      SpqrByteVecSliceOwn block bufPtr .full vecs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((16 - vecs.length) * 24) ∗
      block bufPtr 384) ⊢
      SpqrNestedByteVecOwn block hdrPtr .full vecs := by
  unfold SpqrNestedByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 16)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [show (16 : Nat) ≠ 0 by decide, ↓reduceIte, show 16 * 24 = 384 from rfl]
  refine pure_sepConj_intro_left ⟨hhdr, hle16, by decide, hne, hal8, hbnd⟩ (by sep_perm)

private theorem self_reclaim400 (selfPtr : BitVec 64) (disc idx : BitVec 32)
    (pad0 pad1 : List (BitVec 8))
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad0 : pad0.length = 4) (hpad1 : pad1.length = 4) :
    (ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
      ptsToUninit (selfPtr + 8#64) 384 ∗
      ptsToU32 (selfPtr + 0x188#64) .full idx ∗
      ptsTo (selfPtr + 0x18c#64) .full pad1) ⊢
      |==> ptsToUninit selfPtr 0x190 := by
  have hbnd0 : selfPtr.toNat + 8 ≤ 2 ^ 64 := by omega
  have hbnd1 : (selfPtr + 0x188#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x188#64 : BitVec 64).toNat = 392 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have ha18c : selfPtr + 0x18c#64 = (selfPtr + 0x188#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
  have hu0 := pair_u32_pad4_to_uninit8 selfPtr disc pad0 hpad0 hbnd0
  have hu1 := pair_u32_pad4_to_uninit8 (selfPtr + 0x188#64) idx pad1 hpad1 hbnd1
  rw [← ha18c] at hu1
  have hrearr :
      (ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
        ptsToUninit (selfPtr + 8#64) 384 ∗
        ptsToU32 (selfPtr + 0x188#64) .full idx ∗
        ptsTo (selfPtr + 0x18c#64) .full pad1) =
      ((ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0) ∗
        (ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1) ∗
        ptsToUninit (selfPtr + 8#64) 384) := by sep_perm
  rw [hrearr]; clear hrearr
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ hu0)
      (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_left _ hu1)
          (Entails.trans (sepConj_mono_right _ (Carbon.bupd_intro _)) (bupd_sepConj _ _))))
        (bupd_sepConj _ _)))
    (bupd_mono ?_)
  have ha188 : selfPtr + 0x188#64 = (selfPtr + 8#64) + BitVec.ofNat 64 384 := by
    rw [BitVec.add_assoc]; rfl
  have hmid :
      (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 0x188#64) 8 ∗
        ptsToUninit (selfPtr + 8#64) 384) =
      (ptsToUninit selfPtr 8 ∗
        (ptsToUninit (selfPtr + 8#64) 384 ∗ ptsToUninit (selfPtr + 0x188#64) 8)) := by sep_perm
  rw [hmid, ha188, ← ptsToUninit_add (by decide : 384 + 8 ≤ 2 ^ 64),
    show selfPtr + 8#64 = selfPtr + BitVec.ofNat 64 8 from rfl,
    ← ptsToUninit_add (by decide : 8 + (384 + 8) ≤ 2 ^ 64)]
  exact Entails.rfl

private abbrev savedRegs96 (spFrame : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsTo (spFrame + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (spFrame + 0x90#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (spFrame + 0xa0#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (spFrame + 0xb0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (spFrame + 0xc0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (spFrame + 0xd0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

set_option maxHeartbeats 350000 in
private theorem enc_into_pb_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp) (rb rb270 : MachineRegs)
    (outPtr selfPtr bufPts bufPolys : BitVec 64)
    (disc idx : BitVec 32) (pad0 pad1 : List (BitVec 8))
    (srcXss : List (List GF16)) (vecsPts vecsPolys : List (List (BitVec 8)))
    (postPhys postSlots allocSN deallocSN : Nat)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN))
    (hsp_bound : 224 ≤ rb.sp.toNat)
    (hsp_align : rb.sp.toNat % 16 = 0)
    (hout_bnd : outPtr.toNat + 0x38 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpad0 : pad0.length = 4) (hpad1 : pad1.length = 4)
    (hsrc_len : srcXss.length = 16)
    (hpts_le16 : vecsPts.length ≤ 16) (hpolys_le16 : vecsPolys.length ≤ 16)
    (hne_pts : bufPts ≠ 0#64) (hal8_pts : bufPts.toNat % 8 = 0) (hbnd_pts : bufPts.toNat + 384 ≤ 2 ^ 64)
    (hne_polys : bufPolys ≠ 0#64) (hal8_polys : bufPolys.toNat % 8 = 0)
    (hbnd_polys : bufPolys.toNat + 384 ≤ 2 ^ 64)
    (hx19 : rb270.x19 = selfPtr) (hx20 : rb270.x20 = outPtr)
    (hx29 : rb270.x29 = (rb.sp - 224#64) + 0x80#64) (hsp270 : rb270.sp = rb.sp - 224#64)
    (hcs_rb : CalleeSavedPreserved
      { rb with
        x19 := rb270.x19, x20 := rb270.x20, x21 := rb270.x21, x22 := rb270.x22,
        x23 := rb270.x23, x24 := rb270.x24, x25 := rb270.x25, x26 := rb270.x26,
        x27 := rb270.x27, x28 := rb270.x28, x29 := rb270.x29, sp := rb270.sp }
      rb270) :
    let spFrame := rb.sp - 224#64
    let pbOut : ProtoPolynomialEncoder := { idx := idx, pts := vecsPts, polys := vecsPolys }
    Reaches onExit (pl.atomAddr polyEncoderIntoPbAtom.id + BitVec.ofNat 64 0x270)
      (ctx ∗ regsOwn rb270 ∗ StackBelow spFrame (max allocSN (32 + deallocSN)) ∗
        ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
        ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 vecsPts.length) ∗
        ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
        ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
        ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 vecsPolys.length) ∗
        ptsToU32 (spFrame + 0x30#64) .full idx ∗ ptsToUninit (spFrame + 0x34#64) 4 ∗
        ptsToUninit (spFrame + 0x38#64) 24 ∗ ptsToUninit (spFrame + 0x50#64) 24 ∗
        ptsToUninit (spFrame + 0x68#64) 24 ∗ savedRegs96 spFrame rb ∗
        ptsToUninit outPtr 0x38 ∗ ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
        Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss ∗
        ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
        SpqrByteVecSliceOwn Block bufPts .full vecsPts ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (vecsPts.length * 24)) ((16 - vecsPts.length) * 24) ∗
        Block bufPts 384 ∗ SpqrByteVecSliceOwn Block bufPolys .full vecsPolys ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (vecsPolys.length * 24)) ((16 - vecsPolys.length) * 24) ∗
        Block bufPolys 384 ∗ Heap postPhys postSlots)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (224 + max allocSN (32 + deallocSN)) ∗
        (ProtoPolyEncoderOwn Block outPtr .full pbOut ∗
          ptsToUninit selfPtr 0x190 ∗ Heap postPhys postSlots)) := by
  intro spFrame pbOut
  have hrb270 : rb270 = { rb270 with
      x19 := selfPtr, x20 := outPtr, x29 := spFrame + 0x80#64, sp := spFrame } := by
    cases rb270; dsimp only at *; subst hx19 hx20 hx29 hsp270; rfl
  rw [hrb270]; clear hrb270 hx19 hx20 hx29 hsp270
  have hsp_frame : spFrame.toNat % 16 = 0 := by
    dsimp only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 224 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 224) % 16 = 0; omega
  have hven28c : pl.veneerAt polyEncoderIntoPbAtom.id 0x28c = none :=
    hpl.ven_enc_into_pb 0x28c (by decide)
  have hmat_pull :
      (ctx ∗ regsOwn { rb270 with
          x19 := selfPtr, x20 := outPtr, x29 := spFrame + 0x80#64, sp := spFrame } ∗
        StackBelow spFrame (max allocSN (32 + deallocSN)) ∗
        ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
        ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 vecsPts.length) ∗
        ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
        ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
        ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 vecsPolys.length) ∗
        ptsToU32 (spFrame + 0x30#64) .full idx ∗ ptsToUninit (spFrame + 0x34#64) 4 ∗
        ptsToUninit (spFrame + 0x38#64) 24 ∗ ptsToUninit (spFrame + 0x50#64) 24 ∗
        ptsToUninit (spFrame + 0x68#64) 24 ∗ savedRegs96 spFrame rb ∗
        ptsToUninit outPtr 0x38 ∗ ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
        Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss ∗
        ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
        SpqrByteVecSliceOwn Block bufPts .full vecsPts ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (vecsPts.length * 24)) ((16 - vecsPts.length) * 24) ∗
        Block bufPts 384 ∗ SpqrByteVecSliceOwn Block bufPolys .full vecsPolys ∗
        ptsToUninit (bufPolys + BitVec.ofNat 64 (vecsPolys.length * 24)) ((16 - vecsPolys.length) * 24) ∗
        Block bufPolys 384 ∗ Heap postPhys postSlots) =
      (ptsToUninit (spFrame + 0x34#64) 4 ∗
        (ctx ∗ regsOwn { rb270 with
            x19 := selfPtr, x20 := outPtr, x29 := spFrame + 0x80#64, sp := spFrame } ∗
          StackBelow spFrame (max allocSN (32 + deallocSN)) ∗
          ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
          ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 vecsPts.length) ∗
          ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
          ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 vecsPolys.length) ∗
          ptsToU32 (spFrame + 0x30#64) .full idx ∗
          ptsToUninit (spFrame + 0x38#64) 24 ∗ ptsToUninit (spFrame + 0x50#64) 24 ∗
          ptsToUninit (spFrame + 0x68#64) 24 ∗ savedRegs96 spFrame rb ∗
          ptsToUninit outPtr 0x38 ∗ ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
          Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss ∗
          ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
          SpqrByteVecSliceOwn Block bufPts .full vecsPts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (vecsPts.length * 24)) ((16 - vecsPts.length) * 24) ∗
          Block bufPts 384 ∗ SpqrByteVecSliceOwn Block bufPolys .full vecsPolys ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 (vecsPolys.length * 24)) ((16 - vecsPolys.length) * 24) ∗
          Block bufPolys 384 ∗ Heap postPhys postSlots)) := by sep_perm
  rw [hmat_pull]; clear hmat_pull
  refine Reaches.materialize_uninit (spFrame + 0x34#64) 4 fun pad4 hpad4 => ?_
  obtain ⟨wTail, hwTail⟩ := leBytes64_u32_pad4 idx pad4 hpad4
  let q0Val : BitVec 128 := bufPts ++ 16#64
  let q1Val : BitVec 128 := (16#64 : BitVec 64) ++ BitVec.ofNat 64 vecsPts.length
  let q2Val : BitVec 128 := BitVec.ofNat 64 vecsPolys.length ++ bufPolys
  have hsp_hdr32 :
      ptsTo spFrame .full (leBytes128 q0Val ++ leBytes128 q1Val) =
        (ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
          ptsToU64 (spFrame + 0x10#64) .full (BitVec.ofNat 64 vecsPts.length) ∗
          ptsToU64 (spFrame + 0x18#64) .full 16#64) := by
    dsimp only [q0Val, q1Val]; rw [leBytes128_pair64, leBytes128_pair64]
    rw [ptsTo_append (by change 16 + 16 ≤ 2 ^ 64; decide),
      show (leBytes64 16#64 ++ leBytes64 bufPts).length = 16 from rfl,
      show BitVec.ofNat 64 16 = 0x10#64 from rfl]
    congr 1
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
      show (leBytes64 (BitVec.ofNat 64 vecsPts.length)).length = 8 from rfl,
      BitVec.add_assoc]; rfl
  have hsp_q2 :
      ptsTo (spFrame + 0x20#64) .full (leBytes128 q2Val) =
        (ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
          ptsToU64 (spFrame + 0x28#64) .full (BitVec.ofNat 64 vecsPolys.length)) := by
    dsimp only [q2Val]
    rw [out_q0_split (spFrame + 0x20#64) bufPolys (BitVec.ofNat 64 vecsPolys.length)]
    have ha28 : (spFrame + 0x20#64) + 8#64 = spFrame + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha28]
  have hsp_tail8 :
      ptsToU64 (spFrame + 0x30#64) .full wTail =
        (ptsToU32 (spFrame + 0x30#64) .full idx ∗ ptsTo (spFrame + 0x34#64) .full pad4) := by
    unfold ptsToU64 ptsToU32
    rw [← hwTail, ptsTo_append (by rw [show (leBytes32 idx).length = 4 from rfl, hpad4]; decide),
      show (leBytes32 idx).length = 4 from rfl, BitVec.add_assoc]; rfl
  have hmid_bnd : (selfPtr + 8#64).toNat + 384 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn { rb270 with
        x19 := selfPtr, x20 := outPtr, x29 := spFrame + 0x80#64, sp := spFrame } ∗
      StackBelow spFrame (max allocSN (32 + deallocSN)) ∗
      ptsTo spFrame .full (leBytes128 q0Val ++ leBytes128 q1Val) ∗
      ptsTo (spFrame + 0x20#64) .full (leBytes128 q2Val) ∗
      ptsToU64 (spFrame + 0x30#64) .full wTail ∗
      ptsToUninit (spFrame + 0x38#64) 24 ∗ ptsToUninit (spFrame + 0x50#64) 24 ∗
      ptsToUninit (spFrame + 0x68#64) 24 ∗ savedRegs96 spFrame rb ∗
      ptsToUninit outPtr 0x38 ∗ ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
      Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss ∗
      ptsToU32 (selfPtr + 0x188#64) .full idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
      SpqrByteVecSliceOwn Block bufPts .full vecsPts ∗
      ptsToUninit (bufPts + BitVec.ofNat 64 (vecsPts.length * 24)) ((16 - vecsPts.length) * 24) ∗
      Block bufPts 384 ∗ SpqrByteVecSliceOwn Block bufPolys .full vecsPolys ∗
      ptsToUninit (bufPolys + BitVec.ofNat 64 (vecsPolys.length * 24)) ((16 - vecsPolys.length) * 24) ∗
      Block bufPolys 384 ∗ Heap postPhys postSlots)
    (by rw [hsp_hdr32, hsp_q2, hsp_tail8]; sep_perm) ?_
  sym_steps
  rw [← flatVecSliceOwn_eq_gf16VecSliceOwn]
  have hbss16 : (srcXss.map gf16ListLeBytes).length = 16 := by simp [hsrc_len]
  have hdrop16 := drop_glue_poly16_unified_atom_ok Heap Block (selfPtr + 8#64)
    (srcXss.map gf16ListLeBytes) postPhys postSlots deallocSN hpl.toSpqrDropPlacement
    hcode_drop hdealloc_ok
  sym_call hdrop16
  dsimp only [savedRegs96, spFrame]
  sym_steps
  refine bupd_rest
    (StackBelow (rb.sp - 224#64) (max allocSN (32 + deallocSN)) ∗
      ptsTo (rb.sp - 224#64) .full (leBytes128 q0Val ++ leBytes128 q1Val) ∗
      ptsTo ((rb.sp - 224#64) + 0x20#64) .full (leBytes128 q2Val) ∗
      ptsToU64 ((rb.sp - 224#64) + 0x30#64) .full wTail ∗
      ptsToUninit ((rb.sp - 224#64) + 0x38#64) 24 ∗
      ptsToUninit ((rb.sp - 224#64) + 0x50#64) 24 ∗
      ptsToUninit ((rb.sp - 224#64) + 0x68#64) 24 ∗
      savedRegs96 (rb.sp - 224#64) rb ∗
      ProtoPolyEncoderOwn Block outPtr .full pbOut ∗
      ptsToUninit selfPtr 0x190 ∗ Heap postPhys postSlots) ?_ ?_
  · have hout_hdr32 :
        ptsTo outPtr .full (leBytes128 q0Val ++ leBytes128 q1Val) =
          (ptsToU64 outPtr .full 16#64 ∗ ptsToU64 (outPtr + 8#64) .full bufPts ∗
            ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 vecsPts.length) ∗
            ptsToU64 (outPtr + 0x18#64) .full 16#64) := by
      dsimp only [q0Val, q1Val]
      rw [leBytes128_pair64, leBytes128_pair64]
      rw [ptsTo_append (by change 16 + 16 ≤ 2 ^ 64; decide),
        show (leBytes64 16#64 ++ leBytes64 bufPts).length = 16 from rfl,
        show BitVec.ofNat 64 16 = 16#64 from rfl]
      unfold ptsToU64
      rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
        ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
      simp only [BitVec.add_assoc, sepConj_assoc]; rfl
    have hout_q2 :
        ptsTo (outPtr + 0x20#64) .full (leBytes128 q2Val) =
          (ptsToU64 ((outPtr + 0x18#64) + 8#64) .full bufPolys ∗
            ptsToU64 ((outPtr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 vecsPolys.length)) := by
      dsimp only [q2Val]
      rw [out_q0_split (outPtr + 0x20#64) bufPolys (BitVec.ofNat 64 vecsPolys.length)]
      have ha20 : outPtr + 0x20#64 = (outPtr + 0x18#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
      have ha28 : (outPtr + 0x20#64) + 8#64 = (outPtr + 0x18#64) + 16#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [← ha20, ha28]
    have hout_tail8 :
        ptsToU64 (outPtr + 0x30#64) .full wTail =
          (ptsToU32 (outPtr + 0x30#64) .full idx ∗ ptsTo (outPtr + 0x34#64) .full pad4) := by
      unfold ptsToU64 ptsToU32
      rw [← hwTail, ptsTo_append (by rw [show (leBytes32 idx).length = 4 from rfl, hpad4]; decide),
        show (leBytes32 idx).length = 4 from rfl, BitVec.add_assoc]
      rfl
    have hproto_fold :
        (ptsTo outPtr .full (leBytes128 q0Val ++ leBytes128 q1Val) ∗
          ptsTo (outPtr + 0x20#64) .full (leBytes128 q2Val) ∗
          ptsToU64 (outPtr + 0x30#64) .full wTail ∗
          SpqrByteVecSliceOwn Block bufPts .full vecsPts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (vecsPts.length * 24)) ((16 - vecsPts.length) * 24) ∗
          Block bufPts 384 ∗
          SpqrByteVecSliceOwn Block bufPolys .full vecsPolys ∗
          ptsToUninit (bufPolys + BitVec.ofNat 64 (vecsPolys.length * 24)) ((16 - vecsPolys.length) * 24) ∗
          Block bufPolys 384) ⊢
          ProtoPolyEncoderOwn Block outPtr .full pbOut := by
      rw [hout_hdr32, hout_q2, hout_tail8]
      unfold ProtoPolyEncoderOwn
      refine Entails.trans ?_ (sepExists_intro _ pad4)
      refine pure_sepConj_intro_left ⟨hout_bnd, hpad4⟩ ?_
      have hbnd_out18 : (outPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hn_pts := fold_nested_cap16 Block outPtr bufPts vecsPts
        (by omega) hpts_le16 hne_pts hal8_pts hbnd_pts
      have hn_polys := fold_nested_cap16 Block (outPtr + 0x18#64) bufPolys vecsPolys
        hbnd_out18 hpolys_le16 hne_polys hal8_polys hbnd_polys
      dsimp only [pbOut]
      sep_rw [hn_pts, hn_polys]
      sep_perm
    have hself400 := self_reclaim400 selfPtr disc idx pad0 pad1 hself_bnd hpad0 hpad1
    dsimp only [savedRegs96]
    sep_rw [hproto_fold, hself400]
    sep_frame
  · dsimp only [savedRegs96]
    sym_stack_free
    sym_ret

/-! ## 2. Top-Level `PolyEncoder::into_pb` Contract (`polyEncoderIntoPbAtom`) -/

/-- Parametric AAPCS64/Rust contract for `PolyEncoder::into_pb(self) -> pqrpb::PolynomialEncoder`
(`polyEncoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyEncoderIntoPbUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 224 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (∀ r ∈ encIntoPbReqs enc, r ≤ maxReq) ∧
      2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc) ≤ physAvail ∧
      2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x38 ∗
    PolyEncoderOwn Block selfPtr .full enc ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyEncoderOwn Block outPtr .full enc.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    Heap (physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc)))
      (slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc)))

/-- AAPCS64/Rust contract for `PolyEncoder::into_pb(self) -> pqrpb::PolynomialEncoder`
(`polyEncoderIntoPbAtom`): `rb.x0 = outPtr`, `rb.x1 = selfPtr`. -/
@[expose] def polyEncoderIntoPbSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat) : AbiSpec where
  stackNeed := 224 + max allocSN (32 + deallocSN)
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      (∀ r ∈ encIntoPbReqs enc, r ≤ MAX_MALLOC_REQ) ∧
      2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc) ≤ physAvail ∧
      2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x38 ∗
    PolyEncoderOwn m.Block selfPtr .full enc ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoPolyEncoderOwn m.Block outPtr .full enc.intoPb ∗
    ptsToUninit selfPtr 0x190 ∗
    m.Heap (physAvail - (2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc)))
      (slotsAvail - (2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc)))

theorem polyEncoderIntoPbSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat) :
    (polyEncoderIntoPbSpec m outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem polyEncoderIntoPbSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat) :
    (polyEncoderIntoPbSpec m outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
/-- Atom-level `AbiCallOk` for `PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`). -/
theorem poly_encoder_into_pb_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (h384 : 384 ≤ maxReq)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (unifiedRdlAllocSpec Heap Block maxReq allocPhys allocSlots phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbUnifiedSpec Heap Block maxReq allocPhys allocSlots
        outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [polyEncoderIntoPbUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hout_bnd, hmax, hphys, hslots⟩ => ?_
  subst hx0 hx1
  set outPtr := rb.x0
  set selfPtr := rb.x1
  let postPhys := physAvail - (2 * allocPhys 384 + intoPbCostGen allocPhys (encIntoPbReqs enc))
  let postSlots := slotsAvail - (2 * allocSlots 384 + intoPbCostGen allocSlots (encIntoPbReqs enc))
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (224 + max allocSN (32 + deallocSN)) ∗
      (ProtoPolyEncoderOwn Block outPtr .full enc.intoPb ∗
        ptsToUninit selfPtr 0x190 ∗
        Heap postPhys postSlots)
  let disc : BitVec 32 := match enc.s with | .points _ => 0#32 | .polys _ => 1#32
  let srcXss : List (List GF16) :=
    match enc.s with | .points pts => pts.map Point.value | .polys polys => polys.map Poly.coefficients
  have henc_own :
      PolyEncoderOwn Block selfPtr .full enc =
        ∃ₛ pad0 pad1 : List (BitVec 8),
          ⌜selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4⌝ ∗
          ptsTo (selfPtr + 4#64) .full pad0 ∗
          ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
          ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
          ⌜srcXss.length = 16⌝ ∗
          ptsToU32 selfPtr .full disc ∗
          Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss := by
    unfold PolyEncoderOwn
    dsimp only [disc, srcXss]
    cases enc.s with
    | points pts => dsimp only; simp only [pointSliceOwn_eq_gf16VecSliceOwn, List.length_map]
    | polys polys => dsimp only; simp only [polySliceOwn_eq_gf16VecSliceOwn, List.length_map]
  rw [henc_own]; clear henc_own
  have hpull_enc :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (224 + max allocSN (32 + deallocSN)) ∗
        (ptsToUninit outPtr 0x38 ∗
          (∃ₛ pad0 pad1 : List (BitVec 8),
            ⌜selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4⌝ ∗
            ptsTo (selfPtr + 4#64) .full pad0 ∗
            ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
            ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
            ⌜srcXss.length = 16⌝ ∗
            ptsToU32 selfPtr .full disc ∗
            Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss) ∗
          Heap physAvail slotsAvail)) =
      ((∃ₛ pad0 pad1 : List (BitVec 8),
          ⌜selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4⌝ ∗
          ptsTo (selfPtr + 4#64) .full pad0 ∗
          ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
          ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
          ⌜srcXss.length = 16⌝ ∗
          ptsToU32 selfPtr .full disc ∗
          Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (224 + max allocSN (32 + deallocSN)) ∗
          ptsToUninit outPtr 0x38 ∗ Heap physAvail slotsAvail)) := by sep_perm
  rw [hpull_enc]; clear hpull_enc
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad1 => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4⌝ ∗
      (⌜srcXss.length = 16⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (224 + max allocSN (32 + deallocSN)) ∗
          ptsToUninit outPtr 0x38 ∗
          ptsToU32 selfPtr .full disc ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
          Gf16VecSliceOwn Block (selfPtr + 8#64) srcXss ∗
          ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
          Heap physAvail slotsAvail))) ?_
  refine Reaches.pure_left fun ⟨hself_bnd, hpad0, hpad1⟩ => ?_
  refine Reaches.pure_left fun hsrc_len16 => ?_
  have hven2c := hpl.ven_enc_into_pb 0x2c (by decide)
  have hven38 := hpl.ven_enc_into_pb 0x38 (by decide)
  have hven44 := hpl.ven_enc_into_pb 0x44 (by decide)
  have hven50 := hpl.ven_enc_into_pb 0x50 (by decide)
  have hvend8 := hpl.ven_enc_into_pb 0xd8 (by decide)
  have hvene4 := hpl.ven_enc_into_pb 0xe4 (by decide)
  have hven1dc := hpl.ven_enc_into_pb 0x1dc (by decide)
  have hven1e8 := hpl.ven_enc_into_pb 0x1e8 (by decide)
  sym_stack_alloc 224
  rw [Nat.add_sub_cancel_left]
  let spFrame : BitVec 64 := rb.sp - 224#64
  have hsp_frame : spFrame.toNat % 16 = 0 := by
    dsimp only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 224) % 16 = 0; omega
  have hsp_sub_eq : spFrame.toNat = rb.sp.toNat - 224 := by
    dsimp only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; rfl
  have hsp38_bnd : (spFrame + 0x38#64).toNat + 24 ≤ 2 ^ 64 := by
    have := rb.sp.isLt
    rw [BitVec.toNat_add, hsp_sub_eq, show (0x38#64 : BitVec 64).toNat = 56 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hsp50_bnd : (spFrame + 0x50#64).toNat + 24 ≤ 2 ^ 64 := by
    have := rb.sp.isLt
    rw [BitVec.toNat_add, hsp_sub_eq, show (0x50#64 : BitVec 64).toNat = 80 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hsp68_bnd : (spFrame + 0x68#64).toNat + 24 ≤ 2 ^ 64 := by
    have := rb.sp.isLt
    rw [BitVec.toNat_add, hsp_sub_eq, show (0x68#64 : BitVec 64).toNat = 104 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  let stackSavedEnc : SepProp := savedRegs96 spFrame rb
  have hq10 :
      ptsTo (rb.sp - 224#64 + 0x10#64) .full
          (leBytes128 (word128OfBytesLE cst16_off190Atom.bytes 0)) =
        (ptsToU64 (rb.sp - 224#64 + 0x10#64) .full 0#64 ∗
          ptsToU64 (rb.sp - 224#64 + 0x18#64) .full 16#64) := by
    have h190 : leBytes128 (word128OfBytesLE cst16_off190Atom.bytes 0) =
        leBytes128 ((16#64 : BitVec 64) ++ 0#64) := rfl
    rw [h190, out_q0_split (rb.sp - 224#64 + 0x10#64) 0#64 16#64, BitVec.add_assoc]; rfl
  have hstp20 (bufPolys : BitVec 64) :
      ptsTo (rb.sp - 224#64 + 0x20#64) .full (leBytes64 bufPolys ++ leBytes64 0#64) =
        (ptsToU64 (rb.sp - 224#64 + 0x20#64) .full bufPolys ∗
          ptsToU64 (rb.sp - 224#64 + 0x28#64) .full 0#64) := by
    unfold ptsToU64
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
      show (leBytes64 bufPolys).length = 8 from rfl, BitVec.add_assoc]; rfl
  have huninit72 :
      ptsToUninit (rb.sp - 224#64 + 0x34#64) 76 =
        (ptsToUninit (rb.sp - 224#64 + 0x34#64) 4 ∗ ptsToUninit (rb.sp - 224#64 + 0x38#64) 24 ∗
          ptsToUninit (rb.sp - 224#64 + 0x50#64) 24 ∗ ptsToUninit (rb.sp - 224#64 + 0x68#64) 24) := by
    rw [show (76 : Nat) = 4 + (24 + (24 + 24)) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have halloc0_pre :
      1 ≤ (384#64 : BitVec 64).toNat ∧ (384#64 : BitVec 64).toNat ≤ maxReq ∧
        (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (384#64 : BitVec 64).toNat ∧
        allocPhys (384#64 : BitVec 64).toNat ≤ physAvail ∧
        allocSlots (384#64 : BitVec 64).toNat ≤ slotsAvail := by
    change 1 ≤ 384 ∧ 384 ≤ maxReq ∧ 8 ≤ 16 ∧ 8 ≤ 384 ∧
      allocPhys 384 ≤ physAvail ∧ allocSlots 384 ≤ slotsAvail
    exact ⟨by decide, h384, by decide, by decide, by omega, by omega⟩
  have halloc1_pre :
      1 ≤ (384#64 : BitVec 64).toNat ∧ (384#64 : BitVec 64).toNat ≤ maxReq ∧
        (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (384#64 : BitVec 64).toNat ∧
        allocPhys (384#64 : BitVec 64).toNat ≤ physAvail - allocPhys 384 ∧
        allocSlots (384#64 : BitVec 64).toNat ≤ slotsAvail - allocSlots 384 := by
    change 1 ≤ 384 ∧ 384 ≤ maxReq ∧ 8 ≤ 16 ∧ 8 ≤ 384 ∧
      allocPhys 384 ≤ physAvail - allocPhys 384 ∧
      allocSlots 384 ≤ slotsAvail - allocSlots 384
    exact ⟨by decide, h384, by decide, by decide, by omega, by omega⟩
  obtain ⟨x0, xs15, hxs_cons⟩ : ∃ x0 xs15, srcXss = x0 :: xs15 := by
    cases h : srcXss with
    | nil => simp [h] at hsrc_len16
    | cons a rest_a => exact ⟨a, rest_a, rfl⟩
  have hxs15_len : 0 + xs15.length + 1 = 16 := by
    rw [hxs_cons, List.length_cons] at hsrc_len16; omega
  have hreqs_eq : (x0 :: xs15).map (fun b => b.length * 2) = encIntoPbReqs enc := by
    rw [← hxs_cons]; dsimp only [srcXss, encIntoPbReqs]
    cases enc.s <;> simp [List.map_map]
  have hmax_xs : ∀ b ∈ (x0 :: xs15), b.length * 2 ≤ maxReq := by
    intro b hb; apply hmax; rw [← hreqs_eq]; exact List.mem_map_of_mem hb
  sym_steps; sym_call hshim_ok; have hcs0 := ‹CalleeSavedPreserved _ _›; sym_steps
  sym_call (halloc_ok physAvail slotsAvail); have hcs1 := ‹CalleeSavedPreserved _ _›
  sym_branch hcbz_pts
  · simp only [beq_iff_eq] at hcbz_pts; simp only [hcbz_pts, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · refine reaches_pure_4th fun ⟨hne_pts, hal16_pts, _huva_pts, hbnd_pts⟩ => ?_
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 384#64)).toNat = 384 from rfl] at hbnd_pts ⊢
    let bufPts := ptrOfNeZero hne_pts
    have hal8_pts : bufPts.toNat % 8 = 0 := by dsimp only [bufPts, ptrOfNeZero]; omega
    sym_steps; sym_call hshim_ok; have hcs2 := ‹CalleeSavedPreserved _ _›; sym_steps
    sym_call (halloc_ok (physAvail - allocPhys 384) (slotsAvail - allocSlots 384))
    have hcs3 := ‹CalleeSavedPreserved _ _›
    have hd0 := d8To15_of_cs hcs0; have hd1 := d8To15_of_cs hcs1
    have hd2 := d8To15_of_cs hcs2; have hd3 := d8To15_of_cs hcs3
    have hd_pre := hd3.trans (hd2.trans (hd1.trans hd0))
    sym_branch hcbz_polys
    · simp only [beq_iff_eq] at hcbz_polys; simp only [hcbz_polys, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · refine reaches_pure_4th fun ⟨hne_polys, hal16_polys, _huva_polys, hbnd_polys⟩ => ?_
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 384#64)).toNat = 384 from rfl] at hbnd_polys ⊢
      let bufPolys := ptrOfNeZero hne_polys
      have hal8_polys : bufPolys.toNat % 8 = 0 := by dsimp only [bufPolys, ptrOfNeZero]; omega
      have hro_dup :
          ctx ⊢
            ⌜(pl.atomAddr cst16_off190Atom.id).toNat % (cst16_off190Atom.align.max 1) = 0 ∧
                (pl.atomAddr cst16_off190Atom.id).toNat + cst16_off190Atom.size ≤ 2 ^ 48⌝ ∗
              (ctx ∗ ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes) := by
        refine Entails.trans
          (Q := ctx ∗
            (⌜(pl.atomAddr cst16_off190Atom.id).toNat % (cst16_off190Atom.align.max 1) = 0 ∧
                (pl.atomAddr cst16_off190Atom.id).toNat + cst16_off190Atom.size ≤ 2 ^ 48⌝ ∗
              ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes))
          ?_ (by sep_perm)
        conv_lhs => rw [pers_dup ctx]
        refine sepConj_mono_right _ (Entails.trans hro_190 ?_)
        conv_lhs => rw [pers_dup (RODataAtomLoaded cst16_off190Atom pl)]
        exact Entails.trans (sepConj_mono_left _ (roDataAtomLoaded_bounds cst16_off190Atom pl))
          (sepConj_mono_right _ roDataAtomLoaded_noRelocs)
      refine Reaches.mono_pre (Carbon.sepConj_mono_left _ hro_dup) ?_
      clear hro_dup
      rw [sepConj_assoc]
      refine Reaches.pure_left fun ⟨hro_align, _hro_bnd⟩ => ?_
      have hro_al16 : (pl.atomAddr cst16_off190Atom.id).toNat % 16 = 0 := hro_align
      sym_steps to 0x7c
      dsimp only [disc]
      cases hs : enc.s with
      | points pts =>
        dsimp only
        sym_steps to 0x1cc
        apply mono_rest
        · refine enc_pts_outer_loop_unified Heap Block maxReq allocPhys allocSlots selfPtr outPtr (selfPtr + 8#64) bufPts spFrame allocSN
            (max allocSN (32 + deallocSN)) postGoal hven1dc hven1e8 hcode hshim_ok halloc_ok
            (Nat.le_max_left _ _) hbnd_pts hsp_frame hsp38_bnd
            xs15 x0 0 (physAvail - allocPhys 384 - allocPhys 384)
            (slotsAvail - allocSlots 384 - allocSlots 384)
            (ptsToU64 (spFrame + 0x18#64) .full 16#64 ∗
              ptsToU64 (spFrame + 0x20#64) .full bufPolys ∗
              ptsToU64 (spFrame + 0x28#64) .full 0#64 ∗
              ptsToU32 (spFrame + 0x30#64) .full enc.idx ∗
              ptsToUninit (spFrame + 0x34#64) 4 ∗
              ptsToUninit (spFrame + 0x50#64) 24 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
              stackSavedEnc ∗ ptsToUninit outPtr 0x38 ∗
              ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
              ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
              Block bufPts 384 ∗ ptsToUninit bufPolys 384 ∗ Block bufPolys 384 ∗
              ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes)
            _ hxs15_len hmax_xs (by rw [hreqs_eq]; omega) (by rw [hreqs_eq]; omega)
            rfl rfl rfl rfl rfl rfl rfl rfl ?_
          intro rb270 hcs270
          have hd270 := d8To15_of_cs hcs270
          have hcs_rb : CalleeSavedPreserved
              { rb with
                x19 := rb270.x19, x20 := rb270.x20, x21 := rb270.x21, x22 := rb270.x22,
                x23 := rb270.x23, x24 := rb270.x24, x25 := rb270.x25, x26 := rb270.x26,
                x27 := rb270.x27, x28 := rb270.x28, x29 := rb270.x29, sp := rb270.sp }
              rb270 := cs_of_d8To15 (hd270.trans hd_pre)
          rw [hreqs_eq, ← hxs_cons]
          simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_sub,
            show allocPhys 384 + allocPhys 384 = 2 * allocPhys 384 by omega,
            show allocSlots 384 + allocSlots 384 = 2 * allocSlots 384 by omega]
          have hpb_eq : enc.intoPb =
              { idx := enc.idx, pts := srcXss.map gf16SerializeBe, polys := [] } := by
            dsimp only [srcXss]; simp [PolyEncoder.intoPb, hs, List.map_map, gf16SerializeBe]
          have hep := enc_into_pb_epilogue Heap Block rb rb270
            outPtr selfPtr bufPts bufPolys 0#32 enc.idx pad0 pad1
            srcXss (srcXss.map gf16SerializeBe) []
            postPhys postSlots allocSN deallocSN hpl hcode hcode_drop hdealloc_ok
            hsp_bound hsp hout_bnd hself_bnd hpad0 hpad1
            hsrc_len16 (by simp [hsrc_len16]) (Nat.zero_le 16)
            hne_pts hal8_pts hbnd_pts hne_polys hal8_polys hbnd_polys
            hcs270.x19_eq hcs270.x20_eq hcs270.x29_eq hcs270.sp_eq hcs_rb
          dsimp only [postGoal]; rw [hpb_eq]
          refine mono_rest hep ?_
          dsimp only [stackSavedEnc, spFrame, postPhys, postSlots]
          have hl16 : (srcXss.map gf16SerializeBe).length = 16 := by simp [hsrc_len16]
          rw [hl16]
          simp only [SpqrByteVecSliceOwn, List.length_nil, Nat.sub_self, Nat.sub_zero,
            Nat.zero_mul, BitVec.add_zero, ptsToUninit_zero, emp_sepConj,
            show 16 * 24 = 384 from rfl]
          sep_cancel
        · dsimp only [stackSavedEnc, savedRegs96, spFrame, bufPts, bufPolys, ptrOfNeZero]
          rw [hxs_cons, show (xs15.length + 1) * 24 = 384 by omega,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) = 16#64 from rfl,
            hq10, hstp20 _, huninit72]
          simp only [Nat.zero_mul, BitVec.add_zero, BitVec.add_assoc]
          unfold ptsToU64 ptsToU32
          sep_perm
      | polys polys =>
        dsimp only
        sym_steps to 0xc4
        apply mono_rest
        · refine enc_polys_outer_loop_unified Heap Block maxReq allocPhys allocSlots selfPtr outPtr (selfPtr + 8#64) bufPolys spFrame allocSN
            (max allocSN (32 + deallocSN)) postGoal hvend8 hvene4 hcode hshim_ok halloc_ok
            (Nat.le_max_left _ _) hbnd_polys hsp_frame hsp50_bnd hsp68_bnd
            xs15 x0 0 (physAvail - allocPhys 384 - allocPhys 384)
            (slotsAvail - allocSlots 384 - allocSlots 384)
            (ptsTo spFrame .full (leBytes64 16#64 ++ leBytes64 bufPts) ∗
              ptsToU64 (spFrame + 0x10#64) .full 0#64 ∗
              ptsToU32 (spFrame + 0x30#64) .full enc.idx ∗
              ptsToUninit (spFrame + 0x34#64) 4 ∗
              ptsToUninit (spFrame + 0x38#64) 24 ∗
              stackSavedEnc ∗ ptsToUninit outPtr 0x38 ∗
              ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
              ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
              ptsToUninit bufPts 384 ∗ Block bufPts 384 ∗ Block bufPolys 384 ∗
              ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded cst16_off190Atom.bytes)
            _ hxs15_len hmax_xs (by rw [hreqs_eq]; omega) (by rw [hreqs_eq]; omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
          intro rb270 hcs270
          have hd270 := d8To15_of_cs hcs270
          have hcs_rb : CalleeSavedPreserved
              { rb with
                x19 := rb270.x19, x20 := rb270.x20, x21 := rb270.x21, x22 := rb270.x22,
                x23 := rb270.x23, x24 := rb270.x24, x25 := rb270.x25, x26 := rb270.x26,
                x27 := rb270.x27, x28 := rb270.x28, x29 := rb270.x29, sp := rb270.sp }
              rb270 := cs_of_d8To15 (hd270.trans hd_pre)
          rw [hreqs_eq, ← hxs_cons]
          simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_sub,
            show allocPhys 384 + allocPhys 384 = 2 * allocPhys 384 by omega,
            show allocSlots 384 + allocSlots 384 = 2 * allocSlots 384 by omega]
          have hpb_eq : enc.intoPb =
              { idx := enc.idx, pts := [], polys := srcXss.map gf16SerializeBe } := by
            dsimp only [srcXss]; simp [PolyEncoder.intoPb, hs, List.map_map, Poly.serialize, gf16SerializeBe]
          have hep := enc_into_pb_epilogue Heap Block rb rb270
            outPtr selfPtr bufPts bufPolys 1#32 enc.idx pad0 pad1
            srcXss [] (srcXss.map gf16SerializeBe)
            postPhys postSlots allocSN deallocSN hpl hcode hcode_drop hdealloc_ok
            hsp_bound hsp hout_bnd hself_bnd hpad0 hpad1
            hsrc_len16 (Nat.zero_le 16) (by simp [hsrc_len16])
            hne_pts hal8_pts hbnd_pts hne_polys hal8_polys hbnd_polys
            hcs270.x19_eq hcs270.x20_eq hcs270.x29_eq hcs270.sp_eq hcs_rb
          dsimp only [postGoal]; rw [hpb_eq]
          refine mono_rest hep ?_
          dsimp only [stackSavedEnc, spFrame, postPhys, postSlots]
          have hl16 : (srcXss.map gf16SerializeBe).length = 16 := by simp [hsrc_len16]
          rw [hl16]
          simp only [SpqrByteVecSliceOwn, List.length_nil, Nat.sub_self, Nat.sub_zero,
            Nat.zero_mul, BitVec.add_zero, ptsToUninit_zero, emp_sepConj,
            show 16 * 24 = 384 from rfl]
          sep_cancel
        · dsimp only [stackSavedEnc, savedRegs96, spFrame, bufPts, bufPolys, ptrOfNeZero]
          rw [hxs_cons, show (xs15.length + 1) * 24 = 384 by omega,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) = 16#64 from rfl,
            hq10, hstp20 _, huninit72]
          simp only [Nat.zero_mul, BitVec.add_zero, BitVec.add_assoc]
          unfold ptsToU64 ptsToU32
          sep_perm

/-- `AllocIface`-parameterized `PolyEncoder::into_pb` contract. -/
theorem poly_encoder_into_pb_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail : Nat)
    (h384 : 384 ≤ A.maxReq)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        outPtr selfPtr enc physAvail slotsAvail A.allocStackNeed A.freeStackNeed) :=
  poly_encoder_into_pb_unified_atom_ok A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
    outPtr selfPtr enc physAvail slotsAvail A.allocStackNeed A.freeStackNeed
    h384 hpl hcode hcode_drop hro_190 hshim_ok A.alloc_ok A.dealloc_noRefund_ok

/-- Atom-level `AbiCallOk` for `PolyEncoder::into_pb` (`polyEncoderIntoPbAtom`). -/
theorem poly_encoder_into_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr selfPtr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail allocSN deallocSN : Nat)
    (hpl : EncIntoPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl)
    (hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ phys slots : Nat,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block phys slots allocSN))
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbSpec m outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN) := by
  have h := poly_encoder_into_pb_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN
    (by dsimp [MAX_MALLOC_REQ]; decide) hpl hcode hcode_drop hro_190 hshim_ok halloc_ok
    (dealloc_noRefund_of_mallocng m hdealloc_ok)
  refine AbiCallOk.conseq
    (spec := polyEncoderIntoPbUnifiedSpec m.Heap m.Block MAX_MALLOC_REQ
      mallocPhysCost mallocSlotsCost outPtr selfPtr enc physAvail slotsAvail allocSN deallocSN)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) h
  · dsimp only [polyEncoderIntoPbSpec, polyEncoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl
  · dsimp only [polyEncoderIntoPbSpec, polyEncoderIntoPbUnifiedSpec]
    rw [intoPbPhysCost_eq_gen, intoPbSlotsCost_eq_gen]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb
