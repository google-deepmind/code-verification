/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Aux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDrop16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrPolyNextChunkDecomp -- proof-setup: allow-public-import
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` VDec Base, Epilogue, `.polys` Loop, & `.points` Scan

Provides the VDec callee environment (`pnCallees` / `pnCallees_ok`), dead-block list (`pnDeadBids`),
pure cost/step helpers (`PolyEncoderNextChunkBound`, `evalListPhys`/`Slots`, `interpListPhys`/`Slots`,
`chunkAtLoopVal_step`), `.rodata` extraction & SIMD slot invariants (`PnRodataSlots`, `SimdRegsOk`),
the epilogue (`ir_epilogue_185`), `.polys` fast path (`ir_polys_loop_4`), install/swap (`ir_install_184`),
and `.points` scan loop (`ir_points_scan_10`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase

open Arm64
open Arm64.Obj (pageSize)
open Arm64.Process (ProcessOutcome pageAlignUp)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add ptsTo_uninit_of_full
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
  bupd_intro bupd_mono bupd_sepConj bupd_frame_r bupd_frame_l
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSym)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly Point PolyEncoder Chunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes
  PolyOwn PointOwn PolySliceOwn PointSliceOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps onceCallSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv
  gf16Mul2UnreducedAtom gf16Mul2UnreducedSpec gf16_mul2_unreduced_atom_ok
  spqrOnceCallUnpackedSpec spqr_once_call_unpacked_sym_ok)
open LibsignalBinary.Proofs.Spqr.Gf16Aux (Gf16CodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom polyComputeAtAtom
  polyLagrangePrepAtom polyLagrangeCompAtom dropGluePoly16Atom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (SpqrDropCodeCtx
  polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (dropGlueFlat16Spec drop_glue_poly16_atom_ok)
open LibsignalBinary.Proofs.Spqr.PolyEval (
  polyComputeAtVal polyComputeAtPhysNeed polyComputeAtPhysCost polyComputeAtSlotsCost
  polyComputeAtOnceInvSpec polyComputeAtOncePost poly_compute_at_atom_ok
  SpqrPolyEvalCodeCtx
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  polyLagrangePrepRawOnceInvSpec SpqrPolyInterpCodeCtx
)
open LibsignalBinary.Proofs.Spqr.PolyInterp (
  polyLagrangeCompOnceInvSpec poly_lagrange_prep_raw_atom_ok poly_lagrange_comp_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  fromCompletePointsVal_length pointsToPolysVal PolyEncoderNextChunkMaxOk
  pointAtVal chunkAtLoopVal polyNextChunkVal
  nextChunkCallOffsets SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx
  roData_cst16_off280 roData_cst16_off230 roData_cst16_off290
  pointInterpPhysNeed pointInterpSlotsNeed nextChunkPhysCost nextChunkSlotsCost nextChunkStackNeed
)
open LibsignalBinary.Generated.Spqr (
  cst8_off28Atom cst8_off30Atom
  cst16_off230Atom cst16_off240Atom cst16_off250Atom cst16_off260Atom
  cst16_off270Atom cst16_off280Atom cst16_off290Atom cst16_off2a0Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_234Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_0Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_2Atom
)
open GeneratedLean.VDec.SpqrPolyNextChunkDecomp (
  spqrPolyNextChunkMachCFG spqrPolyNextChunkHints spqrPolyNextChunkIR
  spqrPolyNextChunk_decompiled spqrPolyNextChunk_all64
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (calleeEnvOfList calleeAbiEnvOn_ofList calleeEntryOkOn_abi calleeEntryOkOn_abi_atom
  calleeEntryOkOn_data abiCallSpec)

/-! ## 1. IR Alias & Callee Environment -/

abbrev pnIR : VDec.IR.IRFn := spqrPolyNextChunkIR

theorem pnIR_allocas : pnIR.allocas = [1316] := rfl

theorem pnLiveCallOffsets_subset :
    ∀ off, off ∈ spqrPolyNextChunkMachCFG.liveCallOffsets →
      off ∈ nextChunkCallOffsets := by
  have hall : (spqrPolyNextChunkMachCFG.liveCallOffsets.all
      fun o => nextChunkCallOffsets.contains o) = true := by decide +kernel
  intro off hoff
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hall off hoff)

@[expose] def pnMaxCalleeStack (allocSN deallocSN reallocSN hwcapStackNeed : Nat) : Nat :=
  464 + hwcapStackNeed + allocSN + reallocSN + deallocSN

/-- Callee environment for `spqrPolyNextChunkIR` (symbols 0..31). -/
@[expose] def pnCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : CalleeEnv :=
  calleeEnvOfList pl spqrPolyNextChunkMachCFG.symSigs
    [ -- 0: ___rust_alloc
      fun s => ∃ pa sa, s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocSN),
      -- 1: ___rust_dealloc
      fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN),
      -- 2: ___rust_no_alloc_shim_is_unstable_v2
      fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
      -- 3: Once::call
      fun s => ∃ closurePtr optSlotPtr,
        s = abiCallSpec 5 0 (spqrOnceCallUnpackedSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
          0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv),
      -- 4: RawVec<Poly>::grow_one (unreachable)
      fun _ => False,
      -- 5: RawVec<GF16>::grow_one (unreachable)
      fun _ => False,
      -- 6: RawVec<u8>::grow_one (unreachable)
      fun _ => False,
      -- 7: memcpy
      fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
      -- 8: drop_glue<[Poly; 16]>
      fun s => ∃ basePtr bss pa sa,
        s = abiCallSpec 1 0 (dropGlueFlat16Spec m 2 basePtr bss pa sa deallocSN),
      -- 9: Poly::compute_at
      fun s => ∃ cP dq p x pa sa,
        s = abiCallSpec 3 1 (polyComputeAtOnceInvSpec m cP dq p x pa sa
          allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv),
      -- 10: Poly::lagrange_interpolate_prepare
      fun s => ∃ sretPtr ptsPtr dq pts pa sa,
        s = abiCallSpec 3 1 (polyLagrangePrepRawOnceInvSpec pl m sretPtr ptsPtr dq pts pa sa
          allocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv),
      -- 11: Poly::lagrange_interpolate_complete
      fun s => ∃ coeffsPtr ptsPtr dq self pts i,
        s = abiCallSpec 5 0 (polyLagrangeCompOnceInvSpec pl coeffsPtr ptsPtr dq self pts i
          lseAddr dqLse lseFlag hwcapStackNeed hwcapInv),
      -- 12: gf::accelerated::mul2_unreduced
      fun s => s = abiCallSpec 3 2 gf16Mul2UnreducedSpec,
      -- 13: gf::unaccelerated::mul (unreachable under PMULL hwcap 0x2319fb)
      fun _ => False,
      -- 14..31: rodata & STORAGE_0 data atoms
      fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
      fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
      fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
      fun _ => False, fun _ => False, fun _ => False ]

section CalleeHelpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)

theorem pnCallees_alloc (pa sa : Nat) :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 0
      (abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocSN)) :=
  ⟨pa, sa, rfl⟩

theorem pnCallees_dealloc (ptr : BitVec 64) (req pa sa : Nat) :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 1
      (abiCallSpec 3 0 (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN)) :=
  ⟨ptr, req, pa, sa, rfl⟩

theorem pnCallees_noAlloc :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 2
      (abiCallSpec 0 0 rustNoAllocShimSpec) := rfl

theorem pnCallees_once (closurePtr optSlotPtr : BitVec 64) :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 3
      (abiCallSpec 5 0 (spqrOnceCallUnpackedSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
        0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)) :=
  ⟨closurePtr, optSlotPtr, rfl⟩

theorem pnCallees_memcpy (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 7
      (abiCallSpec 3 1 (memcpyUninitSpec dq srcBs)) :=
  ⟨dq, srcBs, rfl⟩

theorem pnCallees_drop16 (basePtr : BitVec 64) (bss : List (List (BitVec 8))) (pa sa : Nat) :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 8
      (abiCallSpec 1 0 (dropGlueFlat16Spec m 2 basePtr bss pa sa deallocSN)) :=
  ⟨basePtr, bss, pa, sa, rfl⟩

theorem pnCallees_computeAt (cP : BitVec 64) (dq : Dfrac) (p : Poly) (x : GF16) (pa sa : Nat) :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 9
      (abiCallSpec 3 1 (polyComputeAtOnceInvSpec m cP dq p x pa sa
        allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)) :=
  ⟨cP, dq, p, x, pa, sa, rfl⟩

theorem pnCallees_lagrangePrep (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (pa sa : Nat) :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 10
      (abiCallSpec 3 1 (polyLagrangePrepRawOnceInvSpec pl m sretPtr ptsPtr dq pts pa sa
        allocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)) :=
  ⟨sretPtr, ptsPtr, dq, pts, pa, sa, rfl⟩

theorem pnCallees_lagrangeComp (coeffsPtr ptsPtr : BitVec 64) (dq : Dfrac) (self : Poly) (pts : List Pt) (i : Nat) :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 11
      (abiCallSpec 5 0 (polyLagrangeCompOnceInvSpec pl coeffsPtr ptsPtr dq self pts i
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)) :=
  ⟨coeffsPtr, ptsPtr, dq, self, pts, i, rfl⟩

theorem pnCallees_mul2 :
    (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).hasCall 12
      (abiCallSpec 3 2 gf16Mul2UnreducedSpec) := rfl

theorem pnCallees_symAddr_14 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 14 = pl.atomAddr cst16_off280Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_15 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 15 = pl.atomAddr cst16_off230Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_16 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 16 = pl.atomAddr cst16_off250Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_17 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 17 = pl.atomAddr cst8_off30Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_18 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 18 = pl.atomAddr cst16_off260Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_19 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 19 = pl.atomAddr cst16_off270Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_20 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 20 = pl.atomAddr cst16_off290Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_21 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 21 = pl.atomAddr cst16_off2a0Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_22 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 22 = pl.atomAddr cst8_off28Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_23 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 23 = pl.atomAddr cst16_off240Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_24 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 24 = pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_25 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 25 = pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_26 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 26 = pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_27 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 27 = pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_28 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 28 = pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_234Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_29 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 29 = pl.atomAddr LibsignalBinary.Proofs.Spqr.CpuCheck.storageAtom.id := BitVec.add_zero _
theorem pnCallees_symAddr_30 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 30 = pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_0Atom.id := BitVec.add_zero _
theorem pnCallees_symAddr_31 : (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).symAddr 31 = pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_2Atom.id := BitVec.add_zero _

end CalleeHelpers

theorem pnCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    VDec.Lift.CalleeAbiEnvOn onExit polyEncoderNextChunkAtom pl ctx
      (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed)
      spqrPolyNextChunkMachCFG.symSigs
      (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      (· ∈ spqrPolyNextChunkMachCFG.liveCallOffsets)
      spqrPolyNextChunkMachCFG.sretSyms := by
  have hnoVen : ∀ r ∈ polyEncoderNextChunkAtom.relocs,
      r.offset ∈ spqrPolyNextChunkMachCFG.liveCallOffsets →
      (r.kind = .call26 ∨ r.kind = .jump26) → ∀ t, r.target = t →
      pl.veneerAt polyEncoderNextChunkAtom.id r.offset = none :=
    fun r _ hlive _ _ _ => hpl.ven_next_chunk r.offset (pnLiveCallOffsets_subset r.offset hlive)
  have hctx_eval : ctx ⊢ SpqrPolyEvalCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx SpqrDropCodeCtx; sep_cancel)
  have hctx_mul2 : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans hctx_eval (by unfold SpqrPolyEvalCodeCtx Gf16CodeCtx; sep_cancel)
  refine calleeAbiEnvOn_ofList fun i P hget => ?_
  match i with
  | 0 =>
    cases hget
    exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [pnMaxCalleeStack, rdlAllocSpec]; omega, hdeps.alloc_ok pa sa⟩
  | 1 =>
    cases hget
    exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ ⟨ptr, req, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [pnMaxCalleeStack, freeBlockBudgetSpec]; omega, hdeps.dealloc_ok ptr req pa sa⟩
  | 2 =>
    cases hget
    exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ hs => ⟨_, hs, {}, Nat.zero_le _, hdeps.shim_ok⟩
  | 3 =>
    cases hget
    exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ ⟨cp, op, hs⟩ => ⟨_, hs, {}, by dsimp [pnMaxCalleeStack, spqrOnceCallUnpackedSpec]; omega,
        spqr_once_call_unpacked_sym_ok cp op lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv hcpu⟩
  | 4 => cases hget; exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht) fun _ h => False.elim h
  | 5 => cases hget; exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht) fun _ h => False.elim h
  | 6 => cases hget; exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht) fun _ h => False.elim h
  | 7 =>
    cases hget
    exact calleeEntryOkOn_abi rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ ⟨dq, srcBs, hs⟩ => ⟨_, hs, {}, Nat.zero_le _, hdeps.memcpy_ok dq srcBs⟩
  | 8 =>
    cases hget
    exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ ⟨bp, bss, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [pnMaxCalleeStack, dropGlueFlat16Spec]; omega,
        drop_glue_poly16_atom_ok m bp bss pa sa deallocSN hpl.drop hctx_drop hdeps.dealloc_ok⟩
  | 9 =>
    cases hget
    exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ ⟨cP, dq, p, x, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [pnMaxCalleeStack, polyComputeAtOnceInvSpec]; omega,
        poly_compute_at_atom_ok m cP dq p x pa sa allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv hpl.eval hctx_eval hdeps hcpu⟩
  | 10 =>
    cases hget
    exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ ⟨sp, pp, dq, pts, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [pnMaxCalleeStack, polyLagrangePrepRawOnceInvSpec]; omega,
        poly_lagrange_prep_raw_atom_ok hpl.interp hctx_interp hdeps sp pp dq pts pa sa
          lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu⟩
  | 11 =>
    cases hget
    exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ ⟨cp, pp, dq, self, pts, i, hs⟩ => ⟨_, hs, {}, by dsimp [pnMaxCalleeStack, polyLagrangeCompOnceInvSpec]; omega,
        poly_lagrange_comp_atom_ok hpl.interp hctx_interp cp pp dq self pts i
          lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu⟩
  | 12 =>
    cases hget
    exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht)
      fun _ hs => ⟨_, hs, {}, Nat.zero_le _, gf16_mul2_unreduced_atom_ok hctx_mul2⟩
  | 13 => cases hget; exact calleeEntryOkOn_abi_atom rfl (fun r hr hl hk ht => hnoVen r hr hl hk _ ht) fun _ h => False.elim h
  | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    cases hget; exact calleeEntryOkOn_data
  | _ + 32 => simp at hget

/-! ## 2. Slice Focusing, Pure Cardinality/Cost Bounds & Chunk Step Helpers -/

theorem bv_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptsTo_u64_pair (addr w0 w1 : BitVec 64) :
    ptsTo addr .full (leBytes64 w0 ++ leBytes64 w1) =
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  rw [ptsTo_append (by simp), length_leBytes64]
  rfl

/-- One 24-byte `Poly::zero()` staging entry (`cap = 1, len = 0`, 2-byte `m.Block`). -/
@[expose] def DummyPoly1Own (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
      bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + 2 ≤ 2 ^ 64⌝ ∗
    ptsToU64 slotPtr .full 1#64 ∗
    ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
    ptsToU64 (slotPtr + 16#64) .full 0#64 ∗
    ptsToUninit bufPtr 2 ∗
    block bufPtr 2

/-- Contiguous slice of `k` `DummyPoly1Own` entries (`24` B stride). -/
@[expose] def DummyPoly1SliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => DummyPoly1Own block basePtr ∗ DummyPoly1SliceOwn block (basePtr + 24#64) k

/-- Optional `ptVec` heap ownership (`cap = 0 -> emp`, `cap = n > 0 -> m.Block ptr (4 * n)`). -/
@[expose] def OptPtVecBlock (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (n : Nat) : SepProp :=
  if n = 0 then emp else ⌜ptr ≠ 0#64 ∧ ptr.toNat % 2 = 0⌝ ∗ block ptr (4 * n)

theorem dummyPoly1SliceOwn_append (block : BitVec 64 → Nat → SepProp) :
    ∀ (a b : Nat) (base : BitVec 64),
      DummyPoly1SliceOwn block base (a + b) =
        (DummyPoly1SliceOwn block base a ∗
         DummyPoly1SliceOwn block (base + BitVec.ofNat 64 (24 * a)) b)
  | 0, b, base => by simp [DummyPoly1SliceOwn]
  | a + 1, b, base => by
    rw [Nat.succ_add, DummyPoly1SliceOwn, dummyPoly1SliceOwn_append block a b (base + 24#64)]
    simp only [DummyPoly1SliceOwn, sepConj_assoc]
    congr 3
    rw [bv_add_ofNat_add, show 24 + 24 * a = 24 * (a + 1) by omega]

theorem pointSliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List Point) (base : BitVec 64),
      PointSliceOwn block base dq (xs ++ ys) =
        (PointSliceOwn block base dq xs ∗
         PointSliceOwn block (base + BitVec.ofNat 64 (24 * xs.length)) dq ys)
  | [], ys, base => by simp [PointSliceOwn]
  | x :: xs, ys, base => by
    simp only [List.cons_append, PointSliceOwn, pointSliceOwn_append block dq xs ys (base + 24#64),
      List.length_cons, sepConj_assoc]
    congr 3
    rw [bv_add_ofNat_add, show 24 + 24 * xs.length = 24 * (xs.length + 1) by omega]

theorem pointSliceOwn_focus (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (dq : Dfrac) (pts : List Point) {j : Nat} (hj : j < pts.length) :
    PointSliceOwn block base dq pts =
      (PointSliceOwn block base dq (pts.take j) ∗
       PointOwn block (base + BitVec.ofNat 64 (24 * j)) dq pts[j] ∗
       PointSliceOwn block (base + BitVec.ofNat 64 (24 * (j + 1))) dq (pts.drop (j + 1))) := by
  have hsp : pts = pts.take j ++ pts[j] :: pts.drop (j + 1) := by simp
  conv_lhs => rw [hsp]
  rw [pointSliceOwn_append, List.length_take_of_le (by omega)]
  simp only [PointSliceOwn, bv_add_ofNat_add]
  congr 4

theorem polySliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List Poly) (base : BitVec 64),
      PolySliceOwn block base dq (xs ++ ys) =
        (PolySliceOwn block base dq xs ∗
         PolySliceOwn block (base + BitVec.ofNat 64 (24 * xs.length)) dq ys)
  | [], ys, base => by simp [PolySliceOwn]
  | x :: xs, ys, base => by
    simp only [List.cons_append, PolySliceOwn, polySliceOwn_append block dq xs ys (base + 24#64),
      List.length_cons, sepConj_assoc]
    congr 3
    rw [bv_add_ofNat_add, show 24 + 24 * xs.length = 24 * (xs.length + 1) by omega]

theorem polySliceOwn_focus (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (dq : Dfrac) (ps : List Poly) {j : Nat} (hj : j < ps.length) :
    PolySliceOwn block base dq ps =
      (PolySliceOwn block base dq (ps.take j) ∗
       PolyOwn block (base + BitVec.ofNat 64 (24 * j)) dq ps[j] ∗
       PolySliceOwn block (base + BitVec.ofNat 64 (24 * (j + 1))) dq (ps.drop (j + 1))) := by
  have hsp : ps = ps.take j ++ ps[j] :: ps.drop (j + 1) := by simp
  conv_lhs => rw [hsp]
  rw [polySliceOwn_append, List.length_take_of_le (by omega)]
  simp only [PolySliceOwn, bv_add_ofNat_add]
  congr 4

/-- `GF(2^16)` complete-point interpolation bound (`pt.value.length ≤ 65536`), automatically implied
whenever `physAvail ≤ MAX_MALLOC_REQ`. -/
@[expose] def PolyEncoderNextChunkBound (enc : PolyEncoder) (physAvail : Nat) : Prop :=
  (match enc.s with | .points pts => ∀ pt ∈ pts, pt.value.length ≤ 65536 | .polys _ => True) ∨
  physAvail ≤ MAX_MALLOC_REQ

theorem polyEncoderNextChunkBound_of_phys (enc : PolyEncoder) {physAvail : Nat}
    (h : physAvail ≤ MAX_MALLOC_REQ) : PolyEncoderNextChunkBound enc physAvail := Or.inr h

theorem polyEncoderNextChunkBound_of_pts {enc : PolyEncoder} (physAvail : Nat)
    (h : match enc.s with | .points pts => ∀ pt ∈ pts, pt.value.length ≤ 65536 | .polys _ => True) :
    PolyEncoderNextChunkBound enc physAvail := Or.inl h

private theorem list_mem_sum_ge {α : Type} (f : α → Nat) {x : α} {xs : List α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons _ ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem; · omega
    · have := ih hmem; omega

theorem pts_le_65536_of_bound {pts : List Point} {idx : BitVec 32} {physAvail : Nat}
    (hcost : nextChunkPhysCost { idx := idx, s := .points pts } ≤ physAvail)
    (hbnd : PolyEncoderNextChunkBound { idx := idx, s := .points pts } physAvail) :
    ∀ pt ∈ pts, pt.value.length ≤ 65536 := by
  rcases hbnd with hpts | hpa; · exact hpts
  intro pt hmem; by_contra hgt
  have hn : 65537 ≤ pt.value.length := by omega
  have hmem_sum := list_mem_sum_ge
    (fun q : Point => pointInterpPhysNeed q.value.length +
      polyComputeAtPhysNeed 0 + polyComputeAtPhysNeed q.value.length) hmem
  have h2n_ge : ¬ (2 * pt.value.length < MMAP_THRESHOLD) := by dsimp [MMAP_THRESHOLD]; omega
  have hm1 : 2 * pt.value.length ≤ mallocPhysCost (2 * pt.value.length) := by
    unfold mallocPhysCost; simp only [h2n_ge, ↓reduceIte]; unfold Arm64.Process.pageAlignUp pageSize; omega
  have h2n1_ge : ¬ (2 * (pt.value.length + 1) < MMAP_THRESHOLD) := by dsimp [MMAP_THRESHOLD]; omega
  have hm2 : 2 * pt.value.length ≤ mallocPhysCost (2 * (pt.value.length + 1)) := by
    unfold mallocPhysCost; simp only [h2n1_ge, ↓reduceIte]; unfold Arm64.Process.pageAlignUp pageSize; omega
  have hquad : 6 * 65537 * 65537 ≤ pointInterpPhysNeed pt.value.length := by
    unfold pointInterpPhysNeed
    have hmul := Nat.mul_le_mul_left pt.value.length
      (show 6 * pt.value.length ≤ mallocPhysCost (2 * (pt.value.length + 1)) +
        2 * mallocPhysCost (2 * pt.value.length) by omega)
    have hbase := Nat.mul_le_mul hn (show 6 * 65537 ≤ 6 * pt.value.length by omega)
    omega
  dsimp only [nextChunkPhysCost] at hcost; dsimp only [MAX_MALLOC_REQ] at hpa; omega

@[expose] def evalListPhys (ps : List Poly) : Nat :=
  (ps.map fun p => polyComputeAtPhysNeed p.coefficients.length).sum

@[expose] def evalListSlots (ps : List Poly) : Nat :=
  (ps.map fun p => polyComputeAtSlotsCost p.coefficients.length).sum

@[expose] def interpListPhys (pts : List Point) : Nat :=
  (pts.map fun pt => pointInterpPhysNeed pt.value.length).sum

@[expose] def interpListSlots (pts : List Point) : Nat :=
  (pts.map fun pt => pointInterpSlotsNeed pt.value.length).sum

theorem evalListPhys_drop {ps : List Poly} {i : Nat} (hi : i < ps.length) :
    evalListPhys (ps.drop i) =
      polyComputeAtPhysNeed ps[i].coefficients.length + evalListPhys (ps.drop (i + 1)) := by
  unfold evalListPhys; rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

theorem evalListSlots_drop {ps : List Poly} {i : Nat} (hi : i < ps.length) :
    evalListSlots (ps.drop i) =
      polyComputeAtSlotsCost ps[i].coefficients.length + evalListSlots (ps.drop (i + 1)) := by
  unfold evalListSlots; rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

theorem interpListPhys_drop {pts : List Point} {i : Nat} (hi : i < pts.length) :
    interpListPhys (pts.drop i) =
      pointInterpPhysNeed pts[i].value.length + interpListPhys (pts.drop (i + 1)) := by
  unfold interpListPhys; rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

theorem interpListSlots_drop {pts : List Point} {i : Nat} (hi : i < pts.length) :
    interpListSlots (pts.drop i) =
      pointInterpSlotsNeed pts[i].value.length + interpListSlots (pts.drop (i + 1)) := by
  unfold interpListSlots; rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

private theorem sum_map_add_le {α : Type} (f g : α → Nat) :
    ∀ xs : List α,
      (xs.map f).sum + (xs.map g).sum ≤ (xs.map fun x => f x + polyComputeAtPhysNeed 0 + g x).sum ∧
      (xs.map f).sum + (xs.map g).sum ≤ (xs.map fun x => f x + polyComputeAtSlotsCost 0 + g x).sum
  | [] => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | _ :: xs => by
    rcases sum_map_add_le f g xs with ⟨h1, h2⟩
    simp only [List.map_cons, List.sum_cons]; exact ⟨by omega, by omega⟩

private theorem map_drop_sum_le {α : Type} (f : α → Nat) (xs : List α) (i : Nat) :
    ((xs.drop i).map f).sum ≤ (xs.map f).sum := by
  conv_rhs => rw [← List.take_append_drop i xs]
  rw [List.map_append, List.sum_append]; omega

theorem points_conv_phys_le (pts : List Point) (i : Nat) :
    interpListPhys pts + evalListPhys ((pointsToPolysVal pts).drop i) ≤
      (pts.map fun pt =>
        pointInterpPhysNeed pt.value.length +
        polyComputeAtPhysNeed 0 + polyComputeAtPhysNeed pt.value.length).sum := by
  have hev : evalListPhys ((pointsToPolysVal pts).drop i) ≤
      (pts.map fun pt => polyComputeAtPhysNeed pt.value.length).sum := by
    refine Nat.le_trans (map_drop_sum_le _ (pointsToPolysVal pts) i) ?_
    unfold pointsToPolysVal
    simp only [List.map_map, Function.comp_def, fromCompletePointsVal_length]; exact Nat.le_refl _
  have hsum := (sum_map_add_le (fun pt : Point => pointInterpPhysNeed pt.value.length)
    (fun pt : Point => polyComputeAtPhysNeed pt.value.length) pts).1
  unfold interpListPhys; omega

theorem points_conv_slots_le (pts : List Point) (i : Nat) :
    interpListSlots pts + evalListSlots ((pointsToPolysVal pts).drop i) ≤
      (pts.map fun pt =>
        pointInterpSlotsNeed pt.value.length +
        polyComputeAtSlotsCost 0 + polyComputeAtSlotsCost pt.value.length).sum := by
  have hev : evalListSlots ((pointsToPolysVal pts).drop i) ≤
      (pts.map fun pt => polyComputeAtSlotsCost pt.value.length).sum := by
    refine Nat.le_trans (map_drop_sum_le _ (pointsToPolysVal pts) i) ?_
    unfold pointsToPolysVal
    simp only [List.map_map, Function.comp_def, fromCompletePointsVal_length]; exact Nat.le_refl _
  have hsum := (sum_map_add_le (fun pt : Point => pointInterpSlotsNeed pt.value.length)
    (fun pt : Point => polyComputeAtSlotsCost pt.value.length) pts).2
  unfold interpListSlots; omega

theorem chunkAtLoopVal_step (idx16 : BitVec 16) {i rem : Nat} (hi : i < 16) (self : PolyEncoder) :
    chunkAtLoopVal idx16 i (rem + 1) self =
      let (self1, p) := pointAtVal self i idx16.toNat
      let (self2, tail) := chunkAtLoopVal idx16 (i + 1) rem self1
      (self2, (p.value >>> 8).setWidth 8 ::ᵥ p.value.setWidth 8 ::ᵥ tail) := by
  dsimp only [chunkAtLoopVal]
  rw [show (idx16.toNat * 16 + i) % 16 = i by omega, show (idx16.toNat * 16 + i) / 16 = idx16.toNat by omega]

theorem pointAtVal_polys (encIdx : BitVec 32) {polys : List Poly} (hlen : polys.length = 16)
    {i : Nat} (hi : i < 16) (idx16 : BitVec 16) :
    pointAtVal { idx := encIdx, s := .polys polys } i idx16.toNat =
      ({ idx := encIdx, s := .polys polys }, polyComputeAtVal (polys[i]'(by omega)) (GF16.new idx16)) := by
  unfold pointAtVal
  have hp : polys[i]? = some (polys[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  simp [List.getD_eq_getElem?_getD, hp, BitVec.ofNat_toNat]

theorem pointAtVal_points_lt (encIdx : BitVec 32) {pts : List Point} (hlen : pts.length = 16)
    {i : Nat} (hi : i < 16) (idx16 : BitVec 16) (hlt : idx16.toNat < (pts[i]'(by omega)).value.length) :
    pointAtVal { idx := encIdx, s := .points pts } i idx16.toNat =
      ({ idx := encIdx, s := .points pts }, (pts[i]'(by omega)).value[idx16.toNat]'hlt) := by
  unfold pointAtVal
  have hp : pts[i]? = some (pts[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  simp [List.getD_eq_getElem?_getD, hp, hlt]

theorem pointAtVal_points_ge (encIdx : BitVec 32) {pts : List Point} (hlen : pts.length = 16)
    {i : Nat} (hi : i < 16) (idx16 : BitVec 16) (hge : ¬ idx16.toNat < (pts[i]'(by omega)).value.length) :
    pointAtVal { idx := encIdx, s := .points pts } i idx16.toNat =
      ({ idx := encIdx, s := .polys (pointsToPolysVal pts) },
       polyComputeAtVal ((pointsToPolysVal pts)[i]'(by unfold pointsToPolysVal; rw [List.length_map, hlen]; omega))
         (GF16.new idx16)) := by
  unfold pointAtVal
  have hp : pts[i]? = some (pts[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hpl : (pointsToPolysVal pts)[i]? =
      some ((pointsToPolysVal pts)[i]'(by unfold pointsToPolysVal; rw [List.length_map, hlen]; omega)) :=
    List.getElem?_eq_getElem (by unfold pointsToPolysVal; rw [List.length_map, hlen]; omega)
  simp [List.getD_eq_getElem?_getD, hp, hge, hpl, BitVec.ofNat_toNat]

theorem chunkAtLoopVal_polys_fst (idx16 : BitVec 16) (encIdx : BitVec 32) {polys : List Poly}
    (hlen : polys.length = 16) : ∀ (rem i : Nat), i + rem = 16 →
      (chunkAtLoopVal idx16 i rem { idx := encIdx, s := .polys polys }).1 = { idx := encIdx, s := .polys polys }
  | 0, _, _ => rfl
  | rem + 1, i, _ => by
    rw [chunkAtLoopVal_step idx16 (by omega), pointAtVal_polys encIdx hlen (by omega) idx16]
    exact chunkAtLoopVal_polys_fst idx16 encIdx hlen rem (i + 1) (by omega)

theorem ptsToU64_eq_u32_pad0 (addr : BitVec 64) (w32 : BitVec 32) (w64 : BitVec 64)
    (h : leBytes64 w64 = leBytes32 w32 ++ leBytes32 0#32 := by decide) :
    ptsToU64 addr .full w64 = (ptsToU32 addr .full w32 ∗ ptsTo (addr + 4#64) .full (leBytes32 0#32)) := by
  unfold ptsToU64 ptsToU32; rw [h, ptsTo_append (by simp), length_leBytes32]

theorem ptsToU64_to_uninit (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  unfold ptsToU64; simpa [length_leBytes64] using ptsTo_uninit_of_full addr (leBytes64 v)

theorem ptsToU128_to_uninit (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 := by
  unfold ptsToU128; simpa [length_leBytes128] using ptsTo_uninit_of_full addr (leBytes128 v)

/-! ## 3. RODATA Constants, SIMD Register Invariants, & Postcondition -/

theorem rodata_extract_bytes {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : ObjDataAtom) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (roDataAtomLoaded_noRelocs hnorel hlen)))

/-- Constants loaded in `B8` and stored in `ab 0` slots `36..324` (plus `ab 0 + 124 = selfPtr + 8`). -/
@[expose] def PnRodataSlots (a0 selfPtr : BitVec 64) : SepProp :=
  ptsToU128 (a0 + 36#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
  ptsToUninit (a0 + 52#64) 32 ∗
  ptsToU128 (a0 + 84#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
  ptsToUninit (a0 + 100#64) 8 ∗
  ptsToU64 (a0 + 108#64) .full 2#64 ∗
  ptsToUninit (a0 + 116#64) 8 ∗
  ptsToU64 (a0 + 124#64) .full (selfPtr + 8#64) ∗
  ptsToU128 (a0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
  ptsToU128 (a0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
  ptsToU128 (a0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
  ptsToUninit (a0 + 180#64) 8 ∗
  ptsToU128 (a0 + 276#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
  ptsToU128 (a0 + 292#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
  ptsToU128 (a0 + 308#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0)

theorem pnRodataSlots_to_uninit (a0 selfPtr : BitVec 64) :
    (PnRodataSlots a0 selfPtr ∗ ptsToUninit (a0 + 188#64) 88) ⊢
      |==> ptsToUninit (a0 + 36#64) 288 := by
  unfold PnRodataSlots
  have h1 := ptsToU128_to_uninit (a0 + 36#64) (word128OfBytesLE cst16_off240Atom.bytes 0)
  have h2 := ptsToU128_to_uninit (a0 + 84#64) (word128OfBytesLE cst16_off230Atom.bytes 0)
  have h3 := ptsToU64_to_uninit (a0 + 108#64) 2#64
  have h4 := ptsToU64_to_uninit (a0 + 124#64) (selfPtr + 8#64)
  have h5 := ptsToU128_to_uninit (a0 + 132#64) (word128OfBytesLE cst16_off270Atom.bytes 0)
  have h6 := ptsToU128_to_uninit (a0 + 148#64) (word128OfBytesLE cst16_off260Atom.bytes 0)
  have h7 := ptsToU128_to_uninit (a0 + 164#64) (word128OfBytesLE cst16_off250Atom.bytes 0)
  have h8 := ptsToU128_to_uninit (a0 + 276#64) (word128OfBytesLE cst16_off2a0Atom.bytes 0)
  have h9 := ptsToU128_to_uninit (a0 + 292#64) (word128OfBytesLE cst16_off290Atom.bytes 0)
  have h10 := ptsToU128_to_uninit (a0 + 308#64) (word128OfBytesLE cst16_off280Atom.bytes 0)
  have hcomb :
      (ptsToUninit (a0 + 36#64) 16 ∗ ptsToUninit (a0 + 52#64) 32 ∗
       ptsToUninit (a0 + 84#64) 16 ∗ ptsToUninit (a0 + 100#64) 8 ∗
       ptsToUninit (a0 + 108#64) 8 ∗ ptsToUninit (a0 + 116#64) 8 ∗
       ptsToUninit (a0 + 124#64) 8 ∗ ptsToUninit (a0 + 132#64) 16 ∗
       ptsToUninit (a0 + 148#64) 16 ∗ ptsToUninit (a0 + 164#64) 16 ∗
       ptsToUninit (a0 + 180#64) 8 ∗ ptsToUninit (a0 + 188#64) 88 ∗
       ptsToUninit (a0 + 276#64) 16 ∗ ptsToUninit (a0 + 292#64) 16 ∗
       ptsToUninit (a0 + 308#64) 16) = ptsToUninit (a0 + 36#64) 288 := by
    have mstep (off n k : Nat) (h : n + k ≤ 2 ^ 64) :
        (ptsToUninit (a0 + BitVec.ofNat 64 off) n ∗ ptsToUninit (a0 + BitVec.ofNat 64 (off + n)) k) =
        ptsToUninit (a0 + BitVec.ofNat 64 off) (n + k) := by
      rw [← bv_add_ofNat_add, ← ptsToUninit_add h]
    simp only [← sepConj_assoc]
    rw [mstep 36 16 32 (by decide), mstep 36 48 16 (by decide), mstep 36 64 8 (by decide),
        mstep 36 72 8 (by decide), mstep 36 80 8 (by decide), mstep 36 88 8 (by decide),
        mstep 36 96 16 (by decide), mstep 36 112 16 (by decide), mstep 36 128 16 (by decide),
        mstep 36 144 8 (by decide), mstep 36 152 88 (by decide), mstep 36 240 16 (by decide),
        mstep 36 256 16 (by decide), mstep 36 272 16 (by decide)]
  have bstep : ∀ {A B A' B' : SepProp}, (A ⊢ |==> A') → (B ⊢ |==> B') → (A ∗ B ⊢ |==> (A' ∗ B')) :=
    fun hA hB => Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
  have hb := bstep h1 (bstep h2 (bstep h3 (bstep h4 (bstep h5 (bstep h6 (bstep h7
    (bstep h8 (bstep h9 (bstep h10 (bupd_intro (ptsToUninit (a0 + 52#64) 32 ∗
      ptsToUninit (a0 + 100#64) 8 ∗ ptsToUninit (a0 + 116#64) 8 ∗
      ptsToUninit (a0 + 180#64) 8 ∗ ptsToUninit (a0 + 188#64) 88)))))))))))
  refine Entails.trans (by sep_perm) (Entails.trans hb (bupd_mono ?_))
  rw [← hcomb]; sep_perm

/-- Low 64-bit callee-saved SIMD register invariant (`d8, d9, d10`). -/
@[expose] def SimdRegsOk (v8 v9 v10 : BitVec 128) : Prop :=
  v8.truncate 64 = 0x1000080004000200#64 ∧
  v9.truncate 64 = 0x0003000200010000#64 ∧
  v10.truncate 64 = 0x0004000400040004#64

theorem simdRegsOk_fmov {v8 v9 v10 : BitVec 128} (h : SimdRegsOk v8 v9 v10)
    (u8 u9 u10 : BitVec 64) :
    SimdRegsOk
      (BitVec.zeroExtend 128 (BitVec.truncate 64 v8) &&& 0xffffffffffffffff#128 ||| BitVec.zeroExtend 128 u8 <<< 64)
      (BitVec.zeroExtend 128 (BitVec.truncate 64 v9) &&& 0xffffffffffffffff#128 ||| BitVec.zeroExtend 128 u9 <<< 64)
      (BitVec.zeroExtend 128 (BitVec.truncate 64 v10) &&& 0xffffffffffffffff#128 ||| BitVec.zeroExtend 128 u10 <<< 64) := by
  rcases h with ⟨h8, h9, h10⟩
  have hmask : ∀ j : Fin 64, (0xffffffffffffffff#128 : BitVec 128).getLsbD j.val = true := by decide
  have hf : ∀ (a u : BitVec 64),
      (BitVec.zeroExtend 128 a &&& 0xffffffffffffffff#128 ||| BitVec.zeroExtend 128 u <<< 64).truncate 64 = a := by
    intro a u; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, show k < 128 by omega,
      Bool.not_true, Bool.false_and, Bool.or_false, hmask ⟨k, hk⟩, Bool.and_true]
  exact ⟨(hf _ u8).trans h8, (hf _ u9).trans h9, (hf _ u10).trans h10⟩

/-- Core postcondition for `PolyEncoder::next_chunk` with explicit `pad0, pad1`. -/
@[expose] def pnCorePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64)
    (pad0 pad1 : List (BitVec 8)) (enc : PolyEncoder)
    (physAvail slotsAvail : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapInv : SepProp) : SepProp :=
  ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
  ptsToU32 (selfPtr + 0x188#64) .full (enc.idx + 1#32) ∗
  ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
  (match (polyNextChunkVal enc).1.s with
   | .points pts' =>
     ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
     PointSliceOwn m.Block (selfPtr + 8#64) .full pts'
   | .polys polys' =>
     ptsToU32 selfPtr .full 1#32 ∗
     ptsTo (selfPtr + 4#64) .full (match enc.s with | .points _ => leBytes32 0#32 | .polys _ => pad0) ∗
     PolySliceOwn m.Block (selfPtr + 8#64) .full polys') ∗
  ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
  m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)

abbrev pnRetPost (post : SepProp) (ab : Nat → BitVec 64) : List Val → SepProp :=
  fun _ => post ∗ VDec.IR.allocasUninit ab pnIR.allocas 0

abbrev pnTailPost (post : SepProp) : List Val → SepProp := fun _ => post

/-! ## 4. Epilogue (`B185..B188`) -/

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : Nat → BitVec 64) (post : SepProp)

theorem ir_epilogue_185 (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
    (outBytes : List (BitVec 8)) (pa sa : Nat) (R : SepProp)
    (_hsret_b : sretPtr.toNat + 0x22 ≤ 2 ^ 64) (hlen32 : outBytes.length = 32)
    (hbuf_ne : bufPtr ≠ 0#64)
    (hfin : (ptsTo sretPtr .full outBytes ∗ ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
             ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗ m.Heap pa sa ∗ R) ⊢ post) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 185
      [.i64 32#64, .i64 sretPtr, .i64 (BitVec.zeroExtend 64 (encIdx.setWidth 16)), .i64 selfPtr]
      (ptsToUninit (ab 0) 444 ∗
       ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
       ptsToU64 (ab 0 + 452#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 460#64) .full 32#64 ∗
       ptsToUninit (ab 0 + 468#64) 848 ∗
       ptsTo bufPtr .full outBytes ∗ m.Block bufPtr 32 ∗
       ptsToUninit sretPtr 0x22 ∗
       ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  let a0 := ab 0
  have h16 : outBytes = outBytes.take 16 ++ outBytes.drop 16 := (List.take_append_drop 16 outBytes).symm
  have ht16 : (outBytes.take 16).length = 16 := by simp [hlen32]
  have hd16 : (outBytes.drop 16).length = 16 := by simp [hlen32]
  have hbuf_sp : ptsTo bufPtr .full outBytes =
      (ptsTo bufPtr .full (outBytes.take 16) ∗ ptsTo (bufPtr + 16#64) .full (outBytes.drop 16)) := by
    conv_lhs => rw [h16]
    rw [ptsTo_append (by omega), ht16]
  have hsret_sp : ptsToUninit sretPtr 0x22 = (ptsToUninit sretPtr 32 ∗ ptsToUninit (sretPtr + 0x20#64) 2) := by
    rw [show (0x22 : Nat) = 32 + 2 from rfl, ptsToUninit_add (by decide)]
  have h32_sp : ptsToUninit sretPtr 32 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]
  -- B185: 32 == 32 -> B186
  ir_enter
  ir_branch_bv hbr
  · exfalso; simp at hbr
  -- B186: load (32, bufPtr), store idx16 at sretPtr + 0x20, loadPairQ/storePairQ 32B
  ir_enter
  ir_sep_rw [hbuf_sp, hsret_sp, h32_sp]
  ir_steps
  ir_branch_bv hbr2
  · exfalso; simp at hbr2
  -- B187: dealloc(bufPtr, 32, 1)
  ir_enter
  have hbuf_uninit : (ptsTo bufPtr .full (outBytes.take 16) ∗ ptsTo (bufPtr + 16#64) .full (outBytes.drop 16)) ⊢
      |==> ptsToUninit bufPtr 32 := by
    rw [← hbuf_sp]
    simpa [hlen32] using ptsTo_uninit_of_full bufPtr outBytes
  ir_sep_rw [hbuf_uninit]
  ir_call (freeBlockBudgetSpec m.Heap m.Block bufPtr 32 pa sa deallocSN)
  · -- B188: enc.idx += 1, ret
    ir_steps; ir_enter
    have ha0_re :
        (ptsToUninit a0 444 ∗ ptsToU64 (a0 + 444#64) .full 32#64 ∗
         ptsToU64 (a0 + 452#64) .full bufPtr ∗ ptsToU64 (a0 + 460#64) .full 32#64 ∗
         ptsToUninit (a0 + 468#64) 848) ⊢ |==> VDec.IR.allocasUninit ab pnIR.allocas 0 := by
      have hu1 := ptsToU64_to_uninit (a0 + 444#64) 32#64
      have hu2 := ptsToU64_to_uninit (a0 + 452#64) bufPtr
      have hu3 := ptsToU64_to_uninit (a0 + 460#64) 32#64
      have hb1 := sepConj_mono (bupd_intro (ptsToUninit a0 444))
        (sepConj_mono hu1 (sepConj_mono hu2 (sepConj_mono hu3 (bupd_intro (ptsToUninit (a0 + 468#64) 848)))))
      refine Entails.trans hb1 (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (bupd_sepConj _ _)))) (Entails.trans (sepConj_mono_right _
        (sepConj_mono_right _ (bupd_sepConj _ _))) (Entails.trans (sepConj_mono_right _
        (bupd_sepConj _ _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))))
      simp only [VDec.IR.allocasUninit, pnIR_allocas, sepConj_emp, ← sepConj_assoc]
      have hjoin :
          ((((ptsToUninit a0 444 ∗ ptsToUninit (a0 + 444#64) 8) ∗ ptsToUninit (a0 + 452#64) 8) ∗
           ptsToUninit (a0 + 460#64) 8) ∗ ptsToUninit (a0 + 468#64) 848) = ptsToUninit a0 1316 := by
        rw [show a0 + 444#64 = a0 + BitVec.ofNat 64 444 from rfl, ← ptsToUninit_add (by decide : 444 + 8 ≤ 2 ^ 64),
            show a0 + 452#64 = a0 + BitVec.ofNat 64 452 from rfl, ← ptsToUninit_add (by decide : 452 + 8 ≤ 2 ^ 64),
            show a0 + 460#64 = a0 + BitVec.ofNat 64 460 from rfl, ← ptsToUninit_add (by decide : 460 + 8 ≤ 2 ^ 64),
            show a0 + 468#64 = a0 + BitVec.ofNat 64 468 from rfl, ← ptsToUninit_add (by decide : 468 + 848 ≤ 2 ^ 64)]
      exact Entails.of_eq hjoin
    ir_sep_rw [ha0_re]
    ir_steps
    have hsret_re :
        (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (outBytes.take 16) 0)) ∗
         ptsTo (sretPtr + 16#64) .full (leBytes128 (word128OfBytesLE (outBytes.drop 16) 0))) =
        ptsTo sretPtr .full outBytes := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := outBytes.take 16) (by omega),
          AtomSep.Pure.leBytes128_word128OfBytesLE (xs := outBytes.drop 16) (by omega)]
      simp only [List.drop_zero, List.take_take, Nat.min_self,
        List.take_of_length_le (Nat.le_of_eq hd16)]
      conv_rhs => rw [h16]
      rw [ptsTo_append (by omega), ht16]
    have hidx_tr : BitVec.truncate 16 (BitVec.zeroExtend 64 (encIdx.setWidth 16)) = encIdx.setWidth 16 := by
      bv_omega
    have hheap_le : m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund 32) sa ⊢ m.Heap pa sa :=
      m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
    rw [hidx_tr]
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (outBytes.take 16) 0)) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes128 (word128OfBytesLE (outBytes.drop 16) 0))) ∗
       ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund 32) sa ∗ R) ∗
      VDec.IR.allocasUninit ab pnIR.allocas 0) ?_
    rw [hsret_re]
    refine sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ hheap_le)))) hfin)

/-! ## 5. `.polys` Fast Path Loop (`B2..B7 → B185`) -/

private theorem polyComputeAtPhysCost_le_need (len : Nat) :
    polyComputeAtPhysCost len ≤ polyComputeAtPhysNeed len := by
  cases len with
  | zero =>
    simp only [polyComputeAtPhysCost, polyComputeAtPhysNeed,
      VerifiedLibraries.Mallocng.Pure.mallocRetainedCost]; omega
  | succ n =>
    cases n with
    | zero =>
      simp only [polyComputeAtPhysCost, polyComputeAtPhysNeed,
        VerifiedLibraries.Mallocng.Pure.mallocRetainedCost,
        VerifiedLibraries.Mallocng.Pure.reallocPhysCost]; omega
    | succ k =>
      simp only [polyComputeAtPhysCost, polyComputeAtPhysNeed,
        VerifiedLibraries.Mallocng.Pure.mallocRetainedCost]; omega

private theorem push_two_bytes_append (bufPtr : BitVec 64) (acc : List (BitVec 8)) (b0 b1 : BitVec 8)
    (hle : acc.length + 2 ≤ 32) :
    (ptsTo bufPtr .full acc ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 acc.length) .full b0 ∗
     ptsToU8 (bufPtr + BitVec.ofNat 64 (acc.length + 1)) .full b1) =
    ptsTo bufPtr .full (acc ++ [b0, b1]) := by
  have h1 : (ptsTo bufPtr .full acc ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 acc.length) .full b0) =
      ptsTo bufPtr .full (acc ++ [b0]) := by
    unfold ptsToU8; rw [← ptsTo_append (by simp; omega)]
  have h2 : (ptsTo bufPtr .full (acc ++ [b0]) ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 (acc.length + 1)) .full b1) =
      ptsTo bufPtr .full ((acc ++ [b0]) ++ [b1]) := by
    unfold ptsToU8
    rw [show acc.length + 1 = (acc ++ [b0]).length by simp, ← ptsTo_append (by simp; omega)]
  rw [← sepConj_assoc, h1, h2, List.append_assoc]; rfl

theorem ir_polys_loop_4 (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
    (polys : List Poly) (pa sa paEnd saEnd : Nat) (R : SepProp)
    (hlen16 : polys.length = 16) (hmax : ∀ p ∈ polys, 2 * p.coefficients.length ≤ MAX_MALLOC_REQ)
    (hsret_b : sretPtr.toNat + 0x22 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa_ge : paEnd + evalListPhys polys ≤ pa) (hsa_ge : saEnd + evalListSlots polys ≤ sa)
    (hfin : ∀ pa' sa', paEnd ≤ pa' → saEnd ≤ sa' →
      (ptsTo sretPtr .full (chunkAtLoopVal (encIdx.setWidth 16) 0 16 { idx := encIdx, s := .polys polys }).2.toList ∗
       ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa' sa' ∗ R) ⊢ post) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 2
      [.i64 selfPtr, .i64 (BitVec.zeroExtend 64 (encIdx.setWidth 16)), .i64 sretPtr]
      (ptsToUninit (ab 0) 444 ∗
       ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
       ptsToU64 (ab 0 + 452#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 460#64) .full 0#64 ∗
       ptsToUninit (ab 0 + 468#64) 848 ∗
       ptsToUninit bufPtr 32 ∗ m.Block bufPtr 32 ∗
       ptsToUninit sretPtr 0x22 ∗
       ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  let idx16 := encIdx.setWidth 16
  ir_enter
  suffices hloop : ∀ (rem i : Nat) (acc : List (BitVec 8)) (pa_i sa_i : Nat),
      i + rem = 16 → 1 ≤ rem → acc.length = 2 * i →
      paEnd + evalListPhys (polys.drop i) ≤ pa_i →
      saEnd + evalListSlots (polys.drop i) ≤ sa_i →
      (∀ pa' sa', paEnd ≤ pa' → saEnd ≤ sa' →
        (ptsTo sretPtr .full (acc ++ (chunkAtLoopVal idx16 i rem { idx := encIdx, s := .polys polys }).2.toList) ∗
         ptsToU16 (sretPtr + 0x20#64) .full idx16 ∗
         ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
         PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pa' sa' ∗ R) ⊢ post) →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 4
        [.i64 ((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)), .i64 (BitVec.zeroExtend 64 idx16),
         .i64 (BitVec.ofNat 64 rem), .i64 sretPtr, .i64 selfPtr]
        (ptsToUninit (ab 0) 444 ∗
         ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
         ptsToU64 (ab 0 + 452#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 460#64) .full (BitVec.ofNat 64 (2 * i)) ∗
         ptsToUninit (ab 0 + 468#64) 848 ∗
         ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
         m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
         ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
         PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pa_i sa_i ∗ R)
        (pnTailPost post) by
    have h0 := hloop 16 0 [] pa sa rfl (by omega) rfl (by simpa using hpa_ge) (by simpa using hsa_ge)
      (by simpa using hfin)
    have ha18 : selfPtr + 0x18#64 = (selfPtr + 8#64) + BitVec.ofNat 64 (0 * 24 + 16) := by
      rw [BitVec.add_assoc]; rfl
    rw [ha18]
    refine VDec.IR.IRReaches.conseq ?_ h0
    rw [ptsTo_nil, show bufPtr + BitVec.ofNat 64 0 = bufPtr by simp]; sep_perm
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i acc pa_i sa_i hsum _ hacc hpa_i hsa_i hfin_i
    have hi : i < 16 := by omega
    have hi_len : i < polys.length := by omega
    set pi := polys[i]'hi_len
    have hpi_max : 2 * pi.coefficients.length ≤ MAX_MALLOC_REQ := hmax pi (List.getElem_mem hi_len)
    have hpa_drop := evalListPhys_drop hi_len
    have hsa_drop := evalListSlots_drop hi_len
    have hpa_need : polyComputeAtPhysNeed pi.coefficients.length ≤ pa_i := by dsimp only [pi]; omega
    have hsa_need : polyComputeAtSlotsCost pi.coefficients.length ≤ sa_i := by dsimp only [pi]; omega
    have hpa_cost_le := polyComputeAtPhysCost_le_need pi.coefficients.length
    -- B4: focus PolyOwn at i, load (ptr, len), call Poly::compute_at
    ir_enter
    ir_sep_rw [polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_len]
    have hopen_i : PolyOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full pi ⊢
        ∃ₛ cPtr_i : BitVec 64, ∃ₛ Rslot : SepProp,
          ⌜cPtr_i.toNat + 2 * pi.coefficients.length ≤ 2 ^ 64 ∧
           ((ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr_i ∗
             ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pi.coefficients.length) ∗
             ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗ Rslot) ⊢
            PolyOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full pi)⌝ ∗
          ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr_i ∗
          ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pi.coefficients.length) ∗
          ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗ Rslot := by
      unfold PolyOwn Defs.SpqrFlatVecOwn
      apply AtomSep.sepExists_elim; intro cap_i
      apply AtomSep.sepExists_elim; intro cPtr_i
      apply pure_sepConj_elim_left; intro ⟨h24, hmul, hle, h63, h2c, hne, hal, hcb⟩
      have hlen_c := gf16ListLeBytes_length pi.coefficients
      have hdiv2 : (gf16ListLeBytes pi.coefficients).length / 2 = pi.coefficients.length := by omega
      rw [hdiv2] at hle ⊢
      refine Entails.trans ?_ (sepExists_intro _ cPtr_i)
      by_cases hc0 : cap_i = 0
      · subst hc0
        have h0 : pi.coefficients = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine Entails.trans ?_ (sepExists_intro _ (ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full 0#64))
        refine pure_sepConj_intro_left ⟨by omega, ?_⟩ ?_
        · refine Entails.trans ?_ (sepExists_intro _ 0)
          refine Entails.trans ?_ (sepExists_intro _ cPtr_i)
          refine pure_sepConj_intro_left ⟨h24, by omega, by omega, h63, h2c, hne, hal, hcb⟩ ?_
          simp [h0, gf16ListLeBytes, ptsTo_nil, sepConj_emp]; sep_perm
        · simp [h0, gf16ListLeBytes, ptsTo_nil]; sep_perm
      · let Rslot : SepProp :=
          ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap_i) ∗
          ptsToUninit (cPtr_i + BitVec.ofNat 64 (pi.coefficients.length * 2)) ((cap_i - pi.coefficients.length) * 2) ∗
          m.Block cPtr_i (cap_i * 2)
        refine Entails.trans ?_ (sepExists_intro _ Rslot)
        refine pure_sepConj_intro_left ⟨by omega, ?_⟩ ?_
        · refine Entails.trans ?_ (sepExists_intro _ cap_i)
          refine Entails.trans ?_ (sepExists_intro _ cPtr_i)
          refine pure_sepConj_intro_left ⟨h24, by omega, by omega, h63, h2c, hne, hal, hcb⟩ ?_
          simp [hc0, Rslot]; sep_perm
        · simp [hc0, Rslot]; sep_perm
    ir_sep_rw [hopen_i]
    ir_exists cPtr_i; ir_exists Rslot; ir_pure_left ⟨hcptr_b2, hreclose_i⟩
    have hslot8 : ((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64 =
        ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64 := by
      have h1 : BitVec.ofNat 64 (i * 24 + 16) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (24 * i) + 8#64 := by
        rw [show i * 24 + 16 = 24 * i + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      rw [BitVec.add_assoc (selfPtr + 8#64), h1, ← BitVec.add_assoc]
    have hslot16 : (((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) + 8#64 =
        ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64 := by
      rw [hslot8, BitVec.add_assoc]; rfl
    ir_sep_rw [show ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr_i =
        ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) .full cPtr_i by rw [hslot8],
      show ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pi.coefficients.length) =
        ptsToU64 ((((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) + 8#64) .full (BitVec.ofNat 64 pi.coefficients.length) by
          rw [hslot16]]
    ir_steps
    clear hopen_i
    refine VDec.IR.wpOps_call1
      (R := ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) .full cPtr_i ∗
        ptsToU64 ((((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) + 8#64) .full
          (BitVec.ofNat 64 pi.coefficients.length) ∗
        Rslot ∗ PolySliceOwn m.Block (selfPtr + 8#64) .full (polys.take i) ∗
        PolySliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (polys.drop (i + 1)) ∗
        ptsToUninit (ab 0) 444 ∗ ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
        ptsToU64 (ab 0 + 452#64) .full bufPtr ∗ ptsToU64 (ab 0 + 460#64) .full (BitVec.ofNat 64 (2 * i)) ∗
        ptsToUninit (ab 0 + 468#64) 848 ∗ ptsTo bufPtr .full acc ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗ m.Block bufPtr 32 ∗
        ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗ R)
      (pnCallees_computeAt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv cPtr_i .full pi (GF16.new idx16) pa_i sa_i) ?_ (fun evalRes => ?_)
    · dsimp only [abiCallSpec, VDec.Lift.abiCallPre, polyComputeAtOnceInvSpec,
        VDec.IR.envGetList, VDec.IR.envGet, VDec.Lift.regsOfArgs]
      have hidx_eq : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 idx16))) =
          (GF16.new idx16).value := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [GF16.new, BitVec.truncate_eq_setWidth, hk]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, rfl, hidx_eq, hcptr_b2, hpi_max, hpa_need, hsa_need⟩ Entails.rfl))
      sep_perm
    · simp only [abiCallSpec, VDec.Lift.abiCallPost_1, polyComputeAtOnceInvSpec,
        VDec.IR.envGetList, VDec.IR.envGet]
      ir_pure_left heval
      ir_sep_rw [PolyEval.polyComputeAtOncePost_to_inv pl pi.coefficients.length]
      ir_steps
      ir_branch_bv hbr4; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr4
        have := congrArg BitVec.toNat hbr4; simp at this; omega
      -- B6: store hi byte at bufPtr + 2*i
      ir_enter
      have hbuf_sp2 : ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) =
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i + 1)) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * (i + 1))) (32 - 2 * (i + 1))) := by
        rw [show 32 - 2 * i = 1 + (1 + (32 - 2 * (i + 1))) by omega,
            ptsToUninit_add (by omega), ptsToUninit_add (by omega),
            bv_add_ofNat_add, bv_add_ofNat_add,
            show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      ir_sep_rw [hbuf_sp2]
      have h2i_1 : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := by rw [BitVec.ofNat_add]
      ir_steps
      ir_branch_bv hbr6; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr6
        rw [h2i_1] at hbr6; have := congrArg BitVec.toNat hbr6; simp at this; omega
      -- B3: store lo byte at bufPtr + 2*i + 1, advance
      ir_enter; ir_steps
      have hhi_b : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)) >>> 8) =
          ((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbit := congrArg (fun x : BitVec 16 => x.getLsbD (8 + k)) heval
        simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          hk, decide_true, Bool.true_and, show 8 + k < 16 by omega,
          show 8 + k < 32 by omega, show 8 + k < 64 by omega] at hbit ⊢
        exact hbit
      have hlo_b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)) =
          (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbit := congrArg (fun x : BitVec 16 => x.getLsbD k) heval
        simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
          hk, decide_true, Bool.true_and, show k < 16 by omega, show k < 32 by omega,
          show k < 64 by omega] at hbit ⊢
        exact hbit
      have h2i_2 : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by
        rw [← BitVec.ofNat_add]; congr 1
      have hpush :
          (ptsTo bufPtr .full acc ∗
           ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i)) .full
             (BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)) >>> 8)) ∗
           ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i + 1)) .full
             (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)))) =
          ptsTo bufPtr .full (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8]) := by
        rw [hhi_b, hlo_b, ← hacc]
        exact push_two_bytes_append bufPtr acc _ _ (by omega)
      have hreclose_slice :
          (ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) .full cPtr_i ∗
           ptsToU64 ((((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) + 8#64) .full
             (BitVec.ofNat 64 pi.coefficients.length) ∗
           ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗ Rslot ∗
           PolySliceOwn m.Block (selfPtr + 8#64) .full (polys.take i) ∗
           PolySliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (polys.drop (i + 1))) ⊢
          PolySliceOwn m.Block (selfPtr + 8#64) .full polys := by
        rw [hslot16, hslot8, polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_len]
        refine Entails.trans (by sep_perm : _ ⊢
          PolySliceOwn m.Block (selfPtr + 8#64) .full (polys.take i) ∗
          (ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr_i ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pi.coefficients.length) ∗
           ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗ Rslot) ∗
          PolySliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (polys.drop (i + 1))) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _ hreclose_i)
      have hstep_val :
          acc ++ (chunkAtLoopVal idx16 i (rem' + 1) { idx := encIdx, s := .polys polys }).2.toList =
          (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8]) ++
          (chunkAtLoopVal idx16 (i + 1) rem' { idx := encIdx, s := .polys polys }).2.toList := by
        rw [chunkAtLoopVal_step idx16 hi, pointAtVal_polys encIdx hlen16 hi idx16]
        simp [pi, List.append_assoc]
      cases rem' with
      | zero =>
        ir_branch_bv hbr3; swap
        · exfalso; simp at hbr3
        ir_sep_rw [hreclose_slice]
        have hlen32 : (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8]).length = 32 := by simp; omega
        rw [h2i_2, show 2 * (i + 1) = 32 by omega]
        refine VDec.IR.IRReaches.conseq ?_ (ir_epilogue_185 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post selfPtr sretPtr bufPtr encIdx
          (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8])
          (pa_i - polyComputeAtPhysCost pi.coefficients.length)
          (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
          (PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗ ptsToU8 lseAddr dqLse lseFlag ∗
            SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
          hsret_b hlen32 hbuf_ne ?_)
        · rw [← hpush, show 32 - 32 = 0 by rfl, ptsToUninit_zero,
              show BitVec.ofNat 64 (2 * i) + OfNat.ofNat 2 = 32#64 by
                rw [show BitVec.ofNat 64 (2 * i) + OfNat.ofNat 2 = BitVec.ofNat 64 (2 * (i + 1)) from h2i_2,
                    show 2 * (i + 1) = 32 by omega]]
          sep_perm
        · have hfin' := hfin_i (pa_i - polyComputeAtPhysCost pi.coefficients.length)
            (sa_i - polyComputeAtSlotsCost pi.coefficients.length) (by dsimp only [pi] at *; omega) (by dsimp only [pi] at *; omega)
          rw [hstep_val] at hfin'; dsimp [chunkAtLoopVal] at hfin'; rw [List.append_nil] at hfin'
          exact Entails.trans (by sep_perm) hfin'
      | succ rem'' =>
        ir_branch_bv hbr3
        · exfalso; simp only [beq_iff_eq] at hbr3
          have := congrArg BitVec.toNat hbr3; simp at this; omega
        ir_sep_rw [hreclose_slice]
        have hrem_eq : BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem'' + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]
          simp; omega
        have haddr_next : ((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 24#64 =
            (selfPtr + 8#64) + BitVec.ofNat 64 ((i + 1) * 24 + 16) := by
          rw [bv_add_ofNat_add, show i * 24 + 16 + 24 = (i + 1) * 24 + 16 by omega]
        have h2i_2' : BitVec.ofNat 64 (2 * i) + OfNat.ofNat 2 = BitVec.ofNat 64 (2 * (i + 1)) := h2i_2
        rw [hrem_eq, haddr_next, h2i_2']
        refine VDec.IR.IRReaches.conseq ?_ (ih (i + 1)
          (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8])
          (pa_i - polyComputeAtPhysCost pi.coefficients.length)
          (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
          (by omega) (by omega) (by simp; omega) (by dsimp only [pi] at *; omega) (by dsimp only [pi] at *; omega)
          (fun pa' sa' hp hs => by rw [← hstep_val]; exact hfin_i pa' sa' hp hs))
        rw [← hpush]; sep_perm

end Blocks

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase
