/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64ErasedBridges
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
public import GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` V5 Base, Epilogue, & `.polys` Fast Path

Provides the ProofLib V5 `MidProg` / `Arm64EnvCtx` (`pnProg`, `pnExt`, `pnLower_ok`, `pnCtx`),
pure cost/step helpers (`PolyEncoderNextChunkBound`, `evalListPhys`/`Slots`, `interpListPhys`/`Slots`,
`chunkAtLoopVal_step`), `.rodata` extraction & SIMD slot invariants (`PnRodataSlots`, `SimdRegsOk`),
the epilogue (`v5_epilogue_186`), and the `.polys` fast path (`v5_polys_loop_2`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase

open Arm64
open Arm64.Obj (pageSize)
open Arm64.Process (ProcessOutcome pageAlignUp)
open AtomSep (
  MachineRegs AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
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
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSym)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly Point PolyEncoder Chunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes
  PolyOwn PointOwn PolySliceOwn PointSliceOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps onceCallSym storageAtom)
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
open GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp (
  spqrPolyNextChunk_cc spqrPolyNextChunk_ccTable spqrPolyNextChunk_hints
  spqrPolyNextChunk_l2 spqrPolyNextChunk_lowerSoundWith_liveVeneers
)
open ProofLib.V4 (Val V4Fn V4CallSpec SymId CallConvId AllocaId BlockId)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64AtomCalleeDesc Arm64AbiLowerSoundTermNoTpidrWith
  arm64V4Arch FrameChunksAbLayout AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx)

/-! ## 1. V5 Program, External Environment, & Lowering Soundness -/

@[expose] def pnEntrySym : SymId := 100

@[expose] def pnProg : MidProg :=
  MidProg.empty.add pnEntrySym {
    cc := 0
    fn := spqrPolyNextChunk_l2
    abPred := FrameChunksAbLayout spqrPolyNextChunk_hints.frameSize spqrPolyNextChunk_hints.chunks
  }

@[expose] def pnMaxCalleeStack (allocSN deallocSN reallocSN hwcapStackNeed : Nat) : Nat :=
  464 + hwcapStackNeed + allocSN + reallocSN + deallocSN

def pnZeroRegs : MachineRegs := default

@[expose] def pnRegsOfGpr (xs : List (BitVec 64)) : MachineRegs :=
  { pnZeroRegs with
    x0 := xs.getD 0 0#64
    x1 := xs.getD 1 0#64
    x2 := xs.getD 2 0#64
    x3 := xs.getD 3 0#64
    x4 := xs.getD 4 0#64
    x5 := xs.getD 5 0#64
    x6 := xs.getD 6 0#64
    x7 := xs.getD 7 0#64 }

@[expose] def pnV4GprSpec (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets
    (fun xs => abi.pre (pnRegsOfGpr xs))
    (fun xs rs => abi.post (pnRegsOfGpr xs) (pnRegsOfGpr rs))

@[expose] def pnSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.atomAddr polyComputeAtAtom.id
  | 4 => pl.atomAddr cst16_off280Atom.id
  | 5 => pl.atomAddr cst16_off230Atom.id
  | 6 => pl.atomAddr cst16_off250Atom.id
  | 7 => pl.atomAddr cst8_off30Atom.id
  | 8 => pl.atomAddr cst16_off260Atom.id
  | 9 => pl.atomAddr cst16_off270Atom.id
  | 10 => pl.atomAddr cst16_off290Atom.id
  | 11 => pl.atomAddr cst16_off2a0Atom.id
  | 12 => pl.atomAddr cst8_off28Atom.id
  | 13 => pl.atomAddr cst16_off240Atom.id
  | 14 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom.id
  | 16 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom.id
  | 17 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom.id
  | 18 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom.id + 10#64
  | 19 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom.id + 20#64
  | 20 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom.id + 30#64
  | 21 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom.id
  | 22 => pl.symAddr rustDeallocSym
  | 23 => pl.symAddr "memcpy"
  | 24 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_234Atom.id
  | 25 => pl.atomAddr storageAtom.id + 16#64
  | 26 => pl.atomAddr storageAtom.id
  | 27 => pl.atomAddr gf16Mul2UnreducedAtom.id
  | 28 => pl.atomAddr storageAtom.id + 8#64
  | 29 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_0Atom.id
  | 30 => pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_2Atom.id
  | 31 => pl.symAddr onceCallSym
  | 34 => pl.atomAddr polyLagrangePrepAtom.id
  | 35 => pl.atomAddr polyLagrangeCompAtom.id
  | 36 => pl.atomAddr dropGluePoly16Atom.id
  | 100 => pl.atomAddr polyEncoderNextChunkAtom.id
  | s => match spqrPolyNextChunk_hints.callees.find? (fun d => d.sym == s) with
         | some d => pl.resolveTarget d.target d.addend
         | none => 0#64

@[expose] def pnStackOf (allocSN deallocSN reallocSN hwcapStackNeed : Nat) : SymId → Nat
  | 100 => spqrPolyNextChunk_hints.frameSize + pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed
  | _ => pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed

/-- External callee environment for `spqrPolyNextChunk_l2`. -/
@[expose] def pnExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : Arm64EnvCtx :=
  { symAddr := pnSymAddr pl
    callConvs := spqrPolyNextChunk_ccTable
    callsInd := fun _ _ _ => False
    calls := fun sym cc spec =>
      match sym, cc with
      | 0, 1 => spec = pnV4GprSpec 1 0 0 rustNoAllocShimSpec
      | 1, 2 => ∃ pa sa, spec = pnV4GprSpec 2 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocSN)
      | 2, 3 => ∃ cP dq p x pa sa, spec = pnV4GprSpec 3 3 1 (polyComputeAtOnceInvSpec m cP dq p x pa sa
          allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      | 22, 6 => ∃ ptr req pa sa, spec = pnV4GprSpec 6 3 0 (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN)
      | 23, 3 => ∃ dq srcBs, spec = pnV4GprSpec 3 3 1 (memcpyUninitSpec dq srcBs)
      | 27, 7 => spec = pnV4GprSpec 7 3 2 gf16Mul2UnreducedSpec
      | 31, 8 => ∃ closurePtr optSlotPtr, spec = pnV4GprSpec 8 5 0
          (spqrOnceCallUnpackedSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
      | 34, 3 => ∃ sretPtr ptsPtr dq pts pa sa, spec = pnV4GprSpec 3 3 1
          (polyLagrangePrepRawOnceInvSpec pl m sretPtr ptsPtr dq pts pa sa allocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      | 35, 8 => ∃ coeffsPtr ptsPtr dq self pts i, spec = pnV4GprSpec 8 5 0
          (polyLagrangeCompOnceInvSpec pl coeffsPtr ptsPtr dq self pts i lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      | 36, 5 => ∃ basePtr bss pa sa, spec = pnV4GprSpec 5 1 0
          (dropGlueFlat16Spec m 2 basePtr bss pa sa deallocSN)
      | _, _ => False }

section CalleeHelpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)

theorem pnExt_noAlloc :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 0 1
      (pnV4GprSpec 1 0 0 rustNoAllocShimSpec) := rfl

theorem pnExt_alloc (pa sa : Nat) :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 1 2
      (pnV4GprSpec 2 2 1 (rdlAllocSpec m.Heap m.Block pa sa allocSN)) := ⟨pa, sa, rfl⟩

theorem pnExt_computeAt (cP : BitVec 64) (dq : Dfrac) (p : Poly) (x : GF16) (pa sa : Nat) :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 2 3
      (pnV4GprSpec 3 3 1 (polyComputeAtOnceInvSpec m cP dq p x pa sa
        allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)) :=
  ⟨cP, dq, p, x, pa, sa, rfl⟩

theorem pnExt_dealloc (ptr : BitVec 64) (req pa sa : Nat) :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 22 6
      (pnV4GprSpec 6 3 0 (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deallocSN)) :=
  ⟨ptr, req, pa, sa, rfl⟩

theorem pnExt_memcpy (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 23 3
      (pnV4GprSpec 3 3 1 (memcpyUninitSpec dq srcBs)) := ⟨dq, srcBs, rfl⟩

theorem pnExt_mul2 :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 27 7
      (pnV4GprSpec 7 3 2 gf16Mul2UnreducedSpec) := rfl

theorem pnExt_once (closurePtr optSlotPtr : BitVec 64) :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 31 8
      (pnV4GprSpec 8 5 0 (spqrOnceCallUnpackedSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
        0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)) :=
  ⟨closurePtr, optSlotPtr, rfl⟩

theorem pnExt_lagrangePrep (sretPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt) (pa sa : Nat) :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 34 3
      (pnV4GprSpec 3 3 1 (polyLagrangePrepRawOnceInvSpec pl m sretPtr ptsPtr dq pts pa sa
        allocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)) :=
  ⟨sretPtr, ptsPtr, dq, pts, pa, sa, rfl⟩

theorem pnExt_lagrangeComp (coeffsPtr ptsPtr : BitVec 64) (dq : Dfrac) (self : Poly) (pts : List Pt) (i : Nat) :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 35 8
      (pnV4GprSpec 8 5 0 (polyLagrangeCompOnceInvSpec pl coeffsPtr ptsPtr dq self pts i
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)) :=
  ⟨coeffsPtr, ptsPtr, dq, self, pts, i, rfl⟩

theorem pnExt_drop16 (basePtr : BitVec 64) (bss : List (List (BitVec 8))) (pa sa : Nat) :
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls 36 5
      (pnV4GprSpec 5 1 0 (dropGlueFlat16Spec m 2 basePtr bss pa sa deallocSN)) :=
  ⟨basePtr, bss, pa, sa, rfl⟩

end CalleeHelpers

private theorem pn_live_relocs_in_nextChunkCallOffsets :
    polyEncoderNextChunkAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if spqrPolyNextChunk_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          nextChunkCallOffsets.contains r.offset
        else true
      else true) = true := by decide +kernel

theorem pnLiveVeneers_of_placement {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrPolyNextChunkPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded polyEncoderNextChunkAtom spqrPolyNextChunk_hints pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => ?_)
  have hall := List.all_eq_true.mp pn_live_relocs_in_nextChunkCallOffsets r hr
  have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hk with h | h <;> simp [h]
  rcases hlive with ⟨b, hb_mem, hb_dead, hb_lo, hb_hi⟩
  have hany : spqrPolyNextChunk_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb_mem, by simp [hb_dead, hb_lo, hb_hi]⟩
  simp only [hk', hany, ↓reduceIte] at hall
  exact hpl.ven_next_chunk r.offset (List.contains_iff_mem.mp hall)

private theorem fnSpecAt_pnV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId nArgs nRets stackNeed : Nat}
    {abi : AbiSpec} (hOk : AbiCallOk onExit entry ctx abi .sysv)
    (hStack : abi.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, abi.pre (pnRegsOfGpr (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb)) ⊢ abi.pre rb :=
      by exact fun _ => Entails.rfl)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢
      abi.post (pnRegsOfGpr (ProofLib.Arm64.V5.aapcs64GprVals nArgs rb))
        (pnRegsOfGpr (ProofLib.Arm64.V5.aapcs64GprVals nRets rb')) := by exact fun _ _ => Entails.rfl)
    (hA : nArgs ≤ 8 := by decide) (hR : nRets ≤ 8 := by decide) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed .sysv)
        (pnV4GprSpec ccId nArgs nRets abi)) :=
  FnSpecAt.ofAbiCallOk hStack hPre hPost hOk hA hR

theorem pnLower_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr polyEncoderNextChunkAtom.id) ctx
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
      spqrPolyNextChunk_cc
      (spqrPolyNextChunk_hints.frameSize + pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed)
      .sysv
      (FrameChunksAbLayout spqrPolyNextChunk_hints.frameSize spqrPolyNextChunk_hints.chunks)
      spqrPolyNextChunk_l2 := by
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_eval : ctx ⊢ SpqrPolyEvalCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx SpqrDropCodeCtx; sep_cancel)
  have hctx_mul2 : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans hctx_eval (by unfold SpqrPolyEvalCodeCtx Gf16CodeCtx; sep_cancel)
  refine spqrPolyNextChunk_lowerSoundWith_liveVeneers onExit pl ctx
    (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed)
    (fun _ => pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed)
    hcode (pnLiveVeneers_of_placement hpl) (fun _ _ => Nat.le_refl _) ?_ ?_ ?_
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [spqrPolyNextChunk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- sym 0, ccId 1: rustNoAllocShimSpec
      dsimp only [pnExt] at hcall; subst hcall
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 0 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 0 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact fnSpecAt_pnV4 hdeps.shim_ok (Nat.zero_le _)⟩
    · -- sym 1, ccId 2: rdlAllocSpec
      dsimp only [pnExt] at hcall; rcases hcall with ⟨pa, sa, rfl⟩
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 2 1 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact fnSpecAt_pnV4 (hdeps.alloc_ok pa sa) (by dsimp [pnMaxCalleeStack, rdlAllocSpec]; omega)⟩
    · -- sym 2, ccId 3: polyComputeAtOnceInvSpec
      dsimp only [pnExt] at hcall; rcases hcall with ⟨cP, dq, p, x, pa, sa, rfl⟩
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 3 1 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_atom_zero]
        exact fnSpecAt_pnV4
          (poly_compute_at_atom_ok m cP dq p x pa sa allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv hpl.eval hctx_eval hdeps hcpu)
          (by dsimp [pnMaxCalleeStack, polyComputeAtOnceInvSpec]; omega)⟩
    · -- sym 3: unreachable
      exact False.elim hcall
    · -- sym 15: unreachable
      exact False.elim hcall
    · -- sym 22, ccId 6: freeBlockBudgetSpec
      dsimp only [pnExt] at hcall; rcases hcall with ⟨ptr, req, pa, sa, rfl⟩
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 3 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact fnSpecAt_pnV4 (hdeps.dealloc_ok ptr req pa sa) (by dsimp [pnMaxCalleeStack, freeBlockBudgetSpec]; omega)⟩
    · -- sym 23, ccId 3: memcpyUninitSpec
      dsimp only [pnExt] at hcall; rcases hcall with ⟨dq, srcBs, rfl⟩
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 3 1 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact fnSpecAt_pnV4 (hdeps.memcpy_ok dq srcBs) (Nat.zero_le _)⟩
    · -- sym 27, ccId 7: gf16Mul2UnreducedSpec
      dsimp only [pnExt] at hcall; subst hcall
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 3 2 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 3 2 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_atom_zero]
        exact fnSpecAt_pnV4 (gf16_mul2_unreduced_atom_ok hctx_mul2 (hcpu.pmull_ok rfl)) (Nat.zero_le _)⟩
    · -- sym 31, ccId 8: spqrOnceCallUnpackedSpec
      dsimp only [pnExt] at hcall; rcases hcall with ⟨cp, op, rfl⟩
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 5 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_sym_zero]
        exact fnSpecAt_pnV4
          (spqr_once_call_unpacked_sym_ok cp op lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv hcpu)
          (by dsimp [pnMaxCalleeStack, spqrOnceCallUnpackedSpec]; omega)⟩
    · -- sym 32: unreachable
      exact False.elim hcall
    · -- sym 33: unreachable
      exact False.elim hcall
    · -- sym 34, ccId 3: polyLagrangePrepRawOnceInvSpec
      dsimp only [pnExt] at hcall; rcases hcall with ⟨sp, pp, dq, pts, pa, sa, rfl⟩
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 3 1 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_atom_zero]
        exact fnSpecAt_pnV4
          (poly_lagrange_prep_raw_atom_ok hpl.interp hctx_interp hdeps sp pp dq pts pa sa
            lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
          (by dsimp [pnMaxCalleeStack, polyLagrangePrepRawOnceInvSpec]; omega)⟩
    · -- sym 35, ccId 8: polyLagrangeCompOnceInvSpec
      dsimp only [pnExt] at hcall; rcases hcall with ⟨cp, pp, dq, self, pts, i, rfl⟩
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 5 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_atom_zero]
        exact fnSpecAt_pnV4
          (poly_lagrange_comp_atom_ok hpl.interp hctx_interp cp pp dq self pts i
            lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
          (by dsimp [pnMaxCalleeStack, polyLagrangeCompOnceInvSpec]; omega)⟩
    · -- sym 36, ccId 5: dropGlueFlat16Spec
      dsimp only [pnExt] at hcall; rcases hcall with ⟨bp, bss, pa, sa, rfl⟩
      have hcc_eq : calleeCc = ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      have hsig_eq : sig = CallSig.c 1 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
        Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      exact ⟨rfl, by
        rw [LinkPlacement.resolveTarget_atom_zero]
        exact fnSpecAt_pnV4
          (drop_glue_poly16_atom_ok m bp bss pa sa deallocSN hpl.drop hctx_drop hdeps.dealloc_ok)
          (by dsimp [pnMaxCalleeStack, dropGlueFlat16Spec]; omega)⟩
  · intro desc hmem
    simp only [spqrPolyNextChunk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [pnExt, pnSymAddr];
       first | (rw [LinkPlacement.resolveTarget_atom_zero]; rfl)
             | (dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase];
                rw [BitVec.add_zero]; rfl))
  · intro desc hmem
    simp only [spqrPolyNextChunk_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [pnExt, pnSymAddr];
       rw [LinkPlacement.resolveTarget_atom_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)

theorem pnExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    ∀ (sym : SymId) (ccId : CallConvId) (cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc)
      (sig : CallSig) (spec : V4CallSpec SepProp),
      pnProg.fns sym = none →
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).calls sym ccId spec →
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv).callConvs.lookup ccId = some cc →
      ProofLib.Arm64.V4.callConvToCallSig? cc (pnStackOf allocSN deallocSN reallocSN hwcapStackNeed sym) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit (pnSymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) := by
  have hctx_eval : ctx ⊢ SpqrPolyEvalCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx SpqrDropCodeCtx; sep_cancel)
  have hctx_mul2 : ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl :=
    Entails.trans hctx_eval (by unfold SpqrPolyEvalCodeCtx Gf16CodeCtx; sep_cancel)
  intro sym ccId cc sig spec _ hcall hcc hsig
  dsimp only [pnExt] at hcall hcc
  split at hcall
  · subst hcall
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 0 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 0 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4 hdeps.shim_ok (Nat.zero_le _)
  · rcases hcall with ⟨pa, sa, rfl⟩
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 2 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 2 1 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4 (hdeps.alloc_ok pa sa) (by dsimp [pnMaxCalleeStack, rdlAllocSpec]; omega)
  · rcases hcall with ⟨cP, dq, p, x, pa, sa, rfl⟩
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 3 1 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4
      (poly_compute_at_atom_ok m cP dq p x pa sa allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv hpl.eval hctx_eval hdeps hcpu)
      (by dsimp [pnMaxCalleeStack, polyComputeAtOnceInvSpec]; omega)
  · rcases hcall with ⟨ptr, req, pa, sa, rfl⟩
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 3 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4 (hdeps.dealloc_ok ptr req pa sa) (by dsimp [pnMaxCalleeStack, freeBlockBudgetSpec]; omega)
  · rcases hcall with ⟨dq, srcBs, rfl⟩
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 3 1 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4 (hdeps.memcpy_ok dq srcBs) (Nat.zero_le _)
  · subst hcall
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 2 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 3 2 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4 (gf16_mul2_unreduced_atom_ok hctx_mul2 (hcpu.pmull_ok rfl)) (Nat.zero_le _)
  · rcases hcall with ⟨cp, op, rfl⟩
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 5 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4
      (spqr_once_call_unpacked_sym_ok cp op lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv hcpu)
      (by dsimp [pnMaxCalleeStack, spqrOnceCallUnpackedSpec]; omega)
  · rcases hcall with ⟨sp, pp, dq, pts, pa, sa, rfl⟩
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 3 1 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4
      (poly_lagrange_prep_raw_atom_ok hpl.interp hctx_interp hdeps sp pp dq pts pa sa
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
      (by dsimp [pnMaxCalleeStack, polyLagrangePrepRawOnceInvSpec]; omega)
  · rcases hcall with ⟨cp, pp, dq, self, pts, i, rfl⟩
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 5 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4
      (poly_lagrange_comp_atom_ok hpl.interp hctx_interp cp pp dq self pts i
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hcpu)
      (by dsimp [pnMaxCalleeStack, polyLagrangeCompOnceInvSpec]; omega)
  · rcases hcall with ⟨bp, bss, pa, sa, rfl⟩
    have hcc_eq : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hsig_eq : sig = CallSig.c 1 0 (pnMaxCalleeStack allocSN deallocSN reallocSN hwcapStackNeed) .sysv :=
      Option.some.inj (hsig.symm.trans rfl)
    subst hsig_eq
    exact fnSpecAt_pnV4
      (drop_glue_poly16_atom_ok m bp bss pa sa deallocSN hpl.drop hctx_drop hdeps.dealloc_ok)
      (by dsimp [pnMaxCalleeStack, dropGlueFlat16Spec]; omega)
  · exact False.elim hcall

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

/-! ## 3. RODATA Constants, SIMD Register Invariants, & V5 Block Context -/

theorem rodata_extract_bytes {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : ObjDataAtom) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (roDataAtomLoaded_noRelocs hnorel hlen)))

/-- Constants loaded in `B8` and stored in `ab 0` slots `48..336` (plus `ab 0 + 136 = selfPtr + 8`). -/
@[expose] def PnRodataSlots (a0 selfPtr : BitVec 64) : SepProp :=
  ptsToU128 (a0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
  ptsToUninit (a0 + 64#64) 32 ∗
  ptsToU128 (a0 + 96#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
  ptsToUninit (a0 + 112#64) 8 ∗
  ptsToU64 (a0 + 120#64) .full 2#64 ∗
  ptsToUninit (a0 + 128#64) 8 ∗
  ptsToU64 (a0 + 136#64) .full (selfPtr + 8#64) ∗
  ptsToU128 (a0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
  ptsToU128 (a0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
  ptsToU128 (a0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
  ptsToUninit (a0 + 192#64) 8 ∗
  ptsToU128 (a0 + 288#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
  ptsToU128 (a0 + 304#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
  ptsToU128 (a0 + 320#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0)

theorem pnRodataSlots_to_uninit (a0 selfPtr : BitVec 64) :
    (PnRodataSlots a0 selfPtr ∗ ptsToUninit (a0 + 200#64) 88) ⊢
      |==> ptsToUninit (a0 + 48#64) 288 := by
  unfold PnRodataSlots
  have h1 := ptsToU128_to_uninit (a0 + 48#64) (word128OfBytesLE cst16_off240Atom.bytes 0)
  have h2 := ptsToU128_to_uninit (a0 + 96#64) (word128OfBytesLE cst16_off230Atom.bytes 0)
  have h3 := ptsToU64_to_uninit (a0 + 120#64) 2#64
  have h4 := ptsToU64_to_uninit (a0 + 136#64) (selfPtr + 8#64)
  have h5 := ptsToU128_to_uninit (a0 + 144#64) (word128OfBytesLE cst16_off270Atom.bytes 0)
  have h6 := ptsToU128_to_uninit (a0 + 160#64) (word128OfBytesLE cst16_off260Atom.bytes 0)
  have h7 := ptsToU128_to_uninit (a0 + 176#64) (word128OfBytesLE cst16_off250Atom.bytes 0)
  have h8 := ptsToU128_to_uninit (a0 + 288#64) (word128OfBytesLE cst16_off2a0Atom.bytes 0)
  have h9 := ptsToU128_to_uninit (a0 + 304#64) (word128OfBytesLE cst16_off290Atom.bytes 0)
  have h10 := ptsToU128_to_uninit (a0 + 320#64) (word128OfBytesLE cst16_off280Atom.bytes 0)
  have hcomb :
      (ptsToUninit (a0 + 48#64) 16 ∗ ptsToUninit (a0 + 64#64) 32 ∗
       ptsToUninit (a0 + 96#64) 16 ∗ ptsToUninit (a0 + 112#64) 8 ∗
       ptsToUninit (a0 + 120#64) 8 ∗ ptsToUninit (a0 + 128#64) 8 ∗
       ptsToUninit (a0 + 136#64) 8 ∗ ptsToUninit (a0 + 144#64) 16 ∗
       ptsToUninit (a0 + 160#64) 16 ∗ ptsToUninit (a0 + 176#64) 16 ∗
       ptsToUninit (a0 + 192#64) 8 ∗ ptsToUninit (a0 + 200#64) 88 ∗
       ptsToUninit (a0 + 288#64) 16 ∗ ptsToUninit (a0 + 304#64) 16 ∗
       ptsToUninit (a0 + 320#64) 16) = ptsToUninit (a0 + 48#64) 288 := by
    have mstep (off n k : Nat) (h : n + k ≤ 2 ^ 64) :
        (ptsToUninit (a0 + BitVec.ofNat 64 off) n ∗ ptsToUninit (a0 + BitVec.ofNat 64 (off + n)) k) =
        ptsToUninit (a0 + BitVec.ofNat 64 off) (n + k) := by
      rw [← bv_add_ofNat_add, ← ptsToUninit_add h]
    simp only [← sepConj_assoc]
    rw [mstep 48 16 32 (by decide), mstep 48 48 16 (by decide), mstep 48 64 8 (by decide),
        mstep 48 72 8 (by decide), mstep 48 80 8 (by decide), mstep 48 88 8 (by decide),
        mstep 48 96 16 (by decide), mstep 48 112 16 (by decide), mstep 48 128 16 (by decide),
        mstep 48 144 8 (by decide), mstep 48 152 88 (by decide), mstep 48 240 16 (by decide),
        mstep 48 256 16 (by decide), mstep 48 272 16 (by decide)]
  have bstep : ∀ {A B A' B' : SepProp}, (A ⊢ |==> A') → (B ⊢ |==> B') → (A ∗ B ⊢ |==> (A' ∗ B')) :=
    fun hA hB => Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
  have hb := bstep h1 (bstep h2 (bstep h3 (bstep h4 (bstep h5 (bstep h6 (bstep h7
    (bstep h8 (bstep h9 (bstep h10 (bupd_intro (ptsToUninit (a0 + 64#64) 32 ∗
      ptsToUninit (a0 + 112#64) 8 ∗ ptsToUninit (a0 + 128#64) 8 ∗
      ptsToUninit (a0 + 192#64) 8 ∗ ptsToUninit (a0 + 200#64) 88)))))))))))
  refine Entails.trans (by sep_perm) (Entails.trans hb (bupd_mono ?_))
  rw [← hcomb]; sep_perm

/-- Low 64-bit callee-saved SIMD register invariant (`d8, d9, d10`). -/
@[expose] def SimdRegsOk (v8 v9 v10 : BitVec 128) : Prop :=
  v8.truncate 64 = 0x1000080004000200#64 ∧
  v9.truncate 64 = 0x0003000200010000#64 ∧
  v10.truncate 64 = 0x0004000400040004#64

theorem simdRegsOk_of_preserveLow64 {v8 v9 v10 v8' v9' v10' : BitVec 128}
    (h : SimdRegsOk v8 v9 v10)
    (h8 : v8'.truncate 64 = v8.truncate 64)
    (h9 : v9'.truncate 64 = v9.truncate 64)
    (h10 : v10'.truncate 64 = v10.truncate 64) :
    SimdRegsOk v8' v9' v10' :=
  ⟨h8.trans h.1, h9.trans h.2.1, h10.trans h.2.2⟩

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

abbrev pnRetPost (post : SepProp) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun _ => |==> (post ∗ ptsToUninit (ab 0) 1328)

abbrev pnCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : AllocaId → BitVec 64) (post : SepProp) : MidBlockCtx arm64V4Arch .erased where
  prog := pnProg
  ext := pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := spqrPolyNextChunk_l2
  ab := ab
  post := pnRetPost post ab
  tailPost := pnRetPost post ab

/-! ## 4. Epilogue (`B186..B189`) -/

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : AllocaId → BitVec 64) (post : SepProp)

theorem v5_epilogue_186 (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
    (outBytes : List (BitVec 8)) (pa sa : Nat) (R : SepProp)
    (_hsret_b : sretPtr.toNat + 0x22 ≤ 2 ^ 64) (hlen32 : outBytes.length = 32)
    (hbuf_ne : bufPtr ≠ 0#64)
    (hfin : (ptsTo sretPtr .full outBytes ∗ ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
             ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗ m.Heap pa sa ∗ R) ⊢ post) :
    (ptsToUninit (ab 0) 456 ∗
     ptsToU64 (ab 0 + 456#64) .full 32#64 ∗
     ptsToU64 (ab 0 + 464#64) .full bufPtr ∗
     ptsToU64 (ab 0 + 472#64) .full 32#64 ∗
     ptsToUninit (ab 0 + 480#64) 848 ∗
     ptsTo bufPtr .full outBytes ∗ m.Block bufPtr 32 ∗
     ptsToUninit sretPtr 0x22 ∗
     ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 186
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 (encIdx.setWidth 16)), .int .w64 32#64] := by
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
  -- B186: 32 != 32 is false -> B187
  prog_steps_block
  -- B187: load (32, bufPtr), store idx16 at sretPtr + 0x20, copy 32B
  rw [hbuf_sp, hsret_sp, h32_sp]
  have hbuf_q0 : ptsTo bufPtr .full (outBytes.take 16) =
      ptsToU128 bufPtr .full (word128OfBytesLE (outBytes.take 16) 0) := by
    unfold ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := outBytes.take 16) (by omega),
        List.drop_zero, List.take_of_length_le (Nat.le_of_eq ht16)]
  have hbuf_q1 : ptsTo (bufPtr + 16#64) .full (outBytes.drop 16) =
      ptsToU128 (bufPtr + 16#64) .full (word128OfBytesLE (outBytes.drop 16) 0) := by
    unfold ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := outBytes.drop 16) (by omega),
        List.drop_zero, List.take_of_length_le (Nat.le_of_eq hd16)]
  rw [hbuf_q0, hbuf_q1]
  prog_steps_block
  -- B188: dealloc(bufPtr, 32, 1)
  have hbuf_re :
      (ptsToU128 bufPtr .full (word128OfBytesLE (outBytes.take 16) 0) ∗
       ptsToU128 (bufPtr + 16#64) .full (word128OfBytesLE (outBytes.drop 16) 0)) =
      ptsTo bufPtr .full outBytes := by
    rw [← hbuf_q0, ← hbuf_q1, ← hbuf_sp]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU128 bufPtr .full (word128OfBytesLE (outBytes.take 16) 0) ∗
     ptsToU128 (bufPtr + 16#64) .full (word128OfBytesLE (outBytes.drop 16) 0)) ∗ _) ?_
  rw [hbuf_re]
  prog_enter
  prog_steps_block
  prog_ext_call! (pnExt_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
    bufPtr 32 pa sa) => _
  -- B189: enc.idx += 1, ret []
  prog_steps_block
  have ha0_re :
      (ptsToUninit a0 456 ∗ ptsToU64 (a0 + 456#64) .full 32#64 ∗
       ptsToU64 (a0 + 464#64) .full bufPtr ∗ ptsToU64 (a0 + 472#64) .full 32#64 ∗
       ptsToUninit (a0 + 480#64) 848) ⊢ |==> ptsToUninit a0 1328 := by
    have hu1 := ptsToU64_to_uninit (a0 + 456#64) 32#64
    have hu2 := ptsToU64_to_uninit (a0 + 464#64) bufPtr
    have hu3 := ptsToU64_to_uninit (a0 + 472#64) 32#64
    have hb1 := sepConj_mono (bupd_intro (ptsToUninit a0 456))
      (sepConj_mono hu1 (sepConj_mono hu2 (sepConj_mono hu3 (bupd_intro (ptsToUninit (a0 + 480#64) 848)))))
    refine Entails.trans hb1 (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (bupd_sepConj _ _)))) (Entails.trans (sepConj_mono_right _
      (sepConj_mono_right _ (bupd_sepConj _ _))) (Entails.trans (sepConj_mono_right _
      (bupd_sepConj _ _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))))
    simp only [← sepConj_assoc]
    have hjoin :
        ((((ptsToUninit a0 456 ∗ ptsToUninit (a0 + 456#64) 8) ∗ ptsToUninit (a0 + 464#64) 8) ∗
         ptsToUninit (a0 + 472#64) 8) ∗ ptsToUninit (a0 + 480#64) 848) = ptsToUninit a0 1328 := by
      rw [show a0 + 456#64 = a0 + BitVec.ofNat 64 456 from rfl, ← ptsToUninit_add (by decide : 456 + 8 ≤ 2 ^ 64),
          show a0 + 464#64 = a0 + BitVec.ofNat 64 464 from rfl, ← ptsToUninit_add (by decide : 464 + 8 ≤ 2 ^ 64),
          show a0 + 472#64 = a0 + BitVec.ofNat 64 472 from rfl, ← ptsToUninit_add (by decide : 472 + 8 ≤ 2 ^ 64),
          show a0 + 480#64 = a0 + BitVec.ofNat 64 480 from rfl, ← ptsToUninit_add (by decide : 480 + 848 ≤ 2 ^ 64)]
    exact Entails.of_eq hjoin
  have hsret_re :
      (ptsToU128 sretPtr .full (word128OfBytesLE (outBytes.take 16) 0) ∗
       ptsToU128 (sretPtr + 16#64) .full (word128OfBytesLE (outBytes.drop 16) 0)) =
      ptsTo sretPtr .full outBytes := by
    unfold ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := outBytes.take 16) (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (xs := outBytes.drop 16) (by omega)]
    simp only [List.drop_zero, List.take_take, Nat.min_self,
      List.take_of_length_le (Nat.le_of_eq hd16)]
    conv_rhs => rw [h16]
    rw [ptsTo_append (by omega), ht16]
  have hheap_le : m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund 32) sa ⊢ m.Heap pa sa :=
    m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
  dsimp only [pnRetPost, Val.encodeLE]
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU128 sretPtr .full (word128OfBytesLE (outBytes.take 16) 0) ∗
      ptsToU128 (sretPtr + 16#64) .full (word128OfBytesLE (outBytes.drop 16) 0)) ∗
     ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
     ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
     m.Heap (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund 32) sa ∗ R) ∗
    (ptsToUninit a0 456 ∗ ptsToU64 (a0 + 456#64) .full 32#64 ∗
     ptsToU64 (a0 + 464#64) .full bufPtr ∗ ptsToU64 (a0 + 472#64) .full 32#64 ∗
     ptsToUninit (a0 + 480#64) 848)) ?_
  rw [hsret_re]
  refine Entails.trans (sepConj_mono
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hheap_le)))) hfin)
    ha0_re) (bupd_frame_l _ _)

/-! ## 5. `.polys` Fast Path Loop (`B2..B7 → B186`) -/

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

theorem v5_polys_loop_2 (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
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
    (ptsToUninit (ab 0) 456 ∗
     ptsToU64 (ab 0 + 456#64) .full 32#64 ∗
     ptsToU64 (ab 0 + 464#64) .full bufPtr ∗
     ptsToU64 (ab 0 + 472#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 480#64) 848 ∗
     ptsToUninit bufPtr 32 ∗ m.Block bufPtr 32 ∗
     ptsToUninit sretPtr 0x22 ∗
     ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
     PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 2
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 (encIdx.setWidth 16))] := by
  let idx16 := encIdx.setWidth 16
  prog_steps_block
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
      (ptsToUninit (ab 0) 456 ∗
       ptsToU64 (ab 0 + 456#64) .full 32#64 ∗
       ptsToU64 (ab 0 + 464#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 (2 * i)) ∗
       ptsToUninit (ab 0 + 480#64) 848 ∗
       ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
       m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
       ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa_i sa_i ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 4
        [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx16),
         .int .w64 ((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)), .int .w64 (BitVec.ofNat 64 rem)] by
    have h0 := hloop 16 0 [] pa sa rfl (by omega) rfl (by simpa using hpa_ge) (by simpa using hsa_ge)
      (by simpa using hfin)
    have ha18 : selfPtr + 0x18#64 = (selfPtr + 8#64) + BitVec.ofNat 64 (0 * 24 + 16) := by
      rw [BitVec.add_assoc]; rfl
    rw [ha18]
    refine Entails.trans ?_ h0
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
    rw [polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_len]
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
    refine Entails.trans (by sep_perm : _ ⊢ PolyOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full pi ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hopen_i) ?_
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepConj_assoc]
    refine AtomSep.sepExists_elim fun cPtr_i => AtomSep.sepExists_elim fun Rslot =>
      pure_sepConj_elim_left fun ⟨hcptr_b2, hreclose_i⟩ => ?_
    have hslot8 : ((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64 =
        ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64 := by
      have h1 : BitVec.ofNat 64 (i * 24 + 16) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (24 * i) + 8#64 := by
        rw [show i * 24 + 16 = 24 * i + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      rw [BitVec.add_assoc (selfPtr + 8#64), h1, ← BitVec.add_assoc]
    have hslot16 : (((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) + 8#64 =
        ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64 := by
      rw [hslot8, BitVec.add_assoc]; rfl
    rw [← hslot8, ← hslot16]
    clear hopen_i
    prog_enter
    prog_steps_block
    have hidx_eq : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 idx16))) =
        (GF16.new idx16).value := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [GF16.new, BitVec.truncate_eq_setWidth, hk]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗ ptsToU8 lseAddr dqLse lseFlag ∗
       SpqrOnceStorageInv pl ∗ hwcapInv ∗ m.Heap pa_i sa_i) ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
      (pnExt_computeAt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv cPtr_i .full pi (GF16.new idx16) pa_i sa_i)
      (xs := [cPtr_i, BitVec.ofNat 64 pi.coefficients.length,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 idx16))]) rfl rfl
      (by dsimp only [pnRegsOfGpr, polyComputeAtOnceInvSpec]
          exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hidx_eq, hcptr_b2, hpi_max, hpa_need, hsa_need⟩ Entails.rfl))
      (fun evalRes => ?_)
    dsimp only [pnRegsOfGpr, polyComputeAtOnceInvSpec]
    simp only [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun heval => ?_
    refine Entails.trans (by sep_perm : _ ⊢ polyComputeAtOncePost pl pi.coefficients.length ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (PolyEval.polyComputeAtOncePost_to_inv pl pi.coefficients.length)) ?_
    prog_steps_block
    prog_branch_true
    -- B6: store hi byte at bufPtr + 2*i
    have hbuf_sp2 : ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) 1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i + 1)) 1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * (i + 1))) (32 - 2 * (i + 1))) := by
      rw [show 32 - 2 * i = 1 + (1 + (32 - 2 * (i + 1))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          bv_add_ofNat_add, bv_add_ofNat_add,
          show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
    rw [hbuf_sp2]
    have h2i_1 : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := by rw [BitVec.ofNat_add]
    prog_steps_block
    prog_branch_true
    -- B3: store lo byte at bufPtr + 2*i + 1, advance
    rw [show bufPtr + BitVec.ofNat 64 (2 * i + 1) = bufPtr + (BitVec.ofNat 64 (2 * i) + 1#64) by rw [h2i_1]]
    prog_steps_block
    have hhi_b : BitVec.truncate 8 (BitVec.truncate 32 evalRes >>> 8) =
        ((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hbit := congrArg (fun x : BitVec 16 => x.getLsbD (8 + k)) heval
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        hk, decide_true, Bool.true_and, show 8 + k < 16 by omega,
        show 8 + k < 32 by omega] at hbit ⊢
      exact hbit
    have hlo_b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)) =
        (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hbit := congrArg (fun x : BitVec 16 => x.getLsbD k) heval
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        hk, decide_true, Bool.true_and, show k < 16 by omega, show k < 32 by omega, show k < 64 by omega] at hbit ⊢
      exact hbit
    have h2i_2 : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by
      rw [← BitVec.ofNat_add]; congr 1
    have hpush :
        (ptsTo bufPtr .full acc ∗
         ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i)) .full (BitVec.truncate 8 (BitVec.truncate 32 evalRes >>> 8)) ∗
         ptsToU8 (bufPtr + (BitVec.ofNat 64 (2 * i) + 1#64)) .full
           (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)))) =
        ptsTo bufPtr .full (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
          (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8]) := by
      rw [hhi_b, hlo_b, h2i_1, ← hacc]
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
      prog_branch_true
      have hlen32 : (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
          (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8]).length = 32 := by simp; omega
      rw [h2i_2, show 2 * (i + 1) = 32 by omega]
      refine Entails.trans ?_ (v5_epilogue_186 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post selfPtr sretPtr bufPtr encIdx
        (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
          (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8])
        (pa_i - polyComputeAtPhysCost pi.coefficients.length)
        (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
        (PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗ ptsToU8 lseAddr dqLse lseFlag ∗
          SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
        hsret_b hlen32 hbuf_ne ?_)
      · dsimp only [Val.encodeLE, Val.asInt, Val.as64]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) .full cPtr_i ∗
           ptsToU64 ((((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) + 8#64) .full
             (BitVec.ofNat 64 pi.coefficients.length) ∗
           ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗ Rslot ∗
           PolySliceOwn m.Block (selfPtr + 8#64) .full (polys.take i) ∗
           PolySliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (polys.drop (i + 1))) ∗
          (ptsTo bufPtr .full acc ∗
           ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i)) .full (BitVec.truncate 8 (BitVec.truncate 32 evalRes >>> 8)) ∗
           ptsToU8 (bufPtr + (BitVec.ofNat 64 (2 * i) + 1#64)) .full
             (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)))) ∗ _) ?_
        rw [hpush, show 32 - 32 = 0 by rfl, ptsToUninit_zero]
        refine Entails.trans (sepConj_mono_left _ hreclose_slice) (by sep_perm)
      · have hfin' := hfin_i (pa_i - polyComputeAtPhysCost pi.coefficients.length)
          (sa_i - polyComputeAtSlotsCost pi.coefficients.length) (by dsimp only [pi] at *; omega) (by dsimp only [pi] at *; omega)
        rw [hstep_val] at hfin'; dsimp [chunkAtLoopVal] at hfin'; rw [List.append_nil] at hfin'
        exact Entails.trans (by sep_perm) hfin'
    | succ rem'' =>
      prog_branch_false
      have hrem_eq : BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem'' + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]
        simp; omega
      have haddr_next : ((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 24#64 =
          (selfPtr + 8#64) + BitVec.ofNat 64 ((i + 1) * 24 + 16) := by
        rw [bv_add_ofNat_add, show i * 24 + 16 + 24 = (i + 1) * 24 + 16 by omega]
      rw [hrem_eq, haddr_next, h2i_2]
      refine Entails.trans ?_ (ih (i + 1)
        (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
          (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8])
        (pa_i - polyComputeAtPhysCost pi.coefficients.length)
        (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
        (by omega) (by omega) (by simp; omega) (by dsimp only [pi] at *; omega) (by dsimp only [pi] at *; omega)
        (fun pa' sa' hp hs => by rw [← hstep_val]; exact hfin_i pa' sa' hp hs))
      dsimp only [Val.encodeLE, Val.asInt, Val.as64]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) .full cPtr_i ∗
         ptsToU64 ((((selfPtr + 8#64) + BitVec.ofNat 64 (i * 24 + 16)) + 0xfffffffffffffff8#64) + 8#64) .full
           (BitVec.ofNat 64 pi.coefficients.length) ∗
         ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗ Rslot ∗
         PolySliceOwn m.Block (selfPtr + 8#64) .full (polys.take i) ∗
         PolySliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (polys.drop (i + 1))) ∗
        (ptsTo bufPtr .full acc ∗
         ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i)) .full (BitVec.truncate 8 (BitVec.truncate 32 evalRes >>> 8)) ∗
         ptsToU8 (bufPtr + (BitVec.ofNat 64 (2 * i) + 1#64)) .full
           (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)))) ∗ _) ?_
      rw [hpush]
      refine Entails.trans (sepConj_mono_left _ hreclose_slice) (by sep_perm)

end Blocks

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase
