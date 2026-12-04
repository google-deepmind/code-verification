/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBridge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedSend -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Spqr.PolyEval
import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon
import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall
import LibsignalBinary.Proofs.Spqr.PolyNextChunkTail
import LibsignalBinary.Proofs.Spqr.PolyNextChunkEval

/-!
# SPQR v1.6.0 **Export 17** `<PolyEncoder as Encoder>::next_chunk` (`PolyNextChunk`)

Top-level prologue, `.rodata` setup, and exported `AbiCallOk` contracts (`PolyEncoderOwn`,
`PolyEncoderTag64Own`, and `ChunkedSend.polyEncoderNextChunkPtrSpec`) for
`polyEncoderNextChunkAtom` (`spqrPolyEncoderNextChunkSym`, **Export 17**) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunk

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
  bupd_intro bupd_sepConj bupd_frame_r
)
open Carbon.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrPolyEncoderNextChunkSym PolySliceOwn PointSliceOwn PolyEncoderOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyEval (SpqrPolyEvalCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  pointsToPolysVal PolyEncoderNextChunkMaxOk pointAtVal chunkAtLoopVal polyNextChunkVal
  SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx
  roData_cst16_off280 roData_cst16_off230 roData_cst16_off290
  nextChunkPhysCost nextChunkSlotsCost nextChunkStackNeed polyEncoderNextChunkSpec
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add ptsTo_u64_pair pack8h
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  reaches_bupd_from_2nd reaches_pull_alloc4 pure_alloc_const norm_x0_x1
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTail (
  SavedRegsNextChunk AbiPostGoal d11Only d11Only_of_cs
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBridge (
  PolyEncoderNextChunkBound polyEncoderNextChunkBound_of_phys polyEncoderNextChunkBound_of_pts
  pts_le_65536_of_bound evalListPhys evalListSlots points_conv_phys_le points_conv_slots_le
  chunkAtLoopVal_step pointAtVal_points_lt pointAtVal_points_ge chunkAtLoopVal_polys_fst
  reaches_with_rb reaches_rw_pre ptsToU32_split_u16 ptsToU64_eq_u32_pad0
  PathBSlots uninitChunks ptsToUninit_eq_uninitChunks
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEval (
  next_chunk_polys_loop next_chunk_points_scan_from_1b0
)
open LibsignalBinary.Proofs.Spqr.ChunkedSend (polyEncoderNextChunkPtrSpec)
open LibsignalBinary.Generated.Spqr (
  cst8_off28Atom cst8_off30Atom
  cst16_off230Atom cst16_off240Atom cst16_off250Atom cst16_off260Atom
  cst16_off270Atom cst16_off280Atom cst16_off290Atom cst16_off2a0Atom
)

export LibsignalBinary.Proofs.Spqr.PolyNextChunkBridge (
  PolyEncoderNextChunkBound polyEncoderNextChunkBound_of_phys polyEncoderNextChunkBound_of_pts
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

private theorem reaches_with_ro_atom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (atom : ObjDataAtom) (sz al : Nat) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : (pl.atomAddr atom.id).toNat % al = 0 → (pl.atomAddr atom.id).toNat + sz ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R) post)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hal : atom.align.max 1 = al := by decide) (hsz : atom.size = sz := by decide) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hro_pts : RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % al = 0 ∧ (pl.atomAddr atom.id).toNat + sz ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
    refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
    have hb := roDataAtomLoaded_bounds atom pl; rw [hal, hsz] at hb
    exact sepConj_mono hb (roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) hnorel hlen)
  have hdup : (ctx ∗ regsOwn rb ∗ R) ⊢
      ⌜(pl.atomAddr atom.id).toNat % al = 0 ∧ (pl.atomAddr atom.id).toNat + sz ≤ 2 ^ 48⌝ ∗
      (ctx ∗ regsOwn rb ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R) :=
    Entails.trans (sepConj_mono_left (regsOwn rb ∗ R) (Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hro hro_pts)))) (by sep_perm)
  exact Reaches.mono_pre hdup (Reaches.pure_left fun ⟨ha, hb⟩ => hk ha hb)

private theorem cst8_off28_eq : cst8_off28Atom.bytes = leBytes64 0x0003000200010000#64 := by decide
private theorem cst8_off30_eq : cst8_off30Atom.bytes = leBytes64 (word64OfBytesLE cst8_off30Atom.bytes 0) := by decide
private theorem cst16_off230_eq : cst16_off230Atom.bytes = leBytes128 0x00000000000000010000000000000000#128 := by decide
private theorem cst16_off240_eq : cst16_off240Atom.bytes = leBytes128 (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) := by decide
private theorem cst16_off250_eq : cst16_off250Atom.bytes = leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0) := by decide
private theorem cst16_off260_eq : cst16_off260Atom.bytes = leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0) := by decide
private theorem cst16_off270_eq : cst16_off270Atom.bytes = leBytes128 (word128OfBytesLE cst16_off270Atom.bytes 0) := by decide
private theorem cst16_off280_eq : cst16_off280Atom.bytes = leBytes128 (word128OfBytesLE cst16_off280Atom.bytes 0) := by decide
private theorem cst16_off290_eq : cst16_off290Atom.bytes = leBytes128 (word128OfBytesLE cst16_off290Atom.bytes 0) := by decide
private theorem cst16_off2a0_eq : cst16_off2a0Atom.bytes = leBytes128 (word128OfBytesLE cst16_off2a0Atom.bytes 0) := by decide


/-! ## 4. Unified Prologue + Path Dispatch (`0x0000 .. 0x0178`) & Exported Contracts -/

section Top
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

set_option maxHeartbeats 1000000 in
/-- Unified core proof for `polyEncoderNextChunkAtom` preserving an arbitrary 4-byte `pad0` on
non-converting paths and writing `leBytes32 0#32` upon `.points -> .polys` installation. -/
private theorem poly_encoder_next_chunk_pad_core [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (selfPtr sretPtr : BitVec 64) (pad0 pad1 : List (BitVec 8)) (enc : PolyEncoder)
    (physAvail slotsAvail : Nat) (rb0 : MachineRegs) (postGoalSep : SepProp)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hx0 : rb0.x0 = selfPtr) (hx8 : rb0.x8 = sretPtr)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hpad0 : pad0.length = 4)
    (hwf : PolyEncoderNextChunkMaxOk enc) (hbnd_pts : PolyEncoderNextChunkBound enc physAvail)
    (hphys : nextChunkPhysCost enc ≤ physAvail) (hslots : nextChunkSlotsCost enc ≤ slotsAvail)
    (hpost :
      (ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
       ptsToU32 (selfPtr + 0x188#64) .full (enc.idx + 1#32) ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
       (match (polyNextChunkVal enc).1.s with
        | .points pts' =>
          ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
          PointSliceOwn m.Block (selfPtr + 8#64) .full pts'
        | .polys polys' =>
          ptsToU32 selfPtr .full 1#32 ∗
          ptsTo (selfPtr + 4#64) .full (match enc.s with | .points _ => leBytes32 0#32 | .polys _ => pad0) ∗
          PolySliceOwn m.Block (selfPtr + 8#64) .full polys') ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)) ⊢ postGoalSep) :
    let stackTotal := nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackTotal ∗
       ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
       ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
       (match enc.s with
        | .points pts => ptsToU32 selfPtr .full 0#32 ∗ PointSliceOwn m.Block (selfPtr + 8#64) .full pts
        | .polys polys => ptsToU32 selfPtr .full 1#32 ∗ PolySliceOwn m.Block (selfPtr + 8#64) .full polys) ∗
       ptsToUninit sretPtr 0x22 ∗ ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physAvail slotsAvail)
      (AbiPostGoal rb0 stackTotal postGoalSep) := by
  intro stackTotal
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have heval_ctx : ctx ⊢ SpqrPolyEvalCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have _v_38 := hpl.ven_next_chunk 0x38 (by decide)
  have _v_44 := hpl.ven_next_chunk 0x44 (by decide)
  let subCap := 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN
  change Reaches _ _ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (0x5b0 + subCap) ∗ _) _
  sym_stack_alloc 0x5b0
  have hsp0_bnd : 0x5b0 ≤ rb0.sp.toNat := by assumption
  set sp' := rb0.sp - 0x5b0#64 with hsp'_def
  have hsp'_toNat : sp'.toNat = rb0.sp.toNat - 0x5b0 := by
    rw [hsp'_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have _hsp_al : sp'.toNat % 16 = 0 := by omega
  have _hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have _hsp80_al : (rb0.sp - 0x80#64).toNat % 16 = 0 := by
    have h80 : (0x80#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; change 0x80 ≤ rb0.sp.toNat; omega
    rw [BitVec.toNat_sub_of_le h80]; change (rb0.sp.toNat - 0x80) % 16 = 0; omega
  have hsp1_eq : sp' + 0x530#64 = rb0.sp - 0x80#64 := by
    rw [hsp'_def, BitVec.sub_eq_add_neg rb0.sp 0x5b0#64, BitVec.add_assoc,
        show (-0x5b0#64 : BitVec 64) + 0x530#64 = -0x80#64 by decide, ← BitVec.sub_eq_add_neg]
  have hsp_sub : (rb0.sp - 0x80#64) - 0x530#64 = sp' := by rw [← hsp1_eq, BitVec.add_sub_cancel]
  have hstk_split : ptsToUninit sp' 0x5b0 =
      (ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 8#64) 0x1c0 ∗ ptsToUninit (sp' + 0x1c8#64) 16 ∗
       ptsToUninit (sp' + 0x1d8#64) 8 ∗ ptsToUninit (sp' + 0x1e0#64) 0x350 ∗
       ptsToUninit (sp' + 0x530#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
       ptsToUninit (sp' + 0x540#64) 16 ∗ ptsToUninit (sp' + 0x550#64) 16 ∗
       ptsToUninit (sp' + 0x560#64) 16 ∗ ptsToUninit (sp' + 0x570#64) 16 ∗
       ptsToUninit (sp' + 0x580#64) 16 ∗ ptsToUninit (sp' + 0x590#64) 16 ∗ ptsToUninit (sp' + 0x5a0#64) 16) := by
    have hch := ptsToUninit_eq_uninitChunks sp' 0 [8, 0x1c0, 16, 8, 0x350, 8, 8, 16, 16, 16, 16, 16, 16, 16] (by decide)
    simpa [uninitChunks, sepConj_assoc] using hch
  have hrb0 : rb0 = { rb0 with x0 := selfPtr, x8 := sretPtr } := by cases rb0; subst hx0 hx8; rfl
  have h540 : (rb0.sp - 0x80#64) + 0x10#64 = sp' + 0x540#64 := by rw [← hsp1_eq, bv_add_ofNat_add]
  have h550 : (rb0.sp - 0x80#64) + 0x20#64 = sp' + 0x550#64 := by rw [← hsp1_eq, bv_add_ofNat_add]
  have h560 : (rb0.sp - 0x80#64) + 0x30#64 = sp' + 0x560#64 := by rw [← hsp1_eq, bv_add_ofNat_add]
  have h570 : (rb0.sp - 0x80#64) + 0x40#64 = sp' + 0x570#64 := by rw [← hsp1_eq, bv_add_ofNat_add]
  have h580 : (rb0.sp - 0x80#64) + 0x50#64 = sp' + 0x580#64 := by rw [← hsp1_eq, bv_add_ofNat_add]
  have h590 : (rb0.sp - 0x80#64) + 0x60#64 = sp' + 0x590#64 := by rw [← hsp1_eq, bv_add_ofNat_add]
  have h5a0 : (rb0.sp - 0x80#64) + 0x70#64 = sp' + 0x5a0#64 := by rw [← hsp1_eq, bv_add_ofNat_add]
  have hregs0 : regsOwn rb0 = regsOwn { rb0 with x0 := selfPtr, x8 := sretPtr } := congrArg regsOwn hrb0
  let initRest : SepProp :=
    ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
    ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
    (match enc.s with
     | .points pts => ptsToU32 selfPtr .full 0#32 ∗ PointSliceOwn m.Block (selfPtr + 8#64) .full pts
     | .polys polys => ptsToU32 selfPtr .full 1#32 ∗ PolySliceOwn m.Block (selfPtr + 8#64) .full polys) ∗
    ptsToUninit sretPtr 0x22 ∗ ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    m.Heap physAvail slotsAvail
  refine reaches_rw_pre (by rw [Nat.add_sub_cancel_left]) ?_
  refine Reaches.mono_pre
    (by dsimp only [initRest]; sep_perm : _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow sp' subCap ∗ ptsToUninit sp' 0x5b0 ∗ initRest) ?_
  dsimp only [initRest]
  refine reaches_rw_pre (by
    rw [hstk_split, ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx,
        hsp1_eq, ← h540, ← h550, ← h560, ← h570, ← h580, ← h590, ← h5a0, hregs0]) ?_
  sym_steps to 0x28
  refine reaches_rw_pre (by rw [hsp_sub]) ?_
  sym_steps to 0x38
  refine reaches_rw_pre (by rw [h540, h550, h560, h570, h580, h590, h5a0, ← hsp1_eq]) ?_
  sep_rw [← ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx]
  have hpack_saved :
      (ptsToU64 (sp' + 0x530#64) .full (rb0.simd.v10.truncate 64) ∗
       ptsTo (sp' + 0x540#64) .full (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
       ptsTo (sp' + 0x550#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (sp' + 0x560#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (sp' + 0x570#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (sp' + 0x580#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (sp' + 0x590#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (sp' + 0x5a0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢ SavedRegsNextChunk rb0 sp' := Entails.rfl
  sep_rw [hpack_saved]
  sym_call hdeps.shim_ok
  have hcs_s := ‹CalleeSavedPreserved _ _›
  have hd11_s := d11Only_of_cs hcs_s
  sym_steps to 0x44
  refine norm_x0_x1 (x0' := 32#64) (x1' := 1#64) rfl rfl ?_
  have h32_cost : mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail := by
    cases enc with | mk _ s => cases s <;> { dsimp [nextChunkPhysCost, nextChunkSlotsCost] at hphys hslots; omega }
  have _hp32 := pure_alloc_const 32 1 physAvail slotsAvail (by decide) h32_cost.1 h32_cost.2
  have _hsn_al : allocSN ≤ subCap := by omega
  sym_call (hdeps.alloc_ok physAvail slotsAvail)
  have hcs_a := ‹CalleeSavedPreserved _ _›
  have hd11_a := (d11Only_of_cs hcs_a).trans hd11_s
  refine reaches_pull_alloc4 fun outVecPtr hout_eq ⟨hout_ne, _, _, hout_bnd_raw⟩ => ?_
  rw [hout_eq] at *; clear hout_eq
  have hout_bnd : outVecPtr.toNat + 32 ≤ 2 ^ 64 := by omega
  sym_branch hbr_oom
  · exfalso; simp [hout_ne] at hbr_oom
  · have hd_sp0 : (ptsToU64 sp' .full 0#64 ∗ ptsToUninit (sp' + 8#64) 0x1c0) ⊢ |==> ptsToUninit sp' 0x1c8 := by
      rw [show (0x1c8 : Nat) = 8 + 0x1c0 from rfl, ptsToUninit_add (by decide)]
      exact Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (bupd_intro _)) (bupd_sepConj _ _)
    cases hs : enc.s with
    | polys polys =>
      have henc : enc = { idx := enc.idx, s := .polys polys } := by cases enc; subst hs; rfl
      rw [henc] at hwf hphys hslots hpost; dsimp only
      rcases hwf with ⟨hpolys_len, hpolys_max⟩
      let keep_4c : SepProp :=
        StackBelow sp' subCap ∗ ptsToUninit (sp' + 0x1c8#64) 16 ∗ ptsToUninit (sp' + 0x1d8#64) 8 ∗
        ptsToUninit (sp' + 0x1e0#64) 0x350 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗ SavedRegsNextChunk rb0 sp' ∗
        ptsToUninit outVecPtr 32 ∗ m.Block outVecPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
        ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
        ptsTo (selfPtr + 0x18c#64) .full pad1 ∗ ptsToU32 selfPtr .full 1#32 ∗
        PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
      refine reaches_bupd_from_2nd (Q_rest := ptsToUninit sp' 0x1c8 ∗ keep_4c) ?_
        (Entails.trans (by dsimp only [keep_4c]; sep_cancel : _ ⊢ _ ∗ keep_4c)
          (Entails.trans (sepConj_mono hd_sp0 Entails.rfl) (bupd_frame_r _ _)))
      dsimp only [keep_4c]
      sym_steps to 0x60
      sym_branch
      sym_steps to 0x8c
      refine reaches_rw_pre (by rw [ptsTo_u64_pair, bv_add_ofNat_add sp' 0x1c8 8]) ?_
      have hf_polys : (polyNextChunkVal { idx := enc.idx, s := .polys polys }).1 =
          { idx := enc.idx + 1#32, s := .polys polys } := by
        dsimp only [polyNextChunkVal]
        rw [chunkAtLoopVal_polys_fst (enc.idx.setWidth 16) enc.idx hpolys_len 16 0 (by decide)]
      let physFloor := physAvail - nextChunkPhysCost { idx := enc.idx, s := .polys polys }
      let slotsFloor := slotsAvail - nextChunkSlotsCost { idx := enc.idx, s := .polys polys }
      let postTail : SepProp :=
        ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsTo (selfPtr + 0x18c#64) .full pad1
      have hpost_a : (ChunkOwn sretPtr .full (polyNextChunkVal { idx := enc.idx, s := .polys polys }).2 ∗
          ptsToU32 (selfPtr + 0x188#64) .full (enc.idx + 1#32) ∗
          PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
          m.Heap physFloor slotsFloor ∗ postTail) ⊢ postGoalSep := by
        have hp' := hpost; rw [hf_polys] at hp'; exact Entails.trans (by dsimp only [postTail]; sep_perm) hp'
      have hx21_0 : selfPtr + 24#64 = (selfPtr + 8#64) + BitVec.ofNat 64 (24 * 0 + 16) := by
        rw [bv_add_ofNat_add]
      have hout0 : outVecPtr = outVecPtr + BitVec.ofNat 64 (2 * 0) := by simp
      let phys32 := physAvail - mallocPhysCost 32
      let slots32 := slotsAvail - mallocSlotsCost 32
      refine reaches_with_rb fun rb_cur hrb_cur => ?_
      refine Reaches.mono_pre
        (by rw [ptsTo_nil, ← hout0]; dsimp only [postTail, ptsToU64]; sep_cancel)
        (next_chunk_polys_loop hpl hcode heval_ctx hdeps hcpu sp' selfPtr sretPtr outVecPtr enc.idx polys
          physFloor slotsFloor rb0 postTail postGoalSep
          hsp0_align hsp0_bnd hsp'_def hout_ne hout_bnd hpolys_len hpolys_max (Nat.le_refl _) hpost_a
          15 0 [] phys32 slots32 rb_cur
          (by decide) rfl rfl
          (by simp only [List.drop_zero]; dsimp [physFloor, phys32, nextChunkPhysCost, evalListPhys] at hphys ⊢; omega)
          (by simp only [List.drop_zero]; dsimp [slotsFloor, slots32, nextChunkSlotsCost, evalListSlots] at hslots ⊢; omega)
          (by subst hrb_cur; rfl) (by subst hrb_cur; exact hx21_0) (by subst hrb_cur; rfl)
          (by subst hrb_cur; rfl) (by subst hrb_cur; rfl) (by subst hrb_cur; rfl)
          (by subst hrb_cur; exact hd11_a))
    | points pts =>
      have henc : enc = { idx := enc.idx, s := .points pts } := by cases enc; subst hs; rfl
      rw [henc] at hwf hbnd_pts hphys hslots hpost; dsimp only
      rcases hwf with ⟨hpts_len, _⟩
      have hn_max := pts_le_65536_of_bound hphys hbnd_pts
      let keep_4c : SepProp :=
        StackBelow sp' subCap ∗ ptsToUninit (sp' + 0x1c8#64) 16 ∗ ptsToUninit (sp' + 0x1d8#64) 8 ∗
        ptsToUninit (sp' + 0x1e0#64) 0x350 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗ SavedRegsNextChunk rb0 sp' ∗
        ptsToUninit outVecPtr 32 ∗ m.Block outVecPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
        ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
        ptsTo (selfPtr + 0x18c#64) .full pad1 ∗ ptsToU32 selfPtr .full 0#32 ∗
        PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
      refine reaches_bupd_from_2nd (Q_rest := ptsToUninit sp' 0x1c8 ∗ keep_4c) ?_
        (Entails.trans (by dsimp only [keep_4c]; sep_cancel : _ ⊢ _ ∗ keep_4c)
          (Entails.trans (sepConj_mono hd_sp0 Entails.rfl) (bupd_frame_r _ _)))
      dsimp only [keep_4c]
      sym_steps to 0x60
      sym_branch
      refine reaches_rw_pre (by rw [ptsTo_u64_pair, bv_add_ofNat_add sp' 0x1c8 8]) ?_
      have ro_sub : ∀ {P : SepProp}, (SpqrPolyNextChunkCodeCtx pl ⊢ P) → (ctx ⊢ P) := Entails.trans hctx
      refine reaches_with_ro_atom cst16_off280Atom 16 16
        (Entails.trans (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) (roData_cst16_off280 hpl)) fun _ _ => ?_
      refine reaches_with_ro_atom cst16_off230Atom 16 16
        (Entails.trans (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) (roData_cst16_off230 hpl)) fun _ _ => ?_
      refine reaches_with_ro_atom cst16_off250Atom 16 16 (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) fun _ _ => ?_
      refine reaches_with_ro_atom cst8_off30Atom 8 8 (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) fun _ _ => ?_
      refine reaches_with_ro_atom cst16_off260Atom 16 16 (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) fun _ _ => ?_
      refine reaches_with_ro_atom cst16_off270Atom 16 16 (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) fun _ _ => ?_
      refine reaches_with_ro_atom cst16_off290Atom 16 16
        (Entails.trans (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) (roData_cst16_off290 hpl)) fun _ _ => ?_
      refine reaches_with_ro_atom cst16_off2a0Atom 16 16 (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) fun _ _ => ?_
      refine reaches_with_ro_atom cst8_off28Atom 8 8 (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) fun _ _ => ?_
      refine reaches_with_ro_atom cst16_off240Atom 16 16 (ro_sub (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)) fun _ _ => ?_
      have hlo_eq : ptsToUninit sp' 0x1c8 = uninitChunks sp' 0
          [12, 4, 24, 8, 16, 8, 24, 16, 8, 8, 8, 8, 16, 16, 16, 8, 8, 32, 32, 8, 8, 16, 16, 16, 112, 8] := by
        simpa using ptsToUninit_eq_uninitChunks sp' 0
          [12, 4, 24, 8, 16, 8, 24, 16, 8, 8, 8, 8, 16, 16, 16, 8, 8, 32, 32, 8, 8, 16, 16, 16, 112, 8] (by decide)
      have hhi_eq : ptsToUninit (sp' + 0x1e0#64) 0x350 =
          uninitChunks sp' 0x1e0 [384, 16, 384, 24, 8, 8, 24] := by
        simpa using ptsToUninit_eq_uninitChunks sp' 0x1e0 [384, 16, 384, 24, 8, 8, 24] (by decide)
      conv =>
        arg 3
        rw [cst16_off280_eq, cst16_off230_eq, cst16_off250_eq, cst8_off30_eq, cst16_off260_eq,
            cst16_off270_eq, cst16_off290_eq, cst16_off2a0_eq, cst8_off28_eq, cst16_off240_eq,
            hlo_eq, hhi_eq]
        dsimp only [uninitChunks]
        simp only [Nat.reduceAdd, BitVec.add_zero, sepConj_emp]
      sym_steps to 0x1b0
      let q90 := word128OfBytesLE cst16_off270Atom.bytes 0
      let qa0 := word128OfBytesLE cst16_off260Atom.bytes 0
      let qb0 := word128OfBytesLE cst16_off250Atom.bytes 0
      let bs90 := leBytes128 q90 ++ leBytes128 qa0 ++ leBytes128 qb0
      have hbs90 : bs90.length = 48 := rfl
      have hmerge90 : (ptsToU128 (sp' + 0x90#64) .full q90 ∗ ptsToU128 (sp' + 0xa0#64) .full qa0 ∗
          ptsToU128 (sp' + 0xb0#64) .full qb0) = ptsTo (sp' + 0x90#64) .full bs90 := by
        unfold ptsToU128
        have h1 : (ptsTo (sp' + 0x90#64) .full (leBytes128 q90) ∗ ptsTo (sp' + 0xa0#64) .full (leBytes128 qa0)) =
            ptsTo (sp' + 0x90#64) .full (leBytes128 q90 ++ leBytes128 qa0) := by
          rw [← bv_add_ofNat_add sp' 0x90 16]; exact (ptsTo_append (by change 16 + 16 ≤ 2 ^ 64; decide)).symm
        rw [← sepConj_assoc, h1, ← bv_add_ofNat_add sp' 0x90 32]
        exact (ptsTo_append (by change 32 + 16 ≤ 2 ^ 64; decide)).symm
      have hd_70_120 :
          ((ptsToUninit (sp' + 0x70#64) 8 ∗ ptsToU64 (sp' + 0x78#64) .full 2#64) ∗
           (ptsToU128 (sp' + 0x120#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
            ptsToU128 (sp' + 0x130#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
            ptsToU128 (sp' + 0x140#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0))) ⊢
          |==> (ptsToUninit (sp' + 0x70#64) 16 ∗ ptsToUninit (sp' + 0x120#64) 48) := by
        have h70 : (ptsToUninit (sp' + 0x70#64) 8 ∗ ptsToU64 (sp' + 0x78#64) .full 2#64) ⊢ |==> ptsToUninit (sp' + 0x70#64) 16 := by
          rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x70 8]
          exact Entails.trans (sepConj_mono (bupd_intro _) (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _)
        have h120 : (ptsToU128 (sp' + 0x120#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
            ptsToU128 (sp' + 0x130#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
            ptsToU128 (sp' + 0x140#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0)) ⊢ |==> ptsToUninit (sp' + 0x120#64) 48 := by
          rw [show (48 : Nat) = 16 + (16 + 16) from rfl, ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x120 16,
              ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x130 16]
          exact Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
            (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _))) (bupd_sepConj _ _)
        exact Entails.trans (sepConj_mono h70 h120) (bupd_sepConj _ _)
      let setupKeep : SepProp :=
        StackBelow sp' subCap ∗ ptsToUninit sp' 12 ∗ ptsToUninit (sp' + 0x0c#64) 4 ∗
        ptsToUninit (sp' + 0x10#64) 24 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
        ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
        ptsToUninit (sp' + 0x40#64) 8 ∗ ptsToUninit (sp' + 0x48#64) 24 ∗
        ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
        ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
        ptsTo (sp' + 0x90#64) .full bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗ ptsToUninit (sp' + 0xc8#64) 8 ∗
        ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
        ptsToUninit (sp' + 0x110#64) 8 ∗ ptsToUninit (sp' + 0x118#64) 8 ∗
        ptsToUninit (sp' + 0x150#64) 112 ∗ ptsToUninit (sp' + 0x1c0#64) 8 ∗
        ptsToUninit (sp' + 0x1e0#64) 384 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 384 ∗
        ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x508#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
        ptsToUninit (sp' + 0x518#64) 24 ∗ ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗
        ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗ ptsToU64 (sp' + 0x1d8#64) .full 0#64 ∗
        ptsToUninit (sp' + 0x538#64) 8 ∗ SavedRegsNextChunk rb0 sp' ∗
        ptsToUninit outVecPtr 32 ∗ m.Block outVecPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
        ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
        ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
        PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
      refine reaches_bupd_from_2nd (Q_rest := (ptsToUninit (sp' + 0x70#64) 16 ∗ ptsToUninit (sp' + 0x120#64) 48) ∗ setupKeep) ?_
        (Entails.trans (by dsimp only [setupKeep]; rw [← hmerge90]; sep_cancel : _ ⊢ _ ∗ setupKeep)
          (Entails.trans (sepConj_mono hd_70_120 Entails.rfl) (bupd_frame_r _ _)))
      dsimp only [setupKeep]
      have hout0 : outVecPtr = outVecPtr + BitVec.ofNat 64 (2 * 0) := by simp
      refine reaches_with_rb fun rb_cur hrb_cur => ?_
      refine Reaches.mono_pre
        (by rw [ptsTo_nil, ← hout0]; dsimp only [PathBSlots, ptsToU64]; sep_cancel)
        (next_chunk_points_scan_from_1b0 hpl hctx hdeps hcpu sp' selfPtr sretPtr outVecPtr bs90 pad0
          enc.idx pts (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
          (physAvail - nextChunkPhysCost { idx := enc.idx, s := .points pts })
          (slotsAvail - nextChunkSlotsCost { idx := enc.idx, s := .points pts })
          rb0 (ptsTo (selfPtr + 0x18c#64) .full pad1) postGoalSep
          hsp0_align hsp0_bnd hsp'_def hself_bnd hbs90 hpad0 hout_ne hout_bnd hpts_len hn_max (Nat.le_refl _)
          (by dsimp [nextChunkPhysCost] at hphys ⊢; omega)
          (by dsimp [nextChunkSlotsCost] at hslots ⊢; omega)
          (fun k => by have := points_conv_phys_le pts k; dsimp [nextChunkPhysCost] at hphys ⊢; omega)
          (fun k => by have := points_conv_slots_le pts k; dsimp [nextChunkSlotsCost] at hslots ⊢; omega)
          (fun hfst => by have hp' := hpost; rw [hfst] at hp'; dsimp only at hp'; exact Entails.trans (by sep_perm) hp')
          (fun hfst => by have hp' := hpost; rw [hfst] at hp'; dsimp only at hp'; exact Entails.trans (by sep_perm) hp')
          15 0 [] rb_cur (by decide) rfl rfl rfl
          (by subst hrb_cur; rfl) (by subst hrb_cur; rfl) (by subst hrb_cur; rfl) (by subst hrb_cur; rfl)
          (by subst hrb_cur; rfl) (by subst hrb_cur; rfl) (by subst hrb_cur; rfl) (by subst hrb_cur; rfl)
          (by subst hrb_cur; rfl) (by subst hrb_cur; rfl)
          (by subst hrb_cur; dsimp only; decide) (by subst hrb_cur; dsimp only; decide)
          (by subst hrb_cur; dsimp only; decide) (by subst hrb_cur; dsimp only; decide)
          (by subst hrb_cur; exact hd11_a))

/-- Output encoder state of `polyNextChunkVal` preserves the 16-element slice invariant. -/
private theorem polyNextChunkVal_wf {enc : PolyEncoder} (hwf : PolyEncoderNextChunkMaxOk enc) :
    match (polyNextChunkVal enc).1.s with | .points pts' => pts'.length = 16 | .polys polys' => polys'.length = 16 := by
  dsimp only [polyNextChunkVal]
  rcases enc with ⟨encIdx, encS⟩
  cases encS with
  | polys polys =>
    dsimp only [PolyEncoderNextChunkMaxOk] at hwf
    rw [chunkAtLoopVal_polys_fst (encIdx.setWidth 16) encIdx hwf.1 16 0 (by decide)]; exact hwf.1
  | points pts =>
    dsimp only [PolyEncoderNextChunkMaxOk] at hwf
    suffices ∀ (rem i : Nat), i + rem = 16 →
        (chunkAtLoopVal (encIdx.setWidth 16) i rem { idx := encIdx, s := .points pts }).1.s = .points pts ∨
        (chunkAtLoopVal (encIdx.setWidth 16) i rem { idx := encIdx, s := .points pts }).1.s = .polys (pointsToPolysVal pts) by
      rcases this 16 0 (by decide) with hp | hpl'
      · rw [hp]; exact hwf.1
      · rw [hpl']; dsimp only; unfold pointsToPolysVal; rw [List.length_map, hwf.1]
    intro rem; induction rem with
    | zero => intro _ _; exact Or.inl rfl
    | succ rem' ih =>
      intro i hsum; rw [chunkAtLoopVal_step _ (by omega)]
      by_cases hlt : (encIdx.setWidth 16).toNat < (pts[i]'(by omega)).value.length
      · rw [pointAtVal_points_lt encIdx hwf.1 (by omega) _ hlt]; exact ih (i + 1) (by omega)
      · rw [pointAtVal_points_ge encIdx hwf.1 (by omega) _ hlt,
            chunkAtLoopVal_polys_fst _ encIdx (by unfold pointsToPolysVal; rw [List.length_map, hwf.1]) rem' (i + 1) (by omega)]
        exact Or.inr rfl

private theorem chunkAtLoopVal_idx (idx16 : BitVec 16) : ∀ (rem i : Nat) (self : PolyEncoder),
    (chunkAtLoopVal idx16 i rem self).1.idx = self.idx
  | 0, _, _ => rfl
  | rem + 1, i, self => by
    unfold chunkAtLoopVal
    have hp : (pointAtVal self ((idx16.toNat * 16 + i) % 16) ((idx16.toNat * 16 + i) / 16)).1.idx = self.idx := by
      unfold pointAtVal
      cases self.s with
      | points _ => dsimp only; split <;> rfl
      | polys _ => rfl
    exact (chunkAtLoopVal_idx idx16 rem (i + 1) _).trans hp

private theorem polyNextChunkVal_idx (enc : PolyEncoder) :
    (polyNextChunkVal enc).1.idx = enc.idx + 1#32 := by
  unfold polyNextChunkVal; dsimp only; rw [chunkAtLoopVal_idx]

/-- Atom-level `AbiCallOk` for `<PolyEncoder as Encoder>::next_chunk` (`polyEncoderNextChunkAtom`). -/
theorem poly_encoder_next_chunk_atom_ok [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (hbnd : PolyEncoderNextChunkBound enc physAvail) :
    AbiCallOk onExit (pl.atomAddr polyEncoderNextChunkAtom.id) ctx
      (polyEncoderNextChunkSpec m selfPtr sretPtr enc
        physAvail slotsAvail allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_align
  dsimp only [polyEncoderNextChunkSpec]
  conv => arg 3; unfold PolyEncoderOwn; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro pad0; apply Reaches.exists_left; intro pad1
  refine Reaches.assert_pure
    (φ := (rb0.x0 = selfPtr ∧ rb0.x8 = sretPtr) ∧
          (selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad0.length = 4 ∧ pad1.length = 4) ∧
          (PolyEncoderNextChunkMaxOk enc ∧ nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail))
    (by sep_cancel) fun ⟨⟨hx0, hx8⟩, ⟨hself_bnd, hpad0, hpad1⟩, ⟨hwf, hphys, hslots⟩⟩ => ?_
  have hout_wf := polyNextChunkVal_wf hwf
  have hrepack_enc :
      (ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
       ptsToU32 (selfPtr + 0x188#64) .full (enc.idx + 1#32) ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
       (match (polyNextChunkVal enc).1.s with
        | .points pts' => ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗ PointSliceOwn m.Block (selfPtr + 8#64) .full pts'
        | .polys polys' =>
          ptsToU32 selfPtr .full 1#32 ∗
          ptsTo (selfPtr + 4#64) .full (match enc.s with | .points _ => leBytes32 0#32 | .polys _ => pad0) ∗
          PolySliceOwn m.Block (selfPtr + 8#64) .full polys') ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)) ⊢
      PolyEncoderOwn m.Block selfPtr .full (polyNextChunkVal enc).1 ∗
      ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
      (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)) := by
    have hidx_out := polyNextChunkVal_idx enc
    unfold PolyEncoderOwn; rw [hidx_out]
    cases hs_out : (polyNextChunkVal enc).1.s with
    | points pts' =>
      rw [hs_out] at hout_wf; dsimp only at hout_wf
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad0))
      dsimp only; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad1))
      rw [eq_true (And.intro hself_bnd (And.intro hpad0 hpad1)), eq_true hout_wf,
          Carbon.pure_true, Carbon.emp_sepConj, Carbon.emp_sepConj]
      sep_perm
    | polys polys' =>
      rw [hs_out] at hout_wf; dsimp only at hout_wf
      let pad0' := match enc.s with | .points _ => leBytes32 0#32 | .polys _ => pad0
      have hpad0' : pad0'.length = 4 := by dsimp only [pad0']; cases enc.s <;> [rfl; exact hpad0]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad0'))
      dsimp only; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad1))
      rw [eq_true (And.intro hself_bnd (And.intro hpad0' hpad1)), eq_true hout_wf,
          Carbon.pure_true, Carbon.emp_sepConj, Carbon.emp_sepConj]
      sep_perm
  refine Reaches.mono_pre (by cases enc.s <;> { dsimp only; sep_cancel })
    (poly_encoder_next_chunk_pad_core hpl hctx hdeps hcpu selfPtr sretPtr pad0 pad1 enc
      physAvail slotsAvail rb0 _ hsp0_align hx0 hx8 hself_bnd hpad0 hwf hbnd hphys hslots hrepack_enc)

/-- Exported symbol-level `AbiCallOk` for **Export 17** `spqrPolyEncoderNextChunkSym`
(`polyEncoderNextChunkSpec`, definitionally equal to `ChunkedSend.polyEncoderNextChunkPtrSpec`). -/
theorem spqr_poly_encoder_next_chunk_sym_ok [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (hbnd : PolyEncoderNextChunkBound enc physAvail) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkSpec m selfPtr sretPtr enc
        physAvail slotsAvail allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  rw [hpl.sym_next_chunk]
  exact poly_encoder_next_chunk_atom_ok m selfPtr sretPtr enc
    physAvail slotsAvail allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
    hpl hctx hdeps hcpu hbnd

/-- `ChunkedSend.polyEncoderNextChunkPtrSpec` form with `PolyEncoderNextChunkBound` bundled inside `extraPre`. -/
theorem spqr_poly_encoder_next_chunk_chunked_ok [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkPtrSpec m.Block selfPtr sretPtr enc
        (polyNextChunkVal enc).1 (polyNextChunkVal enc).2
        (⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
          nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ m.Heap physAvail slotsAvail)
        (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc))
        (nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_align
  dsimp only [polyEncoderNextChunkPtrSpec]
  refine Reaches.assert_pure
    (φ := PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
          nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail)
    (by sep_cancel) fun ⟨hwf, hbnd, hp, hs⟩ => ?_
  have hdrop :
      (⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
         nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
       ptsToU8 lseAddr dqLse lseFlag) ⊢
      ⌜PolyEncoderNextChunkMaxOk enc ∧ nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag :=
    pure_sepConj_elim_left fun _ => pure_sepConj_intro_left ⟨hwf, hp, hs⟩ Entails.rfl
  refine Reaches.mono_pre (by dsimp only [polyEncoderNextChunkSpec]; sep_rw [hdrop]; sep_cancel)
    (spqr_poly_encoder_next_chunk_sym_ok m selfPtr sretPtr enc
      physAvail slotsAvail allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      hpl hctx hdeps hcpu hbnd rb0 _ hsp0_align (Nat.le_refl _))

/-- 64-bit discriminant (`PolyEncoderTag64Own`) contract for `<PolyEncoder as Encoder>::next_chunk`. -/
@[expose] def polyEncoderNextChunkTag64Spec (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := nextChunkStackNeed allocSN deallocSN reallocSN hwcapStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr⌝ ∗
    PolyEncoderTag64Own m.Block selfPtr .full enc ∗
    ptsToUninit sretPtr 0x22 ∗
    (⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
      nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail⌝ ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap physAvail slotsAvail)
  post := fun _ _ =>
    PolyEncoderTag64Own m.Block selfPtr .full (polyNextChunkVal enc).1 ∗
    ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
    (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc))

@[simp] theorem polyEncoderNextChunkTag64Spec_frameX16 (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (pa sa aSN dSN rSN : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwSN : Nat) (hwInv : SepProp) :
    (polyEncoderNextChunkTag64Spec m selfPtr sretPtr enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyEncoderNextChunkTag64Spec_frameX30 (m : MallocngIface onExit pl)
    (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (pa sa aSN dSN rSN : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwSN : Nat) (hwInv : SepProp) :
    (polyEncoderNextChunkTag64Spec m selfPtr sretPtr enc pa sa aSN dSN rSN lseAddr dqLse lseFlag hwSN hwInv).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Exported `PolyEncoderTag64Own` `AbiCallOk` for **Export 17** `spqrPolyEncoderNextChunkSym`. -/
theorem spqr_poly_encoder_next_chunk_tag64_sym_ok [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr sretPtr : BitVec 64) (enc : PolyEncoder)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkTag64Spec m selfPtr sretPtr enc
        physAvail slotsAvail allocSN deallocSN reallocSN
        lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) := by
  rw [hpl.sym_next_chunk]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0_align
  dsimp only [polyEncoderNextChunkTag64Spec]
  conv => arg 3; unfold PolyEncoderTag64Own; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro pad1
  refine Reaches.assert_pure
    (φ := (rb0.x0 = selfPtr ∧ rb0.x8 = sretPtr) ∧ (selfPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4) ∧
          (PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc physAvail ∧
           nextChunkPhysCost enc ≤ physAvail ∧ nextChunkSlotsCost enc ≤ slotsAvail))
    (by sep_cancel) fun ⟨⟨hx0, hx8⟩, ⟨hself_bnd, hpad1⟩, ⟨hwf, hbnd, hphys, hslots⟩⟩ => ?_
  have hout_wf := polyNextChunkVal_wf hwf
  have hpad0_eq : (match enc.s with | .points _ => leBytes32 0#32 | .polys _ => leBytes32 0#32) = leBytes32 0#32 := by
    cases enc.s <;> rfl
  have hrepack_t64 :
      (ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
       ptsToU32 (selfPtr + 0x188#64) .full (enc.idx + 1#32) ∗ ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
       (match (polyNextChunkVal enc).1.s with
        | .points pts' => ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗ PointSliceOwn m.Block (selfPtr + 8#64) .full pts'
        | .polys polys' =>
          ptsToU32 selfPtr .full 1#32 ∗
          ptsTo (selfPtr + 4#64) .full (match enc.s with | .points _ => leBytes32 0#32 | .polys _ => leBytes32 0#32) ∗
          PolySliceOwn m.Block (selfPtr + 8#64) .full polys') ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)) ⊢
      PolyEncoderTag64Own m.Block selfPtr .full (polyNextChunkVal enc).1 ∗
      ChunkOwn sretPtr .full (polyNextChunkVal enc).2 ∗
      (ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)) := by
    have hidx_out := polyNextChunkVal_idx enc
    unfold PolyEncoderTag64Own; rw [hidx_out, hpad0_eq]
    cases hs_out : (polyNextChunkVal enc).1.s with
    | points pts' =>
      rw [hs_out] at hout_wf; dsimp only at hout_wf
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad1))
      dsimp only; rw [ptsToU64_eq_u32_pad0 selfPtr 0#32 0#64,
        eq_true (And.intro hself_bnd hpad1), eq_true hout_wf, Carbon.pure_true, Carbon.emp_sepConj, Carbon.emp_sepConj]
      sep_perm
    | polys polys' =>
      rw [hs_out] at hout_wf; dsimp only at hout_wf
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad1))
      dsimp only; rw [ptsToU64_eq_u32_pad0 selfPtr 1#32 1#64,
        eq_true (And.intro hself_bnd hpad1), eq_true hout_wf, Carbon.pure_true, Carbon.emp_sepConj, Carbon.emp_sepConj]
      sep_perm
  refine Reaches.mono_pre
    (by cases enc.s <;> dsimp only
        · rw [ptsToU64_eq_u32_pad0 selfPtr 0#32 0#64]; sep_cancel
        · rw [ptsToU64_eq_u32_pad0 selfPtr 1#32 0x1#64]; sep_cancel)
    (poly_encoder_next_chunk_pad_core hpl hctx hdeps hcpu selfPtr sretPtr (leBytes32 0#32) pad1 enc
      physAvail slotsAvail rb0 _ hsp0_align hx0 hx8 hself_bnd rfl hwf hbnd hphys hslots hrepack_t64)

end Top

end LibsignalBinary.Proofs.Spqr.PolyNextChunk
