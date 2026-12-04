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
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkInstall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTail -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBridge -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon
import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall
import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Path-A & Path-B Loops (`PolyNextChunkEval`)

16-iteration chunk-evaluation and lazy interpolation loops (`next_chunk_polys_loop`,
`next_chunk_points_polys_from_1b8`, and `next_chunk_points_scan_from_1b0`) for **Export 17** in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkEval

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  ptsToUninit_zero ptsTo_uninit_of_full sepConj_assoc sepConj_mono
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  bupd_intro bupd_sepConj bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point PolyEncoder Chunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes PolyOwn PointOwn PolySliceOwn PointSliceOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyEval (
  polyComputeAtVal SpqrPolyEvalCodeCtx polyComputeAtPhysCost polyComputeAtPhysNeed polyComputeAtSlotsCost
  polyComputeAtPhysCost_le_need ptsTo_gf16_focus polyComputeAtOncePost_to_inv
  polyComputeAtOnceInvSpec_frameX16 polyComputeAtOnceInvSpec_frameX30 poly_compute_at_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  fromCompletePointsVal_length pointsToPolysVal
  chunkAtLoopVal polyNextChunkVal SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add pointSliceOwn_focus polySliceOwn_focus pack4h pack8h
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (reaches_bupd_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure (OnesSimdSlots ptsTo_u128_pair)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkInstall (interpListPhys interpListSlots)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTail (
  SavedRegsNextChunk AbiPostGoal d11Only d11Only_of_d11To15 d11Only_of_cs
  next_chunk_convert_and_install next_chunk_epilogue_141c
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBridge (
  evalListPhys evalListSlots evalListPhys_drop evalListSlots_drop
  chunkAtLoopVal_step pointAtVal_polys pointAtVal_points_lt pointAtVal_points_ge chunkAtLoopVal_polys_fst
  x0_elem_of_trunc16 zext64_trunc16 ptsTo_byte_eq emit_hi_orr_lsr8 emit_lo_orr
  reaches_with_rb reaches_rw_pre zext_w26_trunc16 zext16_lsl1_eq ne32_even ne32_odd
  reaches_pull_pure_4th out_buf_split_step out_buf_join_step
  PolyUnpacked PointUnpacked polySliceOwn_repack pointSliceOwn_repack polyOwn_expose pointOwn_expose
  PathBSlots pathBSlots_reclaim
)

attribute [local simp] polyComputeAtOnceInvSpec_frameX16 polyComputeAtOnceInvSpec_frameX30

/-! ## 3. Path A (`.polys`, `0x008c -> 0x141c`) & Path B (`.points`, `0x01b0 -> 0x141c`) -/

section Loops
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

set_option maxHeartbeats 800000 in
/-- 16-iteration `.polys` evaluation loop (`0x008c .. 0x00dc -> 0x0070 .. 0x0088 -> 0x141c`). -/
theorem next_chunk_polys_loop [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (heval_ctx : ctx ⊢ SpqrPolyEvalCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' selfPtr sretPtr outVecPtr : BitVec 64) (encIdx : BitVec 32) (polys : List Poly)
    (physFloor slotsFloor : Nat) (rb0 : MachineRegs) (postRest postGoalSep : SepProp)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x5b0 ≤ rb0.sp.toNat) (hsp'_eq : sp' = rb0.sp - 0x5b0#64)
    (hout_ne : outVecPtr ≠ 0#64) (hout_bnd : outVecPtr.toNat + 32 ≤ 2 ^ 64)
    (hpolys_len : polys.length = 16) (hpolys_max : ∀ p ∈ polys, 2 * p.coefficients.length ≤ MAX_MALLOC_REQ)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hpost : (ChunkOwn sretPtr .full (polyNextChunkVal { idx := encIdx, s := .polys polys }).2 ∗
      ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗ PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
      m.Heap physFloor slotsFloor ∗ postRest) ⊢ postGoalSep)
    (rem' i : Nat) (prefixBs : List (BitVec 8)) (physCur slotsCur : Nat) (rb : MachineRegs)
    (hsum : i + (rem' + 1) = 16) (hpref : prefixBs.length = 2 * i)
    (hinv : prefixBs ++ (chunkAtLoopVal (encIdx.setWidth 16) i (rem' + 1) { idx := encIdx, s := .polys polys }).2.toList =
      (chunkAtLoopVal (encIdx.setWidth 16) 0 16 { idx := encIdx, s := .polys polys }).2.toList)
    (hp_cur : evalListPhys (polys.drop i) + physFloor ≤ physCur)
    (hs_cur : evalListSlots (polys.drop i) + slotsFloor ≤ slotsCur)
    (hsp : rb.sp = sp') (hx21 : rb.x21 = (selfPtr + 8#64) + BitVec.ofNat 64 (24 * i + 16))
    (hx22 : rb.x22 = BitVec.ofNat 64 (rem' + 1)) (hx24 : rb.x24 = selfPtr) (hx25 : rb.x25 = sretPtr)
    (hx26 : rb.x26 = BitVec.zeroExtend 64 (encIdx.setWidth 16)) (hd11 : d11Only rb = d11Only rb0) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x8c)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗
       ptsToUninit sp' 0x1c8 ∗ ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗
       ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗ ptsToU64 (sp' + 0x1d8#64) .full (BitVec.ofNat 64 (2 * i)) ∗
       ptsToUninit (sp' + 0x1e0#64) 0x350 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗ SavedRegsNextChunk rb0 sp' ∗
       ptsTo outVecPtr .full prefixBs ∗ ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * i)) (2 * (rem' + 1)) ∗
       m.Block outVecPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physCur slotsCur ∗ postRest)
      (AbiPostGoal rb0 (0x5b0 + subCap) postGoalSep) := by
  induction rem' using Nat.strongRecOn generalizing i prefixBs physCur slotsCur rb with
  | ind rem' ih =>
  let idx16 := encIdx.setWidth 16
  have hi_lt16 : i < 16 := by omega
  have hi_lt : i < polys.length := by omega
  let p_i : Poly := polys[i]'hi_lt
  have _v_94 := hpl.ven_next_chunk 0x94 (by decide)
  have hsp'_toNat : sp'.toNat = rb0.sp.toNat - 0x5b0 := by
    rw [hsp'_eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have _hsp_al : sp'.toNat % 16 = 0 := by omega
  have _hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hp_drop : evalListPhys (polys.drop i) = polyComputeAtPhysNeed p_i.coefficients.length + evalListPhys (polys.drop (i + 1)) :=
    evalListPhys_drop hi_lt
  have hs_drop : evalListSlots (polys.drop i) = polyComputeAtSlotsCost p_i.coefficients.length + evalListSlots (polys.drop (i + 1)) :=
    evalListSlots_drop hi_lt
  refine reaches_rw_pre (by rw [polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_lt, out_buf_split_step hout_bnd hsum]) ?_
  sep_rw [polyOwn_expose m ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) p_i]
  refine reaches_rw_pre (by simp only [sepExists_sepConj_left]; rfl) ?_
  apply Reaches.exists_left; intro cap; apply Reaches.exists_left; intro bufPtr; apply Reaches.exists_left; intro bufRest
  refine reaches_rw_pre (by rw [sepConj_assoc]) ?_; apply Reaches.pure_left; rintro ⟨_, hbuf_bnd, hrepack⟩
  dsimp only [PolyUnpacked]
  have hx21_ldp : (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) =
      selfPtr + BitVec.ofNat 64 (8 + (24 * i + 16) + 18446744073709551608) := by
    rw [bv_add_ofNat_add selfPtr 8 (24 * i), bv_add_ofNat_add selfPtr (8 + 24 * i) 8]
    apply congrArg (selfPtr + ·); apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
  have hrb : rb =
      { rb with
        sp := sp', x21 := (selfPtr + 8#64) + BitVec.ofNat 64 (24 * i + 16),
        x22 := BitVec.ofNat 64 (rem' + 1), x24 := selfPtr, x25 := sretPtr,
        x26 := BitVec.zeroExtend 64 idx16 } := by
    cases rb; dsimp only [idx16] at hsp hx21 hx22 hx24 hx25 hx26 ⊢
    subst hsp hx21 hx22 hx24 hx25 hx26; rfl
  rw [hrb] at hd11; refine reaches_rw_pre (by rw [hrb, hx21_ldp]) ?_; clear hrb
  sym_steps to 0x94
  have _heval_sn : 272 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap := by omega
  have _heval_p : bufPtr = bufPtr ∧ BitVec.ofNat 64 p_i.coefficients.length = BitVec.ofNat 64 p_i.coefficients.length ∧
      (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 idx16).truncate 32)).truncate 16 = (GF16.new idx16).value ∧
      bufPtr.toNat + 2 * p_i.coefficients.length ≤ 2 ^ 64 ∧ 2 * p_i.coefficients.length ≤ MAX_MALLOC_REQ ∧
      polyComputeAtPhysNeed p_i.coefficients.length ≤ physCur ∧ polyComputeAtSlotsCost p_i.coefficients.length ≤ slotsCur :=
    ⟨rfl, rfl, zext_w26_trunc16 idx16, hbuf_bnd, hpolys_max p_i (List.getElem_mem hi_lt), by omega, by omega⟩
  sym_call (poly_compute_at_atom_ok m bufPtr .full p_i (GF16.new idx16)
    physCur slotsCur allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hpl.eval heval_ctx hdeps hcpu)
  have hcs := ‹CalleeSavedPreserved _ _›
  refine reaches_pull_pure_4th fun hx0 => ?_
  refine reaches_rw_pre (by rw [← hx21_ldp]) ?_
  have honce := polyComputeAtOncePost_to_inv pl p_i.coefficients.length
  let physNext := physCur - polyComputeAtPhysNeed p_i.coefficients.length
  let slotsNext := slotsCur - polyComputeAtSlotsCost p_i.coefficients.length
  have hheap : m.Heap (physCur - polyComputeAtPhysCost p_i.coefficients.length) slotsNext ⊢ m.Heap physNext slotsNext :=
    m.Heap_mono (by have := polyComputeAtPhysCost_le_need p_i.coefficients.length; omega) (Nat.le_refl _)
  sep_rw [honce]; sep_rw [hheap]
  have hrep' : (ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap) ∗
      ptsTo (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 p_i.coefficients.length)) ∗
      ptsTo bufPtr .full (gf16ListLeBytes p_i.coefficients) ∗ bufRest) ⊢
      PolyOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full p_i := hrepack
  sep_rw [hrep']; sep_rw [polySliceOwn_repack m (selfPtr + 8#64) polys hi_lt]
  sym_steps to 0xa8
  sym_branch hbr_a8
  · sym_steps to 0xd0
    sym_branch hbr_d0
    · sym_steps to 0x88
      let b0 := ((polyComputeAtVal p_i (GF16.new idx16)).value >>> 8).setWidth 8
      let b1 := (polyComputeAtVal p_i (GF16.new idx16)).value.setWidth 8
      refine reaches_rw_pre (by rw [emit_hi_orr_lsr8 hx0, emit_lo_orr hx0]) ?_
      have hjoin := out_buf_join_step hout_bnd hi_lt16 hpref b0 b1
      have ha20 : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by
        rw [← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]
      cases rem' with
      | zero =>
        have hi15 : i = 15 := by omega
        subst hi15
        sym_steps to 0x141c
        refine reaches_rw_pre (by rw [ptsToUninit_zero]) ?_
        have hout_eq : prefixBs ++ [b0, b1] = (polyNextChunkVal { idx := encIdx, s := .polys polys }).2.data.toList := by
          rw [chunkAtLoopVal_step idx16 (by decide), pointAtVal_polys encIdx hpolys_len (by decide) idx16] at hinv
          simpa [polyNextChunkVal, chunkAtLoopVal, b0, b1, p_i, List.append_assoc] using hinv
        refine reaches_with_rb fun rb_cur hrb_cur => ?_
        have hepi := next_chunk_epilogue_141c (stackRem := subCap) hpl hcode hdeps rb0 rb_cur selfPtr sretPtr outVecPtr encIdx
          (polyNextChunkVal { idx := encIdx, s := .polys polys }).2
          physNext slotsNext physFloor slotsFloor
          (PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ postRest)
          postGoalSep hsp0_align hsp0_bnd (by omega) hout_ne (by dsimp [physNext]; omega) (by dsimp [slotsNext]; omega)
          (by rw [hrb_cur, hsp'_eq]) (by rw [hrb_cur]; rfl) (by rw [hrb_cur]) (by rw [hrb_cur])
          (by rw [hrb_cur]; exact zext64_trunc16 idx16)
          (by rw [hrb_cur]; exact (d11Only_of_cs hcs).trans hd11) (Entails.trans (by sep_perm) hpost)
        dsimp only at hepi
        exact Reaches.mono_pre (by sep_rw [Entails.of_eq hjoin]; rw [hout_eq, hsp'_eq]; sep_cancel) hepi
      | succ rem'' =>
        sym_branch hbr_88
        · exfalso
          simp at hbr_88
          have ht := congrArg BitVec.toNat hbr_88
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change rem'' + 1 + 1 = 1 at ht; omega
        · have ha21 : selfPtr + BitVec.ofNat 64 (8 + (24 * i + 16) + 24) =
              (selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1) + 16) := by
            rw [bv_add_ofNat_add selfPtr 8 (24 * (i + 1) + 16),
                show 8 + (24 * i + 16) + 24 = 8 + (24 * (i + 1) + 16) by omega]
          have ha22 : BitVec.ofNat 64 (rem'' + 2) - 1#64 = BitVec.ofNat 64 (rem'' + 1) := by
            rw [show rem'' + 2 = (rem'' + 1) + 1 from rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
          have hinv_next : (prefixBs ++ [b0, b1]) ++
              (chunkAtLoopVal idx16 (i + 1) (rem'' + 1) { idx := encIdx, s := .polys polys }).2.toList =
              (chunkAtLoopVal idx16 0 16 { idx := encIdx, s := .polys polys }).2.toList := by
            rw [chunkAtLoopVal_step idx16 hi_lt16, pointAtVal_polys encIdx hpolys_len hi_lt16 idx16] at hinv
            simpa [b0, b1, p_i, List.append_assoc] using hinv
          refine reaches_with_rb fun rb_cur hrb_cur => ?_
          refine Reaches.mono_pre (by sep_rw [Entails.of_eq hjoin]; rw [ha20]; sep_cancel)
            (ih rem'' (Nat.lt_succ_self rem'') (i + 1) (prefixBs ++ [b0, b1]) physNext slotsNext rb_cur
              (by omega) (by rw [List.length_append, hpref]; simp; omega) hinv_next
              (by dsimp [physNext]; omega) (by dsimp [slotsNext]; omega)
              (by rw [hrb_cur]) (by rw [hrb_cur]; exact ha21) (by rw [hrb_cur]; exact ha22)
              (by rw [hrb_cur]) (by rw [hrb_cur]) (by rw [hrb_cur])
              (by rw [hrb_cur]; exact (d11Only_of_cs hcs).trans hd11))
    · simp at hbr_d0; exact False.elim (ne32_odd hi_lt16 hbr_d0)
  · simp at hbr_a8; exact False.elim (ne32_even hi_lt16 hbr_a8)

set_option maxHeartbeats 900000 in
/-- Post-conversion Path-B `Poly::compute_at` loop (`0x01b8 .. 0x0214 -> 0x017c .. 0x01ac -> 0x141c`). -/
theorem next_chunk_points_polys_from_1b8 [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (heval_ctx : ctx ⊢ SpqrPolyEvalCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' selfPtr sretPtr outVecPtr : BitVec 64) (bs90 : List (BitVec 8))
    (encIdx : BitVec 32) (polys : List Poly) (outChunk : Chunk)
    (physFloor slotsFloor : Nat) (rb0 : MachineRegs) (postRest postGoalSep : SepProp)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x5b0 ≤ rb0.sp.toNat) (hsp'_eq : sp' = rb0.sp - 0x5b0#64)
    (hbs90 : bs90.length = 48) (hout_ne : outVecPtr ≠ 0#64) (hout_bnd : outVecPtr.toNat + 32 ≤ 2 ^ 64)
    (hpolys_len : polys.length = 16) (hpolys_max : ∀ p ∈ polys, 2 * p.coefficients.length ≤ MAX_MALLOC_REQ)
    (hidx_chunk : outChunk.index = encIdx.setWidth 16)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hpost : (ChunkOwn sretPtr .full outChunk ∗ ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
      ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
      PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
      m.Heap physFloor slotsFloor ∗ postRest) ⊢ postGoalSep)
    (rem' i : Nat) (prefixBs : List (BitVec 8)) (physCur slotsCur : Nat) (rb : MachineRegs)
    (hsum : i + (rem' + 1) = 16) (hpref : prefixBs.length = 2 * i)
    (hinv : prefixBs ++ (chunkAtLoopVal (encIdx.setWidth 16) i (rem' + 1) { idx := encIdx, s := .polys polys }).2.toList =
      outChunk.data.toList)
    (hp_cur : evalListPhys (polys.drop i) + physFloor ≤ physCur)
    (hs_cur : evalListSlots (polys.drop i) + slotsFloor ≤ slotsCur)
    (hsp : rb.sp = sp') (hx9 : rb.x9 = BitVec.ofNat 64 i) (hx19 : rb.x19 = selfPtr + 8#64)
    (hx24 : rb.x24 = selfPtr) (hx25 : rb.x25 = sretPtr)
    (hx26 : rb.x26 = BitVec.zeroExtend 64 (encIdx.setWidth 16)) (hx27 : rb.x27 = 24#64)
    (hv1 : rb.simd.v1 = pack4h 1#16 1#16 1#16 1#16)
    (hv3 : rb.simd.v3 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)
    (hd11 : d11Only rb = d11Only rb0) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1b8)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗ PathBSlots sp' bs90 ∗
       ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗ ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗
       ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
       ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗ ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗
       ptsToU64 (sp' + 0x1d8#64) .full (BitVec.ofNat 64 (2 * i)) ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
       SavedRegsNextChunk rb0 sp' ∗ ptsTo outVecPtr .full prefixBs ∗
       ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * i)) (2 * (rem' + 1)) ∗ m.Block outVecPtr 32 ∗
       ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physCur slotsCur ∗ postRest)
      (AbiPostGoal rb0 (0x5b0 + subCap) postGoalSep) := by
  induction rem' using Nat.strongRecOn generalizing i prefixBs physCur slotsCur rb with
  | ind rem' ih =>
  let idx16 := encIdx.setWidth 16
  have hi_lt16 : i < 16 := by omega
  have hi_lt : i < polys.length := by omega
  let p_i : Poly := polys[i]'hi_lt
  have _v_1d4 := hpl.ven_next_chunk 0x1d4 (by decide)
  have hsp'_toNat : sp'.toNat = rb0.sp.toNat - 0x5b0 := by
    rw [hsp'_eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have _hsp_al : sp'.toNat % 16 = 0 := by omega
  have _hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hp_drop : evalListPhys (polys.drop i) = polyComputeAtPhysNeed p_i.coefficients.length + evalListPhys (polys.drop (i + 1)) :=
    evalListPhys_drop hi_lt
  have hs_drop : evalListSlots (polys.drop i) = polyComputeAtSlotsCost p_i.coefficients.length + evalListSlots (polys.drop (i + 1)) :=
    evalListSlots_drop hi_lt
  refine reaches_rw_pre (by rw [polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_lt, out_buf_split_step hout_bnd hsum]) ?_
  sep_rw [polyOwn_expose m ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) p_i]
  refine reaches_rw_pre (by simp only [sepExists_sepConj_left]; rfl) ?_
  apply Reaches.exists_left; intro cap; apply Reaches.exists_left; intro bufPtr; apply Reaches.exists_left; intro bufRest
  refine reaches_rw_pre (by rw [sepConj_assoc]) ?_; apply Reaches.pure_left; rintro ⟨_, hbuf_bnd, hrepack⟩
  dsimp only [PolyUnpacked]
  have hmadd : (selfPtr + 8#64) + BitVec.ofNat 64 i * 24#64 = (selfPtr + 8#64) + BitVec.ofNat 64 (24 * i) := by
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have hrb : rb =
      { rb with
        sp := sp', x9 := BitVec.ofNat 64 i, x19 := selfPtr + 8#64,
        x24 := selfPtr, x25 := sretPtr, x26 := BitVec.zeroExtend 64 idx16, x27 := 24#64,
        simd := { rb.simd with
          v1 := pack4h 1#16 1#16 1#16 1#16,
          v3 := pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 } } := by
    cases rb; rename_i simd; cases simd; dsimp only [idx16] at hsp hx9 hx19 hx24 hx25 hx26 hx27 hv1 hv3 ⊢
    subst hsp hx9 hx19 hx24 hx25 hx26 hx27 hv1 hv3; rfl
  rw [hrb] at hd11; refine reaches_rw_pre (by rw [hrb, ← hmadd]) ?_; clear hrb
  sym_steps to 0x1d4
  have _heval_sn : 272 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap := by omega
  have _heval_p : bufPtr = bufPtr ∧ BitVec.ofNat 64 p_i.coefficients.length = BitVec.ofNat 64 p_i.coefficients.length ∧
      (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 idx16).truncate 32)).truncate 16 = (GF16.new idx16).value ∧
      bufPtr.toNat + 2 * p_i.coefficients.length ≤ 2 ^ 64 ∧ 2 * p_i.coefficients.length ≤ MAX_MALLOC_REQ ∧
      polyComputeAtPhysNeed p_i.coefficients.length ≤ physCur ∧ polyComputeAtSlotsCost p_i.coefficients.length ≤ slotsCur :=
    ⟨rfl, rfl, zext_w26_trunc16 idx16, hbuf_bnd, hpolys_max p_i (List.getElem_mem hi_lt), by omega, by omega⟩
  sym_call (poly_compute_at_atom_ok m bufPtr .full p_i (GF16.new idx16)
    physCur slotsCur allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv hpl.eval heval_ctx hdeps hcpu)
  have hcs := ‹CalleeSavedPreserved _ _›
  refine reaches_pull_pure_4th fun hx0 => ?_
  refine reaches_rw_pre (by rw [hmadd]) ?_
  have honce := polyComputeAtOncePost_to_inv pl p_i.coefficients.length
  let physNext := physCur - polyComputeAtPhysNeed p_i.coefficients.length
  let slotsNext := slotsCur - polyComputeAtSlotsCost p_i.coefficients.length
  have hheap : m.Heap (physCur - polyComputeAtPhysCost p_i.coefficients.length) slotsNext ⊢ m.Heap physNext slotsNext :=
    m.Heap_mono (by have := polyComputeAtPhysCost_le_need p_i.coefficients.length; omega) (Nat.le_refl _)
  sep_rw [honce]; sep_rw [hheap]
  have hrep' : (ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap) ∗
      ptsTo (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 p_i.coefficients.length)) ∗
      ptsTo bufPtr .full (gf16ListLeBytes p_i.coefficients) ∗ bufRest) ⊢
      PolyOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full p_i := hrepack
  sep_rw [hrep']; sep_rw [polySliceOwn_repack m (selfPtr + 8#64) polys hi_lt]
  sym_steps to 0x1f0
  sym_branch hbr_1f0
  · sym_steps to 0x214
    sym_branch hbr_214
    · sym_steps to 0x1ac
      let b0 := ((polyComputeAtVal p_i (GF16.new idx16)).value >>> 8).setWidth 8
      let b1 := (polyComputeAtVal p_i (GF16.new idx16)).value.setWidth 8
      refine reaches_rw_pre (by rw [emit_lo_orr hx0]) ?_
      sep_rw [ptsTo_byte_eq (outVecPtr + BitVec.ofNat 64 (2 * i)) b0]
      rotate_left
      · intro k hk; dsimp only [b0]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp; exact x0_elem_of_trunc16 hx0 _
      have hjoin := out_buf_join_step hout_bnd hi_lt16 hpref b0 b1
      have ha20 : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by
        rw [← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]
      have ha9 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [← BitVec.ofNat_add]
      cases rem' with
      | zero =>
        have hi15 : i = 15 := by omega
        subst hi15
        sym_steps to 0x141c
        refine reaches_rw_pre (by rw [ptsToUninit_zero]) ?_
        have hout_eq : prefixBs ++ [b0, b1] = outChunk.data.toList := by
          rw [chunkAtLoopVal_step idx16 (by decide), pointAtVal_polys encIdx hpolys_len (by decide) idx16] at hinv
          simpa [chunkAtLoopVal, b0, b1, p_i, List.append_assoc] using hinv
        have hrec_b := pathBSlots_reclaim sp' selfPtr (BitVec.ofNat 64 15) hbs90
          rb.simd.v2 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) rb.simd.v0 (pack4h 1#16 1#16 1#16 1#16)
        let postTail : SepProp :=
          ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
          PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ postRest
        let epiKeep : SepProp :=
          StackBelow sp' subCap ∗ ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗
          ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗ ptsToU64 (sp' + 0x1d8#64) .full 0x20#64 ∗
          ptsToUninit (sp' + 0x538#64) 8 ∗ SavedRegsNextChunk rb0 sp' ∗
          ptsTo outVecPtr .full outChunk.data.toList ∗ m.Block outVecPtr 32 ∗
          ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
          m.Heap physNext slotsNext ∗ postTail
        refine reaches_bupd_from_2nd (Q_rest := (ptsToUninit sp' 0x1c8 ∗ ptsToUninit (sp' + 0x1e0#64) 0x350) ∗ epiKeep) ?_
          (Entails.trans (by dsimp only [epiKeep, postTail]; sep_rw [Entails.of_eq hjoin]; rw [hout_eq]; sep_cancel : _ ⊢ _ ∗ epiKeep)
            (Entails.trans (sepConj_mono hrec_b Entails.rfl) (bupd_frame_r _ _)))
        dsimp only [epiKeep]
        refine reaches_with_rb fun rb_cur hrb_cur => ?_
        have hepi := next_chunk_epilogue_141c (stackRem := subCap) hpl hcode hdeps rb0 rb_cur selfPtr sretPtr outVecPtr encIdx outChunk
          physNext slotsNext physFloor slotsFloor postTail postGoalSep
          hsp0_align hsp0_bnd (by omega) hout_ne (by dsimp [physNext]; omega) (by dsimp [slotsNext]; omega)
          (by rw [hrb_cur, hsp'_eq]) (by rw [hrb_cur]; rfl) (by rw [hrb_cur]) (by rw [hrb_cur])
          (by rw [hrb_cur, hidx_chunk]; exact zext64_trunc16 idx16)
          (by rw [hrb_cur]; exact (d11Only_of_cs hcs).trans hd11) (Entails.trans (by dsimp only [postTail]; sep_perm) hpost)
        dsimp only at hepi
        exact Reaches.mono_pre (by rw [hsp'_eq]; sep_cancel) hepi
      | succ rem'' =>
        sym_branch hbr_1ac
        · exfalso
          simp at hbr_1ac; have ht := congrArg BitVec.toNat hbr_1ac
          rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change i + 1 = 16 at ht; omega
        · sym_steps to 0x1b8
          have hd_simd :
              (ptsTo (sp' + 0xd0#64) .full (leBytes128 rb.simd.v2 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
               ptsTo (sp' + 0xf0#64) .full (leBytes128 rb.simd.v0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16))) ⊢
              |==> (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32) :=
            Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _)
          let stepKeep : SepProp :=
            StackBelow sp' subCap ∗ PathBSlots sp' bs90 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
            ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 (i + 1)) ∗
            ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗ ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗
            ptsToU64 (sp' + 0x1d8#64) .full (BitVec.ofNat 64 (2 * (i + 1))) ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
            SavedRegsNextChunk rb0 sp' ∗ ptsTo outVecPtr .full (prefixBs ++ [b0, b1]) ∗
            ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * (i + 1))) (2 * (rem'' + 1)) ∗
            m.Block outVecPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
            ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
            PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
            m.Heap physNext slotsNext ∗ postRest
          refine reaches_bupd_from_2nd (Q_rest := (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32) ∗ stepKeep) ?_
            (Entails.trans (by dsimp only [stepKeep]; sep_rw [Entails.of_eq hjoin]; rw [ha20, ha9]; sep_cancel : _ ⊢ _ ∗ stepKeep)
              (Entails.trans (sepConj_mono hd_simd Entails.rfl) (bupd_frame_r _ _)))
          dsimp only [stepKeep]
          have hinv_next : (prefixBs ++ [b0, b1]) ++
              (chunkAtLoopVal idx16 (i + 1) (rem'' + 1) { idx := encIdx, s := .polys polys }).2.toList = outChunk.data.toList := by
            rw [chunkAtLoopVal_step idx16 hi_lt16, pointAtVal_polys encIdx hpolys_len hi_lt16 idx16] at hinv
            simpa [b0, b1, p_i, List.append_assoc] using hinv
          refine reaches_with_rb fun rb_cur hrb_cur => ?_
          refine Reaches.mono_pre (by sep_cancel)
            (ih rem'' (Nat.lt_succ_self rem'') (i + 1) (prefixBs ++ [b0, b1]) physNext slotsNext rb_cur
              (by omega) (by rw [List.length_append, hpref]; simp; omega) hinv_next
              (by dsimp [physNext]; omega) (by dsimp [slotsNext]; omega)
              (by rw [hrb_cur]) (by rw [hrb_cur]; exact ha9) (by rw [hrb_cur]) (by rw [hrb_cur])
              (by rw [hrb_cur]) (by rw [hrb_cur]) (by rw [hrb_cur]) (by rw [hrb_cur]) (by rw [hrb_cur])
              (by rw [hrb_cur]; exact (d11Only_of_cs hcs).trans hd11))
    · simp at hbr_214; exact False.elim (ne32_odd hi_lt16 hbr_214)
  · simp at hbr_1f0; exact False.elim (ne32_even hi_lt16 hbr_1f0)

set_option maxHeartbeats 1000000 in
/-- Pre-conversion Path-B `.points` scan loop (`0x01b0 .. 0x0260 -> 0x017c .. 0x01ac`), either
finishing directly in `.points` or invoking `next_chunk_convert_and_install` (`0x0264 -> 0x01b8`)
followed by `next_chunk_points_polys_from_1b8`. -/
theorem next_chunk_points_scan_from_1b0 [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' selfPtr sretPtr outVecPtr : BitVec 64) (bs90 pad0 : List (BitVec 8))
    (encIdx : BitVec 32) (pts : List Point)
    (physAfter32 slotsAfter32 physFloor slotsFloor : Nat)
    (rb0 : MachineRegs) (postRest postGoalSep : SepProp)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x5b0 ≤ rb0.sp.toNat) (hsp'_eq : sp' = rb0.sp - 0x5b0#64)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hbs90 : bs90.length = 48) (hpad0 : pad0.length = 4)
    (hout_ne : outVecPtr ≠ 0#64) (hout_bnd : outVecPtr.toNat + 32 ≤ 2 ^ 64)
    (hpts_len : pts.length = 16) (hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hphys_32 : physFloor ≤ physAfter32) (hslots_32 : slotsFloor ≤ slotsAfter32)
    (hphys_conv : ∀ k : Nat, 16 * mallocPhysCost 2 + interpListPhys pts +
      evalListPhys ((pointsToPolysVal pts).drop k) + physFloor ≤ physAfter32)
    (hslots_conv : ∀ k : Nat, 16 * mallocSlotsCost 2 + interpListSlots pts +
      evalListSlots ((pointsToPolysVal pts).drop k) + slotsFloor ≤ slotsAfter32)
    (hpost_pts : (polyNextChunkVal { idx := encIdx, s := .points pts }).1 = { idx := encIdx + 1#32, s := .points pts } →
      (ChunkOwn sretPtr .full (polyNextChunkVal { idx := encIdx, s := .points pts }).2 ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physFloor slotsFloor ∗ postRest) ⊢ postGoalSep)
    (hpost_polys : (polyNextChunkVal { idx := encIdx, s := .points pts }).1 =
        { idx := encIdx + 1#32, s := .polys (pointsToPolysVal pts) } →
      (ChunkOwn sretPtr .full (polyNextChunkVal { idx := encIdx, s := .points pts }).2 ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full (pointsToPolysVal pts) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physFloor slotsFloor ∗ postRest) ⊢ postGoalSep)
    (rem' i : Nat) (prefixBs : List (BitVec 8)) (rb : MachineRegs)
    (hsum : i + (rem' + 1) = 16) (hpref : prefixBs.length = 2 * i)
    (hfst : (chunkAtLoopVal (encIdx.setWidth 16) 0 16 { idx := encIdx, s := .points pts }).1 =
      (chunkAtLoopVal (encIdx.setWidth 16) i (rem' + 1) { idx := encIdx, s := .points pts }).1)
    (hinv : prefixBs ++ (chunkAtLoopVal (encIdx.setWidth 16) i (rem' + 1) { idx := encIdx, s := .points pts }).2.toList =
      (chunkAtLoopVal (encIdx.setWidth 16) 0 16 { idx := encIdx, s := .points pts }).2.toList)
    (hsp : rb.sp = sp') (hx29 : rb.x29 = sp' + 0x550#64) (hx9 : rb.x9 = BitVec.ofNat 64 i)
    (hx19 : rb.x19 = selfPtr + 8#64) (hx20 : rb.x20 = BitVec.ofNat 64 (2 * i))
    (hx21 : rb.x21.truncate 32 = 0#32) (hx24 : rb.x24 = selfPtr) (hx25 : rb.x25 = sretPtr)
    (hx26 : rb.x26 = BitVec.zeroExtend 64 (encIdx.setWidth 16)) (hx27 : rb.x27 = 24#64)
    (hv1 : rb.simd.v1 = pack4h 1#16 1#16 1#16 1#16)
    (hv3 : rb.simd.v3 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11Only rb = d11Only rb0) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1b0)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗ PathBSlots sp' bs90 ∗
       ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
       ptsToUninit (sp' + 0xc8#64) 8 ∗ ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
       ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗ ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗
       ptsToU64 (sp' + 0x1d8#64) .full (BitVec.ofNat 64 (2 * i)) ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
       SavedRegsNextChunk rb0 sp' ∗ ptsTo outVecPtr .full prefixBs ∗
       ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * i)) (2 * (rem' + 1)) ∗ m.Block outVecPtr 32 ∗
       ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physAfter32 slotsAfter32 ∗ postRest)
      (AbiPostGoal rb0 (0x5b0 + subCap) postGoalSep) := by
  let idx16 := encIdx.setWidth 16
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have heval_ctx : ctx ⊢ SpqrPolyEvalCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hsp'_toNat : sp'.toNat = rb0.sp.toNat - 0x5b0 := by
    rw [hsp'_eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hsp_al : sp'.toNat % 16 = 0 := by omega
  have hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hp_polys_len : (pointsToPolysVal pts).length = 16 := by
    unfold pointsToPolysVal; rw [List.length_map, hpts_len]
  have hp_polys_max : ∀ p ∈ pointsToPolysVal pts, 2 * p.coefficients.length ≤ MAX_MALLOC_REQ := by
    unfold pointsToPolysVal; simp only [List.mem_map]; rintro p ⟨pt, hmem, rfl⟩
    rw [fromCompletePointsVal_length]; have := hn_max pt hmem; dsimp [MAX_MALLOC_REQ]; omega
  induction rem' using Nat.strongRecOn generalizing i prefixBs rb with
  | ind rem' ih =>
  have hi_lt16 : i < 16 := by omega
  have hi_lt : i < pts.length := by omega
  let pt_i : Point := pts[i]'hi_lt
  refine reaches_rw_pre (by rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hi_lt]) ?_
  sep_rw [pointOwn_expose m ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) pt_i]
  refine reaches_rw_pre (by simp only [sepExists_sepConj_left]; rfl) ?_
  apply Reaches.exists_left; intro cap; apply Reaches.exists_left; intro bufPtr; apply Reaches.exists_left; intro bufRest
  refine reaches_rw_pre (by rw [sepConj_assoc]) ?_; apply Reaches.pure_left; rintro ⟨_, hbuf_bnd, hrepack_u⟩
  dsimp only [PointUnpacked]
  have hrepack : (ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full bufPtr ∗
      ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pt_i.value.length) ∗
      ptsTo bufPtr .full (gf16ListLeBytes pt_i.value) ∗ bufRest) ⊢
      PointOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full pt_i := hrepack_u
  have hmadd : (selfPtr + 8#64) + BitVec.ofNat 64 i * 24#64 = (selfPtr + 8#64) + BitVec.ofNat 64 (24 * i) := by
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have hrb : rb =
      { rb with
        sp := sp', x29 := sp' + 0x550#64, x9 := BitVec.ofNat 64 i,
        x19 := selfPtr + 8#64, x20 := BitVec.ofNat 64 (2 * i), x24 := selfPtr, x25 := sretPtr,
        x26 := BitVec.zeroExtend 64 idx16, x27 := 24#64,
        simd := { rb.simd with
          v1 := pack4h 1#16 1#16 1#16 1#16,
          v3 := pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 } } := by
    cases rb; rename_i simd; cases simd
    dsimp only [idx16] at hsp hx29 hx9 hx19 hx20 hx24 hx25 hx26 hx27 hv1 hv3 ⊢
    subst hsp hx29 hx9 hx19 hx20 hx24 hx25 hx26 hx27 hv1 hv3; rfl
  rw [hrb] at hx21 hv9 hv10 hd11; refine reaches_rw_pre (by rw [hrb]) ?_; clear hrb
  sym_steps to 0x1b4
  sym_branch hbr_tbz
  · refine reaches_rw_pre (by rw [← hmadd]) ?_
    sym_steps to 0x240
    have hn64 : pt_i.value.length < 2 ^ 64 := by have := hn_max pt_i (List.getElem_mem hi_lt); omega
    have hidx_z : (BitVec.zeroExtend 64 idx16).toNat = idx16.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans idx16.isLt (by decide))]
    sym_branch hbr_ls
    · -- `pt_i.value.length ≤ idx16.toNat`: repack `PointOwn` and convert at `0x264`!
      have hlen_le : pt_i.value.length ≤ idx16.toNat := by
        simp only [decide_eq_true_eq, BitVec.le_def] at hbr_ls
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hidx_z] at hbr_ls; exact hbr_ls
      refine reaches_rw_pre (by rw [hmadd]) ?_
      have hpack_ones :
          (ptsTo (sp' + 0xd0#64) .full (leBytes128 rb.simd.v2 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
           ptsTo (sp' + 0xf0#64) .full (leBytes128 rb.simd.v0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16))) ⊢
          OnesSimdSlots sp' := by
        rw [ptsTo_u128_pair, bv_add_ofNat_add sp' 0xd0 16, ptsTo_u128_pair, bv_add_ofNat_add sp' 0xf0 16, sepConj_assoc]
        unfold OnesSimdSlots
        exact sepConj_mono (sepExists_intro _ rb.simd.v2)
          (sepConj_mono Entails.rfl (sepConj_mono (sepExists_intro _ rb.simd.v0) Entails.rfl))
      let convFrame : SepProp :=
        ptsToUninit sp' 12 ∗ ptsToUninit (sp' + 0x40#64) 8 ∗ ptsToUninit (sp' + 0x70#64) 16 ∗
        ptsToUninit (sp' + 0x110#64) 8 ∗ ptsToUninit (sp' + 0x120#64) 48 ∗ ptsToUninit (sp' + 0x1c0#64) 8 ∗
        ptsToUninit (sp' + 0x508#64) 8 ∗ ptsToUninit (sp' + 0x518#64) 24 ∗
        ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗ ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗
        ptsToU64 (sp' + 0x1d8#64) .full (BitVec.ofNat 64 (2 * i)) ∗ SavedRegsNextChunk rb0 sp' ∗
        ptsTo outVecPtr .full prefixBs ∗ ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * i)) (2 * (rem' + 1)) ∗
        m.Block outVecPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗ postRest
      let physConv := physAfter32 - (16 * mallocPhysCost 2 + interpListPhys pts)
      let slotsConv := slotsAfter32 - (16 * mallocSlotsCost 2 + interpListSlots pts)
      have hpc := hphys_conv i; have hsc := hslots_conv i
      refine reaches_with_rb fun rb_cur hrb_cur => ?_
      refine Reaches.mono_pre
        (by sep_rw [hrepack]; sep_rw [pointSliceOwn_repack m (selfPtr + 8#64) pts hi_lt]
            sep_rw [hpack_ones]; dsimp only [PathBSlots, convFrame]; sep_cancel)
        (next_chunk_convert_and_install (m := m) (subCap := subCap) hpl hctx hdeps hcpu
          sp' selfPtr sretPtr (BitVec.zeroExtend 64 idx16) .full bs90 pad0 pts i
          physAfter32 slotsAfter32 rb_cur rb_cur convFrame (AbiPostGoal rb0 (0x5b0 + subCap) postGoalSep)
          hpts_len hn_max hbs90 hpad0 hself_bnd hsp_al hsp_bnd hsubCap
          (by omega) (by omega)
          (by rw [hrb_cur]) (by rw [hrb_cur]) rfl (by rw [hrb_cur])
          (by rw [hrb_cur]) (by rw [hrb_cur]) (by rw [hrb_cur]; exact hv9) (by rw [hrb_cur]; exact hv10)
          rfl
          (fun rb_1b8 hsp_o _ hx9_o hx19_o hx24_o hx25_o hx26_o hx27_o hv1_o hv3_o hd11_o => ?_))
      dsimp only [convFrame]
      have hge : ¬ idx16.toNat < pt_i.value.length := by omega
      have hfst_polys : (polyNextChunkVal { idx := encIdx, s := .points pts }).1 =
          { idx := encIdx + 1#32, s := .polys (pointsToPolysVal pts) } := by
        dsimp only [polyNextChunkVal]
        rw [hfst, chunkAtLoopVal_step idx16 hi_lt16, pointAtVal_points_ge encIdx hpts_len hi_lt16 idx16 hge,
            chunkAtLoopVal_polys_fst idx16 encIdx hp_polys_len rem' (i + 1) (by omega)]
      have hinv_polys : prefixBs ++
          (chunkAtLoopVal idx16 i (rem' + 1) { idx := encIdx, s := .polys (pointsToPolysVal pts) }).2.toList =
          (polyNextChunkVal { idx := encIdx, s := .points pts }).2.data.toList := by
        dsimp only [polyNextChunkVal]
        rw [chunkAtLoopVal_step idx16 hi_lt16, pointAtVal_points_ge encIdx hpts_len hi_lt16 idx16 hge] at hinv
        rw [chunkAtLoopVal_step idx16 hi_lt16, pointAtVal_polys encIdx hp_polys_len hi_lt16 idx16]
        exact hinv
      refine Reaches.mono_pre (by dsimp only [PathBSlots]; sep_cancel)
        (next_chunk_points_polys_from_1b8 hpl hcode heval_ctx hdeps hcpu
          sp' selfPtr sretPtr outVecPtr bs90 encIdx (pointsToPolysVal pts)
          (polyNextChunkVal { idx := encIdx, s := .points pts }).2
          physFloor slotsFloor rb0 postRest postGoalSep
          hsp0_align hsp0_bnd hsp'_eq hbs90 hout_ne hout_bnd hp_polys_len hp_polys_max rfl hsubCap
          (hpost_polys hfst_polys) rem' i prefixBs physConv slotsConv rb_1b8
          hsum hpref hinv_polys (by dsimp [physConv]; omega) (by dsimp [slotsConv]; omega)
          hsp_o hx9_o hx19_o hx24_o hx25_o hx26_o hx27_o hv1_o hv3_o
          ((d11Only_of_d11To15 hd11_o).trans (by rw [hrb_cur]; exact hd11)))
    · -- `idx16.toNat < pt_i.value.length`: direct `ldrh` at `0x24c`!
      have hlt_idx : idx16.toNat < pt_i.value.length := by
        simp only [decide_eq_false_iff_not, BitVec.le_def] at hbr_ls
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hidx_z] at hbr_ls; omega
      have hgetD_eq : (pt_i.value.getD idx16.toNat GF16.ZERO) = (pt_i.value[idx16.toNat]'hlt_idx) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_idx]; rfl
      refine reaches_rw_pre (by
        rw [hmadd, ptsTo_gf16_focus bufPtr .full pt_i.value idx16.toNat hlt_idx (by omega),
            out_buf_split_step hout_bnd hsum, hgetD_eq, ← zext16_lsl1_eq idx16, ← hmadd]) ?_
      sym_steps to 0x25c
      sym_branch hbr_25c
      · simp at hbr_25c; exact False.elim (ne32_even hi_lt16 hbr_25c)
      · sym_steps to 0x214
        sym_branch hbr_214
        · sym_steps to 0x1ac
          let b0 := ((pt_i.value[idx16.toNat]'hlt_idx).value >>> 8).setWidth 8
          let b1 := (pt_i.value[idx16.toNat]'hlt_idx).value.setWidth 8
          sep_rw [ptsTo_byte_eq (outVecPtr + BitVec.ofNat 64 (2 * i)) b0]
          rotate_left
          · intro k hk; dsimp only [b0]
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          sep_rw [ptsTo_byte_eq (outVecPtr + (BitVec.ofNat 64 (2 * i) + 1#64)) b1]
          rotate_left
          · intro k hk; dsimp only [b1]
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          refine reaches_rw_pre (by rw [zext16_lsl1_eq idx16, ← hgetD_eq, hmadd]) ?_
          sep_rw [← ptsTo_gf16_focus bufPtr .full pt_i.value idx16.toNat hlt_idx (by omega)]
          have hrep_slice := pointSliceOwn_repack m (selfPtr + 8#64) pts hi_lt
          have hjoin := out_buf_join_step hout_bnd hi_lt16 hpref b0 b1
          have ha20 : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by
            rw [← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]
          cases rem' with
          | zero =>
            have hi15 : i = 15 := by omega
            subst hi15
            sym_steps to 0x141c
            refine reaches_rw_pre (by rw [ptsToUninit_zero]) ?_
            have hfst_pts : (polyNextChunkVal { idx := encIdx, s := .points pts }).1 =
                { idx := encIdx + 1#32, s := .points pts } := by
              dsimp only [polyNextChunkVal]
              rw [hfst, chunkAtLoopVal_step idx16 (by decide), pointAtVal_points_lt encIdx hpts_len (by decide) idx16 hlt_idx]; rfl
            have hout_eq : prefixBs ++ [b0, b1] = (polyNextChunkVal { idx := encIdx, s := .points pts }).2.data.toList := by
              rw [chunkAtLoopVal_step idx16 (by decide), pointAtVal_points_lt encIdx hpts_len (by decide) idx16 hlt_idx] at hinv
              simpa [polyNextChunkVal, chunkAtLoopVal, b0, b1, pt_i, List.append_assoc] using hinv
            have hrec_b := pathBSlots_reclaim sp' selfPtr (BitVec.ofNat 64 15) hbs90
              rb.simd.v2 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) rb.simd.v0 (pack4h 1#16 1#16 1#16 1#16)
            let postTail : SepProp :=
              ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
              PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
              ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ postRest
            let epiKeep : SepProp :=
              StackBelow sp' subCap ∗ ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗
              ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗ ptsToU64 (sp' + 0x1d8#64) .full 0x20#64 ∗
              ptsToUninit (sp' + 0x538#64) 8 ∗ SavedRegsNextChunk rb0 sp' ∗
              ptsTo outVecPtr .full (polyNextChunkVal { idx := encIdx, s := .points pts }).2.data.toList ∗
              m.Block outVecPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
              m.Heap physAfter32 slotsAfter32 ∗ postTail
            refine reaches_bupd_from_2nd (Q_rest := (ptsToUninit sp' 0x1c8 ∗ ptsToUninit (sp' + 0x1e0#64) 0x350) ∗ epiKeep) ?_
              (Entails.trans
                (by dsimp only [epiKeep, postTail]; sep_rw [hrepack]; sep_rw [hrep_slice]
                    sep_rw [Entails.of_eq hjoin]; rw [hout_eq]
                    sep_cancel : _ ⊢ _ ∗ epiKeep)
                (Entails.trans (sepConj_mono hrec_b Entails.rfl) (bupd_frame_r _ _)))
            dsimp only [epiKeep]
            refine reaches_with_rb fun rb_cur hrb_cur => ?_
            have hepi := next_chunk_epilogue_141c (stackRem := subCap) hpl hcode hdeps rb0 rb_cur selfPtr sretPtr outVecPtr encIdx
              (polyNextChunkVal { idx := encIdx, s := .points pts }).2
              physAfter32 slotsAfter32 physFloor slotsFloor postTail postGoalSep
              hsp0_align hsp0_bnd (by omega) hout_ne hphys_32 hslots_32
              (by rw [hrb_cur, hsp'_eq]) (by rw [hrb_cur]; rfl) (by rw [hrb_cur]) (by rw [hrb_cur])
              (by rw [hrb_cur]; exact zext64_trunc16 idx16)
              (by rw [hrb_cur]; exact hd11) (Entails.trans (by dsimp only [postTail]; sep_perm) (hpost_pts hfst_pts))
            dsimp only at hepi
            exact Reaches.mono_pre (by rw [hsp'_eq]; sep_cancel) hepi
          | succ rem'' =>
            sym_branch hbr_1ac
            · exfalso
              simp at hbr_1ac; have ht := congrArg BitVec.toNat hbr_1ac
              rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
              change i + 1 = 16 at ht; omega
            · have ha9 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [← BitVec.ofNat_add]
              have hd_c8_simd :
                  (ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗
                   (ptsTo (sp' + 0xd0#64) .full (leBytes128 rb.simd.v2 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
                    ptsTo (sp' + 0xf0#64) .full (leBytes128 rb.simd.v0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16)))) ⊢
                  |==> (ptsToUninit (sp' + 0xc8#64) 8 ∗ (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32)) :=
                Entails.trans
                  (sepConj_mono (ptsTo_uninit_of_full _ _)
                    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _)))
                  (bupd_sepConj _ _)
              let stepKeep : SepProp :=
                StackBelow sp' subCap ∗ PathBSlots sp' bs90 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
                ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗ ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗
                ptsToU64 (sp' + 0x1d8#64) .full (BitVec.ofNat 64 (2 * (i + 1))) ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
                SavedRegsNextChunk rb0 sp' ∗ ptsTo outVecPtr .full (prefixBs ++ [b0, b1]) ∗
                ptsToUninit (outVecPtr + BitVec.ofNat 64 (2 * (i + 1))) (2 * (rem'' + 1)) ∗
                m.Block outVecPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
                ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
                PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
                ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
                m.Heap physAfter32 slotsAfter32 ∗ postRest
              refine reaches_bupd_from_2nd
                (Q_rest := (ptsToUninit (sp' + 0xc8#64) 8 ∗ (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32)) ∗ stepKeep) ?_
                (Entails.trans
                  (by dsimp only [stepKeep]; sep_rw [hrepack]; sep_rw [hrep_slice]
                      sep_rw [Entails.of_eq hjoin]; rw [ha20]
                      sep_cancel : _ ⊢ _ ∗ stepKeep)
                  (Entails.trans (sepConj_mono hd_c8_simd Entails.rfl) (bupd_frame_r _ _)))
              dsimp only [stepKeep]
              have hfst_next : (chunkAtLoopVal idx16 0 16 { idx := encIdx, s := .points pts }).1 =
                  (chunkAtLoopVal idx16 (i + 1) (rem'' + 1) { idx := encIdx, s := .points pts }).1 := by
                rw [hfst, chunkAtLoopVal_step idx16 hi_lt16, pointAtVal_points_lt encIdx hpts_len hi_lt16 idx16 hlt_idx]
              have hinv_next : (prefixBs ++ [b0, b1]) ++
                  (chunkAtLoopVal idx16 (i + 1) (rem'' + 1) { idx := encIdx, s := .points pts }).2.toList =
                  (chunkAtLoopVal idx16 0 16 { idx := encIdx, s := .points pts }).2.toList := by
                rw [chunkAtLoopVal_step idx16 hi_lt16, pointAtVal_points_lt encIdx hpts_len hi_lt16 idx16 hlt_idx] at hinv
                simpa [b0, b1, pt_i, List.append_assoc] using hinv
              refine reaches_with_rb fun rb_cur hrb_cur => ?_
              refine Reaches.mono_pre (by sep_cancel)
                (ih rem'' (Nat.lt_succ_self rem'') (i + 1) (prefixBs ++ [b0, b1]) rb_cur
                  (by omega) (by rw [List.length_append, hpref]; simp; omega) hfst_next hinv_next
                  (by rw [hrb_cur]) (by rw [hrb_cur]) (by rw [hrb_cur]; exact ha9) (by rw [hrb_cur])
                  (by rw [hrb_cur]; exact ha20) (by rw [hrb_cur]; rfl) (by rw [hrb_cur]) (by rw [hrb_cur])
                  (by rw [hrb_cur]) (by rw [hrb_cur]) (by rw [hrb_cur]) (by rw [hrb_cur])
                  (by rw [hrb_cur]; exact hv9) (by rw [hrb_cur]; exact hv10) (by rw [hrb_cur]; exact hd11))
        · simp at hbr_214; exact False.elim (ne32_odd hi_lt16 hbr_214)
  · exfalso
    have h0 : rb.x21.getLsbD 0 = false := by
      have := congrArg (fun w => w.getLsbD 0) hx21; simpa [BitVec.truncate_eq_setWidth] using this
    rw [h0] at hbr_tbz; simp at hbr_tbz

end Loops


end LibsignalBinary.Proofs.Spqr.PolyNextChunkEval
