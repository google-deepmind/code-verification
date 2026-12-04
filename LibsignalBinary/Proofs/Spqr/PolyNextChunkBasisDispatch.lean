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
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTables5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTables30 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTables34_36 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` General-`N` Path & `0x0584` Dispatch (`PolyNextChunkBasisDispatch`)

Proves `basis_case_gen` (`0x0820 .. 0x13c8 -> 0x0ae8`) and `next_chunk_basis_dispatch` (`0x0584`)
routing `N = 0, 1, 3, 5, 30, 34, 36` and general `N ≤ 65536` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisDispatch

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_mono bupd_mono bupd_frame_r bupd_sepConj ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (GF16 PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (ptListLeBytes PolySliceOwn)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (lsl1_ofNat_eq SpqrPolyInterpCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  polyLagrangePtVal enumeratePts_length completeBasisPolys
  SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx d11To15
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (pack8h)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  basisMaxPhysCost basisMaxSlotsCost LagrangeSumGoal SlotWritebackGoal
  reaches_bupd_from_2nd reaches_pull_alloc4 X29SimdPres reaches_x29SimdPres
  basis_case_n0 basis_case_n1 basis_case_n3
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTables5 (basis_case_n5)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTables30 (basis_case_n30)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTables34_36 (basis_case_n34 basis_case_n36)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure (
  completeOnes completeOnes_length enumeratePts_map_ones OnesSimdSlots
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnes (next_chunk_build_ones)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen (
  LowerStack stackBelow_join_lower gen_basis_loop
)
open LibsignalBinary.Generated.Spqr (
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom
)

section GenDispatch
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  (m : MallocngIface onExit pl)

/-! ## 3. Full General-`N` Path (`0x0820 .. 0x13c8 -> 0x0ae8`) & Unified `0x0584` Dispatch -/

set_option maxHeartbeats 1200000 in
/-- Full general-`N` basis construction path (`0x0820 .. 0x13c8 -> 0x0ae8` `LagrangeSumGoal`). -/
theorem basis_case_gen [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ ys.length) (hn_max : ys.length ≤ 65536)
    (hn_gen : ys.length ≠ 1 ∧ ys.length ≠ 3 ∧ ys.length ≠ 5 ∧
              ys.length ≠ 30 ∧ ys.length ≠ 34 ∧ ys.length ≠ 36)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hpt_bnd : ptVecPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hx29_0 : rb0.x29 = sp' + 0x550#64)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx25 : rb.x25 = 0x7ffffffffffffffe#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (4 * ys.length))
    (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0
      (LowerStack sp' allocSN subCap ∗
       ptsToUninit (sp' + 0x28#64) 8 ∗
       OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗
       ptsToUninit (sp' + 0x1b0#64) 8 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x820)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       LowerStack sp' allocSN subCap ∗
       ptsToUninit (sp' + 0x28#64) 8 ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗
       ptsToUninit (sp' + 0x1b0#64) 8 ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physAt584 slotsAt584 ∗
       frameR) postGoal := by
  let n := ys.length
  have hpres_in : X29SimdPres rb0 rb := ⟨hx29, hv9, hv10, hd11⟩
  have hp_ones : mallocPhysCost (4 * n) ≤ physAt584 := by
    dsimp [basisMaxPhysCost, n] at hphys ⊢; omega
  have hs_ones : mallocSlotsCost (4 * n) ≤ slotsAt584 := by
    dsimp [basisMaxSlotsCost, n] at hslots ⊢; omega
  let onesFrame : SepProp :=
    LowerStack sp' allocSN subCap ∗
    ptsToUninit (sp' + 0x28#64) 8 ∗
    ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
    ptsToUninit (sp' + 0x118#64) 8 ∗
    ptsToUninit (sp' + 0x1b0#64) 8 ∗
    ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToUninit (sp' + 0x370#64) 24 ∗
    ptsToUninit (sp' + 0x4f0#64) 24 ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR
  refine reaches_perm_from_2nd
    (next_chunk_build_ones m hpl hcode hdeps sp' ptVecPtr ys physAt584 slotsAt584
      rb0 rb onesFrame postGoal hn1 hn_max hsp_align hpt_bnd hp_ones hs_ones
      hsp_c hx25 hx26 hx27 hx28 hpres_in
      (fun onesPtr rb_1258 ho_ne ho_al2 ho_bnd hsp_1 hx1_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hpres_1 => ?_))
    (by dsimp only [onesFrame]; sep_perm)
  dsimp only [onesFrame]
  have hjoin_st : (StackBelow sp' allocSN ∗ LowerStack sp' allocSN subCap) = StackBelow sp' subCap :=
    stackBelow_join_lower (by omega)
  refine reaches_perm_from_2nd ?_
    (by sep_rw [hjoin_st]; exact Entails.rfl)
  have hrb_1258 : rb_1258 = { rb_1258 with
      sp := sp', x1 := BitVec.ofNat 64 (24 * n),
      x24 := onesPtr, x25 := 0x7ffffffffffffffe#64,
      x26 := BitVec.ofNat 64 (4 * n), x27 := 24#64, x28 := ptVecPtr } := by
    cases rb_1258
    dsimp only [n] at hsp_1 hx1_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1
    subst hsp_1 hx1_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1; rfl
  rw [hrb_1258]; clear hrb_1258 hsp_1 hx1_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1
  have hpres_1' : X29SimdPres rb0 _ := hpres_1.congr; clear hpres_1
  have h24n_ne0 : BitVec.ofNat 64 (24 * n) ≠ 0#64 := by
    intro h0; have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change 24 * n = 0 at ht; omega
  sym_branch hbr_cbz1258
  · exact False.elim (h24n_ne0 (by simpa using hbr_cbz1258))
  · sym_steps to 0x1260
    have _v_sh24 := hpl.ven_next_chunk 0x1260 (by decide)
    have _v_al24 := hpl.ven_next_chunk 0x126c (by decide)
    sym_call hdeps.shim_ok
    refine reaches_x29SimdPres hpres_1' ‹CalleeSavedPreserved _ _› fun hpres_2 => ?_
    clear ‹CalleeSavedPreserved _ _›
    sym_steps
    let pAfterOnes := physAt584 - mallocPhysCost (4 * n)
    let sAfterOnes := slotsAt584 - mallocSlotsCost (4 * n)
    have hto24n : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have _hpure_al24 :
        1 ≤ (BitVec.ofNat 64 (24 * n)).toNat ∧ (BitVec.ofNat 64 (24 * n)).toNat ≤ MAX_MALLOC_REQ ∧
          (8#64 : BitVec 64).toNat ≤ 16 ∧
          (8#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (24 * n)).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 (24 * n)).toNat ≤ pAfterOnes ∧
          mallocSlotsCost (BitVec.ofNat 64 (24 * n)).toNat ≤ sAfterOnes := by
      rw [hto24n, show (8#64 : BitVec 64).toNat = 8 from rfl]
      exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by omega,
        by dsimp [pAfterOnes, basisMaxPhysCost, n] at hphys ⊢; omega,
        by dsimp [sAfterOnes, basisMaxSlotsCost, n] at hslots ⊢; omega⟩
    sym_call (hdeps.alloc_ok pAfterOnes sAfterOnes)
    refine reaches_x29SimdPres hpres_2 ‹CalleeSavedPreserved _ _› fun hpres_3 => ?_
    clear ‹CalleeSavedPreserved _ _›
    refine reaches_pull_alloc4 fun polysPtr hp_eq ⟨hp_ne, hp_al16, _, hp_bnd_raw⟩ => ?_
    rw [hp_eq] at hp_al16 hp_bnd_raw ⊢; rw [hto24n] at hp_bnd_raw ⊢; clear hp_eq
    let pAfterPolys := pAfterOnes - mallocPhysCost (24 * n)
    let sAfterPolys := sAfterOnes - mallocSlotsCost (24 * n)
    sym_steps; sym_branch hbr_cbnz1284
    · sym_steps to 0x12a4
      let loopExtra : SepProp :=
        ptsTo (sp' + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
        ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
        OnesSimdSlots sp' ∗
        ptsTo (sp' + 0x118#64) .full (leBytes64 polysPtr) ∗
        ptsToUninit (sp' + 0x360#64) 16 ∗
        ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
        m.Block onesPtr (4 * n) ∗ m.Block polysPtr (24 * n) ∗ frameR
      have hp_loop : n * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n)) ≤ pAfterPolys := by
        dsimp [pAfterPolys, pAfterOnes, basisMaxPhysCost, n] at hphys ⊢; omega
      have hs_loop : n * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n)) ≤ sAfterPolys := by
        dsimp [sAfterPolys, sAfterOnes, basisMaxSlotsCost, n] at hslots ⊢; omega
      have hslice_nil : PolySliceOwn m.Block polysPtr .full
          (((List.range n).map (fun k => polyLagrangePtVal (completeOnes 0 n) k)).take 0) = Carbon.emp := rfl
      refine reaches_perm_from_2nd
        (gen_basis_loop m hpl hcode hctx_interp hdeps hcpu sp' ptVecPtr onesPtr polysPtr n rb0 postGoal
          hn1 hn_max hsp_align hsp_bnd hsubCap hp_bnd_raw hx29_0
          n 0 pAfterPolys sAfterPolys loopExtra _
          hn1 (Nat.zero_add n) hp_loop hs_loop
          rfl rfl (by simp) rfl rfl rfl rfl rfl rfl hpres_3.congr
          (fun rb_done hsp_d hx22_d hx24_d hx25_d hx26_d hx27_d hx28_d hpres_d => ?_))
        (by rw [hslice_nil]; simp only [Nat.mul_zero, BitVec.add_zero, emp_sepConj]; dsimp only [loopExtra]; sep_perm)
      dsimp only [loopExtra]
      have hrb_done : rb_done = { rb_done with
          sp := sp', x22 := BitVec.ofNat 64 n, x24 := onesPtr,
          x25 := 0x7ffffffffffffffe#64, x26 := BitVec.ofNat 64 (4 * n),
          x27 := 24#64, x28 := ptVecPtr } := by
        cases rb_done
        dsimp only at hsp_d hx22_d hx24_d hx25_d hx26_d hx27_d hx28_d
        subst hsp_d hx22_d hx24_d hx25_d hx26_d hx27_d hx28_d; rfl
      rw [hrb_done]; clear hrb_done hsp_d hx22_d hx24_d hx25_d hx26_d hx27_d hx28_d
      have hpres_d' : X29SimdPres rb0 _ := hpres_d.congr; clear hpres_d
      let pAfterLoop := pAfterPolys - n * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n))
      let sAfterLoop := sAfterPolys - n * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n))
      have _v_dl_ones := hpl.ven_next_chunk 0x13a0 (by decide)
      sym_steps to 0x13a0
      have hones_uninit : ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n)) ⊢
          |==> ptsToUninit onesPtr (4 * n) := by
        have hlen_o : (ptListLeBytes (completeOnes 0 n)).length = 4 * n := by
          rw [Defs.ptListLeBytes_length, completeOnes_length]; omega
        conv_rhs => rw [← hlen_o]
        exact ptsTo_uninit_of_full onesPtr _
      let rest_dl_ones : SepProp :=
        StackBelow sp' subCap ∗
        ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
        ptsToUninit (sp' + 0x1b0#64) 8 ∗
        ptsToUninit (sp' + 0x370#64) 24 ∗
        ptsToUninit (sp' + 0x4f0#64) 24 ∗
        PolySliceOwn m.Block polysPtr .full ((List.range n).map (fun k => polyLagrangePtVal (completeOnes 0 n) k)) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
        m.Heap pAfterLoop sAfterLoop ∗
        ptsTo (sp' + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
        ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
        OnesSimdSlots sp' ∗
        ptsTo (sp' + 0x118#64) .full (leBytes64 polysPtr) ∗
        ptsToUninit (sp' + 0x360#64) 16 ∗
        ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
        m.Block onesPtr (4 * n) ∗ m.Block polysPtr (24 * n) ∗ frameR
      refine reaches_bupd_from_2nd ?_
        (Entails.trans (by dsimp only [rest_dl_ones]; sep_perm : _ ⊢
          ptsTo onesPtr .full (ptListLeBytes (completeOnes 0 n)) ∗ rest_dl_ones)
          (Entails.trans (sepConj_mono hones_uninit Entails.rfl)
            (Entails.trans (bupd_frame_r _ _) (bupd_mono Entails.rfl))))
      dsimp only [rest_dl_ones]
      sym_call (hdeps.dealloc_ok onesPtr (4 * n) pAfterLoop sAfterLoop)
      refine reaches_x29SimdPres hpres_d' ‹CalleeSavedPreserved _ _› fun hpres_f1 => ?_
      clear ‹CalleeSavedPreserved _ _›
      have hheap_ref2 : m.Heap (pAfterLoop + freePhysRefund (4 * n)) sAfterLoop ⊢
          m.Heap pAfterLoop sAfterLoop := m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
      refine reaches_perm_from_2nd ?_ (by sep_rw [hheap_ref2]; exact Entails.rfl)
      have hlsl_out : (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) :=
        lsl1_ofNat_eq (by omega)
      have _v_sh_out := hpl.ven_next_chunk 0x13b4 (by decide)
      have _v_al_out := hpl.ven_next_chunk 0x13c0 (by decide)
      sym_steps to 0x13b4
      simp only [hlsl_out]
      sym_call hdeps.shim_ok
      refine reaches_x29SimdPres hpres_f1 ‹CalleeSavedPreserved _ _› fun hpres_f2 => ?_
      clear ‹CalleeSavedPreserved _ _›
      sym_steps
      have hto2n : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have _hpure_out :
          1 ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧ (BitVec.ofNat 64 (2 * n)).toNat ≤ MAX_MALLOC_REQ ∧
            (2#64 : BitVec 64).toNat ≤ 16 ∧
            (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 (2 * n)).toNat ≤ pAfterLoop ∧
            mallocSlotsCost (BitVec.ofNat 64 (2 * n)).toNat ≤ sAfterLoop := by
        rw [hto2n, show (2#64 : BitVec 64).toNat = 2 from rfl]
        exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by omega,
          by dsimp [pAfterLoop, pAfterPolys, pAfterOnes, basisMaxPhysCost, n] at hphys ⊢; omega,
          by dsimp [sAfterLoop, sAfterPolys, sAfterOnes, basisMaxSlotsCost, n] at hslots ⊢; omega⟩
      sym_call (hdeps.alloc_ok pAfterLoop sAfterLoop)
      refine reaches_x29SimdPres hpres_f2 ‹CalleeSavedPreserved _ _› fun hpres_f3 => ?_
      clear ‹CalleeSavedPreserved _ _›
      refine reaches_pull_alloc4 fun outBufPtr hout_eq ⟨hout_ne, hout_al16, _, hout_bnd_raw⟩ => ?_
      rw [hout_eq] at hout_al16 hout_bnd_raw ⊢; rw [hto2n] at hout_bnd_raw ⊢; clear hout_eq
      sym_branch hbr_cbnz13c4
      · have hbasis_gen : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) =
            (List.range n).map (fun k => polyLagrangePtVal (completeOnes 0 n) k) := by
          rcases hn_gen with ⟨hne1, hne3, hne5, hne30, hne34, hne36⟩
          have hne0 : n ≠ 0 := by omega
          unfold completeBasisPolys
          rw [enumeratePts_length, enumeratePts_map_ones]
          simp [n] at hne0 hne1 hne3 hne5 hne30 hne34 hne36 ⊢
          simp [hne0, hne1, hne3, hne5, hne30, hne34, hne36]
        have hreclaim_end :
            (ptsTo (sp' + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
             ptsTo (sp' + 0x118#64) .full (leBytes64 polysPtr)) ⊢
            |==> (ptsToUninit (sp' + 0x28#64) 8 ∗ ptsToUninit (sp' + 0x118#64) 8) :=
          Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))
            (bupd_sepConj _ _)
        have hp_final : pAfterLoop - mallocPhysCost (2 * n) = physAt584 - basisMaxPhysCost ys.length := by
          dsimp [pAfterLoop, pAfterPolys, pAfterOnes, basisMaxPhysCost, n]; omega
        have hs_final : sAfterLoop - mallocSlotsCost (2 * n) = slotsAt584 - basisMaxSlotsCost ys.length := by
          dsimp [sAfterLoop, sAfterPolys, sAfterOnes, basisMaxSlotsCost, n]; omega
        let rest_end : SepProp :=
          StackBelow sp' allocSN ∗ LowerStack sp' allocSN subCap ∗
          ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
          ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
          OnesSimdSlots sp' ∗
          ptsToUninit (sp' + 0x1b0#64) 8 ∗
          ptsToUninit (sp' + 0x360#64) 16 ∗
          ptsToUninit (sp' + 0x370#64) 24 ∗
          ptsToUninit (sp' + 0x4f0#64) 24 ∗
          ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
          PolySliceOwn m.Block polysPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) ∗
          m.Block polysPtr (24 * ys.length) ∗
          ptsToUninit outBufPtr (2 * ys.length) ∗ m.Block outBufPtr (2 * ys.length) ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
          m.Heap (physAt584 - basisMaxPhysCost ys.length) (slotsAt584 - basisMaxSlotsCost ys.length) ∗
          frameR
        refine reaches_bupd_from_2nd
          (hk_sum polysPtr outBufPtr _ hn1 hp_ne (by omega) hp_bnd_raw
            hout_ne (by omega) hout_bnd_raw
            rfl hpres_f3.x29 rfl rfl rfl rfl rfl rfl hpres_f3.d9 hpres_f3.d10 hpres_f3.d11)
          (Entails.trans (by rw [← hjoin_st, ← hbasis_gen, hp_final, hs_final]
                             dsimp only [rest_end, n]; sep_perm : _ ⊢
            (ptsTo (sp' + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
             ptsTo (sp' + 0x118#64) .full (leBytes64 polysPtr)) ∗ rest_end)
            (Entails.trans (sepConj_mono hreclaim_end Entails.rfl)
              (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [rest_end]; sep_perm)))))
      · exfalso; simp [hout_ne] at hbr_cbnz13c4
    · exfalso; simp [hp_ne] at hbr_cbnz1284

set_option maxHeartbeats 400000 in
/-- Unified `0x0584` basis dispatcher routing `n = 0` (`SlotWritebackGoal`) and `1 ≤ n ≤ 65536` (`LagrangeSumGoal`). -/
theorem next_chunk_basis_dispatch [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn_max : ys.length ≤ 65536)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hpt_bnd : ptVecPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hx29_0 : rb0.x29 = sp' + 0x550#64)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx14 : rb.x14 = BitVec.ofNat 64 j)
    (hx24 : rb.x24 = BitVec.ofNat 64 ys.length)
    (hx25 : rb.x25 = 0x7ffffffffffffffe#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 (4 * ys.length))
    (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv4 : rb.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_wb : SlotWritebackGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0
      (LowerStack sp' allocSN subCap ∗
       ptsToUninit (sp' + 0x28#64) 8 ∗
       OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗
       ptsToUninit (sp' + 0x1b0#64) 8 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       frameR) postGoal)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0
      (LowerStack sp' allocSN subCap ∗
       ptsToUninit (sp' + 0x28#64) 8 ∗
       OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗
       ptsToUninit (sp' + 0x1b0#64) 8 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x584)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       LowerStack sp' allocSN subCap ∗
       ptsToUninit (sp' + 0x28#64) 8 ∗
       ptsToUninit (sp' + 0x48#64) 8 ∗
       ptsToUninit (sp' + 0xc0#64) 8 ∗
       OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗
       ptsToUninit (sp' + 0x1b0#64) 8 ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physAt584 slotsAt584 ∗
       frameR) postGoal := by
  let n := ys.length
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hro191 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_191Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hro192 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_192Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hro193 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_193Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hro194 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_194Atom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hrb : rb = { rb with
      sp := sp', x14 := BitVec.ofNat 64 j, x24 := BitVec.ofNat 64 n,
      x25 := 0x7ffffffffffffffe#64, x26 := BitVec.ofNat 64 (4 * n),
      x27 := 24#64, x28 := ptVecPtr,
      simd := { rb.simd with v4 := pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 } } := by
    cases rb; rename_i simd; cases simd
    dsimp only [n] at hsp_c hx14 hx24 hx25 hx26 hx27 hx28 hv4
    subst hsp_c hx14 hx24 hx25 hx26 hx27 hx28 hv4; rfl
  rw [hrb]; clear hrb hsp_c hx14 hx24 hx25 hx26 hx27 hx28 hv4
  have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
  have hbv_eq {k : Nat} (hk : k ≤ 65536 := by decide) :
      (BitVec.ofNat 64 n = BitVec.ofNat 64 k) ↔ n = k := by
    constructor
    · intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    · rintro rfl; rfl
  have htoInt_n : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split_ifs with hlt
    · rfl
    · exact absurd (by omega) hlt
  let dispFrame : SepProp :=
    LowerStack sp' allocSN subCap ∗
    ptsToUninit (sp' + 0x28#64) 8 ∗
    OnesSimdSlots sp' ∗
    ptsToUninit (sp' + 0x118#64) 8 ∗
    ptsToUninit (sp' + 0x1b0#64) 8 ∗
    ptsToUninit (sp' + 0x4f0#64) 24 ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR
  sym_steps
  sym_branch hbr_le4
  · -- Branch `b.le 0x66c` (`n ≤ 4` signed)
    sym_branch hbr_cbz0
    · have hn0 : ys.length = 0 := (hbv_eq (k := 0)).mp (by simpa using hbr_cbz0)
      refine reaches_perm_from_2nd
        (basis_case_n0 m hcode sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 _ dispFrame postGoal
          hn0 hsp_align rfl hx29 rfl rfl rfl rfl hv9 hv10 hd11 hk_wb)
        (by simp only [hu64]; dsimp only [dispFrame, n]; sep_perm)
    · have hn_ne0 : n ≠ 0 := fun h => by simp [h] at hbr_cbz0
      sym_steps
      sym_branch hbr_eq1
      · have hn1 : ys.length = 1 := (hbv_eq (k := 1)).mp (by simpa using hbr_eq1)
        refine reaches_perm_from_2nd
          (basis_case_n1 m hpl hcode hdeps sp' ptVecPtr ys j physAt584 slotsAt584 rb0 _ dispFrame postGoal
            hn1 hsp_align hphys hslots rfl hx29 rfl rfl rfl hv9 hv10 hd11 hk_sum)
          (by simp only [hu64]; dsimp only [dispFrame, n]; sep_perm)
      · have hn_ne1 : n ≠ 1 := fun h => by simp [h] at hbr_eq1
        sym_steps
        sym_branch hbr_ne3
        · have hn_ne3 : n ≠ 3 := by
            intro h3; rw [h3] at hbr_ne3; simp at hbr_ne3
          have hle4 : n ≤ 4 := by
            have hslt : BitVec.sle (BitVec.ofNat 64 n) 4#64 = true := by simpa using hbr_le4
            rw [BitVec.sle_eq_decide, decide_eq_true_eq, htoInt_n] at hslt
            change (n : Int) ≤ 4 at hslt; omega
          refine reaches_perm_from_2nd
            (basis_case_gen m hpl hcode hctx_interp hdeps hcpu sp' ptVecPtr ys j physAt584 slotsAt584
              rb0 _ frameR postGoal (by omega) hn_max
              ⟨hn_ne1, hn_ne3, by omega, by omega, by omega, by omega⟩
              hsp_align hsp_bnd hsubCap hpt_bnd hphys hslots hx29_0
              rfl hx29 rfl rfl rfl rfl hv9 hv10 hd11 hk_sum)
            (by simp only [hu64]; dsimp only [n]; sep_perm)
        · have hn3 : ys.length = 3 := by simpa [bne_iff_ne, hbv_eq] using hbr_ne3
          refine reaches_perm_from_2nd
            (basis_case_n3 m hpl hcode hdeps sp' ptVecPtr ys j physAt584 slotsAt584 rb0 _ dispFrame postGoal
              hn3 hsp_align hphys hslots rfl hx29 rfl rfl rfl hv9 hv10 hd11 hk_sum)
            (by simp only [hu64]; dsimp only [dispFrame, n]; sep_perm)
  · -- Not `n ≤ 4`, so `5 ≤ n`
    have hge5 : 5 ≤ n := by
      have hslt : BitVec.sle (BitVec.ofNat 64 n) 4#64 = false := by simpa using hbr_le4
      rw [BitVec.sle_eq_decide, decide_eq_false_iff_not, htoInt_n] at hslt
      change ¬((n : Int) ≤ 4) at hslt; omega
    sym_steps
    sym_branch hbr_gt33
    · -- `n > 33` (`34 ≤ n`)
      have hge34 : 34 ≤ n := by
        have hsgt : BitVec.slt 33#64 (BitVec.ofNat 64 n) = true := by simpa using hbr_gt33
        rw [BitVec.slt_eq_decide, decide_eq_true_eq, htoInt_n] at hsgt
        change (33 : Int) < (n : Int) at hsgt; omega
      sym_steps
      sym_branch hbr_eq34
      · have hn34 : ys.length = 34 := (hbv_eq (k := 34)).mp (by simpa using hbr_eq34)
        refine reaches_perm_from_2nd
          (basis_case_n34 m hpl hcode hro193 hdeps sp' ptVecPtr ys j physAt584 slotsAt584 rb0 _ dispFrame postGoal
            hn34 hsp_align hphys hslots rfl hx29 rfl rfl rfl hv9 hv10 hd11 hk_sum)
          (by simp only [hu64]; dsimp only [dispFrame, n]; sep_perm)
      · have hn_ne34 : n ≠ 34 := fun h => by simp [h] at hbr_eq34
        sym_steps
        sym_branch hbr_ne36
        · have hn_ne36 : n ≠ 36 := by intro h36; rw [h36] at hbr_ne36; simp at hbr_ne36
          refine reaches_perm_from_2nd
            (basis_case_gen m hpl hcode hctx_interp hdeps hcpu sp' ptVecPtr ys j physAt584 slotsAt584
              rb0 _ frameR postGoal (by omega) hn_max
              ⟨by omega, by omega, by omega, by omega, hn_ne34, hn_ne36⟩
              hsp_align hsp_bnd hsubCap hpt_bnd hphys hslots hx29_0
              rfl hx29 rfl rfl rfl rfl hv9 hv10 hd11 hk_sum)
            (by simp only [hu64]; dsimp only [n]; sep_perm)
        · have hn36 : ys.length = 36 := by simpa [bne_iff_ne, hbv_eq] using hbr_ne36
          refine reaches_perm_from_2nd
            (basis_case_n36 m hpl hcode hro194 hdeps sp' ptVecPtr ys j physAt584 slotsAt584 rb0 _ dispFrame postGoal
              hn36 hsp_align hphys hslots rfl hx29 rfl rfl rfl hv9 hv10 hd11 hk_sum)
            (by simp only [hu64]; dsimp only [dispFrame, n]; sep_perm)
    · -- `5 ≤ n ≤ 33`
      have hle33 : n ≤ 33 := by
        have hsgt : BitVec.slt 33#64 (BitVec.ofNat 64 n) = false := by simpa using hbr_gt33
        rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, htoInt_n] at hsgt
        change ¬((33 : Int) < (n : Int)) at hsgt; omega
      sym_steps
      sym_branch hbr_eq5
      · have hn5 : ys.length = 5 := (hbv_eq (k := 5)).mp (by simpa using hbr_eq5)
        refine reaches_perm_from_2nd
          (basis_case_n5 m hpl hcode hro191 hdeps sp' ptVecPtr ys j physAt584 slotsAt584 rb0 _ dispFrame postGoal
            hn5 hsp_align hphys hslots rfl hx29 rfl rfl rfl hv9 hv10 hd11 hk_sum)
          (by simp only [hu64]; dsimp only [dispFrame, n]; sep_perm)
      · have hn_ne5 : n ≠ 5 := fun h => by simp [h] at hbr_eq5
        sym_steps
        sym_branch hbr_ne30
        · have hn_ne30 : n ≠ 30 := by intro h30; rw [h30] at hbr_ne30; simp at hbr_ne30
          refine reaches_perm_from_2nd
            (basis_case_gen m hpl hcode hctx_interp hdeps hcpu sp' ptVecPtr ys j physAt584 slotsAt584
              rb0 _ frameR postGoal (by omega) hn_max
              ⟨by omega, by omega, hn_ne5, hn_ne30, by omega, by omega⟩
              hsp_align hsp_bnd hsubCap hpt_bnd hphys hslots hx29_0
              rfl hx29 rfl rfl rfl rfl hv9 hv10 hd11 hk_sum)
            (by simp only [hu64]; dsimp only [n]; sep_perm)
        · have hn30 : ys.length = 30 := by simpa [bne_iff_ne, hbv_eq] using hbr_ne30
          refine reaches_perm_from_2nd
            (basis_case_n30 m hpl hcode hro192 hdeps sp' ptVecPtr ys j physAt584 slotsAt584 rb0 _ dispFrame postGoal
              hn30 hsp_align hphys hslots rfl hx29 rfl rfl rfl hv9 hv10 hd11 hk_sum)
            (by simp only [hu64]; dsimp only [dispFrame, n]; sep_perm)


end GenDispatch

end LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisDispatch
