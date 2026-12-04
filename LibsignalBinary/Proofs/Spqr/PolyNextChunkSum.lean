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
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops
import LibsignalBinary.Proofs.Spqr.PolyNextChunkMult
import LibsignalBinary.Proofs.Spqr.PolyNextChunkAddAssign

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` `lagrangeSum` & Slot Writeback (`PolyNextChunkSum`)

Proves `next_chunk_lagrange_sum` (`0x0ae8 .. 0x0fec`, establishing `LagrangeSumGoal` from
`SlotWritebackGoal` via `next_chunk_parallel_mult`, `next_chunk_add_assign`, and
`next_chunk_drop_basis_and_stage`) and `next_chunk_slot_writeback` (`0x0fec .. 0x105c`,
establishing `SlotWritebackGoal`) inside `<PolyEncoder as Encoder>::next_chunk` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkSum

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsToUninit_zero ptsToUninit_add ptsTo_uninit_of_full
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left bupd_mono bupd_sepConj bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund
)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly PolyEncoder parallelMult)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
  SpqrFlatVecOwn PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom SpqrPolyExtDeps gf16ListLeBytes_nil ptListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (cap_ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  SpqrPolyInterpCodeCtx lsl1_ofNat_eq lsl2_ofNat_eq ptsTo_ptListLeBytes_focus
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  SpqrPolyNextChunkPlacement
  completeBasisPolys fromCompletePointsVal fromCompletePointsVal_length
  enumeratePts_length completeBasisPolys_lengths
  addAssignCoeffs_length_eq parallelMult_length
  d11To15
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  DummyPoly1Own OptPtVecBlock
  bv_add_ofNat_add polySliceOwn_focus ptsTo_u64_pair pack8h
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure (OnesSimdSlots)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  basisMaxPhysCost basisMaxSlotsCost lagrangeSumPhysCost lagrangeSumSlotsCost
  StagedPolyAt360 polyOwn_of_exact LagrangeSumGoal SlotWritebackGoal
  reaches_bupd_from_2nd reaches_pull_alloc4 X29SimdPres reaches_x29SimdPres
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen (LowerStack stackBelow_join_lower)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkMult (next_chunk_parallel_mult trunc16_zext16)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkAddAssign (
  OutAccOwn outAccOwn_nil outAccOwn_of_nonempty pack8h_8_eq
  next_chunk_add_assign next_chunk_drop_basis_and_stage
)

attribute [local simp] freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

/-! ## 1. Pure `lagrangeSum` Fold & Memory Helpers -/

private def lagrangeStep (out : Poly) (pair : Pt × Poly) : Poly :=
  out.addAssign (pair.2.multAssign pair.1.y)

private theorem zip_drop_eq : ∀ (xs : List Pt) (ys : List Poly) (k : Nat),
    (xs.zip ys).drop k = (xs.drop k).zip (ys.drop k)
  | _, _, 0 => rfl
  | [], _, _ + 1 => by simp
  | _ :: _, [], _ + 1 => by simp
  | _ :: xs, _ :: ys, k + 1 => zip_drop_eq xs ys k

private theorem lagrange_fold_step {pts : List Pt} {polys : List Poly} {k : Nat}
    (hk_pts : k < pts.length) (hk_polys : k < polys.length) (acc : Poly) :
    ((pts.zip polys).drop k).foldl lagrangeStep acc =
      ((pts.zip polys).drop (k + 1)).foldl lagrangeStep
        (acc.addAssign (polys[k].multAssign pts[k].y)) := by
  rw [zip_drop_eq pts polys k, zip_drop_eq pts polys (k + 1),
      List.drop_eq_getElem_cons hk_pts, List.drop_eq_getElem_cons hk_polys,
      List.zip_cons_cons, List.foldl_cons]
  rfl

theorem ptsTo_u128_pair64 (addr : BitVec 64) (lo hi : BitVec 64) :
    ptsTo addr .full (leBytes128 (hi ++ lo)) =
      (ptsToU64 addr .full lo ∗ ptsToU64 (addr + 8#64) .full hi) := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬(64 + i < 64) by omega]
  rw [show leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi by unfold leBytes128; rw [hlo, hhi],
      ptsTo_u64_pair]

theorem polyOwn_of_staged (block : BitVec 64 → Nat → SepProp) (slotPtr ptr : BitVec 64)
    (p : Poly) (cap : Nat) (hlen : p.coefficients.length = cap) (hmax : cap ≤ 65536)
    (hslot : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : ptr ≠ 0#64) (hal2 : ptr.toNat % 2 = 0) (hbnd : ptr.toNat + cap * 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (slotPtr + 8#64) .full ptr ∗
     ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
     (if cap = 0 then emp
      else ptsTo ptr .full (gf16ListLeBytes p.coefficients) ∗ block ptr (cap * 2))) ⊢
      PolyOwn block slotPtr .full p := by
  rcases Nat.eq_zero_or_pos cap with rfl | hpos
  · unfold PolyOwn SpqrFlatVecOwn
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    have hnil : p.coefficients = [] := List.eq_nil_of_length_eq_zero hlen
    dsimp only
    rw [hnil, gf16ListLeBytes_nil]
    simp only [List.length_nil, Nat.zero_div, ↓reduceIte, sepConj_emp]
    exact pure_sepConj_intro_left ⟨hslot, True.intro, Nat.le_refl 0, by decide, by decide, hne, hal2, hbnd⟩
      Entails.rfl
  · simp only [show cap ≠ 0 by omega, ↓reduceIte]
    rw [Nat.mul_comm cap 2]
    exact polyOwn_of_exact block slotPtr ptr p cap hlen hpos hmax hslot hne hal2 (by omega)

theorem reaches_drop_memcpy_ret {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (by sep_cancel))))))
    hk

/-! ## 2. `lagrangeSum` Outer Loop & `LagrangeSumGoal` (`0x0ae8 .. 0x0fec`) -/

section SumAndWriteback
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

set_option maxHeartbeats 1200000 in
/-- Outer `lagrangeSum` loop (`0x0b30 .. 0x0f80`) over `rem` remaining `(pt, basisPoly)` pairs. -/
private theorem lagrange_sum_loop [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' ptVecPtr polysPtr outBufPtr : BitVec 64)
    (dq90 : Dfrac) (bs90 : List (BitVec 8))
    (ptVec : List Pt) (basisPolys : List Poly) (n : Nat)
    (rb0 : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ n) (hn_max : n ≤ 65536)
    (hpt_len : ptVec.length = n) (hbasis_len : basisPolys.length = n)
    (hbasis_coeffs : ∀ p ∈ basisPolys, p.coefficients.length = n)
    (hbs90 : bs90.length = 48)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hpt_bnd : ptVecPtr.toNat + 4 * n ≤ 2 ^ 64)
    (hout_bnd : outBufPtr.toNat + 2 * n ≤ 2 ^ 64)
    (hx29_0 : rb0.x29 = sp' + 0x550#64) :
    ∀ (rem k physCur slotsCur : Nat) (acc : Poly) (loopFrame : SepProp) (rb : MachineRegs),
      1 ≤ rem → k + rem = n →
      (acc.coefficients = [] ∨ acc.coefficients.length = n) →
      rem * mallocPhysCost (2 * n) ≤ physCur →
      rem * mallocSlotsCost (2 * n) ≤ slotsCur →
      rb.sp = sp' → rb.x21 = polysPtr → rb.x24 = BitVec.ofNat 64 n →
      rb.x25 = BitVec.ofNat 64 k → rb.x27 = 24#64 → rb.x28 = ptVecPtr →
      X29SimdPres rb0 rb →
      (∀ rb_done : MachineRegs,
        rb_done.sp = sp' → rb_done.x21 = polysPtr → rb_done.x24 = BitVec.ofNat 64 n →
        rb_done.x27 = 24#64 → rb_done.x28 = ptVecPtr →
        rb_done.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
        X29SimdPres rb0 rb_done →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xf80)
          (ctx ∗ regsOwn rb_done ∗ StackBelow sp' subCap ∗
           ptsToUninit (sp' + 0x0c#64) 4 ∗
           ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
           ptsTo (sp' + 0x90#64) dq90 bs90 ∗
           ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (sp' + 0x118#64) .full polysPtr ∗
           ptsToUninit (sp' + 0x150#64) 112 ∗
           ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
           ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n) ∗
           ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
           ptsToUninit (sp' + 0x538#64) 8 ∗
           ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
           PolySliceOwn m.Block polysPtr .full basisPolys ∗
           ptsTo outBufPtr .full (gf16ListLeBytes
             (((ptVec.zip basisPolys).drop k).foldl lagrangeStep acc).coefficients) ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
           m.Heap (physCur - rem * mallocPhysCost (2 * n))
                  (slotsCur - rem * mallocSlotsCost (2 * n)) ∗
           loopFrame) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xb30)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗
         ptsToUninit (sp' + 0x0c#64) 4 ∗
         ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
         ptsTo (sp' + 0x90#64) dq90 bs90 ∗
         ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (sp' + 0x118#64) .full polysPtr ∗
         ptsToUninit (sp' + 0x150#64) 112 ∗
         ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
         ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 acc.coefficients.length) ∗
         ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
         ptsToUninit (sp' + 0x538#64) 8 ∗
         ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
         PolySliceOwn m.Block polysPtr .full basisPolys ∗
         OutAccOwn outBufPtr n acc.coefficients ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap physCur slotsCur ∗
         loopFrame) postGoal := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro k physCur slotsCur acc loopFrame rb _ hsum hacc hphys hslots
      hsp hx21 hx24 hx25 hx27 hx28 hpres hk
    have hk_lt : k < n := by omega
    have hk_pt : k < ptVec.length := by rw [hpt_len]; exact hk_lt
    have hk_bs : k < basisPolys.length := by rw [hbasis_len]; exact hk_lt
    have hbk_len : basisPolys[k].coefficients.length = n :=
      hbasis_coeffs basisPolys[k] (List.getElem_mem hk_bs)
    have _v_b18 := hpl.ven_next_chunk 0xb18 (by decide)
    have _v_b44 := hpl.ven_next_chunk 0xb44 (by decide)
    have _v_b50 := hpl.ven_next_chunk 0xb50 (by decide)
    have _v_b6c := hpl.ven_next_chunk 0xb6c (by decide)
    have hx29_rb : rb.x29 = sp' + 0x550#64 := hpres.x29.trans hx29_0
    have hrb : rb = { rb with
          sp := sp', x21 := polysPtr, x24 := BitVec.ofNat 64 n,
          x25 := BitVec.ofNat 64 k, x27 := 24#64, x28 := ptVecPtr,
          x29 := sp' + 0x550#64 } := by
      cases rb; dsimp only at hsp hx21 hx24 hx25 hx27 hx28 hx29_rb
      subst hsp hx21 hx24 hx25 hx27 hx28 hx29_rb; rfl
    rw [hrb] at hpres ⊢; clear hrb
    let bSlotPtr := polysPtr + BitVec.ofNat 64 (24 * k)
    rw [polySliceOwn_focus m.Block polysPtr .full basisPolys hk_bs]
    unfold PolyOwn SpqrFlatVecOwn
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply Reaches.exists_left; intro bCap
    apply Reaches.exists_left; intro bPtr
    rw [gf16ListLeBytes_length, hbk_len, show n * 2 / 2 = n by omega]
    refine Reaches.mono_pre
      (by sep_cancel; exact Entails.rfl :
        _ ⊢ ⌜bSlotPtr.toNat + 24 ≤ 2 ^ 64 ∧ n * 2 = n * 2 ∧ n ≤ bCap ∧ bCap < 2 ^ 63 ∧
              bCap * 2 < 2 ^ 63 ∧ bPtr ≠ 0#64 ∧ bPtr.toNat % 2 = 0 ∧
              bPtr.toNat + bCap * 2 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨hbslot24, _, hb_le_cap, hbcap63, hbcap2_63, hb_ne, hb_al2, hb_bnd⟩ => ?_
    have hbcap_nz : bCap ≠ 0 := by omega
    simp only [hbcap_nz, ↓reduceIte]
    have hmadd : polysPtr + BitVec.ofNat 64 k * 24#64 = bSlotPtr := by
      dsimp only [bSlotPtr]; rw [← BitVec.ofNat_mul, Nat.mul_comm]
    have hlsl_n : (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) := lsl1_ofNat_eq (by omega)
    have hlsl2_k : (BitVec.ofNat 64 k) <<< 2 = BitVec.ofNat 64 (4 * k) := lsl2_ofNat_eq (by omega)
    sym_steps to 0xb34; rw [hmadd]
    sym_steps to 0xb38
    sym_branch hcbz_n
    · exfalso
      have h0 := (cap_ofNat64_eq_zero_iff (by omega : n < 2 ^ 63)).mp hcbz_n
      omega
    · sym_steps to 0xb44; rw [hlsl_n]
      have _hshim_sn : allocSN ≤ subCap := by omega
      sym_call hdeps.shim_ok
      refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
      clear ‹CalleeSavedPreserved _ _›
      sym_steps to 0xb50
      have hto2n : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hp1 : mallocPhysCost (2 * n) ≤ physCur := by rw [Nat.succ_mul] at hphys; omega
      have hs1 : mallocSlotsCost (2 * n) ≤ slotsCur := by rw [Nat.succ_mul] at hslots; omega
      have _hpure_al :
          1 ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧ (BitVec.ofNat 64 (2 * n)).toNat ≤ MAX_MALLOC_REQ ∧
            (2#64 : BitVec 64).toNat ≤ 16 ∧
            (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧
            mallocPhysCost (BitVec.ofNat 64 (2 * n)).toNat ≤ physCur ∧
            mallocSlotsCost (BitVec.ofNat 64 (2 * n)).toNat ≤ slotsCur := by
        rw [hto2n, show (2#64 : BitVec 64).toNat = 2 from rfl]
        exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by omega, hp1, hs1⟩
      sym_call (hdeps.alloc_ok physCur slotsCur)
      refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
      clear ‹CalleeSavedPreserved _ _›
      refine reaches_pull_alloc4 fun clonePtr hc_eq ⟨hc_ne, hc_al16, _, hc_bnd_raw⟩ => ?_
      rw [hc_eq] at hc_al16 hc_bnd_raw ⊢; rw [hto2n] at hc_bnd_raw ⊢; clear hc_eq
      have hc_al2 : clonePtr.toNat % 2 = 0 := by omega
      sym_branch hcbz_clone
      · exact False.elim (hc_ne (beq_iff_eq.mp hcbz_clone))
      · sym_steps to 0xb68; rw [hlsl2_k]
        sym_steps to 0xb6c
        have hb_bs_len : (gf16ListLeBytes basisPolys[k].coefficients).length = 2 * n := by
          rw [gf16ListLeBytes_length, hbk_len]; omega
        have _hreq_mc : (BitVec.ofNat 64 (2 * n)).toNat =
            (gf16ListLeBytes basisPolys[k].coefficients).length := by
          rw [hb_bs_len, hto2n]
        rw [← hb_bs_len]
        sym_call (hdeps.memcpy_ok .full (gf16ListLeBytes basisPolys[k].coefficients))
        refine reaches_x29SimdPres hpres2 ‹CalleeSavedPreserved _ _› fun hpres3 => ?_
        clear ‹CalleeSavedPreserved _ _›
        refine reaches_drop_memcpy_ret ?_
        rw [hb_bs_len]
        have hrepack_basis :
            (ptsToU64 bSlotPtr .full (BitVec.ofNat 64 bCap) ∗
             ptsToU64 (bSlotPtr + 8#64) .full bPtr ∗
             ptsToU64 (bSlotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
             ptsTo bPtr .full (gf16ListLeBytes basisPolys[k].coefficients) ∗
             ptsToUninit (bPtr + BitVec.ofNat 64 (n * 2)) ((bCap - n) * 2) ∗
             m.Block bPtr (bCap * 2) ∗
             PolySliceOwn m.Block polysPtr .full (basisPolys.take k) ∗
             PolySliceOwn m.Block (polysPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basisPolys.drop (k + 1))) ⊢
            PolySliceOwn m.Block polysPtr .full basisPolys := by
          rw [polySliceOwn_focus m.Block polysPtr .full basisPolys hk_bs]
          have hp_k :
              (ptsToU64 bSlotPtr .full (BitVec.ofNat 64 bCap) ∗
               ptsToU64 (bSlotPtr + 8#64) .full bPtr ∗
               ptsToU64 (bSlotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
               ptsTo bPtr .full (gf16ListLeBytes basisPolys[k].coefficients) ∗
               ptsToUninit (bPtr + BitVec.ofNat 64 (n * 2)) ((bCap - n) * 2) ∗
               m.Block bPtr (bCap * 2)) ⊢
              PolyOwn m.Block bSlotPtr .full basisPolys[k] := by
            unfold PolyOwn SpqrFlatVecOwn
            refine Entails.trans ?_ (sepExists_intro _ bCap)
            refine Entails.trans ?_ (sepExists_intro _ bPtr)
            dsimp only
            rw [gf16ListLeBytes_length, hbk_len, show n * 2 / 2 = n by omega]
            simp only [hbcap_nz, ↓reduceIte]
            exact pure_sepConj_intro_left
              ⟨hbslot24, True.intro, hb_le_cap, hbcap63, hbcap2_63, hb_ne, hb_al2, hb_bnd⟩
              (by sep_perm)
          exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hp_k))
        sep_rw [hrepack_basis]
        have hpt_foc := ptsTo_ptListLeBytes_focus (ptsPtr := ptVecPtr) (dq := .full) hk_pt
          (by rw [hpt_len]; omega)
        rw [hpt_foc, bv_add_ofNat_add ptVecPtr (4 * k) 2]
        sym_steps to 0xb74
        let physAfterAlloc := physCur - mallocPhysCost (2 * n)
        let slotsAfterAlloc := slotsCur - mallocSlotsCost (2 * n)
        let multFrame : SepProp :=
          ptsToU64 (sp' + 0x118#64) .full polysPtr ∗
          ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
          ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 acc.coefficients.length) ∗
          ptsToU64 (sp' + 0x538#64) .full (BitVec.ofNat 64 (2 * n)) ∗
          ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
          PolySliceOwn m.Block polysPtr .full basisPolys ∗
          OutAccOwn outBufPtr n acc.coefficients ∗
          m.Block clonePtr (2 * n) ∗
          m.Heap physAfterAlloc slotsAfterAlloc ∗
          loopFrame
        have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
        refine reaches_perm_from_2nd
          (next_chunk_parallel_mult (subCap := subCap) hpl hcode hctx_interp hcpu sp' ptVecPtr clonePtr
            dq90 bs90 basisPolys[k].coefficients ptVec[k].y n rb0 _ multFrame postGoal
            hn1 hn_max hbk_len hbs90 hsp_align hsp_bnd (by omega) hc_al2 hc_bnd_raw hx29_0
            rfl rfl (trunc16_zext16 ptVec[k].y.value) rfl rfl rfl rfl hpres3.congr
            (fun rb_m hsp_m hx24_m hx25_m hx26_m hx27_m hx28_m hpres_m => ?_))
          (by simp only [hu64]; dsimp only [multFrame, physAfterAlloc, slotsAfterAlloc]
              rw [hpt_foc, bv_add_ofNat_add ptVecPtr (4 * k) 2]; sep_perm)
        dsimp only [multFrame]
        let cloneCoeffs := parallelMult ptVec[k].y basisPolys[k].coefficients
        have hclone_len : cloneCoeffs.length = n := by
          dsimp only [cloneCoeffs]; rw [parallelMult_length, hbk_len]
        let addFrame : SepProp :=
          StackBelow sp' subCap ∗
          ptsToUninit (sp' + 0x0c#64) 4 ∗
          ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
          ptsTo (sp' + 0x90#64) dq90 bs90 ∗
          ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (sp' + 0x118#64) .full polysPtr ∗
          ptsToUninit (sp' + 0x150#64) 112 ∗
          ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
          ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
          PolySliceOwn m.Block polysPtr .full basisPolys ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
          m.Block clonePtr (2 * n) ∗
          m.Heap physAfterAlloc slotsAfterAlloc ∗
          loopFrame
        refine reaches_perm_from_2nd
          (next_chunk_add_assign hcode sp' outBufPtr clonePtr ptVecPtr (BitVec.ofNat 64 k)
            acc.coefficients cloneCoeffs n rb0 rb_m addFrame postGoal
            hn1 hn_max hacc hclone_len hsp_align hsp_bnd hout_bnd hc_bnd_raw hx29_0
            hsp_m hx24_m hx25_m hx26_m hx27_m hx28_m hpres_m
            (fun rb_a hsp_a hx23_a hx24_a hx25_a hx26_a hx27_a hx28_a hpres_a => ?_))
          (by dsimp only [addFrame, cloneCoeffs]; sep_perm)
        -- Now at `0xb0c`: deallocate `clonePtr` (`2 * n` B) and step `k -> k + 1`
        dsimp only [addFrame]
        let acc' : Poly := acc.addAssign (basisPolys[k].multAssign ptVec[k].y)
        have hacc'_len : acc'.coefficients.length = n := by
          dsimp only [acc', Poly.addAssign, Poly.multAssign]
          rw [addAssignCoeffs_length_eq _ _
                (hacc.imp (fun h => by simp [h]) (fun h => h.trans hclone_len.symm)),
              hclone_len]
        have hclone_bs : (gf16ListLeBytes cloneCoeffs).length = 2 * n := by
          rw [gf16ListLeBytes_length, hclone_len]; omega
        have hd_b0c :
            (ptsTo clonePtr .full (gf16ListLeBytes cloneCoeffs) ∗
             ptsToU64 (sp' + 0x538#64) .full (BitVec.ofNat 64 (2 * n))) ⊢
            |==> (ptsToUninit clonePtr (2 * n) ∗ ptsToUninit (sp' + 0x538#64) 8) :=
          Entails.trans
            (sepConj_mono (hclone_bs ▸ ptsTo_uninit_of_full clonePtr _)
              (ptsTo_uninit_of_full (sp' + 0x538#64) (leBytes64 (BitVec.ofNat 64 (2 * n)))))
            (bupd_sepConj _ _)
        let keep_b0c : SepProp :=
          StackBelow sp' subCap ∗
          ptsToUninit (sp' + 0x0c#64) 4 ∗
          ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
          ptsTo (sp' + 0x90#64) dq90 bs90 ∗
          ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (sp' + 0x118#64) .full polysPtr ∗
          ptsToUninit (sp' + 0x150#64) 112 ∗
          ptsToU64 (sp' + 0x370#64) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (sp' + 0x378#64) .full outBufPtr ∗
          ptsToU64 (sp' + 0x380#64) .full (BitVec.ofNat 64 n) ∗
          ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
          ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
          PolySliceOwn m.Block polysPtr .full basisPolys ∗
          OutAccOwn outBufPtr n acc'.coefficients ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
          m.Block clonePtr (2 * n) ∗
          m.Heap physAfterAlloc slotsAfterAlloc ∗
          loopFrame
        refine reaches_bupd_from_2nd
          (Q_rest := (ptsToUninit clonePtr (2 * n) ∗ ptsToUninit (sp' + 0x538#64) 8) ∗ keep_b0c) ?_
          (Entails.trans (by dsimp only [keep_b0c, acc', Poly.addAssign, Poly.multAssign, cloneCoeffs]; sep_perm :
              _ ⊢ (ptsTo clonePtr .full (gf16ListLeBytes cloneCoeffs) ∗
                   ptsToU64 (sp' + 0x538#64) .full (BitVec.ofNat 64 (2 * n))) ∗ keep_b0c)
            (Entails.trans (sepConj_mono hd_b0c Entails.rfl) (bupd_frame_r _ _)))
        dsimp only [keep_b0c]
        have hrb_a : rb_a = { rb_a with
              sp := sp', x23 := BitVec.ofNat 64 (2 * n), x24 := BitVec.ofNat 64 n,
              x25 := BitVec.ofNat 64 k, x26 := clonePtr, x27 := 24#64, x28 := ptVecPtr } := by
          cases rb_a; dsimp only at hsp_a hx23_a hx24_a hx25_a hx26_a hx27_a hx28_a
          subst hsp_a hx23_a hx24_a hx25_a hx26_a hx27_a hx28_a; rfl
        rw [hrb_a] at hpres_a ⊢; clear hrb_a
        sym_steps to 0xb18
        have _hdealloc_sn : deallocSN ≤ subCap := by omega
        have _hto2n_d : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := hto2n
        sym_call (hdeps.dealloc_ok clonePtr (2 * n) physAfterAlloc slotsAfterAlloc)
        refine reaches_x29SimdPres hpres_a ‹CalleeSavedPreserved _ _› fun hpres_d => ?_
        clear ‹CalleeSavedPreserved _ _›
        have hheap_d := m.Heap_mono
          (phys := physAfterAlloc + freePhysRefund (2 * n)) (phys' := physAfterAlloc)
          (slots := slotsAfterAlloc) (slots' := slotsAfterAlloc)
          (Nat.le_add_right _ _) (Nat.le_refl _)
        sep_rw [hheap_d]
        have hx25_next : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) :=
          (@BitVec.ofNat_add 64 k 1).symm
        sym_steps to 0xb28; rw [hx25_next]
        sym_steps
        sym_branch hbr_done
        · -- `k + 1 = n`, so `rem' = 0`: exit to `0xf80`
          have hk1_eq : k + 1 = n := by
            have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbr_done)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
            exact ht
          have hrem0 : rem' = 0 := by omega
          subst hrem0
          have hfold_one : ((ptVec.zip basisPolys).drop k).foldl lagrangeStep acc = acc' := by
            rw [lagrange_fold_step hk_pt hk_bs acc,
                List.drop_of_length_le (by rw [List.length_zip, hpt_len, hbasis_len]; omega),
                List.foldl_nil]
          have hacc'_ne : acc'.coefficients ≠ [] := by intro hz; rw [hz] at hacc'_len; simp at hacc'_len; omega
          refine reaches_perm_from_2nd
            (hk _ rfl rfl rfl rfl rfl pack8h_8_eq hpres_d.congr) ?_
          rw [hfold_one, outAccOwn_of_nonempty outBufPtr n hacc'_ne]
          dsimp only [physAfterAlloc, slotsAfterAlloc]
          rw [Nat.one_mul, Nat.one_mul]
          sep_perm
        · -- `k + 1 < n`, so `1 ≤ rem'`: recurse!
          have hk1_ne : k + 1 ≠ n := by
            intro heq; rw [heq] at hbr_done; simp at hbr_done
          have hrem1 : 1 ≤ rem' := by omega
          have hphys' : rem' * mallocPhysCost (2 * n) ≤ physAfterAlloc := by
            dsimp only [physAfterAlloc]; rw [Nat.succ_mul] at hphys; omega
          have hslots' : rem' * mallocSlotsCost (2 * n) ≤ slotsAfterAlloc := by
            dsimp only [slotsAfterAlloc]; rw [Nat.succ_mul] at hslots; omega
          refine reaches_perm_from_2nd
            (ih (k + 1) physAfterAlloc slotsAfterAlloc acc' loopFrame _
              hrem1 (by omega) (.inr hacc'_len) hphys' hslots'
              rfl rfl rfl rfl rfl rfl hpres_d.congr
              (fun rb_o hsp_o hx21_o hx24_o hx27_o hx28_o hv4_o hpres_o => ?_)) ?_
          · refine reaches_perm_from_2nd
              (hk rb_o hsp_o hx21_o hx24_o hx27_o hx28_o hv4_o hpres_o) ?_
            rw [lagrange_fold_step hk_pt hk_bs acc]
            dsimp only [acc', physAfterAlloc, slotsAfterAlloc]
            rw [Nat.sub_sub, ← Nat.add_comm (rem' * _), ← Nat.succ_mul,
                Nat.sub_sub, ← Nat.add_comm (rem' * _), ← Nat.succ_mul]
            sep_perm
          · rw [← hacc'_len]; sep_perm

set_option maxHeartbeats 800000 in
/-- Proves `LagrangeSumGoal` (`0x0ae8 .. 0x0fec`) from `SlotWritebackGoal`. -/
theorem next_chunk_lagrange_sum [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' ptVecPtr : BitVec 64) (dq90 : Dfrac) (bs90 : List (BitVec 8))
    (ys : List GF16) (j physAt584 slotsAt584 : Nat)
    (rb0 : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn_max : ys.length ≤ 65536) (hbs90 : bs90.length = 48)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hpt_bnd : ptVecPtr.toNat + 4 * ys.length ≤ 2 ^ 64)
    (hphys : basisMaxPhysCost ys.length + lagrangeSumPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length + lagrangeSumSlotsCost ys.length ≤ slotsAt584)
    (hx29_0 : rb0.x29 = sp' + 0x550#64)
    (hk_wb : SlotWritebackGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0
      (LowerStack sp' allocSN subCap ∗
       ptsToUninit (sp' + 0x28#64) 8 ∗
       OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗
       ptsToUninit (sp' + 0x1b0#64) 8 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       (ptsToUninit (sp' + 0x0c#64) 4 ∗
        ptsToUninit (sp' + 0x80#64) 8 ∗
        ptsTo (sp' + 0x90#64) dq90 bs90 ∗
        ptsToUninit (sp' + 0x150#64) 96 ∗
        ptsToUninit (sp' + 0x1b8#64) 8 ∗
        ptsToUninit (sp' + 0x510#64) 8 ∗
        ptsToUninit (sp' + 0x538#64) 8 ∗
        frameR)) postGoal) :
    LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0
      (LowerStack sp' allocSN subCap ∗
       ptsToUninit (sp' + 0x28#64) 8 ∗
       OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗
       ptsToUninit (sp' + 0x1b0#64) 8 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       (ptsToUninit (sp' + 0x0c#64) 4 ∗
        ptsToUninit (sp' + 0x80#64) 8 ∗
        ptsTo (sp' + 0x90#64) dq90 bs90 ∗
        ptsToUninit (sp' + 0x150#64) 96 ∗
        ptsToUninit (sp' + 0x1b8#64) 8 ∗
        ptsToUninit (sp' + 0x510#64) 8 ∗
        ptsToUninit (sp' + 0x538#64) 8 ∗
        frameR)) postGoal := by
  intro polysPtr outBufPtr rb hn1 hpolys_ne hpolys_al hpolys_bnd
    hout_ne hout_al hout_bnd hsp hx29 hx0 hx20 hx21 hx24 hx27 hx28 hv9 hv10 hd11
  let n := ys.length
  let ptVec := PolyEncoder.enumeratePts 0 ys
  let basisPolys := completeBasisPolys ptVec
  have hpt_len : ptVec.length = n := enumeratePts_length 0 ys
  rcases completeBasisPolys_lengths ptVec with ⟨hbasis_len_raw, hbasis_coeffs_raw⟩
  have hbasis_len : basisPolys.length = n := hbasis_len_raw.trans hpt_len
  have hbasis_coeffs : ∀ p ∈ basisPolys, p.coefficients.length = n :=
    fun p hp => (hbasis_coeffs_raw p hp).trans hpt_len
  have hpres : X29SimdPres rb0 rb := ⟨hx29, hv9, hv10, hd11⟩
  have hrb : rb = { rb with
        sp := sp', x0 := outBufPtr, x20 := BitVec.ofNat 64 n,
        x21 := polysPtr, x24 := BitVec.ofNat 64 n, x27 := 24#64, x28 := ptVecPtr } := by
    cases rb; dsimp only [n] at hsp hx0 hx20 hx21 hx24 hx27 hx28
    subst hsp hx0 hx20 hx21 hx24 hx27 hx28; rfl
  rw [hrb] at hpres ⊢; clear hrb
  have h150_eq :
      ptsToUninit (sp' + 0x150#64) 112 =
        (ptsToUninit (sp' + 0x150#64) 96 ∗
         ptsToUninit (sp' + 0x1b0#64) 8 ∗
         ptsToUninit (sp' + 0x1b8#64) 8) := by
    rw [show (112 : Nat) = 96 + (8 + 8) from rfl,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x150 96,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x1b0 8]
  have h370_eq :
      ptsToUninit (sp' + 0x370#64) 24 =
        (ptsToUninit (sp' + 0x370#64) 8 ∗
         ptsToUninit (sp' + 0x378#64) 8 ∗
         ptsToUninit (sp' + 0x380#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x370 8,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x378 8]
  have h4f0_eq :
      ptsToUninit (sp' + 0x4f0#64) 24 =
        (ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x4f8#64) 16) := by
    rw [show (24 : Nat) = 8 + 16 from rfl,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x4f0 8]
  have hstk_alloc := stackBelow_join_lower (sp' := sp') (need := allocSN) (cap := subCap) (by omega)
  have hstk_dealloc := stackBelow_join_lower (sp' := sp') (need := deallocSN) (cap := subCap) (by omega)
  rw [h370_eq, h4f0_eq]
  let pre_ae8 : SepProp :=
    ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
    ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
    OnesSimdSlots sp' ∗
    ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToUninit (sp' + 0x4f0#64) 8 ∗
    ptsToUninit (sp' + 0x4f8#64) 16 ∗
    ptsToUninit (sp' + 0x0c#64) 4 ∗
    ptsTo (sp' + 0x90#64) dq90 bs90 ∗
    ptsToUninit (sp' + 0x150#64) 96 ∗
    ptsToUninit (sp' + 0x1b0#64) 8 ∗
    ptsToUninit (sp' + 0x1b8#64) 8 ∗
    ptsToUninit (sp' + 0x510#64) 8 ∗
    ptsToUninit (sp' + 0x538#64) 8 ∗
    ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
    PolySliceOwn m.Block polysPtr .full basisPolys ∗
    m.Block polysPtr (24 * n) ∗
    ptsToUninit outBufPtr (2 * n) ∗
    m.Block outBufPtr (2 * n) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    m.Heap (physAt584 - basisMaxPhysCost n) (slotsAt584 - basisMaxSlotsCost n) ∗
    frameR
  refine reaches_perm_from_2nd ?_
    (by dsimp only [pre_ae8, ptVec, basisPolys, n]; rw [← hstk_alloc]; sep_perm :
      _ ⊢ StackBelow sp' subCap ∗
          ptsToUninit (sp' + 0x28#64) 8 ∗
          ptsToUninit (sp' + 0x80#64) 8 ∗
          ptsToUninit (sp' + 0x118#64) 8 ∗
          ptsToUninit (sp' + 0x370#64) 8 ∗
          ptsToUninit (sp' + 0x378#64) 8 ∗
          ptsToUninit (sp' + 0x380#64) 8 ∗ pre_ae8)
  dsimp only [pre_ae8]
  sym_steps to 0xb30
  let loopFrame : SepProp :=
    ptsToU64 (sp' + 0x28#64) .full (BitVec.ofNat 64 n) ∗
    ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
    OnesSimdSlots sp' ∗
    ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToUninit (sp' + 0x4f8#64) 16 ∗
    m.Block polysPtr (24 * n) ∗
    m.Block outBufPtr (2 * n) ∗
    frameR
  have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
  refine reaches_perm_from_2nd
    (lagrange_sum_loop hpl hcode hctx_interp hdeps hcpu sp' ptVecPtr polysPtr outBufPtr
      dq90 bs90 ptVec basisPolys n rb0 postGoal
      hn1 hn_max hpt_len hbasis_len hbasis_coeffs hbs90 hsp_align hsp_bnd hsubCap
      hpt_bnd hout_bnd hx29_0
      n 0 (physAt584 - basisMaxPhysCost n) (slotsAt584 - basisMaxSlotsCost n)
      (Poly.zero n) loopFrame _
      hn1 (Nat.zero_add n) (.inl rfl)
      (by dsimp [lagrangeSumPhysCost, n] at hphys ⊢; omega)
      (by dsimp [lagrangeSumSlotsCost, n] at hslots ⊢; omega)
      rfl rfl rfl rfl rfl rfl hpres.congr
      (fun rb_l hsp_l hx21_l hx24_l hx27_l hx28_l hv4_l hpres_l => ?_))
    (by simp only [hu64]; rw [h150_eq]; dsimp only [loopFrame, Poly.zero, List.length_nil]
        rw [outAccOwn_nil]; sep_perm)
  -- At `0xf80`: `((ptVec.zip basisPolys).drop 0).foldl lagrangeStep (Poly.zero n) = fromCompletePointsVal ys`
  have hfold_eq :
      ((ptVec.zip basisPolys).drop 0).foldl lagrangeStep (Poly.zero n) =
        fromCompletePointsVal ys := rfl
  rw [hfold_eq]
  have hout_len : (fromCompletePointsVal ys).coefficients.length = n :=
    fromCompletePointsVal_length ys
  dsimp only [loopFrame]
  let dropFrame : SepProp :=
    LowerStack sp' deallocSN subCap ∗
    ptsToUninit (sp' + 0x0c#64) 4 ∗
    ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
    ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
    ptsTo (sp' + 0x90#64) dq90 bs90 ∗
    ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
    OnesSimdSlots sp' ∗
    ptsToU64 (sp' + 0x118#64) .full polysPtr ∗
    ptsToUninit (sp' + 0x150#64) 112 ∗
    ptsToUninit (sp' + 0x4f0#64) 8 ∗
    ptsToUninit (sp' + 0x4f8#64) 16 ∗
    ptsToUninit (sp' + 0x510#64) 8 ∗
    ptsToUninit (sp' + 0x538#64) 8 ∗
    ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    frameR
  refine reaches_perm_from_2nd
    (next_chunk_drop_basis_and_stage hpl hcode hdeps sp' polysPtr outBufPtr ptVecPtr
      basisPolys (fromCompletePointsVal ys) n
      (physAt584 - basisMaxPhysCost n - lagrangeSumPhysCost n)
      (slotsAt584 - basisMaxSlotsCost n - lagrangeSumSlotsCost n)
      rb0 rb_l dropFrame postGoal
      hn1 hn_max hbasis_len hout_len hsp_align hsp_bnd hpolys_ne hpolys_al hpolys_bnd hout_ne hout_al hout_bnd
      hsp_l hx21_l hx24_l hx27_l hx28_l hv4_l hpres_l
      (fun rb_o hsp_o hx19_o hx25_o hx27_o hx28_o hv4_o hpres_o => ?_))
    (by rw [← hstk_dealloc]; dsimp only [dropFrame, lagrangeSumPhysCost, lagrangeSumSlotsCost, n]; sep_perm)
  -- At `0xfec`: degrade `0x80` and `0x118` back to `ptsToUninit` and invoke `hk_wb`
  dsimp only [dropFrame]
  have hd_scratch :
      (ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
       ptsToU64 (sp' + 0x118#64) .full polysPtr) ⊢
      |==> (ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToUninit (sp' + 0x118#64) 8) :=
    Entails.trans
      (sepConj_mono (ptsTo_uninit_of_full _ (leBytes64 ptVecPtr))
        (ptsTo_uninit_of_full _ (leBytes64 polysPtr)))
      (bupd_sepConj _ _)
  let keep_fec : SepProp :=
    StackBelow sp' allocSN ∗ LowerStack sp' allocSN subCap ∗
    ptsToUninit (sp' + 0x0c#64) 4 ∗
    ptsToUninit (sp' + 0x28#64) 8 ∗
    ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
    ptsTo (sp' + 0x90#64) dq90 bs90 ∗
    ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
    OnesSimdSlots sp' ∗
    ptsToUninit (sp' + 0x150#64) 96 ∗
    ptsToUninit (sp' + 0x1b0#64) 8 ∗
    ptsToUninit (sp' + 0x1b8#64) 8 ∗
    ptsToUninit (sp' + 0x370#64) 24 ∗
    ptsToUninit (sp' + 0x4f0#64) 24 ∗
    ptsToUninit (sp' + 0x510#64) 8 ∗
    ptsToUninit (sp' + 0x538#64) 8 ∗
    ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
    StagedPolyAt360 m.Block sp' (BitVec.ofNat 64 n) (fromCompletePointsVal ys) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    m.Heap (physAt584 - basisMaxPhysCost n - lagrangeSumPhysCost n)
           (slotsAt584 - basisMaxSlotsCost n - lagrangeSumSlotsCost n) ∗
    frameR
  refine reaches_bupd_from_2nd
    (Q_rest := (ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToUninit (sp' + 0x118#64) 8) ∗ keep_fec)
    (reaches_perm_from_2nd
      (hk_wb (BitVec.ofNat 64 n) rb_o hsp_o hpres_o.x29 hx19_o hx25_o hx27_o hx28_o
        hv4_o hpres_o.d9 hpres_o.d10 hpres_o.d11)
      (by dsimp only [keep_fec, ptVec, n]; sep_perm)) ?_
  have hmerge_fec :
      ((StackBelow sp' deallocSN ∗ LowerStack sp' deallocSN subCap) ∗
       ptsToUninit (sp' + 0x150#64) 112 ∗
       (ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x4f8#64) 16)) =
      ((StackBelow sp' allocSN ∗ LowerStack sp' allocSN subCap) ∗
       (ptsToUninit (sp' + 0x150#64) 96 ∗
        ptsToUninit (sp' + 0x1b0#64) 8 ∗
        ptsToUninit (sp' + 0x1b8#64) 8) ∗
       ptsToUninit (sp' + 0x4f0#64) 24) := by
    rw [hstk_dealloc, hstk_alloc, h150_eq, ← h4f0_eq]
  refine Entails.trans
    (by dsimp only [keep_fec]
        refine Entails.trans (by sep_perm :
          _ ⊢ ((StackBelow sp' deallocSN ∗ LowerStack sp' deallocSN subCap) ∗
               ptsToUninit (sp' + 0x150#64) 112 ∗
               (ptsToUninit (sp' + 0x4f0#64) 8 ∗ ptsToUninit (sp' + 0x4f8#64) 16)) ∗
              (ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
               ptsToU64 (sp' + 0x118#64) .full polysPtr ∗
               ptsToUninit (sp' + 0x0c#64) 4 ∗
               ptsToUninit (sp' + 0x28#64) 8 ∗
               ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
               ptsTo (sp' + 0x90#64) dq90 bs90 ∗
               ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
               OnesSimdSlots sp' ∗
               ptsToUninit (sp' + 0x370#64) 24 ∗
               ptsToUninit (sp' + 0x510#64) 8 ∗
               ptsToUninit (sp' + 0x538#64) 8 ∗
               ptsTo ptVecPtr .full (ptListLeBytes ptVec) ∗
               StagedPolyAt360 m.Block sp' (BitVec.ofNat 64 n) (fromCompletePointsVal ys) ∗
               ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
               m.Heap (physAt584 - basisMaxPhysCost n - lagrangeSumPhysCost n)
                      (slotsAt584 - basisMaxSlotsCost n - lagrangeSumSlotsCost n) ∗
               frameR)) ?_
        rw [hmerge_fec]; sep_perm :
      _ ⊢ (ptsToU64 (sp' + 0x80#64) .full ptVecPtr ∗
           ptsToU64 (sp' + 0x118#64) .full polysPtr) ∗ keep_fec)
    (Entails.trans (sepConj_mono hd_scratch Entails.rfl) (bupd_frame_r _ _))

end SumAndWriteback

end LibsignalBinary.Proofs.Spqr.PolyNextChunkSum
