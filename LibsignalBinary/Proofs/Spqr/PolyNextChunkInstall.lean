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
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyInterpPrep
import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops
import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnum
import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisDispatch
import LibsignalBinary.Proofs.Spqr.PolyNextChunkAddAssign
import LibsignalBinary.Proofs.Spqr.PolyNextChunkSum

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Slot Writeback & 16-Slot Loop (`PolyNextChunkInstall`)

Proves:
1. `next_chunk_slot_writeback` (`0x0fec .. 0x105c`, establishing `SlotWritebackGoal`),
2. `next_chunk_points_to_polys_16` (`0x04ac .. 0x13cc`, 16-slot `Point -> Poly` conversion)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkInstall

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsToUninit_add ptsTo_uninit_of_full
  sepConj_emp sepConj_mono sepConj_mono_right
  sepExists_sepConj_left sepExists_sepConj_right
  bupd_sepConj bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes ptListLeBytes ptListLeBytes_length
  PolyOwn PolySliceOwn PointSliceOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom SpqrPolyExtDeps ptListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (cap_ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (SpqrPolyInterpCodeCtx lsl2_ofNat_eq)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx
  fromCompletePointsVal pointsToPolysVal enumeratePts_length
  pointInterpPhysNeed pointInterpSlotsNeed d11To15
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  DummyPoly1Own DummyPoly1SliceOwn OptPtVecBlock
  bv_add_ofNat_add polySliceOwn_append ptsTo_u64_pair pack8h
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure (OnesSimdSlots)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnum (next_chunk_enum_and_check)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (
  basisMaxPhysCost basisMaxSlotsCost lagrangeSumPhysCost lagrangeSumSlotsCost
  pointInterpPhysNeed_split pointInterpSlotsNeed_split
  StagedPolyAt360 SlotWritebackGoal
  reaches_bupd_from_2nd X29SimdPres reaches_x29SimdPres
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen (LowerStack stackBelow_join_lower)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisDispatch (next_chunk_basis_dispatch)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkAddAssign (pack8h_8_eq)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkSum (
  ptsTo_u128_pair64 polyOwn_of_staged next_chunk_lagrange_sum
)

attribute [local simp]
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

/-! ## 1. Pure List-Sum & Slice Helpers -/

/-- Remaining physical heap budget for `points_to_polys` across `ps`. -/
@[expose] def interpListPhys (ps : List Point) : Nat :=
  (ps.map fun pt => pointInterpPhysNeed pt.value.length).sum

/-- Remaining VA-slot budget for `points_to_polys` across `ps`. -/
@[expose] def interpListSlots (ps : List Point) : Nat :=
  (ps.map fun pt => pointInterpSlotsNeed pt.value.length).sum

private theorem interpListPhys_drop {pts : List Point} {j : Nat} (hj : j < pts.length) :
    interpListPhys (pts.drop j) =
      pointInterpPhysNeed pts[j].value.length + interpListPhys (pts.drop (j + 1)) := by
  unfold interpListPhys
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]

private theorem interpListSlots_drop {pts : List Point} {j : Nat} (hj : j < pts.length) :
    interpListSlots (pts.drop j) =
      pointInterpSlotsNeed pts[j].value.length + interpListSlots (pts.drop (j + 1)) := by
  unfold interpListSlots
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]

private theorem polySliceOwn_take_map_succ (block : BitVec 64 → Nat → SepProp)
    (base : BitVec 64) (pts : List Point) {j : Nat} (hj : j < pts.length) :
    (PolySliceOwn block base .full ((pts.take j).map fun pt => fromCompletePointsVal pt.value) ∗
     PolyOwn block (base + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal pts[j].value)) =
    PolySliceOwn block base .full ((pts.take (j + 1)).map fun pt => fromCompletePointsVal pt.value) := by
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
      polySliceOwn_append, List.length_map, List.length_take_of_le (Nat.le_of_lt hj)]
  dsimp only [PolySliceOwn]
  rw [sepConj_emp]

/-! ## 2. Slot Writeback (`0x0fec .. 0x105c`) & 16-Slot Loop (`0x04ac .. 0x13cc`) -/

section Install
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

set_option maxHeartbeats 800000 in
/-- Proves `SlotWritebackGoal` (`0x0fec .. 0x105c`), replacing `DummyPoly1Own` at slot `j`
with `PolyOwn m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal ys)`,
freeing `OptPtVecBlock`, and branching to `0x04ac` (`j + 1 < 16`) or `0x13cc` (`j + 1 = 16`). -/
theorem next_chunk_slot_writeback [SepPersistent ctx]
    {allocSN deallocSN reallocSN subCap : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptsBufPtr ptVecPtr : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hj : j < 16) (hn_max : ys.length ≤ 65536)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hsub_alloc : allocSN ≤ subCap) (hsub_dealloc : deallocSN ≤ subCap)
    (hk_done : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x29 = rb0.x29 →
      rb_out.x14 = BitVec.ofNat 64 (j + 1) →
      rb_out.x19 = ptsBufPtr →
      rb_out.x25 = 0x7ffffffffffffffe#64 →
      rb_out.x27 = 24#64 →
      rb_out.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
      rb_out.simd.v9.truncate 64 = 0x0003000200010000#64 →
      rb_out.simd.v10.truncate 64 = 0x0004000400040004#64 →
      d11To15 rb_out = d11To15 rb0 →
      Reaches onExit
        (pl.atomAddr polyEncoderNextChunkAtom.id +
          BitVec.ofNat 64 (if j + 1 < 16 then 0x4ac else 0x13cc))
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' allocSN ∗
         LowerStack sp' allocSN subCap ∗
         ptsToUninit (sp' + 0x48#64) 8 ∗
         ptsToUninit (sp' + 0x50#64) 8 ∗
         ptsToUninit (sp' + 0x58#64) 8 ∗
         ptsToU64 (sp' + 0x88#64) .full ptsBufPtr ∗
         ptsToUninit (sp' + 0xc0#64) 8 ∗
         ptsToUninit (sp' + 0x360#64) 16 ∗
         ptsToUninit (sp' + 0x370#64) 24 ∗
         PolyOwn m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)) .full
           (fromCompletePointsVal ys) ∗
         m.Heap (physAt584 - basisMaxPhysCost ys.length - lagrangeSumPhysCost ys.length)
                (slotsAt584 - basisMaxSlotsCost ys.length - lagrangeSumSlotsCost ys.length) ∗
         frameR) postGoal) :
    SlotWritebackGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0
      (LowerStack sp' allocSN subCap ∗
       ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU64 (sp' + 0x88#64) .full ptsBufPtr ∗
       DummyPoly1Own m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)) ∗
       OptPtVecBlock m.Block ptVecPtr ys.length ∗
       frameR) postGoal := by
  intro outCap rb hsp hx29 hx19 hx25 hx27 hx28 hv4 hv9 hv10 hd11
  let n := ys.length
  let slotPtr := (sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)
  let physEnd := physAt584 - basisMaxPhysCost n - lagrangeSumPhysCost n
  let slotsEnd := slotsAt584 - basisMaxSlotsCost n - lagrangeSumSlotsCost n
  have _v_1018 := hpl.ven_next_chunk 0x1018 (by decide)
  have _v_1044 := hpl.ven_next_chunk 0x1044 (by decide)
  have hpres : X29SimdPres rb0 rb := ⟨hx29, hv9, hv10, hd11⟩
  have hrb : rb = { rb with
        sp := sp', x19 := outCap, x25 := 0x7ffffffffffffffe#64,
        x27 := 24#64, x28 := ptVecPtr,
        simd := { rb.simd with v4 := pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 } } := by
    cases rb; rename_i simd; cases simd
    dsimp only at hsp hx19 hx25 hx27 hx28 hv4
    subst hsp hx19 hx25 hx27 hx28 hv4; rfl
  rw [hrb] at hpres ⊢; clear hrb
  have hstk_alloc := stackBelow_join_lower (sp' := sp') (need := allocSN) (cap := subCap) hsub_alloc
  unfold StagedPolyAt360 DummyPoly1Own
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro dummyPtr
  apply Reaches.exists_left; intro cap
  apply Reaches.exists_left; intro stagedPtr
  refine Reaches.assert_pure
    (φ := outCap = BitVec.ofNat 64 cap ∧
          (fromCompletePointsVal ys).coefficients.length = cap ∧ cap ≤ 65536 ∧
          stagedPtr ≠ 0#64 ∧ stagedPtr.toNat % 2 = 0 ∧ stagedPtr.toNat + cap * 2 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hout_eq, hcap_len, hcap_max, hst_ne, hst_al2, hst_bnd⟩ => ?_
  refine Reaches.assert_pure
    (φ := slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ dummyPtr ≠ 0#64 ∧
          dummyPtr.toNat % 2 = 0 ∧ dummyPtr.toNat + 2 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hslot_bnd, _, _, _⟩ => ?_
  subst hout_eq
  have h360_pair :
      (ptsToU64 (sp' + 0x360#64) .full stagedPtr ∗
       ptsToU64 (sp' + 0x368#64) .full (BitVec.ofNat 64 cap)) =
      ptsTo (sp' + 0x360#64) .full (leBytes64 stagedPtr ++ leBytes64 (BitVec.ofNat 64 cap)) := by
    have h368 : sp' + 0x368#64 = (sp' + 0x360#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    rw [h368, ptsTo_u64_pair]
  let rest_wb : SepProp :=
    ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
    ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) ∗
    ptsToU64 (sp' + 0x88#64) .full ptsBufPtr ∗
    ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
    ptsTo (sp' + 0x360#64) .full (leBytes64 stagedPtr ++ leBytes64 (BitVec.ofNat 64 cap)) ∗
    ptsToUninit (sp' + 0x370#64) 24 ∗
    (if cap = 0 then emp
     else ptsTo stagedPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗
       m.Block stagedPtr (cap * 2)) ∗
    ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
    OptPtVecBlock m.Block ptVecPtr n ∗
    m.Heap physEnd slotsEnd ∗
    frameR
  refine reaches_perm_from_2nd ?_
    (by dsimp only [rest_wb, slotPtr, physEnd, slotsEnd, n]
        rw [← hstk_alloc, ← h360_pair]; sep_cancel :
      _ ⊢ StackBelow sp' subCap ∗
          ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
          ptsToU64 slotPtr .full 1#64 ∗
          ptsToU64 (slotPtr + 8#64) .full dummyPtr ∗
          ptsToU64 (slotPtr + 16#64) .full 0#64 ∗
          ptsToUninit dummyPtr 2 ∗ m.Block dummyPtr 2 ∗ rest_wb)
  dsimp only [rest_wb]
  have hmadd_j : (sp' + 0x1e0#64) + BitVec.ofNat 64 j * 24#64 = slotPtr := by
    dsimp only [slotPtr]; rw [← BitVec.ofNat_mul, Nat.mul_comm]
  sym_steps to 0xff4
  sym_branch hcmn
  · exfalso
    have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcmn)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at ht
    change cap + 1 = 0 at ht; omega
  · sym_steps to 0x1000; rw [hmadd_j]
    sym_steps to 0x1018
    have _hdealloc_sn : deallocSN ≤ subCap := hsub_dealloc
    have _h2 : (2#64 : BitVec 64).toNat = 2 := rfl
    sym_call (hdeps.dealloc_ok dummyPtr 2 physEnd slotsEnd)
    refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
    clear ‹CalleeSavedPreserved _ _›
    have hheap1 := m.Heap_mono
      (phys := physEnd + freePhysRefund 2) (phys' := physEnd)
      (slots := slotsEnd) (slots' := slotsEnd)
      (Nat.le_add_right _ _) (Nat.le_refl _)
    sep_rw [hheap1]
    have hslot16 : (slotPtr + 8#64) + 8#64 = slotPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    have hslot_al8 : (slotPtr + 8#64).toNat % 8 = 0 := by
      dsimp only [slotPtr]
      rw [bv_add_ofNat_add sp' 0x1e0 (24 * j), bv_add_ofNat_add sp' (0x1e0 + 24 * j) 8,
          BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 0x1e0 + 24 * j + 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : sp'.toNat + (0x1e0 + 24 * j + 8) < 2 ^ 64)]
      omega
    sym_steps to 0x1034
    rw [ptsTo_u128_pair64 (slotPtr + 8#64), hslot16]
    have hpack_poly := polyOwn_of_staged m.Block slotPtr stagedPtr
      (fromCompletePointsVal ys) cap hcap_len hcap_max hslot_bnd hst_ne hst_al2 hst_bnd
    sep_rw [hpack_poly]
    have hjoin_104c : ∀ rb_c : MachineRegs,
        rb_c.sp = sp' → rb_c.x25 = 0x7ffffffffffffffe#64 → rb_c.x27 = 24#64 →
        rb_c.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
        X29SimdPres rb0 rb_c →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x104c)
          (ctx ∗ regsOwn rb_c ∗ StackBelow sp' subCap ∗
           ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (sp' + 0x88#64) .full ptsBufPtr ∗
           ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
           ptsTo (sp' + 0x360#64) .full (leBytes64 stagedPtr ++ leBytes64 (BitVec.ofNat 64 cap)) ∗
           ptsToUninit (sp' + 0x370#64) 24 ∗
           PolyOwn m.Block slotPtr .full (fromCompletePointsVal ys) ∗
           m.Heap physEnd slotsEnd ∗
           frameR) postGoal := by
      intro rb_c hsp_c hx25_c hx27_c hv4_c hpres_c
      have hrb_c : rb_c = { rb_c with
            sp := sp', x25 := 0x7ffffffffffffffe#64, x27 := 24#64,
            simd := { rb_c.simd with v4 := pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 } } := by
        cases rb_c; rename_i simd; cases simd
        dsimp only at hsp_c hx25_c hx27_c hv4_c
        subst hsp_c hx25_c hx27_c hv4_c; rfl
      rw [hrb_c] at hpres_c ⊢; clear hrb_c
      sym_steps to 0x1058
      have hd_slots :
          (ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
           ptsTo (sp' + 0x360#64) .full (leBytes64 stagedPtr ++ leBytes64 (BitVec.ofNat 64 cap))) ⊢
          |==> (ptsToUninit (sp' + 0x48#64) 8 ∗
                ptsToUninit (sp' + 0x50#64) 8 ∗
                ptsToUninit (sp' + 0x58#64) 8 ∗
                ptsToUninit (sp' + 0xc0#64) 8 ∗
                ptsToUninit (sp' + 0x360#64) 16) := by
        have hl16 : (leBytes64 stagedPtr ++ leBytes64 (BitVec.ofNat 64 cap)).length = 16 := rfl
        refine Entails.trans
          (sepConj_mono (ptsTo_uninit_of_full _ _)
            (sepConj_mono (ptsTo_uninit_of_full _ _)
              (sepConj_mono (ptsTo_uninit_of_full _ _)
                (sepConj_mono (ptsTo_uninit_of_full _ _) (hl16 ▸ ptsTo_uninit_of_full _ _))))) ?_
        exact Entails.trans
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _)))
            (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (bupd_sepConj _ _)))
      let keep_end : SepProp :=
        StackBelow sp' allocSN ∗ LowerStack sp' allocSN subCap ∗
        ptsToU64 (sp' + 0x88#64) .full ptsBufPtr ∗
        ptsToUninit (sp' + 0x370#64) 24 ∗
        PolyOwn m.Block slotPtr .full (fromCompletePointsVal ys) ∗
        m.Heap physEnd slotsEnd ∗
        frameR
      let rb_fin : MachineRegs :=
        { rb_c with
            x14 := BitVec.ofNat 64 (j + 1), x19 := ptsBufPtr,
            x25 := 0x7ffffffffffffffe#64, x27 := 24#64, sp := sp',
            pstate := Carbon.subPState (BitVec.ofNat 64 (j + 1)) 16#64,
            simd := { rb_c.simd with v4 := pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 } }
      sym_branch hbr_ne16
      · have hj1_lt : j + 1 < 16 := by
          have hne : j + 1 ≠ 16 := by intro heq; rw [heq] at hbr_ne16; simp at hbr_ne16
          omega
        have hk' := hk_done rb_fin rfl hpres_c.x29 rfl rfl rfl rfl rfl
          hpres_c.d9 hpres_c.d10 hpres_c.d11
        simp only [hj1_lt, ↓reduceIte] at hk'
        refine reaches_bupd_from_2nd
          (Q_rest := (ptsToUninit (sp' + 0x48#64) 8 ∗ ptsToUninit (sp' + 0x50#64) 8 ∗
                      ptsToUninit (sp' + 0x58#64) 8 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
                      ptsToUninit (sp' + 0x360#64) 16) ∗ keep_end)
          (reaches_perm_from_2nd hk'
            (by dsimp only [keep_end, slotPtr, physEnd, slotsEnd, n]; sep_perm)) ?_
        exact Entails.trans (by dsimp only [keep_end]; rw [← hstk_alloc]; sep_perm : _ ⊢ _ ∗ keep_end)
          (Entails.trans (sepConj_mono hd_slots Entails.rfl) (bupd_frame_r _ _))
      · have hj1_eq : j + 1 = 16 := by
          simp only [bne_eq_false_iff_eq] at hbr_ne16
          have ht := congrArg BitVec.toNat hbr_ne16
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          exact ht
        have hk' := hk_done rb_fin rfl hpres_c.x29 rfl rfl rfl rfl rfl
          hpres_c.d9 hpres_c.d10 hpres_c.d11
        simp only [show ¬(j + 1 < 16) by omega, ↓reduceIte] at hk'
        sym_steps to 0x13cc
        refine reaches_bupd_from_2nd
          (Q_rest := (ptsToUninit (sp' + 0x48#64) 8 ∗ ptsToUninit (sp' + 0x50#64) 8 ∗
                      ptsToUninit (sp' + 0x58#64) 8 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
                      ptsToUninit (sp' + 0x360#64) 16) ∗ keep_end)
          (reaches_perm_from_2nd hk'
            (by dsimp only [keep_end, slotPtr, physEnd, slotsEnd, n]; sep_perm)) ?_
        exact Entails.trans (by dsimp only [keep_end]; rw [← hstk_alloc]; sep_perm : _ ⊢ _ ∗ keep_end)
          (Entails.trans (sepConj_mono hd_slots Entails.rfl) (bupd_frame_r _ _))
    sym_branch hcbz_pt
    · have hn0 : n = 0 := (cap_ofNat64_eq_zero_iff (by omega : n < 2 ^ 63)).mp hcbz_pt
      have hys_nil : ys = [] := List.eq_nil_of_length_eq_zero hn0
      refine reaches_perm_from_2nd (hjoin_104c _ rfl rfl rfl pack8h_8_eq hpres1.congr) ?_
      unfold OptPtVecBlock; simp only [hn0, ↓reduceIte]
      rw [hys_nil, show PolyEncoder.enumeratePts 0 [] = [] from rfl, ptListLeBytes_nil, ptsTo_nil]
      sep_perm
    · have hn_ne0 : n ≠ 0 := by intro hz; rw [hz] at hcbz_pt; simp at hcbz_pt
      unfold OptPtVecBlock; simp only [hn_ne0, ↓reduceIte]
      refine Reaches.assert_pure
        (φ := ptVecPtr ≠ 0#64 ∧ ptVecPtr.toNat % 2 = 0)
        (by sep_cancel) fun ⟨_hpt_ne, _⟩ => ?_
      have hpt_bs_len : (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)).length = 4 * n := by
        rw [ptListLeBytes_length, enumeratePts_length]; dsimp only [n]; omega
      have hd_pt : ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ⊢
          |==> ptsToUninit ptVecPtr (4 * n) :=
        hpt_bs_len ▸ ptsTo_uninit_of_full ptVecPtr _
      let keep_pt : SepProp :=
        StackBelow sp' subCap ∗
        ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
        ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
        ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 n) ∗
        ptsToU64 (sp' + 0x88#64) .full ptsBufPtr ∗
        ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (sp' + 0x360#64) .full (leBytes64 stagedPtr ++ leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsToUninit (sp' + 0x370#64) 24 ∗
        PolyOwn m.Block slotPtr .full (fromCompletePointsVal ys) ∗
        m.Block ptVecPtr (4 * n) ∗
        m.Heap physEnd slotsEnd ∗
        frameR
      refine reaches_bupd_from_2nd
        (Q_rest := ptsToUninit ptVecPtr (4 * n) ∗ keep_pt) ?_
        (Entails.trans (by dsimp only [keep_pt]; sep_cancel :
            _ ⊢ ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗ keep_pt)
          (Entails.trans (sepConj_mono hd_pt Entails.rfl) (bupd_frame_r _ _)))
      dsimp only [keep_pt]
      have hlsl2_n : (BitVec.ofNat 64 n) <<< 2 = BitVec.ofNat 64 (4 * n) := lsl2_ofNat_eq (by omega)
      have _hto4n : (BitVec.ofNat 64 (4 * n)).toNat = 4 * n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_steps to 0x1044; rw [hlsl2_n]
      sym_call (hdeps.dealloc_ok ptVecPtr (4 * n) physEnd slotsEnd)
      refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
      clear ‹CalleeSavedPreserved _ _›
      have hheap2 := m.Heap_mono
        (phys := physEnd + freePhysRefund (4 * n)) (phys' := physEnd)
        (slots := slotsEnd) (slots' := slotsEnd)
        (Nat.le_add_right _ _) (Nat.le_refl _)
      sep_rw [hheap2]
      sym_steps to 0x104c
      exact reaches_perm_from_2nd (hjoin_104c _ rfl rfl rfl pack8h_8_eq hpres2.congr) (by sep_perm)

set_option maxHeartbeats 800000 in
/-- 16-iteration `Point -> Poly` conversion loop (`0x04ac .. 0x13cc`). -/
theorem next_chunk_points_to_polys_16 [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' selfPtr : BitVec 64) (dq90 : Dfrac) (bs90 : List (BitVec 8))
    (pts : List Point) (rb0 : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpts_len : pts.length = 16)
    (hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536)
    (hbs90 : bs90.length = 48)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hx29_0 : rb0.x29 = sp' + 0x550#64) :
    ∀ (rem j physCur slotsCur : Nat) (loopFrame : SepProp) (rb : MachineRegs),
      1 ≤ rem → j + rem = 16 →
      interpListPhys (pts.drop j) ≤ physCur →
      interpListSlots (pts.drop j) ≤ slotsCur →
      rb.sp = sp' → rb.x29 = rb0.x29 →
      rb.x14 = BitVec.ofNat 64 j → rb.x19 = selfPtr + 8#64 →
      rb.x25 = 0x7ffffffffffffffe#64 → rb.x27 = 24#64 →
      rb.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
      rb.simd.v9.truncate 64 = 0x0003000200010000#64 →
      rb.simd.v10.truncate 64 = 0x0004000400040004#64 →
      d11To15 rb = d11To15 rb0 →
      (∀ rb_done : MachineRegs,
        rb_done.sp = sp' → rb_done.x29 = rb0.x29 →
        rb_done.x19 = selfPtr + 8#64 → rb_done.x27 = 24#64 →
        d11To15 rb_done = d11To15 rb0 →
        Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x13cc)
          (ctx ∗ regsOwn rb_done ∗ StackBelow sp' allocSN ∗
           LowerStack sp' allocSN subCap ∗
           ptsToUninit (sp' + 0x0c#64) 4 ∗
           ptsToUninit (sp' + 0x28#64) 8 ∗
           ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
           ptsToUninit (sp' + 0x48#64) 24 ∗
           ptsToUninit (sp' + 0x80#64) 8 ∗
           ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
           ptsTo (sp' + 0x90#64) dq90 bs90 ∗
           ptsToUninit (sp' + 0xc0#64) 8 ∗
           OnesSimdSlots sp' ∗
           ptsToUninit (sp' + 0x118#64) 8 ∗
           ptsToUninit (sp' + 0x150#64) 112 ∗
           PolySliceOwn m.Block (sp' + 0x1e0#64) .full (pointsToPolysVal pts) ∗
           ptsToUninit (sp' + 0x360#64) 16 ∗
           ptsToUninit (sp' + 0x370#64) 24 ∗
           ptsToUninit (sp' + 0x4f0#64) 24 ∗
           ptsToUninit (sp' + 0x510#64) 8 ∗
           ptsToUninit (sp' + 0x538#64) 8 ∗
           PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
           m.Heap (physCur - interpListPhys (pts.drop j))
                  (slotsCur - interpListSlots (pts.drop j)) ∗
           loopFrame) postGoal) →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x4ac)
        (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
         LowerStack sp' allocSN subCap ∗
         ptsToUninit (sp' + 0x0c#64) 4 ∗
         ptsToUninit (sp' + 0x28#64) 8 ∗
         ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
         ptsToUninit (sp' + 0x48#64) 24 ∗
         ptsToUninit (sp' + 0x80#64) 8 ∗
         ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
         ptsTo (sp' + 0x90#64) dq90 bs90 ∗
         ptsToUninit (sp' + 0xc0#64) 8 ∗
         OnesSimdSlots sp' ∗
         ptsToUninit (sp' + 0x118#64) 8 ∗
         ptsToUninit (sp' + 0x150#64) 112 ∗
         PolySliceOwn m.Block (sp' + 0x1e0#64) .full
           ((pts.take j).map fun pt => fromCompletePointsVal pt.value) ∗
         DummyPoly1SliceOwn m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)) rem ∗
         ptsToUninit (sp' + 0x360#64) 16 ∗
         ptsToUninit (sp' + 0x370#64) 24 ∗
         ptsToUninit (sp' + 0x4f0#64) 24 ∗
         ptsToUninit (sp' + 0x510#64) 8 ∗
         ptsToUninit (sp' + 0x538#64) 8 ∗
         PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap physCur slotsCur ∗
         loopFrame) postGoal := by
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hctx_interp : ctx ⊢ SpqrPolyInterpCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have h48_split :
      ptsToUninit (sp' + 0x48#64) 24 =
        (ptsToUninit (sp' + 0x48#64) 8 ∗ ptsToUninit (sp' + 0x50#64) 16) := by
    rw [show (24 : Nat) = 8 + 16 from rfl, ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x48 8]
  have h50_split :
      ptsToUninit (sp' + 0x50#64) 16 =
        (ptsToUninit (sp' + 0x50#64) 8 ∗ ptsToUninit (sp' + 0x58#64) 8) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x50 8]
  have h150_split :
      ptsToUninit (sp' + 0x150#64) 112 =
        (ptsToUninit (sp' + 0x150#64) 96 ∗
         ptsToUninit (sp' + 0x1b0#64) 8 ∗
         ptsToUninit (sp' + 0x1b8#64) 8) := by
    rw [show (112 : Nat) = 96 + (8 + 8) from rfl,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x150 96,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x1b0 8]
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro j physCur slotsCur loopFrame rb _ hsum hphys hslots
      hsp hx29 hx14 hx19 hx25 hx27 hv4 hv9 hv10 hd11 hk
    have hj_lt16 : j < 16 := by omega
    have hj_pts : j < pts.length := by rw [hpts_len]; exact hj_lt16
    let ys := pts[j].value
    have hys_max : ys.length ≤ 65536 := hn_max pts[j] (List.getElem_mem hj_pts)
    have hp_drop := interpListPhys_drop hj_pts
    have hs_drop := interpListSlots_drop hj_pts
    have hp_need := pointInterpPhysNeed_split ys.length
    have hs_need := pointInterpSlotsNeed_split ys.length
    have hdummy_step :
        DummyPoly1SliceOwn m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)) (rem' + 1) =
          (DummyPoly1Own m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)) ∗
           DummyPoly1SliceOwn m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * (j + 1))) rem') := by
      dsimp only [DummyPoly1SliceOwn]
      rw [bv_add_ofNat_add (sp' + 0x1e0#64) (24 * j) 24,
          show 24 * j + 24 = 24 * (j + 1) by omega]
    let iterTail : SepProp :=
      ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
      PolySliceOwn m.Block (sp' + 0x1e0#64) .full
        ((pts.take j).map fun pt => fromCompletePointsVal pt.value) ∗
      DummyPoly1SliceOwn m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * (j + 1))) rem' ∗
      PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
      loopFrame
    let enumFrame : SepProp :=
      LowerStack sp' allocSN subCap ∗
      ptsToUninit (sp' + 0x0c#64) 4 ∗
      ptsToUninit (sp' + 0x28#64) 8 ∗
      ptsToUninit (sp' + 0x48#64) 8 ∗
      ptsToUninit (sp' + 0x80#64) 8 ∗
      ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
      ptsTo (sp' + 0x90#64) dq90 bs90 ∗
      ptsToUninit (sp' + 0xc0#64) 8 ∗
      OnesSimdSlots sp' ∗
      ptsToUninit (sp' + 0x118#64) 8 ∗
      ptsToUninit (sp' + 0x150#64) 96 ∗
      ptsToUninit (sp' + 0x1b0#64) 8 ∗
      ptsToUninit (sp' + 0x1b8#64) 8 ∗
      PolySliceOwn m.Block (sp' + 0x1e0#64) .full
        ((pts.take j).map fun pt => fromCompletePointsVal pt.value) ∗
      DummyPoly1Own m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)) ∗
      DummyPoly1SliceOwn m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * (j + 1))) rem' ∗
      ptsToUninit (sp' + 0x360#64) 16 ∗
      ptsToUninit (sp' + 0x370#64) 24 ∗
      ptsToUninit (sp' + 0x4f0#64) 24 ∗
      ptsToUninit (sp' + 0x510#64) 8 ∗
      ptsToUninit (sp' + 0x538#64) 8 ∗
      ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
      loopFrame
    rw [h48_split, h150_split, hdummy_step]
    refine reaches_perm_from_2nd
      (next_chunk_enum_and_check m sp' selfPtr pts j physCur slotsCur enumFrame rb postGoal
        hpl hcode hdeps hsp_align hsp_bnd hj_pts hys_max
        (by rw [hp_drop] at hphys; dsimp [ys] at hp_need; omega)
        (by rw [hs_drop] at hslots; dsimp [ys] at hs_need; omega)
        hsp hx14 hx19 hx25 hx27 hv4 hv9 hv10
        (fun ptVecPtr rb_e hpt_bnd hsp_e h29_e h14_e h24_e h25_e h26_e h27_e h28_e
             hv4_e hv9_e hv10_e hd11_e => ?_))
      (by dsimp only [enumFrame]; sep_perm)
    -- At `0x584`: dispatch basis -> lagrangeSum -> slotWriteback
    dsimp only [enumFrame]
    let physAt584 := physCur - mallocPhysCost (4 * ys.length)
    let slotsAt584 := slotsCur - mallocSlotsCost (4 * ys.length)
    let sumExtra : SepProp :=
      ptsToU64 (sp' + 0x50#64) .full (BitVec.ofNat 64 (j + 1)) ∗
      ptsToU64 (sp' + 0x58#64) .full (BitVec.ofNat 64 ys.length) ∗
      ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
      DummyPoly1Own m.Block ((sp' + 0x1e0#64) + BitVec.ofNat 64 (24 * j)) ∗
      OptPtVecBlock m.Block ptVecPtr ys.length ∗
      iterTail
    let dispOuter : SepProp :=
      ptsToUninit (sp' + 0x0c#64) 4 ∗
      ptsToUninit (sp' + 0x80#64) 8 ∗
      ptsTo (sp' + 0x90#64) dq90 bs90 ∗
      ptsToUninit (sp' + 0x150#64) 96 ∗
      ptsToUninit (sp' + 0x1b8#64) 8 ∗
      ptsToUninit (sp' + 0x510#64) 8 ∗
      ptsToUninit (sp' + 0x538#64) 8 ∗
      sumExtra
    have hwb_raw := next_chunk_slot_writeback (m := m) (subCap := subCap) hpl hcode hdeps
      sp' (selfPtr + 8#64) ptVecPtr ys j physAt584 slotsAt584 rb0
      (ptsToUninit (sp' + 0x28#64) 8 ∗ OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x1b0#64) 8 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x80#64) 8 ∗
       ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0x150#64) 96 ∗
       ptsToUninit (sp' + 0x1b8#64) 8 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗
       ptsToUninit (sp' + 0x538#64) 8 ∗ iterTail)
      postGoal hj_lt16 hys_max hsp_align hsp_bnd (by omega) (by omega)
    have hwb_goal : SlotWritebackGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0
        (LowerStack sp' allocSN subCap ∗
         ptsToUninit (sp' + 0x28#64) 8 ∗
         OnesSimdSlots sp' ∗
         ptsToUninit (sp' + 0x118#64) 8 ∗
         ptsToUninit (sp' + 0x1b0#64) 8 ∗
         ptsToUninit (sp' + 0x4f0#64) 24 ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         dispOuter) postGoal := by
      intro outCap rb_w hsp_w hx29_w hx19_w hx25_w hx27_w hx28_w hv4_w hv9_w hv10_w hd11_w
      refine reaches_perm_from_2nd
        (hwb_raw ?_ outCap rb_w hsp_w hx29_w hx19_w hx25_w hx27_w hx28_w hv4_w hv9_w hv10_w hd11_w)
        (by dsimp only [dispOuter, sumExtra]; sep_perm)
      intro rb_o hsp_o hx29_o hx14_o hx19_o hx25_o hx27_o hv4_o hv9_o hv10_o hd11_o
      have hp_step : physAt584 - basisMaxPhysCost ys.length - lagrangeSumPhysCost ys.length =
          physCur - pointInterpPhysNeed ys.length := by
        dsimp only [physAt584]; rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc, hp_need]
      have hs_step : slotsAt584 - basisMaxSlotsCost ys.length - lagrangeSumSlotsCost ys.length =
          slotsCur - pointInterpSlotsNeed ys.length := by
        dsimp only [slotsAt584]; rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc, hs_need]
      have hpoly_join := polySliceOwn_take_map_succ m.Block (sp' + 0x1e0#64) pts hj_pts
      rcases rem' with _ | rem''
      · -- `j + 1 = 16`: exit to `0x13cc`
        have hj16 : j + 1 = 16 := by omega
        simp only [show ¬(j + 1 < 16) by omega, ↓reduceIte]
        have htake16 : ((pts.take (j + 1)).map fun pt => fromCompletePointsVal pt.value) =
            pointsToPolysVal pts := by
          rw [hj16, ← hpts_len, List.take_length]; rfl
        have hdrop16_p : interpListPhys (pts.drop (j + 1)) = 0 := by
          rw [List.drop_of_length_le (by omega)]; rfl
        have hdrop16_s : interpListSlots (pts.drop (j + 1)) = 0 := by
          rw [List.drop_of_length_le (by omega)]; rfl
        refine reaches_perm_from_2nd
          (hk rb_o hsp_o hx29_o hx19_o hx27_o hd11_o) ?_
        dsimp only [iterTail, DummyPoly1SliceOwn]
        rw [hp_step, hs_step, hp_drop, hs_drop, hdrop16_p, hdrop16_s, Nat.add_zero, Nat.add_zero,
            h48_split, h50_split, h150_split, ← htake16, ← hpoly_join]
        sep_perm
      · -- `j + 1 < 16`: recurse to `j + 1`
        simp only [show j + 1 < 16 by omega, ↓reduceIte]
        refine reaches_perm_from_2nd
          (ih (j + 1) (physCur - pointInterpPhysNeed ys.length)
            (slotsCur - pointInterpSlotsNeed ys.length) loopFrame rb_o
            (by omega) (by omega)
            (by dsimp only [ys]; rw [hp_drop] at hphys; omega)
            (by dsimp only [ys]; rw [hs_drop] at hslots; omega)
            hsp_o hx29_o hx14_o hx19_o hx25_o hx27_o hv4_o hv9_o hv10_o hd11_o
            (fun rb_f hsp_f hx29_f hx19_f hx27_f hd11_f => ?_)) ?_
        · refine reaches_perm_from_2nd (hk rb_f hsp_f hx29_f hx19_f hx27_f hd11_f) ?_
          dsimp only [ys]
          rw [Nat.sub_sub, ← hp_drop, Nat.sub_sub, ← hs_drop]; sep_perm
        · dsimp only [iterTail]
          rw [hp_step, hs_step, h48_split, h50_split, h150_split, ← hpoly_join]
          sep_perm
    have hsum_goal := next_chunk_lagrange_sum hpl hcode hctx_interp hdeps hcpu
      sp' ptVecPtr dq90 bs90 ys j physAt584 slotsAt584 rb0 sumExtra postGoal
      hys_max hbs90 hsp_align hsp_bnd hsubCap hpt_bnd
      (by dsimp only [physAt584, ys] at *; rw [hp_drop] at hphys; omega)
      (by dsimp only [slotsAt584, ys] at *; rw [hs_drop] at hslots; omega)
      hx29_0 hwb_goal
    exact reaches_perm_from_2nd
      (next_chunk_basis_dispatch m hpl hctx hdeps hcpu sp' ptVecPtr ys j physAt584 slotsAt584
        rb0 rb_e dispOuter postGoal
        hys_max hsp_align hsp_bnd hsubCap hpt_bnd
        (by dsimp only [physAt584, ys] at *; rw [hp_drop] at hphys; omega)
        (by dsimp only [slotsAt584, ys] at *; rw [hs_drop] at hslots; omega)
        hx29_0 hsp_e (h29_e.trans hx29) h14_e h24_e h25_e h26_e h27_e h28_e
        hv4_e hv9_e hv10_e (hd11_e.trans hd11) hwb_goal hsum_goal)
      (by dsimp only [dispOuter, sumExtra, iterTail, physAt584, slotsAt584, ys]; sep_perm)

end Install

end LibsignalBinary.Proofs.Spqr.PolyNextChunkInstall
