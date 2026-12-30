/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MallocngX86.Proofs.AllocSlotSpecs
public import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFreeHelpers

/-!
# Nested-Group Spatial & Pure Lemmas for `alloc_slot` (`VerifiedLibraries.MallocngX86.Proofs.AllocSlotNested`)

Collects all pure arithmetic, budget-transition, inline-`enframe` spatial packing, child-slot
canary loop, exact-fit end-canary borrowing, and `insertNestedGroup` finalization lemmas for the
recursive nested-group path (`B89..B95`, `B99..B115`) of x86-64 `alloc_slot`:
1. `nested_preq_bounds`, `nested_b89_ule_eq`, `nested_b95_sizeToClass_eq`,
   `nested_b90_smear_eq`, `nested_b92_parentReq_eq` (`size_to_class(prod + 12)` and `parentReq`);
2. `nested_rec_budget_step`: unified two-mode budget transition across `alloc_meta` + recursive
   `alloc_slot(pSc, preq)`;
3. `nested_pack_slot` and `nested_pack_flags_and_0fff`: converts inline `enframe` writes +
   `p[-3] := (p[-3] & 0x1f) | 0xc0` + `rmwAtm .and .w64 (m + 32) 0xfff` into
   `SlotAt pg pIdx (.nestedGroup st3.nextGroupId parentReq pOff)` + carved `X86.ptsToUninit`;
4. `nested_child_body_split`, `nested_slot_canary_step`, `nested_endCanary_exact_borrow`,
   `nested_groupAt_of_parts`: child-slot canary loop (`B113`) and exact-fit end-canary borrow;
5. `x86VaBounds_insertNestedGroup`, `activeRingHead_insertNested`, `allocCtx_insertNested_active`,
   and `nested_finalize_pack` (`PostPopUnlockedHeap` -> `AllocSlotStrongPost`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86.AllocSlot

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (VaGranularity)
open ProofLib.V4 (Val)
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MallocngX86
open scoped X86.SepNotation

/-! ## 1. Nested Parent Size-Class Arithmetic (`B89`, `B90`, `B92`, `B95`) -/

/-- Bounds for `prod := cnt * sizeClassStride sc`, `preq := prod + 12`, and
    `pSc := sizeToClass preq` on the nested-group path (`2 ≤ cnt ≤ 32`, `prod + 16 ≤ 2048`). -/
public theorem nested_preq_bounds {sc cnt : Nat}
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hfit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048) :
    let prod := cnt * Pure.sizeClassStride sc
    let preq := prod + 12
    let pSc := Pure.sizeToClass preq
    prod % 16 = 0 ∧ prod ≤ 2032 ∧ preq < Pure.MMAP_THRESHOLD ∧
    sc < pSc ∧ pSc ≤ 23 ∧
    Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc ∧
    preq + 4 ≤ Pure.sizeClassStride pSc ∧
    Pure.sizeClassStride pSc ≤ 2048 ∧
    Pure.sizeClassStride pSc - 4 < 4096 ∧
    16 ≤ Pure.sizeClassStride pSc ∧
    12 + cnt * Pure.sizeClassStride sc ≤ Pure.sizeClassStride pSc - 4 := by
  intro prod preq pSc
  have hMod16 : prod % 16 = 0 := by
    dsimp only [prod, Pure.sizeClassStride, Pure.UNIT]
    rw [← Nat.mul_assoc]; exact Nat.mul_mod_left _ 16
  have hProdLe : prod ≤ 2032 := by dsimp only [prod]; omega
  have hPreqLt : preq < Pure.MMAP_THRESHOLD := by
    dsimp only [preq, Pure.MMAP_THRESHOLD]; omega
  obtain ⟨hLt, hP23, hDep⟩ := Pure.allocSlotMaxDepth_rec hsc hcnt2 hcnt32 hfit
  have hStrideGe : preq + 4 ≤ Pure.sizeClassStride pSc := Pure.sizeToClass_stride_ge hPreqLt
  have hPSc48 : pSc < 48 := by dsimp only [pSc, preq, prod]; omega
  have hStrideLo : 16 ≤ Pure.sizeClassStride pSc := (Pure.sizeClassStride_bounds hPSc48).1
  have hStrideHi : Pure.sizeClassStride pSc ≤ 2048 := by
    have hfin : ∀ s : Fin 24, Pure.sizeClassStride s.val ≤ 2048 := by decide
    exact hfin ⟨pSc, by dsimp only [pSc, preq, prod]; omega⟩
  refine ⟨hMod16, hProdLe, hPreqLt, hLt, hP23, hDep, hStrideGe, hStrideHi, by omega, hStrideLo,
    by dsimp only [preq, prod] at hStrideGe; omega⟩

/-- `B89` branch test and quotient shift: for `prod % 16 = 0`, `prod ≤ 2032`,
    `((BitVec.ofNat 64 prod).ule 0x90#64) = decide (prod ≤ 144)` and
    `((BitVec.ofNat 64 prod + 12#64) >>> 4) = BitVec.ofNat 64 (prod / 16)`. -/
public theorem nested_b89_ule_eq {prod : Nat} (hMod16 : prod % 16 = 0) (hLe : prod ≤ 2032) :
    (BitVec.ofNat 64 prod).ule 0x90#64 = decide (prod ≤ 144) ∧
    (BitVec.ofNat 64 prod + 12#64) >>> 4 = BitVec.ofNat 64 (prod / 16) := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.ule_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64)]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : prod + 12 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : prod / 16 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
    omega

/-- `B95` direct size-class fast path: when `prod % 16 = 0` and `prod ≤ 144`,
    `Pure.sizeToClass (prod + 12) = prod / 16`. -/
public theorem nested_b95_sizeToClass_eq {prod : Nat} (hMod16 : prod % 16 = 0) (hLe : prod ≤ 144) :
    Pure.sizeToClass (prod + 12) = prod / 16 := by
  unfold Pure.sizeToClass Pure.sizeToClassFromQ
  have hQ : (prod + 12 + 3) / 16 = prod / 16 := by omega
  have hLe9 : prod / 16 ≤ 9 := by omega
  simp only [hQ, hLe9, ↓reduceIte]

/-- `B90` 8-bit smear (`>>> 1`, `>>> 2`, `>>> 2`, `>>> 4`) + `debruijn32` lookup + 2-step
    `size_classes` refinement computes `Pure.sizeToClass (prod + 12)` for all `10 ≤ prod / 16 ≤ 127`. -/
public theorem nested_b90_smear_eq {prod : Nat} (hMod16 : prod % 16 = 0)
    (hGt : 144 < prod) (hLe : prod ≤ 2032) :
    let q := prod / 16
    let d32 : BitVec 32 := BitVec.ofNat 32 (q + 1)
    let a0 : BitVec 32 := (d32 >>> 2) ||| (d32 >>> 1)
    let a1 : BitVec 32 := (a0 >>> 2) ||| a0
    let a2 : BitVec 32 := (a1 >>> 4) ||| a1
    let p2 : BitVec 32 := (~~~a2) &&& (BitVec.zeroExtend 64 a2 + 1#64).truncate 32
    let dbIdx := ((p2 * 0x076be629#32) >>> 27).toNat
    let k := (Pure.debruijn32Bytes.getD dbIdx 0#8).signExtend 32
    let base32 := (k - 1#32) <<< 2
    let idx1 := (base32 + 1#32).signExtend 64
    let u1 := Pure.sizeClassUnits idx1.toNat
    let step1 := if BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u1 then base32 + 2#32 else base32
    let idx2 := step1.signExtend 64
    let u2 := Pure.sizeClassUnits idx2.toNat
    let res := if BitVec.ofNat 32 (q + 1) > BitVec.ofNat 32 u2 then step1 + 1#32 else step1
    dbIdx < 32 ∧
    idx1.toNat < 48 ∧
    idx2.toNat < 48 ∧
    res = BitVec.ofNat 32 (Pure.sizeToClass (prod + 12)) ∧
    BitVec.zeroExtend 64 res = BitVec.ofNat 64 (Pure.sizeToClass (prod + 12)) := by
  have hQeq : (prod + 12 + 3) / 16 = prod / 16 := by omega
  have hQLo : 10 ≤ prod / 16 := by omega
  have hQHi : prod / 16 < 128 := by omega
  have hScEq : Pure.sizeToClass (prod + 12) = Pure.sizeToClassFromQ (prod / 16) := by
    unfold Pure.sizeToClass; rw [hQeq]
  rw [hScEq]
  have hfin : ∀ q : Fin 128, 10 ≤ q.val →
      let d32 : BitVec 32 := BitVec.ofNat 32 (q.val + 1)
      let a0 : BitVec 32 := (d32 >>> 2) ||| (d32 >>> 1)
      let a1 : BitVec 32 := (a0 >>> 2) ||| a0
      let a2 : BitVec 32 := (a1 >>> 4) ||| a1
      let p2 : BitVec 32 := (~~~a2) &&& (BitVec.zeroExtend 64 a2 + 1#64).truncate 32
      let dbIdx := ((p2 * 0x076be629#32) >>> 27).toNat
      let k := (Pure.debruijn32Bytes.getD dbIdx 0#8).signExtend 32
      let base32 := (k - 1#32) <<< 2
      let idx1 := (base32 + 1#32).signExtend 64
      let u1 := Pure.sizeClassUnits idx1.toNat
      let step1 := if BitVec.ofNat 32 (q.val + 1) > BitVec.ofNat 32 u1 then base32 + 2#32 else base32
      let idx2 := step1.signExtend 64
      let u2 := Pure.sizeClassUnits idx2.toNat
      let res := if BitVec.ofNat 32 (q.val + 1) > BitVec.ofNat 32 u2 then step1 + 1#32 else step1
      dbIdx < 32 ∧ idx1.toNat < 48 ∧ idx2.toNat < 48 ∧
      res = BitVec.ofNat 32 (Pure.sizeToClassFromQ q.val) ∧
      BitVec.zeroExtend 64 res = BitVec.ofNat 64 (Pure.sizeToClassFromQ q.val) := by
    decide
  exact hfin ⟨prod / 16, hQHi⟩ hQLo

/-- `B92` parent request byte computation: `(size_classes[pSc] << 4) - 4 = sizeClassStride pSc - 4`. -/
public theorem nested_b92_parentReq_eq {pSc : Nat} (hpSc : pSc ≤ 23) :
    let u16 := BitVec.ofNat 16 (Pure.sizeClassUnits pSc)
    let r32 := (BitVec.zeroExtend 32 u16 <<< 4) - 4#32
    r32 = BitVec.ofNat 32 (Pure.sizeClassStride pSc - 4) ∧
    BitVec.signExtend 64 r32 = BitVec.ofNat 64 (Pure.sizeClassStride pSc - 4) := by
  have hfin : ∀ s : Fin 24,
      let u16 := BitVec.ofNat 16 (Pure.sizeClassUnits s.val)
      let r32 := (BitVec.zeroExtend 32 u16 <<< 4) - 4#32
      r32 = BitVec.ofNat 32 (Pure.sizeClassStride s.val - 4) ∧
      BitVec.signExtend 64 r32 = BitVec.ofNat 64 (Pure.sizeClassStride s.val - 4) := by
    decide
  exact hfin ⟨pSc, by omega⟩

/-! ## 2. Unified Recursive Budget Transition (`B91`) -/

/-- Exact budget transition across `__malloc_alloc_meta` + recursive `alloc_slot(pSc, preq)`:
    - If `fastMeta = false` and `alloc_meta` took the zero-cost fast path (`Δphys = 0`, `Δslots = 0`),
      recurse with `fastMeta' = false`;
    - If `fastMeta = false` and `alloc_meta` took the slow path (`Δphys ≤ 16384`, `Δslots ≤ 10`,
      `initDone = 1`, `availMetaCount = 100`), switch to `fastMeta' = true`;
    - If `fastMeta = true`, `alloc_meta` MUST take the fast path (`availMetaCount1 ≥ maxDepth sc ≥
      maxDepth pSc + 1`), so recurse with `fastMeta' = true`. -/
public theorem nested_rec_budget_step
    {fastMeta : Bool} {sc pSc cnt req physAvail slotsAvail phys1 slots1 : Nat}
    {st0 st1 : Pure.MallocngState}
    (hSc : sc < 48) (hCnt2 : 2 ≤ cnt) (hCnt32 : cnt ≤ 32)
    (hFit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hpScEq : pSc = Pure.sizeToClass (cnt * Pure.sizeClassStride sc + 12))
    (hPre0 : AllocSlotBudgetPre fastMeta sc req physAvail slotsAvail st0)
    (hMetaBud :
      (phys1 = physAvail ∧ slots1 = slotsAvail ∧
        (st0.initDone = 1 → st1.initDone = 1) ∧
        st0.availMetaCount - 1 ≤ st1.availMetaCount) ∨
      (st0.initDone = 0 ∨ st0.availMetaCount = 0 ∧ st0.freeMetaRing = []) ∧
        physAvail - 16384 ≤ phys1 ∧ slotsAvail - 10 ≤ slots1 ∧
        st1.initDone = 1 ∧ st1.availMetaCount = 100) :
    let preq := cnt * Pure.sizeClassStride sc + 12
    ∃ fastMeta' : Bool,
      AllocSlotBudgetPre fastMeta' pSc preq phys1 slots1 st1 ∧
      ∀ physRem slotsRem : Nat,
        AllocSlotBudgetPost fastMeta' pSc preq phys1 slots1 physRem slotsRem →
        AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem := by
  intro preq
  obtain ⟨hLt, hP23, hDep⟩ := Pure.allocSlotMaxDepth_rec hSc hCnt2 hCnt32 hFit
  obtain ⟨hPhysRec, _⟩ := Pure.allocSlotPhysNeed_rec (req := req) hSc hCnt2 hCnt32 hFit
  rw [← hpScEq] at hLt hP23 hDep hPhysRec
  have hSc24 : sc ≤ 24 := by omega
  have hP24 : pSc ≤ 24 := by omega
  have hNeedSc : Pure.allocSlotPhysNeed sc req = 94208 + 4096 * Pure.allocSlotMaxDepth sc := by
    unfold Pure.allocSlotPhysNeed; simp [hSc24]
  have hDepLe6 : Pure.allocSlotMaxDepth pSc ≤ 6 := Pure.allocSlotMaxDepth_le_6 pSc
  have hPhysRec' : Pure.allocSlotPhysNeed pSc preq + 4096 ≤ Pure.allocSlotPhysNeed sc req := hPhysRec
  cases fastMeta with
  | false =>
    simp only [AllocSlotBudgetPre, Bool.false_eq_true, ↓reduceIte] at hPre0
    obtain ⟨hPPre, hSPre⟩ := hPre0
    rcases hMetaBud with ⟨hP1, hS1, _, _⟩ | ⟨_, hP1, hS1, hInit1, hCnt1⟩
    · refine ⟨false, ?_, ?_⟩
      · simp only [AllocSlotBudgetPre, Bool.false_eq_true, ↓reduceIte]
        generalize Pure.allocSlotPhysNeed sc req = nSc at hPPre hPhysRec'
        generalize Pure.allocSlotPhysNeed pSc preq = nP at hPhysRec' ⊢
        exact ⟨by omega, by omega⟩
      · intro physRem slotsRem hPost
        simp only [AllocSlotBudgetPost, Bool.false_eq_true, ↓reduceIte] at hPost ⊢
        obtain ⟨hPR, hSR⟩ := hPost
        generalize Pure.allocSlotPhysNeed sc req = nSc at hPhysRec' ⊢
        generalize Pure.allocSlotPhysNeed pSc preq = nP at hPhysRec' hPR
        exact ⟨by omega, by omega⟩
    · refine ⟨true, ?_, ?_⟩
      · simp only [AllocSlotBudgetPre, ↓reduceIte]
        generalize Pure.allocSlotMaxDepth sc = dSc at hDep hNeedSc
        generalize Pure.allocSlotMaxDepth pSc = dP at hDep hDepLe6 ⊢
        generalize Pure.allocSlotPhysNeed sc req = nSc at hNeedSc hPPre
        exact ⟨hP24, hInit1, by omega, by omega, by omega⟩
      · intro physRem slotsRem hPost
        simp only [AllocSlotBudgetPost, Bool.false_eq_true, ↓reduceIte] at hPost ⊢
        obtain ⟨hPR, hSR⟩ := hPost
        generalize Pure.allocSlotMaxDepth sc = dSc at hNeedSc
        generalize Pure.allocSlotPhysNeed sc req = nSc at hNeedSc ⊢
        exact ⟨by omega, by omega⟩
  | true =>
    simp only [AllocSlotBudgetPre, ↓reduceIte] at hPre0
    obtain ⟨_, hInit0, hCnt0, hP0, hS0⟩ := hPre0
    rcases hMetaBud with ⟨hP1, hS1, hInit1, hCnt1⟩ | ⟨hSlowCond, _⟩
    · refine ⟨true, ?_, ?_⟩
      · simp only [AllocSlotBudgetPre, ↓reduceIte]
        generalize Pure.allocSlotMaxDepth sc = dSc at hDep hCnt0
        generalize Pure.allocSlotMaxDepth pSc = dP at hDep ⊢
        exact ⟨hP24, hInit1 hInit0, by omega, by omega, by omega⟩
      · intro physRem slotsRem hPost
        simp only [AllocSlotBudgetPost, ↓reduceIte] at hPost ⊢
        obtain ⟨hPR, hSR⟩ := hPost
        rw [hP1] at hPR; rw [hS1] at hSR
        exact ⟨hPR, hSR⟩
    · exfalso
      rcases hSlowCond with h0 | ⟨h0, _⟩
      · exact absurd hInit0 (by omega)
      · generalize Pure.allocSlotMaxDepth sc = dSc at hCnt0; exact absurd h0 (by omega)

/-! ## 3. Inline `enframe` Spatial Packing for `.nestedGroup` (`B99..B112`, `B115`) -/

/-- Overwriting `p[-3]` with `(ibByte & 0x1f) | 0xc0` turns an `enframe` in-band header into the
    exact `nestedSlotPrefixSep` in-band header (`[0#8, (pIdx % 32) | 0xc0, totalOff_lo, totalOff_hi]`). -/
public theorem nested_b112_hdr_byte {pIdx remSlack : Nat} (hpIdx : pIdx < 32) :
    let ibByte := Pure.ibHdrByte pIdx remSlack
    (((BitVec.zeroExtend 32 ibByte) &&& 0x1f#32) ||| 0xffffffc0#32).truncate 8 =
      (BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8) := by
  dsimp only [Pure.ibHdrByte]
  have hMod : pIdx % 32 = pIdx := Nat.mod_eq_of_lt hpIdx
  have hTagLt : Pure.ibHdrTag5 remSlack < 8 := by
    unfold Pure.ibHdrTag5
    split
    · omega
    · split <;> omega
  rw [hMod]
  have hfin : ∀ (i : Fin 32) (t : Fin 8),
      (((BitVec.zeroExtend 32 (BitVec.ofNat 8 (i.val ||| (t.val <<< 5)))) &&& 0x1f#32) |||
        0xffffffc0#32).truncate 8 =
        (BitVec.ofNat 8 i.val ||| 0xc0#8) := by decide
  exact hfin ⟨pIdx, hpIdx⟩ ⟨Pure.ibHdrTag5 remSlack, hTagLt⟩

/-- Pack the `B108..B112` in-band & outer-prefix header writes into `nestedSlotPrefixSep`. -/
public theorem nested_pack_prefix (slot : BitVec 64) (pIdx baseOffUnits offUnits : Nat) :
    let p := slot + BitVec.ofNat 64 (Pure.UNIT * offUnits)
    let totalOff := baseOffUnits + offUnits
    ((if offUnits == 0 then X86.emp
      else X86.ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           X86.ptsToUninit slot (Pure.UNIT * offUnits - 4)) ∗
     X86.ptsTo (p - 4#64) .full [0#8] ∗
     X86.ptsTo (p - 3#64) .full [BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8] ∗
     X86.ptsTo (p - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff))) =
    nestedSlotPrefixSep slot pIdx baseOffUnits offUnits := by
  intro p totalOff
  have hIb :
      (X86.ptsTo (p - 4#64) .full [0#8] ∗
       X86.ptsTo (p - 3#64) .full [BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8] ∗
       X86.ptsTo (p - 2#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff))) =
      X86.ptsTo (p - 4#64) .full
        ([0#8, BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) := by
    have h12 : ([0#8, BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) =
        [0#8] ++ ([BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) := rfl
    rw [h12, X86.ptsTo_append (by simp [AsmCore.leBytes16]),
        X86.ptsTo_append (by simp [AsmCore.leBytes16])]
    have ha1 : p - 4#64 + BitVec.ofNat 64 [0#8].length = p - 3#64 := by
      simp only [List.length_singleton]; bv_omega
    have ha2 : p - 3#64 + BitVec.ofNat 64 [BitVec.ofNat 8 (pIdx % 32) ||| 0xc0#8].length = p - 2#64 := by
      simp only [List.length_singleton]; bv_omega
    rw [ha1, ha2]
  unfold nestedSlotPrefixSep
  by_cases h0 : offUnits = 0
  · subst h0
    have hpEq : p = slot := by dsimp only [p, Pure.UNIT]; bv_omega
    simp only [beq_self_eq_true, ↓reduceIte, X86.emp_sepConj]
    rw [← hpEq]
    exact hIb
  · have hNe : (offUnits == 0) = false := beq_false_of_ne h0
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    rw [hIb]
    dsimp only [p, totalOff]
    sep_perm

/-- `B112` atomic `and` on `m->flags` (`m + 32`) followed by `B83` 16-bit flags RMW produces
    `Pure.packMetaFlags lastIdx true sc 0` from arbitrary initialized `oldFlags : BitVec 64`. -/
public theorem packMetaFlags_nested_eq {lastIdx sc : Nat} (hLast : lastIdx < 32) (hSc : sc < 48)
    (oldFlags : BitVec 64) :
    let w1 := oldFlags &&& 0xfff#64
    let lo16 := (((BitVec.ofNat 32 sc &&& 0x3f#32) <<< 6#32) |||
        ((BitVec.ofNat 32 lastIdx &&& 0x1f#32) ||| 0x20#32) |||
        ((w1.truncate 16 &&& 0xf000#16).zeroExtend 32)).truncate 16
    (w1 &&& 0xffffffffffff0000#64) ||| lo16.zeroExtend 64 =
      Pure.packMetaFlags lastIdx true sc 0 := by
  have hW1 : oldFlags &&& 0xfff#64 =
      ((BitVec.ofNat 64 (0 * 4096) &&& 0xfffffffffffff000#64) |||
        ((oldFlags.truncate 32 &&& 0xfff#32).zeroExtend 64)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Nat.zero_mul, BitVec.zero_and, BitVec.zero_or,
      BitVec.getLsbD_and, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      hi, decide_true, Bool.true_and]
    by_cases h12 : i < 12
    · have h32 : i < 32 := by omega
      have hm64 : (0xfff#64 : BitVec 64).getLsbD i = true :=
        (by decide : ∀ j : Fin 12, (0xfff#64 : BitVec 64).getLsbD j.val = true) ⟨i, h12⟩
      have hm32 : (0xfff#32 : BitVec 32).getLsbD i = true :=
        (by decide : ∀ j : Fin 12, (0xfff#32 : BitVec 32).getLsbD j.val = true) ⟨i, h12⟩
      rw [hm64, hm32]
      simp [h32]
    · have hm64 : (0xfff#64 : BitVec 64).getLsbD i = false :=
        (by decide : ∀ j : Fin 64, ¬ (j.val < 12) → (0xfff#64 : BitVec 64).getLsbD j.val = false) ⟨i, hi⟩ h12
      by_cases h32 : i < 32
      · have hm32 : (0xfff#32 : BitVec 32).getLsbD i = false :=
          (by decide : ∀ j : Fin 32, ¬ (j.val < 12) → (0xfff#32 : BitVec 32).getLsbD j.val = false) ⟨i, h32⟩ h12
        rw [hm64, hm32]
        simp [h32]
      · simp [h32, hm64]
  have hRoot := packMetaFlags_rootMmap_eq hLast hSc (mapPages := 0) (by decide) oldFlags
  dsimp only at hRoot ⊢
  rw [hW1]; exact hRoot

/-- `B109..B112` byte-3 update helper: `(b3 &&& 0x1f) + (remOff << 5)` equals `Pure.ibHdrByte pIdx remSlack`
    in both `B111` (`remOff = 5`, `0xffffffa0`) and `B115` (`remOff = remSlack ≤ 4`) and `B109` (`remSlack = 0`). -/
public theorem enframe_b112_ibByte_zero (pIdx : Nat) (hpIdx : pIdx < 32) :
    (((BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 &&& 0x1f#32) + 0#32).truncate 8 =
      Pure.ibHdrByte pIdx 0 := by
  have hfin : ∀ i : Fin 32,
      (((BitVec.ofNat 8 (i.val % 32) &&& 0x1f#8).zeroExtend 32 &&& 0x1f#32) + 0#32).truncate 8 =
        Pure.ibHdrByte i.val 0 := by decide
  exact hfin ⟨pIdx, hpIdx⟩

public theorem enframe_b112_ibByte_small (pIdx remSlack : Nat) (hpIdx : pIdx < 32)
    (hPos : 0 < remSlack) (hLe4 : remSlack ≤ 4) :
    (((BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 &&& 0x1f#32) +
      (BitVec.ofNat 32 remSlack <<< 5)).truncate 8 =
      Pure.ibHdrByte pIdx remSlack := by
  have hfin : ∀ (i : Fin 32) (r : Fin 5), 0 < r.val →
      (((BitVec.ofNat 8 (i.val % 32) &&& 0x1f#8).zeroExtend 32 &&& 0x1f#32) +
        (BitVec.ofNat 32 r.val <<< 5)).truncate 8 =
        Pure.ibHdrByte i.val r.val := by decide
  exact hfin ⟨pIdx, hpIdx⟩ ⟨remSlack, by omega⟩ hPos

public theorem enframe_b112_ibByte_large (pIdx remSlack : Nat) (hpIdx : pIdx < 32)
    (hGe5 : 5 ≤ remSlack) :
    (((BitVec.ofNat 8 (pIdx % 32) &&& 0x1f#8).zeroExtend 32 &&& 0x1f#32) +
      0xffffffa0#32).truncate 8 =
      Pure.ibHdrByte pIdx remSlack := by
  dsimp only [Pure.ibHdrByte, Pure.ibHdrTag5]
  simp only [show (remSlack == 0) = false from beq_false_of_ne (by omega),
    Bool.false_eq_true, show ¬ (remSlack ≤ 4) by omega, ↓reduceIte]
  have hfin : ∀ i : Fin 32,
      (((BitVec.ofNat 8 (i.val % 32) &&& 0x1f#8).zeroExtend 32 &&& 0x1f#32) +
        0xffffffa0#32).truncate 8 =
        BitVec.ofNat 8 ((i.val % 32) ||| (5 <<< 5)) := by decide
  exact hfin ⟨pIdx, hpIdx⟩

/-! ## 4. Child-Slot Canary Loop (`B113`) & Exact-Fit End-Canary Borrowing -/

/-- Split the carved `parentReq`-byte child buffer `[childAddr .. childAddr + parentReq)` into
    header cells (`meta`, `active_idx`, 3-byte pad), `cnt` slot buffers, and the remaining tail. -/
public theorem nested_child_body_split (childAddr : BitVec 64) {cnt stride parentReq : Nat}
    (hFit : 12 + cnt * stride ≤ parentReq) (hReq64 : parentReq ≤ 2 ^ 64) :
    X86.ptsToUninit childAddr parentReq =
      (X86.ptsToUninit childAddr 8 ∗
       X86.ptsToUninit (childAddr + 8#64) 1 ∗
       X86.ptsToUninit (childAddr + 9#64) 3 ∗
       X86.ptsToUninit (childAddr + BitVec.ofNat 64 (12 + 0 * stride)) (cnt * stride) ∗
       X86.ptsToUninit (childAddr + BitVec.ofNat 64 (12 + cnt * stride))
         (parentReq - (12 + cnt * stride))) := by
  have h1 := X86.ptsToUninit_add (addr := childAddr) (n := 8) (m := parentReq - 8) (by omega)
  have h2 := X86.ptsToUninit_add (addr := childAddr + 8#64) (n := 1) (m := parentReq - 9) (by omega)
  have h3 := X86.ptsToUninit_add (addr := childAddr + 9#64) (n := 3) (m := parentReq - 12) (by omega)
  have h4 := X86.ptsToUninit_add (addr := childAddr + 12#64) (n := cnt * stride)
    (m := parentReq - (12 + cnt * stride)) (by omega)
  have ha9 : childAddr + 8#64 + 1#64 = childAddr + 9#64 := by bv_omega
  have ha12 : childAddr + 9#64 + 3#64 = childAddr + 12#64 := by bv_omega
  have haEnd : (childAddr + 12#64) + BitVec.ofNat 64 (cnt * stride) =
      childAddr + BitVec.ofNat 64 (12 + cnt * stride) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h12z : childAddr + BitVec.ofNat 64 (12 + 0 * stride) = childAddr + 12#64 := by
    simp only [Nat.zero_mul, Nat.add_zero]
  rw [ha9] at h2; rw [ha12] at h3; rw [haEnd] at h4; rw [h12z]
  have hp1 : parentReq = 8 + (parentReq - 8) := by omega
  have hp2 : parentReq - 8 = 1 + (parentReq - 9) := by omega
  have hp3 : parentReq - 9 = 3 + (parentReq - 12) := by omega
  have hp4 : parentReq - 12 = cnt * stride + (parentReq - (12 + cnt * stride)) := by omega
  conv => lhs; rw [hp1]
  rw [h1]
  conv => lhs; arg 2; rw [hp2]
  rw [h2]
  conv => lhs; arg 2; arg 2; rw [hp3]
  rw [h3]
  conv => lhs; arg 2; arg 2; arg 2; rw [hp4]
  rw [h4]

/-- One iteration of the `B113` child-slot canary loop (`i < cnt`): splits the next `stride`-byte
    uninit chunk into its leading 1-byte canary cell (`childAddr + 12 + i * stride`) and remaining
    `(stride - 1)`-byte uninit slot body, and packs after writing `0#8` into `SlotAt childG i (.free none)`. -/
public theorem nested_slot_uninit_split (childG : Pure.GroupDesc) {i rem : Nat}
    (hStr4 : 4 ≤ childG.stride) (hFit : (rem + 1) * childG.stride ≤ 2 ^ 64) :
    let off := 12 + i * childG.stride
    X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 off) ((rem + 1) * childG.stride) =
      (X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 off) 1 ∗
       X86.ptsToUninit (childG.slotAddr i - 3#64) (childG.stride - 1) ∗
       X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride))
         (rem * childG.stride)) := by
  intro off
  have hMul : (rem + 1) * childG.stride = childG.stride + rem * childG.stride := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have h1 := X86.ptsToUninit_add (addr := childG.groupAddr + BitVec.ofNat 64 off)
    (n := childG.stride) (m := rem * childG.stride) (by omega)
  have h2 := X86.ptsToUninit_add (addr := childG.groupAddr + BitVec.ofNat 64 off)
    (n := 1) (m := childG.stride - 1) (by omega)
  have haNext : (childG.groupAddr + BitVec.ofNat 64 off) + BitVec.ofNat 64 childG.stride =
      childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride) := by
    dsimp only [off]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
  have haBody : (childG.groupAddr + BitVec.ofNat 64 off) + 1#64 = childG.slotAddr i - 3#64 := by
    dsimp only [off, Pure.GroupDesc.slotAddr]
    have h16 : (16 : Nat) + i * childG.stride = (12 + i * childG.stride) + 4 := by omega
    rw [h16, BitVec.ofNat_add]
    bv_omega
  rw [haNext] at h1
  change X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 off) (1 + (childG.stride - 1)) =
    (X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 off) 1 ∗
     X86.ptsToUninit ((childG.groupAddr + BitVec.ofNat 64 off) + 1#64) (childG.stride - 1)) at h2
  rw [haBody] at h2
  rw [hMul, h1]
  have hs1 : childG.stride = 1 + (childG.stride - 1) := by omega
  conv => lhs; arg 1; rw [hs1]
  rw [h2, X86.sepConj_assoc]

/-- Pack one zeroed canary byte + `(stride - 1)` uninit bytes into `SlotAt childG i (.free none)`. -/
public theorem nested_slot_pack_free (childG : Pure.GroupDesc) (i : Nat) :
    (X86.ptsTo (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)) .full [0#8] ∗
     X86.ptsToUninit (childG.slotAddr i - 3#64) (childG.stride - 1)) =
    SlotAt childG i (.free none) := by
  unfold SlotAt X86.ptsToU8
  dsimp only
  have hAddr : childG.slotAddr i - 4#64 =
      childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride) := by
    unfold Pure.GroupDesc.slotAddr
    have h16 : (16 : Nat) + i * childG.stride = (12 + i * childG.stride) + 4 := by omega
    rw [h16, BitVec.ofNat_add]; bv_omega
  rw [hAddr]

/-- Helper: extract the leading `0#8` byte of `activeSlotSuffixSep pEnd slotEnd remSlack` when
    `0 < remSlack` and `pEnd + remSlack = slotEnd`. -/
public theorem activeSlotSuffixSep_lead_zero (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (hPos : 0 < remSlack) (hEnd : pEnd + BitVec.ofNat 64 remSlack = slotEnd) :
    ∃ F : X86.SepProp,
      activeSlotSuffixSep pEnd slotEnd remSlack = (X86.ptsToU8 pEnd .full 0#8 ∗ F) := by
  unfold activeSlotSuffixSep
  have hNe0 : (remSlack == 0) = false := beq_false_of_ne (by omega)
  simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : remSlack ≤ 4
  · simp only [h4, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h4, ↓reduceIte]
    by_cases h5 : remSlack = 5
    · subst h5
      simp only [beq_self_eq_true, ↓reduceIte]
      have hAddr : slotEnd - 5#64 = pEnd := by rw [← hEnd]; bv_omega
      rw [hAddr, X86.ptsTo_append (by simp [AsmCore.leBytes32])]
      exact ⟨_, rfl⟩
    · have hNe5 : (remSlack == 5) = false := beq_false_of_ne h5
      simp only [hNe5, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩

/-- Exact-fit end-canary borrow for `B113` at `i = cnt`: when `12 + cnt * childG.stride = parentReq`,
    the end-canary address `childAddr + parentReq` ALREADY holds `0#8` inside the updated parent
    group `pg'` + remaining live groups `st3.groups \ {pg}` (either as the leading byte of
    `pg'`'s `activeSlotSuffixSep` when `0 < remSlack`, or via `slotEndCanary_extract` when
    `remSlack = 0`). -/
public theorem nested_endCanary_exact_borrow {vg : VaGranularity} {st3 : Pure.MallocngState}
    {pPos pIdx pOff parentReq cgid : Nat}
    (hInv3 : Pure.MallocngStateInv st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdx : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup cgid parentReq pOff) }
    let childEnd := pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff) + BitVec.ofNat 64 parentReq
    ∃ Rest : X86.SepProp,
      sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') =
        (X86.ptsToU8 childEnd .full 0#8 ∗ Rest) := by
  intro pg pg' childEnd
  have hpPos' : pPos < (st3.groups.set pPos pg').length := by simp [hpPos]
  rw [sepList_extract (GroupAt x86VmResources vg) (st3.groups.set pPos pg') pPos hpPos']
  have hGet' : (st3.groups.set pPos pg')[pPos]'hpPos' = pg' := by simp
  have hTake' : (st3.groups.set pPos pg').take pPos = st3.groups.take pPos := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    have hlt : k < pPos := by simp at hk1; omega
    simp [List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hlt)]
  have hDrop' : (st3.groups.set pPos pg').drop (pPos + 1) = st3.groups.drop (pPos + 1) := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    have hne : pPos ≠ pPos + 1 + k := by omega
    simp [List.getElem_drop, List.getElem_set_ne hne]
  rw [hGet', hTake', hDrop']
  have hpIdx' : pIdx < pg'.slots.length := by simpa [pg'] using hpIdx
  rw [groupAt_extract_slot (vm := x86VmResources) (vg := vg) hpIdx']
  have hSlGet' : pg'.slots[pIdx]'hpIdx' = .nestedGroup cgid parentReq pOff := by simp [pg']
  rw [hSlGet']
  have hSlotSame : ∀ j s, SlotAt pg' j s = SlotAt pg j s := fun _ _ => rfl
  have hFnEq : (fun p : Pure.SlotStatus × Nat => SlotAt pg' p.2 p.1) =
      (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1) := funext fun _ => rfl
  have hTkZ : pg'.slots.zipIdx.take pIdx = pg.slots.zipIdx.take pIdx := by
    apply List.ext_getElem (by simp [pg'])
    intro k hk1 _
    have hlt : k < pIdx := by simp [pg'] at hk1; omega
    simp [pg', List.getElem_take, List.getElem_zipIdx, List.getElem_set_ne (Nat.ne_of_gt hlt)]
  have hDrZ : pg'.slots.zipIdx.drop (pIdx + 1) = pg.slots.zipIdx.drop (pIdx + 1) := by
    apply List.ext_getElem (by simp [pg'])
    intro k hk1 _
    have hne : pIdx ≠ pIdx + 1 + k := by omega
    simp [pg', List.getElem_drop, List.getElem_zipIdx, List.getElem_set_ne hne]
  have hChildEndEq : pg.slotAddr pIdx + BitVec.ofNat 64 (Pure.UNIT * pOff + parentReq) = childEnd := by
    dsimp only [childEnd, Pure.UNIT]; rw [BitVec.ofNat_add, BitVec.add_assoc]
  let remSlack := (pg.stride - Pure.IB) - (Pure.UNIT * pOff + parentReq)
  have hMulPg : (pIdx + 1) * pg.stride = pIdx * pg.stride + pg.stride := by
    rw [Nat.add_mul, Nat.one_mul]
  by_cases hRem : 0 < remSlack
  · have hEndSlack : childEnd + BitVec.ofNat 64 remSlack = pg.slotEndAddr pIdx := by
      rw [← hChildEndEq]
      unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; dsimp only [remSlack, Pure.UNIT, Pure.IB] at *; omega
    obtain ⟨Fsuf, hSuf⟩ := activeSlotSuffixSep_lead_zero childEnd (pg.slotEndAddr pIdx) hRem hEndSlack
    have hSlUnfold : SlotAt pg' pIdx (.nestedGroup cgid parentReq pOff) =
        (nestedSlotPrefixSep (pg.slotAddr pIdx) pIdx (pIdx * (pg.stride / 16)) pOff ∗
         activeSlotSuffixSep childEnd (pg.slotEndAddr pIdx) remSlack) := by
      rw [hSlotSame]; unfold SlotAt; dsimp only; rw [hChildEndEq]
    rw [hSlUnfold, hSuf]
    exact ⟨_, by sep_perm⟩
  · have hEndEq : childEnd = pg.slotEndAddr pIdx := by
      have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
      rw [← hChildEndEq]
      unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; dsimp only [remSlack, Pure.UNIT, Pure.IB] at *; omega
    obtain ⟨RestCan, hCan⟩ := slotEndCanary_extract (vm := x86VmResources) (vg := vg) hInv3 hpPos hpIdx
    rw [hFnEq, hTkZ, hDrZ]
    have hPgFields : pg'.groupAddr = pg.groupAddr ∧ pg'.metaAddr = pg.metaAddr ∧
        GroupActiveIdxAt pg' = GroupActiveIdxAt pg ∧ pg'.lastIdx = pg.lastIdx ∧ pg'.mapPages = pg.mapPages ∧
        pg'.stride = pg.stride ∧ pg'.physBytes = pg.physBytes ∧ pg'.nestedBytes = pg.nestedBytes ∧
        pg'.slotEndAddr pg.lastIdx = pg.slotEndAddr pg.lastIdx :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hPgFields.1, hPgFields.2.1, hPgFields.2.2.1, hPgFields.2.2.2.1, hPgFields.2.2.2.2.1,
        hPgFields.2.2.2.2.2.1, hPgFields.2.2.2.2.2.2.1, hPgFields.2.2.2.2.2.2.2.1,
        hPgFields.2.2.2.2.2.2.2.2]
    have hPull :
        ((SlotAt pg' pIdx (.nestedGroup cgid parentReq pOff) ∗
          (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
           GroupActiveIdxAt pg ∗
           X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
           sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
             (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
           (if 0 < pg.mapPages then
              X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
              X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
              x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
              x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
            else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
              X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
              X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
                (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
            else X86.emp))) ∗
         sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1))) =
        ((sepList (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1)
            (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
          (if 0 < pg.mapPages then
             X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
             X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
               (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
             x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
             x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
           else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
             X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
             X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
               (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
           else X86.emp) ∗
          sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1))) ∗
         SlotAt pg' pIdx (.nestedGroup cgid parentReq pOff) ∗
         X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
         GroupActiveIdxAt pg ∗
         X86.ptsToUninit (pg.groupAddr + 9#64) 3) := by sep_perm
    rw [hPull, hCan, ← hEndEq]
    exact ⟨_, by sep_perm⟩

/-- Reassemble `GroupAt x86VmResources vg childG` for a nested child group (`childG.mapPages = 0`)
    in the strict-interior case (`12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes`). -/
public theorem nested_groupAt_of_parts_lt {vg : VaGranularity} (childG : Pure.GroupDesc)
    (hMap0 : childG.mapPages = 0)
    (hLt : 12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes) :
    let endCan := childG.slotEndAddr childG.lastIdx
    let usedBytes := 13 + (childG.lastIdx + 1) * childG.stride
    (X86.ptsTo childG.groupAddr .full (AsmCore.leBytes64 childG.metaAddr) ∗
     GroupActiveIdxAt childG ∗
     X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
     sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx ∗
     X86.ptsTo endCan .full [0#8] ∗
     X86.ptsToUninit (childG.groupAddr + BitVec.ofNat 64 usedBytes)
       (childG.nestedBytes - usedBytes)) =
    GroupAt x86VmResources vg childG := by
  unfold GroupAt X86.ptsToU64 X86.ptsToU8
  simp only [hMap0, Nat.lt_irrefl, ↓reduceIte, hLt]

/-- Reassemble `GroupAt x86VmResources vg childG` for an exact-fit nested child group
    (`childG.mapPages = 0` and `¬ (12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes)`). -/
public theorem nested_groupAt_of_parts_eq {vg : VaGranularity} (childG : Pure.GroupDesc)
    (hMap0 : childG.mapPages = 0)
    (hNotLt : ¬ (12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes)) :
    (X86.ptsTo childG.groupAddr .full (AsmCore.leBytes64 childG.metaAddr) ∗
     GroupActiveIdxAt childG ∗
     X86.ptsToUninit (childG.groupAddr + 9#64) 3 ∗
     sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt childG p.2 p.1) childG.slots.zipIdx) =
    GroupAt x86VmResources vg childG := by
  unfold GroupAt X86.ptsToU64
  simp only [hMap0, Nat.lt_irrefl, ↓reduceIte, hNotLt, X86.sepConj_emp]

/-- Update `pg` in `sepList (GroupAt x86VmResources vg) st3.groups` when replacing slot `pIdx`
    with `.nestedGroup cgid parentReq pOff` (and updating `availMask`). -/
public theorem sepList_groupAt_set_nested {vg : VaGranularity} {st3 : Pure.MallocngState}
    {pPos pIdx pOff parentReq cgid : Nat}
    (hpPos : pPos < st3.groups.length)
    (hpIdx : pIdx < (st3.groups[pPos]'hpPos).slots.length) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup cgid parentReq pOff) }
    (SlotAt pg pIdx (.nestedGroup cgid parentReq pOff) ∗
     (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
      GroupActiveIdxAt pg ∗
      X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
      sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
        (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
      (if 0 < pg.mapPages then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
         x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
         x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
       else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
         X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
         X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
           (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
       else X86.emp)) ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1))) =
    sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') := by
  intro pg pg'
  have hGrp' : GroupAt x86VmResources vg pg' =
      (SlotAt pg pIdx (.nestedGroup cgid parentReq pOff) ∗
       (X86.ptsToU64 pg.groupAddr .full pg.metaAddr ∗
        GroupActiveIdxAt pg ∗
        X86.ptsToUninit (pg.groupAddr + 9#64) 3 ∗
        sepList (fun (p : Pure.SlotStatus × Nat) => SlotAt pg p.2 p.1)
          (pg.slots.zipIdx.take pIdx ++ pg.slots.zipIdx.drop (pIdx + 1)) ∗
        (if 0 < pg.mapPages then
           X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
           X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
             (pg.physBytes - (13 + (pg.lastIdx + 1) * pg.stride)) ∗
           x86VmResources.anonRange pg.groupAddr pg.physBytes ∗
           x86VmResources.vmaTokenAt vg pg.groupAddr pg.physBytes
         else if 12 + (pg.lastIdx + 1) * pg.stride < pg.nestedBytes then
           X86.ptsToU8 (pg.slotEndAddr pg.lastIdx) .full 0#8 ∗
           X86.ptsToUninit (pg.groupAddr + BitVec.ofNat 64 (13 + (pg.lastIdx + 1) * pg.stride))
             (pg.nestedBytes - (13 + (pg.lastIdx + 1) * pg.stride))
         else X86.emp))) := by
    have hpIdx' : pIdx < pg'.slots.length := by simpa [pg'] using hpIdx
    rw [groupAt_extract_slot (vm := x86VmResources) (vg := vg) hpIdx']
    have hSlGet' : pg'.slots[pIdx]'hpIdx' = .nestedGroup cgid parentReq pOff := by simp [pg']
    rw [hSlGet']
    have hFnEq : (fun p : Pure.SlotStatus × Nat => SlotAt pg' p.2 p.1) =
        (fun p : Pure.SlotStatus × Nat => SlotAt pg p.2 p.1) := funext fun _ => rfl
    have hTkZ : pg'.slots.zipIdx.take pIdx = pg.slots.zipIdx.take pIdx := by
      apply List.ext_getElem (by simp [pg'])
      intro k hk1 _
      have hlt : k < pIdx := by simp [pg'] at hk1; omega
      simp [pg', List.getElem_take, List.getElem_zipIdx, List.getElem_set_ne (Nat.ne_of_gt hlt)]
    have hDrZ : pg'.slots.zipIdx.drop (pIdx + 1) = pg.slots.zipIdx.drop (pIdx + 1) := by
      apply List.ext_getElem (by simp [pg'])
      intro k hk1 _
      have hne : pIdx ≠ pIdx + 1 + k := by omega
      simp [pg', List.getElem_drop, List.getElem_zipIdx, List.getElem_set_ne hne]
    rw [hFnEq, hTkZ, hDrZ]
    have hPgF : pg'.groupAddr = pg.groupAddr ∧ pg'.metaAddr = pg.metaAddr ∧
        GroupActiveIdxAt pg' = GroupActiveIdxAt pg ∧ pg'.lastIdx = pg.lastIdx ∧ pg'.mapPages = pg.mapPages ∧
        pg'.stride = pg.stride ∧ pg'.physBytes = pg.physBytes ∧ pg'.nestedBytes = pg.nestedBytes ∧
        pg'.slotEndAddr pg.lastIdx = pg.slotEndAddr pg.lastIdx ∧
        SlotAt pg' pIdx (.nestedGroup cgid parentReq pOff) =
          SlotAt pg pIdx (.nestedGroup cgid parentReq pOff) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hPgF.1, hPgF.2.1, hPgF.2.2.1, hPgF.2.2.2.1, hPgF.2.2.2.2.1,
        hPgF.2.2.2.2.2.1, hPgF.2.2.2.2.2.2.1, hPgF.2.2.2.2.2.2.2.1,
        hPgF.2.2.2.2.2.2.2.2.1, hPgF.2.2.2.2.2.2.2.2.2]
  rw [← sepList_set (GroupAt x86VmResources vg) st3.groups pPos hpPos pg', hGrp']
  sep_perm

/-! ## 5. `insertNestedGroup` Invariant & Final Pack (`B83 -> B116 -> B36`) -/

private theorem find_metaAddr_set (xs : List Pure.GroupDesc) (idx : Nat) (hIdx : idx < xs.length)
    (g' : Pure.GroupDesc) (hId : g'.groupId = (xs[idx]'hIdx).groupId)
    (hMeta : g'.metaAddr = (xs[idx]'hIdx).metaAddr) (gid : Nat) :
    ((xs.set idx g').find? (fun g => g.groupId == gid)).map Pure.GroupDesc.metaAddr =
      (xs.find? (fun g => g.groupId == gid)).map Pure.GroupDesc.metaAddr := by
  induction xs generalizing idx with
  | nil => simp at hIdx
  | cons x rest ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.find?_cons]
      have hId0 : g'.groupId = x.groupId := hId
      have hMeta0 : g'.metaAddr = x.metaAddr := hMeta
      rw [hId0]
      cases (x.groupId == gid) <;> simp [hMeta0]
    | succ n =>
      simp only [List.set_cons_succ, List.find?_cons]
      cases (x.groupId == gid)
      · exact ih n (Nat.lt_of_succ_lt_succ hIdx) hId hMeta
      · rfl

/-- `activeRingHead` after `Pure.insertNestedGroupState st3 pPos pg' sc childG`:
    class `sc` has head `childG.metaAddr`, and all other classes `k ≠ sc` keep their old head. -/
public theorem activeRingHead_insertNested {st3 : Pure.MallocngState}
    {pPos sc : Nat} {pg' childG : Pure.GroupDesc}
    (hInv3 : Pure.MallocngStateInv st3) (hpPos : pPos < st3.groups.length)
    (hsc : sc < 48)
    (hPgId : pg'.groupId = (st3.groups[pPos]'hpPos).groupId)
    (hPgMeta : pg'.metaAddr = (st3.groups[pPos]'hpPos).metaAddr)
    (hChildId : childG.groupId = st3.nextGroupId) :
    let st' := Pure.insertNestedGroupState st3 pPos pg' sc childG
    activeRingHead st' sc = childG.metaAddr ∧
    ∀ k, k < 48 → k ≠ sc → activeRingHead st' k = activeRingHead st3 k := by
  intro st'
  have hLenR : st3.activeRings.length = 48 := hInv3.2.2.2.2.2.2.2.1
  have hGidsLt : ∀ g ∈ st3.groups, g.groupId < st3.nextGroupId := fun g hg =>
    (hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg).1
  have hFindMeta : ∀ (gid : Nat),
      (((st3.groups.set pPos pg') ++ [childG]).find? (fun g => g.groupId == gid)).map
        Pure.GroupDesc.metaAddr =
      if gid = st3.nextGroupId then some childG.metaAddr
      else (st3.groups.find? (fun g => g.groupId == gid)).map Pure.GroupDesc.metaAddr := by
    intro gid
    have hSetEq := find_metaAddr_set st3.groups pPos hpPos pg' hPgId hPgMeta gid
    rw [List.find?_append]
    by_cases hEqNext : gid = st3.nextGroupId
    · subst hEqNext
      have hNone3 : st3.groups.find? (fun g => g.groupId == st3.nextGroupId) = none := by
        rw [List.find?_eq_none]
        intro g hg
        have hlt := hGidsLt g hg
        simp [Nat.ne_of_lt hlt]
      have hNoneSet : (st3.groups.set pPos pg').find? (fun g => g.groupId == st3.nextGroupId) = none := by
        cases hf : (st3.groups.set pPos pg').find? (fun g => g.groupId == st3.nextGroupId) with
        | none => rfl
        | some gx => rw [hf, hNone3] at hSetEq; simp at hSetEq
      simp [hNoneSet, hChildId]
    · simp only [hEqNext, ↓reduceIte]
      have hNeChild : (childG.groupId == gid) = false := beq_false_of_ne (by rw [hChildId]; exact Ne.symm hEqNext)
      cases hf : (st3.groups.set pPos pg').find? (fun g => g.groupId == gid) with
      | none =>
        rw [hf] at hSetEq
        simp only [Option.or_none, List.find?_cons, hNeChild, List.find?_nil, Option.map_none]
        exact hSetEq
      | some gx =>
        rw [hf] at hSetEq
        simp only [Option.some_or]
        exact hSetEq
  refine ⟨?_, ?_⟩
  · unfold activeRingHead
    dsimp only [st', Pure.insertNestedGroupState]
    have hGetSc : (st3.activeRings.set sc [childG.groupId]).getD sc [] = [childG.groupId] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
    rw [hGetSc]; dsimp only [List.head?]
    have hF := hFindMeta childG.groupId
    rw [hChildId] at hF
    simp only [↓reduceIte] at hF
    cases hf : (st3.groups.set pPos pg' ++ [childG]).find? (fun g => g.groupId == childG.groupId) with
    | none => rw [hChildId] at hf; rw [hf] at hF; simp at hF
    | some g => rw [hChildId] at hf; rw [hf] at hF; simpa using hF
  · intro k hk hne
    unfold activeRingHead
    dsimp only [st', Pure.insertNestedGroupState]
    have hGetK : (st3.activeRings.set sc [childG.groupId]).getD k [] = st3.activeRings.getD k [] := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
    rw [hGetK]
    cases hHd : (st3.activeRings.getD k []).head? with
    | none => rfl
    | some gid =>
      dsimp only
      have hGidMem : gid ∈ st3.activeRings[k]'(by omega) := by
        have hEqD : st3.activeRings.getD k [] = st3.activeRings[k]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hEqD] at hHd
        exact List.mem_of_head? hHd
      have hGidEx : ∃ g ∈ st3.groups, g.groupId = gid := by
        have hR := hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k (by omega)
        obtain ⟨g, hgMem, hgid, _⟩ := hR.2.1 gid hGidMem
        exact ⟨g, hgMem, hgid⟩
      obtain ⟨g0, hg0Mem, hg0Id⟩ := hGidEx
      have hLtNext : gid < st3.nextGroupId := by rw [← hg0Id]; exact hGidsLt g0 hg0Mem
      have hF := hFindMeta gid
      simp only [show gid ≠ st3.nextGroupId by omega, ↓reduceIte] at hF
      cases hf1 : (st3.groups.set pPos pg' ++ [childG]).find? (fun g => g.groupId == gid) with
      | none =>
        cases hf2 : st3.groups.find? (fun g => g.groupId == gid) with
        | none => rfl
        | some _ => rw [hf1, hf2] at hF; simp at hF
      | some g1 =>
        cases hf2 : st3.groups.find? (fun g => g.groupId == gid) with
        | none => rw [hf1, hf2] at hF; simp at hF
        | some g2 => rw [hf1, hf2] at hF; simp only [Option.map_some, Option.some.injEq] at hF; exact hF

/-- `AllocCtx` update for `Pure.insertNestedGroupState st3 pPos pg' sc childG`: updates ONLY
    `ctx.active[sc]` from `0#64` to `childG.metaAddr`. -/
public theorem allocCtx_insertNested_active {pl : LinkPlacement} {st3 : Pure.MallocngState}
    {pPos sc : Nat} {pg' childG : Pure.GroupDesc}
    (hInv3 : Pure.MallocngStateInv st3) (hpPos : pPos < st3.groups.length)
    (hsc : sc < 48)
    (hPgId : pg'.groupId = (st3.groups[pPos]'hpPos).groupId)
    (hPgMeta : pg'.metaAddr = (st3.groups[pPos]'hpPos).metaAddr)
    (hChildId : childG.groupId = st3.nextGroupId) :
    let st' := Pure.insertNestedGroupState st3 pPos pg' sc childG
    let actBase := pl.atomAddr malloc_contextAtomId + 80#64
    ∃ F : X86.SepProp,
      AllocCtx (pl.atomAddr malloc_contextAtomId) st3 =
        (X86.ptsToU64 (actBase + BitVec.ofNat 64 (8 * sc)) .full (activeRingHead st3 sc) ∗ F) ∧
      (X86.ptsToU64 (actBase + BitVec.ofNat 64 (8 * sc)) .full childG.metaAddr ∗ F) =
        AllocCtx (pl.atomAddr malloc_contextAtomId) st' := by
  intro st' actBase
  obtain ⟨hHeadSc, hHeadNe⟩ := activeRingHead_insertNested hInv3 hpPos hsc hPgId hPgMeta hChildId
  obtain ⟨F, hOld, hNew⟩ := NontrivialFree.allocCtx_focus_active_update (pl.atomAddr malloc_contextAtomId) st3 st' hsc
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun k hk hNe => hHeadNe k hk hNe)
  refine ⟨F, hOld, ?_⟩
  rw [← hHeadSc]
  exact hNew

/-- `X86VaBounds` preservation under `Pure.insertNestedGroupState`. -/
public theorem x86VaBounds_insertNestedGroup_mk {st3 : Pure.MallocngState}
    {pPos pIdx pOff sc lastIdx parentReq : Nat} {childMeta : BitVec 64}
    (hInv3 : Pure.MallocngStateInv st3)
    (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdx : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hMetaVa : childMeta.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcFit : 12 + (lastIdx + 1) * Pure.sizeClassStride sc ≤ parentReq)
    (hsc : sc < 48) :
    let pg := st3.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff childMeta sc lastIdx parentReq
    X86VaBounds (Pure.insertNestedGroupState st3 pPos pg' sc childG) := by
  intro pg pg' childG
  refine ⟨hVa3.1, ?_, hVa3.2.2⟩
  intro g hg
  simp only [Pure.insertNestedGroupState, List.mem_append, List.mem_singleton] at hg
  rcases hg with hInSet | rfl
  · obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hInSet
    have hkLen : k < st3.groups.length := by simpa using hk
    by_cases hkp : k = pPos
    · subst hkp
      simp only [List.getElem_set_self] at hgk
      subst hgk
      exact hVa3.2.1 pg (List.getElem_mem hpPos)
    · simp only [List.getElem_set_ne (Ne.symm hkp)] at hgk
      subst hgk
      exact hVa3.2.1 (st3.groups[k]'hkLen) (List.getElem_mem hkLen)
  · have hPgVa := hVa3.2.1 pg (List.getElem_mem hpPos)
    have hPgWf : Pure.GroupWf st3 pg :=
      hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
    rcases hPgWf with ⟨_, _, _, _, _, _, _, _, _, _, _, hmp_pos, _, _, _, _, hPgSlotsLen, _, _, _, _, _, _, _⟩
    have hPgAddrBound : pg.groupAddr.toNat + (13 + (pg.lastIdx + 1) * pg.stride) ≤ X86_USER_VA_LIMIT.toNat := by
      have hB := hPgVa.2
      by_cases hMp : 0 < pg.mapPages
      · simp only [hMp, ↓reduceIte] at hB
        rcases hmp_pos hMp with ⟨_, _, _, hFitPg, _⟩
        have hPhysPg : pg.physBytes = pg.mapPages * 4096 := rfl
        omega
      · simp only [hMp, ↓reduceIte] at hB; exact hB
    have hLim64 : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := X86_USER_VA_LIMIT.isLt
    have hIdxLe : pIdx + 1 ≤ pg.lastIdx + 1 := by
      have : pIdx < pg.slots.length := hpIdx
      omega
    have hMulLe : (pIdx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride :=
      Nat.mul_le_mul_right pg.stride hIdxLe
    have hMulSucc : (pIdx + 1) * pg.stride = pIdx * pg.stride + pg.stride := by
      rw [Nat.add_mul, Nat.one_mul]
    have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
    have hChildGa : childG.groupAddr.toNat = pg.groupAddr.toNat + 16 + pIdx * pg.stride + 16 * pOff := by
      dsimp only [childG, Pure.mkNestedChildGroup, Pure.GroupDesc.slotAddr]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 16 + pIdx * pg.stride < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : pg.groupAddr.toNat + (16 + pIdx * pg.stride) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * pOff < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : pg.groupAddr.toNat + (16 + pIdx * pg.stride) + 16 * pOff < 2 ^ 64)]
      omega
    have hChildStr : childG.stride = Pure.sizeClassStride sc := by
      dsimp only [Pure.GroupDesc.stride, Pure.groupStride, childG, Pure.mkNestedChildGroup]
      simp [hsc]
    have hChildMp : childG.mapPages = 0 := rfl
    have hChildMeta : childG.metaAddr = childMeta := rfl
    have hChildLast : childG.lastIdx = lastIdx := rfl
    refine ⟨by rw [hChildMeta]; exact hMetaVa, ?_⟩
    rw [hChildMp, hChildLast, hChildStr, hChildGa]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    omega

private theorem x86_va_limit_lt_pure :
    X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT ∧ Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by
  have h1 : X86_USER_VA_LIMIT.toNat < 2 ^ 47 := by
    have : X86_USER_VA_LIMIT = 0x00007ffffffff000#64 := rfl
    rw [this]; bv_omega
  have h2 : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  omega

private theorem nested_finalize_geom
    {sc pPos pIdx pOff lastIdx parentReq : Nat} {st3 : Pure.MallocngState}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length) (hsc : sc < 48)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpIdxLe : pIdx ≤ (st3.groups[pPos]'hpPos).lastIdx)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride) :
    let pg := st3.groups[pPos]'hpPos
    pIdx < pg.slots.length ∧
    Pure.groupStride sc lastIdx 0 = Pure.sizeClassStride sc ∧
    (pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff)) ≠ 0#64 ∧
    (pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff)).toNat % 16 = 0 ∧
    (pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff)).toNat + parentReq < Pure.PURE_USER_VA_LIMIT := by
  intro pg
  have hPgWf : Pure.GroupWf st3 pg :=
    hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
  have hStr16 : pg.stride % 16 = 0 := by
    unfold Pure.GroupDesc.stride Pure.groupStride
    simp only [show pg.sc < 48 from hpSc48, ↓reduceIte]
    split
    · rename_i hCond
      have hPos : 0 < pg.mapPages := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.2
      omega
    · unfold Pure.sizeClassStride Pure.UNIT
      exact Nat.mul_mod_left _ 16
  rcases hPgWf with ⟨_, _, _, hPgGrpNz, hGa16, _, _, _, _, _, _, hmp_pos, _, _, _, _,
    hPgSlotsLen, _, _, _, _, _, _, _⟩
  have hpIdxLt : pIdx < pg.slots.length := by rw [hPgSlotsLen]; exact Nat.lt_succ_of_le hpIdxLe
  have hChildStr : Pure.groupStride sc lastIdx 0 = Pure.sizeClassStride sc := by
    unfold Pure.groupStride; simp [hsc]
  have hPgVa := hVa3.2.1 pg (List.getElem_mem hpPos)
  have hLimP : X86_USER_VA_LIMIT.toNat ≤ Pure.PURE_USER_VA_LIMIT := x86_va_limit_lt_pure.1
  have hLim64 : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := x86_va_limit_lt_pure.2
  have hPgAddrBound : pg.groupAddr.toNat + (13 + (pg.lastIdx + 1) * pg.stride) ≤ X86_USER_VA_LIMIT.toNat := by
    have hB := hPgVa.2
    by_cases hMp : 0 < pg.mapPages
    · simp only [hMp, ↓reduceIte] at hB
      rcases hmp_pos hMp with ⟨_, _, _, hFitPg, _⟩
      have hPhysPg : pg.physBytes = pg.mapPages * 4096 := rfl
      omega
    · simp only [hMp, ↓reduceIte] at hB; exact hB
  have hMulLe : (pIdx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride :=
    Nat.mul_le_mul_right pg.stride (by omega)
  have hMulSucc : (pIdx + 1) * pg.stride = pIdx * pg.stride + pg.stride := by
    rw [Nat.add_mul, Nat.one_mul]
  have hpFit' : 16 * pOff + parentReq + 4 ≤ pg.stride := hpFit
  have hChildGaNat : (pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff)).toNat =
      pg.groupAddr.toNat + 16 + pIdx * pg.stride + 16 * pOff := by
    unfold Pure.GroupDesc.slotAddr
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 16 + pIdx * pg.stride < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pg.groupAddr.toNat + (16 + pIdx * pg.stride) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * pOff < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pg.groupAddr.toNat + (16 + pIdx * pg.stride) + 16 * pOff < 2 ^ 64)]
    omega
  have hcGrpNz : (pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff)) ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; rw [hChildGaNat] at this; simp at this
  have hcGrpAlign : (pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff)).toNat % 16 = 0 := by
    rw [hChildGaNat]
    have hMul16 : (pIdx * pg.stride) % 16 = 0 := by
      rw [Nat.mul_mod, hStr16, Nat.mul_zero]
    omega
  have hcGrpVa : (pg.slotAddr pIdx + BitVec.ofNat 64 (16 * pOff)).toNat + parentReq < Pure.PURE_USER_VA_LIMIT := by
    rw [hChildGaNat]; omega
  exact ⟨hpIdxLt, hChildStr, hcGrpNz, hcGrpAlign, hcGrpVa⟩

private theorem nested_finalize_pure
    {sc req pPos pOff lastIdx parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {childMeta : BitVec 64}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hsc : sc < 48) (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 childMeta)
    (hMetaVa : childMeta.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hLast : lastIdx < 32) (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : (lastIdx + 1) * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + (lastIdx + 1) * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3) :
    let pg := st3.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff childMeta sc lastIdx parentReq
    let st' := Pure.insertNestedGroupState st3 pPos pg' sc childG
    ∃ hGPos : st3.groups.length < st'.groups.length,
      Pure.AllocSlotPostOk sc req st' st3.groups.length ∧
      X86VaBounds st' ∧
      activeRingHead st' sc = (st'.groups[st3.groups.length]'hGPos).metaAddr ∧
      Pure.ctz32Pure (st'.groups[st3.groups.length]'hGPos).availMask = 0 ∧
      st'.allocTable = st0.allocTable ∧
      (∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]?) ∧
      Pure.AllocSlotMetaMono st0 st' ∧
      (st'.groups.map Pure.GroupDesc.physBytes).sum = (st3.groups.map Pure.GroupDesc.physBytes).sum := by
  intro pg pIdx pg' childG st'
  have hGPos : st3.groups.length < st'.groups.length := by
    simp [st', Pure.insertNestedGroupState]
  have hGetChild : st'.groups[st3.groups.length]'hGPos = childG := by
    simp [st', Pure.insertNestedGroupState]
  have hPgWf : Pure.GroupWf st3 pg :=
    hInv3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pg (List.getElem_mem hpPos)
  rcases hPgWf with ⟨_, _, _, _, _, hpLast32, hpActLe, _, _, _, _, _, _, _, _, _, _, hpDisj, hpAvBnd, _, _, _, _, _⟩
  have hpIdxLe : pIdx ≤ pg.lastIdx :=
    (Pure.popLowestBit32_props hpMaskNe hpActLe hpLast32 hpAvBnd hpDisj).2.1
  obtain ⟨hpIdxLt, hChildStr, hcGrpNz, hcGrpAlign, hcGrpVa⟩ :=
    nested_finalize_geom (pIdx := pIdx) (lastIdx := lastIdx) hInv3 hVa3 hpPos hsc hpSc48 hpIdxLe hpFit
  obtain ⟨_, _, _, hInv', hTblEq, hLowEq⟩ :=
    Pure.insertNestedGroup_inv hInv3 hpPos hScLtP hpSc48 hpMaskNe hRing0
      hCm.1 hCm.2.1 hCm.2.2.1 hCm.2.2.2 hLast hpOffLe hpFit hcGrpNz hcGrpAlign hcGrpVa
      (by rw [hChildStr]; exact hcSmall) (by rw [hChildStr]; exact hcFit)
      (by rw [hChildStr]; exact Nat.le_refl _)
  have hVa' : X86VaBounds st' :=
    x86VaBounds_insertNestedGroup_mk hInv3 hVa3 hpPos hpIdxLt hMetaVa hpFit hcFit hsc
  have hHead' : activeRingHead st' sc = (st'.groups[st3.groups.length]'hGPos).metaAddr := by
    rw [hGetChild]
    exact (activeRingHead_insertNested (pg' := pg') (childG := childG) hInv3 hpPos hsc rfl rfl rfl).1
  have hCtz0 : Pure.ctz32Pure (st'.groups[st3.groups.length]'hGPos).availMask = 0 := by
    rw [hGetChild]
    exact (Pure.newGroupMask_props (Nat.le_refl lastIdx) hLast).2.2.1
  have hOk' : Pure.AllocSlotPostOk sc req st' st3.groups.length := by
    refine Pure.AllocSlotPostOk.of_inv hInv' hGPos ?_ ?_ ?_
    · rw [hGetChild]; rfl
    · rw [hGetChild]; exact (Pure.newGroupMask_props (Nat.le_refl lastIdx) hLast).2.1
    · rw [hGetChild]
      have hCS : childG.stride = Pure.sizeClassStride sc := by
        unfold Pure.GroupDesc.stride; exact hChildStr
      rw [hCS]; exact hReqFit
  have hSumEq : (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st3.groups.map Pure.GroupDesc.physBytes).sum := by
    have hChildPhys : childG.physBytes = 0 := by
      unfold Pure.GroupDesc.physBytes
      dsimp only [childG, Pure.mkNestedChildGroup]
    have hPgPhys : pg'.physBytes = pg.physBytes := by
      unfold Pure.GroupDesc.physBytes; rfl
    have hMapSet : (st3.groups.set pPos pg').map Pure.GroupDesc.physBytes =
        st3.groups.map Pure.GroupDesc.physBytes := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_set]
      split
      · rename_i hEq; subst hEq; exact hPgPhys
      · rfl
    simp only [st', Pure.insertNestedGroupState, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, hChildPhys, hMapSet, Nat.add_zero]
  exact ⟨hGPos, hOk', hVa', hHead', hCtz0, hTblEq.trans hTbl3,
    fun k hk => (hLowEq k hk).trans (hLow3 k hk), hMono3, hSumEq⟩

/-- Final spatial packing on the nested-group path (`B83 -> B116 -> B36`): packs
    `insertNestedGroupState st3 pPos pg' sc childG` with `poppedChildG` directly into
    `AllocSlotStrongPost vg pl fastMeta sc req physAvail slotsAvail st0`. -/
public theorem nested_finalize_pack {vg : VaGranularity} {pl : LinkPlacement}
    {fastMeta : Bool} {sc req physAvail slotsAvail physRem slotsRem pPos pOff lastIdx parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {childMeta vUnused : BitVec 64}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hsc : sc < 48) (_hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 childMeta)
    (hMetaVa : childMeta.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hLast : lastIdx < 32)
    (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : (lastIdx + 1) * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + (lastIdx + 1) * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hBud : AllocSlotBudgetPost fastMeta sc req physAvail slotsAvail physRem slotsRem) :
    let pg := st3.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff childMeta sc lastIdx parentReq
    let st' := Pure.insertNestedGroupState st3 pPos pg' sc childG
    let poppedChildG := { childG with availMask := Pure.popLowestBit32 childG.availMask }
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pg') ∗
     MetaSlot poppedChildG ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
     GroupAt x86VmResources vg childG ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3) ⊢
      AllocSlotStrongPost vg pl fastMeta sc req physAvail slotsAvail st0
        [.int .w64 0#64, .int .w64 vUnused] := by
  intro pg pIdx pg' childG st' poppedChildG
  obtain ⟨hGPos, hOk', hVa', hHead', hCtz0, hTbl', hLow', hMono', hSumEq⟩ :=
    nested_finalize_pure hInv3 hVa3 hpPos hsc hReqFit hScLtP hpSc48 hpMaskNe hRing0
      hCm hMetaVa hLast hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3
  have hGetChild : st'.groups[st3.groups.length]'hGPos = childG := by
    simp [st', Pure.insertNestedGroupState]
  have hMetaList : (sepList MetaSlot (st3.groups.set pPos pg') ∗ MetaSlot poppedChildG) =
      sepList MetaSlot (st'.groups.set st3.groups.length
        { st'.groups[st3.groups.length]'hGPos with
          availMask := Pure.popLowestBit32 (st'.groups[st3.groups.length]'hGPos).availMask }) := by
    have hPopEq :
        { st'.groups[st3.groups.length]'hGPos with
          availMask := Pure.popLowestBit32 (st'.groups[st3.groups.length]'hGPos).availMask } =
        poppedChildG := by
      rw [hGetChild]
    rw [hPopEq]
    have hSetEq : st'.groups.set st3.groups.length poppedChildG =
        (st3.groups.set pPos pg') ++ [poppedChildG] := by
      have hSetApp : ∀ (xs : List Pure.GroupDesc) (a b : Pure.GroupDesc),
          (xs ++ [a]).set xs.length b = xs ++ [b] := by
        intro xs a b; induction xs with
        | nil => rfl
        | cons x xs ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]
      have hL : (st3.groups.set pPos pg').length = st3.groups.length := List.length_set
      change ((st3.groups.set pPos pg') ++ [childG]).set st3.groups.length poppedChildG = _
      rw [← hL, hSetApp]
    rw [hSetEq, sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp]
  have hGrpList : (sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
        GroupAt x86VmResources vg childG) =
      sepList (GroupAt x86VmResources vg) st'.groups := by
    simp only [st', Pure.insertNestedGroupState, sepList_append, sepList_cons, sepList_nil,
      X86.sepConj_emp]
  have hExtra : AllocatorExtraInv physRem st3 ⊢ AllocatorExtraInv physRem st' := by
    unfold AllocatorExtraInv
    rw [X86.sepConj_comm (if 0 < st3.availMetaAreas then _ else _)]
    refine X86.pure_sepConj_elim_left fun ⟨hP, hA, hB⟩ => ?_
    have hP' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
        X86_MAX_HEAP_PHYS_INIT := by
      rw [hSumEq]; exact hP
    have hA' : 0 < st'.availMetaAreas →
        st'.availMetaAreaBrk.toNat + 4096 * st'.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat := hA
    have hB' : st'.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat := hB
    exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm)
      (X86.sepConj_mono_right _ (X86.pure_intro ⟨hP', hA', hB'⟩))
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ hExtra))))))))) ?_
  have hPack := allocSlotStrongPost_pack (vg := vg) (pl := pl) (fastMeta := fastMeta)
    (sc := sc) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (physRem := physRem) (slotsRem := slotsRem) (gPos := st3.groups.length)
    (st := st0) (st' := st') (rIdx := 0#64) (vUnused := vUnused)
    hGPos (by rw [hCtz0]; rfl) hOk' hHead' hTbl' hLow' hMono' hBud
  refine X86.Entails.trans ?_ hPack
  unfold PostPopUnlockedHeap
  dsimp only
  rw [← hMetaList, ← hGrpList]
  have hSecEq : st'.secret = st3.secret := rfl
  have hMaEq : st'.metaAreas = st3.metaAreas := rfl
  have hFmEq : st'.freeMetaRing = st3.freeMetaRing := rfl
  have hBrkSEq : st'.brkStart = st3.brkStart := rfl
  have hBrkCEq : st'.brkCur = st3.brkCur := rfl
  rw [hSecEq, hMaEq, hFmEq, hBrkSEq, hBrkCEq]
  refine X86.pure_sepConj_intro_left hVa' ?_
  sep_perm

/-! ## 6. Open-Step Mode-Parameterized Recursive Transition & Finalize Packer -/

private theorem small_nested_bounds_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (Pure.smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    2 ≤ cnt ∧ cnt ≤ 31 := by
  revert s j; decide

private theorem med_nested_bounds_fin (s : Fin 48) (k : Fin 6) :
    9 ≤ s.val →
    let base := Pure.medHalve2Pure (Pure.sizeClassStride s.val) 5
      (Pure.iterEvenHalve k.val (Pure.medCntTabBytes.getD (s.val % 4) 0#8).toNat)
    let cnt := if base == 1 && decide (Pure.sizeClassStride s.val + 16 ≤ 2048) then 2 else base
    2 ≤ cnt ∧ cnt * Pure.sizeClassStride s.val + 16 ≤ 2048 →
      s.val ≤ 19 ∧ s.val ≠ 16 ∧ s.val ≠ 18 ∧ cnt ≤ 31 := by
  revert s k; decide

private theorem smallUsage_nested_chain_fin (s : Fin 48) (u : Fin 8) :
    let cnt := Pure.exactAllocSlotCnt s.val u.val
    2 ≤ cnt → cnt * Pure.sizeClassStride s.val + 16 ≤ 2048 →
      Pure.isSwissSmallChainSc s.val = true →
      Pure.isSwissSmallChainSc (Pure.sizeToClass (cnt * Pure.sizeClassStride s.val + 12)) = true := by
  revert s u; decide

/-- Pure bounds for the nested-carving path (`2 ≤ cnt`, `cnt = exactAllocSlotCnt sc inUse`,
    `cnt * sizeClassStride sc + 16 ≤ 2048`): establishes `PoolStructInv.nested_sc_bound`
    (`sc ≤ 19`, `sc ≠ 16`, `sc ≠ 18`, `cnt ≤ 31`), parent bounds (`sc < pSc ≤ 23`), and
    closure of `isSwissSmallChainSc` under `inUse < 8`. -/
public theorem nested_exactAllocSlotCnt_bounds {sc cnt inUse : Nat}
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt)
    (hcntEq : cnt = Pure.exactAllocSlotCnt sc inUse)
    (hfit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048) :
    let pSc := Pure.sizeToClass (cnt * Pure.sizeClassStride sc + 12)
    sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ cnt ≤ 31 ∧ sc < pSc ∧ pSc ≤ 23 ∧
    (Pure.isSwissSmallChainSc sc = true → inUse < 8 → Pure.isSwissSmallChainSc pSc = true) := by
  intro pSc
  have hScCnt : sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ cnt ≤ 31 := by
    by_cases hsc8 : sc ≤ 8
    · have hEq : cnt = (Pure.smallCntTabBytes.getD (3 * sc + Pure.exactSmallCntIdx sc inUse) 0#8).toNat := by
        rw [hcntEq]; unfold Pure.exactAllocSlotCnt; simp [hsc8]
      have hB := small_nested_bounds_fin ⟨sc, by omega⟩
        ⟨Pure.exactSmallCntIdx sc inUse, Pure.exactSmallCntIdx_lt_3 sc inUse⟩
      dsimp only at hB
      rw [← hEq] at hB
      exact ⟨by omega, by omega, by omega, hB.2⟩
    · have h9 : 9 ≤ sc := by omega
      have hEq1 : cnt = Pure.allocSlotCnt sc inUse := by
        rw [hcntEq, Pure.exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 h9]
      have hBaseEq : Pure.allocSlotBaseCnt sc inUse =
          Pure.medHalve2Pure (Pure.sizeClassStride sc) 5
            (Pure.medHalve1Pure inUse 5 (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat) := by
        unfold Pure.allocSlotBaseCnt; simp [hsc8]
      obtain ⟨k, hk5, hkEq⟩ :=
        Pure.medHalve1Pure_exists_iter inUse 5 (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat
      have hCntK : cnt =
          (let base := Pure.medHalve2Pure (Pure.sizeClassStride sc) 5
              (Pure.iterEvenHalve k (Pure.medCntTabBytes.getD (sc % 4) 0#8).toNat)
           if base == 1 && decide (Pure.sizeClassStride sc + 16 ≤ 2048) then 2 else base) := by
        rw [hEq1]; unfold Pure.allocSlotCnt; rw [hBaseEq, hkEq]; simp [hsc8]
      rw [hCntK] at hcnt2 hfit ⊢
      exact med_nested_bounds_fin ⟨sc, hsc⟩ ⟨k, by omega⟩ h9 ⟨hcnt2, hfit⟩
  obtain ⟨hLt, hP23, _⟩ := Pure.allocSlotMaxDepth_rec hsc hcnt2 (by omega) hfit
  refine ⟨hScCnt.1, hScCnt.2.1, hScCnt.2.2.1, hScCnt.2.2.2, hLt, hP23, fun hChain hIn8 => ?_⟩
  have hFin := smallUsage_nested_chain_fin ⟨sc, hsc⟩ ⟨inUse, hIn8⟩
  dsimp only at hFin
  rw [← hcntEq] at hFin
  exact hFin hcnt2 hfit hChain

/-- Any live group in class `g.sc ≤ 23` has `g.stride = Pure.sizeClassStride g.sc` (since
    single-slot `mmap` groups with `0 < mapPages` require `27 ≤ sc`). -/
public theorem group_stride_eq_of_sc_le_23 {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hInv : Pure.MallocngStateInv st) (hg : g ∈ st.groups) (h23 : g.sc ≤ 23) :
    g.stride = Pure.sizeClassStride g.sc := by
  unfold Pure.GroupDesc.stride
  refine Pure.groupStride_multi_slot (by omega) ?_
  by_cases hMp : g.mapPages = 0
  · exact Or.inr hMp
  · left
    intro hLast0
    rcases hInv.single_mmap_sc_ge28 g hg (by omega) hLast0 (by omega) with h28 | ⟨h27, _⟩ <;> omega

private theorem filterMap_set_free_nested_eq : ∀ (xs : List Pure.SlotStatus) {idx : Nat}
    (_hidx : idx < xs.length) {pHdr3 : Option (BitVec 8 × BitVec 16)}
    (_hFree : xs[idx]? = some (.free pHdr3)) (gid parentReq pOff : Nat),
    let f : Pure.SlotStatus → Option Nat := fun sl =>
      match sl with | .userAlloc _ r _ => some r | _ => none
    (xs.set idx (.nestedGroup gid parentReq pOff)).filterMap f = xs.filterMap f
  | [], _, hidx, _, _, _, _, _ => nomatch hidx
  | a :: tl, 0, _, pHdr3, hFree, gid, parentReq, pOff => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hFree
    subst hFree
    rfl
  | a :: tl, i + 1, hidx, pHdr3, hFree, gid, parentReq, pOff => by
    have hi : i < tl.length := Nat.lt_of_succ_lt_succ hidx
    simp only [List.getElem?_cons_succ] at hFree
    have ih := filterMap_set_free_nested_eq tl hi hFree gid parentReq pOff
    dsimp only at ih ⊢
    simp only [List.set_cons_succ, List.filterMap_cons]
    cases a <;> simp [ih]

private theorem list_set_filter_sum_eq {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (v : α),
      p v = p (xs[i]'hi) → f v = f (xs[i]'hi) →
      ((xs.set i v).filter p |>.map f).sum = (xs.filter p |>.map f).sum
  | [], _, hi, _, _, _ => nomatch hi
  | a :: tl, 0, _, v, hp, hf => by
    simp only [List.getElem_cons_zero] at hp hf
    simp only [List.set_cons_zero, List.filter_cons, hp]
    cases p a <;> simp [hf]
  | a :: tl, i + 1, hi, v, hp, hf => by
    have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ] at hp hf
    have ih := list_set_filter_sum_eq p f tl hi' v hp hf
    simp only [List.set_cons_succ, List.filter_cons]
    cases p a <;> simp [ih]

private theorem list_set_map_sum_eq {α : Type} (f : α → Nat) :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (v : α),
      f v = f (xs[i]'hi) →
      ((xs.set i v).map f).sum = (xs.map f).sum
  | [], _, hi, _, _ => nomatch hi
  | a :: tl, 0, _, v, hf => by
    simp only [List.getElem_cons_zero] at hf
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons, hf]
  | a :: tl, i + 1, hi, v, hf => by
    have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ] at hf
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, list_set_map_sum_eq f tl hi' v hf]

private theorem smallUsage_nested_arith {a b d1 d2 : Nat} (hDep : d2 < d1) (hM1 : a - 4096 ≤ b) :
    a - (4096 * (d1 + 1) + 16384) ≤ b - (4096 * (d2 + 1) + 16384) := by
  have hStep : 4096 * (d2 + 1) + 16384 + 4096 ≤ 4096 * (d1 + 1) + 16384 := by
    have h1 : d2 + 2 ≤ d1 + 1 := Nat.succ_le_of_lt (Nat.succ_lt_succ hDep)
    have h2 : 4096 * (d2 + 2) ≤ 4096 * (d1 + 1) := Nat.mul_le_mul_left 4096 h1
    have h3 : 4096 * (d2 + 2) = 4096 * (d2 + 1) + 4096 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    exact Nat.le_trans (by rw [Nat.add_right_comm, ← h3]; exact Nat.le_refl _)
      (Nat.add_le_add_right h2 16384)
  have hSub1 : a - (4096 * (d1 + 1) + 16384) ≤ a - (4096 * (d2 + 1) + 16384 + 4096) :=
    Nat.sub_le_sub_left hStep a
  have hSub2 : a - (4096 * (d2 + 1) + 16384 + 4096) = (a - 4096) - (4096 * (d2 + 1) + 16384) := by
    rw [Nat.add_comm (4096 * (d2 + 1) + 16384) 4096, Nat.sub_add_eq]
  exact Nat.le_trans hSub1 (by rw [hSub2]; exact Nat.sub_le_sub_right hM1 _)

private theorem list_set_filter_len_eq {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (v : α),
      p v = p (xs[i]'hi) →
      ((xs.set i v).filter p).length = (xs.filter p).length
  | [], _, hi, _, _ => nomatch hi
  | a :: tl, 0, _, v, hp => by
    simp only [List.getElem_cons_zero] at hp
    simp only [List.set_cons_zero, List.filter_cons, hp]
    cases p a <;> simp
  | a :: tl, i + 1, hi, v, hp => by
    have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ] at hp
    have ih := list_set_filter_len_eq p tl hi' v hp
    simp only [List.set_cons_succ, List.filter_cons]
    cases p a <;> simp [ih]

/-- Mode-parameterized recursive transition across `__malloc_alloc_meta` + recursive
    `alloc_slot(pSc, preq)` + nested child commit (`B89 -> B91 -> ... -> B114`), unifying
    `.legacy` and `.openStep` (both `fastSmall = false` and `fastSmall = true`). -/
public theorem nested_rec_mode_step
    {vg : VaGranularity} {mode : AllocSlotMode}
    {sc pSc cnt req physAvail slotsAvail phys2 slots2 : Nat}
    {st0 st1 st2 : Pure.MallocngState} {m : BitVec 64}
    (hSc : sc < 48) (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hInv0 : Pure.MallocngStateInv st0) (hInv2 : Pure.MallocngStateInv st2)
    (hEmpty1 : AllocSlotEmptyRingRel st0 st1)
    (hInit10 : st1.initDone = st0.initDone)
    (hAv10 : st1.availMetaCount = st0.availMetaCount)
    (hRing2 : st2.activeRings[sc]? = some [])
    (hPostM : Pure.AllocMetaPostPure st1 st2 m)
    (hCnt2 : 2 ≤ cnt)
    (hCntEq : cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)
    (hFit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hpScEq : pSc = Pure.sizeToClass (cnt * Pure.sizeClassStride sc + 12))
    (hPre0 : AllocSlotModePre vg mode sc req physAvail slotsAvail st0)
    (hStepM :
      match mode with
      | .legacy _ =>
        (phys2 = physAvail ∧ slots2 = slotsAvail ∧
          (st1.initDone = 1 → st2.initDone = 1) ∧
          st1.availMetaCount - 1 ≤ st2.availMetaCount) ∨
        ((st1.initDone = 0 ∨ st1.availMetaCount = 0 ∧ st1.freeMetaRing = []) ∧
          physAvail - 16384 ≤ phys2 ∧ slotsAvail - 10 ≤ slots2 ∧
          st2.initDone = 1 ∧ st2.availMetaCount = 100)
      | .openStep fastSmall =>
        AllocMetaStepOutcome fastSmall st1 st2 physAvail slotsAvail phys2 slots2) :
    let preq := cnt * Pure.sizeClassStride sc + 12
    ∃ mode' : AllocSlotMode,
      (match mode, mode' with
       | .legacy _, .legacy _ => True
       | .openStep fs, .openStep fs' => fs' = fs
       | _, _ => False) ∧
      AllocSlotModePre vg mode' pSc preq phys2 slots2 st2 ∧
      ∀ (st3 : Pure.MallocngState) (pPos physRem slotsRem : Nat)
        (hpPos : pPos < st3.groups.length),
        Pure.MallocngStateInv st3 →
        Pure.AllocSlotPostOk pSc preq st3 pPos →
        st3.activeRings[sc]? = some [] →
        AllocSlotModePost mode' pSc preq phys2 slots2 physRem slotsRem pPos st2 st3 →
        let pg := st3.groups[pPos]'hpPos
        let pIdx := Pure.ctz32Pure pg.availMask
        let parentReq := Pure.sizeClassStride pSc - 4
        let st3u := { st3 with
          usageByClass := st3.usageByClass.set sc
            (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
        let pg' : Pure.GroupDesc := { pg with
          availMask := Pure.popLowestBit32 pg.availMask
          slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq 0) }
        let childG := Pure.mkNestedChildGroup st3u pg pIdx 0 m sc (cnt - 1) parentReq
        AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3u.groups.length st0
          (Pure.insertNestedGroupState st3u pPos pg' sc childG) := by
  intro preq
  have hNBounds := nested_exactAllocSlotCnt_bounds hSc hCnt2 hCntEq hFit
  dsimp only at hNBounds
  rw [← hpScEq] at hNBounds
  obtain ⟨hSc19, hSc16, hSc18, hCnt31, hScLtP, hpSc23, hChainStep⟩ := hNBounds
  obtain ⟨_, _, hDep⟩ := Pure.allocSlotMaxDepth_rec hSc hCnt2 (by omega) hFit
  obtain ⟨hPhysRec, hSlotsRec⟩ := Pure.allocSlotPhysNeed_rec (req := req) hSc hCnt2 (by omega) hFit
  rw [← hpScEq] at hDep hPhysRec hSlotsRec
  have hPhysRecP : Pure.allocSlotPhysNeed pSc preq + 4096 ≤ Pure.allocSlotPhysNeed sc req := hPhysRec
  have hGrps21 : st2.groups = st1.groups := hPostM.2.2.1
  have hRings21 : st2.activeRings = st1.activeRings := hPostM.2.2.2.1
  have hUsg21 : st2.usageByClass = st1.usageByClass := hPostM.2.2.2.2.1
  have hNid21 : st2.nextGroupId = st1.nextGroupId := hPostM.2.2.2.2.2.2.2.2.2.1
  have hAllEmpty0 : ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
    intro g0 hg0 hg0Sc
    obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    have hi1 : i < st1.groups.length := by rw [hEmpty1.1.2.1]; exact hi0
    have hi2 : i < st2.groups.length := by rw [hGrps21]; exact hi1
    have hg2Eq : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [hGrps21]
    have hg2Sc : (st2.groups[i]'hi2).sc = sc := by
      rw [hg2Eq]; exact (hEmpty1.1.2.2.1 i hi1 hi0).2.1.trans hg0Sc
    have hMasks := hEmpty1.2.2 i hi1 hi0
    have hOff := hInv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
      (st2.groups[i]'hi2) (List.getElem_mem hi2) (Or.inr fun hlt => by
        have hGet : st2.activeRings[(st2.groups[i]'hi2).sc]? =
            some (st2.activeRings[(st2.groups[i]'hi2).sc]'hlt) := List.getElem?_eq_getElem hlt
        have hring2' : st2.activeRings[(st2.groups[i]'hi2).sc]? = some [] := by
          rw [hg2Sc]; exact hRing2
        rw [hring2'] at hGet
        have hNil : st2.activeRings[(st2.groups[i]'hi2).sc]'hlt = [] := Option.some.inj hGet.symm
        rw [hNil]; simp)
    have h2Empty := hOff.2.2 (by omega)
    rw [hg2Eq] at h2Empty
    exact ⟨hMasks.1.symm.trans h2Empty.1, hMasks.2.symm.trans h2Empty.2⟩
  cases mode with
  | legacy fastMeta =>
    have hSc24 : sc ≤ 24 := by omega
    have hP24 : pSc ≤ 24 := by omega
    have hNeedSc : Pure.allocSlotPhysNeed sc req = 94208 + 4096 * Pure.allocSlotMaxDepth sc := by
      unfold Pure.allocSlotPhysNeed; simp [hSc24]
    have hDepLe6 : Pure.allocSlotMaxDepth pSc ≤ 6 := Pure.allocSlotMaxDepth_le_6 pSc
    have hPhysRec' : Pure.allocSlotPhysNeed pSc preq + 4096 ≤ Pure.allocSlotPhysNeed sc req := hPhysRec
    cases fastMeta with
    | false =>
      simp only [AllocSlotModePre, AllocSlotBudgetPre, Bool.false_eq_true, ↓reduceIte] at hPre0
      obtain ⟨hPPre, hSPre⟩ := hPre0
      rcases hStepM with ⟨hP1, hS1, _, _⟩ | ⟨_, hP1, hS1, hInit2, hCnt2'⟩
      · refine ⟨.legacy false, trivial, ?_, fun _ _ _ _ _ _ _ _ hPost => ?_⟩
        · simp only [AllocSlotModePre, AllocSlotBudgetPre, Bool.false_eq_true, ↓reduceIte]
          generalize Pure.allocSlotPhysNeed sc req = nSc at hPPre hPhysRec'
          generalize Pure.allocSlotPhysNeed pSc preq = nP at hPhysRec' ⊢
          exact ⟨by omega, by omega⟩
        · simp only [AllocSlotModePost, AllocSlotBudgetPost, Bool.false_eq_true, ↓reduceIte] at hPost ⊢
          obtain ⟨hPR, hSR⟩ := hPost
          generalize Pure.allocSlotPhysNeed sc req = nSc at hPhysRec' ⊢
          generalize Pure.allocSlotPhysNeed pSc preq = nP at hPhysRec' hPR
          exact ⟨by omega, by omega⟩
      · refine ⟨.legacy true, trivial, ?_, fun _ _ _ _ _ _ _ _ hPost => ?_⟩
        · simp only [AllocSlotModePre, AllocSlotBudgetPre, ↓reduceIte]
          generalize Pure.allocSlotMaxDepth sc = dSc at hDep hNeedSc
          generalize Pure.allocSlotMaxDepth pSc = dP at hDep hDepLe6 ⊢
          generalize Pure.allocSlotPhysNeed sc req = nSc at hNeedSc hPPre
          exact ⟨hP24, hInit2, by omega, by omega, by omega⟩
        · simp only [AllocSlotModePost, AllocSlotBudgetPost, Bool.false_eq_true, ↓reduceIte] at hPost ⊢
          obtain ⟨hPR, hSR⟩ := hPost
          generalize Pure.allocSlotMaxDepth sc = dSc at hNeedSc
          generalize Pure.allocSlotPhysNeed sc req = nSc at hNeedSc ⊢
          exact ⟨by omega, by omega⟩
    | true =>
      simp only [AllocSlotModePre, AllocSlotBudgetPre, ↓reduceIte] at hPre0
      obtain ⟨_, hInit0, hCnt0, hP0, hS0⟩ := hPre0
      rcases hStepM with ⟨hP1, hS1, hInit12, hCnt12⟩ | ⟨hSlow, _⟩
      · refine ⟨.legacy true, trivial, ?_, fun _ _ _ _ _ _ _ _ hPost => ?_⟩
        · simp only [AllocSlotModePre, AllocSlotBudgetPre, ↓reduceIte]
          have hInit1 : st1.initDone = 1 := hInit10.trans hInit0
          generalize Pure.allocSlotMaxDepth sc = dSc at hDep hCnt0
          generalize Pure.allocSlotMaxDepth pSc = dP at hDep ⊢
          exact ⟨hP24, hInit12 hInit1, by omega, by omega, by omega⟩
        · simp only [AllocSlotModePost, AllocSlotBudgetPost, ↓reduceIte] at hPost ⊢
          obtain ⟨hPR, hSR⟩ := hPost
          rw [hP1] at hPR; rw [hS1] at hSR
          exact ⟨hPR, hSR⟩
      · exfalso
        rcases hSlow with h0 | ⟨h0, _⟩
        · omega
        · generalize Pure.allocSlotMaxDepth sc = dSc at hCnt0; omega
  | openStep fastSmall =>
    -- Shared helper connecting `st0 → st1 → st2 → st3 → st'` for `.openStep`
    have hSlotRel02 : Pure.GroupsSlotRel st0.groups st2.groups := by
      rw [hGrps21]; exact ⟨hEmpty1.1.2.1, hEmpty1.1.2.2.1⟩
    have hUsg02 : st2.usageByClass = st0.usageByClass := hUsg21.trans hEmpty1.2.1
    have hMasks02 : ∀ (i : Nat) (h2 : i < st2.groups.length) (h0 : i < st0.groups.length),
        (st2.groups[i]'h2).availMask = (st0.groups[i]'h0).availMask ∧
        (st2.groups[i]'h2).freedMask = (st0.groups[i]'h0).freedMask := by
      intro i h2 h0
      have h1 : i < st1.groups.length := by rw [← hGrps21]; exact h2
      have hEq : st2.groups[i]'h2 = st1.groups[i]'h1 := by simp [hGrps21]
      rw [hEq]; exact hEmpty1.2.2 i h1 h0
    have hMetaSup02 : Pure.MetaSupplyStep st0 st2 := by
      have hM12 := hStepM.metaSupplyStep
      have hCnt01 := hEmpty1.1.2.2.2.2.1
      rcases hM12 with ⟨hma12, hcnt12⟩ | ⟨hf1, ha1, hma12, hf2, ha2⟩
      · exact Or.inl ⟨hma12.trans hEmpty1.1.2.2.2.1, by omega⟩
      · have hSum0 : st0.freeMetaRing.length + st0.availMetaCount = 0 := by
          rw [hf1, ha1] at hCnt01; simp at hCnt01; omega
        exact Or.inr ⟨List.eq_nil_of_length_eq_zero (by omega), by omega,
          by rw [hma12, hEmpty1.1.2.2.2.1], hf2, ha2⟩
    have hPhys02Eq : (st2.groups.map Pure.GroupDesc.physBytes).sum =
        (st0.groups.map Pure.GroupDesc.physBytes).sum := by
      have hMap : st2.groups.map Pure.GroupDesc.physBytes = st0.groups.map Pure.GroupDesc.physBytes := by
        apply List.ext_getElem (by simp [hSlotRel02.1])
        intro i hi2 hi0
        simp only [List.getElem_map]
        have hmp := (hSlotRel02.2 i (by simpa using hi2) (by simpa using hi0)).2.2.2.1
        unfold Pure.GroupDesc.physBytes; rw [hmp]
      exact congrArg List.sum hMap
    have hUsageLt8Transfer :
        (∀ c < 48, (∀ g ∈ st0.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
            (st0.usageByClass.getD c 0#64).toNat < 8) →
        ∀ c < 48, (∀ g ∈ st2.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
            (st2.usageByClass.getD c 0#64).toNat < 8 := by
      intro hU0 c hc hAll2
      rw [hUsg02]
      refine hU0 c hc fun g0 hg0 hg0Sc => ?_
      obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
      have hi2 : i < st2.groups.length := by rw [hSlotRel02.1]; exact hi0
      have hSc2 : (st2.groups[i]'hi2).sc = c := (hSlotRel02.2 i hi2 hi0).2.1.trans hg0Sc
      have hE2 := hAll2 (st2.groups[i]'hi2) (List.getElem_mem hi2) hSc2
      have hM := hMasks02 i hi2 hi0
      exact ⟨hM.1.symm.trans hE2.1, hM.2.symm.trans hE2.2⟩
    have hCommon : ∀ (st3 : Pure.MallocngState) (pPos physRem slotsRem : Nat)
        (hpPos : pPos < st3.groups.length)
        (hInv3 : Pure.MallocngStateInv st3)
        (hOk3 : Pure.AllocSlotPostOk pSc preq st3 pPos)
        (hRing3 : st3.activeRings[sc]? = some [])
        (hExtra3 : AllocSlotExtraPost fastSmall pSc preq st2 st3 pPos phys2 slots2 physRem slotsRem),
        let pg := st3.groups[pPos]'hpPos
        let pIdx := Pure.ctz32Pure pg.availMask
        let parentReq := Pure.sizeClassStride pSc - 4
        let st3u := { st3 with
          usageByClass := st3.usageByClass.set sc
            (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
        let pg' : Pure.GroupDesc := { pg with
          availMask := Pure.popLowestBit32 pg.availMask
          slots := pg.slots.set pIdx (.nestedGroup st3u.nextGroupId parentReq 0) }
        let childG := Pure.mkNestedChildGroup st3u pg pIdx 0 m sc (cnt - 1) parentReq
        let st' := Pure.insertNestedGroupState st3u pPos pg' sc childG
        (pg.sc = pSc ∧ pg.availMask ≠ 0#32 ∧ pg.stride = Pure.sizeClassStride pSc ∧
          pIdx < pg.slots.length ∧ ∃ pHdr3, pg.slots[pIdx]? = some (.free pHdr3)) ∧
        (∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvExceptAt st' st3u.groups.length k) ∧
        Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 ∧
        Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 ∧
        (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st0 gidLo) ∧
        st0.nextGroupId ≤ st'.nextGroupId ∧
        AllocSlotGroupsRel st0 st' ∧
        (st'.groups.map Pure.GroupDesc.physBytes).sum = (st3.groups.map Pure.GroupDesc.physBytes).sum := by
      intro st3 pPos physRem slotsRem hpPos hInv3 hOk3 hRing3 hExtra3
      intro pg pIdx parentReq st3u pg' childG st'
      obtain ⟨_, hpPos', hPgSc, hPgMaskNe, _⟩ := hOk3.inv_of_le24 (by omega)
      have hPgStride : pg.stride = Pure.sizeClassStride pSc := by
        have h := group_stride_eq_of_sc_le_23 hInv3 (List.getElem_mem hpPos) (by rw [hPgSc]; exact hpSc23)
        rw [hPgSc] at h; exact h
      have hFreeProps := Pure.AllocSlotPostOk.slot_free_props (by omega) hOk3
      obtain ⟨_, hpIdxLt, pHdr3, hpFree⟩ := hFreeProps
      have hpGetOpt : pg.slots[pIdx]? = some (.free pHdr3) := by
        rw [List.getElem?_eq_getElem hpIdxLt, hpFree.1]
      have hCntSub1 : (cnt - 1) + 1 = cnt := by omega
      have hSt'Eq : st' = { Pure.insertNestedGroupState st3 pPos pg' sc childG with
          usageByClass := st3.usageByClass.set sc
            (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 ((cnt - 1) + 1)) } := by
        dsimp only [st', st3u, Pure.insertNestedGroupState]
        rw [hCntSub1]
      have hPool : ∀ k, Pure.PoolStructInvWithInFlight st0 k →
          Pure.PoolStructInvExceptAt st' st3u.groups.length k := by
        intro k hp0
        have hp1 : Pure.PoolStructInvWithInFlight st1 k := hEmpty1.1.1 k hp0
        have hp2 : Pure.PoolStructInvWithInFlight st2 (k + 1) :=
          (hStepM.poolStructInvWithInFlight hp1 hPostM).1
        have hp3 : Pure.PoolStructInvExceptAt st3 pPos (k + 1) := hExtra3.1 (k + 1) hp2
        have hIns := Pure.PoolStructInvExceptAt_insertNestedGroup
          (pOff := 0) (sc := sc) (lastIdx := cnt - 1) (parentReq := parentReq) (childMeta := m)
          hInv3 hpPos hp3 (by rw [hPgSc]; exact hScLtP) (by rw [hPgSc]; omega)
          (by rw [hPgSc]; exact hpSc23) hPgMaskNe hRing3 ⟨hSc19, hSc16, hSc18, by omega⟩ (by omega)
        have hBase := hIns.2.1
        dsimp only at hBase
        rw [hSt'Eq]
        exact hBase
      have hChildUa0 : childG.userAllocCount = 0 := by
        unfold Pure.GroupDesc.userAllocCount
        dsimp only [childG, Pure.mkNestedChildGroup]
        simp [Pure.slotUserAllocCount]
      have hPg'Ua : pg'.userAllocCount = pg.userAllocCount := by
        unfold Pure.GroupDesc.userAllocCount
        dsimp only [pg']
        exact list_set_map_sum_eq Pure.slotUserAllocCount pg.slots hpIdxLt
          (.nestedGroup st3u.nextGroupId parentReq 0) (by rw [hpFree.1]; rfl)
      have hPg'Fm : (pg'.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) =
          (pg.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) :=
        filterMap_set_free_nested_eq pg.slots hpIdxLt hpGetOpt st3u.nextGroupId parentReq 0
      have hChildFm : (childG.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = [] := by
        dsimp only [childG, Pure.mkNestedChildGroup]
        induction (cnt - 1 + 1) with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, ih]
      have hSl02 : Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount st0 := by
        have h1 := (AllocSlotExtraPost_of_preActRel false sc req (gPos := 0) (physBudget := 0) (slotsBudget := 0) hEmpty1.1).2.1
        unfold Pure.slottedUserAllocCount at h1 ⊢; rw [hGrps21]; exact h1
      have hMm02 : Pure.mmap63UserAllocCount st2 = Pure.mmap63UserAllocCount st0 := by
        have h1 := (AllocSlotExtraPost_of_preActRel false sc req (gPos := 0) (physBudget := 0) (slotsBudget := 0) hEmpty1.1).2.2.1
        unfold Pure.mmap63UserAllocCount at h1 ⊢; rw [hGrps21]; exact h1
      have hSla02 : ∀ gidLo, Pure.slottedUserAllocCountAfter st2 gidLo = Pure.slottedUserAllocCountAfter st0 gidLo := by
        intro gidLo
        have h1 := (AllocSlotExtraPost_of_preActRel false sc req (gPos := 0) (physBudget := 0) (slotsBudget := 0) hEmpty1.1).2.2.2.1 gidLo
        unfold Pure.slottedUserAllocCountAfter at h1 ⊢; rw [hGrps21]; exact h1
      have hSetFilterSum : ∀ (p : Pure.GroupDesc → Bool),
          p pg' = p pg →
          ((st3.groups.set pPos pg').filter p |>.map Pure.GroupDesc.userAllocCount).sum =
          (st3.groups.filter p |>.map Pure.GroupDesc.userAllocCount).sum := fun p hpEq =>
        list_set_filter_sum_eq p Pure.GroupDesc.userAllocCount st3.groups hpPos pg' hpEq hPg'Ua
      have hSlEq : Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 := by
        rw [← hSl02, ← hExtra3.2.1]
        unfold Pure.slottedUserAllocCount
        simp only [st', st3u, Pure.insertNestedGroupState, List.filter_append, List.map_append,
          List.sum_append, List.filter_cons, List.filter_nil,
          show childG.sc < 48 from hSc, decide_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, hChildUa0, Nat.add_zero]
        exact hSetFilterSum (fun g => decide (g.sc < 48)) rfl
      have hMmEq : Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 := by
        rw [← hMm02, ← hExtra3.2.2.1]
        unfold Pure.mmap63UserAllocCount
        have hNe63 : (childG.sc == Pure.MMAP_SC) = false := by
          simp [childG, Pure.mkNestedChildGroup, Pure.MMAP_SC]; omega
        simp only [st', st3u, Pure.insertNestedGroupState, List.filter_append, List.map_append,
          List.sum_append, List.filter_cons, List.filter_nil, hNe63, Bool.false_eq_true,
          ↓reduceIte, List.map_nil, List.sum_nil, Nat.add_zero]
        exact hSetFilterSum (fun g => g.sc == Pure.MMAP_SC) rfl
      have hSlaEq : ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st0 gidLo := by
        intro gidLo
        rw [← hSla02 gidLo, ← hExtra3.2.2.2.1 gidLo]
        unfold Pure.slottedUserAllocCountAfter
        simp only [st', st3u, Pure.insertNestedGroupState, List.filter_append, List.map_append,
          List.sum_append, List.filter_cons, List.filter_nil]
        have hSub := hSetFilterSum (fun g => decide (g.sc < 48 ∧ gidLo ≤ g.groupId)) rfl
        rw [hSub]
        by_cases hGid : gidLo ≤ st3.nextGroupId
        · simp [childG, Pure.mkNestedChildGroup, st3u, hSc, hGid, Pure.GroupDesc.userAllocCount, Pure.slotUserAllocCount]
        · simp [childG, Pure.mkNestedChildGroup, st3u, hSc, hGid]
      have hNidLe : st0.nextGroupId ≤ st'.nextGroupId := by
        have h23 := hExtra3.2.2.2.2.1
        have h02 : st2.nextGroupId = st0.nextGroupId := hNid21.trans hEmpty1.1.2.2.2.2.2
        simp only [st', st3u, Pure.insertNestedGroupState]; omega
      have hGrpRel : AllocSlotGroupsRel st0 st' := by
        have hRel23 := hExtra3.2.2.2.2.2.1
        have hNid02 : st2.nextGroupId = st0.nextGroupId := hNid21.trans hEmpty1.1.2.2.2.2.2
        have hTrans : ∀ g3 ∈ st3.groups,
            (∃ g0 ∈ st0.groups, g3.groupId = g0.groupId ∧ g3.sc = g0.sc ∧ g3.lastIdx = g0.lastIdx ∧
              g3.mapPages = g0.mapPages ∧ g3.stride = g0.stride ∧
              (g3.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) =
                (g0.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none)) ∨
            (st0.nextGroupId ≤ g3.groupId ∧
              (g3.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = []) := by
          intro g3 hg3
          rcases hRel23.1 g3 hg3 with ⟨g2, hg2, e1, e2, e3, e4, e5, e6⟩ | ⟨hgid, hfm⟩
          · left
            obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hg2
            have hi0 : i < st0.groups.length := by rw [← hSlotRel02.1]; exact hi2
            obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hSlotRel02.2 i hi2 hi0
            exact ⟨st0.groups[i]'hi0, List.getElem_mem hi0, e1.trans f1, e2.trans f2, e3.trans f3,
              e4.trans f4, e5.trans f5, e6.trans (congrArg _ f6)⟩
          · right; exact ⟨by omega, hfm⟩
        constructor
        · intro g' hg'
          simp only [st', st3u, Pure.insertNestedGroupState, List.mem_append, List.mem_singleton] at hg'
          rcases hg' with hInSet | rfl
          · obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hInSet
            have hk3 : k < st3.groups.length := by simpa using hk
            by_cases hkp : k = pPos
            · subst hkp
              simp only [List.getElem_set_self] at hgk; subst hgk
              rcases hTrans pg (List.getElem_mem hpPos) with ⟨g0, hg0, e1, e2, e3, e4, e5, e6⟩ | ⟨hgid, hfm⟩
              · exact Or.inl ⟨g0, hg0, e1, e2, e3, e4, e5, hPg'Fm.trans e6⟩
              · exact Or.inr ⟨hgid, hPg'Fm.trans hfm⟩
            · simp only [List.getElem_set_ne (Ne.symm hkp)] at hgk; subst hgk
              exact hTrans (st3.groups[k]'hk3) (List.getElem_mem hk3)
          · right
            refine ⟨by dsimp only [childG, Pure.mkNestedChildGroup, st3u]; have := hExtra3.2.2.2.2.1; omega, hChildFm⟩
        · intro g0 hg0
          obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
          have hi2 : i < st2.groups.length := by rw [hSlotRel02.1]; exact hi0
          obtain ⟨f1, f2, f3, f4, f5, _⟩ := hSlotRel02.2 i hi2 hi0
          obtain ⟨g3, hg3, e1, e2, e3, e4, e5⟩ := hRel23.2 (st2.groups[i]'hi2) (List.getElem_mem hi2)
          obtain ⟨k, hk3, rfl⟩ := List.getElem_of_mem hg3
          by_cases hkp : k = pPos
          · subst hkp
            refine ⟨pg', ?_, e1.trans f1, e2.trans f2, e3.trans f3, e4.trans f4, e5.trans f5⟩
            simp only [st', st3u, Pure.insertNestedGroupState, List.mem_append]
            exact Or.inl (by
              have hIn : (st3.groups.set k pg')[k]'(by simpa using hk3) ∈ st3.groups.set k pg' :=
                List.getElem_mem _
              simpa using hIn)
          · refine ⟨st3.groups[k]'hk3, ?_, e1.trans f1, e2.trans f2, e3.trans f3, e4.trans f4, e5.trans f5⟩
            simp only [st', st3u, Pure.insertNestedGroupState, List.mem_append]
            exact Or.inl (by
              have hIn : (st3.groups.set pPos pg')[k]'(by simpa using hk3) ∈ st3.groups.set pPos pg' :=
                List.getElem_mem _
              simpa [List.getElem_set_ne (Ne.symm hkp)] using hIn)
      have hPhysSumEq : (st'.groups.map Pure.GroupDesc.physBytes).sum =
          (st3.groups.map Pure.GroupDesc.physBytes).sum := by
        have hChildPhys : childG.physBytes = 0 := by
          unfold Pure.GroupDesc.physBytes; dsimp only [childG, Pure.mkNestedChildGroup]
        have hMapSet : (st3.groups.set pPos pg').map Pure.GroupDesc.physBytes =
            st3.groups.map Pure.GroupDesc.physBytes := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_set]
          split
          · rename_i hEq; subst hEq; rfl
          · rfl
        simp only [st', st3u, Pure.insertNestedGroupState, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, hChildPhys, hMapSet, Nat.add_zero]
      exact ⟨⟨hPgSc, hPgMaskNe, hPgStride, hpIdxLt, pHdr3, hpGetOpt⟩,
        hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, hPhysSumEq⟩
    cases fastSmall with
    | false =>
      simp only [AllocSlotModePre] at hPre0
      obtain ⟨hPhysPre, hSlotsPre, hGuard0⟩ := hPre0
      have hPhysM : physAvail - 4096 ≤ phys2 ∧ phys2 ≤ physAvail := by
        rcases hStepM with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, hlo, hhi, _⟩ <;> omega
      have hSlotsM : slotsAvail - 2 ≤ slots2 ∧ slots2 ≤ slotsAvail := by
        rcases hStepM with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, hlo, hhi, _⟩ <;> omega
      have hGuard2 : metaShiftGuardAt vg st2 (if pSc ≤ 23 then 25 - pSc else 1) := by
        simp only [hpSc23, ↓reduceIte]
        simp only [show sc ≤ 23 by omega, ↓reduceIte] at hGuard0
        have hMaLe : st2.metaAreas.length ≤ st1.metaAreas.length + 1 := hPostM.metaAreas_length_le
        have hMa01 : st1.metaAreas.length = st0.metaAreas.length := hEmpty1.1.2.2.2.1
        exact metaShiftGuardAt_mono hGuard0 (by omega)
      refine ⟨.openStep false, rfl, ⟨by omega, by omega, hGuard2⟩,
        fun st3 pPos physRem slotsRem hpPos hInv3 hOk3 hRing3 hModePost3 => ?_⟩
      obtain ⟨hExtra3, hPrLe2, hSrLe2⟩ := hModePost3
      intro pg pIdx parentReq st3u pg' childG
      obtain ⟨⟨hPgSc, _, hPgStride, hpIdxLt, pHdr3, hpGetOpt⟩,
        hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, hPhysSumEq⟩ :=
        hCommon st3 pPos physRem slotsRem hpPos hInv3 hOk3 hRing3 hExtra3
      have hStd3 := hExtra3.2.2.2.2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hStd3
      obtain ⟨hPhysPost3, hSlotsPost3, hSmall3, hTrace3⟩ := hStd3
      obtain ⟨hHpEq3, hHsLe3, hStepTr3⟩ := hTrace3
      refine ⟨⟨hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, ?_⟩, by omega, by omega⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSmallCap :
          (∀ c < 48, (∀ g ∈ st0.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
              (st0.usageByClass.getD c 0#64).toNat < 8) →
          physAvail - smallUsagePhysCap sc req ≤ physRem := by
        intro hU0
        have hS3 := hSmall3 (hUsageLt8Transfer hU0)
        have hCapSc : smallUsagePhysCap sc req = 4096 * (Pure.allocSlotMaxDepth sc + 1) + 16384 := by
          unfold smallUsagePhysCap; simp [show sc ≤ 23 by omega]
        have hCapP : smallUsagePhysCap pSc preq = 4096 * (Pure.allocSlotMaxDepth pSc + 1) + 16384 := by
          unfold smallUsagePhysCap; simp [hpSc23]
        rw [hCapP] at hS3; rw [hCapSc]
        exact Nat.le_trans (smallUsage_nested_arith hDep hPhysM.1) hS3
      have hHeapPhysEq :
          Pure.heapPhysUsed (Pure.insertNestedGroupState st3u pPos pg' sc childG) + physRem =
            Pure.heapPhysUsed st0 + physAvail := by
        have hStepEq := hStepM.heapPhysUsed_eq hGrps21
        have h01Eq : Pure.heapPhysUsed st1 = Pure.heapPhysUsed st0 := by
          unfold Pure.heapPhysUsed
          have hP01 : (st1.groups.map Pure.GroupDesc.physBytes).sum =
              (st0.groups.map Pure.GroupDesc.physBytes).sum := by rw [← hGrps21]; exact hPhys02Eq
          rw [hEmpty1.1.2.2.2.1, hP01]
        have h3Eq : Pure.heapPhysUsed (Pure.insertNestedGroupState st3u pPos pg' sc childG) =
            Pure.heapPhysUsed st3 := by
          unfold Pure.heapPhysUsed
          rw [hPhysSumEq]
          rfl
        rw [h3Eq, hHpEq3, hStepEq, h01Eq]
      have hHeapSlotsLe :
          Pure.heapSlotsUsed st0 + slotsAvail ≤
            Pure.heapSlotsUsed (Pure.insertNestedGroupState st3u pPos pg' sc childG) + slotsRem := by
        have hStepLe := hStepM.heapSlotsUsed_le hGrps21
        have h01Eq : Pure.heapSlotsUsed st1 = Pure.heapSlotsUsed st0 := by
          unfold Pure.heapSlotsUsed Pure.mappedGroupCount
          have hMc : (st1.groups.filter fun g => decide (0 < g.mapPages)).length =
              (st0.groups.filter fun g => decide (0 < g.mapPages)).length :=
            (Pure.GroupsSlotRel.filter_len_eq ⟨hEmpty1.1.2.1, hEmpty1.1.2.2.1⟩
              (fun g => decide (0 < g.mapPages)) (fun _ _ _ _ _ e4 _ _ => by rw [e4]))
          rw [hEmpty1.1.2.2.2.1, hMc]
        have h3Eq : Pure.heapSlotsUsed (Pure.insertNestedGroupState st3u pPos pg' sc childG) =
            Pure.heapSlotsUsed st3 := by
          unfold Pure.heapSlotsUsed Pure.mappedGroupCount
          have hChildMp : childG.mapPages = 0 := rfl
          have hSetFl : ((st3.groups.set pPos pg').filter fun g => decide (0 < g.mapPages)).length =
              (st3.groups.filter fun g => decide (0 < g.mapPages)).length :=
            list_set_filter_len_eq (fun g => decide (0 < g.mapPages)) st3.groups hpPos pg' rfl
          simp only [Pure.insertNestedGroupState, st3u, List.filter_append, List.filter_cons,
            List.filter_nil, hChildMp, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.length_append, List.length_nil, Nat.add_zero, hSetFl]
        rw [h3Eq]; omega
      refine ⟨by omega, by omega, hSmallCap, hHeapPhysEq, hHeapSlotsLe, ?_⟩
      refine Pure.AllocSlotStepTrace.nested (pHdr3 := pHdr3) (pg' := pg') (childG := childG)
        ⟨hSc19, hSc16, hSc18, hScLtP, hpSc23⟩ ⟨hCnt2, hCnt31⟩ hCntEq hFit ⟨rfl, hpScEq⟩
        hAllEmpty0 ⟨hSlotRel02, hUsg02, hMasks02, hMetaSup02⟩
        (fun k hp0 => (hStepM.poolStructInvWithInFlight (hEmpty1.1.1 k hp0) hPostM).1)
        hStepTr3 hExtra3.1
        ⟨hpPos, hPgSc, hpIdxLt, hpGetOpt, rfl, rfl, rfl, rfl, rfl,
          by dsimp only [pg', st3u]; rw [hPgStride],
          rfl, rfl, rfl, by dsimp only [childG, Pure.mkNestedChildGroup]; rw [show cnt - 1 + 1 = cnt by omega],
          rfl, rfl, rfl⟩
    | true =>
      simp only [AllocSlotModePre] at hPre0
      obtain ⟨hUsageLt8, hMetaSup0, hModeDisj⟩ := hPre0
      have hIn8 : (st0.usageByClass.getD sc 0#64).toNat < 8 := hUsageLt8 sc hSc hAllEmpty0
      rcases hStepM with ⟨_, hMa21, hCnt21, hP2Eq, hS2Eq⟩ | ⟨hF, _⟩
      · have hChainAndPhys : Pure.isSwissSmallChainSc sc = true ∧ 8192 ≤ physAvail ∧ 2 ≤ slotsAvail := by
          rcases hModeDisj with ⟨h39, _⟩ | ⟨hScCase, _, hSlots⟩ | ⟨gPos0, hg0, rest0, hRing0, hNe0⟩
          · omega
          · rcases hScCase with ⟨hCh, hPhysFn⟩ | ⟨h3236, _⟩
            · have hP := hPhysFn hAllEmpty0
              simp only [show sc ≤ 23 by omega, ↓reduceIte] at hP
              exact ⟨hCh, hP, hSlots⟩
            · rcases h3236 with rfl | rfl <;> omega
          · exfalso
            have hSc0 : (st0.groups[gPos0]'hg0).sc = sc := by
              have hLen0 : sc < st0.activeRings.length := by rw [hInv0.2.2.2.2.2.2.2.1]; exact hSc
              have hGet0 := List.getElem?_eq_getElem hLen0
              rw [hRing0] at hGet0
              have hRingEq := Option.some.inj hGet0.symm
              have hRings := hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hLen0
              rw [hRingEq] at hRings
              obtain ⟨g', hg'Mem, hgid', hg'Sc⟩ := hRings.2.1 _ List.mem_cons_self
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'Mem
              have hnd := hInv0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hjeq := Pure.nodup_map_getElem_eq hnd hj hg0 hgid'
              subst hjeq; exact hg'Sc
            obtain ⟨hAv0, hFm0⟩ := hAllEmpty0 _ (List.getElem_mem hg0) hSc0
            rw [hAv0, hFm0] at hNe0; exact hNe0 rfl
        have hChainP : Pure.isSwissSmallChainSc pSc = true := hChainStep hChainAndPhys.1 hIn8
        have hPScStride2048 : Pure.sizeClassStride pSc ≤ 2048 :=
          (by decide : ∀ s : Fin 24, Pure.sizeClassStride s.val ≤ 2048) ⟨pSc, by omega⟩
        have hGeTrimP : Pure.sizeClassStride pSc + 16 ≤ AsmCore.pageAlignUp (preq + 20) := by
          unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
        have hPre2 : AllocSlotFastSmallPre pSc preq st2 phys2 slots2 := by
          refine ⟨hUsageLt8Transfer hUsageLt8, ?_, Or.inr (Or.inl ⟨Or.inl ⟨hChainP, fun _ => ?_⟩, hGeTrimP, by omega⟩)⟩
          · have hSum10 := hEmpty1.1.2.2.2.2.1
            omega
          · simp only [hpSc23, ↓reduceIte]; omega
        refine ⟨.openStep true, rfl, hPre2,
          fun st3 pPos physRem slotsRem hpPos hInv3 hOk3 hRing3 hModePost3 => ?_⟩
        obtain ⟨hExtra3, hPrLe2, hSrLe2⟩ := hModePost3
        intro pg pIdx parentReq st3u pg' childG
        obtain ⟨⟨_, _, _, _, _, _⟩,
          hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, hPhysSumEq⟩ :=
          hCommon st3 pPos physRem slotsRem hpPos hInv3 hOk3 hRing3 hExtra3
        have hFast3 := hExtra3.2.2.2.2.2.2
        simp only [↓reduceIte] at hFast3
        obtain ⟨hMa32, hCnt32, hMmapDisj3⟩ := hFast3
        refine ⟨⟨hPool, hSlEq, hMmEq, hSlaEq, hNidLe, hGrpRel, ?_⟩, by omega, by omega⟩
        simp only [↓reduceIte]
        have hMaEq : (Pure.insertNestedGroupState st3u pPos pg' sc childG).metaAreas.length =
            st0.metaAreas.length := by
          simp only [Pure.insertNestedGroupState, st3u]
          rw [hMa32, hMa21, hEmpty1.1.2.2.2.1]
        have hCntEqTot :
            (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups.length +
              (Pure.insertNestedGroupState st3u pPos pg' sc childG).freeMetaRing.length +
              (Pure.insertNestedGroupState st3u pPos pg' sc childG).availMetaCount =
            st0.groups.length + st0.freeMetaRing.length + st0.availMetaCount := by
          simp only [Pure.insertNestedGroupState, st3u, List.length_append, List.length_set,
            List.length_singleton]
          have hLen01 := hEmpty1.1.2.1
          have hSum01 := hEmpty1.1.2.2.2.2.1
          have hLen21 : st2.groups.length = st1.groups.length := congrArg List.length hGrps21
          omega
        refine ⟨hMaEq, hCntEqTot, ?_⟩
        rcases hMmapDisj3 with ⟨hNoMp3, hPhys32, hPrEq2, hSrEq2⟩ |
            ⟨newG, hNewMem3, hNewMpPos, hNewGid2, hNewAllEmpty2, hOldOrNew3, hPhysSum3, hPrEq3, hSrEq3, hCase3⟩
        · left
          refine ⟨fun g' hg' hMp' => ?_, by rw [hPhysSumEq, hPhys32, hPhys02Eq], by omega, by omega⟩
          simp only [Pure.insertNestedGroupState, st3u, List.mem_append, List.mem_singleton] at hg'
          rcases hg' with hInSet | rfl
          · obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hInSet
            have hk3 : k < st3.groups.length := by simpa using hk
            have hEx2 : ∃ g2 ∈ st2.groups, g'.groupId = g2.groupId := by
              by_cases hkp : k = pPos
              · subst hkp
                simp only [List.getElem_set_self] at hgk; subst hgk
                exact hNoMp3 pg (List.getElem_mem hpPos) hMp'
              · simp only [List.getElem_set_ne (Ne.symm hkp)] at hgk; subst hgk
                exact hNoMp3 (st3.groups[k]'hk3) (List.getElem_mem hk3) hMp'
            obtain ⟨g2, hg2, hgid⟩ := hEx2
            obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hg2
            have hi0 : i < st0.groups.length := by rw [← hSlotRel02.1]; exact hi2
            exact ⟨st0.groups[i]'hi0, List.getElem_mem hi0, hgid.trans (hSlotRel02.2 i hi2 hi0).1⟩
          · simp [childG, Pure.mkNestedChildGroup] at hMp'
        · right
          -- Witness is `pg'` if `newG` is at `pPos` (`newG.groupId = pg.groupId`), else `newG` itself
          obtain ⟨jNew, hjNew, hGetNew⟩ := List.getElem_of_mem hNewMem3
          have hAllEmpty0ForNew : ∀ g0 ∈ st0.groups, g0.sc = newG.sc →
              g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
            intro g0 hg0 hg0Sc
            obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
            have hi2 : i < st2.groups.length := by rw [hSlotRel02.1]; exact hi0
            have hSc2 : (st2.groups[i]'hi2).sc = newG.sc := (hSlotRel02.2 i hi2 hi0).2.1.trans hg0Sc
            have hE2 := hNewAllEmpty2 (st2.groups[i]'hi2) (List.getElem_mem hi2) hSc2
            have hM := hMasks02 i hi2 hi0
            exact ⟨hM.1.symm.trans hE2.1, hM.2.symm.trans hE2.2⟩
          have hRetProp := hCase3.2.1 ⟨Or.inl hChainP, hGeTrimP⟩
          have hNewPropFromWit : ∀ (w : Pure.GroupDesc),
              w ∈ (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups →
              w.groupId = newG.groupId → w.sc = newG.sc → w.lastIdx = newG.lastIdx →
              w.mapPages = newG.mapPages → w.stride = newG.stride → w.physBytes = newG.physBytes →
              (∀ g' ∈ (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups,
                0 < g'.mapPages → g'.groupId = w.groupId ∨ ∃ g0 ∈ st0.groups, g'.groupId = g0.groupId) →
              ∃ newG', newG' ∈ (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups ∧
                0 < newG'.mapPages ∧ st0.nextGroupId ≤ newG'.groupId ∧
                (∀ g0 ∈ st0.groups, g0.sc = newG'.sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
                (∀ g' ∈ (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups,
                  0 < g'.mapPages → g'.groupId = newG'.groupId ∨ ∃ g0 ∈ st0.groups, g'.groupId = g0.groupId) ∧
                ((Pure.insertNestedGroupState st3u pPos pg' sc childG).groups.map Pure.GroupDesc.physBytes).sum =
                  (st0.groups.map Pure.GroupDesc.physBytes).sum + newG'.physBytes ∧
                physRem + newG'.physBytes = physAvail ∧
                slotsRem + 2 = slotsAvail ∧
                ((39 ≤ sc ∧ 1 ≤ req ∧ AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 →
                    st3u.groups.length < (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups.length ∧
                    (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups[st3u.groups.length]? = some newG' ∧
                    newG'.sc = sc ∧ newG'.lastIdx = 0 ∧
                    newG'.physBytes = AsmCore.pageAlignUp (req + 20) ∧
                    newG'.stride < Pure.sizeClassStride sc) ∧
                  ((Pure.isSwissSmallChainSc sc = true ∨ sc = 32) ∧
                      Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) →
                    Pure.isSwissRetainedRootSc newG'.sc = true ∧
                    newG'.sc ≤ 32 ∧
                    (Pure.isSwissSmallChainSc sc = true → newG'.sc ≤ 29) ∧
                    1 ≤ newG'.lastIdx ∧
                    (newG'.sc % 4 = 0 ∨ newG'.sc % 4 = 2 → 2 ≤ newG'.lastIdx) ∧
                    Pure.sizeClassStride newG'.sc ≤ newG'.stride ∧
                    newG'.physBytes ≤ Pure.maxSmallRootPhys newG'.sc) ∧
                  (sc = 36 ∧ Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) →
                    Pure.isSwissRetainedRootSc newG'.sc = true ∧
                    newG'.sc = 36 ∧
                    Pure.sizeClassStride 36 ≤ newG'.stride ∧
                    newG'.physBytes ≤ Pure.maxSmallRootPhys 36 ∧
                    (2 ≤ newG'.lastIdx ∨
                      (st3u.groups.length < (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups.length ∧
                        (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups[st3u.groups.length]? = some newG' ∧
                        newG'.lastIdx = 0 ∧ newG'.physBytes = AsmCore.pageAlignUp (req + 20))))) := by
            intro w hwMem hwId hwSc hwLast hwMp hwStr hwPhys hwAll
            refine ⟨w, hwMem, by omega, by rw [hwId, ← hEmpty1.1.2.2.2.2.2, ← hNid21]; exact hNewGid2,
              fun g0 hg0 hg0Sc => hAllEmpty0ForNew g0 hg0 (hg0Sc.trans hwSc), hwAll,
              by rw [hPhysSumEq, hPhysSum3, hPhys02Eq, hwPhys], by omega, by omega,
              ⟨fun h39 => by omega, fun _ => ?_, fun h36 => by omega⟩⟩
            rw [hwSc, hwLast, hwStr, hwPhys]
            exact ⟨hRetProp.1, hRetProp.2.1, fun _ => hRetProp.2.2.1 hChainP,
              hRetProp.2.2.2.1, hRetProp.2.2.2.2.1, hRetProp.2.2.2.2.2.1, hRetProp.2.2.2.2.2.2⟩
          have hAllGid : ∀ g' ∈ (Pure.insertNestedGroupState st3u pPos pg' sc childG).groups,
              0 < g'.mapPages → g'.groupId = newG.groupId ∨ ∃ g0 ∈ st0.groups, g'.groupId = g0.groupId := by
            intro g' hg' hMp'
            simp only [Pure.insertNestedGroupState, st3u, List.mem_append, List.mem_singleton] at hg'
            rcases hg' with hInSet | rfl
            · obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hInSet
              have hk3 : k < st3.groups.length := by simpa using hk
              have hG3 : g'.groupId = (st3.groups[k]'hk3).groupId ∧ 0 < (st3.groups[k]'hk3).mapPages := by
                by_cases hkp : k = pPos
                · subst hkp; simp only [List.getElem_set_self] at hgk; subst hgk; exact ⟨rfl, hMp'⟩
                · simp only [List.getElem_set_ne (Ne.symm hkp)] at hgk; subst hgk; exact ⟨rfl, hMp'⟩
              rcases hOldOrNew3 (st3.groups[k]'hk3) (List.getElem_mem hk3) hG3.2 with hEqN | ⟨g2, hg2, hgid⟩
              · exact Or.inl (hG3.1.trans hEqN)
              · right
                obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hg2
                have hi0 : i < st0.groups.length := by rw [← hSlotRel02.1]; exact hi2
                exact ⟨st0.groups[i]'hi0, List.getElem_mem hi0, hG3.1.trans (hgid.trans (hSlotRel02.2 i hi2 hi0).1)⟩
            · simp [childG, Pure.mkNestedChildGroup] at hMp'
          by_cases hjEq : jNew = pPos
          · subst hjEq
            have hPgEqNew : pg = newG := hGetNew
            refine hNewPropFromWit pg' ?_
              (by simp only [pg', hPgEqNew]) (by simp only [pg', hPgEqNew])
              (by simp only [pg', hPgEqNew]) (by simp only [pg', hPgEqNew])
              (by unfold Pure.GroupDesc.stride; simp only [pg', hPgEqNew])
              (by unfold Pure.GroupDesc.physBytes; simp only [pg', hPgEqNew])
              (by intro g' hg' hMp'; rw [show pg'.groupId = newG.groupId by simp only [pg', hPgEqNew]]; exact hAllGid g' hg' hMp')
            simp only [Pure.insertNestedGroupState, st3u, List.mem_append]
            exact Or.inl (by
              have hIn : (st3.groups.set jNew pg')[jNew]'(by simpa using hjNew) ∈ st3.groups.set jNew pg' :=
                List.getElem_mem _
              simpa using hIn)
          · refine hNewPropFromWit newG ?_ rfl rfl rfl rfl rfl rfl hAllGid
            simp only [Pure.insertNestedGroupState, st3u, List.mem_append]
            exact Or.inl (by
              have hIn : (st3.groups.set pPos pg')[jNew]'(by simpa using hjNew) ∈ st3.groups.set pPos pg' :=
                List.getElem_mem _
              simpa [List.getElem_set_ne (Ne.symm hjEq), hGetNew] using hIn)
      · cases hF

/-- Mode-parameterized nested-group finalize packer (`B83 -> B116 -> B36`) into
    `AllocSlotModeStrongPost` (unifying `.legacy` and `.openStep`). -/
public theorem nested_mode_finalize_pack {vg : VaGranularity} {pl : LinkPlacement}
    {mode : AllocSlotMode} {sc req physAvail slotsAvail physRem slotsRem pPos pOff lastIdx parentReq : Nat}
    {st0 st3 : Pure.MallocngState} {childMeta vUnused : BitVec 64}
    (hInv3 : Pure.MallocngStateInv st3) (hVa3 : X86VaBounds st3)
    (hpPos : pPos < st3.groups.length)
    (hsc : sc < 48) (_hReqLt : req < Pure.MMAP_THRESHOLD)
    (hReqFit : req + 4 ≤ Pure.sizeClassStride sc)
    (hScLtP : sc < (st3.groups[pPos]'hpPos).sc)
    (hpSc48 : (st3.groups[pPos]'hpPos).sc < 48)
    (hpMaskNe : (st3.groups[pPos]'hpPos).availMask ≠ 0#32)
    (hRing0 : st3.activeRings[sc]? = some [])
    (hCm : CarvedMetaOk st3 childMeta)
    (hMetaVa : childMeta.toNat + Pure.META_STRIDE_BYTES ≤ X86_USER_VA_LIMIT.toNat)
    (hLast : lastIdx < 32)
    (hpOffLe : pOff ≤ 255)
    (hpFit : 16 * pOff + parentReq + 4 ≤ (st3.groups[pPos]'hpPos).stride)
    (hcSmall : (lastIdx + 1) * Pure.sizeClassStride sc ≤ 0xfffff)
    (hcFit : 12 + (lastIdx + 1) * Pure.sizeClassStride sc ≤ parentReq)
    (hTbl3 : st3.allocTable = st0.allocTable)
    (hLow3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (hMono3 : Pure.AllocSlotMetaMono st0 st3)
    (hModePost :
      let pg := st3.groups[pPos]'hpPos
      let pIdx := Pure.ctz32Pure pg.availMask
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
      let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff childMeta sc lastIdx parentReq
      AllocSlotModePost mode sc req physAvail slotsAvail physRem slotsRem st3.groups.length st0
        (Pure.insertNestedGroupState st3 pPos pg' sc childG)) :
    let pg := st3.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' : Pure.GroupDesc := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st3 pg pIdx pOff childMeta sc lastIdx parentReq
    let st' := Pure.insertNestedGroupState st3 pPos pg' sc childG
    let poppedChildG := { childG with availMask := Pure.popLowestBit32 childG.availMask }
    (AllocCtx (pl.atomAddr malloc_contextAtomId) st' ∗
     sepList (MetaAreaAt x86VmResources vg st3.secret) st3.metaAreas ∗
     FreeMetaRingSep st3.freeMetaRing ∗
     sepList MetaSlot (st3.groups.set pPos pg') ∗
     MetaSlot poppedChildG ∗
     sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
     GroupAt x86VmResources vg childG ∗
     X86.brkOwn st3.brkStart st3.brkCur ∗
     SlabPool x86VmResources vg physRem slotsRem ∗
     AllocatorExtraInv physRem st3) ⊢
      AllocSlotModeStrongPost vg pl mode sc req physAvail slotsAvail st0
        [.int .w64 0#64, .int .w64 vUnused] := by
  intro pg pIdx pg' childG st' poppedChildG
  obtain ⟨hGPos, hOk', hVa', hHead', hCtz0, hTbl', hLow', hMono', hSumEq⟩ :=
    nested_finalize_pure hInv3 hVa3 hpPos hsc hReqFit hScLtP hpSc48 hpMaskNe hRing0
      hCm hMetaVa hLast hpOffLe hpFit hcSmall hcFit hTbl3 hLow3 hMono3
  have hGetChild : st'.groups[st3.groups.length]'hGPos = childG := by
    simp [st', Pure.insertNestedGroupState]
  have hMetaList : (sepList MetaSlot (st3.groups.set pPos pg') ∗ MetaSlot poppedChildG) =
      sepList MetaSlot (st'.groups.set st3.groups.length
        { st'.groups[st3.groups.length]'hGPos with
          availMask := Pure.popLowestBit32 (st'.groups[st3.groups.length]'hGPos).availMask }) := by
    have hPopEq :
        { st'.groups[st3.groups.length]'hGPos with
          availMask := Pure.popLowestBit32 (st'.groups[st3.groups.length]'hGPos).availMask } =
        poppedChildG := by
      rw [hGetChild]
    rw [hPopEq]
    have hSetEq : st'.groups.set st3.groups.length poppedChildG =
        (st3.groups.set pPos pg') ++ [poppedChildG] := by
      have hSetApp : ∀ (xs : List Pure.GroupDesc) (a b : Pure.GroupDesc),
          (xs ++ [a]).set xs.length b = xs ++ [b] := by
        intro xs a b; induction xs with
        | nil => rfl
        | cons x xs ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]
      have hL : (st3.groups.set pPos pg').length = st3.groups.length := List.length_set
      change ((st3.groups.set pPos pg') ++ [childG]).set st3.groups.length poppedChildG = _
      rw [← hL, hSetApp]
    rw [hSetEq, sepList_append, sepList_cons, sepList_nil, X86.sepConj_emp]
  have hGrpList : (sepList (GroupAt x86VmResources vg) (st3.groups.set pPos pg') ∗
        GroupAt x86VmResources vg childG) =
      sepList (GroupAt x86VmResources vg) st'.groups := by
    simp only [st', Pure.insertNestedGroupState, sepList_append, sepList_cons, sepList_nil,
      X86.sepConj_emp]
  have hExtra : AllocatorExtraInv physRem st3 ⊢ AllocatorExtraInv physRem st' := by
    unfold AllocatorExtraInv
    rw [X86.sepConj_comm (if 0 < st3.availMetaAreas then _ else _)]
    refine X86.pure_sepConj_elim_left fun ⟨hP, hA, hB⟩ => ?_
    have hP' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤
        X86_MAX_HEAP_PHYS_INIT := by
      rw [hSumEq]; exact hP
    have hA' : 0 < st'.availMetaAreas →
        st'.availMetaAreaBrk.toNat + 4096 * st'.availMetaAreas ≤ X86_USER_VA_LIMIT.toNat := hA
    have hB' : st'.brkStart.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat := hB
    exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm)
      (X86.sepConj_mono_right _ (X86.pure_intro ⟨hP', hA', hB'⟩))
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ hExtra))))))))) ?_
  have hPack := allocSlotModeStrongPost_pack (vg := vg) (pl := pl) (mode := mode)
    (sc := sc) (req := req) (physAvail := physAvail) (slotsAvail := slotsAvail)
    (physRem := physRem) (slotsRem := slotsRem) (gPos := st3.groups.length)
    (st := st0) (st' := st') (rIdx := 0#64) (vUnused := vUnused)
    hGPos (by rw [hCtz0]; rfl) hOk' hHead' hTbl' hLow' hMono' hModePost
  refine X86.Entails.trans ?_ hPack
  unfold PostPopUnlockedHeap
  dsimp only
  rw [← hMetaList, ← hGrpList]
  have hSecEq : st'.secret = st3.secret := rfl
  have hMaEq : st'.metaAreas = st3.metaAreas := rfl
  have hFmEq : st'.freeMetaRing = st3.freeMetaRing := rfl
  have hBrkSEq : st'.brkStart = st3.brkStart := rfl
  have hBrkCEq : st'.brkCur = st3.brkCur := rfl
  rw [hSecEq, hMaEq, hFmEq, hBrkSEq, hBrkCEq]
  refine X86.pure_sepConj_intro_left hVa' ?_
  sep_perm

end VerifiedLibraries.MallocngX86.AllocSlot
