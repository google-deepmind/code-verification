/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Spec
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `Poly::compute_at` Verification (`LibsignalBinary.Proofs.Spqr.PolyEval`)

Pure totality (`polyComputeAt_eq_ok`) and `0-sorry` `AbiCallOk` contracts for `Poly::compute_at`
(`polyComputeAtAtom`) on `SpqrCpuStorageHwReady` and `SpqrOnceStorageInv` (`AT_HWCAP = 0x2319fb#64`) in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyEval
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Obj (pageOf)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow
  Reaches sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right sepConj_elim_right pure_sepConj_intro_left sepExists_sepConj_left bupd_frame_r ptsTo_uninit_of_full
  ptsToUninit_add ptsTo_append ptsTo_nil)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund mallocRetainedCost
  mallocPhysCost_eq_refund_add_retained mallocRetainedCost_le)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open VerifiedLibraries.RustStd.Pure (ONCE_COMPLETE ONCE_INCOMPLETE)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocSpec_frameX16 unifiedRdlDeallocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly)
open CryptoVerification.LibsignalSpqrV1.unaccelerated (polyMul)
open CryptoVerification.LibsignalSpqrV1.reduce (reduceByteEntry)
open LibsignalBinary.Proofs.Spqr.Defs (gf16ListLeBytes gf16ListLeBytes_length)
open LibsignalBinary.Proofs.Spqr.CpuCheck (storageAtom initAtom forceVtableAtom SpqrCpuStorageReadyAt SpqrCpuInitDeps spqrWritableInit_unpack storage_add16_align4)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (reduceBytesAtom dup_roData_reduceBytes ubfx16_x9_eq zext64_trunc32_xor)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (gf16Mul2UnreducedAtom SpqrCpuStorageHwReady SpqrOnceStorageAt SpqrOnceStorageInv spqrOnceStorageInv_of_init
  spqrOnceStorageInv_of_ready spqrCpuStorageReadyAt_hw reaches_pure_4th spqr_once_call_unpacked_sym_ok mul2UnreducedOut gf16_mul2_unreduced_atom_ok polyReduce_polyMul_comm
  lsr56_unred_eq lsr32_unred_eq eor_reduce_final_eq)
open LibsignalBinary.Proofs.Spqr.Gf16 (Gf16Placement Gf16CodeCtx)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecPlacement SpqrRawVecCodeCtx rawVecGrowOneCap
  rawVecGrowOneFreshUnifiedSpec_frameX16 rawVecGrowOneFreshUnifiedSpec_frameX30
  rawVecGrowOneGrowUnifiedSpec_frameX16 rawVecGrowOneGrowUnifiedSpec_frameX30
  grow_one_gf16_fresh_alloc_ok grow_one_gf16_grow_alloc_ok)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyComputeAtAtom SpqrPolyExtDeps gf16ListLeBytes_nil gf16ListLeBytes_cons gf16ListLeBytes_append reclaim_flatVec_buf_gen)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocSpec_frameX16 unifiedRdlDeallocSpec_frameX30
  rawVecGrowOneFreshUnifiedSpec_frameX16 rawVecGrowOneFreshUnifiedSpec_frameX30
  rawVecGrowOneGrowUnifiedSpec_frameX16 rawVecGrowOneGrowUnifiedSpec_frameX30

/-! ## 1. Pure Totality, Placement, Heap Accounting, & `AbiSpec` Contracts -/
/-- Total powers-table loop computing `[1, x, x^2, ..., x^(len - 1)]` via `i / 2` and `i / 2 + i % 2`. -/
@[expose] def computeAtPowersPure : Nat → Nat → List GF16 → List GF16
  | _, 0, xs => xs
  | i, rem + 1, xs => computeAtPowersPure (i + 1) rem
      (xs ++ [GF16.mul (xs.getD (i / 2) GF16.ZERO) (xs.getD (i / 2 + i % 2) GF16.ZERO)])
/-- Total pure evaluation value of `Poly.computeAt p x`. -/
@[expose] def polyComputeAtVal (p : Poly) (x : GF16) : GF16 :=
  let len := p.coefficients.length
  let xs := if len ≤ 2 then [GF16.ONE, x] else computeAtPowersPure 2 (len - 2) [GF16.ONE, x]
  (p.coefficients.zip xs).foldl (fun out (a, b) => GF16.add out (GF16.mul a b)) GF16.ZERO
theorem computeAtPowersPure_length :
    ∀ (rem i : Nat) (xs : List GF16), (computeAtPowersPure i rem xs).length = xs.length + rem
  | 0, _, xs => by simp [computeAtPowersPure]
  | rem + 1, i, xs => by
    simp only [computeAtPowersPure, computeAtPowersPure_length rem (i + 1), List.length_append,
      List.length_singleton]; omega
private theorem getElem?_eq_some_getD_gf16 (xs : List GF16) (idx : Nat) (h : idx < xs.length) : xs[idx]? = some (xs.getD idx GF16.ZERO) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
theorem computeAtPowersLoop_eq_ok :
    ∀ (rem i : Nat) (xs : List GF16), 2 ≤ i → i ≤ xs.length →
      Poly.computeAtPowersLoop i rem xs = .ok (computeAtPowersPure i rem xs)
  | 0, _, _, _, _ => rfl
  | rem + 1, i, xs, _, _ => by
    simp only [Poly.computeAtPowersLoop, computeAtPowersPure, getElem?_eq_some_getD_gf16 xs (i / 2) (by omega),
      getElem?_eq_some_getD_gf16 xs (i / 2 + i % 2) (by omega)]
    apply computeAtPowersLoop_eq_ok rem (i + 1) _ (by omega); rw [List.length_append, List.length_singleton]; omega
/-- `Poly.computeAt` never panics (`boundsCheck` is unreachable for all `p` and `x`). -/
theorem polyComputeAt_eq_ok (p : Poly) (x : GF16) : Poly.computeAt p x = .ok (polyComputeAtVal p x) := by
  unfold Poly.computeAt polyComputeAtVal; by_cases hle : p.coefficients.length ≤ 2
  · simp [hle]
  · simp only [hle, ↓reduceIte]; rw [computeAtPowersLoop_eq_ok (p.coefficients.length - 2) 2 [GF16.ONE, x] (Nat.le_refl 2) (Nat.le_refl 2)]; rfl
/-- Placement obligations for `Poly::compute_at` (`polyComputeAtAtom`) and its callees. -/
structure SpqrPolyEvalPlacement (pl : LinkPlacement) : Prop where
  gf16 : Gf16Placement pl := by exact {}
  rawVec : SpqrRawVecPlacement pl := by exact {}
  ven_compute_at : ∀ off ∈ [0x34, 0x40, 0x114, 0x184, 0x1f8, 0x24c, 0x27c, 0x2b4, 0x2d4],
    pl.veneerAt polyComputeAtAtom.id off = none := by decide
/-- Persistent `.text` + `.rodata` bundle for `Poly::compute_at`. -/
@[expose] def SpqrPolyEvalCodeCtx (pl : LinkPlacement) : SepProp := CodeAtomLoaded polyComputeAtAtom pl ∗ Gf16CodeCtx pl ∗ SpqrRawVecCodeCtx pl
instance instSepPersistentSpqrPolyEvalCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrPolyEvalCodeCtx pl) := by unfold SpqrPolyEvalCodeCtx; infer_instance
/-- Peak physical heap bytes required prior to `Poly::compute_at` on `len` coefficients (allocator-parametric). -/
@[expose] def polyComputeAtPhysNeedGen (allocPhys reallocPhys : Nat → Nat) : Nat → Nat
  | 0 => allocPhys 8 | 1 => allocPhys 2 + reallocPhys 8 | len => allocPhys (2 * len)
/-- Net physical heap bytes retained after `Poly::compute_at` frees `xs` (allocator-parametric). -/
@[expose] def polyComputeAtPhysCostGen (allocPhys reallocPhys freeRefund : Nat → Nat) : Nat → Nat
  | 0 => allocPhys 8 - freeRefund 8
  | 1 => (allocPhys 2 - freeRefund 2) + (reallocPhys 8 - freeRefund 8)
  | len => allocPhys (2 * len) - freeRefund (2 * len)
/-- VA-slot budget required and consumed by `Poly::compute_at` on `len` coefficients (allocator-parametric). -/
@[expose] def polyComputeAtSlotsCostGen (allocSlots reallocSlots : Nat → Nat) : Nat → Nat
  | 0 => allocSlots 8 | 1 => allocSlots 2 + reallocSlots 8 | len => allocSlots (2 * len)
/-- Peak physical heap bytes required prior to `Poly::compute_at` on `len` coefficients. -/
@[expose] def polyComputeAtPhysNeed : Nat → Nat
  | 0 => mallocPhysCost 8 | 1 => mallocPhysCost 2 + reallocPhysCost 8 | len => mallocPhysCost (2 * len)
/-- Net physical heap bytes retained in `mallocng` pools after `Poly::compute_at` frees `xs`. -/
@[expose] def polyComputeAtPhysCost : Nat → Nat
  | 0 => mallocRetainedCost 8 | 1 => mallocRetainedCost 2 + mallocRetainedCost 8 | len => mallocRetainedCost (2 * len)
/-- `mallocng` VA-slot budget required and consumed by `Poly::compute_at` on `len` coefficients. -/
@[expose] def polyComputeAtSlotsCost : Nat → Nat
  | 0 => mallocSlotsCost 8 | 1 => mallocSlotsCost 2 + reallocSlotsCost 8 | len => mallocSlotsCost (2 * len)
theorem polyComputeAtPhysNeedGen_malloc (len : Nat) :
    polyComputeAtPhysNeedGen mallocPhysCost reallocPhysCost len = polyComputeAtPhysNeed len := by
  rcases len with _ | _ | _ <;> rfl
theorem polyComputeAtPhysCostGen_malloc (len : Nat) :
    polyComputeAtPhysCostGen mallocPhysCost reallocPhysCost freePhysRefund len = polyComputeAtPhysCost len := by
  rcases len with _ | _ | n
  · simp only [polyComputeAtPhysCostGen, polyComputeAtPhysCost]; have := mallocPhysCost_eq_refund_add_retained 8; omega
  · simp only [polyComputeAtPhysCostGen, polyComputeAtPhysCost, reallocPhysCost]
    have := mallocPhysCost_eq_refund_add_retained 2; have := mallocPhysCost_eq_refund_add_retained 8; omega
  · simp only [polyComputeAtPhysCostGen, polyComputeAtPhysCost]
    have := mallocPhysCost_eq_refund_add_retained (2 * (n + 1 + 1)); omega
theorem polyComputeAtSlotsCostGen_malloc (len : Nat) :
    polyComputeAtSlotsCostGen mallocSlotsCost reallocSlotsCost len = polyComputeAtSlotsCost len := by
  rcases len with _ | _ | _ <;> rfl
theorem polyComputeAtPhysCost_le_need (len : Nat) : polyComputeAtPhysCost len ≤ polyComputeAtPhysNeed len := by
  rcases len with _ | _ | n
  · simp only [polyComputeAtPhysCost, polyComputeAtPhysNeed]; rw [mallocPhysCost_eq_refund_add_retained 8]; omega
  · simp only [polyComputeAtPhysCost, polyComputeAtPhysNeed, reallocPhysCost]; rw [mallocPhysCost_eq_refund_add_retained 2, mallocPhysCost_eq_refund_add_retained 8]; omega
  · change mallocRetainedCost (2 * (n + 2)) ≤ mallocPhysCost (2 * (n + 2)); rw [mallocPhysCost_eq_refund_add_retained (2 * (n + 2))]; omega
theorem polyComputeAtPhysCost_le : ∀ len : Nat, polyComputeAtPhysCost len ≤ 1081344
  | 0 | 1 => by decide
  | n + 2 => mallocRetainedCost_le (2 * (n + 2))
theorem polyComputeAtSlotsCost_le : ∀ len : Nat, polyComputeAtSlotsCost len ≤ 68
  | 0 | 1 => by decide
  | n + 2 => by simp only [polyComputeAtSlotsCost, mallocSlotsCost]; split <;> decide
/-- Reusable pure reduction identity for inline `accelerated::mul2_unreduced(a, b, 0)` + `REDUCE_BYTES`. -/
theorem accel_mul1_reduce_eq (a b : GF16) :
    let p := polyMul b.value a.value
    let v1 := p ^^^ ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (reduceByteEntry ((v1 >>> 16).truncate 8)) ^^^
        BitVec.zeroExtend 64 v1))).truncate 16 = (GF16.mul a b).value := by
  cases a; cases b; exact (eor_reduce_final_eq _).trans (polyReduce_polyMul_comm _ _)
theorem ptsTo_gf16_cons (base : BitVec 64) (dq : Dfrac) (g : GF16) (gs : List GF16) (hbnd : 2 * (g :: gs).length ≤ 2 ^ 64) : ptsTo base dq (gf16ListLeBytes (g :: gs)) = (ptsToU16
    base dq g.value ∗ ptsTo (base + 2#64) dq (gf16ListLeBytes gs)) := by
  rw [gf16ListLeBytes_cons]; have hlen : (leBytes16 g.value).length + (gf16ListLeBytes gs).length ≤ 2 ^ 64 :=
    (by rw [gf16ListLeBytes_length]; simp only [List.length_cons] at hbnd; change 2 + gs.length * 2 ≤ _; omega); rw [ptsTo_append hlen]; rfl
theorem ptsTo_gf16_snoc (base : BitVec 64) (dq : Dfrac) (gs : List GF16) (g : GF16) (hbnd : 2 * (gs.length + 1) ≤ 2 ^ 64) : ptsTo base dq (gf16ListLeBytes (gs ++ [g])) = (ptsTo
    base dq (gf16ListLeBytes gs) ∗ ptsToU16 (base + BitVec.ofNat 64 (2 * gs.length)) dq g.value) := by
  rw [gf16ListLeBytes_append, gf16ListLeBytes_cons, gf16ListLeBytes_nil, List.append_nil]; have hlen : (gf16ListLeBytes gs).length + (leBytes16 g.value).length ≤ 2 ^ 64 :=
    (by rw [gf16ListLeBytes_length]; change gs.length * 2 + 2 ≤ _; omega); rw [ptsTo_append hlen, gf16ListLeBytes_length, Nat.mul_comm gs.length 2]; rfl
theorem ptsTo_gf16_focus (base : BitVec 64) (dq : Dfrac) (gs : List GF16) (idx : Nat) (hidx : idx < gs.length) (hbnd : 2 * gs.length ≤ 2 ^ 64) : ptsTo base dq (gf16ListLeBytes
    gs) = (ptsTo base dq (gf16ListLeBytes (gs.take idx)) ∗ ptsToU16 (base + BitVec.ofNat 64 (2 * idx)) dq (gs.getD idx GF16.ZERO).value ∗ ptsTo (base + BitVec.ofNat 64 (2 * (idx
    + 1))) dq (gf16ListLeBytes (gs.drop (idx + 1)))) := by
  have hsplit : gs = gs.take idx ++ (gs.getD idx GF16.ZERO :: gs.drop (idx + 1)) := by
    conv => lhs; rw [← List.take_append_drop idx gs]
    rw [List.drop_eq_getElem_cons hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
  have htake : (gs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx); have hdrop : (gs.drop (idx + 1)).length = gs.length - (idx + 1) := List.length_drop
  conv => lhs; rw [hsplit]
  rw [gf16ListLeBytes_append]; have hlen1 : (gf16ListLeBytes (gs.take idx)).length + (gf16ListLeBytes (gs.getD idx GF16.ZERO :: gs.drop (idx + 1))).length ≤ 2 ^ 64 :=
    (by rw [gf16ListLeBytes_length, gf16ListLeBytes_length, htake, List.length_cons, hdrop]; omega); rw [ptsTo_append hlen1, gf16ListLeBytes_length, htake, Nat.mul_comm idx 2,
    ptsTo_gf16_cons _ _ _ _ (by simp only [List.length_cons, hdrop]; omega), BitVec.add_assoc, (BitVec.ofNat_add (2 * idx) 2).symm, show 2 * idx + 2 = 2 * (idx + 1) by omega]
/-- Fast-path AAPCS64 contract for `Poly::compute_at` when `STORAGE` is in `SpqrCpuStorageHwReady pl`. -/
@[expose] def polyComputeAtReadySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (coeffsPtr : BitVec 64) (dq : Dfrac) (p : Poly) (x :
    GF16) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat) : AbiSpec where
  stackNeed := 256 + allocSN + reallocSN + deallocSN
  pre := fun rb => let len := p.coefficients.length
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 16 = x.value ∧
      coeffsPtr.toNat + 2 * len ≤ 2 ^ 64 ∧ 2 * len ≤ MAX_MALLOC_REQ ∧
      polyComputeAtPhysNeed len ≤ physAvail ∧ polyComputeAtSlotsCost len ≤ slotsAvail⌝ ∗
    ptsTo coeffsPtr dq (gf16ListLeBytes p.coefficients) ∗ SpqrCpuStorageHwReady pl ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' => let len := p.coefficients.length
    ⌜rb'.x0.truncate 16 = (polyComputeAtVal p x).value⌝ ∗
    ptsTo coeffsPtr dq (gf16ListLeBytes p.coefficients) ∗ SpqrCpuStorageHwReady pl ∗
    m.Heap (physAvail - polyComputeAtPhysCost len) (slotsAvail - polyComputeAtSlotsCost len)
/-- Postcondition state of `use_accelerated::STORAGE` after `Poly::compute_at` on `SpqrOnceStorageInv pl`. -/
@[expose] def polyComputeAtOncePost (pl : LinkPlacement) (len : Nat) : SepProp := if len = 0 then SpqrOnceStorageInv pl else SpqrCpuStorageHwReady pl
theorem polyComputeAtOncePost_to_inv (pl : LinkPlacement) (len : Nat) : polyComputeAtOncePost pl len ⊢ SpqrOnceStorageInv pl := by
  unfold polyComputeAtOncePost; split
  · exact Entails.rfl
  · exact spqrOnceStorageInv_of_ready pl
/-- Allocator-parametric fast-path AAPCS64 contract for `Poly::compute_at` on `SpqrCpuStorageHwReady pl`. -/
@[expose] def polyComputeAtReadyUnifiedSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (maxReq : Nat)
    (allocPhys allocSlots reallocPhys reallocSlots freeRefund : Nat → Nat)
    (coeffsPtr : BitVec 64) (dq : Dfrac) (p : Poly) (x : GF16)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat) : AbiSpec where
  stackNeed := 256 + allocSN + reallocSN + deallocSN
  pre := fun rb => let len := p.coefficients.length
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 16 = x.value ∧
      coeffsPtr.toNat + 2 * len ≤ 2 ^ 64 ∧ 8 ≤ maxReq ∧ 2 * len ≤ maxReq ∧
      polyComputeAtPhysNeedGen allocPhys reallocPhys len ≤ physAvail ∧
      polyComputeAtSlotsCostGen allocSlots reallocSlots len ≤ slotsAvail⌝ ∗
    ptsTo coeffsPtr dq (gf16ListLeBytes p.coefficients) ∗ SpqrCpuStorageHwReady pl ∗ heap physAvail slotsAvail
  post := fun _ rb' => let len := p.coefficients.length
    ⌜rb'.x0.truncate 16 = (polyComputeAtVal p x).value⌝ ∗
    ptsTo coeffsPtr dq (gf16ListLeBytes p.coefficients) ∗ SpqrCpuStorageHwReady pl ∗
    heap (physAvail - polyComputeAtPhysCostGen allocPhys reallocPhys freeRefund len)
      (slotsAvail - polyComputeAtSlotsCostGen allocSlots reallocSlots len)
/-- Allocator-parametric unified AAPCS64 contract for `Poly::compute_at` on `SpqrOnceStorageInv pl`. -/
@[expose] def polyComputeAtOnceInvUnifiedSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (maxReq : Nat)
    (allocPhys allocSlots reallocPhys reallocSlots freeRefund : Nat → Nat)
    (coeffsPtr : BitVec 64) (dq : Dfrac) (p : Poly) (x : GF16)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp) : AbiSpec where
  stackNeed := 272 + hwcapStackNeed + allocSN + reallocSN + deallocSN
  pre := fun rb => let len := p.coefficients.length
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 16 = x.value ∧
      coeffsPtr.toNat + 2 * len ≤ 2 ^ 64 ∧ 8 ≤ maxReq ∧ 2 * len ≤ maxReq ∧
      polyComputeAtPhysNeedGen allocPhys reallocPhys len ≤ physAvail ∧
      polyComputeAtSlotsCostGen allocSlots reallocSlots len ≤ slotsAvail⌝ ∗
    ptsTo coeffsPtr dq (gf16ListLeBytes p.coefficients) ∗ ptsToU8 lseAddr dqLse lseFlag ∗
    SpqrOnceStorageInv pl ∗ hwcapInv ∗ heap physAvail slotsAvail
  post := fun _ rb' => let len := p.coefficients.length
    ⌜rb'.x0.truncate 16 = (polyComputeAtVal p x).value⌝ ∗
    ptsTo coeffsPtr dq (gf16ListLeBytes p.coefficients) ∗ ptsToU8 lseAddr dqLse lseFlag ∗
    polyComputeAtOncePost pl len ∗ hwcapInv ∗
    heap (physAvail - polyComputeAtPhysCostGen allocPhys reallocPhys freeRefund len)
      (slotsAvail - polyComputeAtSlotsCostGen allocSlots reallocSlots len)
/-- Unified AAPCS64 contract for `Poly::compute_at` on `SpqrOnceStorageInv pl` (`AT_HWCAP = 0x2319fb#64`). -/
@[expose] def polyComputeAtOnceInvSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (coeffsPtr : BitVec 64) (dq : Dfrac) (p : Poly) (x :
    GF16) (physAvail slotsAvail allocSN deallocSN reallocSN : Nat) (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) (hwcapStackNeed : Nat) (hwcapInv : SepProp) :
    AbiSpec where
  stackNeed := 272 + hwcapStackNeed + allocSN + reallocSN + deallocSN
  pre := fun rb => let len := p.coefficients.length
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 16 = x.value ∧
      coeffsPtr.toNat + 2 * len ≤ 2 ^ 64 ∧ 2 * len ≤ MAX_MALLOC_REQ ∧
      polyComputeAtPhysNeed len ≤ physAvail ∧ polyComputeAtSlotsCost len ≤ slotsAvail⌝ ∗
    ptsTo coeffsPtr dq (gf16ListLeBytes p.coefficients) ∗ ptsToU8 lseAddr dqLse lseFlag ∗
    SpqrOnceStorageInv pl ∗ hwcapInv ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' => let len := p.coefficients.length
    ⌜rb'.x0.truncate 16 = (polyComputeAtVal p x).value⌝ ∗
    ptsTo coeffsPtr dq (gf16ListLeBytes p.coefficients) ∗ ptsToU8 lseAddr dqLse lseFlag ∗
    polyComputeAtOncePost pl len ∗ hwcapInv ∗
    m.Heap (physAvail - polyComputeAtPhysCost len) (slotsAvail - polyComputeAtSlotsCost len)
#derive_abi_frames polyComputeAtOnceInvSpec

/-! ## 2. `AbiCallOk` Proofs for `Poly::compute_at` (`polyComputeAtAtom`) -/
section Proofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
private abbrev bv64 (n : Nat) : BitVec 64 := BitVec.ofNat 64 n
private abbrev stAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr storageAtom.id
private abbrev evalAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr polyComputeAtAtom.id
private abbrev gf16Slice (base : BitVec 64) (dq : Dfrac) (gs : List GF16) : SepProp := ptsTo base dq (gf16ListLeBytes gs)
private theorem max_req63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide
private theorem bv64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : bv64 a = bv64 b) : a = b := by
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat h
private theorem bv64_eq0 {n : Nat} (hn : n < 2 ^ 64) : (bv64 n == 0#64) = true ↔ n = 0 :=
  ⟨fun h => bv64_inj hn (by decide) (beq_iff_eq.mp h), fun h => by subst h; rfl⟩
private theorem bv64_eq1 {n : Nat} (hn : n < 2 ^ 64) : (bv64 n == 1#64) = true ↔ n = 1 :=
  ⟨fun h => bv64_inj hn (by decide) (beq_iff_eq.mp h), fun h => by subst h; rfl⟩
private theorem bv64_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : bv64 a < bv64 b ↔ a < b := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private theorem bv64_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : bv64 a ≤ bv64 b ↔ a ≤ b := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
private theorem shl1_bv64 (n : Nat) : bv64 n <<< 1 = bv64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
private theorem shl1_ofNat (n : Nat) : BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := shl1_bv64 n
private theorem lsr1_bv64 {n : Nat} (hn : n < 2 ^ 64) : bv64 n >>> 1 = bv64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]; exact (Nat.mod_eq_of_lt (by omega)).symm
private theorem and1_bv64 (n : Nat) : bv64 n &&& 1#64 = bv64 (n % 2) := by
  dsimp only [bv64]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  cases k with
  | zero => rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]
  | succ m => rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_succ, h]
private theorem add1_bv64 (n : Nat) : bv64 n + 1#64 = bv64 (n + 1) := (BitVec.ofNat_add n 1).symm
private theorem sub1_bv64 {n : Nat} (hn : n + 1 < 2 ^ 64) : bv64 (n + 1) - 1#64 = bv64 n := by
  dsimp only [bv64]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]; simp only [BitVec.toNat_ofNat]; omega
private theorem u64_pair (addr a b : BitVec 64) : (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) = ptsTo addr .full (leBytes64 a ++ leBytes64 b) := (ptsTo_append (addr
  := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (Nat.le_of_ble_eq_true rfl)).symm
private theorem hdr_merge (addr a b : BitVec 64) (R : SepProp) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b ∗ R) =
      (ptsTo addr .full (leBytes64 a ++ leBytes64 b) ∗ R) := by rw [← sepConj_assoc, u64_pair]
omit [SepPersistent ctx] in
private theorem apply_at_pc {pc : BitVec 64} {rb : MachineRegs} {rest P' : SepProp} {Q : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P') Q) (hent : (ctx ∗ regsOwn rb ∗ rest) ⊢ (ctx ∗ regsOwn rb ∗ P')) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) Q := Reaches.mono_pre hent h
private theorem reaches_ex_pure4 {α : Type} {pc : BitVec 64} {A B C rest : SepProp} {P : α → Prop} {F : α → SepProp} {post : BitVec 64 → SepProp} (hk : ∀ a : α, P a → Reaches
    onExit pc (A ∗ B ∗ C ∗ F a ∗ rest) post) : Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ a : α, ⌜P a⌝ ∗ F a) ∗ rest) post := by
  rw [show (A ∗ B ∗ C ∗ (∃ₛ a : α, ⌜P a⌝ ∗ F a) ∗ rest) = ((∃ₛ a : α, ⌜P a⌝ ∗ F a) ∗ (A ∗ B ∗ C ∗ rest)) by sep_perm, sepExists_sepConj_left]
  exact Reaches.exists_left fun a => (reaches_pure_4th (hk a)).mono_pre (by rw [sepConj_assoc]; sep_perm)
private theorem orr_wzr16 (v : BitVec 64) : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32
    v)))).truncate 16 = v.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk, show k < 64 by omega]
private theorem orr2_zext16 (v : BitVec 16) : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate
    32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v))))).truncate 16 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]
private theorem orr_wzr0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32
  0#64)))).truncate 16 = 0#16 := rfl
private theorem trunc_zext16 (v : BitVec 16) : (BitVec.zeroExtend 64 v).truncate 16 = v := by apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate_eq_setWidth, hk]
private theorem res_atom8 (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) : pl.resolveTarget (.atom id 0) 8 = pl.atomAddr id + 8#64 := by
  change (pl.atomAddr id + 0#64) + 8#64 = _; rw [BitVec.add_zero]
private theorem res_atom16 (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) : pl.resolveTarget (.atom id 0) 16 = pl.atomAddr id + 16#64 := by
  change (pl.atomAddr id + 0#64) + 16#64 = _; rw [BitVec.add_zero]
omit [SepPersistent ctx] in
private theorem drop_ro_u16 {regs : SepProp} {a : BitVec 64} {v : BitVec 16} {rest : SepProp} : (ctx ∗ regs ∗ ptsToU16 a .discarded v ∗ rest) ⊢ (ctx ∗ regs ∗ rest) :=
  sepConj_mono_right ctx (sepConj_mono_right regs (sepConj_elim_right _ _))
private theorem lsr56_eq (a b : BitVec 16) : mul2UnreducedOut a b 0#16 >>> 56 = BitVec.zeroExtend 64 (((polyMul b a) >>> 24).truncate 8) := lsr56_unred_eq a b 0#16
private theorem lsr32_eq (a b : BitVec 16) : mul2UnreducedOut a b 0#16 >>> 32 = BitVec.zeroExtend 64 (polyMul b a) := lsr32_unred_eq a b 0#16
private abbrev xsCap (len : Nat) : Nat := if len ≤ 1 then 4 else len
private theorem xsCap_ge2 (len : Nat) : 2 ≤ xsCap len := by unfold xsCap; split <;> omega
private theorem xsCap_max {len : Nat} (h : 2 * len ≤ MAX_MALLOC_REQ) : 2 * xsCap len ≤ MAX_MALLOC_REQ := by
  unfold xsCap; split
  · decide
  · exact h
private theorem ptsTo_xs0 (xsPtr : BitVec 64) (x : GF16) : (ptsToU16 xsPtr .full 1#16 ∗ ptsToU16 (xsPtr + 2#64) .full x.value) = gf16Slice xsPtr .full [GF16.ONE, x] := by
  rw [gf16Slice, ptsTo_gf16_cons _ _ _ _ (Nat.le_of_ble_eq_true rfl), ptsTo_gf16_cons _ _ _ _ (Nat.le_of_ble_eq_true rfl), gf16ListLeBytes_nil, ptsTo_nil, sepConj_emp]; rfl
private abbrev SimdSaved (rb cur : MachineRegs) : Prop := CalleeSavedPreserved rb { rb with simd := cur.simd }
private theorem red_id_eq : reduceBytesAtom.id = Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_234AtomId := rfl
private theorem st_id_eq : storageAtom.id = Generated.Spqr.rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0AtomId := rfl
private theorem simd_refl (rb : MachineRegs) : SimdSaved rb rb := {}
private theorem simd_congr {rb a b : MachineRegs} (h : SimdSaved rb a) (h8 : b.simd.v8 = a.simd.v8 := by rfl) (h9 : b.simd.v9 = a.simd.v9 := by rfl) (h10 : b.simd.v10 =
    a.simd.v10 := by rfl) (h11 : b.simd.v11 = a.simd.v11 := by rfl) (h12 : b.simd.v12 = a.simd.v12 := by rfl) (h13 : b.simd.v13 = a.simd.v13 := by rfl) (h14 : b.simd.v14 =
    a.simd.v14 := by rfl) (h15 : b.simd.v15 = a.simd.v15 := by rfl) : SimdSaved rb b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8 ▸ h.d8_eq, h9 ▸ h.d9_eq,
   h10 ▸ h.d10_eq, h11 ▸ h.d11_eq, h12 ▸ h.d12_eq, h13 ▸ h.d13_eq, h14 ▸ h.d14_eq, h15 ▸ h.d15_eq⟩
private theorem simd_call {rb prev pre post : MachineRegs} (hprev : SimdSaved rb prev) (hcs : CalleeSavedPreserved pre post) (h8 : pre.simd.v8 = prev.simd.v8 := by rfl) (h9 :
    pre.simd.v9 = prev.simd.v9 := by rfl) (h10 : pre.simd.v10 = prev.simd.v10 := by rfl) (h11 : pre.simd.v11 = prev.simd.v11 := by rfl) (h12 : pre.simd.v12 = prev.simd.v12 := by
    rfl) (h13 : pre.simd.v13 = prev.simd.v13 := by rfl) (h14 : pre.simd.v14 = prev.simd.v14 := by rfl) (h15 : pre.simd.v15 = prev.simd.v15 := by rfl) : SimdSaved rb post :=
  CalleeSavedPreserved.trans (simd_congr hprev h8 h9 h10 h11 h12 h13 h14 h15)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
private abbrev savedRegs (spF : BitVec 64) (rb : MachineRegs) : SepProp := ptsTo (spF + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo (spF + 64#64) .full (leBytes64
  rb.x28 ++ leBytes64 rb.x27) ∗ ptsTo (spF + 64#64 + 16#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗ ptsTo (spF + 64#64 + 16#64 + 16#64) .full (leBytes64 rb.x24 ++
  leBytes64 rb.x23) ∗ ptsTo (spF + 64#64 + 16#64 + 16#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗ ptsTo (spF + 64#64 + 16#64 + 16#64 + 16#64 + 16#64) .full
  (leBytes64 rb.x20 ++ leBytes64 rb.x19)
private abbrev vecHdr (spF cap xsPtr lenW : BitVec 64) : SepProp := ptsToU64 (spF + 8#64) .full cap ∗ ptsToU64 (spF + 16#64) .full xsPtr ∗ ptsToU64 (spF + 24#64) .full lenW
private abbrev stackSlots (spF cap xsPtr lenW : BitVec 64) : SepProp := ptsToUninit spF 8 ∗ ptsToU64 (spF + 8#64) .full cap ∗ ptsToU64 (spF + 16#64) .full xsPtr ∗ ptsToU64 (spF +
  24#64) .full lenW ∗ ptsToUninit (spF + 32#64) 16
private abbrev stRest (pl : LinkPlacement) : SepProp := ptsTo (stAddr pl + 1#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (stAddr pl + 8#64) .full (pl.atomAddr initAtom.id) ∗
  ptsTo (stAddr pl + 20#64) .full (List.replicate 4 0#8)
private abbrev stLayout (pl : LinkPlacement) (fl : BitVec 8) (st : BitVec 32) : SepProp := ptsToU8 (stAddr pl) .full fl ∗ ptsTo (stAddr pl + 1#64) .full (List.replicate 7 0#8) ∗
  ptsToU64 (stAddr pl + 8#64) .full (pl.atomAddr initAtom.id) ∗ ptsToU32 (stAddr pl + 16#64) .full st ∗ ptsTo (stAddr pl + 20#64) .full (List.replicate 4 0#8)
private theorem pack_ready (pl : LinkPlacement) (hal : (stAddr pl).toNat % 8 = 0) (hbnd : (stAddr pl).toNat + 24 ≤ 2 ^ 48) : (ptsToU8 (stAddr pl) .full 1#8 ∗ ptsToU32 (stAddr pl
    + 16#64) .full 0#32 ∗ stRest pl ∗ AtomSep.cpuPmull) ⊢ SpqrCpuStorageHwReady pl := by
  rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl, CpuCheck.spqrCpuStorageReadyAt_one_eq]
  dsimp only [stRest, stAddr, ONCE_COMPLETE]; exact pure_sepConj_intro_left ⟨hal, hbnd⟩ (by sep_perm)
private theorem unpack_ready (pl : LinkPlacement) : SpqrCpuStorageHwReady pl ⊢ stLayout pl 1#8 0#32 := by
  rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl, CpuCheck.spqrCpuStorageReadyAt_one_eq]
  dsimp only [stLayout, stAddr, ONCE_COMPLETE]; sep_cancel
omit [SepPersistent ctx] in
private theorem extract_ctx (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl) : (ctx ⊢ CodeAtomLoaded polyComputeAtAtom pl) ∧ (ctx ⊢ CodeAtomLoaded gf16Mul2UnreducedAtom pl) ∧ (ctx ⊢
    RODataAtomLoaded reduceBytesAtom pl) := by
  have hg : ctx ⊢ Gf16CodeCtx pl := Entails.trans hctx (by unfold SpqrPolyEvalCodeCtx; sep_cancel); exact ⟨Entails.trans hctx (by unfold SpqrPolyEvalCodeCtx; sep_cancel),
    Entails.trans hg (by unfold Gf16CodeCtx; sep_cancel), Entails.trans hg (by unfold Gf16CodeCtx; sep_cancel)⟩
private abbrev ConstRegs (pl : LinkPlacement) (spF : BitVec 64) (rb0 rb : MachineRegs) : Prop := SimdSaved rb0 rb ∧ rb.x23 = stAddr pl + 16#64 ∧ rb.x24 = pl.atomAddr
  reduceBytesAtom.id ∧ rb.x25 = pageOf (stAddr pl) ∧ rb.x29 = spF + 48#64 ∧ rb.sp = spF
private abbrev DotRegs (pl : LinkPlacement) (spF cPtr xPtr : BitVec 64) (acc : GF16) (cnt : Nat) (rb0 rb : MachineRegs) : Prop := ConstRegs pl spF rb0 rb ∧ rb.x19 = cPtr ∧
  rb.x20.truncate 16 = acc.value ∧ rb.x27 = xPtr ∧ rb.x28 = bv64 cnt
private abbrev MidPost (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) (rb0 : MachineRegs) (p : Poly) (x : GF16) (cP : BitVec 64) (dq : Dfrac) (spF xsPtr :
  BitVec 64) (sC : Nat) (stPost fR : SepProp) (postG : BitVec 64 → SepProp) : Prop := ∀ (rb268 : MachineRegs) (xsEnd : List GF16) (lenW : BitVec 64), SimdSaved rb0 rb268 →
  rb268.x20.truncate 16 = (polyComputeAtVal p x).value → rb268.sp = spF → xsEnd.length ≤ xsCap p.coefficients.length → Reaches onExit (evalAddr pl + 0x268#64) (ctx ∗ regsOwn
  rb268 ∗ StackBelow spF sC ∗ stackSlots spF (bv64 (xsCap p.coefficients.length)) xsPtr lenW ∗ gf16Slice xsPtr .full xsEnd ∗ ptsToUninit (xsPtr + bv64 (2 * xsEnd.length)) (2 *
  (xsCap p.coefficients.length - xsEnd.length)) ∗ gf16Slice cP dq p.coefficients ∗ stPost ∗ fR) postG
private theorem accel_dot_step_eq (c xk acc : GF16) (w20 : BitVec 64) (h20 : w20.truncate 16 = acc.value) :
    let p := polyMul xk.value c.value; let v1 := p ^^^ ((reduceByteEntry ((p >>> 24).truncate 8)).zeroExtend 32 <<< 8)
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (reduceByteEntry ((v1 >>> 16).truncate 8)) ^^^ BitVec.zeroExtend 64 v1)) ^^^
        BitVec.zeroExtend 64 (BitVec.truncate 32 w20)))).truncate 16 = (GF16.add acc (GF16.mul c xk)).value := by
  dsimp only [GF16.add]; rw [← accel_mul1_reduce_eq c xk, ← h20]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    hk, show k < 32 by omega, show k < 64 by omega, decide_true, Bool.true_and]; exact Bool.xor_comm _ _
private theorem unfocus_gf16 (base : BitVec 64) (dq : Dfrac) (gs : List GF16) (idx : Nat) (hidx : idx < gs.length) (hbnd : 2 * gs.length ≤ 2 ^ 64) : (gf16Slice base dq (gs.take
    idx) ∗ ptsToU16 (base + (bv64 idx <<< 1)) dq (gs.getD idx GF16.ZERO).value ∗ gf16Slice (base + bv64 (2 * (idx + 1))) dq (gs.drop (idx + 1))) ⊢ gf16Slice base dq gs := by
  rw [gf16Slice, gf16Slice, gf16Slice, shl1_bv64 idx, ← ptsTo_gf16_focus base dq gs idx hidx hbnd]; exact Entails.rfl
omit [SepPersistent ctx] in
private theorem rec_once {pc : BitVec 64} {rb : MachineRegs} {spF cap xsPtr lenW a b : BitVec 64} {sC : Nat} {tail rest : SepProp} {Q : BitVec 64 → SepProp} (h : Reaches onExit
    pc (ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ stackSlots spF cap xsPtr lenW ∗ tail) Q) (hent : (ctx ∗ regsOwn rb ∗ rest) ⊢ (ptsToU64 (spF + 32#64) .full a ∗ ptsToU64 (spF +
    40#64) .full b) ∗ (ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ ptsToUninit spF 8 ∗ ptsToU64 (spF + 8#64) .full cap ∗ ptsToU64 (spF + 16#64) .full xsPtr ∗ ptsToU64 (spF +
    24#64) .full lenW ∗ tail)) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) Q := by
  have hb : (ptsToU64 (spF + 32#64) .full a ∗ ptsToU64 (spF + 40#64) .full b) ⊢ |==> ptsToUninit (spF + 32#64) 16 :=
    (by rw [(show spF + 40#64 = (spF + 32#64) + 8#64 by rw [BitVec.add_assoc]; rfl), u64_pair]; exact ptsTo_uninit_of_full _ _)
  refine Reaches.bupd_left (Entails.trans hent (Entails.trans (sepConj_mono_left _ hb) (bupd_frame_r _ _))) ?_; exact h.mono_pre (by dsimp only [stackSlots]; sep_perm)
omit [SepPersistent ctx] in
private theorem rec_sp0 {pc : BitVec 64} {rb : MachineRegs} {spF cap xsPtr lenW a b : BitVec 64} {bs : List (BitVec 8)} {sC : Nat} {tail rest : SepProp} {Q : BitVec 64 → SepProp}
    (hbs : bs.length = 8) (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ stackSlots spF cap xsPtr lenW ∗ tail) Q) (hent : (ctx ∗ regsOwn rb ∗ rest) ⊢ ptsTo
    spF .full bs ∗ (ptsToU64 (spF + 32#64) .full a ∗ ptsToU64 (spF + 40#64) .full b ∗ ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ ptsToU64 (spF + 8#64) .full cap ∗ ptsToU64 (spF +
    16#64) .full xsPtr ∗ ptsToU64 (spF + 24#64) .full lenW ∗ tail)) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) Q := by
  have hb0 : ptsTo spF .full bs ⊢ |==> ptsToUninit spF 8 := hbs ▸ ptsTo_uninit_of_full spF bs
  refine Reaches.bupd_left (Entails.trans hent (Entails.trans (sepConj_mono_left _ hb0) (bupd_frame_r _ _))) ?_; refine (rec_once (a := a) (b := b) h ?_).mono_pre (P' := ctx ∗
    regsOwn rb ∗ (ptsToUninit spF 8 ∗ ptsToU64 (spF + 32#64) .full a ∗ ptsToU64 (spF + 40#64) .full b ∗ StackBelow spF sC ∗ ptsToU64 (spF + 8#64) .full cap ∗ ptsToU64 (spF +
    16#64) .full xsPtr ∗ ptsToU64 (spF + 24#64) .full lenW ∗ tail)) (by sep_perm); sep_perm
omit [SepPersistent ctx] in
private theorem reclaim_mid_xs (block : BitVec 64 → Nat → SepProp) (rb : MachineRegs) (spF xsPtr lenW : BitVec 64) (sC cap : Nat) (xsEnd : List GF16) (rest : SepProp) (postG : BitVec
    64 → SepProp) (hle : xsEnd.length ≤ cap) (hmax : 2 * cap ≤ MAX_MALLOC_REQ) (hk : Reaches onExit (evalAddr pl + 0x268#64) (ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ stackSlots
    spF (bv64 cap) xsPtr lenW ∗ ptsToUninit xsPtr (2 * cap) ∗ block xsPtr (2 * cap) ∗ rest) postG) : Reaches onExit (evalAddr pl + 0x268#64) (ctx ∗ regsOwn rb ∗ StackBelow spF
    sC ∗ stackSlots spF (bv64 cap) xsPtr lenW ∗ gf16Slice xsPtr .full xsEnd ∗ ptsToUninit (xsPtr + bv64 (2 * xsEnd.length)) (2 * (cap - xsEnd.length)) ∗ block xsPtr (2 * cap) ∗
    rest) postG := by
  have hmax63 := max_req63
  have hrec : (gf16Slice xsPtr .full xsEnd ∗ (ptsToUninit (xsPtr + bv64 (2 * xsEnd.length))
      (2 * (cap - xsEnd.length)) ∗ block xsPtr (2 * cap))) ⊢
      |==> (ptsToUninit xsPtr (2 * cap) ∗ block xsPtr (2 * cap)) := by
    simpa only [gf16Slice, bv64, Nat.mul_comm _ 2] using reclaim_flatVec_buf_gen block (bufPtr := xsPtr)
      (elemBytes := gf16ListLeBytes xsEnd) (cap := cap) (len := xsEnd.length) (elemSize := 2)
      (gf16ListLeBytes_length xsEnd) hle (by omega)
  have hupd : (ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ stackSlots spF (bv64 cap) xsPtr lenW ∗
      gf16Slice xsPtr .full xsEnd ∗ ptsToUninit (xsPtr + bv64 (2 * xsEnd.length)) (2 * (cap - xsEnd.length)) ∗
      block xsPtr (2 * cap) ∗ rest) ⊢
      |==> ((ptsToUninit xsPtr (2 * cap) ∗ block xsPtr (2 * cap)) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ stackSlots spF (bv64 cap) xsPtr lenW ∗ rest)) :=
    Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrec) (bupd_frame_r _ _))
  exact Reaches.bupd_left hupd (Reaches.mono_pre (by sep_perm) hk)
omit [SepPersistent ctx] in
private theorem unpack_once_pre {pc : BitVec 64} {rb : MachineRegs} {init : Bool} {fl0 : BitVec 8} {st0 : BitVec 32} {R : SepProp} {postG : BitVec 64 → SepProp} (hunp :
    SpqrOnceStorageAt pl init ⊢ (⌜(stAddr pl).toNat % 8 = 0 ∧ (stAddr pl).toNat + 24 ≤ 2 ^ 48⌝ ∗ stLayout pl fl0 st0)) (hk : (stAddr pl).toNat % 8 = 0 → (stAddr pl).toNat + 24 ≤
    2 ^ 48 → Reaches onExit pc (ctx ∗ regsOwn rb ∗ stLayout pl fl0 st0 ∗ R) postG) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ R ∗ SpqrOnceStorageAt pl init) postG := by
  refine Reaches.mono_pre (P' := (⌜(stAddr pl).toNat % 8 = 0 ∧ (stAddr pl).toNat + 24 ≤ 2 ^ 48⌝ ∗ stLayout pl fl0 st0) ∗ (ctx ∗ regsOwn rb ∗ R)) (Entails.trans (by sep_perm)
    (sepConj_mono_left _ hunp)) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left fun ⟨h1, h2⟩ => Reaches.mono_pre (by sep_perm) (hk h1 h2)
private theorem once_pure_conds (pl : LinkPlacement) (spF : BitVec 64) (hal : (stAddr pl).toNat % 8 = 0) (hbnd : (stAddr pl).toNat + 24 ≤ 2 ^ 48) : ((stAddr pl + 8#64) + 8#64) =
    stAddr pl + 16#64 ∧ ((spF + 48#64) - 8#64) = spF + 40#64 ∧ pl.atomAddr forceVtableAtom.id = pl.atomAddr forceVtableAtom.id ∧ (stAddr pl).toNat % 8 = 0 ∧ (stAddr pl).toNat +
    24 ≤ 2 ^ 48 :=
  ⟨by rw [BitVec.add_assoc]; rfl, by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, rfl, hal, hbnd⟩
private theorem phys_alloc_gen {aP rP : Nat → Nat} {len pA : Nat} (h0 : len ≠ 0)
    (hp : polyComputeAtPhysNeedGen aP rP len ≤ pA) : aP (2 * len) ≤ pA := by
  rcases len with _ | _ | n; · exact absurd rfl h0
  · simp only [polyComputeAtPhysNeedGen] at hp; change aP 2 ≤ _; omega
  · exact hp
private theorem slots_alloc_gen {aS rS : Nat → Nat} {len sA : Nat} (h0 : len ≠ 0)
    (hs : polyComputeAtSlotsCostGen aS rS len ≤ sA) : aS (2 * len) ≤ sA := by
  rcases len with _ | _ | n; · exact absurd rfl h0
  · simp only [polyComputeAtSlotsCostGen] at hs; change aS 2 ≤ _; omega
  · exact hs
private theorem phys_end_ge2_gen {aP rP fR : Nat → Nat} {len pA : Nat} (h0 : len ≠ 0) (h1 : len ≠ 1) :
    pA - polyComputeAtPhysCostGen aP rP fR len ≤ (pA - aP (2 * len)) + fR (2 * len) := by
  rcases len with _ | _ | n
  · exact absurd rfl h0
  · exact absurd rfl h1
  · simp only [polyComputeAtPhysCostGen]; omega
private theorem slots_end_ge2_gen {aS rS : Nat → Nat} {len sA : Nat} (h0 : len ≠ 0) (h1 : len ≠ 1) :
    sA - polyComputeAtSlotsCostGen aS rS len ≤ sA - aS (2 * len) := by
  rcases len with _ | _ | n
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact Nat.le_refl _
set_option maxHeartbeats 400000 in
private theorem poly_compute_at_core (A : AllocIface onExit pl ctx)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (cP : BitVec 64) (dq : Dfrac) (p : Poly) (x : GF16) (pA sA sC : Nat) (stPre stPost preR postR :
    SepProp) (hpl : SpqrPolyEvalPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl)
    (ha_cap : 112 + A.allocStackNeed ≤ sC) (hr_cap : 112 + A.reallocStackNeed ≤ sC) (hd_cap : A.freeStackNeed ≤ sC)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hx0 : rb.x0 = cP) (hx1 : rb.x1 = bv64 p.coefficients.length) (hx2 : rb.x2.truncate 16 = x.value)
    (h8_max : 8 ≤ A.maxReq) (hrm_a : 2 * p.coefficients.length ≤ A.maxReq)
    (hphys : polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys p.coefficients.length ≤ pA)
    (hslots : polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length ≤ sA)
    (hpre : preR ⊢ gf16Slice cP dq p.coefficients ∗ stPre ∗ A.Heap pA sA)
    (hpE : (gf16Slice cP dq p.coefficients ∗ stPost ∗ A.Heap
      (pA - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length)
      (sA - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length)) ⊢ postR)
    (hmid : ∀ (spF xsPtr : BitVec 64) (fR : SepProp) (postG : BitVec 64 → SepProp) (rb74 :
    MachineRegs), spF.toNat % 16 = 0 → SimdSaved rb rb74 → rb74.x1 = 2#64 → rb74.x19 = cP → rb74.x20 = bv64 p.coefficients.length → rb74.x23 = stAddr pl + 16#64 → rb74.x27 =
    xsPtr → rb74.x29 = spF + 48#64 → rb74.sp = spF → MidPost onExit pl ctx rb p x cP dq spF xsPtr sC stPost fR postG → Reaches onExit (evalAddr pl + 0x74#64) (ctx ∗ regsOwn rb74
    ∗ StackBelow spF sC ∗ stackSlots spF (bv64 (xsCap p.coefficients.length)) xsPtr 1#64 ∗ gf16Slice xsPtr .full [GF16.ONE, x] ∗ ptsToUninit (xsPtr + 4#64) (2 * (xsCap
    p.coefficients.length - 2)) ∗ gf16Slice cP dq p.coefficients ∗ stPre ∗ fR) postG) : Reaches onExit (evalAddr pl) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (144 + sC) ∗ preR) (fun
    pc => ⌜pc = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (144 + sC) ∗ (⌜rb'.x0.truncate 16 = (polyComputeAtVal p x).value⌝ ∗
    postR)) := by
  have hrm : 2 * p.coefficients.length ≤ MAX_MALLOC_REQ := Nat.le_trans hrm_a A.maxReq_le
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (144 + sC) ∗ gf16Slice cP dq p.coefficients ∗ stPre ∗ A.Heap pA sA) (Entails.trans (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ hpre))) (by sep_perm)) ?_; have hcode := (extract_ctx hctx).1; have hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl := Entails.trans hctx
    (by unfold SpqrPolyEvalCodeCtx; sep_cancel); have hv34 := hpl.ven_compute_at 0x34 (by decide); have hv40 := hpl.ven_compute_at 0x40 (by decide); have hv27c :=
    hpl.ven_compute_at 0x27c (by decide); have hv2b4 := hpl.ven_compute_at 0x2b4 (by decide); have hv2d4 := hpl.ven_compute_at 0x2d4 (by decide); have hmax63 := max_req63; subst
    hx0; let spF := rb.sp - 144#64; have hlen64 : p.coefficients.length < 2 ^ 64 := (by omega); have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl; have
    h1_16 : BitVec.truncate 16 (1#64 : BitVec 64) = 1#16 := rfl
  let postG : BitVec 64 → SepProp := fun pc => ⌜pc = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (144 + sC) ∗ (⌜rb'.x0.truncate
    16 = (polyComputeAtVal p x).value⌝ ∗ postR)
  dsimp only [evalAddr, gf16Slice]; sym_stack_alloc 144; rw [Nat.add_sub_cancel_left 144 sC]; have hspF : spF.toNat % 16 = 0 :=
    (by dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; change (rb.sp.toNat - 144) % 16 = 0; omega)
  have hsp8_16 : (spF + 8#64).toNat + 16 ≤ 2 ^ 64 := by
    dsimp only [spF]; have := rb.sp.isLt; rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; change (rb.sp.toNat - 144 + 8) % 2 ^ 64 + 16 ≤ 2
      ^ 64; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ha16_sp : (spF + 8#64) + 8#64 = spF + 16#64 := (by rw [BitVec.add_assoc]; rfl)
  suffices h60 : ∀ (rb60 : MachineRegs) (xsPtr : BitVec 64) (pM sM : Nat), SimdSaved rb rb60 → xsPtr ≠ 0#64 → xsPtr.toNat + 2 * xsCap p.coefficients.length ≤ 2 ^ 64 → pA -
    polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length ≤ pM + A.freeRefund (2 * xsCap p.coefficients.length) →
    sA - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length ≤ sM → rb60.x0 = xsPtr
    → rb60.x19 = rb.x0 → rb60.x20 = bv64 p.coefficients.length → rb60.x21.truncate 16 = x.value → rb60.x29 = spF + 48#64 → rb60.sp = spF → Reaches onExit (evalAddr pl + 0x60#64)
    (ctx ∗ regsOwn rb60 ∗ StackBelow spF sC ∗ stackSlots spF (bv64 (xsCap p.coefficients.length)) xsPtr 1#64 ∗ savedRegs spF rb ∗ ptsToU16 xsPtr .full 1#16 ∗ ptsToUninit (xsPtr +
    2#64) 2 ∗ ptsToUninit (xsPtr + 4#64) (2 * (xsCap p.coefficients.length - 2)) ∗ A.Block xsPtr (2 * xsCap p.coefficients.length) ∗ gf16Slice rb.x0 dq p.coefficients ∗ stPre ∗
    A.Heap pM sM) postG by
    sym_steps; rw [hx1]; sym_branch hcbz
    · have hlen0 : p.coefficients.length = 0 := (bv64_eq0 hlen64).mp hcbz; have hcap0 : xsCap p.coefficients.length = 4 := (by simp [xsCap, hlen0]); have hphys0 : A.allocPhys
        8 ≤ pA := (by simpa [polyComputeAtPhysNeedGen, hlen0] using hphys); have hslots0 : A.allocSlots 8 ≤ sA := (by simpa [polyComputeAtSlotsCostGen, hlen0] using hslots);
        sym_steps to 0x2b4; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl, ← u64_pair, ha16_sp]; have hgrow0 := grow_one_gf16_fresh_alloc_ok A hpl.rawVec
        hraw_ctx hshim (spF + 8#64) 2#64 pA sA; have hpure_g0 : (spF + 8#64) = spF + 8#64 ∧ (spF + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 2 * 4 ≤ A.maxReq ∧ A.allocPhys (2 * 4) ≤ pA ∧
        A.allocSlots (2 * 4) ≤ sA := ⟨rfl, hsp8_16, h8_max, hphys0, hslots0⟩; sym_call hgrow0; have hsG0 := simd_call (simd_refl rb) ‹CalleeSavedPreserved _ _›; refine
        reaches_ex_pure4 fun xsF ⟨hne0, _, _, hbnd0⟩ => ?_
      have hsp_xsF : ptsToUninit xsF 8 = (ptsToUninit xsF 2 ∗ ptsToUninit (xsF + 2#64) 2 ∗ ptsToUninit (xsF + 4#64) 4) :=
        (by rw [(show (8 : Nat) = 2 + (2 + 4) by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide), BitVec.add_assoc]; rfl); rw [← ha16_sp, hdr_merge, hsp_xsF];
        dsimp only [spF]; sym_steps to 0x60; rw [h1_64, h1_16, ← u64_pair, ha16_sp]; refine apply_at_pc (h60 _ xsF (pA - A.allocPhys 8) (sA - A.allocSlots 8) (simd_congr
        hsG0) hne0 (by rw [hcap0]; omega)
        (by rw [hcap0, show 2 * 4 = 8 by decide]; simp only [polyComputeAtPhysCostGen, hlen0]; omega)
        (by simp [polyComputeAtSlotsCostGen, hlen0]) rfl rfl rfl (by rw [orr_wzr16, hx2]) rfl rfl) ?_
      rw [hcap0]; dsimp only [stackSlots, gf16Slice, ptsToU64, ptsToU16, savedRegs, spF]; sep_perm
    · have hlen_ne0 : p.coefficients.length ≠ 0 := fun h => Bool.noConfusion (hcbz.symm.trans ((bv64_eq0 hlen64).mpr h))
      sym_steps to 0x34; rw [shl1_bv64]; sym_call hshim; have hsS := simd_call (simd_refl rb) ‹CalleeSavedPreserved _ _›; sym_steps to 0x40; have halloc := A.alloc_ok
        pA sA; have hreq_n : (bv64 (2 * p.coefficients.length)).toNat = 2 * p.coefficients.length := (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have hpure_a : 1 ≤
        (bv64 (2 * p.coefficients.length)).toNat ∧ (bv64 (2 * p.coefficients.length)).toNat ≤ A.maxReq ∧ (2#64 : BitVec 64).toNat ≤ 16 ∧ (2#64 : BitVec 64).toNat ≤ (bv64 (2
        * p.coefficients.length)).toNat ∧ A.allocPhys (bv64 (2 * p.coefficients.length)).toNat ≤ pA ∧ A.allocSlots (bv64 (2 * p.coefficients.length)).toNat ≤ sA :=
        (by rw [hreq_n]; exact ⟨by omega, hrm_a, by decide, by change 2 ≤ _; omega, phys_alloc_gen hlen_ne0 hphys, slots_alloc_gen hlen_ne0 hslots⟩); sym_call halloc; have hsA0 :=
        simd_call hsS ‹CalleeSavedPreserved _ _›; refine reaches_pure_4th fun ⟨hne_a, _, _, hbnd_a⟩ => ?_
      rw [hreq_n] at hbnd_a ⊢; sym_branch hoom; · exact False.elim (hne_a (beq_iff_eq.mp hoom))
      · let ptr_a := rb_ret.x0; rw [Eq.trans (congrArg (ptsToUninit ptr_a) (show 2 * p.coefficients.length = 2 + (2 * p.coefficients.length - 2) by omega)) (ptsToUninit_add
          (by omega))]; sym_steps to 0x5c; rw [h1_64, h1_16, ← u64_pair, ha16_sp]; sym_branch hbeq1
        · have hlen1 : p.coefficients.length = 1 := (bv64_eq1 hlen64).mp hbeq1; have hcap1 : xsCap p.coefficients.length = 4 := (by simp [xsCap, hlen1]); sym_steps to 0x2d4; have
            hgrow1 := grow_one_gf16_grow_alloc_ok A hpl.rawVec hraw_ctx (spF + 8#64) ptr_a 1 (leBytes16 1#16) (pA - A.allocPhys 2) (sA - A.allocSlots 2); have hpg1 :
            A.reallocPhys 8 ≤ pA - A.allocPhys 2 := (by simp only [polyComputeAtPhysNeedGen, hlen1] at hphys; omega); have hsg1 : A.reallocSlots 8 ≤ sA - A.allocSlots 2 :=
            (by simp only [polyComputeAtSlotsCostGen, hlen1] at hslots; omega); have hpure_g1 : (spF + 8#64) = spF + 8#64 ∧ (spF + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 1 ∧ ptr_a ≠ 0#64 ∧
            (leBytes16 1#16).length ≤ 2 * 1 ∧ 2 * rawVecGrowOneCap 1 ≤ A.maxReq ∧ A.reallocPhys (2 * rawVecGrowOneCap 1) ≤ pA - A.allocPhys 2 ∧ A.reallocSlots (2 *
            rawVecGrowOneCap 1) ≤ sA - A.allocSlots 2 := ⟨rfl, hsp8_16, Nat.le_refl 1, hne_a, by decide, h8_max, hpg1, hsg1⟩; simp only [hlen1, show 2 * 1 = 2 by decide,
            show 2 - 2 = 0 by decide]; sym_call hgrow1; have hsG1 := simd_call hsA0 ‹CalleeSavedPreserved _ _›; refine reaches_ex_pure4 fun ptr_g ⟨hne1, _, _, hbnd1⟩ => ?_
          dsimp only [rawVecGrowOneCap] at hbnd1 ⊢; rw [show Nat.max (2 * 1) 4 = 4 by decide] at hbnd1 ⊢
          have hsp_g1 : ptsToUninit (ptr_g + 2#64) 6 = (ptsToUninit (ptr_g + 2#64) 2 ∗ ptsToUninit (ptr_g + 4#64) 4) :=
            (by rw [(show (6 : Nat) = 2 + 4 by decide), ptsToUninit_add (by decide), BitVec.add_assoc]; rfl); rw [(show 2 * 4 - 2 = 6 by decide), (show 2 * 4 = 8 by decide),
            (show BitVec.ofNat 64 4 = 4#64 from rfl), hsp_g1]; dsimp only [spF]; sym_steps to 0x60
          refine apply_at_pc (h60 _ ptr_g (pA - A.allocPhys 2 - A.reallocPhys 8 + A.freeRefund 2)
            (sA - A.allocSlots 2 - A.reallocSlots 8) (simd_congr hsG1) hne1 (by rw [hcap1]; omega)
            (by rw [hcap1, show 2 * 4 = 8 by decide]; simp only [polyComputeAtPhysCostGen, hlen1];
                simp only [polyComputeAtPhysNeedGen, hlen1] at hphys; omega)
            (by simp only [polyComputeAtSlotsCostGen, hlen1]; omega)
            rfl rfl (by simp [hlen1]) (by rw [orr_wzr16, hx2]) rfl rfl) ?_
          rw [hcap1]; dsimp only [stackSlots, gf16Slice, ptsToU64, ptsToU16, savedRegs, spF]; sep_perm
        · have hlen_ne1 : p.coefficients.length ≠ 1 := fun h => Bool.noConfusion (hbeq1.symm.trans ((bv64_eq1 hlen64).mpr h))
          have hcap2 : xsCap p.coefficients.length = p.coefficients.length := (by unfold xsCap; split <;> omega)
          have hsp_ge2 : ptsToUninit (ptr_a + 2#64) (2 * p.coefficients.length - 2) = (ptsToUninit (ptr_a + 2#64) 2 ∗ ptsToUninit (ptr_a + 4#64) (2 * (p.coefficients.length -
            2))) := (by rw [(show 2 * p.coefficients.length - 2 = 2 + 2 * (p.coefficients.length - 2) by omega), ptsToUninit_add (by omega), BitVec.add_assoc]; rfl);
            rw [hsp_ge2]; refine apply_at_pc (h60 _ ptr_a (pA - A.allocPhys (2 * p.coefficients.length)) (sA - A.allocSlots (2 * p.coefficients.length)) (simd_congr hsA0)
            hne_a (by rw [hcap2]; exact hbnd_a) (by rw [hcap2]; exact phys_end_ge2_gen hlen_ne0 hlen_ne1) (slots_end_ge2_gen hlen_ne0 hlen_ne1) rfl rfl rfl (by rw [orr_wzr16, hx2]) rfl
            rfl) ?_
          rw [hcap2]; dsimp only [stackSlots, gf16Slice, ptsToU64, ptsToU16, savedRegs, spF]; sep_perm
  intro rb60 xsPtr pM sM hs60 hxs_ne hxs_bnd hphys_end hslots_end hr0 hr19 hr20 hr21 hr29 hrsp
  have hrb60 : rb60 =
      { rb60 with x0 := xsPtr, x19 := rb.x0, x20 := bv64 p.coefficients.length, x29 := spF + 48#64, sp := spF } := by
    cases rb60; dsimp only at hr0 hr19 hr20 hr29 hrsp; subst hr0 hr19 hr20 hr29 hrsp; rfl
  rw [hrb60]; dsimp only [evalAddr, stackSlots, gf16Slice, spF]; sym_steps to 0x74; rw [res_atom16, hr21]; let fR : SepProp := savedRegs spF rb ∗ A.Block xsPtr (2 * xsCap
    p.coefficients.length) ∗ A.Heap pM sM; refine apply_at_pc (hmid spF xsPtr fR postG _ hspF (simd_congr hs60) rfl rfl rfl rfl rfl rfl rfl ?_)
    (by rw [← ptsTo_xs0]; dsimp only [stackSlots, gf16Slice, stAddr, fR, ptsToU16, spF, storageAtom, AtomSep.ObjLink.ObjDataAtom.id]; sep_perm); intro rb268 xsEnd lenW hsimd268
    hr268_x20 hr268_sp hxs_le; dsimp only [SimdSaved] at hsimd268
  have hrb268 : rb268 = { rb268 with sp := spF } := by cases rb268; dsimp only at hr268_sp; subst hr268_sp; rfl
  rw [hrb268]; have hcap_max := xsCap_max hrm; have hcap_ge2 := xsCap_ge2 p.coefficients.length; refine apply_at_pc (reclaim_mid_xs A.Block _ spF xsPtr lenW sC (xsCap
    p.coefficients.length) xsEnd (gf16Slice rb.x0 dq p.coefficients ∗ stPost ∗ savedRegs spF rb ∗ A.Heap pM sM) postG hxs_le hcap_max ?_) (by dsimp only [fR]; sep_perm);
    dsimp only [evalAddr, stackSlots, gf16Slice, savedRegs, spF]; sym_steps to 0x26c; sym_branch hcc
  · exact absurd ((bv64_eq0 (by omega : xsCap p.coefficients.length < 2 ^ 64)).mp hcc) (by omega)
  · sym_steps to 0x27c; rw [shl1_bv64]; have hreq_d : (bv64 (2 * xsCap p.coefficients.length)).toNat = 2 * xsCap p.coefficients.length :=
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]); have hdealloc := A.dealloc_ok xsPtr (2 * xsCap p.coefficients.length) pM sM; have hpure_d : xsPtr = xsPtr ∧
      xsPtr ≠ 0#64 := ⟨rfl, hxs_ne⟩; sym_call hdealloc; sym_steps; sym_stack_free; sep_rw [A.Heap_mono hphys_end hslots_end]; dsimp only [gf16Slice] at hpE; sep_rw [hpE];
      dsimp only [postG]; sym_ret
set_option maxHeartbeats 400000 in
private theorem powers_loop_from_110 (hpl : SpqrPolyEvalPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl) (hpmull : ctx ⊢ AtomSep.cpuPmull) (rb0 : MachineRegs) (spF xsPtr cP : BitVec 64) (sC len : Nat) (fR :
    SepProp) (postG : BitVec 64 → SepProp) (hspF : spF.toNat % 16 = 0) (hal4 : (stAddr pl + 16#64).toNat % 4 = 0) (hlen_max : 2 * len ≤ MAX_MALLOC_REQ) : ∀ (rem i : Nat) (xs :
    List GF16) (a b : GF16) (rb : MachineRegs), 2 ≤ i → xs.length = i → len = i + rem + 1 → ConstRegs pl spF rb0 rb → rb.x0.truncate 16 = a.value → rb.x1.truncate 16 = b.value →
    rb.x19 = cP → rb.x20 = bv64 len → rb.x28 = bv64 i → (∀ rb1a0 : MachineRegs, ConstRegs pl spF rb0 rb1a0 → rb1a0.x1 = bv64 len → rb1a0.x19 = cP → rb1a0.x20 = bv64 len →
    rb1a0.x27 = xsPtr → Reaches onExit (evalAddr pl + 0x1a0#64) (ctx ∗ regsOwn rb1a0 ∗ StackBelow spF sC ∗ vecHdr spF (bv64 len) xsPtr (bv64 len) ∗ gf16Slice xsPtr .full
    (computeAtPowersPure (i + 1) rem (xs ++ [GF16.mul a b])) ∗ ptsToUninit (xsPtr + bv64 (2 * len)) 0 ∗ ptsToU8 (stAddr pl) .full 1#8 ∗ ptsToU32 (stAddr pl + 16#64) .full 0#32 ∗
    fR) postG) → Reaches onExit (evalAddr pl + 0x110#64) (ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ vecHdr spF (bv64 len) xsPtr (bv64 i) ∗ gf16Slice xsPtr .full xs ∗ ptsToUninit
    (xsPtr + bv64 (2 * i)) (2 * (rem + 1)) ∗ ptsToU8 (stAddr pl) .full 1#8 ∗ ptsToU32 (stAddr pl + 16#64) .full 0#32 ∗ fR) postG := by
  rcases extract_ctx hctx with ⟨hcode, hc_u, hroRed⟩; have hv114 := hpl.ven_compute_at 0x114 (by decide); have hunr := gf16_mul2_unreduced_atom_ok (onExit := onExit) hc_u hpmull; have
    hmax63 := max_req63
  intro rem; induction rem using Nat.strongRecOn with | ind rem ih =>
  rintro i xs a b rb hi2 hxl hle_eq ⟨hsimd, hx23, hx24, hx25, hx29, hsp⟩ ha hb hx19 hx20 hx28 hpost
  have hrb : rb = { rb with
      x19 := cP, x20 := bv64 len, x23 := stAddr pl + 16#64,
      x24 := pl.atomAddr reduceBytesAtom.id, x25 := pageOf (stAddr pl), x28 := bv64 i,
      x29 := spF + 48#64, sp := spF } := by
    cases rb; dsimp only at hx19 hx20 hx23 hx24 hx25 hx28 hx29 hsp; subst hx19 hx20 hx23 hx24 hx25 hx28 hx29 hsp; rfl
  rw [hrb, red_id_eq]; dsimp only [evalAddr, stAddr, vecHdr, gf16Slice]; let prod := polyMul b.value a.value; sym_steps to 0x114; sym_call hunr; have hsimd1 := simd_call hsimd
    ‹CalleeSavedPreserved _ _›
  refine reaches_pure_4th fun ⟨hx0_u, _⟩ => ?_; rw [ha, hb, orr_wzr0] at hx0_u; rw [hx0_u]; sym_steps to 0x120
  rw [lsr56_eq a.value b.value, lsr32_eq a.value b.value]; refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((prod >>> 24).truncate 8)) ?_
  sym_steps to 0x128; refine Reaches.mono_pre drop_ro_u16 ?_; rw [zext64_trunc32_xor prod ((reduceByteEntry ((prod >>> 24).truncate 8)).zeroExtend 32 <<< 8)]; sym_steps to 0x12c;
    rw [ubfx16_x9_eq]; refine Reaches.mono_pre (dup_roData_reduceBytes hroRed (((prod ^^^ ((reduceByteEntry ((prod >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8))
    ?_
  sym_steps to 0x134; refine Reaches.mono_pre drop_ro_u16 ?_; sym_steps to 0x140; sym_branch hne_cap
  · have hsp_pw : ptsToUninit (xsPtr + bv64 (2 * i)) (2 * (rem + 1)) =
        (ptsToUninit (xsPtr + (bv64 i <<< 1)) 2 ∗ ptsToUninit (xsPtr + bv64 (2 * (i + 1))) (2 * rem)) := by
      rw [shl1_bv64, (show 2 * (rem + 1) = 2 + 2 * rem by omega), ptsToUninit_add (by omega), BitVec.add_assoc]; dsimp only [bv64]; rw [← BitVec.ofNat_add (2 * i) 2,
        (show 2 * i + 2 = 2 * (i + 1) by omega)]
    rw [hsp_pw]; sym_steps to 0xd4; rw [add1_bv64 i, shl1_bv64 i, accel_mul1_reduce_eq a b]; sym_branch hbE
    · have hlen_i1 : len = i + 1 := bv64_inj (by omega) (by omega) (beq_iff_eq.mp hbE); have hrem0 : rem = 0 := (by omega); subst hrem0 hlen_i1; dsimp only [computeAtPowersPure]
        at hpost; refine apply_at_pc (hpost _ ⟨simd_congr hsimd1, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) ?_
      rw [gf16Slice, ← hxl, ptsTo_gf16_snoc xsPtr .full xs (GF16.mul a b) (by omega)]; dsimp only [stAddr, vecHdr, ptsToU16, ptsToU64]; sep_perm
    · rcases rem with _ | rem'
      · exact False.elim (Bool.noConfusion (hbE.symm.trans (beq_iff_eq.mpr (congrArg bv64 (by omega)))))
      · let i' := i + 1; let xs' := xs ++ [GF16.mul a b]; have hxs'_len : xs'.length = i' := (by rw [List.length_append, List.length_singleton, hxl]); have hsnoc : (ptsTo
          xsPtr .full (gf16ListLeBytes xs) ∗ ptsTo (xsPtr + bv64 (2 * i)) .full (leBytes16 (GF16.mul a b).value)) = ptsTo xsPtr .full (gf16ListLeBytes xs') :=
          (by rw [← hxl]; exact (ptsTo_gf16_snoc xsPtr .full xs (GF16.mul a b) (by omega)).symm); have hal4' := hal4; dsimp only [stAddr] at hal4'; rw [st_id_eq] at hal4';
          rw [st_id_eq]; sym_steps to 0xe0; rw [lsr1_bv64 (by omega)]; sym_branch hb1
        · exact absurd ((bv64_le (by omega) (by omega)).mp (of_decide_eq_true hb1)) (by omega)
        · sym_steps to 0xf0; rw [and1_bv64 i', ← BitVec.ofNat_add]; sym_branch hb2
          · exact absurd ((bv64_le (by omega) (by omega)).mp (of_decide_eq_true hb2)) (by omega)
          · sep_rw [hsnoc]; rw [ptsTo_gf16_focus xsPtr .full xs' (i' / 2) (by omega) (by omega), ← shl1_ofNat (i' / 2)]; sym_steps to 0xf8; sep_rw [unfocus_gf16 xsPtr .full xs'
              (i' / 2) (by omega) (by omega)]; rw [gf16Slice, ptsTo_gf16_focus xsPtr .full xs' (i' / 2 + i' % 2) (by omega) (by omega), ← shl1_ofNat (i' / 2 + i' % 2)]; sym_steps
              to 0xfc; sep_rw [unfocus_gf16 xsPtr .full xs' (i' / 2 + i' % 2) (by omega) (by omega)]; sym_steps to 0x110; dsimp only [computeAtPowersPure] at hpost; exact
              apply_at_pc (ih rem' (Nat.lt_succ_self rem') i' xs' (xs'.getD (i' / 2) GF16.ZERO) (xs'.getD (i' / 2 + i' % 2) GF16.ZERO) _ (by omega) hxs'_len (by omega)
              ⟨simd_congr hsimd1, rfl, rfl, rfl, rfl, rfl⟩ (trunc_zext16 _) (trunc_zext16 _) rfl rfl rfl hpost)
              (by dsimp only [stAddr, vecHdr, gf16Slice, ptsToU8, ptsToU32, ptsToU64]; rw [← st_id_eq]; sep_perm)
  · exact absurd (bv64_inj (by omega) (by omega) (bne_eq_false_iff_eq.mp hne_cap)) (by omega)
set_option maxHeartbeats 400000 in
private theorem dot_loop_from_1f4 (hpl : SpqrPolyEvalPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl) (hpmull : ctx ⊢ AtomSep.cpuPmull) (rb0 : MachineRegs) (spF : BitVec 64) (dq : Dfrac) (sC : Nat) (postG :
    BitVec 64 → SepProp) (hspF : spF.toNat % 16 = 0) (hal4 : (stAddr pl + 16#64).toNat % 4 = 0) : ∀ (rem : Nat) (cs' : List GF16), cs'.length = rem → ∀ (c xk : GF16) (xs' : List
    GF16) (nCP nXP : BitVec 64) (acc : GF16) (fR : SepProp) (rb : MachineRegs), rem ≤ xs'.length → 2 * rem + 2 ≤ 2 ^ 64 → 2 * xs'.length ≤ 2 ^ 64 → DotRegs pl spF nCP nXP acc
    (rem + 1) rb0 rb → rb.x0.truncate 16 = c.value → rb.x1.truncate 16 = xk.value → (∀ rb268 : MachineRegs, SimdSaved rb0 rb268 → rb268.x20.truncate 16 = ((cs'.zip xs').foldl
    (fun out (a, b) => GF16.add out (GF16.mul a b)) (GF16.add acc (GF16.mul c xk))).value → rb268.sp = spF → Reaches onExit (evalAddr pl + 0x268#64) (ctx ∗ regsOwn rb268 ∗
    StackBelow spF sC ∗ gf16Slice nCP dq cs' ∗ gf16Slice nXP .full xs' ∗ ptsToU8 (stAddr pl) .full 1#8 ∗ ptsToU32 (stAddr pl + 16#64) .full 0#32 ∗ fR) postG) → Reaches onExit
    (evalAddr pl + 0x1f4#64) (ctx ∗ regsOwn rb ∗ StackBelow spF sC ∗ gf16Slice nCP dq cs' ∗ gf16Slice nXP .full xs' ∗ ptsToU8 (stAddr pl) .full 1#8 ∗ ptsToU32 (stAddr pl +
    16#64) .full 0#32 ∗ fR) postG := by
  rcases extract_ctx hctx with ⟨hcode, hc_u, hroRed⟩; have hv1f8 := hpl.ven_compute_at 0x1f8 (by decide); have hunr := gf16_mul2_unreduced_atom_ok (onExit := onExit) hc_u hpmull
  intro rem; induction rem using Nat.strongRecOn with | ind rem ih =>
  rintro cs' hcl c xk xs' nCP nXP acc fR rb hlen_le hcbnd hxbnd ⟨⟨hsimd, hx23, hx24, hx25, hx29, hsp⟩, hx19, hx20, hx27, hx28⟩ hc hxk hpost
  have hrb : rb = { rb with
      x19 := nCP, x23 := stAddr pl + 16#64, x24 := pl.atomAddr reduceBytesAtom.id,
      x25 := pageOf (stAddr pl), x27 := nXP, x28 := bv64 (rem + 1), x29 := spF + 48#64, sp := spF } := by
    cases rb; dsimp only at hx19 hx23 hx24 hx25 hx27 hx28 hx29 hsp; subst hx19 hx23 hx24 hx25 hx27 hx28 hx29 hsp; rfl
  rw [hrb, red_id_eq]; dsimp only [evalAddr, stAddr, gf16Slice]; let prod := polyMul xk.value c.value; sym_steps to 0x1f8; sym_call hunr; have hsimd1 := simd_call hsimd
    ‹CalleeSavedPreserved _ _›
  refine reaches_pure_4th fun ⟨hx0_u, _⟩ => ?_; rw [hc, hxk, orr_wzr0] at hx0_u; rw [hx0_u]; sym_steps to 0x204
  rw [lsr56_eq c.value xk.value, lsr32_eq c.value xk.value]; refine Reaches.mono_pre (dup_roData_reduceBytes hroRed ((prod >>> 24).truncate 8)) ?_
  sym_steps to 0x20c; refine Reaches.mono_pre drop_ro_u16 ?_; rw [zext64_trunc32_xor prod ((reduceByteEntry ((prod >>> 24).truncate 8)).zeroExtend 32 <<< 8)]; sym_steps to 0x210;
    rw [ubfx16_x9_eq]; refine Reaches.mono_pre (dup_roData_reduceBytes hroRed (((prod ^^^ ((reduceByteEntry ((prod >>> 24).truncate 8)).zeroExtend 32 <<< 8)) >>> 16).truncate 8))
    ?_
  sym_steps to 0x218; refine Reaches.mono_pre drop_ro_u16 ?_; sym_steps to 0x220; rw [sub1_bv64 (by omega)]; sym_branch hne_rem
  · rcases cs' with _ | ⟨c2, cs''⟩; · subst hcl; exact absurd rfl (bne_iff_ne.mp hne_rem)
    · rcases xs' with _ | ⟨xk2, xs''⟩; · simp [List.length_cons] at hcl hlen_le; omega
      · simp only [List.length_cons] at hcl hxbnd; have hal4' := hal4; dsimp only [stAddr] at hal4'; rw [st_id_eq] at hal4'; subst hcl; rw [ptsTo_gf16_cons nCP dq c2 cs''
          (by simp only [List.length_cons]; omega), ptsTo_gf16_cons nXP .full xk2 xs'' (by simp only [List.length_cons]; omega), st_id_eq]; sym_steps to 0x1f4; refine apply_at_pc
          (ih cs''.length (Nat.lt_succ_self _) cs'' rfl c2 xk2 xs'' (nCP + 2#64) (nXP + 2#64) (GF16.add acc (GF16.mul c xk)) (ptsToU16 nCP dq c2.value ∗ ptsToU16 nXP .full
          xk2.value ∗ fR) _ (by simp only [List.length_cons] at hlen_le; omega) (by omega) (by omega) ⟨⟨simd_congr hsimd1, rfl, rfl, rfl, rfl, rfl⟩, rfl, accel_dot_step_eq c xk
          acc rb.x20 hx20, rfl, rfl⟩ (trunc_zext16 c2.value) (trunc_zext16 xk2.value) ?_)
          (by dsimp only [stAddr, gf16Slice, ptsToU8, ptsToU16, ptsToU32]; rw [← st_id_eq]; sep_perm); intro rb268 hs268 hr20 hrsp; exact apply_at_pc (hpost rb268 hs268 hr20
          hrsp)
          (by dsimp only [gf16Slice]; rw [ptsTo_gf16_cons nCP dq c2 cs'' (by simp only [List.length_cons]; omega),
            ptsTo_gf16_cons nXP .full xk2 xs'' (by simp only [List.length_cons]; omega)]; sep_perm)
  · have hrem0 : rem = 0 := Nat.succ.inj (bv64_inj (by omega) (by decide) (bne_eq_false_iff_eq.mp hne_rem))
    subst hrem0; rcases List.eq_nil_of_length_eq_zero hcl with rfl; sym_steps to 0x268
    exact apply_at_pc (hpost _ (simd_congr hsimd1) (accel_dot_step_eq c xk acc rb.x20 hx20) rfl) Entails.rfl
set_option maxHeartbeats 400000 in
private theorem middle_once (init : Bool) (dq : Dfrac) (p : Poly) (x : GF16) (cP spF xsPtr lA : BitVec 64) (dL : Dfrac) (lF : BitVec 8) (hS sC : Nat) (hI fR0 fR : SepProp) (rb0
    rb74 : MachineRegs) (postG : BitVec 64 → SepProp) (hpl : SpqrPolyEvalPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl) (hinit : init = false → SpqrCpuInitDeps onExit pl ctx
    lA dL lF 0x2319fb#64 hS hI hI ∧ 128 + hS ≤ sC ∧ fR = (ptsToU8 lA dL lF ∗ hI ∗ fR0)) (hspF : spF.toNat % 16 = 0) (hs74 : SimdSaved rb0 rb74) (hrm : 2 * p.coefficients.length ≤
    MAX_MALLOC_REQ) (hr1 : rb74.x1 = 2#64) (hr19 : rb74.x19 = cP) (hr20 : rb74.x20 = bv64 p.coefficients.length) (hr23 : rb74.x23 = stAddr pl + 16#64) (hr27 : rb74.x27 = xsPtr)
    (hr29 : rb74.x29 = spF + 48#64) (hrsp : rb74.sp = spF) (hpost : MidPost onExit pl ctx rb0 p x cP dq spF xsPtr sC (if p.coefficients.length = 0 then SpqrOnceStorageAt pl init
    else SpqrCpuStorageHwReady pl) fR postG) : Reaches onExit (evalAddr pl + 0x74#64) (ctx ∗ regsOwn rb74 ∗ StackBelow spF sC ∗ stackSlots spF (bv64 (xsCap
    p.coefficients.length)) xsPtr 1#64 ∗ gf16Slice xsPtr .full [GF16.ONE, x] ∗ ptsToUninit (xsPtr + 4#64) (2 * (xsCap p.coefficients.length - 2)) ∗ gf16Slice cP dq p.coefficients
    ∗ SpqrOnceStorageAt pl init ∗ fR) postG := by
  have hv184 := hpl.ven_compute_at 0x184 (by decide); have hv24c := hpl.ven_compute_at 0x24c (by decide); have hmax63 := max_req63
  have hrb74 : rb74 = { rb74 with
      x1 := 2#64, x19 := cP, x20 := bv64 p.coefficients.length,
      x23 := stAddr pl + 16#64, x27 := xsPtr, x29 := spF + 48#64, sp := spF } := by
    cases rb74; dsimp only at hr1 hr19 hr20 hr23 hr27 hr29 hrsp; subst hr1 hr19 hr20 hr23 hr27 hr29 hrsp; rfl
  rw [hrb74]; rcases hcs : p.coefficients with _ | ⟨c0, csMore⟩
  · have hcode := (extract_ctx hctx).1
    dsimp only [evalAddr, stAddr, stackSlots, gf16Slice]; simp only [List.length_nil]; sym_steps to 0x268; refine apply_at_pc (hpost _ [GF16.ONE, x] 2#64 (simd_congr hs74)
      (by rw [orr_wzr0]; simp [polyComputeAtVal, hcs]; rfl) rfl (by simp [hcs, xsCap])) ?_
    simp only [hcs, List.length_nil, ↓reduceIte]; rw [show [GF16.ONE, x].length = 2 from rfl, show bv64 (2 * 2) = 4#64 from rfl]; dsimp only [stackSlots, gf16Slice, ptsToU64];
      sep_perm
  · let ctx' : SepProp := match init with | true => ctx ∗ AtomSep.cpuPmull | false => ctx
    have : SepPersistent ctx' := by cases init <;> dsimp only [ctx'] <;> infer_instance
    have hctx'_to_ctx : ctx' ⊢ ctx := by cases init <;> dsimp only [ctx'] <;> sep_cancel
    have hctx' : ctx' ⊢ SpqrPolyEvalCodeCtx pl := Entails.trans hctx'_to_ctx hctx
    have hcode : ctx' ⊢ CodeAtomLoaded polyComputeAtAtom pl := (extract_ctx hctx').1
    have hpmull' : ctx' ⊢ AtomSep.cpuPmull := by
      cases init
      · exact (hinit rfl).1.pmull_ok rfl
      · dsimp only [ctx']; exact AtomSep.sepConj_elim_right _ _
    have hpost_r : MidPost onExit pl ctx' rb0 p x cP dq spF xsPtr sC (SpqrCpuStorageHwReady pl) fR postG := fun rb268 xsEnd lenW hs268 hr20' hrsp' hle =>
      Reaches.mono_pre (Entails.trans (AtomSep.sepConj_mono_left _ hctx'_to_ctx)
        (by simp only [hcs, show ¬((c0 :: csMore).length = 0) by simp, ↓reduceIte]; sep_perm))
        (hpost rb268 xsEnd lenW hs268 hr20' hrsp' hle)
    let fl0 : BitVec 8 := match init with | true => 1#8 | false => 0xff#8
    let st0 : BitVec 32 := match init with | true => 0#32 | false => 3#32
    have hunp : (ctx ∗ SpqrOnceStorageAt pl init) ⊢
        (⌜(stAddr pl).toNat % 8 = 0 ∧ (stAddr pl).toNat + 24 ≤ 2 ^ 48⌝ ∗ ctx' ∗ stLayout pl fl0 st0) := by
      cases init
      · rcases hinit rfl with ⟨hcpu, _, _⟩
        dsimp only [ctx', SpqrOnceStorageAt, fl0, st0, stLayout, stAddr]
        have hu := spqrWritableInit_unpack pl hcpu.storage_align
        dsimp only [ONCE_INCOMPLETE] at hu ⊢
        exact Entails.trans (AtomSep.sepConj_mono_right _ hu) (by sep_perm)
      · dsimp only [ctx', SpqrOnceStorageAt, fl0, st0, stLayout, stAddr]
        rw [show SpqrCpuStorageHwReady pl = SpqrCpuStorageReadyAt pl 1#8 from rfl, CpuCheck.spqrCpuStorageReadyAt_one_eq]
        dsimp only [ONCE_COMPLETE]; sep_perm
    refine Reaches.mono_pre (P' := (⌜(stAddr pl).toNat % 8 = 0 ∧ (stAddr pl).toNat + 24 ≤ 2 ^ 48⌝ ∗ ctx' ∗ stLayout pl fl0 st0) ∗ (regsOwn { rb74 with
        x1 := 2#64, x19 := cP, x20 := bv64 (c0 :: csMore).length, x23 := stAddr pl + 16#64, x27 := xsPtr, x29 := spF + 48#64, sp := spF } ∗ StackBelow spF sC ∗ stackSlots spF
      (bv64 (xsCap (c0 :: csMore).length)) xsPtr 1#64 ∗ gf16Slice xsPtr .full [GF16.ONE, x] ∗ ptsToUninit (xsPtr + 4#64) (2 * (xsCap (c0 :: csMore).length - 2)) ∗ gf16Slice cP dq
      (c0 :: csMore) ∗ fR)) (Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ hunp)) ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hal, hbS⟩ => Reaches.mono_pre (P' := ctx' ∗ regsOwn { rb74 with
        x1 := 2#64, x19 := cP, x20 := bv64 (c0 :: csMore).length, x23 := stAddr pl + 16#64, x27 := xsPtr, x29 := spF + 48#64, sp := spF } ∗ StackBelow spF sC ∗ stackSlots spF
      (bv64 (xsCap (c0 :: csMore).length)) xsPtr 1#64 ∗ gf16Slice xsPtr .full [GF16.ONE, x] ∗ ptsToUninit (xsPtr + 4#64) (2 * (xsCap (c0 :: csMore).length - 2)) ∗ gf16Slice cP dq
      (c0 :: csMore) ∗ stLayout pl fl0 st0 ∗ fR) (by sep_perm) ?_; have hal4 :=
      storage_add16_align4 hal hbS; have hal4' := hal4; dsimp only [stAddr] at hal4'; rw [st_id_eq] at hal4'; have hsp32 : (spF + 48#64) - 16#64 = spF + 32#64 :=
      (by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl); have hsp40 : (spF + 32#64) + 8#64 = spF + 40#64 := (by rw [BitVec.add_assoc]; rfl); rcases once_pure_conds pl spF
      hal hbS with ⟨hp_o1, hp_o2, _, hp_o4, hp_o5⟩; dsimp only [stAddr] at hp_o1 hp_o4 hp_o5; by_cases hsm : csMore.length ≤ 1
    · suffices h1f4 : ∀ rb1f4 : MachineRegs, DotRegs pl spF (cP + 2#64) (xsPtr + 2#64) GF16.ZERO (csMore.length + 1) rb0 rb1f4 → rb1f4.x0.truncate 16 = c0.value →
        rb1f4.x1.truncate 16 = GF16.ONE.value → Reaches onExit (evalAddr pl + 0x1f4#64) (ctx' ∗ regsOwn rb1f4 ∗ StackBelow spF sC ∗ stackSlots spF (bv64 (xsCap (c0 ::
        csMore).length)) xsPtr 2#64 ∗ ptsToU16 cP dq c0.value ∗ gf16Slice (cP + 2#64) dq csMore ∗ ptsToU16 xsPtr .full 1#16 ∗ gf16Slice (xsPtr + 2#64) .full [x] ∗ ptsToUninit
        (xsPtr + 4#64) (2 * (xsCap (c0 :: csMore).length - 2)) ∗ stLayout pl 1#8 0#32 ∗ fR) postG by
        dsimp only [evalAddr, stAddr, stackSlots, stLayout, gf16Slice]; rw [ptsTo_gf16_cons cP dq c0 csMore (by simp only [List.length_cons]; omega), ptsTo_gf16_cons xsPtr .full
          GF16.ONE [x] (by simp), st_id_eq]; simp only [List.length_cons]; sym_steps to 0x88; sym_branch hgt2
        · have hnot_lt : ¬(2#64 < bv64 (csMore.length + 1)) := (by rw [bv64_lt (by decide) (by omega)]; omega); sym_steps to 0x1a8; simp only [hnot_lt, decide_false,
            Bool.false_eq_true, ↓reduceIte]; sym_branch hcbz0; · exact absurd ((bv64_eq0 (by omega)).mp hcbz0) (by omega)
          · cases init
            · rcases hinit rfl with ⟨hcpu, honce_cap, rfl⟩; dsimp only [ctx', fl0, st0] at hcode ⊢; sym_steps to 0x230; rw [res_atom8]; sym_steps to 0x24c; rw [← st_id_eq, hsp32, ← u64_pair (spF
                + 32#64), hsp40]; have honce := spqr_once_call_unpacked_sym_ok (spF + 40#64) (spF + 32#64) lA dL lF 0x2319fb#64 hS hI hI hcpu; sym_call honce; have hsimd1 :=
                simd_call hs74 ‹CalleeSavedPreserved _ _›; rw [spqrCpuStorageReadyAt_hw]; sep_rw [unpack_ready pl]; dsimp only [stLayout, stAddr]; rw [st_id_eq]; sym_steps to
                0x1f4; apply rec_sp0 (a := 0#64) (b := spF + 32#64)
                (bs := leBytes32 (BitVec.zeroExtend 32 GF16.ONE.value) ++
                  leBytes32 (BitVec.zeroExtend 32 c0.value)) rfl
              · exact h1f4 _ ⟨⟨simd_congr hsimd1, rfl, rfl, rfl, rfl, rfl⟩, rfl, orr_wzr0, rfl, rfl⟩ (trunc_zext16 c0.value) (trunc_zext16 GF16.ONE.value)
              · rw [← st_id_eq]; simp only [List.length_cons]; dsimp only [ctx', stLayout, stAddr, gf16Slice, ptsToU8, ptsToU16, ptsToU32, ptsToU64]; sep_perm
            · dsimp only [fl0, st0]; sym_steps to 0x1f4; apply apply_at_pc
              · exact h1f4 _ ⟨⟨simd_congr hs74, rfl, rfl, rfl, rfl, rfl⟩, rfl, orr_wzr0, rfl, rfl⟩ (trunc_zext16 c0.value) (trunc_zext16 GF16.ONE.value)
              · rw [← st_id_eq]; simp only [List.length_cons]; dsimp only [stackSlots, stLayout, stAddr, gf16Slice, ptsToU8, ptsToU16, ptsToU32, ptsToU64]; sep_perm
        · exact False.elim (Bool.noConfusion (hgt2.symm.trans (decide_eq_true ((bv64_lt (by omega) (by decide)).mpr (by omega)))))
      intro rb1f4 hd hc0 hx0; have hval : polyComputeAtVal p x = ((csMore.zip [x]).foldl (fun out (a, b) => GF16.add out (GF16.mul a b)) (GF16.add GF16.ZERO (GF16.mul c0
        GF16.ONE))) := (by unfold polyComputeAtVal; simp +zeta only [hcs, show (c0 :: csMore).length ≤ 2 by simp only [List.length_cons]; omega, ↓reduceIte]; rfl); refine
        apply_at_pc (dot_loop_from_1f4 hpl hctx' hpmull' rb0 spF dq sC postG hspF hal4 csMore.length csMore rfl c0 GF16.ONE [x] (cP + 2#64) (xsPtr + 2#64) GF16.ZERO (stackSlots spF (bv64
        (xsCap (c0 :: csMore).length)) xsPtr 2#64 ∗ ptsToU16 cP dq c0.value ∗ ptsToU16 xsPtr .full 1#16 ∗ ptsToUninit (xsPtr + 4#64) (2 * (xsCap (c0 :: csMore).length - 2)) ∗
        stRest pl ∗ fR) rb1f4 (by simp; omega) (by omega) (by simp) hd hc0 hx0 ?_) (by dsimp only [stackSlots, stLayout, stRest]; sep_perm); intro rb268 hs268 hr20' hrsp'; rw [←
        hval] at hr20'; refine apply_at_pc (hpost_r rb268 [GF16.ONE, x] 2#64 hs268 hr20' hrsp' (by rcases csMore with _ | ⟨_, _⟩ <;> simp [hcs, xsCap])) ?_
      sep_rw [Gf16Aux.ctx_dup_pmull hpmull']; sep_rw [pack_ready pl hal hbS]; dsimp only [stackSlots, gf16Slice]; simp only [hcs]; rw [ptsTo_gf16_cons cP dq c0 csMore (by simp only [List.length_cons]; omega),
        ptsTo_gf16_cons xsPtr .full GF16.ONE [x] (by simp), show GF16.ONE.value = 1#16 from rfl, show [GF16.ONE, x].length = 2 from rfl, show bv64 (2 * 2) = 4#64 from rfl];
        sep_perm
    · rcases csMore with _ | ⟨c1, _ | ⟨c2, csTail⟩⟩
      · simp at hsm
      · simp at hsm
      · let len := (c0 :: c1 :: c2 :: csTail).length; have hlen_def : len = csTail.length + 3 := rfl; have hcap_eq : xsCap (c0 :: c1 :: c2 :: csTail).length = len :=
          (by unfold xsCap; split <;> omega); simp only [hcs] at hrm; change 2 * len ≤ MAX_MALLOC_REQ at hrm; suffices h110 : ∀ rb110 : MachineRegs, ConstRegs pl spF rb0 rb110 →
          rb110.x0.truncate 16 = x.value → rb110.x1.truncate 16 = x.value → rb110.x19 = cP → rb110.x20 = bv64
          len → rb110.x28 = 2#64 → Reaches onExit (evalAddr pl + 0x110#64) (ctx' ∗ regsOwn rb110 ∗ StackBelow spF sC ∗ stackSlots spF (bv64 len) xsPtr 2#64 ∗ gf16Slice xsPtr .full
          [GF16.ONE, x] ∗ ptsToUninit (xsPtr + 4#64) (2 * (csTail.length + 1)) ∗ gf16Slice cP dq (c0 :: c1 :: c2 :: csTail) ∗ stLayout pl 1#8 0#32 ∗ fR) postG by
          rw [hcap_eq]; change Reaches _ _ (ctx' ∗ regsOwn { rb74 with
              x1 := 2#64, x19 := cP, x20 := bv64 len,
              x23 := stAddr pl + 16#64, x27 := xsPtr, x29 := spF + 48#64, sp := spF } ∗ _) _
          dsimp only [evalAddr, stAddr, stackSlots, stLayout]; sym_steps to 0x88; sym_branch hblo
          · exact absurd ((bv64_lt (by omega) (by decide)).mp (of_decide_eq_true hblo)) (by omega)
          · rw [← ptsTo_xs0 xsPtr x, st_id_eq]; dsimp only [gf16Slice]; cases init
            · rcases hinit rfl with ⟨hcpu, honce_cap, rfl⟩; dsimp only [ctx', fl0, st0] at hcode ⊢; sym_steps to 0x160; rw [res_atom8]; sym_steps to 0x184; rw [← st_id_eq, hsp32, ← u64_pair (spF
                + 32#64), hsp40]; have honce := spqr_once_call_unpacked_sym_ok (spF + 40#64) (spF + 32#64) lA dL lF 0x2319fb#64 hS hI hI hcpu; sym_call honce; have hsimd1 :=
                simd_call hs74 ‹CalleeSavedPreserved _ _›; rw [spqrCpuStorageReadyAt_hw]; sep_rw [unpack_ready pl]; dsimp only [stLayout, stAddr]; rw [st_id_eq]; sym_steps to
                0x110; rw [show len - 2 = csTail.length + 1 by simp [len]]; apply rec_once (a := 0#64) (b := spF + 32#64)
              · exact h110 _ ⟨simd_congr hsimd1, rfl, rfl, rfl, rfl, rfl⟩ (orr2_zext16 x.value) (orr2_zext16 x.value) rfl rfl rfl
              · rw [← st_id_eq, ← ptsTo_xs0 xsPtr x]; dsimp only [ctx', stLayout, stAddr, gf16Slice, ptsToU8, ptsToU16, ptsToU32, ptsToU64]; sep_perm
            · dsimp only [fl0, st0]; sym_steps to 0x110; rw [show len - 2 = csTail.length + 1 by simp [len]]; apply apply_at_pc
              · exact h110 _ ⟨simd_congr hs74, rfl, rfl, rfl, rfl, rfl⟩ (trunc_zext16 x.value) (trunc_zext16 x.value) rfl rfl rfl
              · rw [← st_id_eq, ← ptsTo_xs0 xsPtr x]; dsimp only [stackSlots, stLayout, stAddr, gf16Slice, ptsToU8, ptsToU16, ptsToU32, ptsToU64]; sep_perm
        intro rb110 hc ha hb hx19 hx20 hx28; refine apply_at_pc (powers_loop_from_110 hpl hctx' hpmull' rb0 spF xsPtr cP sC len (ptsToUninit spF 8 ∗ ptsToUninit (spF + 32#64) 16 ∗
          gf16Slice cP dq (c0 :: c1 :: c2 :: csTail) ∗ stRest pl ∗ fR) postG hspF hal4 hrm csTail.length 2 [GF16.ONE, x] x x rb110 (Nat.le_refl 2) rfl (by simp [len]; omega) hc
          ha hb hx19 hx20 hx28 ?_) (by dsimp only [stackSlots, vecHdr, stLayout, stRest]; sep_perm); rintro rb1a0 ⟨hsA, hx23_a, hx24_a, hx25_a, hx29_a, hsp_a⟩ hx1_a hx19_a hx20_a
          hx27_a
        have hrb1a0 : rb1a0 = { rb1a0 with
            x1 := bv64 len, x19 := cP, x20 := bv64 len, x23 := stAddr pl + 16#64,
            x24 := pl.atomAddr reduceBytesAtom.id, x25 := pageOf (stAddr pl), x27 := xsPtr,
            x29 := spF + 48#64, sp := spF } := by
          cases rb1a0; dsimp only at hx1_a hx19_a hx20_a hx23_a hx24_a hx25_a hx27_a hx29_a hsp_a; subst hx1_a hx19_a hx20_a hx23_a hx24_a hx25_a hx27_a hx29_a hsp_a; rfl
        let xsEnd := computeAtPowersPure 2 (csTail.length + 1) [GF16.ONE, x]; have hxs_eq : computeAtPowersPure 3 csTail.length ([GF16.ONE, x] ++ [GF16.mul x x]) = xsEnd := rfl;
          have hxl : xsEnd.length = len := (by simp [xsEnd, computeAtPowersPure_length, len]; omega); rw [hxs_eq, hrb1a0]; dsimp only [evalAddr, stAddr, vecHdr, gf16Slice];
          sym_steps to 0x1a8; rw [ite_self]; sym_branch hcl0
        · exact absurd ((bv64_eq0 (by omega : len < 2 ^ 64)).mp hcl0) (by omega)
        · rcases hxs_sp : xsEnd with _ | ⟨x0_hd, xsTail⟩; · simp [hxs_sp] at hxl
          · have hxt_len : xsTail.length = csTail.length + 2 := (by have := congrArg List.length hxs_sp; rw [hxl, List.length_cons] at this; simp [len] at this; omega);
              rw [ptsTo_gf16_cons cP dq c0 (c1 :: c2 :: csTail) (by simp only [List.length_cons]; omega), ptsTo_gf16_cons xsPtr .full x0_hd xsTail
              (by simp only [List.length_cons, hxt_len]; omega), st_id_eq]; sym_steps to 0x1f4
            have hval_ge3 : polyComputeAtVal p x =
                (((c1 :: c2 :: csTail).zip xsTail).foldl (fun out (a, b) => GF16.add out (GF16.mul a b))
                  (GF16.add GF16.ZERO (GF16.mul c0 x0_hd))) := by
              unfold polyComputeAtVal; simp only [hcs, show ¬((c0 :: c1 :: c2 :: csTail).length ≤ 2) by simp, ↓reduceIte]; change List.foldl _ GF16.ZERO ((c0 :: c1 :: c2 ::
                csTail).zip xsEnd) = _; rw [hxs_sp]; rfl
            refine apply_at_pc (dot_loop_from_1f4 hpl hctx' hpmull' rb0 spF dq sC postG hspF hal4 (c1 :: c2 :: csTail).length (c1 :: c2 :: csTail) rfl c0 x0_hd xsTail (cP + 2#64) (xsPtr +
              2#64) GF16.ZERO (stackSlots spF (bv64 len) xsPtr (bv64 len) ∗ ptsToU16 cP dq c0.value ∗ ptsToU16 xsPtr .full x0_hd.value ∗ ptsToUninit (xsPtr + bv64 (2 * len)) 0 ∗
              stRest pl ∗ fR) _ (by simp [hxt_len]) (by simp only [List.length_cons]; omega) (by rw [hxt_len]; omega) ⟨⟨simd_congr hsA, rfl, rfl, rfl, rfl, rfl⟩, rfl, orr_wzr0,
              rfl, rfl⟩ (trunc_zext16 c0.value) (trunc_zext16 x0_hd.value) ?_)
              (by dsimp only [stAddr, stackSlots, stRest, gf16Slice, ptsToU8, ptsToU16, ptsToU32, ptsToU64]; rw [← st_id_eq]; sep_perm); intro rb268 hs268 hr20' hrsp'; rw [←
              hval_ge3] at hr20'; refine apply_at_pc (hpost_r rb268 xsEnd (bv64 len) hs268 hr20' hrsp' (by rw [hcs, hcap_eq, hxl])) ?_
            sep_rw [Gf16Aux.ctx_dup_pmull hpmull']; sep_rw [pack_ready pl hal hbS]; dsimp only [stackSlots, gf16Slice]; simp only [hcs]; rw [hcap_eq, hxl, Nat.sub_self, Nat.mul_zero, hxs_sp, ptsTo_gf16_cons cP dq c0
              (c1 :: c2 :: csTail) (by simp only [List.length_cons]; omega), ptsTo_gf16_cons xsPtr .full x0_hd xsTail (by simp only [List.length_cons, hxt_len]; omega)]; sep_perm
end Proofs
/-- Allocator-parametric fast-path `AbiCallOk` proof for `Poly::compute_at` on `SpqrCpuStorageHwReady pl`. -/
theorem poly_compute_at_ready_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (cP : BitVec 64) (dq : Dfrac) (p : Poly) (x : GF16) (pA sA : Nat)
    (hpl : SpqrPolyEvalPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
      (polyComputeAtReadyUnifiedSpec pl A.Heap A.maxReq A.allocPhys A.allocSlots A.reallocPhys
        A.reallocSlots A.freeRefund cP dq p x pA sA A.allocStackNeed A.freeStackNeed A.reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [polyComputeAtReadyUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, _, h8_max, hrm_a, hphys, hslots⟩ => ?_
  have hrm : 2 * p.coefficients.length ≤ MAX_MALLOC_REQ := Nat.le_trans hrm_a A.maxReq_le
  let sC := 112 + A.allocStackNeed + A.reallocStackNeed + A.freeStackNeed
  rw [show 256 + A.allocStackNeed + A.reallocStackNeed + A.freeStackNeed = 144 + sC by omega]
  exact poly_compute_at_core A hshim cP dq p x pA sA sC (SpqrCpuStorageHwReady pl) (SpqrCpuStorageHwReady pl)
    _ _ hpl hctx (by omega) (by omega) (by omega) rb hsp hx0 hx1 hx2 h8_max hrm_a hphys hslots Entails.rfl Entails.rfl
    fun spF xsPtr fR postG rb74 hsp_f hs74 hr1 hr19 hr20 hr23 hr27 hr29 hrsp hpost => middle_once true dq p x cP spF xsPtr
    0#64 .discarded 0#8 0 sC emp fR fR rb rb74 postG hpl hctx (fun h => Bool.noConfusion h) hsp_f hs74 hrm hr1 hr19 hr20 hr23 hr27 hr29 hrsp fun rb268 xsEnd lenW hs268 hr20'
    hrsp' hle => apply_at_pc (hpost rb268 xsEnd lenW hs268 hr20' hrsp' hle) (by dsimp only [SpqrOnceStorageAt]; rw [ite_self]; exact Entails.rfl)
/-- Allocator-parametric unified `AbiCallOk` proof for `Poly::compute_at` on `SpqrOnceStorageInv pl`. -/
theorem poly_compute_at_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (cP : BitVec 64) (dq : Dfrac) (p : Poly) (x : GF16) (pA sA : Nat)
    (lA : BitVec 64) (dL : Dfrac) (lF : BitVec 8) (hS : Nat) (hI : SepProp)
    (hpl : SpqrPolyEvalPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lA dL lF 0x2319fb#64 hS hI hI) :
    AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
      (polyComputeAtOnceInvUnifiedSpec pl A.Heap A.maxReq A.allocPhys A.allocSlots A.reallocPhys
        A.reallocSlots A.freeRefund cP dq p x pA sA A.allocStackNeed A.freeStackNeed A.reallocStackNeed
        lA dL lF hS hI) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [polyComputeAtOnceInvUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, _, h8_max, hrm_a, hphys, hslots⟩ => ?_
  have hrm : 2 * p.coefficients.length ≤ MAX_MALLOC_REQ := Nat.le_trans hrm_a A.maxReq_le
  let sC := 128 + hS + A.allocStackNeed + A.reallocStackNeed + A.freeStackNeed
  rw [show 272 + hS + A.allocStackNeed + A.reallocStackNeed + A.freeStackNeed = 144 + sC by omega]
  refine poly_compute_at_core A hshim cP dq p x pA sA sC (ptsToU8 lA dL lF ∗ SpqrOnceStorageInv pl ∗ hI)
    (ptsToU8 lA dL lF ∗ polyComputeAtOncePost pl p.coefficients.length ∗ hI) _ _ hpl hctx
    (by omega) (by omega) (by omega) rb hsp hx0 hx1 hx2 h8_max hrm_a hphys hslots
    (by dsimp only [gf16Slice]; sep_perm) (by dsimp only [gf16Slice]; sep_perm) ?_
  intro spF xsPtr fR postG rb74 hsp_f hs74 hr1 hr19 hr20 hr23 hr27 hr29 hrsp hpost; dsimp only [SpqrOnceStorageInv]; refine Reaches.mono_pre (P' := (∃ₛ init : Bool,
    SpqrOnceStorageAt pl init) ∗ (ctx ∗ regsOwn rb74 ∗ StackBelow spF sC ∗ stackSlots spF (bv64 (xsCap p.coefficients.length)) xsPtr 1#64 ∗ gf16Slice xsPtr .full [GF16.ONE, x] ∗
    ptsToUninit (xsPtr + 4#64) (2 * (xsCap p.coefficients.length - 2)) ∗ gf16Slice cP dq p.coefficients ∗ ptsToU8 lA dL lF ∗ hI ∗ fR)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun init =>
    (middle_once init dq p x cP spF xsPtr lA dL lF hS sC
      hI fR (ptsToU8 lA dL lF ∗ hI ∗ fR) rb rb74 postG hpl hctx
      (fun _ => ⟨hcpu, by omega, rfl⟩) hsp_f hs74 hrm hr1 hr19 hr20 hr23 hr27 hr29 hrsp
      fun rb268 xsEnd lenW hs268 hr20' hrsp' hle =>
        apply_at_pc (hpost rb268 xsEnd lenW hs268 hr20' hrsp' hle) (by
          unfold polyComputeAtOncePost; split
          · cases init; · dsimp only [SpqrOnceStorageAt]; sep_rw [spqrOnceStorageInv_of_init pl]; sep_perm
            · dsimp only [SpqrOnceStorageAt]; sep_rw [spqrOnceStorageInv_of_ready pl]; sep_perm
          · sep_perm)).mono_pre
      (by sep_perm)
/-- Fast-path `AbiCallOk` proof for `Poly::compute_at` when `STORAGE` is in `SpqrCpuStorageHwReady pl`. -/
theorem poly_compute_at_ready_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (cP : BitVec 64) (dq
    : Dfrac) (p : Poly) (x : GF16) (pA sA aS dS rS : Nat) (hpl : SpqrPolyEvalPlacement pl) (hctx : ctx ⊢ SpqrPolyEvalCodeCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aS dS
    rS) : AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx (polyComputeAtReadySpec m cP dq p x pA sA aS dS rS) := by
  let A := hdeps.toAllocIface
  refine AbiCallOk.conseq
    (spec := polyComputeAtReadyUnifiedSpec pl A.Heap A.maxReq A.allocPhys A.allocSlots A.reallocPhys
      A.reallocSlots A.freeRefund cP dq p x pA sA A.allocStackNeed A.freeStackNeed A.reallocStackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (poly_compute_at_ready_unified_atom_ok A hdeps.shim_ok cP dq p x pA sA hpl hctx)
  · dsimp only [polyComputeAtReadySpec, polyComputeAtReadyUnifiedSpec, A,
      SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
    rw [polyComputeAtPhysNeedGen_malloc, polyComputeAtSlotsCostGen_malloc]
    exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, by decide, h5, h6, h7⟩ Entails.rfl
  · dsimp only [polyComputeAtReadySpec, polyComputeAtReadyUnifiedSpec, A,
      SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
    rw [polyComputeAtPhysCostGen_malloc, polyComputeAtSlotsCostGen_malloc]; exact Entails.rfl
/-- Unified `AbiCallOk` proof for `Poly::compute_at` on `SpqrOnceStorageInv pl` (`AT_HWCAP = 0x2319fb#64`). -/
theorem poly_compute_at_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (cP : BitVec 64) (dq :
    Dfrac) (p : Poly) (x : GF16) (pA sA aS dS rS : Nat) (lA : BitVec 64) (dL : Dfrac) (lF : BitVec 8) (hS : Nat) (hI : SepProp) (hpl : SpqrPolyEvalPlacement pl) (hctx : ctx ⊢
    SpqrPolyEvalCodeCtx pl) (hdeps : SpqrPolyExtDeps onExit pl ctx m aS dS rS) (hcpu : SpqrCpuInitDeps onExit pl ctx lA dL lF 0x2319fb#64 hS hI hI) : AbiCallOk onExit (pl.atomAddr
    polyComputeAtAtom.id) ctx (polyComputeAtOnceInvSpec m cP dq p x pA sA aS dS rS lA dL lF hS hI) := by
  let A := hdeps.toAllocIface
  refine AbiCallOk.conseq
    (spec := polyComputeAtOnceInvUnifiedSpec pl A.Heap A.maxReq A.allocPhys A.allocSlots A.reallocPhys
      A.reallocSlots A.freeRefund cP dq p x pA sA A.allocStackNeed A.freeStackNeed A.reallocStackNeed
      lA dL lF hS hI)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (poly_compute_at_unified_atom_ok A hdeps.shim_ok cP dq p x pA sA lA dL lF hS hI hpl hctx hcpu)
  · dsimp only [polyComputeAtOnceInvSpec, polyComputeAtOnceInvUnifiedSpec, A,
      SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
    rw [polyComputeAtPhysNeedGen_malloc, polyComputeAtSlotsCostGen_malloc]
    exact AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, by decide, h5, h6, h7⟩ Entails.rfl
  · dsimp only [polyComputeAtOnceInvSpec, polyComputeAtOnceInvUnifiedSpec, A,
      SpqrPolyExtDeps.toAllocIface, AllocIface.ofMallocng]
    rw [polyComputeAtPhysCostGen_malloc, polyComputeAtSlotsCostGen_malloc]; exact Entails.rfl

end LibsignalBinary.Proofs.Spqr.PolyEval
