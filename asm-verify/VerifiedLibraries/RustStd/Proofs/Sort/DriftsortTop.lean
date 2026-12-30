/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortMainAtoms
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortMainPow2
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortMainNonPow2
public import VerifiedLibraries.RustStd.Proofs.Sort.Median3U8
public import VerifiedLibraries.RustStd.Proofs.Sort.Median3U32
public import VerifiedLibraries.RustStd.Proofs.Sort.Median3U64
public import VerifiedLibraries.RustStd.Proofs.Sort.Sort8StableU8
public import VerifiedLibraries.RustStd.Proofs.Sort.Sort8StableU32
public import VerifiedLibraries.RustStd.Proofs.Sort.Sort8StableU64
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU8
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU32
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU64
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU8
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU32
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU64
public import VerifiedLibraries.RustStd.Proofs.Sort.SqrtApprox

/-!
# Turnkey Bundled ProofLib V5 Templates for Rust 1.98.1 `core::slice::sort::stable` (Driftsort)

Bundles the ProofLib V5 machine-code templates for Rust 1.98.1 `core::slice::sort::stable`
(`driftsort_main`, `drift::sort`, `stable::quicksort`, `sort8_stable`, and `median3_rec`) across
ascending scalar element widths (`u64`/`usize`, `u32`/`char`, `u8`) into single-call `FnSpecAt`
and `AbiCallOk` theorems, while also re-exporting all 13 type- and comparator-agnostic
`driftsort_main` wrapper templates (`DriftsortMainPow2`, `DriftsortMainNonPow2`).

The mutual recursion between `drift::sort` and `stable::quicksort` is resolved acyclically via:

1. `sort8_stable` (zero internal callees),
2. `median3_rec` (zero internal callees, reusing `Median3U64`/`Median3U32` and `Median3U8`),
3. small-slice `quicksort` (`len ≤ 32`, calling only `sort8_stable`),
4. eager `drift::sort` (`eager = true`, calling only small-slice `quicksort`, `sqrt_approx`, `memcpy`),
5. full `quicksort` (calling `sort8_stable`, `median3_rec`, eager `drift::sort`, `memcpy`),
6. lazy `drift::sort` (`eager = false`, calling small-slice & full `quicksort`, `sqrt_approx`, `memcpy`),
7. `driftsort_main` (stack+heap via `DriftsortAllocOps`, or stack-only for `len ≤ 4096 / elemSize`).

On AArch64 (`usize = u64`, `char` compares as unsigned `u32`), `rustc 1.98.1` emits byte-identical
code for `u64`/`usize` and `u32`/`char`, so the `*_usize_*` and `*_char_*` theorems alias the
`*_u64_*` and `*_u32_*` theorems directly.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort

/-! ## 0. Shared Scalar Atom Bundle & Private Lifting Helpers -/

/-- Concrete atoms and relocation targets for the 4 scalar helper functions of
    `core::slice::sort::stable` (`drift::sort`, `quicksort`, `sort8_stable`, `median3_rec`). -/
public structure DriftsortScalarBundle where
  driftSortAtom : CodeAtom
  driftSortTargets : DriftSortTargets
  quicksortAtom : CodeAtom
  quicksortTargets : DriftQuicksortTargets
  sort8Atom : CodeAtom
  sort8Targets : Sort8StableTargets
  median3Atom : CodeAtom

/-- Combined `by decide` matcher for all 4 scalar `u64` / `usize` driftsort helper atoms. -/
@[expose] public def DriftsortScalarBundle.matchesU64 (bundle : DriftsortScalarBundle) : Bool :=
  isDriftSortU64Atom bundle.driftSortAtom bundle.driftSortTargets &&
  isDriftQuicksortU64Atom bundle.quicksortAtom bundle.quicksortTargets &&
  isSort8StableU64Atom bundle.sort8Atom bundle.sort8Targets &&
  isMedian3RecU64Atom bundle.median3Atom

/-- Combined `by decide` matcher for all 4 scalar `u32` / `char` driftsort helper atoms. -/
@[expose] public def DriftsortScalarBundle.matchesU32 (bundle : DriftsortScalarBundle) : Bool :=
  isDriftSortU32Atom bundle.driftSortAtom bundle.driftSortTargets &&
  isDriftQuicksortU32Atom bundle.quicksortAtom bundle.quicksortTargets &&
  isSort8StableU32Atom bundle.sort8Atom bundle.sort8Targets &&
  isMedian3RecU32Atom bundle.median3Atom

/-- Combined `by decide` matcher for all 4 scalar `u8` driftsort helper atoms. -/
@[expose] public def DriftsortScalarBundle.matchesU8 (bundle : DriftsortScalarBundle) : Bool :=
  isDriftSortU8Atom bundle.driftSortAtom bundle.driftSortTargets &&
  isDriftQuicksortU8Atom bundle.quicksortAtom bundle.quicksortTargets &&
  isSort8StableU8Atom bundle.sort8Atom bundle.sort8Targets &&
  isMedian3RecU8Atom bundle.median3Atom

/-- Persistent loading, veneer, and internal target-wiring hypotheses for a
    `DriftsortScalarBundle` (shared across `u64`/`usize`, `u32`/`char`, and `u8`). -/
public structure DriftsortScalarLoaded (bundle : DriftsortScalarBundle) (pl : LinkPlacement)
    (ctx : SepProp) : Prop where
  driftSortCode : ctx ⊢ CodeAtomLoaded bundle.driftSortAtom pl
  driftSortVen : ctx ⊢ AtomVeneersLoaded bundle.driftSortAtom pl
  quicksortCode : ctx ⊢ CodeAtomLoaded bundle.quicksortAtom pl
  quicksortVen : ctx ⊢ AtomVeneersLoaded bundle.quicksortAtom pl
  sort8Code : ctx ⊢ CodeAtomLoaded bundle.sort8Atom pl
  sort8Ven : ctx ⊢ AtomVeneersLoaded bundle.sort8Atom pl
  median3Code : ctx ⊢ CodeAtomLoaded bundle.median3Atom pl
  quicksortSelf :
    pl.targetBase bundle.quicksortTargets.quicksortTarget = pl.atomAddr bundle.quicksortAtom.id
  quicksortSort8 :
    pl.targetBase bundle.quicksortTargets.sort8Target = pl.atomAddr bundle.sort8Atom.id
  quicksortMed3 :
    pl.targetBase bundle.quicksortTargets.median3Target = pl.atomAddr bundle.median3Atom.id
  quicksortDriftSort :
    pl.targetBase bundle.quicksortTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id
  driftSortQuicksort :
    pl.targetBase bundle.driftSortTargets.quicksortTarget = pl.atomAddr bundle.quicksortAtom.id
  memcpyTargetsEq :
    pl.targetBase bundle.quicksortTargets.memcpyTarget =
      pl.targetBase bundle.driftSortTargets.memcpyTarget := by rfl

private theorem atomVeneersLoaded_of_relocs_nil {ctx : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} (hNil : atom.relocs = []) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (Entails.trans (pure_intro trivial) (Entails.of_eq pure_true))
    (atomVeneersLoaded_of_noRelocs hNil)

private theorem isZeroRelocSortAtom_relocs_nil {canon atom : CodeAtom}
    (h : isZeroRelocSortAtom canon atom = true) : atom.relocs = [] := by
  unfold isZeroRelocSortAtom at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact h.1.2

private theorem driftsortMainSpec_to_scalar
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64} {ops : DriftsortAllocOps B onExit pl}
    {elemSize elemAlign lenNat driftStackNeed : Nat} {b : B}
    {P Q : BitVec 64 → SepProp}
    (hElemLo : 0 < elemSize) (hElemHi : elemSize ≤ 80)
    (hMain : ∀ (ptr cmpPtr : BitVec 64),
      lenNat < 2 ^ 30 →
      ctx ⊢ FnSpecAt onExit entry
        (driftsortMainSpec ops elemSize elemAlign b ptr (BitVec.ofNat 64 lenNat) cmpPtr
          (P ptr) (Q ptr) driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (.fn3_void
        (stackNeed := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
        (pre := fun ptr len _ =>
          ⌜len = BitVec.ofNat 64 lenNat ∧ lenNat < 2 ^ 30 ∧ ops.CanSort b elemSize elemAlign lenNat⌝ ∗
          P ptr ∗ ops.Pool b)
        (post := fun ptr _ _ =>
          Q ptr ∗ ops.Pool (ops.afterSort b elemSize lenNat))) := by
  refine fnSpecAt_of_abiCallOk ?_
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  simp only [CallSpec.toAbiSpec, CallSpec.fn3_void, CallSig.readArgs, CallSpec.a64, AbiVal.as64]
  have hPush :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x1 = BitVec.ofNat 64 lenNat ∧ lenNat < 2 ^ 30 ∧ ops.CanSort b elemSize elemAlign lenNat⌝ ∗
          P rb.x0 ∗ ops.Pool b)) ⊢
      ⌜rb.x1 = BitVec.ofNat 64 lenNat ∧ lenNat < 2 ^ 30 ∧ ops.CanSort b elemSize elemAlign lenNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (P rb.x0 ∗ ops.Pool b)) := by
    have h1 : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x1 = BitVec.ofNat 64 lenNat ∧ lenNat < 2 ^ 30 ∧ ops.CanSort b elemSize elemAlign lenNat⌝ ∗
          P rb.x0 ∗ ops.Pool b)) =
        (⌜rb.x1 = BitVec.ofNat 64 lenNat ∧ lenNat < 2 ^ 30 ∧ ops.CanSort b elemSize elemAlign lenNat⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (P rb.x0 ∗ ops.Pool b))) := by sep_perm
    rw [h1]; exact Entails.rfl
  refine Reaches.conseq hPush (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun ⟨hx1, hLen, hCan⟩ => ?_
  have hLenToNat : (BitVec.ofNat 64 lenNat).toNat = lenNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMulBound : elemSize * lenNat < 2 ^ 62 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right lenNat hElemHi) (by omega)
  have hAbi := abiCallOk_of_fnSpecAt (hMain rb.x0 rb.x2 hLen)
  rw [AbiCallOk.def_iff] at hAbi
  have hRun := hAbi rb cap hsp hcap
  simp only [driftsortMainSpec, CallSpec.toAbiSpec, CallSpec.fn3_void, CallSig.readArgs,
    CallSpec.a64, AbiVal.as64, hLenToNat] at hRun
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) hRun
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_intro_left ⟨rfl, hx1, rfl, hElemLo, hElemHi, hMulBound, hCan⟩ Entails.rfl

private theorem driftsortMainStackOnlySpec_to_scalar
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {entry : BitVec 64} {elemSize lenNat driftStackNeed : Nat}
    {P Q : BitVec 64 → SepProp}
    (hElemLo : 0 < elemSize) (hElemHi : elemSize ≤ 80)
    (hMain : ∀ (ptr cmpPtr : BitVec 64),
      lenNat ≤ driftsortStackCap elemSize →
      ctx ⊢ FnSpecAt onExit entry
        (driftsortMainStackOnlySpec elemSize ptr (BitVec.ofNat 64 lenNat) cmpPtr
          (P ptr) (Q ptr) driftStackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (.fn3_void (stackNeed := driftsortMainStackOnlyNeed driftStackNeed)
        (pre := fun ptr len _ =>
          ⌜len = BitVec.ofNat 64 lenNat ∧ lenNat ≤ driftsortStackCap elemSize⌝ ∗ P ptr)
        (post := fun ptr _ _ => Q ptr)) := by
  refine fnSpecAt_of_abiCallOk ?_
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  simp only [CallSpec.toAbiSpec, CallSpec.fn3_void, CallSig.readArgs, CallSpec.a64, AbiVal.as64]
  have hPush :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x1 = BitVec.ofNat 64 lenNat ∧ lenNat ≤ driftsortStackCap elemSize⌝ ∗ P rb.x0)) ⊢
      ⌜rb.x1 = BitVec.ofNat 64 lenNat ∧ lenNat ≤ driftsortStackCap elemSize⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P rb.x0) := by
    have h1 : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x1 = BitVec.ofNat 64 lenNat ∧ lenNat ≤ driftsortStackCap elemSize⌝ ∗ P rb.x0)) =
        (⌜rb.x1 = BitVec.ofNat 64 lenNat ∧ lenNat ≤ driftsortStackCap elemSize⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P rb.x0)) := by sep_perm
    rw [h1]; exact Entails.rfl
  refine Reaches.conseq hPush (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun ⟨hx1, hCap⟩ => ?_
  have hStackCapLe : driftsortStackCap elemSize ≤ 4096 := by
    unfold driftsortStackCap; exact Nat.div_le_self 4096 elemSize
  have hLenToNat : (BitVec.ofNat 64 lenNat).toNat = lenNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAbi := abiCallOk_of_fnSpecAt (hMain rb.x0 rb.x2 hCap)
  rw [AbiCallOk.def_iff] at hAbi
  have hRun := hAbi rb cap hsp hcap
  simp only [driftsortMainStackOnlySpec, CallSpec.toAbiSpec, CallSpec.fn3_void, CallSig.readArgs,
    CallSpec.a64, AbiVal.as64, hLenToNat] at hRun
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) hRun
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine pure_sepConj_intro_left ⟨rfl, hx1, rfl, hElemLo, hElemHi, hCap⟩ Entails.rfl

private theorem sepExists_pull_pool {α : Type} (P : α → SepProp) (Pool : SepProp) :
    ((∃ₛ x : α, P x) ∗ Pool) ⊢ ∃ₛ x : α, (P x ∗ Pool) := by
  rw [sepExists_sepConj_left]
  exact Entails.rfl

/-! ## 1. Bundled `u64` / `usize` Templates -/

private theorem driftSortU64_eager_bundled
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle) (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (xs : List (BitVec 64)) (scLen : Nat) (mcs : Nat) (stackNeed : Nat)
    (hStack : driftSortEagerU64StackNeed mcs ≤ stackNeed)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.driftSortAtom.id)
      (driftSortU64Spec xs scLen true stackNeed) := by
  simp only [DriftsortScalarBundle.matchesU64, Bool.and_eq_true] at hMatch
  obtain ⟨⟨⟨hSortMatch, hQsortMatch⟩, hSort8Match⟩, _⟩ := hMatch
  refine ruststd_drift_sort_u64_eager_fnSpecAt bundle.driftSortAtom bundle.driftSortTargets
    xs scLen mcs stackNeed hStack hSortMatch hLoad.driftSortCode hLoad.driftSortVen hSqrt
    (fun ys sc _ => ?_) hMemcpy
  rw [hLoad.driftSortQuicksort]
  refine ruststd_drift_quicksort_u64_small_fnSpecAt bundle.quicksortAtom bundle.quicksortTargets
    ys sc driftQuicksortSmallU64StackNeed (Nat.le_refl _) hQsortMatch
    hLoad.quicksortCode hLoad.quicksortVen (fun zs => ?_)
  rw [hLoad.quicksortSort8]
  exact ruststd_sort8_stable_u64_fnSpecAt bundle.sort8Atom bundle.sort8Targets .full zs
    hSort8Match hLoad.sort8Code hLoad.sort8Ven

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::quicksort::quicksort<u64/usize>`,
    discharging `sort8_stable`, `median3_rec`, and eager `drift::sort` internally. -/
public theorem ruststd_drift_quicksort_u64_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (scLen : Nat) (anc : AncPivot 64) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU64StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU64StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.quicksortAtom.id)
      (driftQuicksortU64Spec xs scLen anc limit stackNeed) := by
  have hMatch' := hMatch
  simp only [DriftsortScalarBundle.matchesU64, Bool.and_eq_true] at hMatch'
  obtain ⟨⟨⟨_, hQsortMatch⟩, hSort8Match⟩, hMed3Match⟩ := hMatch'
  have hMed3Ven : ctx ⊢ AtomVeneersLoaded bundle.median3Atom pl :=
    atomVeneersLoaded_of_relocs_nil (isZeroRelocSortAtom_relocs_nil hMed3Match)
  refine ruststd_drift_quicksort_u64_fnSpecAt bundle.quicksortAtom bundle.quicksortTargets
    xs scLen anc limit mcs stackNeed hStack hQsortMatch hLoad.quicksortSelf
    hLoad.quicksortCode hLoad.quicksortVen ?_ ?_ ?_ ?_
  · intro base ys iA iB iC n _
    rw [hLoad.quicksortMed3]
    exact ruststd_median3_rec_u64_fnSpecAt bundle.median3Atom hMed3Match .full base ys iA iB iC n
      (median3StackNeed n) (Nat.le_refl _) hLoad.median3Code hMed3Ven
  · intro ys
    rw [hLoad.quicksortSort8]
    exact ruststd_sort8_stable_u64_fnSpecAt bundle.sort8Atom bundle.sort8Targets .full ys
      hSort8Match hLoad.sort8Code hLoad.sort8Ven
  · intro dstBs srcBs
    rw [hLoad.memcpyTargetsEq]
    exact hMemcpy .full dstBs srcBs
  · intro ys _
    rw [hLoad.quicksortDriftSort]
    exact driftSortU64_eager_bundled bundle hMatch hLoad ys scLen mcs
      (driftSortEagerU64StackNeed mcs) (Nat.le_refl _) hSqrt hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::quicksort::quicksort<u64/usize>`. -/
public theorem ruststd_drift_quicksort_u64_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (scLen : Nat) (anc : AncPivot 64) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU64StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU64StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.quicksortAtom.id) ctx
      (driftQuicksortU64Spec xs scLen anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_quicksort_u64_bundled_fnSpecAt bundle xs scLen anc limit mcs stackNeed hStack
      hMatch hLoad hSqrt hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::drift::sort<u64/usize>` for any
    `eager : Bool`, discharging `quicksort`, `sort8_stable`, and `median3_rec` internally. -/
public theorem ruststd_drift_sort_u64_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU64StackNeed eager xs.length mcs)
    (hStack : driftSortU64StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.driftSortAtom.id)
      (driftSortU64Spec xs scLen eager stackNeed) := by
  cases eager with
  | true =>
    simp only [driftSortU64StackNeed, ite_true] at hStack
    exact driftSortU64_eager_bundled bundle hMatch hLoad xs scLen mcs stackNeed hStack hSqrt hMemcpy
  | false =>
    have hMatch' := hMatch
    simp only [DriftsortScalarBundle.matchesU64, Bool.and_eq_true] at hMatch'
    obtain ⟨⟨⟨hSortMatch, _⟩, _⟩, _⟩ := hMatch'
    refine ruststd_drift_sort_u64_lazy_fnSpecAt bundle.driftSortAtom bundle.driftSortTargets
      xs scLen mcs stackNeed hStack hSortMatch hLoad.driftSortCode hLoad.driftSortVen
      hSqrt (fun ys sc limit _ _ => ?_) hMemcpy
    rw [hLoad.driftSortQuicksort]
    exact ruststd_drift_quicksort_u64_bundled_fnSpecAt bundle ys sc none limit mcs
      (driftQuicksortU64StackNeed limit ys.length mcs) (Nat.le_refl _) hMatch hLoad hSqrt hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::drift::sort<u64/usize>`. -/
public theorem ruststd_drift_sort_u64_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU64StackNeed eager xs.length mcs)
    (hStack : driftSortU64StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.driftSortAtom.id) ctx
      (driftSortU64Spec xs scLen eager stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_sort_u64_bundled_fnSpecAt bundle xs scLen eager mcs stackNeed hStack
      hMatch hLoad hSqrt hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::driftsort_main<u64/usize>`
    (full stack + heap scratch paths over `DriftsortAllocOps`). -/
public theorem ruststd_driftsort_u64_bundled_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain8A8Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU64 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU64Spec ops b xs driftStackNeed) := by
  have hBase := driftsortMainSpec_to_scalar
    (ops := ops) (elemSize := 8) (elemAlign := 8) (b := b) (lenNat := xs.length)
    (driftStackNeed := driftStackNeed)
    (P := fun ptr => ptsTo ptr .full (u64ListBytes xs))
    (Q := fun ptr => ∃ₛ ys : List (BitVec 64),
      ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u64ListBytes ys))
    (by omega) (by omega)
    (fun ptr cmpPtr hLen => by
      have hLenToNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ruststd_driftsort_main_8a8_fnSpecAt ops mainAtom mainTargets b ptr
        (BitVec.ofNat 64 xs.length) cmpPtr _ _ driftStackNeed hMainMatch hMainCode hMainVen hOpsCtx
        (by simpa [LinkPlacement.resolveTarget_zero] using hNoAllocTgt)
        (by simpa [LinkPlacement.resolveTarget_zero] using hAllocTgt)
        (by simpa [LinkPlacement.resolveTarget_zero] using hDeallocTgt)
        (fun scratchPtr scratchCap => ?_)
      rw [LinkPlacement.resolveTarget_zero, hMainDriftSort, hLenToNat]
      exact driftSortU64_to_abstract ptr scratchPtr scratchCap cmpPtr xs
        (decide (xs.length < 65)) driftStackNeed hLen
        (ruststd_drift_sort_u64_bundled_fnSpecAt bundle xs scratchCap.toNat
          (decide (xs.length < 65)) mcs driftStackNeed hStack hMatch hLoad hSqrt hMemcpy))
  refine Entails.trans hBase (fnSpecAt_mono (fun _ => Entails.rfl) (fun args _ => ?_) (Nat.le_refl _))
  simp only [driftsortMainU64Spec, CallSpec.fn3_void]
  refine Entails.trans (sepExists_pull_pool _ _) (sepExists_mono fun ys => ?_)
  simp only [sepConj_assoc]; exact Entails.rfl

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::driftsort_main<u64/usize>`. -/
public theorem ruststd_driftsort_u64_bundled_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain8A8Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU64 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU64Spec ops b xs driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_u64_bundled_fnSpecAt ops mainAtom mainTargets bundle b xs mcs
      driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hOpsCtx
      hNoAllocTgt hAllocTgt hDeallocTgt hMainDriftSort hLoad hSqrt hMemcpy)

/-- Turnkey bundled stack-only `FnSpecAt` for `core::slice::sort::stable::driftsort_main<u64/usize>`
    (`xs.length ≤ 512`, zero allocator ops required). -/
public theorem ruststd_driftsort_u64_stack_only_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain8A8Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU64 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU64StackOnlySpec xs driftStackNeed) := by
  exact driftsortMainStackOnlySpec_to_scalar
    (elemSize := 8) (lenNat := xs.length) (driftStackNeed := driftStackNeed)
    (P := fun ptr => ptsTo ptr .full (u64ListBytes xs))
    (Q := fun ptr => ∃ₛ ys : List (BitVec 64),
      ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u64ListBytes ys))
    (by omega) (by omega)
    (fun ptr cmpPtr hCap => by
      have hLen : xs.length < 2 ^ 30 := by unfold driftsortStackCap at hCap; omega
      have hLenToNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ruststd_driftsort_main_8a8_stack_only_fnSpecAt mainAtom mainTargets ptr
        (BitVec.ofNat 64 xs.length) cmpPtr _ _ driftStackNeed hMainMatch hMainCode hMainVen
        (fun scratchPtr scratchCap => ?_)
      rw [LinkPlacement.resolveTarget_zero, hMainDriftSort, hLenToNat]
      exact driftSortU64_to_abstract ptr scratchPtr scratchCap cmpPtr xs
        (decide (xs.length < 65)) driftStackNeed hLen
        (ruststd_drift_sort_u64_bundled_fnSpecAt bundle xs scratchCap.toNat
          (decide (xs.length < 65)) mcs driftStackNeed hStack hMatch hLoad hSqrt hMemcpy))

/-- Turnkey bundled stack-only `AbiCallOk` for `core::slice::sort::stable::driftsort_main<u64/usize>`. -/
public theorem ruststd_driftsort_u64_stack_only_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain8A8Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU64 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU64StackOnlySpec xs driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_u64_stack_only_bundled_fnSpecAt mainAtom mainTargets bundle xs mcs
      driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hMainDriftSort hLoad hSqrt hMemcpy)

/-! ### `usize` Aliases (Byte-Identical to `u64` on AArch64) -/

/-- `usize` alias of `ruststd_drift_quicksort_u64_bundled_fnSpecAt`. -/
public theorem ruststd_drift_quicksort_usize_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (scLen : Nat) (anc : AncPivot 64) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU64StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU64StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.quicksortAtom.id)
      (driftQuicksortU64Spec xs scLen anc limit stackNeed) :=
  ruststd_drift_quicksort_u64_bundled_fnSpecAt bundle xs scLen anc limit mcs stackNeed hStack
    hMatch hLoad hSqrt hMemcpy

/-- `usize` alias of `ruststd_drift_quicksort_u64_bundled_abi_ok`. -/
public theorem ruststd_drift_quicksort_usize_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (scLen : Nat) (anc : AncPivot 64) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU64StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU64StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.quicksortAtom.id) ctx
      (driftQuicksortU64Spec xs scLen anc limit stackNeed).toAbiSpec .sysv :=
  ruststd_drift_quicksort_u64_bundled_abi_ok bundle xs scLen anc limit mcs stackNeed hStack
    hMatch hLoad hSqrt hMemcpy

/-- `usize` alias of `ruststd_drift_sort_u64_bundled_fnSpecAt`. -/
public theorem ruststd_drift_sort_usize_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU64StackNeed eager xs.length mcs)
    (hStack : driftSortU64StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.driftSortAtom.id)
      (driftSortU64Spec xs scLen eager stackNeed) :=
  ruststd_drift_sort_u64_bundled_fnSpecAt bundle xs scLen eager mcs stackNeed hStack
    hMatch hLoad hSqrt hMemcpy

/-- `usize` alias of `ruststd_drift_sort_u64_bundled_abi_ok`. -/
public theorem ruststd_drift_sort_usize_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU64StackNeed eager xs.length mcs)
    (hStack : driftSortU64StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU64 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.driftSortAtom.id) ctx
      (driftSortU64Spec xs scLen eager stackNeed).toAbiSpec .sysv :=
  ruststd_drift_sort_u64_bundled_abi_ok bundle xs scLen eager mcs stackNeed hStack
    hMatch hLoad hSqrt hMemcpy

/-- `usize` alias of `ruststd_driftsort_u64_bundled_fnSpecAt`. -/
public theorem ruststd_driftsort_usize_bundled_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain8A8Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU64 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU64Spec ops b xs driftStackNeed) :=
  ruststd_driftsort_u64_bundled_fnSpecAt ops mainAtom mainTargets bundle b xs mcs
    driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hOpsCtx
    hNoAllocTgt hAllocTgt hDeallocTgt hMainDriftSort hLoad hSqrt hMemcpy

/-- `usize` alias of `ruststd_driftsort_u64_bundled_abi_ok`. -/
public theorem ruststd_driftsort_usize_bundled_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain8A8Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU64 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU64Spec ops b xs driftStackNeed).toAbiSpec .sysv :=
  ruststd_driftsort_u64_bundled_abi_ok ops mainAtom mainTargets bundle b xs mcs
    driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hOpsCtx
    hNoAllocTgt hAllocTgt hDeallocTgt hMainDriftSort hLoad hSqrt hMemcpy

/-- `usize` alias of `ruststd_driftsort_u64_stack_only_bundled_fnSpecAt`. -/
public theorem ruststd_driftsort_usize_stack_only_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain8A8Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU64 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU64StackOnlySpec xs driftStackNeed) :=
  ruststd_driftsort_u64_stack_only_bundled_fnSpecAt mainAtom mainTargets bundle xs mcs
    driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hMainDriftSort hLoad hSqrt hMemcpy

/-- `usize` alias of `ruststd_driftsort_u64_stack_only_bundled_abi_ok`. -/
public theorem ruststd_driftsort_usize_stack_only_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 64)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU64StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain8A8Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU64 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU64StackOnlySpec xs driftStackNeed).toAbiSpec .sysv :=
  ruststd_driftsort_u64_stack_only_bundled_abi_ok mainAtom mainTargets bundle xs mcs
    driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hMainDriftSort hLoad hSqrt hMemcpy

/-! ## 2. Bundled `u32` / `char` Templates -/

private theorem driftSortU32_eager_bundled
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle) (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (xs : List (BitVec 32)) (scLen : Nat) (mcs : Nat) (stackNeed : Nat)
    (hStack : driftSortEagerU32StackNeed mcs ≤ stackNeed)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.driftSortAtom.id)
      (driftSortU32Spec xs scLen true stackNeed) := by
  simp only [DriftsortScalarBundle.matchesU32, Bool.and_eq_true] at hMatch
  obtain ⟨⟨⟨hSortMatch, hQsortMatch⟩, hSort8Match⟩, _⟩ := hMatch
  have hExact := ruststd_drift_sort_u32_eager_fnSpecAt bundle.driftSortAtom bundle.driftSortTargets
    xs scLen mcs hSortMatch hLoad.driftSortCode hLoad.driftSortVen
    (by simpa [LinkPlacement.resolveTarget_zero] using hSqrt)
    (fun ys sc _ _ _ => by
      rw [LinkPlacement.resolveTarget_zero, hLoad.driftSortQuicksort]
      refine ruststd_drift_quicksort_u32_small_fnSpecAt bundle.quicksortAtom bundle.quicksortTargets
        ys sc driftQuicksortSmallU32StackNeed (Nat.le_refl _) hQsortMatch
        hLoad.quicksortCode hLoad.quicksortVen (fun dq zs => ?_)
      rw [hLoad.quicksortSort8]
      exact ruststd_sort8_stable_u32_fnSpecAt bundle.sort8Atom bundle.sort8Targets dq zs
        hSort8Match hLoad.sort8Code hLoad.sort8Ven)
    (fun dq dstBs srcBs => by simpa [LinkPlacement.resolveTarget_zero] using hMemcpy dq dstBs srcBs)
  exact Entails.trans hExact (fnSpecAt_mono (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hStack)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::quicksort::quicksort<u32/char>`,
    discharging `sort8_stable`, `median3_rec`, and eager `drift::sort` internally. -/
public theorem ruststd_drift_quicksort_u32_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (scLen : Nat) (anc : AncPivot 32) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU32StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU32StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.quicksortAtom.id)
      (driftQuicksortU32Spec xs scLen anc limit stackNeed) := by
  have hMatch' := hMatch
  simp only [DriftsortScalarBundle.matchesU32, Bool.and_eq_true] at hMatch'
  obtain ⟨⟨⟨_, hQsortMatch⟩, hSort8Match⟩, hMed3Match⟩ := hMatch'
  refine ruststd_drift_quicksort_u32_fnSpecAt bundle.quicksortAtom bundle.quicksortTargets
    xs scLen anc limit mcs stackNeed hStack hQsortMatch hLoad.quicksortSelf
    hLoad.quicksortCode hLoad.quicksortVen ?_ ?_ ?_ ?_
  · intro dq base ys iA iB iC n _
    rw [hLoad.quicksortMed3]
    exact ruststd_median3_rec_u32_fnSpecAt bundle.median3Atom dq base ys iA iB iC n
      (median3StackNeed n) (Nat.le_refl _) hMed3Match hLoad.median3Code
  · intro dq ys
    rw [hLoad.quicksortSort8]
    exact ruststd_sort8_stable_u32_fnSpecAt bundle.sort8Atom bundle.sort8Targets dq ys
      hSort8Match hLoad.sort8Code hLoad.sort8Ven
  · intro dq dstBs srcBs
    rw [hLoad.memcpyTargetsEq]
    exact hMemcpy dq dstBs srcBs
  · intro ys _
    rw [hLoad.quicksortDriftSort]
    exact driftSortU32_eager_bundled bundle hMatch hLoad ys scLen mcs
      (driftSortEagerU32StackNeed mcs) (Nat.le_refl _) hSqrt hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::quicksort::quicksort<u32/char>`. -/
public theorem ruststd_drift_quicksort_u32_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (scLen : Nat) (anc : AncPivot 32) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU32StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU32StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.quicksortAtom.id) ctx
      (driftQuicksortU32Spec xs scLen anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_quicksort_u32_bundled_fnSpecAt bundle xs scLen anc limit mcs stackNeed hStack
      hMatch hLoad hSqrt hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::drift::sort<u32/char>` for any
    `eager : Bool`, discharging `quicksort`, `sort8_stable`, and `median3_rec` internally. -/
public theorem ruststd_drift_sort_u32_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU32StackNeed eager xs.length mcs)
    (hStack : driftSortU32StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.driftSortAtom.id)
      (driftSortU32Spec xs scLen eager stackNeed) := by
  cases eager with
  | true =>
    simp only [driftSortU32StackNeed, ite_true] at hStack
    exact driftSortU32_eager_bundled bundle hMatch hLoad xs scLen mcs stackNeed hStack hSqrt hMemcpy
  | false =>
    have hMatch' := hMatch
    simp only [DriftsortScalarBundle.matchesU32, Bool.and_eq_true] at hMatch'
    obtain ⟨⟨⟨hSortMatch, hQsortMatch⟩, hSort8Match⟩, _⟩ := hMatch'
    have hExact := ruststd_drift_sort_u32_lazy_fnSpecAt bundle.driftSortAtom bundle.driftSortTargets
      xs scLen mcs hSortMatch hLoad.driftSortCode hLoad.driftSortVen
      (by simpa [LinkPlacement.resolveTarget_zero] using hSqrt)
      (fun ys sc _ _ _ => by
        rw [LinkPlacement.resolveTarget_zero, hLoad.driftSortQuicksort]
        refine ruststd_drift_quicksort_u32_small_fnSpecAt bundle.quicksortAtom bundle.quicksortTargets
          ys sc driftQuicksortSmallU32StackNeed (Nat.le_refl _) hQsortMatch
          hLoad.quicksortCode hLoad.quicksortVen (fun dq zs => ?_)
        rw [hLoad.quicksortSort8]
        exact ruststd_sort8_stable_u32_fnSpecAt bundle.sort8Atom bundle.sort8Targets dq zs
          hSort8Match hLoad.sort8Code hLoad.sort8Ven)
      (fun ys sc limit _ _ _ _ _ => by
        rw [LinkPlacement.resolveTarget_zero, hLoad.driftSortQuicksort]
        exact ruststd_drift_quicksort_u32_bundled_fnSpecAt bundle ys sc none limit mcs
          (driftQuicksortU32StackNeed limit ys.length mcs) (Nat.le_refl _) hMatch hLoad hSqrt hMemcpy)
      (fun dq dstBs srcBs => by simpa [LinkPlacement.resolveTarget_zero] using hMemcpy dq dstBs srcBs)
    exact Entails.trans hExact (fnSpecAt_mono (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hStack)

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::drift::sort<u32/char>`. -/
public theorem ruststd_drift_sort_u32_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU32StackNeed eager xs.length mcs)
    (hStack : driftSortU32StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.driftSortAtom.id) ctx
      (driftSortU32Spec xs scLen eager stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_sort_u32_bundled_fnSpecAt bundle xs scLen eager mcs stackNeed hStack
      hMatch hLoad hSqrt hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::driftsort_main<u32/char>`
    (full stack + heap scratch paths over `DriftsortAllocOps`). -/
public theorem ruststd_driftsort_u32_bundled_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 32)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain4A4Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU32 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU32Spec ops b xs driftStackNeed) := by
  have hBase := driftsortMainSpec_to_scalar
    (ops := ops) (elemSize := 4) (elemAlign := 4) (b := b) (lenNat := xs.length)
    (driftStackNeed := driftStackNeed)
    (P := fun ptr => ptsTo ptr .full (u32ListBytes xs))
    (Q := fun ptr => ∃ₛ ys : List (BitVec 32),
      ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u32ListBytes ys))
    (by omega) (by omega)
    (fun ptr cmpPtr hLen => by
      have hLenToNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ruststd_driftsort_main_4a4_fnSpecAt ops mainAtom mainTargets b ptr
        (BitVec.ofNat 64 xs.length) cmpPtr _ _ driftStackNeed hMainMatch hMainCode hMainVen hOpsCtx
        (by simpa [LinkPlacement.resolveTarget_zero] using hNoAllocTgt)
        (by simpa [LinkPlacement.resolveTarget_zero] using hAllocTgt)
        (by simpa [LinkPlacement.resolveTarget_zero] using hDeallocTgt)
        (fun scratchPtr scratchCap => ?_)
      rw [LinkPlacement.resolveTarget_zero, hMainDriftSort, hLenToNat]
      exact driftSortU32_to_abstract ptr scratchPtr scratchCap cmpPtr xs
        (decide (xs.length < 65)) driftStackNeed hLen
        (ruststd_drift_sort_u32_bundled_fnSpecAt bundle xs scratchCap.toNat
          (decide (xs.length < 65)) mcs driftStackNeed hStack hMatch hLoad hSqrt hMemcpy))
  refine Entails.trans hBase (fnSpecAt_mono (fun _ => Entails.rfl) (fun args _ => ?_) (Nat.le_refl _))
  simp only [driftsortMainU32Spec, CallSpec.fn3_void]
  refine Entails.trans (sepExists_pull_pool _ _) (sepExists_mono fun ys => ?_)
  simp only [sepConj_assoc]; exact Entails.rfl

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::driftsort_main<u32/char>`. -/
public theorem ruststd_driftsort_u32_bundled_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 32)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain4A4Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU32 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU32Spec ops b xs driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_u32_bundled_fnSpecAt ops mainAtom mainTargets bundle b xs mcs
      driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hOpsCtx
      hNoAllocTgt hAllocTgt hDeallocTgt hMainDriftSort hLoad hSqrt hMemcpy)

/-- Turnkey bundled stack-only `FnSpecAt` for `core::slice::sort::stable::driftsort_main<u32/char>`
    (`xs.length ≤ 1024`, zero allocator ops required). -/
public theorem ruststd_driftsort_u32_stack_only_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain4A4Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU32 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU32StackOnlySpec xs driftStackNeed) := by
  exact driftsortMainStackOnlySpec_to_scalar
    (elemSize := 4) (lenNat := xs.length) (driftStackNeed := driftStackNeed)
    (P := fun ptr => ptsTo ptr .full (u32ListBytes xs))
    (Q := fun ptr => ∃ₛ ys : List (BitVec 32),
      ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u32ListBytes ys))
    (by omega) (by omega)
    (fun ptr cmpPtr hCap => by
      have hLen : xs.length < 2 ^ 30 := by unfold driftsortStackCap at hCap; omega
      have hLenToNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ruststd_driftsort_main_4a4_stack_only_fnSpecAt mainAtom mainTargets ptr
        (BitVec.ofNat 64 xs.length) cmpPtr _ _ driftStackNeed hMainMatch hMainCode hMainVen
        (fun scratchPtr scratchCap => ?_)
      rw [LinkPlacement.resolveTarget_zero, hMainDriftSort, hLenToNat]
      exact driftSortU32_to_abstract ptr scratchPtr scratchCap cmpPtr xs
        (decide (xs.length < 65)) driftStackNeed hLen
        (ruststd_drift_sort_u32_bundled_fnSpecAt bundle xs scratchCap.toNat
          (decide (xs.length < 65)) mcs driftStackNeed hStack hMatch hLoad hSqrt hMemcpy))

/-- Turnkey bundled stack-only `AbiCallOk` for `core::slice::sort::stable::driftsort_main<u32/char>`. -/
public theorem ruststd_driftsort_u32_stack_only_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain4A4Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU32 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU32StackOnlySpec xs driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_u32_stack_only_bundled_fnSpecAt mainAtom mainTargets bundle xs mcs
      driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hMainDriftSort hLoad hSqrt hMemcpy)

/-! ### `char` Aliases (Byte-Identical to `u32` on AArch64) -/

/-- `char` alias of `ruststd_drift_quicksort_u32_bundled_fnSpecAt`. -/
public theorem ruststd_drift_quicksort_char_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (scLen : Nat) (anc : AncPivot 32) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU32StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU32StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.quicksortAtom.id)
      (driftQuicksortU32Spec xs scLen anc limit stackNeed) :=
  ruststd_drift_quicksort_u32_bundled_fnSpecAt bundle xs scLen anc limit mcs stackNeed hStack
    hMatch hLoad hSqrt hMemcpy

/-- `char` alias of `ruststd_drift_quicksort_u32_bundled_abi_ok`. -/
public theorem ruststd_drift_quicksort_char_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (scLen : Nat) (anc : AncPivot 32) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU32StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU32StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.quicksortAtom.id) ctx
      (driftQuicksortU32Spec xs scLen anc limit stackNeed).toAbiSpec .sysv :=
  ruststd_drift_quicksort_u32_bundled_abi_ok bundle xs scLen anc limit mcs stackNeed hStack
    hMatch hLoad hSqrt hMemcpy

/-- `char` alias of `ruststd_drift_sort_u32_bundled_fnSpecAt`. -/
public theorem ruststd_drift_sort_char_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU32StackNeed eager xs.length mcs)
    (hStack : driftSortU32StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.driftSortAtom.id)
      (driftSortU32Spec xs scLen eager stackNeed) :=
  ruststd_drift_sort_u32_bundled_fnSpecAt bundle xs scLen eager mcs stackNeed hStack
    hMatch hLoad hSqrt hMemcpy

/-- `char` alias of `ruststd_drift_sort_u32_bundled_abi_ok`. -/
public theorem ruststd_drift_sort_char_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU32StackNeed eager xs.length mcs)
    (hStack : driftSortU32StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU32 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.driftSortAtom.id) ctx
      (driftSortU32Spec xs scLen eager stackNeed).toAbiSpec .sysv :=
  ruststd_drift_sort_u32_bundled_abi_ok bundle xs scLen eager mcs stackNeed hStack
    hMatch hLoad hSqrt hMemcpy

/-- `char` alias of `ruststd_driftsort_u32_bundled_fnSpecAt`. -/
public theorem ruststd_driftsort_char_bundled_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 32)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain4A4Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU32 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU32Spec ops b xs driftStackNeed) :=
  ruststd_driftsort_u32_bundled_fnSpecAt ops mainAtom mainTargets bundle b xs mcs
    driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hOpsCtx
    hNoAllocTgt hAllocTgt hDeallocTgt hMainDriftSort hLoad hSqrt hMemcpy

/-- `char` alias of `ruststd_driftsort_u32_bundled_abi_ok`. -/
public theorem ruststd_driftsort_char_bundled_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 32)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain4A4Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU32 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU32Spec ops b xs driftStackNeed).toAbiSpec .sysv :=
  ruststd_driftsort_u32_bundled_abi_ok ops mainAtom mainTargets bundle b xs mcs
    driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hOpsCtx
    hNoAllocTgt hAllocTgt hDeallocTgt hMainDriftSort hLoad hSqrt hMemcpy

/-- `char` alias of `ruststd_driftsort_u32_stack_only_bundled_fnSpecAt`. -/
public theorem ruststd_driftsort_char_stack_only_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain4A4Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU32 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU32StackOnlySpec xs driftStackNeed) :=
  ruststd_driftsort_u32_stack_only_bundled_fnSpecAt mainAtom mainTargets bundle xs mcs
    driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hMainDriftSort hLoad hSqrt hMemcpy

/-- `char` alias of `ruststd_driftsort_u32_stack_only_bundled_abi_ok`. -/
public theorem ruststd_driftsort_char_stack_only_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 32)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU32StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain4A4Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU32 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU32StackOnlySpec xs driftStackNeed).toAbiSpec .sysv :=
  ruststd_driftsort_u32_stack_only_bundled_abi_ok mainAtom mainTargets bundle xs mcs
    driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hMainDriftSort hLoad hSqrt hMemcpy

/-! ## 3. Bundled `u8` Templates -/

private theorem driftSortU8_eager_bundled
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle) (hMatch : bundle.matchesU8 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (xs : List (BitVec 8)) (scLen : Nat) (mcs : Nat) (stackNeed : Nat)
    (hStack : driftSortEagerU8StackNeed mcs ≤ stackNeed)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.driftSortAtom.id)
      (driftSortU8Spec xs scLen true stackNeed) := by
  simp only [DriftsortScalarBundle.matchesU8, Bool.and_eq_true] at hMatch
  obtain ⟨⟨⟨hSortMatch, hQsortMatch⟩, hSort8Match⟩, _⟩ := hMatch
  refine ruststd_drift_sort_u8_eager_fnSpecAt bundle.driftSortAtom bundle.driftSortTargets
    xs scLen mcs stackNeed hStack hSortMatch hLoad.driftSortCode hLoad.driftSortVen
    hSqrt hMemcpy (fun sub => ?_)
  rw [hLoad.driftSortQuicksort]
  refine ruststd_drift_quicksort_u8_small_fnSpecAt bundle.quicksortAtom bundle.quicksortTargets
    sub scLen driftQuicksortSmallU8StackNeed (Nat.le_refl _) hQsortMatch
    hLoad.quicksortCode hLoad.quicksortVen (fun dq zs => ?_)
  rw [hLoad.quicksortSort8]
  exact ruststd_sort8_stable_u8_fnSpecAt bundle.sort8Atom bundle.sort8Targets dq zs
    hSort8Match hLoad.sort8Code

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::quicksort::quicksort<u8>`,
    discharging `sort8_stable`, `median3_rec`, and eager `drift::sort` internally. -/
public theorem ruststd_drift_quicksort_u8_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 8)) (scLen : Nat) (anc : AncPivot 8) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU8StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU8StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU8 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.quicksortAtom.id)
      (driftQuicksortU8Spec xs scLen anc limit stackNeed) := by
  have hMatch' := hMatch
  simp only [DriftsortScalarBundle.matchesU8, Bool.and_eq_true] at hMatch'
  obtain ⟨⟨⟨_, hQsortMatch⟩, hSort8Match⟩, hMed3Match⟩ := hMatch'
  refine ruststd_drift_quicksort_u8_fnSpecAt bundle.quicksortAtom bundle.quicksortTargets
    xs scLen anc limit mcs stackNeed hStack hQsortMatch hLoad.quicksortSelf
    hLoad.quicksortCode hLoad.quicksortVen ?_ ?_ ?_ ?_
  · intro dq sub
    rw [hLoad.quicksortSort8]
    exact ruststd_sort8_stable_u8_fnSpecAt bundle.sort8Atom bundle.sort8Targets dq sub
      hSort8Match hLoad.sort8Code
  · intro dq base sub iA iB iC n _
    rw [hLoad.quicksortMed3]
    exact ruststd_median3_rec_u8_fnSpecAt bundle.median3Atom dq base sub iA iB iC n
      (median3StackNeed n) (Nat.le_refl _) hMed3Match hLoad.median3Code
  · intro dq dst src
    rw [hLoad.memcpyTargetsEq]
    exact hMemcpy dq dst src
  · intro sub _
    rw [hLoad.quicksortDriftSort]
    exact driftSortU8_eager_bundled bundle hMatch hLoad sub scLen mcs
      (driftSortEagerU8StackNeed mcs) (Nat.le_refl _) hSqrt hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::quicksort::quicksort<u8>`. -/
public theorem ruststd_drift_quicksort_u8_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 8)) (scLen : Nat) (anc : AncPivot 8) (limit : Nat)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftQuicksortU8StackNeed limit xs.length mcs)
    (hStack : driftQuicksortU8StackNeed limit xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU8 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.quicksortAtom.id) ctx
      (driftQuicksortU8Spec xs scLen anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_quicksort_u8_bundled_fnSpecAt bundle xs scLen anc limit mcs stackNeed hStack
      hMatch hLoad hSqrt hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::drift::sort<u8>` for any
    `eager : Bool`, discharging `quicksort`, `sort8_stable`, and `median3_rec` internally. -/
public theorem ruststd_drift_sort_u8_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 8)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU8StackNeed eager xs.length mcs)
    (hStack : driftSortU8StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU8 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr bundle.driftSortAtom.id)
      (driftSortU8Spec xs scLen eager stackNeed) := by
  cases eager with
  | true =>
    simp only [driftSortU8StackNeed, ite_true] at hStack
    exact driftSortU8_eager_bundled bundle hMatch hLoad xs scLen mcs stackNeed hStack hSqrt hMemcpy
  | false =>
    have hMatch' := hMatch
    simp only [DriftsortScalarBundle.matchesU8, Bool.and_eq_true] at hMatch'
    obtain ⟨⟨⟨hSortMatch, hQsortMatch⟩, hSort8Match⟩, _⟩ := hMatch'
    refine ruststd_drift_sort_u8_lazy_fnSpecAt bundle.driftSortAtom bundle.driftSortTargets
      xs scLen mcs stackNeed hStack hSortMatch hLoad.driftSortCode hLoad.driftSortVen
      hSqrt hMemcpy (fun sub => ?_) (fun sub limit _ _ => ?_)
    · rw [hLoad.driftSortQuicksort]
      refine ruststd_drift_quicksort_u8_small_fnSpecAt bundle.quicksortAtom bundle.quicksortTargets
        sub scLen driftQuicksortSmallU8StackNeed (Nat.le_refl _) hQsortMatch
        hLoad.quicksortCode hLoad.quicksortVen (fun dq zs => ?_)
      rw [hLoad.quicksortSort8]
      exact ruststd_sort8_stable_u8_fnSpecAt bundle.sort8Atom bundle.sort8Targets dq zs
        hSort8Match hLoad.sort8Code
    · rw [hLoad.driftSortQuicksort]
      exact ruststd_drift_quicksort_u8_bundled_fnSpecAt bundle sub scLen none limit mcs
        (driftQuicksortU8StackNeed limit sub.length mcs) (Nat.le_refl _) hMatch hLoad hSqrt hMemcpy

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::drift::sort<u8>`. -/
public theorem ruststd_drift_sort_u8_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 8)) (scLen : Nat) (eager : Bool)
    (mcs : Nat := 0)
    (stackNeed : Nat := driftSortU8StackNeed eager xs.length mcs)
    (hStack : driftSortU8StackNeed eager xs.length mcs ≤ stackNeed := by omega)
    (hMatch : bundle.matchesU8 = true)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr bundle.driftSortAtom.id) ctx
      (driftSortU8Spec xs scLen eager stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_sort_u8_bundled_fnSpecAt bundle xs scLen eager mcs stackNeed hStack
      hMatch hLoad hSqrt hMemcpy)

/-- Turnkey bundled `FnSpecAt` for `core::slice::sort::stable::driftsort_main<u8>`
    (full stack + heap scratch paths over `DriftsortAllocOps`). -/
public theorem ruststd_driftsort_u8_bundled_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 8)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU8StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU8StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain1A1Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU8 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU8Spec ops b xs driftStackNeed) := by
  have hBase := driftsortMainSpec_to_scalar
    (ops := ops) (elemSize := 1) (elemAlign := 1) (b := b) (lenNat := xs.length)
    (driftStackNeed := driftStackNeed)
    (P := fun ptr => ptsTo ptr .full (u8ListBytes xs))
    (Q := fun ptr => ∃ₛ ys : List (BitVec 8),
      ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u8ListBytes ys))
    (by omega) (by omega)
    (fun ptr cmpPtr hLen => by
      have hLenToNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ruststd_driftsort_main_1a1_fnSpecAt ops mainAtom mainTargets b ptr
        (BitVec.ofNat 64 xs.length) cmpPtr _ _ driftStackNeed hMainMatch hMainCode hMainVen hOpsCtx
        (by simpa [LinkPlacement.resolveTarget_zero] using hNoAllocTgt)
        (by simpa [LinkPlacement.resolveTarget_zero] using hAllocTgt)
        (by simpa [LinkPlacement.resolveTarget_zero] using hDeallocTgt)
        (fun scratchPtr scratchCap => ?_)
      rw [LinkPlacement.resolveTarget_zero, hMainDriftSort, hLenToNat]
      exact driftSortU8_to_abstract ptr scratchPtr scratchCap cmpPtr xs
        (decide (xs.length < 65)) driftStackNeed hLen
        (ruststd_drift_sort_u8_bundled_fnSpecAt bundle xs scratchCap.toNat
          (decide (xs.length < 65)) mcs driftStackNeed hStack hMatch hLoad hSqrt hMemcpy))
  refine Entails.trans hBase (fnSpecAt_mono (fun _ => Entails.rfl) (fun args _ => ?_) (Nat.le_refl _))
  simp only [driftsortMainU8Spec, CallSpec.fn3_void]
  refine Entails.trans (sepExists_pull_pool _ _) (sepExists_mono fun ys => ?_)
  simp only [sepConj_assoc]; exact Entails.rfl

/-- Turnkey bundled `AbiCallOk` for `core::slice::sort::stable::driftsort_main<u8>`. -/
public theorem ruststd_driftsort_u8_bundled_abi_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : DriftsortAllocOps B onExit pl)
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (b : B) (xs : List (BitVec 8)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU8StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU8StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain1A1Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU8 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAllocTgt : pl.targetBase mainTargets.noAllocShimTarget = pl.symAddr ops.noAllocSym)
    (hAllocTgt : pl.targetBase mainTargets.allocTarget = pl.symAddr ops.allocSym)
    (hDeallocTgt : pl.targetBase mainTargets.deallocTarget = pl.symAddr ops.deallocSym)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU8Spec ops b xs driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_u8_bundled_fnSpecAt ops mainAtom mainTargets bundle b xs mcs
      driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hOpsCtx
      hNoAllocTgt hAllocTgt hDeallocTgt hMainDriftSort hLoad hSqrt hMemcpy)

/-- Turnkey bundled stack-only `FnSpecAt` for `core::slice::sort::stable::driftsort_main<u8>`
    (`xs.length ≤ 4096`, zero allocator ops required). -/
public theorem ruststd_driftsort_u8_stack_only_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 8)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU8StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU8StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain1A1Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU8 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr mainAtom.id)
      (driftsortMainU8StackOnlySpec xs driftStackNeed) := by
  exact driftsortMainStackOnlySpec_to_scalar
    (elemSize := 1) (lenNat := xs.length) (driftStackNeed := driftStackNeed)
    (P := fun ptr => ptsTo ptr .full (u8ListBytes xs))
    (Q := fun ptr => ∃ₛ ys : List (BitVec 8),
      ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u8ListBytes ys))
    (by omega) (by omega)
    (fun ptr cmpPtr hCap => by
      have hLen : xs.length < 2 ^ 30 := by unfold driftsortStackCap at hCap; omega
      have hLenToNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ruststd_driftsort_main_1a1_stack_only_fnSpecAt mainAtom mainTargets ptr
        (BitVec.ofNat 64 xs.length) cmpPtr _ _ driftStackNeed hMainMatch hMainCode hMainVen
        (fun scratchPtr scratchCap => ?_)
      rw [LinkPlacement.resolveTarget_zero, hMainDriftSort, hLenToNat]
      exact driftSortU8_to_abstract ptr scratchPtr scratchCap cmpPtr xs
        (decide (xs.length < 65)) driftStackNeed hLen
        (ruststd_drift_sort_u8_bundled_fnSpecAt bundle xs scratchCap.toNat
          (decide (xs.length < 65)) mcs driftStackNeed hStack hMatch hLoad hSqrt hMemcpy))

/-- Turnkey bundled stack-only `AbiCallOk` for `core::slice::sort::stable::driftsort_main<u8>`. -/
public theorem ruststd_driftsort_u8_stack_only_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainAtom : CodeAtom) (mainTargets : DriftsortMainTargets)
    (bundle : DriftsortScalarBundle)
    (xs : List (BitVec 8)) (mcs : Nat := 0)
    (driftStackNeed : Nat := driftSortU8StackNeed (decide (xs.length < 65)) xs.length mcs)
    (hStack : driftSortU8StackNeed (decide (xs.length < 65)) xs.length mcs ≤ driftStackNeed :=
      by omega)
    (hMainMatch : isDriftsortMain1A1Atom mainAtom mainTargets = true)
    (hMatch : bundle.matchesU8 = true)
    (hMainCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hMainVen : ctx ⊢ AtomVeneersLoaded mainAtom pl)
    (hMainDriftSort : pl.targetBase mainTargets.driftSortTarget = pl.atomAddr bundle.driftSortAtom.id)
    (hLoad : DriftsortScalarLoaded bundle pl ctx)
    (hSqrt : AbiCallOk onExit (pl.targetBase bundle.driftSortTargets.sqrtApproxTarget)
      ctx sqrtApproxSpec .sysv)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase bundle.driftSortTargets.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (driftsortMainU8StackOnlySpec xs driftStackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_driftsort_u8_stack_only_bundled_fnSpecAt mainAtom mainTargets bundle xs mcs
      driftStackNeed hStack hMainMatch hMatch hMainCode hMainVen hMainDriftSort hLoad hSqrt hMemcpy)

end VerifiedLibraries.RustStd.Sort
