/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Proofs.Alloc.PoolExtra
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.IPM

/-!
# Public Separation-Logic Specs & Helpers for Rust 1.98.1 `core::slice::sort::stable` (`driftsort`)

Provides V5-free public definitions and ProofLib V2 `CallSpec` contracts for Rust 1.98.1 stable
sorting (`driftsort_main`, `drift::sort`, `stable::quicksort`, `sort8_stable`, and
`median3_rec<u8>`):

1. `u8` array byte serializer (`u8ListBytes`) with length, append, and separation-logic split
   lemmas matching `IpnsortDefs` (`u{64,32,16}ListBytes`, `list_decompose`, `list_set_decompose`).
2. General `driftsort_main` stack/heap scratch capacity and stack-need formulas
   (`driftsortStackCap`, `driftsortScratchCap`, `driftsortHeapScratchBytes`,
   `driftsortMainStackNeed`, `driftsortMainStackOnlyNeed`) with pure arithmetic lemmas.
3. Pool-polymorphic allocator capability bundle `DriftsortAllocOps` supporting arbitrary
   `(req, align)` pairs, V2 `FnSpecAt` lift lemmas, and turnkey adapters from `RawVecPoolOps`,
   `AllocOnlyPoolOps`, and `MallocngIface`.
4. Universal comparator- and type-agnostic `driftSortAbstractSpec`, `driftsortMainSpec`, and
   `driftsortMainStackOnlySpec` contracts.
5. Concrete ascending scalar `CallSpec` contracts (`u8`, `u32`/`char`, `u64`/`usize`) for
   `median3_rec<u8>`, `sort8_stable`, `driftQuicksortSmall`, `driftQuicksort`, `driftSort`,
   and `driftsortMain`, plus stack-need formulas and abstract-spec bridges.

Kept free of `ProofLib.Arm64.V5` so downstream callers keep minimal public `.olean` cones.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort

/-! ## 0. Private Separation-Logic Helpers -/

private theorem abiCallOk_conseq_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor)
    (P : MachineRegs → Prop) (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ ⌜P rb⌝ ∗ spec.pre rb)
    (hpost : ∀ rb rb', P rb → spec.post rb rb' ⊢ spec'.post rb rb') :
    AbiCallOk onExit entry ctx spec' flavor := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))) ?_
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜P rb⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)) ?_
  refine Reaches.pure_left fun hP => ?_
  exact Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hP)))))
    (AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hneed hle))

/-! ## 1. `u8` Array Byte Serializer & Split Lemmas -/

/-- Byte serialization of a `List (BitVec 8)` (`1` byte per `u8`), matching `u{64,32,16}ListBytes`. -/
@[expose] def u8ListBytes (xs : List (BitVec 8)) : List (BitVec 8) := xs

theorem u8ListBytes_nil : u8ListBytes [] = [] := rfl

theorem u8ListBytes_cons (x : BitVec 8) (xs : List (BitVec 8)) :
    u8ListBytes (x :: xs) = [x] ++ u8ListBytes xs := rfl

theorem u8ListBytes_append (xs ys : List (BitVec 8)) :
    u8ListBytes (xs ++ ys) = u8ListBytes xs ++ u8ListBytes ys := rfl

theorem u8ListBytes_length (xs : List (BitVec 8)) :
    (u8ListBytes xs).length = xs.length := rfl

theorem u8Array_split_at (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (k : Nat) (hk : k ≤ xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u8ListBytes xs) =
      ptsTo base dq (u8ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 k) dq (u8ListBytes (xs.drop k)) := by
  have hlen : (u8ListBytes (xs.take k)).length = k := by
    rw [u8ListBytes_length, List.length_take]; omega
  have hlenD : (u8ListBytes (xs.drop k)).length = xs.length - k := by
    rw [u8ListBytes_length, List.length_drop]
  have hbytes : u8ListBytes xs = u8ListBytes (xs.take k) ++ u8ListBytes (xs.drop k) := by
    rw [← u8ListBytes_append, List.take_append_drop]
  rw [hbytes, AtomSep.ptsTo_append (by rw [hlen, hlenD]; omega), hlen]

theorem u8Array_split3 (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (k : Nat) (hk : k < xs.length) (hBound : xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u8ListBytes xs) =
      ptsTo base dq (u8ListBytes (xs.take k)) ∗
      ptsTo (base + BitVec.ofNat 64 k) dq [xs[k]] ∗
      ptsTo (base + BitVec.ofNat 64 (k + 1)) dq (u8ListBytes (xs.drop (k + 1))) := by
  rw [u8Array_split_at base dq xs k (by omega) hBound]
  have hdrop : xs.drop k = xs[k] :: xs.drop (k + 1) := List.drop_eq_getElem_cons hk
  have h1 : ([xs[k]] : List (BitVec 8)).length = 1 := rfl
  have hlenD : (u8ListBytes (xs.drop (k + 1))).length = xs.length - (k + 1) := by
    rw [u8ListBytes_length, List.length_drop]
  rw [hdrop, u8ListBytes_cons, AtomSep.ptsTo_append (by rw [h1, hlenD]; omega), h1]
  have hadd : (base + BitVec.ofNat 64 k) + BitVec.ofNat 64 1 =
      base + BitVec.ofNat 64 (k + 1) := by
    have : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [this, BitVec.add_assoc]
  rw [hadd]

/-! ## 2. General `driftsort_main` Scratch Capacity & Stack-Need Formulas -/

/-- Number of elements fitting in `driftsort_main`'s 4096-byte on-stack scratch buffer. -/
@[expose] def driftsortStackCap (elemSize : Nat) : Nat :=
  4096 / elemSize

/-- Scratch capacity (in elements) computed by Rust 1.98.1 `driftsort_main` for element size
    `elemSize` and slice length `len`. -/
@[expose] def driftsortScratchCap (elemSize len : Nat) : Nat :=
  max (max (min len (8000000 / elemSize)) (len - len / 2)) 48

/-- Heap scratch allocation size in bytes (`0` when `len ≤ driftsortStackCap elemSize`, otherwise
    `elemSize * driftsortScratchCap elemSize len`). -/
@[expose] def driftsortHeapScratchBytes (elemSize len : Nat) : Nat :=
  if len ≤ driftsortStackCap elemSize then 0 else elemSize * driftsortScratchCap elemSize len

/-- Stack requirement for `driftsort_main` (frame `0x1050 = 4176` bytes across all layouts,
    plus `drift::sort` / `__rust_alloc` / `__rust_dealloc` callees). -/
@[expose] def driftsortMainStackNeed (driftStackNeed allocStackNeed deallocStackNeed : Nat) : Nat :=
  4176 + max driftStackNeed (max allocStackNeed deallocStackNeed)

/-- Stack requirement for `driftsort_main` on the stack-only path (`len ≤ driftsortStackCap`). -/
@[expose] def driftsortMainStackOnlyNeed (driftStackNeed : Nat) : Nat :=
  4176 + driftStackNeed

theorem driftsortStackCap_ge_51 {elemSize : Nat} (hpos : 0 < elemSize) (hle : elemSize ≤ 80) :
    51 ≤ driftsortStackCap elemSize := by
  unfold driftsortStackCap
  exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)

theorem driftsortStackCap_mul_le_4096 (elemSize : Nat) :
    elemSize * driftsortStackCap elemSize ≤ 4096 := by
  unfold driftsortStackCap
  exact Nat.mul_div_le 4096 elemSize

theorem driftsortStackCap_lt_maxHeap {elemSize : Nat} (hpos : 0 < elemSize) (hle : elemSize ≤ 80) :
    driftsortStackCap elemSize < 8000000 / elemSize := by
  unfold driftsortStackCap
  have h1 : 4096 / elemSize ≤ 4096 := Nat.div_le_self 4096 elemSize
  have h2 : 100000 ≤ 8000000 / elemSize := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  omega

theorem driftsort_use_stack_iff {elemSize len : Nat} (hpos : 0 < elemSize) (hle : elemSize ≤ 80) :
    len ≤ driftsortStackCap elemSize ↔
      max (min len (8000000 / elemSize)) (len - len / 2) ≤ driftsortStackCap elemSize := by
  have hlt := driftsortStackCap_lt_maxHeap hpos hle
  omega

theorem driftsortScratchCap_ge_48 (elemSize len : Nat) :
    48 ≤ driftsortScratchCap elemSize len := by
  unfold driftsortScratchCap; omega

theorem driftsortScratchCap_ge_half (elemSize len : Nat) :
    len - len / 2 ≤ driftsortScratchCap elemSize len := by
  unfold driftsortScratchCap; omega

theorem driftsortScratchCap_of_gt_stackCap {elemSize len : Nat}
    (hpos : 0 < elemSize) (hle : elemSize ≤ 80) (hgt : driftsortStackCap elemSize < len) :
    driftsortScratchCap elemSize len = max (min len (8000000 / elemSize)) (len - len / 2) ∧
      52 ≤ driftsortScratchCap elemSize len ∧
      driftsortScratchCap elemSize len ≤ len := by
  have h51 := driftsortStackCap_ge_51 hpos hle
  have hmax := driftsortStackCap_lt_maxHeap hpos hle
  unfold driftsortScratchCap
  omega

theorem driftsortHeapScratchBytes_eq_of_gt_stackCap {elemSize len : Nat}
    (hgt : driftsortStackCap elemSize < len) :
    driftsortHeapScratchBytes elemSize len = elemSize * driftsortScratchCap elemSize len := by
  unfold driftsortHeapScratchBytes
  have hnot : ¬ len ≤ driftsortStackCap elemSize := by omega
  simp [hnot]

theorem driftsortHeapScratchBytes_pos_of_gt_stackCap {elemSize len : Nat}
    (hpos : 0 < elemSize) (hgt : driftsortStackCap elemSize < len) :
    0 < driftsortHeapScratchBytes elemSize len := by
  rw [driftsortHeapScratchBytes_eq_of_gt_stackCap hgt]
  have hge := driftsortScratchCap_ge_48 elemSize len
  exact Nat.mul_pos hpos (by omega)

theorem driftsortHeapScratchBytes_le_mul_len {elemSize len : Nat}
    (hpos : 0 < elemSize) (hle : elemSize ≤ 80) :
    driftsortHeapScratchBytes elemSize len ≤ elemSize * len := by
  unfold driftsortHeapScratchBytes
  split
  · exact Nat.zero_le _
  · next hgt =>
    obtain ⟨_, _, hle_len⟩ := driftsortScratchCap_of_gt_stackCap (len := len) hpos hle (by omega)
    exact Nat.mul_le_mul_left elemSize hle_len

theorem driftsortScratchCap_16_eq (len : Nat) :
    driftsortScratchCap 16 len = driftsort16ScratchCap len := by
  rfl

/-! ## 3. Pool-Polymorphic Allocator Capability Bundle (`DriftsortAllocOps`) -/

/-- Pool-polymorphic `__rust_alloc(req, align)` contract for `driftsort_main` heap scratch. -/
@[expose] def driftsortAllocSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (validAlloc : BitVec 64 → Nat → Nat → Prop)
    (afterAlloc : B → Nat → B) (b : B) (req align : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align⌝ ∗ pool b
  post := fun _ rb' =>
    ∃ₛ p : BitVec 64,
      ⌜rb'.x0 = p ∧ validAlloc p req align⌝ ∗ block p req ∗ ptsToUninit p req ∗
      pool (afterAlloc b req)

/-- Pool-polymorphic `__rust_dealloc(ptr, req, align)` contract for `driftsort_main` heap scratch. -/
@[expose] def driftsortDeallocSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (afterDealloc : B → Nat → B)
    (b : B) (ptr : BitVec 64) (req align : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 req ∧ rb.x2 = BitVec.ofNat 64 align⌝ ∗
    block ptr req ∗ ptsToUninit ptr req ∗ pool b
  post := fun _ _ => pool (afterDealloc b req)

#derive_abi_frames driftsortAllocSpec
#derive_abi_frames driftsortDeallocSpec

/-- V2 `CallSpec` for `__rust_no_alloc_shim_is_unstable_v2`. -/
@[expose] def driftsortNoAllocShimCallSpec : CallSpec :=
  CallSpec.fn0_void 0 (pre := emp) (post := emp)

/-- V2 `CallSpec` for `driftsortAllocSpec`. -/
@[expose] def driftsortAllocCallSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (validAlloc : BitVec 64 → Nat → Nat → Prop)
    (afterAlloc : B → Nat → B) (b : B) (req align : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn2 stackNeed
    (pre := fun size al =>
      ⌜size = BitVec.ofNat 64 req ∧ al = BitVec.ofNat 64 align⌝ ∗ pool b)
    (post := fun _ _ p =>
      ⌜validAlloc p req align⌝ ∗ block p req ∗ ptsToUninit p req ∗ pool (afterAlloc b req))

/-- V2 `CallSpec` for `driftsortDeallocSpec`. -/
@[expose] def driftsortDeallocCallSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (afterDealloc : B → Nat → B)
    (b : B) (ptr : BitVec 64) (req align : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn3_void stackNeed
    (pre := fun x0 x1 x2 =>
      ⌜x0 = ptr ∧ x1 = BitVec.ofNat 64 req ∧ x2 = BitVec.ofNat 64 align⌝ ∗
      block ptr req ∗ ptsToUninit ptr req ∗ pool b)
    (post := fun _ _ _ => pool (afterDealloc b req))

/-- Pool-polymorphic allocator capability bundle for `driftsort_main` supporting arbitrary
    element alignments (`1, 2, 4, 8, 16`, etc.). -/
structure DriftsortAllocOps (B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  Pool : B → SepProp
  Block : BitVec 64 → Nat → SepProp
  ValidAlloc : BitVec 64 → Nat → Nat → Prop
  validAlloc_basic : ∀ p req align, ValidAlloc p req align →
    p ≠ 0#64 ∧ p.toNat + req ≤ USER_VA_LIMIT
  CanAlloc : B → Nat → Nat → Prop
  CanDealloc : B → Nat → Nat → Prop
  afterAlloc : B → Nat → B
  afterDealloc : B → Nat → B
  noAllocSym : String
  allocSym : String
  deallocSym : String
  allocStackNeed : Nat
  deallocStackNeed : Nat
  no_alloc_shim_ok :
    AbiCallOk onExit (pl.symAddr noAllocSym) Ctx rustNoAllocShimSpec
  rust_alloc_ok : ∀ (b : B) (req align : Nat), CanAlloc b req align →
    AbiCallOk onExit (pl.symAddr allocSym) Ctx
      (driftsortAllocSpec Pool Block ValidAlloc afterAlloc b req align allocStackNeed)
  rust_dealloc_ok : ∀ (b : B) (ptr : BitVec 64) (req align : Nat),
    ValidAlloc ptr req align → CanDealloc b req align →
    AbiCallOk onExit (pl.symAddr deallocSym) Ctx
      (driftsortDeallocSpec Pool Block afterDealloc b ptr req align deallocStackNeed)

attribute [instance] DriftsortAllocOps.ctx_persistent

/-- Pool state after `driftsort_main`: unchanged on the stack path, allocated then deallocated
    on the heap path. -/
@[expose] def DriftsortAllocOps.afterSort {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl) (b : B)
    (elemSize len : Nat) : B :=
  if len ≤ driftsortStackCap elemSize then b
  else
    let req := elemSize * driftsortScratchCap elemSize len
    ops.afterDealloc (ops.afterAlloc b req) req

/-- Conditional allocator budget precondition for `driftsort_main`: vacuously `True` on the stack
    path (`len ≤ driftsortStackCap elemSize`), requiring alloc + dealloc only on the heap path. -/
@[expose] def DriftsortAllocOps.CanSort {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl) (b : B)
    (elemSize elemAlign len : Nat) : Prop :=
  driftsortStackCap elemSize < len →
    let req := elemSize * driftsortScratchCap elemSize len
    ops.CanAlloc b req elemAlign ∧ ops.CanDealloc (ops.afterAlloc b req) req elemAlign

/-- Lift `DriftsortAllocOps.no_alloc_shim_ok` to V2 `FnSpecAt`. -/
theorem DriftsortAllocOps.no_alloc_shim_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.noAllocSym) driftsortNoAllocShimCallSpec :=
  fnSpecAt_of_abiCallOk <| AbiCallOk.conseq (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ops.no_alloc_shim_ok

/-- Lift `DriftsortAllocOps.rust_alloc_ok` to V2 `FnSpecAt`. -/
theorem DriftsortAllocOps.rust_alloc_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (req align : Nat) (hcan : ops.CanAlloc b req align) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.allocSym)
      (driftsortAllocCallSpec ops.Pool ops.Block ops.ValidAlloc ops.afterAlloc b req align
        ops.allocStackNeed) := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq
    (spec := driftsortAllocSpec ops.Pool ops.Block ops.ValidAlloc ops.afterAlloc b req align
      ops.allocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) ?_ (ops.rust_alloc_ok b req align hcan))
  intro _ rb'
  refine sepExists_elim fun p => pure_sepConj_elim_left fun ⟨hp, hv⟩ => ?_
  subst hp; exact pure_sepConj_intro_left hv Entails.rfl

/-- Lift `DriftsortAllocOps.rust_dealloc_ok` to V2 `FnSpecAt`. -/
theorem DriftsortAllocOps.rust_dealloc_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (b : B) (ptr : BitVec 64) (req align : Nat) (hv : ops.ValidAlloc ptr req align)
    (hcan : ops.CanDealloc b req align) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.deallocSym)
      (driftsortDeallocCallSpec ops.Pool ops.Block ops.afterDealloc b ptr req align
        ops.deallocStackNeed) :=
  fnSpecAt_of_abiCallOk <| (ops.rust_dealloc_ok b ptr req align hv hcan).conseq
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-- Turnkey adapter from `AllocOnlyPoolOps` (`Alloc/PoolExtra.lean`) plus a `__rust_dealloc`
    contract (supports all fast-path alignments `align ≤ 16`). -/
@[expose] def DriftsortAllocOps.ofAllocOnlyPoolOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl)
    (deallocStackNeed : Nat) (canDealloc : B → Nat → Nat → Prop) (afterDealloc : B → Nat → B)
    (deallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
    (hdealloc : ∀ (b : B) (ptr : BitVec 64) (req align : Nat),
      (ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT) →
      canDealloc b req align →
      AbiCallOk onExit (pl.symAddr deallocSym) ops.Ctx
        (driftsortDeallocSpec ops.Heap ops.Block afterDealloc b ptr req align deallocStackNeed)) :
    DriftsortAllocOps B onExit pl where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  Pool := ops.Heap
  Block := ops.Block
  ValidAlloc p req _align := p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT
  validAlloc_basic _ _ _ h := ⟨h.1, h.2.2⟩
  CanAlloc b req align :=
    1 ≤ req ∧ req ≤ 2 ^ 62 ∧ align ≤ 16 ∧ align ≤ req ∧ ops.CanAlloc b req align
  CanDealloc := canDealloc
  afterAlloc := ops.afterAlloc
  afterDealloc := afterDealloc
  noAllocSym := "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  allocSym := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  deallocSym := deallocSym
  allocStackNeed := ops.allocStackNeed
  deallocStackNeed := deallocStackNeed
  no_alloc_shim_ok := ops.no_alloc_shim_ok
  rust_alloc_ok b req align hcan := by
    obtain ⟨h1, h62, hal16, halReq, hcan'⟩ := hcan
    refine abiCallOk_conseq_pure (ops.rust_alloc_ok b)
      (fun rb => rb.x0.toNat = req) (Nat.le_refl _) ?_ ?_
    · intro rb
      simp only [driftsortAllocSpec, rustAllocPoolSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
      have hreq : rb.x0.toNat = req := by
        rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hal : rb.x1.toNat = align := by
        rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine pure_sepConj_intro_left hreq (pure_sepConj_intro_left ?_ Entails.rfl)
      rw [hreq, hal]; exact ⟨h1, h62, hal16, halReq, hcan'⟩
    · intro rb rb' hreq
      simp only [driftsortAllocSpec, rustAllocPoolSpec, hreq]
      refine pure_sepConj_elim_left fun ⟨hne, h16, hva, _⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro (fun p =>
        ⌜rb'.x0 = p ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT⌝ ∗
        ops.Block p req ∗ ptsToUninit p req ∗ ops.Heap (ops.afterAlloc b req)) rb'.x0)
      refine pure_sepConj_intro_left ⟨rfl, hne, h16, hva⟩ ?_
      sep_perm
  rust_dealloc_ok := hdealloc

/-- Turnkey adapter from `RawVecPoolOps` (`Alloc/DoReservePool.lean`) plus a `__rust_dealloc`
    contract (supports all fast-path alignments `align ≤ 16`). -/
@[expose] def DriftsortAllocOps.ofRawVecPoolOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (deallocStackNeed : Nat) (canDealloc : B → Nat → Nat → Prop) (afterDealloc : B → Nat → B)
    (deallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
    (hdealloc : ∀ (b : B) (ptr : BitVec 64) (req align : Nat),
      (ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT) →
      canDealloc b req align →
      AbiCallOk onExit (pl.symAddr deallocSym) ops.Ctx
        (driftsortDeallocSpec ops.Heap ops.Block afterDealloc b ptr req align deallocStackNeed)) :
    DriftsortAllocOps B onExit pl :=
  DriftsortAllocOps.ofAllocOnlyPoolOps (AllocOnlyPoolOps.ofRawVecPoolOps ops)
    deallocStackNeed canDealloc afterDealloc deallocSym hdealloc

/-! ## 4. Universal Comparator- & Type-Agnostic `drift::sort` & `driftsort_main` Specs -/

/-- Universal comparator- and type-agnostic `CallSpec` for `core::slice::sort::stable::drift::sort`.
    Args: `x0 = ptr`, `x1 = len`, `x2 = scratchPtr`, `x3 = scratchCap`,
    `x4 = eager (0 | 1)`, `x5 = cmpPtr`. -/
@[expose, reducible] def driftSortAbstractSpec (elemSize : Nat)
    (ptr len scratchPtr scratchCap : BitVec 64) (eager : Bool) (cmpPtr : BitVec 64)
    (P Q : SepProp) (stackNeed : Nat) : CallSpec :=
  .fn6_void (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 x3 x4 x5 =>
      ⌜x0 = ptr ∧ x1 = len ∧ x2 = scratchPtr ∧ x3 = scratchCap ∧
        x4 = (if eager then 1#64 else 0#64) ∧ x5 = cmpPtr ∧
        max (len.toNat - len.toNat / 2) 48 ≤ scratchCap.toNat ∧
        elemSize * scratchCap.toNat ≤ 2 ^ 63⌝ ∗
      P ∗ ptsToUninit scratchPtr (elemSize * scratchCap.toNat))
    (post := fun _ _ _ _ _ _ =>
      Q ∗ ptsToUninit scratchPtr (elemSize * scratchCap.toNat))

/-- Universal comparator- and type-agnostic `CallSpec` for `driftsort_main` covering both the
    4096-byte on-stack scratch path (`len ≤ driftsortStackCap elemSize`) and the heap scratch path
    (`driftsortStackCap elemSize < len`) over an arbitrary `DriftsortAllocOps` bundle. -/
@[expose, reducible] def driftsortMainSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl)
    (elemSize elemAlign : Nat) (b : B) (ptr len cmpPtr : BitVec 64)
    (P Q : SepProp) (driftStackNeed : Nat) : CallSpec :=
  .fn3_void
    (stackNeed := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0 = ptr ∧ x1 = len ∧ x2 = cmpPtr ∧
        0 < elemSize ∧ elemSize ≤ 80 ∧
        elemSize * len.toNat < 2 ^ 62 ∧
        ops.CanSort b elemSize elemAlign len.toNat⌝ ∗
      P ∗ ops.Pool b)
    (post := fun _ _ _ =>
      Q ∗ ops.Pool (ops.afterSort b elemSize len.toNat))

/-- Stack-only `CallSpec` for `driftsort_main` when `len ≤ driftsortStackCap elemSize`:
    requires no allocator capability bundle or heap pool resource. -/
@[expose, reducible] def driftsortMainStackOnlySpec (elemSize : Nat)
    (ptr len cmpPtr : BitVec 64) (P Q : SepProp) (driftStackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := driftsortMainStackOnlyNeed driftStackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0 = ptr ∧ x1 = len ∧ x2 = cmpPtr ∧
        0 < elemSize ∧ elemSize ≤ 80 ∧
        len.toNat ≤ driftsortStackCap elemSize⌝ ∗
      P)
    (post := fun _ _ _ => Q)

/-! ## 5. Scalar Stack-Need Formulas & Ancestor Pivot (`u8`) -/

/-- Stack requirement for `sort8_stable` on the non-panicking path (`0` bytes). -/
@[expose] def sort8StableStackNeed : Nat := 0

/-- Stack requirement for `stable::quicksort<u8>` on small slices (`len ≤ 32`, frame `0x70 = 112`). -/
@[expose] def driftQuicksortSmallU8StackNeed : Nat := 112

/-- Stack requirement for `stable::quicksort<u32/char>` on small slices (`len ≤ 32`, frame `0x80 = 128`). -/
@[expose] def driftQuicksortSmallU32StackNeed : Nat := 128

/-- Stack requirement for `stable::quicksort<u64/usize>` on small slices (`len ≤ 32`, frame `0x80 = 128`). -/
@[expose] def driftQuicksortSmallU64StackNeed : Nat := 128

/-- Stack requirement for `drift::sort<u8>` with `eager = true` (frame `0x320 = 800`,
    calling only `sqrt_approx`, `memcpy`, and small-slice `quicksort`). -/
@[expose] def driftSortEagerU8StackNeed (mcs : Nat := 0) : Nat :=
  800 + max driftQuicksortSmallU8StackNeed mcs

/-- Stack requirement for `drift::sort<u32/char>` with `eager = true` (frame `0x330 = 816`). -/
@[expose] def driftSortEagerU32StackNeed (mcs : Nat := 0) : Nat :=
  816 + max driftQuicksortSmallU32StackNeed mcs

/-- Stack requirement for `drift::sort<u64/usize>` with `eager = true` (frame `0x330 = 816`). -/
@[expose] def driftSortEagerU64StackNeed (mcs : Nat := 0) : Nat :=
  816 + max driftQuicksortSmallU64StackNeed mcs

/-- Stack requirement for `stable::quicksort<u8>` with budget `limit` and slice length `len`. -/
@[expose] def driftQuicksortU8StackNeed (limit len : Nat) (mcs : Nat := 0) : Nat :=
  112 * (limit + 1) + max (driftSortEagerU8StackNeed mcs) (median3StackNeed (len / 8))

/-- Stack requirement for `stable::quicksort<u32/char>` with budget `limit` and slice length `len`. -/
@[expose] def driftQuicksortU32StackNeed (limit len : Nat) (mcs : Nat := 0) : Nat :=
  128 * (limit + 1) + max (driftSortEagerU32StackNeed mcs) (median3StackNeed (len / 8))

/-- Stack requirement for `stable::quicksort<u64/usize>` with budget `limit` and slice length `len`. -/
@[expose] def driftQuicksortU64StackNeed (limit len : Nat) (mcs : Nat := 0) : Nat :=
  128 * (limit + 1) + max (driftSortEagerU64StackNeed mcs) (median3StackNeed (len / 8))

/-- Stack requirement for `drift::sort<u8>` for `eager` flag, slice length `len`, and `memcpy`
    stack need `mcs`. -/
@[expose] def driftSortU8StackNeed (eager : Bool) (len : Nat) (mcs : Nat := 0) : Nat :=
  if eager then driftSortEagerU8StackNeed mcs
  else 800 + driftQuicksortU8StackNeed (driftsortQsortMaxLimit len) len mcs

/-- Stack requirement for `drift::sort<u32/char>`. -/
@[expose] def driftSortU32StackNeed (eager : Bool) (len : Nat) (mcs : Nat := 0) : Nat :=
  if eager then driftSortEagerU32StackNeed mcs
  else 816 + driftQuicksortU32StackNeed (driftsortQsortMaxLimit len) len mcs

/-- Stack requirement for `drift::sort<u64/usize>`. -/
@[expose] def driftSortU64StackNeed (eager : Bool) (len : Nat) (mcs : Nat := 0) : Nat :=
  if eager then driftSortEagerU64StackNeed mcs
  else 816 + driftQuicksortU64StackNeed (driftsortQsortMaxLimit len) len mcs

theorem driftSortU8StackNeed_le_lazy (eager : Bool) (len mcs : Nat) :
    driftSortU8StackNeed eager len mcs ≤ driftSortU8StackNeed false len mcs := by
  cases eager <;> simp [driftSortU8StackNeed, driftQuicksortU8StackNeed,
    driftSortEagerU8StackNeed, driftQuicksortSmallU8StackNeed] <;> omega

theorem driftSortU32StackNeed_le_lazy (eager : Bool) (len mcs : Nat) :
    driftSortU32StackNeed eager len mcs ≤ driftSortU32StackNeed false len mcs := by
  cases eager <;> simp [driftSortU32StackNeed, driftQuicksortU32StackNeed,
    driftSortEagerU32StackNeed, driftQuicksortSmallU32StackNeed] <;> omega

theorem driftSortU64StackNeed_le_lazy (eager : Bool) (len mcs : Nat) :
    driftSortU64StackNeed eager len mcs ≤ driftSortU64StackNeed false len mcs := by
  cases eager <;> simp [driftSortU64StackNeed, driftQuicksortU64StackNeed,
    driftSortEagerU64StackNeed, driftQuicksortSmallU64StackNeed] <;> omega

/-- Separation-logic resource for an optional `u8` ancestor pivot in `x5`. -/
@[expose, reducible] def ancPivotU8Res (anc : AncPivot 8) (xs : List (BitVec 8))
    (x5 : BitVec 64) : SepProp :=
  match anc with
  | none => ⌜x5 = 0#64⌝
  | some (p, dq, v) =>
    ⌜x5 = p ∧ p ≠ 0#64 ∧ ∀ x ∈ xs, v.toNat ≤ x.toNat⌝ ∗ ptsTo p dq [v]

/-! ## 6. Public Scalar `CallSpec` Contracts — `u8` -/

/-- `CallSpec` for `core::slice::sort::shared::pivot::median3_rec<u8>(a, b, c, n) -> ptr`. -/
@[expose, reducible] def median3RecU8Spec (dq : Dfrac) (base : BitVec 64)
    (xs : List (BitVec 8)) (iA iB iC n : Nat) (stackNeed : Nat) : CallSpec :=
  .fn4 (stackNeed := stackNeed)
    (pre := fun pA pB pC aN =>
      ⌜pA = base + BitVec.ofNat 64 iA ∧
        pB = base + BitVec.ofNat 64 iB ∧
        pC = base + BitVec.ofNat 64 iC ∧
        aN = BitVec.ofNat 64 n ∧
        iA < xs.length ∧ iB < xs.length ∧ iC < xs.length ∧
        iA + n ≤ xs.length ∧ iB + n ≤ xs.length ∧ iC + n ≤ xs.length ∧
        xs.length < 2 ^ 60⌝ ∗
      ptsTo base dq (u8ListBytes xs))
    (post := fun _ _ _ _ ret =>
      ∃ₛ idx : Nat,
        ⌜idx < xs.length ∧ ret = base + BitVec.ofNat 64 idx⌝ ∗
        ptsTo base dq (u8ListBytes xs))

/-- `CallSpec` for `core::slice::sort::shared::smallsort::sort8_stable<u8>(src, dst, scratch)`.
    Reads 8 `u8` elements from `src`, writes their stable sort to `dst`, using 8 bytes at `scratch`. -/
@[expose, reducible] def sort8StableU8Spec (dq : Dfrac) (xs : List (BitVec 8)) : CallSpec :=
  .fn3_void (stackNeed := sort8StableStackNeed)
    (pre := fun src dst scratch =>
      ⌜xs.length = 8⌝ ∗
      ptsTo src dq (u8ListBytes xs) ∗
      ptsToUninit dst 8 ∗
      ptsToUninit scratch 8)
    (post := fun src dst scratch =>
      ∃ₛ ys : List (BitVec 8),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo src dq (u8ListBytes xs) ∗
        ptsTo dst .full (u8ListBytes ys) ∗
        ptsToUninit scratch 8)

/-- `CallSpec` for `stable::quicksort<u8>(ptr, len, scratchPtr, scratchCap, limit, anc, cmp)` on
    small slices (`len ≤ 32`); `limit`, `anc`, and `cmp` are unused. -/
@[expose, reducible] def driftQuicksortSmallU8Spec (xs : List (BitVec 8)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU8StackNeed) : CallSpec :=
  .fn7_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap _ _ _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        xs.length ≤ 32 ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        (2 ≤ xs.length → xs.length + 16 ≤ scLen) ∧
        scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u8ListBytes xs) ∗
      ptsToUninit scratchPtr scLen)
    (post := fun ptr _ scratchPtr _ _ _ _ =>
      ∃ₛ ys : List (BitVec 8),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u8ListBytes ys) ∗
        ptsToUninit scratchPtr scLen)

/-- `CallSpec` for `core::slice::sort::stable::quicksort::quicksort<u8>`. -/
@[expose, reducible] def driftQuicksortU8Spec (xs : List (BitVec 8)) (scLen : Nat)
    (anc : AncPivot 8) (limit stackNeed : Nat) : CallSpec :=
  .fn7_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap x4 x5 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        x4.truncate 32 = BitVec.ofNat 32 limit ∧
        limit < 2 ^ 32 ∧
        xs.length < 2 ^ 30 ∧
        max xs.length 48 ≤ scLen ∧
        scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u8ListBytes xs) ∗
      ptsToUninit scratchPtr scLen ∗
      ancPivotU8Res anc xs x5)
    (post := fun ptr _ scratchPtr _ _ x5 _ =>
      ∃ₛ ys : List (BitVec 8),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u8ListBytes ys) ∗
        ptsToUninit scratchPtr scLen ∗
        ancPivotU8Res anc xs x5)

/-- `CallSpec` for `core::slice::sort::stable::drift::sort<u8>`. -/
@[expose, reducible] def driftSortU8Spec (xs : List (BitVec 8)) (scLen : Nat)
    (eager : Bool) (stackNeed : Nat) : CallSpec :=
  .fn6_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap x4 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        x4 = (if eager then 1#64 else 0#64) ∧
        xs.length < 2 ^ 30 ∧
        max (xs.length - xs.length / 2) 48 ≤ scLen ∧
        scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u8ListBytes xs) ∗
      ptsToUninit scratchPtr scLen)
    (post := fun ptr _ scratchPtr _ _ _ =>
      ∃ₛ ys : List (BitVec 8),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u8ListBytes ys) ∗
        ptsToUninit scratchPtr scLen)

/-- `CallSpec` for `core::slice::sort::stable::driftsort_main<u8>`. -/
@[expose, reducible] def driftsortMainU8Spec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl) (b : B)
    (xs : List (BitVec 8)) (driftStackNeed : Nat) : CallSpec :=
  .fn3_void
    (stackNeed := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        xs.length < 2 ^ 30 ∧
        ops.CanSort b 1 1 xs.length⌝ ∗
      ptsTo ptr .full (u8ListBytes xs) ∗
      ops.Pool b)
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 8),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u8ListBytes ys) ∗
        ops.Pool (ops.afterSort b 1 xs.length))

/-- Stack-only `CallSpec` for `driftsort_main<u8>` (`xs.length ≤ 4096`). -/
@[expose, reducible] def driftsortMainU8StackOnlySpec (xs : List (BitVec 8))
    (driftStackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := driftsortMainStackOnlyNeed driftStackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length ≤ driftsortStackCap 1⌝ ∗
      ptsTo ptr .full (u8ListBytes xs))
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 8),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u8ListBytes ys))

/-! ## 7. Public Scalar `CallSpec` Contracts — `u32` / `char` -/

/-- `CallSpec` for `core::slice::sort::shared::smallsort::sort8_stable<u32/char>(src, dst, scratch)`. -/
@[expose, reducible] def sort8StableU32Spec (dq : Dfrac) (xs : List (BitVec 32)) : CallSpec :=
  .fn3_void (stackNeed := sort8StableStackNeed)
    (pre := fun src dst scratch =>
      ⌜xs.length = 8⌝ ∗
      ptsTo src dq (u32ListBytes xs) ∗
      ptsToUninit dst 32 ∗
      ptsToUninit scratch 32)
    (post := fun src dst scratch =>
      ∃ₛ ys : List (BitVec 32),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo src dq (u32ListBytes xs) ∗
        ptsTo dst .full (u32ListBytes ys) ∗
        ptsToUninit scratch 32)

/-- `CallSpec` for `stable::quicksort<u32/char>` on small slices (`len ≤ 32`). -/
@[expose, reducible] def driftQuicksortSmallU32Spec (xs : List (BitVec 32)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU32StackNeed) : CallSpec :=
  .fn7_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap _ _ _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        xs.length ≤ 32 ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        (2 ≤ xs.length → xs.length + 16 ≤ scLen) ∧
        4 * scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u32ListBytes xs) ∗
      ptsToUninit scratchPtr (4 * scLen))
    (post := fun ptr _ scratchPtr _ _ _ _ =>
      ∃ₛ ys : List (BitVec 32),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys) ∗
        ptsToUninit scratchPtr (4 * scLen))

/-- `CallSpec` for `core::slice::sort::stable::quicksort::quicksort<u32/char>`. -/
@[expose, reducible] def driftQuicksortU32Spec (xs : List (BitVec 32)) (scLen : Nat)
    (anc : AncPivot 32) (limit stackNeed : Nat) : CallSpec :=
  .fn7_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap x4 x5 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        x4.truncate 32 = BitVec.ofNat 32 limit ∧
        limit < 2 ^ 32 ∧
        xs.length < 2 ^ 30 ∧
        max xs.length 48 ≤ scLen ∧
        4 * scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u32ListBytes xs) ∗
      ptsToUninit scratchPtr (4 * scLen) ∗
      ancPivotU32Res anc xs x5)
    (post := fun ptr _ scratchPtr _ _ x5 _ =>
      ∃ₛ ys : List (BitVec 32),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys) ∗
        ptsToUninit scratchPtr (4 * scLen) ∗
        ancPivotU32Res anc xs x5)

/-- `CallSpec` for `core::slice::sort::stable::drift::sort<u32/char>`. -/
@[expose, reducible] def driftSortU32Spec (xs : List (BitVec 32)) (scLen : Nat)
    (eager : Bool) (stackNeed : Nat) : CallSpec :=
  .fn6_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap x4 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        x4 = (if eager then 1#64 else 0#64) ∧
        xs.length < 2 ^ 30 ∧
        max (xs.length - xs.length / 2) 48 ≤ scLen ∧
        4 * scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u32ListBytes xs) ∗
      ptsToUninit scratchPtr (4 * scLen))
    (post := fun ptr _ scratchPtr _ _ _ =>
      ∃ₛ ys : List (BitVec 32),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys) ∗
        ptsToUninit scratchPtr (4 * scLen))

/-- `CallSpec` for `core::slice::sort::stable::driftsort_main<u32/char>`. -/
@[expose, reducible] def driftsortMainU32Spec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl) (b : B)
    (xs : List (BitVec 32)) (driftStackNeed : Nat) : CallSpec :=
  .fn3_void
    (stackNeed := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        xs.length < 2 ^ 30 ∧
        ops.CanSort b 4 4 xs.length⌝ ∗
      ptsTo ptr .full (u32ListBytes xs) ∗
      ops.Pool b)
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 32),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys) ∗
        ops.Pool (ops.afterSort b 4 xs.length))

/-- Stack-only `CallSpec` for `driftsort_main<u32/char>` (`xs.length ≤ 1024`). -/
@[expose, reducible] def driftsortMainU32StackOnlySpec (xs : List (BitVec 32))
    (driftStackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := driftsortMainStackOnlyNeed driftStackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length ≤ driftsortStackCap 4⌝ ∗
      ptsTo ptr .full (u32ListBytes xs))
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 32),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys))

/-! ## 8. Public Scalar `CallSpec` Contracts — `u64` / `usize` -/

/-- `CallSpec` for `core::slice::sort::shared::smallsort::sort8_stable<u64/usize>(src, dst, scratch)`. -/
@[expose, reducible] def sort8StableU64Spec (dq : Dfrac) (xs : List (BitVec 64)) : CallSpec :=
  .fn3_void (stackNeed := sort8StableStackNeed)
    (pre := fun src dst scratch =>
      ⌜xs.length = 8⌝ ∗
      ptsTo src dq (u64ListBytes xs) ∗
      ptsToUninit dst 64 ∗
      ptsToUninit scratch 64)
    (post := fun src dst scratch =>
      ∃ₛ ys : List (BitVec 64),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo src dq (u64ListBytes xs) ∗
        ptsTo dst .full (u64ListBytes ys) ∗
        ptsToUninit scratch 64)

/-- `CallSpec` for `stable::quicksort<u64/usize>` on small slices (`len ≤ 32`). -/
@[expose, reducible] def driftQuicksortSmallU64Spec (xs : List (BitVec 64)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU64StackNeed) : CallSpec :=
  .fn7_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap _ _ _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        xs.length ≤ 32 ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        (2 ≤ xs.length → xs.length + 16 ≤ scLen) ∧
        8 * scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u64ListBytes xs) ∗
      ptsToUninit scratchPtr (8 * scLen))
    (post := fun ptr _ scratchPtr _ _ _ _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys) ∗
        ptsToUninit scratchPtr (8 * scLen))

/-- `CallSpec` for `core::slice::sort::stable::quicksort::quicksort<u64/usize>`. -/
@[expose, reducible] def driftQuicksortU64Spec (xs : List (BitVec 64)) (scLen : Nat)
    (anc : AncPivot 64) (limit stackNeed : Nat) : CallSpec :=
  .fn7_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap x4 x5 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        x4.truncate 32 = BitVec.ofNat 32 limit ∧
        limit < 2 ^ 32 ∧
        xs.length < 2 ^ 30 ∧
        max xs.length 48 ≤ scLen ∧
        8 * scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u64ListBytes xs) ∗
      ptsToUninit scratchPtr (8 * scLen) ∗
      ancPivotU64Res anc xs x5)
    (post := fun ptr _ scratchPtr _ _ x5 _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys) ∗
        ptsToUninit scratchPtr (8 * scLen) ∗
        ancPivotU64Res anc xs x5)

/-- `CallSpec` for `core::slice::sort::stable::drift::sort<u64/usize>`. -/
@[expose, reducible] def driftSortU64Spec (xs : List (BitVec 64)) (scLen : Nat)
    (eager : Bool) (stackNeed : Nat) : CallSpec :=
  .fn6_void (stackNeed := stackNeed)
    (pre := fun ptr len scratchPtr scratchCap x4 _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        scratchCap = BitVec.ofNat 64 scLen ∧
        x4 = (if eager then 1#64 else 0#64) ∧
        xs.length < 2 ^ 30 ∧
        max (xs.length - xs.length / 2) 48 ≤ scLen ∧
        8 * scLen ≤ 2 ^ 63⌝ ∗
      ptsTo ptr .full (u64ListBytes xs) ∗
      ptsToUninit scratchPtr (8 * scLen))
    (post := fun ptr _ scratchPtr _ _ _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys) ∗
        ptsToUninit scratchPtr (8 * scLen))

/-- `CallSpec` for `core::slice::sort::stable::driftsort_main<u64/usize>`. -/
@[expose, reducible] def driftsortMainU64Spec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : DriftsortAllocOps B onExit pl) (b : B)
    (xs : List (BitVec 64)) (driftStackNeed : Nat) : CallSpec :=
  .fn3_void
    (stackNeed := driftsortMainStackNeed driftStackNeed ops.allocStackNeed ops.deallocStackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧
        xs.length < 2 ^ 30 ∧
        ops.CanSort b 8 8 xs.length⌝ ∗
      ptsTo ptr .full (u64ListBytes xs) ∗
      ops.Pool b)
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys) ∗
        ops.Pool (ops.afterSort b 8 xs.length))

/-- Stack-only `CallSpec` for `driftsort_main<u64/usize>` (`xs.length ≤ 512`). -/
@[expose, reducible] def driftsortMainU64StackOnlySpec (xs : List (BitVec 64))
    (driftStackNeed : Nat) : CallSpec :=
  .fn3_void (stackNeed := driftsortMainStackOnlyNeed driftStackNeed)
    (pre := fun ptr len _ =>
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length ≤ driftsortStackCap 8⌝ ∗
      ptsTo ptr .full (u64ListBytes xs))
    (post := fun ptr _ _ =>
      ∃ₛ ys : List (BitVec 64),
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys))

/-! ## 9. Bridges From Scalar `driftSortU*Spec` to Universal `driftSortAbstractSpec` -/

theorem driftSortU8_to_abstract {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (ptr scratchPtr scratchCap cmpPtr : BitVec 64) (xs : List (BitVec 8))
    (eager : Bool) (stackNeed : Nat) (hLen : xs.length < 2 ^ 30)
    (hok : ctx ⊢ FnSpecAt onExit entry (driftSortU8Spec xs scratchCap.toNat eager stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (driftSortAbstractSpec 1 ptr (BitVec.ofNat 64 xs.length) scratchPtr scratchCap eager cmpPtr
        (ptsTo ptr .full (u8ListBytes xs))
        (∃ₛ ys : List (BitVec 8),
          ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u8ListBytes ys))
        stackNeed) := by
  refine Entails.trans hok (fnSpecAt_conseq (fun args => ?_) (Nat.le_refl _))
  simp only [driftSortAbstractSpec, driftSortU8Spec, CallSpec.fn6_void]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, _, hsc, h63⟩ => ?_
  rw [hx0, hx1, hx2, hx3]
  have hlenNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hlenNat] at hsc
  have hscEq : scratchCap = BitVec.ofNat 64 scratchCap.toNat := by simp
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine sepConj_mono ?_ ?_
  · refine pure_sepConj_intro_left ⟨rfl, hscEq, hx4, hLen, hsc, by omega⟩ ?_
    simp only [Nat.one_mul]; exact Entails.rfl
  · refine sepForall_intro fun _ => sepImp_intro ?_
    rw [emp_sepConj]
    simp only [Nat.one_mul]
    refine sepExists_elim fun ys => pure_sepConj_elim_left fun hst => ?_
    refine sepConj_mono_left _ ?_
    exact Entails.trans (pure_sepConj_intro_left hst Entails.rfl)
      (sepExists_intro (fun ys => ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u8ListBytes ys)) ys)

theorem driftSortU32_to_abstract {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (ptr scratchPtr scratchCap cmpPtr : BitVec 64) (xs : List (BitVec 32))
    (eager : Bool) (stackNeed : Nat) (hLen : xs.length < 2 ^ 30)
    (hok : ctx ⊢ FnSpecAt onExit entry (driftSortU32Spec xs scratchCap.toNat eager stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (driftSortAbstractSpec 4 ptr (BitVec.ofNat 64 xs.length) scratchPtr scratchCap eager cmpPtr
        (ptsTo ptr .full (u32ListBytes xs))
        (∃ₛ ys : List (BitVec 32),
          ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u32ListBytes ys))
        stackNeed) := by
  refine Entails.trans hok (fnSpecAt_conseq (fun args => ?_) (Nat.le_refl _))
  simp only [driftSortAbstractSpec, driftSortU32Spec, CallSpec.fn6_void]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, _, hsc, h63⟩ => ?_
  rw [hx0, hx1, hx2, hx3]
  have hlenNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hlenNat] at hsc
  have hscEq : scratchCap = BitVec.ofNat 64 scratchCap.toNat := by simp
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine sepConj_mono ?_ ?_
  · exact pure_sepConj_intro_left ⟨rfl, hscEq, hx4, hLen, hsc, h63⟩ Entails.rfl
  · refine sepForall_intro fun _ => sepImp_intro ?_
    rw [emp_sepConj]
    refine sepExists_elim fun ys => pure_sepConj_elim_left fun hst => ?_
    refine sepConj_mono_left _ ?_
    exact Entails.trans (pure_sepConj_intro_left hst Entails.rfl)
      (sepExists_intro (fun ys => ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys)) ys)

theorem driftSortU64_to_abstract {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (ptr scratchPtr scratchCap cmpPtr : BitVec 64) (xs : List (BitVec 64))
    (eager : Bool) (stackNeed : Nat) (hLen : xs.length < 2 ^ 30)
    (hok : ctx ⊢ FnSpecAt onExit entry (driftSortU64Spec xs scratchCap.toNat eager stackNeed)) :
    ctx ⊢ FnSpecAt onExit entry
      (driftSortAbstractSpec 8 ptr (BitVec.ofNat 64 xs.length) scratchPtr scratchCap eager cmpPtr
        (ptsTo ptr .full (u64ListBytes xs))
        (∃ₛ ys : List (BitVec 64),
          ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗ ptsTo ptr .full (u64ListBytes ys))
        stackNeed) := by
  refine Entails.trans hok (fnSpecAt_conseq (fun args => ?_) (Nat.le_refl _))
  simp only [driftSortAbstractSpec, driftSortU64Spec, CallSpec.fn6_void]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, _, hsc, h63⟩ => ?_
  rw [hx0, hx1, hx2, hx3]
  have hlenNat : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hlenNat] at hsc
  have hscEq : scratchCap = BitVec.ofNat 64 scratchCap.toNat := by simp
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine sepConj_mono ?_ ?_
  · exact pure_sepConj_intro_left ⟨rfl, hscEq, hx4, hLen, hsc, h63⟩ Entails.rfl
  · refine sepForall_intro fun _ => sepImp_intro ?_
    rw [emp_sepConj]
    refine sepExists_elim fun ys => pure_sepConj_elim_left fun hst => ?_
    refine sepConj_mono_left _ ?_
    exact Entails.trans (pure_sepConj_intro_left hst Entails.rfl)
      (sepExists_intro (fun ys => ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        ptsTo ptr .full (u64ListBytes ys)) ys)

end VerifiedLibraries.RustStd.Sort

end
