/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
public import VerifiedLibraries.RustStd.Proofs.Containers.SplitElemRep

/-!
# Alignment-Parametric Pool Ops & Uniform `RawVec` Contracts (`VerifiedLibraries.RustStd.Proofs.Alloc.AlignedPoolOps`)

Generalizes `RawVecPoolOps` to arbitrary power-of-two alignments (`IsPow2Align`, supporting both
fast-path `≤ 16` and over-aligned `32..65536` types) and defines uniform, signature-parametric
`RawVec` target specifications over `[SplitElemRep T]`:
1. `rustAllocAlignedPoolSpec`, `rustReallocAlignedPoolSpec`, `rustDeallocAlignedPoolSpec`,
   `AlignedRawVecPoolOps`, and `AlignedRawVecPoolOps.toRawVecPoolOps`;
2. Arity-parameterized target specs over `[SplitElemRep T]`: `rawVecFinishGrowSpec`
   (`RawVecFinishGrowArity`), `rawVecDoReserveSpec` (`RawVecDoReserveArity`),
   `rawVecGrowExactAlignedSpec`, `rawVecTryAllocSpec` (`RawVecTryAllocArity`), `rawVecGrowOneSpec`,
   and `rawVecDropSpec`;
3. Byte-level counterparts, `*_of_bytes` `SplitElemRep` lift theorems, and
   `rawVecDropSpec_to_dropAtomContract` for recursive `Vec<Vec<T>>` drop composition.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Alignment-Parametric `__rust_{alloc,realloc,dealloc}` Pool Specs -/

/-- Alignment-parametric non-OOM `__rust_alloc(size, align)` contract (`ptr % 16 = 0 ∧ ptr % align = 0`). -/
@[expose] def rustAllocAlignedPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 2 ^ 62 ∧ IsPow2Align rb.x1.toNat ∧
      rb.x1.toNat ≤ rb.x0.toNat ∧ canAlloc rb.x0.toNat rb.x1.toNat⌝ ∗ heapIn
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat % rb.x1.toNat = 0 ∧
      rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 rb.x0.toNat ∗ block rb'.x0 rb.x0.toNat ∗ heapOut rb.x0.toNat
#derive_abi_frames rustAllocAlignedPoolSpec

/-- Alignment-parametric non-OOM `__rust_realloc(oldPtr, oldReq, align, newReq)` growth contract. -/
@[expose] def rustReallocAlignedPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq : Nat) (canRealloc : Nat → Nat → Prop) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧ IsPow2Align rb.x2.toNat ∧
      rb.x2.toNat ≤ rb.x3.toNat ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧
      rb.x3.toNat ≤ 2 ^ 62 ∧ canRealloc rb.x3.toNat rb.x2.toNat⌝ ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat % rb.x2.toNat = 0 ∧
      rb'.x0.toNat + rb.x3.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x3.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb'.x0 .full bs ∗ ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (rb.x3.toNat - bs.length) ∗
    block rb'.x0 rb.x3.toNat ∗ heapOut rb.x3.toNat
#derive_abi_frames rustReallocAlignedPoolSpec

/-- Alignment-parametric `__rust_dealloc(ptr, size, align)` contract for arbitrary `IsPow2Align align`. -/
@[expose] def rustDeallocAlignedPoolSpec {B : Type} (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (deallocStackNeed : Nat) (afterDealloc : B → Nat → B) (b : B) (ptr : BitVec 64) (size align : Nat) : AbiSpec where
  stackNeed := deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 size ∧ rb.x2 = BitVec.ofNat 64 align ∧
      0 < size ∧ IsPow2Align align ∧ align ≤ size⌝ ∗ ptsToUninit ptr size ∗ Block ptr size ∗ Heap b
  post := fun _ _ => Heap (afterDealloc b size)
#derive_abi_frames rustDeallocAlignedPoolSpec

/-! ## 2. `AlignedRawVecPoolOps` & Backwards-Compatible `toRawVecPoolOps` -/

/-- Alignment-parametric allocator capability bundle supporting `__rust_alloc`, `__rust_realloc`,
    and `__rust_dealloc` across all valid power-of-two alignments (`1..65536`). -/
structure AlignedRawVecPoolOps (B : Type) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  Heap : B → SepProp
  Block : BitVec 64 → Nat → SepProp
  allocStackNeed : Nat
  reallocStackNeed : Nat
  deallocStackNeed : Nat
  CanAlloc : B → Nat → Nat → Prop
  afterAlloc : B → Nat → B
  CanRealloc : B → Nat → Nat → Nat → Prop
  afterRealloc : B → Nat → Nat → B
  afterDealloc : B → Nat → B
  no_alloc_shim_ok :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") Ctx rustNoAllocShimSpec
  rust_alloc_ok : ∀ b : B,
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") Ctx
      (rustAllocAlignedPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block (CanAlloc b) allocStackNeed)
  rust_realloc_ok : ∀ (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : B),
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") Ctx
      (rustReallocAlignedPoolSpec (Heap b) (fun newReq => Heap (afterRealloc b oldReq newReq)) Block
        oldPtr bs oldReq (CanRealloc b oldReq) reallocStackNeed)
  rust_dealloc_ok : ∀ (b : B) (ptr : BitVec 64) (size align : Nat),
    0 < size → IsPow2Align align → align ≤ size →
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") Ctx
      (rustDeallocAlignedPoolSpec Heap Block deallocStackNeed afterDealloc b ptr size align)
attribute [instance] AlignedRawVecPoolOps.ctx_persistent

/-- Unified post-growth budget state (`afterRealloc` if `0 < oldCap`, else `afterAlloc`). -/
@[expose] def AlignedRawVecPoolOps.afterGrow {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (b : B) (elemSize oldCap newCap : Nat) : B :=
  if 0 < oldCap then ops.afterRealloc b (elemSize * oldCap) (elemSize * newCap) else ops.afterAlloc b (elemSize * newCap)

/-- Unified growth budget precondition (`CanRealloc` if `0 < oldCap`, else `CanAlloc`). -/
@[expose] def AlignedRawVecPoolOps.CanGrow {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (b : B) (elemAlign elemSize oldCap newCap : Nat) : Prop :=
  if 0 < oldCap then ops.CanRealloc b (elemSize * oldCap) (elemSize * newCap) elemAlign else ops.CanAlloc b (elemSize * newCap) elemAlign

/-- Downgrade `AlignedRawVecPoolOps` to `RawVecPoolOps` for fast-path (`align ≤ 16`) callers. -/
@[expose] def AlignedRawVecPoolOps.toRawVecPoolOps {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) : RawVecPoolOps B onExit pl where
  Ctx := ops.Ctx; ctx_persistent := ops.ctx_persistent; Heap := ops.Heap; Block := ops.Block
  allocStackNeed := ops.allocStackNeed; reallocStackNeed := ops.reallocStackNeed
  CanAlloc := fun b req align => IsPow2Align align ∧ ops.CanAlloc b req align; afterAlloc := ops.afterAlloc
  CanRealloc := fun b oldReq newReq align => IsPow2Align align ∧ ops.CanRealloc b oldReq newReq align
  afterRealloc := ops.afterRealloc; no_alloc_shim_ok := ops.no_alloc_shim_ok
  rust_alloc_ok := fun b => by
    refine AbiCallOk.conseq
      (spec := rustAllocAlignedPoolSpec (ops.Heap b) (fun req => ops.Heap (ops.afterAlloc b req))
        ops.Block (ops.CanAlloc b) ops.allocStackNeed) (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) (ops.rust_alloc_ok b)
    · dsimp only [rustAllocPoolSpec, rustAllocAlignedPoolSpec]
      exact pure_sepConj_elim_left fun ⟨h1, h62, _, hal_le, hpow, hcan⟩ => pure_sepConj_intro_left ⟨h1, h62, hpow, hal_le, hcan⟩ Entails.rfl
    · dsimp only [rustAllocPoolSpec, rustAllocAlignedPoolSpec]
      exact pure_sepConj_elim_left fun ⟨hne, h16, _, hva, h64⟩ => pure_sepConj_intro_left ⟨hne, h16, hva, h64⟩ Entails.rfl
  rust_realloc_ok := fun oldPtr bs oldReq b => by
    refine AbiCallOk.conseq
      (spec := rustReallocAlignedPoolSpec (ops.Heap b) (fun newReq => ops.Heap (ops.afterRealloc b oldReq newReq))
        ops.Block oldPtr bs oldReq (ops.CanRealloc b oldReq) ops.reallocStackNeed)
      (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) (ops.rust_realloc_ok oldPtr bs oldReq b)
    · dsimp only [rustReallocPoolSpec, rustReallocAlignedPoolSpec]
      exact pure_sepConj_elim_left fun ⟨hx0, hx1, hne, _, hal_le, hbs, h1, hle, h62, hpow, hcan⟩ =>
        pure_sepConj_intro_left ⟨hx0, hx1, hne, hpow, hal_le, hbs, h1, hle, h62, hcan⟩ Entails.rfl
    · dsimp only [rustReallocPoolSpec, rustReallocAlignedPoolSpec]
      exact pure_sepConj_elim_left fun ⟨hne, h16, _, hva, h64⟩ => pure_sepConj_intro_left ⟨hne, h16, hva, h64⟩ Entails.rfl

/-! ## 3. Calling-Convention Arity Descriptors (No Bare `Bool`s) -/

/-- Calling-convention arity for `finish_grow` / `grow_exact`:
    `args2` (`x0=self, x1=newCap`), `args3` (`+ x2=elemSize`), `args4` (`+ x2=elemAlign, x3=elemSize`). -/
inductive RawVecFinishGrowArity where | args2 | args3 | args4 deriving DecidableEq, Repr

@[expose] def RawVecFinishGrowArity.argsPre :
    RawVecFinishGrowArity → RawVecLayout → BitVec 64 → Nat →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop
  | .args2, _, selfPtr, newCap, x0, x1, _, _ => x0 = selfPtr ∧ x1 = BitVec.ofNat 64 newCap
  | .args3, L, selfPtr, newCap, x0, x1, x2, _ => x0 = selfPtr ∧ x1 = BitVec.ofNat 64 newCap ∧ x2.toNat = L.elemSize
  | .args4, L, selfPtr, newCap, x0, x1, x2, x3 =>
      x0 = selfPtr ∧ x1 = BitVec.ofNat 64 newCap ∧ x2.toNat = L.elemAlign ∧ x3.toNat = L.elemSize

/-- Calling-convention arity for `do_reserve_and_handle`:
    `args3` (`x0=self, x1=len, x2=add`), `args4` (`+ x3=elemSize`), `args5` (`+ x3=elemAlign, x4=elemSize`). -/
inductive RawVecDoReserveArity where | args3 | args4 | args5 deriving DecidableEq, Repr

@[expose] def RawVecDoReserveArity.argsPre :
    RawVecDoReserveArity → RawVecLayout → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop
  | .args3, _, selfPtr, x0, _, _ => x0 = selfPtr
  | .args4, L, selfPtr, x0, x3, _ => x0 = selfPtr ∧ x3 = BitVec.ofNat 64 L.elemSize
  | .args5, L, selfPtr, x0, x3, x4 =>
      x0 = selfPtr ∧ x3 = BitVec.ofNat 64 L.elemAlign ∧ x4 = BitVec.ofNat 64 L.elemSize

/-- Calling-convention arity for `try_allocate_in` (`AllocInit::Uninitialized`):
    `args1` (`x0=cap`), `args3` (`+ x1=align, x2=size`), `args4Uninit` (`x1.lsb0=false, x2=align, x3=size`). -/
inductive RawVecTryAllocArity where | args1 | args3 | args4Uninit deriving DecidableEq, Repr

@[expose] def RawVecTryAllocArity.argsPre :
    RawVecTryAllocArity → RawVecLayout → Nat →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop
  | .args1, _, cap, x0, _, _, _ => x0 = BitVec.ofNat 64 cap
  | .args3, L, cap, x0, x1, x2, _ =>
      x0 = BitVec.ofNat 64 cap ∧ x1 = BitVec.ofNat 64 L.elemAlign ∧ x2 = BitVec.ofNat 64 L.elemSize
  | .args4Uninit, L, cap, x0, x1, x2, x3 =>
      x0 = BitVec.ofNat 64 cap ∧ x1.getLsbD 0 = false ∧
      x2 = BitVec.ofNat 64 L.elemAlign ∧ x3 = BitVec.ofNat 64 L.elemSize

/-- Layout-parametric amortized growth capacity `max(max(reqCap, 2 * oldCap), L.minCap)`. -/
@[expose] def rawVecGrowCapLayout (L : RawVecLayout) (oldCap reqCap : Nat) : Nat :=
  Nat.max (Nat.max reqCap (2 * oldCap)) L.minCap

/-! ## 4. Byte-Level Aligned `RawVec` Contracts -/

/-- Byte-level aligned `RawVecInner::finish_grow` contract parameterized by `arity` and `L`. -/
@[expose] def rawVecFinishGrowBytesSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack : Nat := 64) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    ⌜arity.argsPre L selfPtr newCap rb.x0 rb.x1 rb.x2 rb.x3 ∧ rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧
      rb.x8.toNat + 24 ≤ 2 ^ 64 ∧ L.ValidPow2 ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧ L.elemSize * newCap ≤ maxReq ∧
      L.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
    ptsToUninit rb.x8 24 ∗ RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun rb _ => ∃ₛ newPtr : BitVec 64,
    ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full newPtr ∗
    ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 (L.elemSize * newCap)) ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    RustVecBufOwnAligned ops.Block L.elemAlign L.elemSize newCap newPtr bs maxReq ∗ ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)
#derive_abi_frames rawVecFinishGrowBytesSpec

/-- Byte-level aligned `RawVecInner::do_reserve_and_handle` contract parameterized by `arity` and `L`. -/
@[expose] def rawVecDoReserveBytesSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecDoReserveArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapLayout L oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜arity.argsPre L selfPtr rb.x0 rb.x3 rb.x4 ∧ L.ValidPow2 ∧ L.elemSize * newCap ≤ maxReq ∧
      L.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
    RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun rb _ =>
    let newCap := rawVecGrowCapLayout L oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64, RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)
#derive_abi_frames rawVecDoReserveBytesSpec

/-- Byte-level aligned `RawVecInner::grow_exact` contract parameterized by `arity` and `L`. -/
@[expose] def rawVecGrowExactBytesSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    ⌜arity.argsPre L selfPtr newCap rb.x0 rb.x1 rb.x2 rb.x3 ∧ L.ValidPow2 ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
      L.elemSize * newCap ≤ maxReq ∧ L.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
    RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun _ rb' => ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗
    RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr newCap newPtr bs maxReq ∗ ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)
#derive_abi_frames rawVecGrowExactBytesSpec

/-- Byte-level aligned `RawVec<T>::grow_one` contract parameterized by `L`. -/
@[expose] def rawVecGrowOneBytesSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (L : RawVecLayout) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (b : B) (frameStack : Nat := 112)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowOneCap L.minCap oldCap
    ⌜rb.x0 = selfPtr ∧ L.ValidPow2 ∧ L.elemSize * newCap ≤ maxReq ∧
      L.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
    RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun _ _ =>
    let newCap := Pure.rawVecGrowOneCap L.minCap oldCap
    ∃ₛ newPtr : BitVec 64, RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)
#derive_abi_frames rawVecGrowOneBytesSpec

/-! ## 5. Uniform `[SplitElemRep T]` Target `RawVec` Contracts -/

/-- Uniform `[SplitElemRep T]` `RawVecInner::finish_grow` contract parameterized by `arity`. -/
@[expose] def rawVecFinishGrowSpec {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity) (selfPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (xs : List T) (b : B) (frameStack : Nat := 64)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    ⌜arity.argsPre r.layout selfPtr newCap rb.x0 rb.x1 rb.x2 rb.x3 ∧ rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧
      rb.x8.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧ r.layout.elemSize * newCap ≤ maxReq ∧
      r.layout.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b r.layout.elemAlign r.layout.elemSize oldCap newCap⌝ ∗
    ptsToUninit rb.x8 24 ∗ RustSplitRawVecAt ops.Block selfPtr oldCap oldPtr xs maxReq ∗ ops.Heap b
  post := fun rb _ => ∃ₛ newPtr : BitVec 64,
    ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full newPtr ∗
    ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 (r.layout.elemSize * newCap)) ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    RustSplitVecBufOwn ops.Block newCap newPtr xs maxReq ∗ ops.Heap (ops.afterGrow b r.layout.elemSize oldCap newCap)
#derive_abi_frames rawVecFinishGrowSpec

/-- Uniform `[SplitElemRep T]` `RawVecInner::do_reserve_and_handle` contract parameterized by `arity`. -/
@[expose] def rawVecDoReserveSpec {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecDoReserveArity) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (xs : List T) (b : B) (frameStack : Nat := 112)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapLayout r.layout oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜arity.argsPre r.layout selfPtr rb.x0 rb.x3 rb.x4 ∧ r.layout.elemSize * newCap ≤ maxReq ∧
      r.layout.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b r.layout.elemAlign r.layout.elemSize oldCap newCap⌝ ∗
    RustSplitRawVecAt ops.Block selfPtr oldCap oldPtr xs maxReq ∗ ops.Heap b
  post := fun rb _ =>
    let newCap := rawVecGrowCapLayout r.layout oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64, RustSplitRawVecAt ops.Block selfPtr newCap newPtr xs maxReq ∗
      ops.Heap (ops.afterGrow b r.layout.elemSize oldCap newCap)
#derive_abi_frames rawVecDoReserveSpec

/-- Uniform `[SplitElemRep T]` `RawVecInner::grow_exact` contract. -/
@[expose] def rawVecGrowExactAlignedSpec {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity := .args2) (selfPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (xs : List T) (b : B) (frameStack : Nat := 112)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    ⌜arity.argsPre r.layout selfPtr newCap rb.x0 rb.x1 rb.x2 rb.x3 ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
      r.layout.elemSize * newCap ≤ maxReq ∧ r.layout.elemSize * newCap ≤ 2 ^ 62 ∧
      ops.CanGrow b r.layout.elemAlign r.layout.elemSize oldCap newCap⌝ ∗
    RustSplitRawVecAt ops.Block selfPtr oldCap oldPtr xs maxReq ∗ ops.Heap b
  post := fun _ rb' => ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗
    RustSplitRawVecAt ops.Block selfPtr newCap newPtr xs maxReq ∗ ops.Heap (ops.afterGrow b r.layout.elemSize oldCap newCap)
#derive_abi_frames rawVecGrowExactAlignedSpec

/-- Uniform `[SplitElemRep T]` `RawVecInner::try_allocate_in` (`AllocInit::Uninitialized`) contract. -/
@[expose] def rawVecTryAllocSpec {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecTryAllocArity) (cap : Nat) (b : B)
    (frameStack : Nat := 64) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + ops.allocStackNeed
  pre := fun rb =>
    let req := r.layout.elemSize * cap
    ⌜arity.argsPre r.layout cap rb.x0 rb.x1 rb.x2 rb.x3 ∧ rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧
      rb.x8.toNat + 24 ≤ 2 ^ 64 ∧ req ≤ maxReq ∧ req ≤ 2 ^ 62 ∧ (0 < cap → ops.CanAlloc b req r.layout.elemAlign)⌝ ∗
    ptsToUninit rb.x8 24 ∗ ops.Heap b
  post := fun rb _ =>
    let req := r.layout.elemSize * cap
    ∃ₛ ptr : BitVec 64, ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0)⌝ ∗
      ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.x8 + 16#64) .full ptr ∗ RustSplitVecBufOwn (T := T) ops.Block cap ptr [] maxReq ∗
      ops.Heap (if 0 < cap then ops.afterAlloc b req else b)
#derive_abi_frames rawVecTryAllocSpec

/-- Uniform `[SplitElemRep T]` `RawVec<T>::grow_one` contract for any `Copy` or `Drop` element type. -/
@[expose] def rawVecGrowOneSpec {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List T) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowOneCap r.layout.minCap oldCap
    ⌜rb.x0 = selfPtr ∧ r.layout.elemSize * newCap ≤ maxReq ∧ r.layout.elemSize * newCap ≤ 2 ^ 62 ∧
      ops.CanGrow b r.layout.elemAlign r.layout.elemSize oldCap newCap⌝ ∗
    RustSplitRawVecAt ops.Block selfPtr oldCap oldPtr xs maxReq ∗ ops.Heap b
  post := fun _ _ =>
    let newCap := Pure.rawVecGrowOneCap r.layout.minCap oldCap
    ∃ₛ newPtr : BitVec 64, RustSplitRawVecAt ops.Block selfPtr newCap newPtr xs maxReq ∗
      ops.Heap (ops.afterGrow b r.layout.elemSize oldCap newCap)
#derive_abi_frames rawVecGrowOneSpec

/-- Uniform `[SplitElemRep T]` `drop_in_place<Vec<T>>` contract parameterized by per-element drop
    pool transition `afterElemDrop` and stack budget `dropStackNeed` (covers both `Copy` and `Drop`). -/
@[expose] def rawVecDropSpec {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (afterElemDrop : B → T → B) (dropStackNeed : Nat)
    (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T) (b : B)
    (frameStack : Nat := 64) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max dropStackNeed ops.deallocStackNeed
  pre := fun rb => ⌜rb.x0 = vecPtr⌝ ∗ RustSplitVecAtPtr ops.Block vecPtr cap ptr xs maxReq ∗ ops.Heap b
  post := fun _ _ =>
    let b1 := DropElemStep.afterList afterElemDrop b xs
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
    ops.Heap (if cap = 0 then b1 else ops.afterDealloc b1 (r.layout.elemSize * cap))
#derive_abi_frames rawVecDropSpec

/-! ## 6. Generic Byte-to-`SplitElemRep` Lift Theorems & `DropAtomContract` Bridge -/

private theorem wand2_mp {α β : Sort _} (a : α) (b : β) (P Q : α → β → SepProp) :
    (P a b ∗ (∀ₛ x y, P x y -∗ Q x y)) ⊢ Q a b :=
  Entails.trans (sepConj_mono_right _ (Entails.trans (sepForall_elim _ a) (sepForall_elim _ b)))
    (sepImp_mp_symm _ _)

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h => Reaches.mono_pre (by sep_perm) (hk h))

private theorem reaches_exists_4th {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ Φ x ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x, Φ x) ∗ rest) post := by
  refine Reaches.mono_pre (P' := (∃ₛ x, Φ x) ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x)

private theorem rustSplitRawVecAt_relocate_wand {T : Type} [r : SplitElemRep T]
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (cap : Nat) (ptr : BitVec 64) (xs : List T) (maxReq : Nat) :
    RustSplitRawVecAt block selfPtr cap ptr xs maxReq ⊢
      ∃ₛ bs : List (BitVec 8), ⌜bs.length = r.layout.elemSize * xs.length⌝ ∗
        RustRawVecAtAligned block r.layout.elemAlign r.layout.elemSize selfPtr cap ptr bs maxReq ∗
        (∀ₛ newCap newPtr,
          RustRawVecAtAligned block r.layout.elemAlign r.layout.elemSize selfPtr newCap newPtr bs maxReq -∗
          RustSplitRawVecAt block selfPtr newCap newPtr xs maxReq) := by
  unfold RustSplitRawVecAt RustRawVecAtAligned
  refine pure_sepConj_elim_left fun hself => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (rustSplitVecBufOwn_relocate_wand block cap ptr xs maxReq))) ?_
  rw [← sepConj_assoc, sepConj_comm, sepExists_sepConj_left]
  refine sepExists_elim fun bs => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hlen => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine pure_sepConj_intro_left hlen ?_
  have h1 : (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
      RustVecBufOwnAligned block r.layout.elemAlign r.layout.elemSize cap ptr bs maxReq) ⊢
      (⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
       ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
       RustVecBufOwnAligned block r.layout.elemAlign r.layout.elemSize cap ptr bs maxReq) :=
    pure_sepConj_intro_left hself Entails.rfl
  refine Entails.trans (by sep_perm) (sepConj_mono h1 ?_)
  refine sepForall_intro fun newCap => sepForall_intro fun newPtr => sepImp_intro ?_
  exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (wand2_mp newCap newPtr
      (fun nc np => RustVecBufOwnAligned block r.layout.elemAlign r.layout.elemSize nc np bs maxReq)
      (fun nc np => RustSplitVecBufOwn block nc np xs maxReq)))))

private theorem lift_rawVec_bytes {T : Type} [r : SplitElemRep T]
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} {entry : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List T)
    (maxReq stackNeed : Nat) (preExtra : MachineRegs → SepProp) (postExtra : MachineRegs → MachineRegs → BitVec 64 → SepProp)
    (newCapFn : MachineRegs → Nat) (hpreP hpreBytesP : MachineRegs → Prop) (himp : ∀ rb, hpreP rb → hpreBytesP rb)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜hpreBytesP rb⌝ ∗
          RustRawVecAtAligned block r.layout.elemAlign r.layout.elemSize selfPtr oldCap oldPtr bs maxReq ∗ preExtra rb
        post := fun rb rb' => ∃ₛ newPtr : BitVec 64,
          RustRawVecAtAligned block r.layout.elemAlign r.layout.elemSize selfPtr (newCapFn rb) newPtr bs maxReq ∗
          postExtra rb rb' newPtr }) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => ⌜hpreP rb⌝ ∗ RustSplitRawVecAt block selfPtr oldCap oldPtr xs maxReq ∗ preExtra rb
        post := fun rb rb' => ∃ₛ newPtr : BitVec 64,
          RustSplitRawVecAt block selfPtr (newCapFn rb) newPtr xs maxReq ∗ postExtra rb rb' newPtr } := by
  intro rb cap hsp hcap; dsimp only []
  refine reaches_pure_4th fun hp => ?_
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (rustSplitRawVecAt_relocate_wand block selfPtr oldCap oldPtr xs maxReq))))) ?_
  refine reaches_exists_4th fun bs => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
    ⌜bs.length = r.layout.elemSize * xs.length⌝ ∗
    (RustRawVecAtAligned block r.layout.elemAlign r.layout.elemSize selfPtr oldCap oldPtr bs maxReq ∗
     (∀ₛ nc np, RustRawVecAtAligned block r.layout.elemAlign r.layout.elemSize selfPtr nc np bs maxReq -∗
       RustSplitRawVecAt block selfPtr nc np xs maxReq) ∗ preExtra rb)) (by sep_perm) ?_
  refine reaches_pure_4th fun _ => ?_
  have hrun := (hbase bs).frame
    (∀ₛ nc np, RustRawVecAtAligned block r.layout.elemAlign r.layout.elemSize selfPtr nc np bs maxReq -∗
      RustSplitRawVecAt block selfPtr nc np xs maxReq) rb cap hsp hcap
  dsimp only [AbiSpec.frame] at hrun
  refine Reaches.conseq ?_ (fun _ => ?_) hrun
  · exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left (himp rb hp) Entails.rfl)))))
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [sepExists_sepConj_left]
    exact sepExists_mono fun newPtr => Entails.trans (by sep_perm)
      (sepConj_mono_left _ (wand2_mp (newCapFn rb) newPtr
        (fun nc np => RustRawVecAtAligned block r.layout.elemAlign r.layout.elemSize selfPtr nc np bs maxReq)
        (fun nc np => RustSplitRawVecAt block selfPtr nc np xs maxReq)))

/-- Lift any byte-level `rawVecFinishGrowBytesSpec` proof uniformly to ANY `[SplitElemRep T]`. -/
theorem rawVecFinishGrow_of_bytes {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl)
    (arity : RawVecFinishGrowArity) (L : RawVecLayout) (hL : r.layout = L) (selfPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (xs : List T) (b : B) (frameStack : Nat := 64) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entry ctx
      (rawVecFinishGrowBytesSpec ops arity L selfPtr oldPtr oldCap newCap bs b frameStack maxReq)) :
    AbiCallOk onExit entry ctx (rawVecFinishGrowSpec ops arity selfPtr oldPtr oldCap newCap xs b frameStack maxReq) := by
  subst hL; intro rb cap hsp hcap; dsimp only [rawVecFinishGrowSpec]
  refine reaches_pure_4th fun ⟨hargs, hx8nz, hx8al, hx8b, h1, hole, hmr, h62, hcan⟩ => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
    ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    (RustSplitVecBufOwn ops.Block oldCap oldPtr xs maxReq ∗ ptsToUninit rb.x8 24 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ ops.Heap b))
    (by unfold RustSplitRawVecAt; sep_perm) ?_
  refine reaches_pure_4th fun hself => Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_left _ (rustSplitVecBufOwn_relocate_wand ops.Block oldCap oldPtr xs maxReq))))) ?_
  refine reaches_exists_4th fun bs => Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
    ⌜bs.length = r.layout.elemSize * xs.length⌝ ∗
    (RustVecBufOwnAligned ops.Block r.layout.elemAlign r.layout.elemSize oldCap oldPtr bs maxReq ∗
     (∀ₛ nc np, RustVecBufOwnAligned ops.Block r.layout.elemAlign r.layout.elemSize nc np bs maxReq -∗
       RustSplitVecBufOwn ops.Block nc np xs maxReq) ∗ ptsToUninit rb.x8 24 ∗
     ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ ops.Heap b)) (by sep_perm) ?_
  refine reaches_pure_4th fun _ => ?_
  have hrun := (hbase bs).frame
    (∀ₛ nc np, RustVecBufOwnAligned ops.Block r.layout.elemAlign r.layout.elemSize nc np bs maxReq -∗
      RustSplitVecBufOwn ops.Block nc np xs maxReq) rb cap hsp hcap
  dsimp only [AbiSpec.frame, rawVecFinishGrowBytesSpec] at hrun
  refine Reaches.conseq ?_ (fun _ => ?_) hrun
  · unfold RustRawVecAtAligned
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (pure_sepConj_intro_left (And.intro hargs (And.intro hx8nz (And.intro hx8al
        (And.intro hx8b (And.intro r.valid (And.intro h1 (And.intro hole (And.intro hmr (And.intro h62 hcan)))))))))
        (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hself Entails.rfl))))))))
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [sepExists_sepConj_left]
    exact sepExists_mono fun newPtr => Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (wand2_mp newCap newPtr
          (fun nc np => RustVecBufOwnAligned ops.Block r.layout.elemAlign r.layout.elemSize nc np bs maxReq)
          (fun nc np => RustSplitVecBufOwn ops.Block nc np xs maxReq))))))))

/-- Lift any byte-level `rawVecDoReserveBytesSpec` proof uniformly to ANY `[SplitElemRep T]`. -/
theorem rawVecDoReserve_of_bytes {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl)
    (arity : RawVecDoReserveArity) (L : RawVecLayout) (hL : r.layout = L) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (xs : List T) (b : B) (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entry ctx
      (rawVecDoReserveBytesSpec ops arity L selfPtr oldPtr oldCap bs b frameStack maxReq)) :
    AbiCallOk onExit entry ctx (rawVecDoReserveSpec ops arity selfPtr oldPtr oldCap xs b frameStack maxReq) := by
  subst hL
  exact lift_rawVec_bytes ops.Block selfPtr oldPtr oldCap xs maxReq (frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed)
    (fun _ => ops.Heap b)
    (fun rb _ _ => ops.Heap (ops.afterGrow b r.layout.elemSize oldCap (rawVecGrowCapLayout r.layout oldCap (rb.x1.toNat + rb.x2.toNat))))
    (fun rb => rawVecGrowCapLayout r.layout oldCap (rb.x1.toNat + rb.x2.toNat)) _ _ (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, r.valid, h2, h3, h4⟩) hbase

/-- Lift any byte-level `rawVecGrowExactBytesSpec` proof uniformly to ANY `[SplitElemRep T]`. -/
theorem rawVecGrowExact_of_bytes {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl)
    (arity : RawVecFinishGrowArity := .args2) (L : RawVecLayout) (hL : r.layout = L) (selfPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (xs : List T) (b : B) (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entry ctx
      (rawVecGrowExactBytesSpec ops arity L selfPtr oldPtr oldCap newCap bs b frameStack maxReq)) :
    AbiCallOk onExit entry ctx (rawVecGrowExactAlignedSpec ops arity selfPtr oldPtr oldCap newCap xs b frameStack maxReq) := by
  subst hL
  have hbase' : ∀ bs : List (BitVec 8), AbiCallOk onExit entry ctx
      { stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
        pre := (rawVecGrowExactBytesSpec ops arity r.layout selfPtr oldPtr oldCap newCap bs b frameStack maxReq).pre
        post := fun _ rb' => ∃ₛ newPtr : BitVec 64,
          RustRawVecAtAligned ops.Block r.layout.elemAlign r.layout.elemSize selfPtr newCap newPtr bs maxReq ∗
          (⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗ ops.Heap (ops.afterGrow b r.layout.elemSize oldCap newCap)) } :=
    fun bs => AbiCallOk.conseq (spec := rawVecGrowExactBytesSpec ops arity r.layout selfPtr oldPtr oldCap newCap bs b frameStack maxReq)
      (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => sepExists_mono fun _ => by sep_perm) (hbase bs)
  have hlifted := lift_rawVec_bytes ops.Block selfPtr oldPtr oldCap xs maxReq (frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed)
    (fun _ => ops.Heap b) (fun _ rb' _ => ⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗ ops.Heap (ops.afterGrow b r.layout.elemSize oldCap newCap))
    (fun _ => newCap) (fun rb => arity.argsPre r.layout selfPtr newCap rb.x0 rb.x1 rb.x2 rb.x3 ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
      r.layout.elemSize * newCap ≤ maxReq ∧ r.layout.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b r.layout.elemAlign r.layout.elemSize oldCap newCap)
    _ (fun _ ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, r.valid, h2, h3, h4, h5, h6⟩) hbase'
  apply AbiCallOk.conseq _ _ _ hlifted
  · exact Nat.le_refl _
  · intro _; exact Entails.rfl
  · intro _ _; dsimp only [rawVecGrowExactAlignedSpec]; exact sepExists_mono fun _ => by sep_perm

/-- Lift any byte-level `rawVecGrowOneBytesSpec` proof uniformly to ANY `[SplitElemRep T]`. -/
theorem rawVecGrowOne_of_bytes {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl)
    (L : RawVecLayout) (hL : r.layout = L) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List T) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hbase : ∀ bs : List (BitVec 8), AbiCallOk onExit entry ctx
      (rawVecGrowOneBytesSpec ops L selfPtr oldPtr oldCap bs b frameStack maxReq)) :
    AbiCallOk onExit entry ctx (rawVecGrowOneSpec ops selfPtr oldPtr oldCap xs b frameStack maxReq) := by
  subst hL
  exact lift_rawVec_bytes ops.Block selfPtr oldPtr oldCap xs maxReq (frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed)
    (fun _ => ops.Heap b) (fun _ _ _ => ops.Heap (ops.afterGrow b r.layout.elemSize oldCap (Pure.rawVecGrowOneCap r.layout.minCap oldCap)))
    (fun _ => Pure.rawVecGrowOneCap r.layout.minCap oldCap) _ _ (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, r.valid, h2, h3, h4⟩) hbase

/-- Package a `rawVecDropSpec` proof into `DropAtomContract 24` over `∃ₛ b, ops.Heap b`. -/
theorem rawVecDropSpec_to_dropAtomContract {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} (ops : AlignedRawVecPoolOps B onExit pl) (afterElemDrop : B → T → B)
    (dropStackNeed : Nat) (dropPc : BitVec 64) (frameStack : Nat := 64) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hdrop : ∀ (b : B) (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T),
      AbiCallOk onExit dropPc ctx (rawVecDropSpec ops afterElemDrop dropStackNeed vecPtr cap ptr xs b frameStack maxReq)) :
    DropAtomContract 24 (fun vecPtr xs => RustSplitVecAt (T := T) ops.Block vecPtr xs maxReq)
      onExit ctx dropPc (∃ₛ b : B, ops.Heap b) (frameStack + Nat.max dropStackNeed ops.deallocStackNeed) where
  call_ok vecPtr xs := by
    intro rb cap hsp hcap; dsimp only [RustSplitVecAt]
    refine reaches_pure_4th fun hx0 => reaches_exists_4th fun vcap => reaches_exists_4th fun vptr => ?_
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (∃ₛ b : B, ops.Heap b) ∗ RustSplitVecAtPtr ops.Block vecPtr vcap vptr xs maxReq) (by sep_perm) ?_
    refine reaches_exists_4th fun b => ?_
    have hrun := hdrop b vecPtr vcap vptr xs rb cap hsp hcap; dsimp only [rawVecDropSpec] at hrun
    refine Reaches.bupd_post (Reaches.conseq ?_ (fun _ => ?_) hrun)
    · exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hx0 Entails.rfl))))
    · refine Entails.trans ?_ (bupd_frame_l _ _); refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb')); refine Entails.trans ?_ (bupd_frame_l _ _)
      refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
      refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _)); refine sepConj_mono_right _ ?_
      let b1 := DropElemStep.afterList afterElemDrop b xs
      let bEnd := if vcap = 0 then b1 else ops.afterDealloc b1 (r.layout.elemSize * vcap)
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono
        (ptsToU64_triple_reclaim_uninit vecPtr (BitVec.ofNat 64 vcap) vptr (BitVec.ofNat 64 xs.length))
        (sepExists_intro ops.Heap bEnd)) (bupd_frame_r _ _))

end VerifiedLibraries.RustStd

end
