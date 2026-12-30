/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Alloc.AlignedPoolOps

/-!
# ProofLib V5 `VecAuto` Core Infrastructure (`VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.Core`)

Uniform, zero-TCB infrastructure for signature-adaptive ProofLib V5 verification of monomorphized
Rust `RawVecInner` / `RawVec<T>` / `drop_glue<Vec<T>>` machine-code atoms:
1. **`AtomId`-keyed registry (`RawVecAtomKind`, `RawVecAtomEntry`, `RawVecAtomBundle`)**: keys
   atoms strictly by `AtomId` (never by demangled symbol strings) so LLVM `MergeFunctions` aliases
   and `--icf=all` folded atoms compose uniformly.
2. **Allocator & dead-callee `Arm64ExtCallee` builders**: one-line V5 external callee wrappers for
   `AlignedRawVecPoolOps` (`__rust_alloc`, `__rust_realloc`, `__rust_dealloc`,
   `__rust_no_alloc_shim_is_unstable_v2`), `finish_grow` (`x8`-first `CallSig.sret`),
   `RawVecInner::grow_amortized`, `RawVecInner::deallocate`, `DropElemStep`, no-op drop hooks, and
   vacuous `⌜False⌝`-precondition dead callees (`Arm64ExtCallee.ofDead`).
3. **Kernel-checked `BitVec 64` / `RawVecLayout` / overflow arithmetic lemmas**: covers pow2 shifts,
   `umulh` overflow checks, non-pow2 shift-add/mul byte-size computations, `minCap` 1/2/3-way
   selection (`8`/`4`/`1`), and `csel`/`csinc` capacity growth (zero `bv_decide`).
4. **`V4Fn` structural inspection & tactic helpers**: pure `inspectV4Fn` classifier and reusable
   `TacticM` helpers for signature-adaptive V5 stepping and arithmetic closure.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.VecAuto

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd

/-! ## 1. `AtomId`-Keyed Registry (ICF- & `MergeFunctions`-Safe) -/

/-- Semantic role of a monomorphized `RawVec` / `Vec` machine-code atom. -/
inductive RawVecAtomKind where
  | finishGrow (arity : RawVecFinishGrowArity)
  | doReserve (arity : RawVecDoReserveArity)
  | reserveExact (arity : RawVecDoReserveArity)
  | growExact (arity : RawVecFinishGrowArity)
  | growOne
  | tryAlloc (arity : RawVecTryAllocArity)
  | rawVecDealloc
  | rawVecDrop
  | vecDrop
  | elemDrop
  deriving DecidableEq, Repr

/-- Single `AtomId`-keyed entry in a `RawVecAtomBundle`. -/
structure RawVecAtomEntry where
  id : AtomId
  kind : RawVecAtomKind
  frameStack : Nat := 64
  deriving DecidableEq, Repr

/-- Collection of `RawVec` / `Vec` atoms indexed strictly by `AtomId` (never by symbol name). -/
structure RawVecAtomBundle where
  entries : List RawVecAtomEntry := []
  deriving DecidableEq, Repr

@[expose] def RawVecAtomBundle.empty : RawVecAtomBundle := ⟨[]⟩

@[expose] def RawVecAtomBundle.findById? (b : RawVecAtomBundle) (id : AtomId) : Option RawVecAtomEntry :=
  b.entries.find? (fun e => e.id == id)

@[expose] def RawVecAtomBundle.hasId (b : RawVecAtomBundle) (id : AtomId) : Bool :=
  (b.findById? id).isSome

@[expose] def RawVecAtomBundle.add (b : RawVecAtomBundle) (e : RawVecAtomEntry) : RawVecAtomBundle :=
  if b.hasId e.id then b else ⟨b.entries ++ [e]⟩

@[expose] def RawVecAtomBundle.merge (b₁ b₂ : RawVecAtomBundle) : RawVecAtomBundle :=
  b₂.entries.foldl RawVecAtomBundle.add b₁

@[expose] def RawVecAtomBundle.entriesOfKind (b : RawVecAtomBundle) (k : RawVecAtomKind) : List RawVecAtomEntry :=
  b.entries.filter (fun e => e.kind == k)

@[expose] def RawVecAtomBundle.atomIds (b : RawVecAtomBundle) : List AtomId :=
  b.entries.map (·.id)

/-! ## 2. Additional Uniform `RawVecInner` Specs (`grow_amortized`, `deallocate`, `reserve_exact`) -/

/-- Byte-level `RawVecInner::grow_amortized(self, len, add, align, size)` contract returning
    `0xffff_ffff_ffff_ffff#64` (`Ok(())` sentinel in `-Os` builds). -/
@[expose] def rawVecGrowAmortizedBytesSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecDoReserveArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapLayout L oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜arity.argsPre L selfPtr rb.x0 rb.x3 rb.x4 ∧ L.ValidPow2 ∧ L.elemSize * newCap ≤ maxReq ∧
      L.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
    RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun rb rb' =>
    let newCap := rawVecGrowCapLayout L oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64, ⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗
      RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)
#derive_abi_frames rawVecGrowAmortizedBytesSpec

/-- Byte-level `RawVecInner::reserve_exact(self, len, add, [align, size])` contract:
    no-op when `add ≤ cap - len`; otherwise grows to exact capacity `len + add`. -/
@[expose] def rawVecReserveExactBytesSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecDoReserveArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (fixedAdd? : Option Nat := none) (frameStack : Nat := 112)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let addN := fixedAdd?.getD rb.x2.toNat
    let reqCap := rb.x1.toNat + addN
    let newCap := Nat.max oldCap reqCap
    ⌜arity.argsPre L selfPtr rb.x0 rb.x3 rb.x4 ∧ L.ValidPow2 ∧
      rb.x1.toNat ≤ oldCap ∧ L.elemSize * newCap ≤ maxReq ∧ L.elemSize * newCap ≤ 2 ^ 62 ∧
      (oldCap < reqCap → ops.CanGrow b L.elemAlign L.elemSize oldCap reqCap)⌝ ∗
    RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun rb _ =>
    let addN := fixedAdd?.getD rb.x2.toNat
    let reqCap := rb.x1.toNat + addN
    let newCap := Nat.max oldCap reqCap
    ∃ₛ newPtr : BitVec 64,
      RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (if oldCap < reqCap then ops.afterGrow b L.elemSize oldCap reqCap else b)
#derive_abi_frames rawVecReserveExactBytesSpec

/-- Byte-level `RawVecInner::deallocate(self, align, size)` contract freeing a `RawVec` buffer
    when `cap > 0` (leaving the 16-byte `[cap, ptr]` header live). -/
@[expose] def rawVecDeallocateInnerSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (L : RawVecLayout)
    (selfPtr ptr : BitVec 64) (cap : Nat) (b : B) (frameStack : Nat := 32) : AbiSpec where
  stackNeed := frameStack + ops.deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 L.elemAlign ∧ rb.x2 = BitVec.ofNat 64 L.elemSize ∧
      L.ValidPow2 ∧ L.elemSize * cap ≤ 2 ^ 62⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
    (if 0 < cap then ptsToUninit ptr (L.elemSize * cap) ∗ ops.Block ptr (L.elemSize * cap) else emp) ∗
    ops.Heap b
  post := fun _ _ =>
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
    ops.Heap (if cap = 0 then b else ops.afterDealloc b (L.elemSize * cap))
#derive_abi_frames rawVecDeallocateInnerSpec

/-- Byte-level `RawVec<T>::drop(self)` contract (1-arg `x0 = self`, freeing buffer when `cap > 0`). -/
@[expose] def rawVecDropOnlySpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (L : RawVecLayout)
    (selfPtr ptr : BitVec 64) (cap : Nat) (b : B) (frameStack : Nat := 32) : AbiSpec where
  stackNeed := frameStack + ops.deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ L.ValidPow2 ∧ L.elemSize * cap ≤ 2 ^ 62⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
    (if 0 < cap then ptsToUninit ptr (L.elemSize * cap) ∗ ops.Block ptr (L.elemSize * cap) else emp) ∗
    ops.Heap b
  post := fun _ _ =>
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
    ops.Heap (if cap = 0 then b else ops.afterDealloc b (L.elemSize * cap))
#derive_abi_frames rawVecDropOnlySpec

/-- No-op 1-arg drop hook (`Vec<Copy>::drop` when emitted out-of-line as a 1-instruction `ret`). -/
@[expose] def noopDropAbiSpec (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post _ _ := emp
#derive_abi_frames noopDropAbiSpec

/-! ## 3. Uniform ProofLib V5 `Arm64ExtCallee` Builders -/

/-- Any dead/unreachable callee (`handle_error`, unused `__rust_alloc_zeroed`, panic paths)
    trivially satisfies a `⌜False⌝`-precondition `AbiCallOk` at any address with zero code requirements. -/
theorem abiCallOk_dead {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp}
    {flavor : AbiFlavor} (sn : Nat := 0) :
    AbiCallOk onExit addr ctx
      { stackNeed := sn, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap _ _
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
  exact Reaches.pure_left False.elim

/-- Build a vacuous `Arm64ExtCallee` for any unreachable error/panic/cold callee (`stackNeed := 0`). -/
@[expose, reducible] def deadExtCallee {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {flavor : AbiFlavor}
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat) (addr : BitVec 64)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by first | rfl | decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtCallee onExit ctx ccTable flavor :=
  Arm64ExtCallee.ofAbiCallOk sym ccId nArgs nRets addr
    (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (abiCallOk_dead 0) hCc hA hR

/-- Build an `Arm64ExtCallee` for `___rust_no_alloc_shim_is_unstable_v2` from `AlignedRawVecPoolOps`. -/
@[expose, reducible] def rustNoAllocShimCallee {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (ops : AlignedRawVecPoolOps B onExit pl) (hCtx : ctx ⊢ ops.Ctx)
    (sym : SymId) (ccId : CallConvId)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 0 0 0 0 false) := by first | rfl | decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 0 0
    (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx hCtx ops.no_alloc_shim_ok) hCc

/-- Build an `Arm64ExtCallee` for `___rust_alloc(size, align)` from `AlignedRawVecPoolOps`. -/
@[expose, reducible] def rustAllocCallee {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (ops : AlignedRawVecPoolOps B onExit pl) (hCtx : ctx ⊢ ops.Ctx) (b : B)
    (sym : SymId) (ccId : CallConvId)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 2 1 0 0 false) := by first | rfl | decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 2 1
    (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
    (fun xs => match xs with
      | [sz, al] =>
          ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ 2 ^ 62 ∧ IsPow2Align al.toNat ∧
            al.toNat ≤ sz.toNat ∧ ops.CanAlloc b sz.toNat al.toNat⌝ ∗ ops.Heap b
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sz, al], [ptr] =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % al.toNat = 0 ∧
            ptr.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr sz.toNat ∗ ops.Block ptr sz.toNat ∗ ops.Heap (ops.afterAlloc b sz.toNat)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx hCtx (ops.rust_alloc_ok b)) hCc

/-- Build an `Arm64ExtCallee` for `___rust_realloc(oldPtr, oldReq, align, newReq)` from `AlignedRawVecPoolOps`. -/
@[expose, reducible] def rustReallocCallee {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (ops : AlignedRawVecPoolOps B onExit pl) (hCtx : ctx ⊢ ops.Ctx)
    (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (b : B)
    (sym : SymId) (ccId : CallConvId)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 4 1 0 0 false) := by first | rfl | decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 4 1
    (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
    (fun xs => match xs with
      | [p0, r0, al, r1] =>
          ⌜p0 = oldPtr ∧ r0.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧ IsPow2Align al.toNat ∧
            al.toNat ≤ r1.toNat ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ r1.toNat ∧
            r1.toNat ≤ 2 ^ 62 ∧ ops.CanRealloc b oldReq r1.toNat al.toNat⌝ ∗
          ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ops.Block oldPtr oldReq ∗ ops.Heap b
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, _, al, r1], [ptr] =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % al.toNat = 0 ∧
            ptr.toNat + r1.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + r1.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (r1.toNat - bs.length) ∗
          ops.Block ptr r1.toNat ∗ ops.Heap (ops.afterRealloc b oldReq r1.toNat)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx hCtx (ops.rust_realloc_ok oldPtr bs oldReq b)) hCc

/-- Build an `Arm64ExtCallee` for `___rust_dealloc(ptr, size, align)` at fixed `(b, ptr, size, align)`. -/
@[expose, reducible] def rustDeallocLoopCallee {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (ops : AlignedRawVecPoolOps B onExit pl) (hCtx : ctx ⊢ ops.Ctx)
    (sym : SymId) (ccId : CallConvId) (size align : Nat) (b : B) (ptr : BitVec 64)
    (hpos : 0 < size) (hal : IsPow2Align align) (hle : align ≤ size)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 3 0 0 0 false) := by first | rfl | decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 3 0
    (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
    (fun xs => match xs with
      | [p, sz, al] =>
          ⌜p = ptr ∧ sz = BitVec.ofNat 64 size ∧ al = BitVec.ofNat 64 align ∧
            0 < size ∧ IsPow2Align align ∧ align ≤ size⌝ ∗
          ptsToUninit ptr size ∗ ops.Block ptr size ∗ ops.Heap b
      | _ => ⌜False⌝)
    (fun _ _ => ops.Heap (ops.afterDealloc b size))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (AbiCallOk.mono_ctx hCtx (ops.rust_dealloc_ok b ptr size align hpos hal hle)) hCc

private theorem finishGrowSret_pre_pack {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (L : RawVecLayout)
    (selfPtr oldPtr sretPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    {P1 P2 : Prop} :
    (⌜P1 ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ P2⌝ ∗
      ptsToUninit sretPtr 24 ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
      RustVecBufOwnAligned ops.Block L.elemAlign L.elemSize oldCap oldPtr bs maxReq ∗ ops.Heap b) ⊢
    (⌜P1 ∧ P2⌝ ∗ ptsToUninit sretPtr 24 ∗
      RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b) :=
  pure_sepConj_elim_left fun ⟨h1, hp1, hp2, hp3, h2⟩ =>
    pure_sepConj_intro_left ⟨h1, h2⟩
      (Entails.trans (Q := ptsToUninit sretPtr 24 ∗
        ((ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          RustVecBufOwnAligned ops.Block L.elemAlign L.elemSize oldCap oldPtr bs maxReq) ∗ ops.Heap b))
        (by sep_perm)
        (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hp1, hp2, hp3⟩ Entails.rfl))))

/-- Shared `finish_grow` `sret` precondition body parameterized by `newCap`. -/
@[expose, reducible] def finishGrowSretPre {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (sretPtr : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  ⌜(arity.argsPre L selfPtr newCap (xs.getD 0 0#64) (xs.getD 1 0#64) (xs.getD 2 0#64) (xs.getD 3 0#64) ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64) ∧
    selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
    (L.ValidPow2 ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧ L.elemSize * newCap ≤ maxReq ∧
      L.elemSize * newCap ≤ 2 ^ 62 ∧ ops.CanGrow b L.elemAlign L.elemSize oldCap newCap)⌝ ∗
  ptsToUninit sretPtr 24 ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
  ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
  RustVecBufOwnAligned ops.Block L.elemAlign L.elemSize oldCap oldPtr bs maxReq ∗ ops.Heap b

/-- Shared `finish_grow` `sret` postcondition body parameterized by `newCap`. -/
@[expose, reducible] def finishGrowSretPost {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (sretPtr : BitVec 64) : SepProp :=
  ∃ₛ newPtr : BitVec 64,
    ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full newPtr ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (L.elemSize * newCap)) ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    RustVecBufOwnAligned ops.Block L.elemAlign L.elemSize newCap newPtr bs maxReq ∗
    ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)

/-- Build an `Arm64ExtCallee` for `RawVecInner::finish_grow` (`x8`-last `aapcs64Sret`, fixed `newCap`). -/
@[expose, reducible] def finishGrowExtCalleeSret {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack maxReq : Nat) (fgAddr : BitVec 64) (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    (hArityArgs : match arity with | .args2 => nArgs = 2 | .args3 => nArgs = 3 | .args4 => nArgs = 4)
    (hFg : AbiCallOk onExit fgAddr ctx
      (rawVecFinishGrowBytesSpec ops arity L selfPtr oldPtr oldCap newCap bs b frameStack maxReq) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64Sret nArgs) := by first | rfl | decide)
    (hA : nArgs ≤ 8 := by omega) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOkSret sym ccId nArgs fgAddr
    (finishGrowSretPre ops arity L selfPtr oldPtr oldCap newCap bs b maxReq)
    (fun sretPtr _ => finishGrowSretPost ops L selfPtr oldPtr oldCap newCap bs b maxReq sretPtr)
    (fun rb => by
      cases arity <;> subst hArityArgs <;>
        dsimp only [finishGrowSretPre, rawVecFinishGrowBytesSpec, RawVecFinishGrowArity.argsPre, aapcs64GprVals,
          List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] <;>
        exact Entails.trans (finishGrowSret_pre_pack ops L selfPtr oldPtr rb.x8 oldCap bs b maxReq)
          (pure_sepConj_elim_left fun ⟨⟨ha, hs1, hs2, hs3⟩, hr⟩ => pure_sepConj_intro_left ⟨ha, hs1, hs2, hs3, hr⟩ Entails.rfl))
    (fun _ _ => Entails.rfl) hFg hCc hA

/-- Runtime-`newCap` `RawVecInner::finish_grow` contract (`newCap := rb.x1.toNat`). -/
@[expose] def rawVecFinishGrowBytesDynSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack : Nat := 64) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb => (rawVecFinishGrowBytesSpec ops arity L selfPtr oldPtr oldCap rb.x1.toNat bs b frameStack maxReq).pre rb
  post := fun rb rb' => (rawVecFinishGrowBytesSpec ops arity L selfPtr oldPtr oldCap rb.x1.toNat bs b frameStack maxReq).post rb rb'

theorem rawVecFinishGrowBytesDynSpec_of_forall {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {fgAddr : BitVec 64} (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack : Nat := 64) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hFg : ∀ newCap : Nat, AbiCallOk onExit fgAddr ctx
      (rawVecFinishGrowBytesSpec ops arity L selfPtr oldPtr oldCap newCap bs b frameStack maxReq) .sysv) :
    AbiCallOk onExit fgAddr ctx (rawVecFinishGrowBytesDynSpec ops arity L selfPtr oldPtr oldCap bs b frameStack maxReq) .sysv :=
  fun rb cap hsp hle => hFg rb.x1.toNat rb cap hsp hle

/-- Runtime-`newCap` `Arm64ExtCallee` for `RawVecInner::finish_grow` (`x8`-last `aapcs64Sret`). -/
@[expose, reducible] def finishGrowExtCalleeSretDyn {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (ops : AlignedRawVecPoolOps B onExit pl) (arity : RawVecFinishGrowArity) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack maxReq : Nat) (fgAddr : BitVec 64) (sym : SymId) (ccId : CallConvId) (nArgs : Nat)
    (hArityArgs : match arity with | .args2 => nArgs = 2 | .args3 => nArgs = 3 | .args4 => nArgs = 4)
    (hFg : ∀ newCap : Nat, AbiCallOk onExit fgAddr ctx
      (rawVecFinishGrowBytesSpec ops arity L selfPtr oldPtr oldCap newCap bs b frameStack maxReq) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64Sret nArgs) := by first | rfl | decide)
    (hA : nArgs ≤ 8 := by omega) : Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOkSret sym ccId nArgs fgAddr
    (fun sretPtr xs => finishGrowSretPre ops arity L selfPtr oldPtr oldCap (xs.getD 1 0#64).toNat bs b maxReq sretPtr xs)
    (fun sretPtr xs => finishGrowSretPost ops L selfPtr oldPtr oldCap (xs.getD 1 0#64).toNat bs b maxReq sretPtr)
    (fun rb => by
      cases arity <;> subst hArityArgs <;>
        dsimp only [finishGrowSretPre, rawVecFinishGrowBytesDynSpec, rawVecFinishGrowBytesSpec,
          RawVecFinishGrowArity.argsPre, aapcs64GprVals, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some] <;>
        exact Entails.trans (finishGrowSret_pre_pack ops L selfPtr oldPtr rb.x8 oldCap bs b maxReq)
          (pure_sepConj_elim_left fun ⟨⟨ha, hs1, hs2, hs3⟩, hr⟩ => pure_sepConj_intro_left ⟨ha, hs1, hs2, hs3, hr⟩ Entails.rfl))
    (fun _ _ => by
      cases arity <;> subst hArityArgs <;>
        dsimp only [finishGrowSretPost, rawVecFinishGrowBytesDynSpec, rawVecFinishGrowBytesSpec,
          aapcs64GprVals, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] <;>
        exact Entails.rfl)
    (rawVecFinishGrowBytesDynSpec_of_forall ops arity L selfPtr oldPtr oldCap bs b frameStack maxReq hFg) hCc hA

/-- Build an `Arm64ExtCallee` for `RawVecInner::grow_amortized(self, len, add, align, size)`
    (called by `-Os` 12-instruction `RawVec<T>::grow_one`). -/
@[expose, reducible] def rawVecGrowAmortizedExtCallee {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    (ops : AlignedRawVecPoolOps B onExit pl) (L : RawVecLayout)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack : Nat) (maxReq : Nat) (gaAddr : BitVec 64)
    (sym : SymId) (ccId : CallConvId)
    (hGa : AbiCallOk onExit gaAddr ctx
      (rawVecGrowAmortizedBytesSpec ops .args5 L selfPtr oldPtr oldCap bs b frameStack maxReq) .sysv)
    (hCc : ccTable.lookup ccId = some (aapcs64CallConv 5 1 0 0 false) := by first | rfl | decide) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk sym ccId 5 1 gaAddr
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4] =>
          let newCap := rawVecGrowCapLayout L oldCap (x1.toNat + x2.toNat)
          ⌜(x0 = selfPtr ∧ x3 = BitVec.ofNat 64 L.elemAlign ∧ x4 = BitVec.ofNat 64 L.elemSize) ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
            L.ValidPow2 ∧ L.elemSize * newCap ≤ maxReq ∧ L.elemSize * newCap ≤ 2 ^ 62 ∧
            ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          RustVecBufOwnAligned ops.Block L.elemAlign L.elemSize oldCap oldPtr bs maxReq ∗ ops.Heap b
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [_, x1, x2, _, _], [r0] =>
          let newCap := rawVecGrowCapLayout L oldCap (x1.toNat + x2.toNat)
          ∃ₛ newPtr : BitVec 64, ⌜r0 = 0xffff_ffff_ffff_ffff#64⌝ ∗
            RustRawVecAtAligned ops.Block L.elemAlign L.elemSize selfPtr newCap newPtr bs maxReq ∗
            ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)
      | _, _ => ⌜False⌝)
    (fun rb => by
      dsimp only [rawVecGrowAmortizedBytesSpec, RawVecDoReserveArity.argsPre, aapcs64GprVals, RustRawVecAtAligned]
      exact pure_sepConj_elim_left fun ⟨ha, hp1, hp2, hp3, hrest⟩ =>
        pure_sepConj_intro_left ⟨ha, hrest⟩
          (Entails.trans (Q := (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
            ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
            RustVecBufOwnAligned ops.Block L.elemAlign L.elemSize oldCap oldPtr bs maxReq) ∗ ops.Heap b)
            (by sep_perm)
            (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hp1, hp2, hp3⟩ Entails.rfl))))
    (fun _ _ => Entails.rfl) hGa hCc

/-! ## 4. Kernel-Checked `BitVec 64` / `RawVecLayout` / Overflow Arithmetic Lemmas -/

theorem bv64_umulh_eq_zero {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)), Nat.div_eq_of_lt h]

theorem bv64_ushr_eq_zero_of_mul_lt {n s : Nat} (hs : s ≤ 64) (h : 2 ^ s * n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> (64 - s) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hpow : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hsplit : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hs]
  rw [Nat.mod_eq_of_lt (by have := Nat.le_mul_of_pos_left n hpow; omega),
    Nat.div_eq_of_lt (by rw [hsplit] at h; exact Nat.lt_of_mul_lt_mul_left h)]

theorem bv64_shl_ofNat_eq_mul (n s : Nat) :
    (BitVec.ofNat 64 n) <<< s = BitVec.ofNat 64 (2 ^ s * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm (2 ^ s) n, Nat.mul_comm (n % 2 ^ 64) (2 ^ s), Nat.mul_mod_mod, Nat.mul_comm]

theorem bv64_add_shl1_eq_mul3 (n : Nat) :
    BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1) = BitVec.ofNat 64 (3 * n) := by
  rw [bv64_shl_ofNat_eq_mul n 1]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [← Nat.add_mod]; congr 1; omega

theorem bv64_mul24_shift_add (n : Nat) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  rw [bv64_add_shl1_eq_mul3, bv64_shl_ofNat_eq_mul _ 3]; congr 1; omega

theorem bv64_mul56_shift_sub (n : Nat) :
    ((BitVec.ofNat 64 n <<< 3) - BitVec.ofNat 64 n) <<< 3 = BitVec.ofNat 64 (56 * n) := by
  rw [bv64_shl_ofNat_eq_mul n 3]
  have h8 : BitVec.ofNat 64 (2 ^ 3 * n) = BitVec.ofNat 64 (7 * n) + BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [show BitVec.ofNat 64 (2 ^ 3 * n) - BitVec.ofNat 64 n = BitVec.ofNat 64 (7 * n) by rw [h8]; bv_omega,
    bv64_shl_ofNat_eq_mul _ 3]; congr 1; omega

theorem bv64_mul_ofNat_eq (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod]

theorem bv64_msb_false_of_lt {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).msb = false := by
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  simp only [decide_eq_false_iff_not]; omega

theorem bv64_getLsbD63_false_of_lt {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).getLsbD 63 = false := by
  have hmsb := bv64_msb_false_of_lt h; rwa [BitVec.msb_eq_getLsbD_last] at hmsb

theorem bv64_ult_isize_sub_align_false {n align : Nat} (hn : n ≤ 2 ^ 62) (hal : align ≤ 65536) :
    BitVec.ult (0x8000_0000_0000_0000#64 - BitVec.ofNat 64 align) (BitVec.ofNat 64 n) = false := by
  have hadd : (0x8000_0000_0000_0000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - align) + BitVec.ofNat 64 align := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [show 0x8000_0000_0000_0000#64 - BitVec.ofNat 64 align = BitVec.ofNat 64 (2 ^ 63 - align) by rw [hadd]; bv_omega]
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not,
    Nat.mod_eq_of_lt (by omega : 2 ^ 63 - align < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega

theorem bv64_ofNat_ne_zero_of_pos {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; omega

theorem bv64_ofNat_eq_zero_iff {n : Nat} (hlt : n < 2 ^ 64) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 :=
  ⟨fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact this,
   fun h => by subst h; rfl⟩

theorem bv64_uadd_no_overflow {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    BitVec.uaddOverflow a b = false := by simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]; omega

theorem bv64_toNat_add_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_max_csel (a b : BitVec 64) :
    (if BitVec.ult b a then a else b) = BitVec.ofNat 64 (Nat.max a.toNat b.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.max_def]
  split <;> rename_i h <;> simp only [BitVec.ult, decide_eq_true_eq] at h <;>
    (split <;> (try rw [Nat.mod_eq_of_lt (by omega)]; try omega))

theorem bv64_max1_csinc (a : BitVec 64) :
    (if BitVec.ult 1#64 a then a else 0#64 + 1#64) = BitVec.ofNat 64 (Nat.max a.toNat 1) := by
  simpa [BitVec.toNat_ofNat] using bv64_max_csel a 1#64

theorem bv64_grow1_csinc {oldCap : Nat} (h2 : 2 * oldCap < 2 ^ 64) :
    (if (BitVec.ofNat 64 oldCap == 0#64) = false then (BitVec.ofNat 64 oldCap) <<< 1 else 0#64 + 1#64) =
      BitVec.ofNat 64 (Pure.rawVecGrowOneCap 1 oldCap) := by
  rw [bv64_shl_ofNat_eq_mul oldCap 1]; unfold Pure.rawVecGrowOneCap
  apply BitVec.eq_of_toNat_eq; split <;> rename_i h
  · have hne : oldCap ≠ 0 := fun h0 => by subst h0; simp at h
    simp only [BitVec.toNat_ofNat, Nat.max_def]; split <;> omega
  · simp only [Bool.not_eq_false, beq_iff_eq] at h
    have h0 : oldCap = 0 := (bv64_ofNat_eq_zero_iff (by omega)).mp h; subst h0; rfl

theorem rawVec_minCap_three_way (L : RawVecLayout) :
    (if L.elemSize == 1 then 8 else if L.elemSize < 0x401 then 4 else 1) = L.minCap := by
  unfold RawVecLayout.minCap Pure.rawVecStdMinNonZeroCap
  by_cases h1 : L.elemSize = 1
  · simp [h1]
  · by_cases h2 : L.elemSize ≤ 1024 <;> simp [h1, h2, show L.elemSize < 0x401 ↔ L.elemSize ≤ 1024 by omega]

theorem rawVecGrowCapLayout_ge_req (L : RawVecLayout) (oldCap req : Nat) : req ≤ rawVecGrowCapLayout L oldCap req := by
  simp only [rawVecGrowCapLayout, Nat.max_def]; split <;> split <;> omega
theorem rawVecGrowCapLayout_ge_double (L : RawVecLayout) (oldCap req : Nat) : 2 * oldCap ≤ rawVecGrowCapLayout L oldCap req := by
  simp only [rawVecGrowCapLayout, Nat.max_def]; split <;> split <;> omega
theorem rawVecGrowCapLayout_ge_old (L : RawVecLayout) (oldCap req : Nat) : oldCap ≤ rawVecGrowCapLayout L oldCap req := by
  simp only [rawVecGrowCapLayout, Nat.max_def]; split <;> split <;> omega
theorem rawVecGrowCapLayout_pos (L : RawVecLayout) (oldCap req : Nat) : 1 ≤ rawVecGrowCapLayout L oldCap req := by
  have := L.minCap_pos; simp only [rawVecGrowCapLayout, Nat.max_def]; split <;> split <;> omega
theorem rawVecGrowOneCap_pos (L : RawVecLayout) (oldCap : Nat) : 1 ≤ Pure.rawVecGrowOneCap L.minCap oldCap := by
  have := L.minCap_pos; simp only [Pure.rawVecGrowOneCap, Nat.max_def]; split <;> omega
theorem rawVecGrowOneCap_ge_old (L : RawVecLayout) (oldCap : Nat) : oldCap ≤ Pure.rawVecGrowOneCap L.minCap oldCap := by
  simp only [Pure.rawVecGrowOneCap, Nat.max_def]; split <;> omega
theorem rawVecGrowOneCap_ge_double (L : RawVecLayout) (oldCap : Nat) : 2 * oldCap ≤ Pure.rawVecGrowOneCap L.minCap oldCap := by
  simp only [Pure.rawVecGrowOneCap, Nat.max_def]; split <;> omega
theorem rawVecGrowOneCap_eq_growCapLayout (L : RawVecLayout) (oldCap : Nat) :
    Pure.rawVecGrowOneCap L.minCap oldCap = rawVecGrowCapLayout L oldCap (oldCap + 1) := by
  have := L.minCap_pos; simp only [Pure.rawVecGrowOneCap, rawVecGrowCapLayout, Nat.max_def]
  split <;> split <;> split <;> omega

/-! ## 5. Pure `V4Fn` Structural Inspection -/

structure V4FnInfo where
  entryCc : CallConvId
  entryParamCount : Nat
  allocaCount : Nat
  blockCount : Nat
  directCallSyms : List SymId
  tailCallSyms : List SymId
  hasBackEdge : Bool
  deriving Repr, DecidableEq

/-- Inspect a `V4Fn` to determine entry arity, allocas, direct/tail call targets, and back-edge loops. -/
@[expose] def inspectV4Fn (fn : V4Fn) : V4FnInfo :=
  let entryParams := match fn.blocks[fn.entry]? with | some b => b.params.length | none => 0
  let callSyms := fn.blocks.foldl (fun acc blk => blk.ops.foldl (fun a op =>
    match op with | .call s _ _ => if s ∈ a then a else a ++ [s] | _ => a) acc) []
  let tailSyms := fn.blocks.foldl (fun acc blk =>
    match blk.term with | .tailCall s _ _ => if s ∈ acc then acc else acc ++ [s] | _ => acc) []
  let hasLoop := (fn.blocks.zipIdx).any fun (blk, idx) => match blk.term with
    | .br tgt _ => tgt ≤ idx | .condBr _ t _ f _ => t ≤ idx || f ≤ idx
    | .switch _ arms defTgt => arms.any (·.1 ≤ idx) || match defTgt with | some p => p.1 ≤ idx | none => false
    | _ => false
  ⟨fn.cc, entryParams, fn.allocas.length, fn.blocks.length, callSyms, tailSyms, hasLoop⟩

end VerifiedLibraries.RustStd.VecAuto

end
