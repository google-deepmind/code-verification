/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.RustLayout

/-!
# Rust Container, Smart Pointer, and Iterator Predicates (`Specs.Dsl.RustContainers`)

- **Role:** Opt-in OS-independent library specification vocabulary (`Lib::Specs`, `Role::Spec`,
  `0` `Arm64.Trusted.Linux` / `Process` / `Syscalls` / `ProofLib` / `Iris` imports, `0` theorems,
  `0` macros). Isolated via `LIBRARY_SPEC_MODULES`.
- **Purpose:** Provides abstract allocator/TLS interfaces (`AllocIfaceFor`, `TlsIfaceFor`) and
  empirically verified `rustc 1.98.1` AArch64 ground separation-logic ownership and shared-borrow
  predicates for core/alloc heap containers, smart pointers, and iterators:
  - `alloc::vec::Vec<T>`, `alloc::string::String`, and `alloc::collections::BinaryHeap<T>`
    (with both existential-capacity and explicit-capacity variants, and optional `AllocIfaceFor`);
  - `alloc::boxed::Box<T>`, `Box<[T]>`, `alloc::rc::Rc<T>`, and `alloc::sync::Arc<T>`;
  - `core::ops::Range<usize>`, `core::slice::Iter<'a, T>`, `core::str::Chars<'a>`, and
    `alloc::vec::IntoIter<T>`;
  - `alloc::collections::VecDeque<T>` (contiguous and wrapped circular ring-buffer layouts) and
    `alloc::collections::vec_deque::Iter<'a, T>`.
-/

set_option autoImplicit false

@[expose] public section

namespace Specs.Dsl.RustAbi

open Arm64 Specs.Dsl
open scoped Specs.Dsl

/-! ## Abstract Allocator & TLS Environment Interfaces (`AllocIfaceFor`, `TlsIfaceFor`) -/

/-- Abstract OS-parametric allocator interface for Rust `Global` (`__rust_alloc` / `__rust_realloc`
    / `__rust_dealloc`). `heapEnv` depends only on `(s.os, s.tpidrEl0)`; optional `heapEnvAnon`
    additionally observes per-byte `s.mem.metaAnon` (anonymous-mapping metadata needed by
    virtual-memory remap operations); optional `heapEnvVm` additionally observes per-byte mapped
    status `fun a => (s.mem.perm a).mapped` (needed for exclusive per-page VMA-mapping ownership
    such as `mallocng`'s `mappedPageRange`) while remaining blind to caller registers, data byte
    values, and specific protection bits (and invariant under ordinary `write8` stores whenever
    `VmMeta.onWrite` preserves `VmMeta.anon`). -/
structure AllocIfaceFor (OsExt : Type) where
  /-- Global allocator state invariant parameterized by `(s.os, s.tpidrEl0)` (used by default
      when `heapEnvAnon` and `heapEnvVm` are not overridden). -/
  heapEnv : OsExt → BitVec 64 → SepProp := fun _ _ => emp
  /-- Optional anonymous-mapping-aware allocator state invariant parameterized by
      `(s.os, s.tpidrEl0, s.mem.metaAnon)`. Defaults to delegating to `heapEnv`. -/
  heapEnvAnon : OsExt → BitVec 64 → (BitVec 64 → Bool) → SepProp :=
    fun os tp _ => heapEnv os tp
  /-- Optional VM-aware allocator state invariant parameterized by
      `(s.os, s.tpidrEl0, s.mem.metaAnon, fun a => (s.mem.perm a).mapped)`. Defaults to delegating
      to `heapEnvAnon`. -/
  heapEnvVm : OsExt → BitVec 64 → (BitVec 64 → Bool) → (BitVec 64 → Bool) → SepProp :=
    fun os tp anonOk _ => heapEnvAnon os tp anonOk
  /-- Opaque allocator metadata token for a live heap allocation at `ptr` with Rust `Layout`
      `(size, align)` (`size > 0`), produced on allocation and consumed on deallocation or
      reallocation. -/
  block : BitVec 64 → Nat → Nat → SepProp

/-- Evaluate `alloc`'s allocator environment invariant on machine state `s`. -/
abbrev AllocIfaceFor.env {OsExt VmExt : Type} [VmMeta VmExt] (alloc : AllocIfaceFor OsExt)
    (s : CpuState OsExt VmExt) : SepProp :=
  alloc.heapEnvVm s.os s.tpidrEl0 s.mem.metaAnon (fun a => (s.mem.perm a).mapped)

/-- Trivial no-op allocator interface (`heapEnv := emp`, `heapEnvAnon := emp`,
    `heapEnvVm := emp`, `block := emp`) for non-allocating leaf contracts and unit witnesses. -/
def AllocIfaceFor.none {OsExt : Type} : AllocIfaceFor OsExt where
  heapEnv := fun _ _ => emp
  heapEnvAnon := fun _ _ _ => emp
  heapEnvVm := fun _ _ _ _ => emp
  block := fun _ _ _ => emp

/-- Optionally prepend a non-zero-sized `alloc.block` token (`none` = no allocator token). -/
abbrev withAlloc {OsExt : Type} (alloc? : Option (AllocIfaceFor OsExt))
    (ptr : BitVec 64) (size align : Nat) (P : SepProp) : SepProp :=
  match alloc? with
  | none => P
  | some alloc => (if size = 0 then emp else alloc.block ptr size align) ∗ P

/-- Abstract OS-parametric TLS / runtime-seed environment interface (e.g. thread-local `TPIDR_EL0`
    state and OS entropy sources). -/
structure TlsIfaceFor (OsExt : Type) where
  /-- Thread-local storage invariant parameterized by `(s.os, s.tpidrEl0)`. -/
  tlsEnv : OsExt → BitVec 64 → SepProp

/-- Evaluate `tls.tlsEnv` on machine state `s`. -/
abbrev TlsIfaceFor.env {OsExt VmExt : Type} (tls : TlsIfaceFor OsExt)
    (s : CpuState OsExt VmExt) : SepProp :=
  tls.tlsEnv s.os s.tpidrEl0

/-- Trivial no-op TLS interface (`tlsEnv := emp`). -/
def TlsIfaceFor.none {OsExt : Type} : TlsIfaceFor OsExt where
  tlsEnv := fun _ _ => emp

/-! ## `Vec<T>`, `String`, and `BinaryHeap<T>` -/

/-- Unified `rustc 1.98.1` `alloc::vec::Vec<T>` predicate (`[+0]=cap, [+8]=ptr, [+16]=len`) with
    explicit backing-buffer capacity `cap`, parameterized by read-only mode `ro` and optional
    allocator token `alloc?`. -/
def vecCapAtCore {OsExt T : Type} (ro : Bool) (alloc? : Option (AllocIfaceFor OsExt))
    (r : RustTy T) (vecPtr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  ∃∗ (bufPtr : BitVec 64),
    ⌜xs.length ≤ cap.toNat ∧
     sretWf 8 24 vecPtr ∧
     sliceWf r.align r.size bufPtr cap.toNat⌝ ∗
    pts64 ro vecPtr cap ∗
    pts64 ro (vecPtr + 8#64) bufPtr ∗
    pts64 ro (vecPtr + 16#64) (BitVec.ofNat 64 xs.length) ∗
    withAlloc alloc? bufPtr (cap.toNat * r.size) r.align
      (withPad ro (bufPtr + BitVec.ofNat 64 (xs.length * r.size)) ((cap.toNat - xs.length) * r.size)
        (sliceElemsAt ro r bufPtr xs))

/-- Unified `alloc::vec::Vec<T>` predicate with existential backing capacity. -/
def vecAtCore {OsExt T : Type} (ro : Bool) (alloc? : Option (AllocIfaceFor OsExt))
    (r : RustTy T) (vecPtr : BitVec 64) (xs : List T) : SepProp :=
  ∃∗ (cap : BitVec 64), vecCapAtCore ro alloc? r vecPtr xs cap

/-- Explicit-capacity exclusive ownership of `alloc::vec::Vec<T>`. -/
def vecCapAt {T : Type} (r : RustTy T) (vecPtr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  vecCapAtCore false (none : Option (AllocIfaceFor Unit)) r vecPtr xs cap

/-- Explicit-capacity allocator-aware exclusive ownership of `alloc::vec::Vec<T>`. -/
def vecCapAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (vecPtr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  vecCapAtCore false (some alloc) r vecPtr xs cap

/-- Explicit-capacity duplicable read-only borrow of `&Vec<T>`. -/
def vecCapAtShr {T : Type} (r : RustTy T) (vecPtr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  vecCapAtCore true (none : Option (AllocIfaceFor Unit)) r vecPtr xs cap

/-- Exclusive ownership of `alloc::vec::Vec<T>` header and backing buffer. -/
def vecAt {T : Type} (r : RustTy T) (vecPtr : BitVec 64) (xs : List T) : SepProp :=
  vecAtCore false (none : Option (AllocIfaceFor Unit)) r vecPtr xs

/-- Allocator-aware exclusive ownership of `alloc::vec::Vec<T>` attaching `alloc.block` to any
    non-zero-sized backing heap allocation (`cap * r.size > 0`). -/
def vecAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (vecPtr : BitVec 64) (xs : List T) : SepProp :=
  vecAtCore false (some alloc) r vecPtr xs

/-- Duplicable read-only borrow of `&Vec<T>`. -/
def vecAtShr {T : Type} (r : RustTy T) (vecPtr : BitVec 64) (xs : List T) : SepProp :=
  vecAtCore true (none : Option (AllocIfaceFor Unit)) r vecPtr xs

/-- `RustTy` for `Vec<T>`, enabling nested containers (`Vec<Vec<T>>`) and generic `RustTy` ops. -/
def RustTy.vec {T : Type} (r : RustTy T) : RustTy (List T) where
  tyName := s!"Vec<{r.tyName}>"
  size   := 24
  align  := 8
  ownAt  := vecAt r
  shrAt  := vecAtShr r

/-- Allocator-aware `RustTy` for nested `Vec<Vec<T>>` contracts. -/
def RustTy.vecAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T) :
    RustTy (List T) :=
  { RustTy.vec r with ownAt := vecAtAlloc alloc r }

/-- Exclusive ownership of `alloc::string::String` (24-byte `Vec<u8>` + `utf8Valid`). -/
def stringAt (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜utf8Valid bs⌝ ∗ vecAt RustTy.u8 strPtr bs

/-- Allocator-aware exclusive ownership of `alloc::string::String`. -/
def stringAtAlloc {OsExt : Type} (alloc : AllocIfaceFor OsExt) (strPtr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜utf8Valid bs⌝ ∗ vecAtAlloc alloc RustTy.u8 strPtr bs

/-- Duplicable read-only borrow of `&String`. -/
def stringAtShr (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜utf8Valid bs⌝ ∗ vecAtShr RustTy.u8 strPtr bs

/-- Explicit-capacity exclusive ownership of `alloc::string::String`. -/
def stringCapAt (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : BitVec 64) : SepProp :=
  ⌜utf8Valid bs⌝ ∗ vecCapAt RustTy.u8 strPtr bs cap

/-- Explicit-capacity allocator-aware exclusive ownership of `alloc::string::String`. -/
def stringCapAtAlloc {OsExt : Type} (alloc : AllocIfaceFor OsExt) (strPtr : BitVec 64)
    (bs : List (BitVec 8)) (cap : BitVec 64) : SepProp :=
  ⌜utf8Valid bs⌝ ∗ vecCapAtAlloc alloc RustTy.u8 strPtr bs cap

/-- Explicit-capacity duplicable read-only borrow of `&String`. -/
def stringCapAtShr (strPtr : BitVec 64) (bs : List (BitVec 8)) (cap : BitVec 64) : SepProp :=
  ⌜utf8Valid bs⌝ ∗ vecCapAtShr RustTy.u8 strPtr bs cap

/-- `RustTy` for `alloc::string::String`. -/
def RustTy.string : RustTy (List (BitVec 8)) where
  tyName := "String"
  size   := 24
  align  := 8
  ownAt  := stringAt
  shrAt  := stringAtShr
  valWf  := utf8Valid

/-- Allocator-aware `RustTy` for `alloc::string::String`. -/
def RustTy.stringAlloc {OsExt : Type} (alloc : AllocIfaceFor OsExt) : RustTy (List (BitVec 8)) :=
  { RustTy.string with ownAt := stringAtAlloc alloc }

/-- `alloc::collections::BinaryHeap<T>` is `#[repr(transparent)]` over `Vec<T>` (`[cap, ptr, len]`). -/
abbrev binaryHeapAt {T : Type} (r : RustTy T) (ptr : BitVec 64) (xs : List T) : SepProp :=
  vecAt r ptr xs

abbrev binaryHeapAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (ptr : BitVec 64) (xs : List T) : SepProp :=
  vecAtAlloc alloc r ptr xs

abbrev binaryHeapAtShr {T : Type} (r : RustTy T) (ptr : BitVec 64) (xs : List T) : SepProp :=
  vecAtShr r ptr xs

abbrev binaryHeapCapAt {T : Type} (r : RustTy T) (ptr : BitVec 64) (xs : List T)
    (cap : BitVec 64) : SepProp :=
  vecCapAt r ptr xs cap

abbrev binaryHeapCapAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (ptr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  vecCapAtAlloc alloc r ptr xs cap

abbrev binaryHeapCapAtShr {T : Type} (r : RustTy T) (ptr : BitVec 64) (xs : List T)
    (cap : BitVec 64) : SepProp :=
  vecCapAtShr r ptr xs cap

/-! ## Smart Pointers (`Box<T>`, `Box<[T]>`, `Rc<T>`, `Arc<T>`) -/

/-- Exclusive heap ownership of a `Box<T>` pointer `p` (non-null, aligned, owns `r.ownAt p v`). -/
def boxOwnPtr {T : Type} (r : RustTy T) (p : BitVec 64) (v : T) : SepProp :=
  ⌜refWf r p⌝ ∗ r.ownAt p v

/-- Allocator-aware exclusive heap ownership of `Box<T>` attaching `alloc.block` when `r.size > 0`. -/
def boxOwnPtrAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (p : BitVec 64) (v : T) : SepProp :=
  boxOwnPtr r p v ∗ (if r.size = 0 then emp else alloc.block p r.size r.align)

/-- In-memory `Box<T>` slot at `slotPtr` holding heap pointer `p`. -/
def boxAt {T : Type} (r : RustTy T) (slotPtr : BitVec 64) (v : T) : SepProp :=
  ∃∗ p : BitVec 64, (slotPtr ↦₆₄ p) ∗ boxOwnPtr r p v

/-- Duplicable read-only borrow of `&Box<T>` at `slotPtr`. -/
def boxAtShr {T : Type} (r : RustTy T) (slotPtr : BitVec 64) (v : T) : SepProp :=
  ∃∗ p : BitVec 64, ⌜refWf r p⌝ ∗ pointsTo64RO slotPtr p ∗ r.shrAt p v

/-- `RustTy` for `Box<T>` (8-byte pointer slot owning a heap-allocated `T`). -/
def RustTy.box {T : Type} (r : RustTy T) : RustTy T where
  tyName := s!"Box<{r.tyName}>"
  size   := 8
  align  := 8
  ownAt  := boxAt r
  shrAt  := boxAtShr r
  valWf  := r.valWf

/-- Exclusive heap ownership of a fat-pointer `Box<[T]>` (`(ptr, len)` in registers). -/
def boxedSliceOwn {T : Type} (r : RustTy T) (ptr : BitVec 64) (xs : List T) : SepProp :=
  ⌜sliceWf r.align r.size ptr xs.length⌝ ∗ sliceElemsOwn r ptr xs

/-- Allocator-aware exclusive heap ownership of `Box<[T]>` attaching `alloc.block` when
    `xs.length * r.size > 0`. -/
def boxedSliceOwnAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (ptr : BitVec 64) (xs : List T) : SepProp :=
  withAlloc (some alloc) ptr (xs.length * r.size) r.align (boxedSliceOwn r ptr xs)

/-- Mathematical model of an `Rc<T>` / `Arc<T>` allocation (`strong` and `weak` counts). -/
structure RcModel (T : Type) where
  val    : T
  strong : BitVec 64
  weak   : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Byte offset of the `value : T` field inside `#[repr(C)] RcInner<T>` (`{ strong, weak, value }`). -/
abbrev rcValOff {T : Type} (r : RustTy T) : Nat := roundUpAlign 16 r.align

/-- Alignment of `#[repr(C)] RcInner<T>`: `max(8, align_of::<T>())`. -/
abbrev rcInnerAlign {T : Type} (r : RustTy T) : Nat := Nat.max 8 r.align

/-- Total rounded byte size of `#[repr(C)] RcInner<T>`. -/
abbrev rcInnerSize {T : Type} (r : RustTy T) : Nat :=
  roundUpAlign (rcValOff r + r.size) (rcInnerAlign r)

/-- Heap layout of `RcInner<T>` / `ArcInner<T>` at `innerPtr` (`#[repr(C)]` with alignment & tail
    padding). -/
def rcInnerAt {T : Type} (r : RustTy T) (innerPtr : BitVec 64) (m : RcModel T) : SepProp :=
  let vOff := rcValOff r
  let tot  := rcInnerSize r
  ⌜sretWf (rcInnerAlign r) tot innerPtr ∧ m.strong.toNat ≥ 1 ∧ m.weak.toNat ≥ 1⌝ ∗
  (innerPtr ↦₆₄ m.strong) ∗
  ((innerPtr + 8#64) ↦₆₄ m.weak) ∗
  withInlineMidPad false (innerPtr + 16#64) (vOff - 16)
    (withInlinePad false (innerPtr + BitVec.ofNat 64 (vOff + r.size)) (tot - (vOff + r.size))
      (r.ownAt (innerPtr + BitVec.ofNat 64 vOff) m.val))

/-- Weak-only residual `RcInner<T>` after `Rc::try_unwrap` / `Rc::into_inner` extracts the value. -/
def rcWeakOnlyAt {T : Type} (r : RustTy T) (innerPtr : BitVec 64) (weak : BitVec 64) : SepProp :=
  ⌜sretWf (rcInnerAlign r) (rcInnerSize r) innerPtr ∧ weak.toNat ≥ 1⌝ ∗
  (innerPtr ↦₆₄ 0#64) ∗
  ((innerPtr + 8#64) ↦₆₄ weak) ∗
  memRegion (innerPtr + 16#64) (rcInnerSize r - 16)

/-- Post-state of `RcInner<T>` when `Rc::try_unwrap` / `Rc::into_inner` succeeds (`strong = 1`). -/
def rcUnwrappedMem {T : Type} (r : RustTy T) (innerPtr : BitVec 64) (oldWeak : BitVec 64) : SepProp :=
  if oldWeak = 1#64 then emp else rcWeakOnlyAt r innerPtr (oldWeak - 1#64)

/-- Allocator-aware `RcInner<T>` / `ArcInner<T>` ownership attaching `alloc.block` with rounded
    `Layout::new::<RcInner<T>>()`. -/
def rcInnerAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (innerPtr : BitVec 64) (m : RcModel T) : SepProp :=
  rcInnerAt r innerPtr m ∗ alloc.block innerPtr (rcInnerSize r) (rcInnerAlign r)

/-- Allocator-aware weak-only residual `RcInner<T>` retaining its rounded `alloc.block`. -/
def rcWeakOnlyAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (innerPtr : BitVec 64) (weak : BitVec 64) : SepProp :=
  rcWeakOnlyAt r innerPtr weak ∗ alloc.block innerPtr (rcInnerSize r) (rcInnerAlign r)

/-- Allocator-aware post-state of `RcInner<T>` when unwrap succeeds. -/
def rcUnwrappedMemAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (innerPtr : BitVec 64) (oldWeak : BitVec 64) : SepProp :=
  if oldWeak = 1#64 then emp else rcWeakOnlyAtAlloc alloc r innerPtr (oldWeak - 1#64)

/-- Unified return encoding for `Result<T, Rc<T>>` (`(X0 = 0|1, X1 = val | innerPtr)`), attaching
    `alloc.block` when `alloc? = some alloc`. -/
def resultValRcRetAtCore {AllocOs OsExt VmExt T : Type} (alloc? : Option (AllocIfaceFor AllocOs))
    (abi : RustValAbi T) (origPtr : BitVec 64) (origWeak : BitVec 64)
    (sf : CpuState OsExt VmExt) : Except (RcModel T) T → SepProp
  | .ok v =>
    ⌜sf.readReg64 .x0 = 0#64 ∧ abi.argHolds sf 1 v⌝ ∗
    match alloc? with
    | none => rcUnwrappedMem abi.ty origPtr origWeak
    | some alloc => rcUnwrappedMemAlloc alloc abi.ty origPtr origWeak
  | .error rc =>
    let p := sf.readReg64 .x1
    ⌜sf.readReg64 .x0 = 1#64 ∧ p = origPtr⌝ ∗
    match alloc? with
    | none => rcInnerAt abi.ty p rc
    | some alloc => rcInnerAtAlloc alloc abi.ty p rc

/-- Return encoding for `Result<T, Rc<T>>` in `(X0 = 0|1, X1 = val | innerPtr)`. -/
def resultValRcRetAt {OsExt VmExt T : Type} (abi : RustValAbi T) (origPtr : BitVec 64)
    (origWeak : BitVec 64) (sf : CpuState OsExt VmExt) : Except (RcModel T) T → SepProp :=
  resultValRcRetAtCore (none : Option (AllocIfaceFor Unit)) abi origPtr origWeak sf

/-- Allocator-aware return encoding for `Result<T, Rc<T>>` (`Rc::try_unwrap`). -/
def resultValRcRetAtAlloc {OsExt VmExt T : Type} (alloc : AllocIfaceFor OsExt)
    (abi : RustValAbi T) (origPtr : BitVec 64) (origWeak : BitVec 64)
    (sf : CpuState OsExt VmExt) : Except (RcModel T) T → SepProp :=
  resultValRcRetAtCore (some alloc) abi origPtr origWeak sf

/-! ## `Range<usize>`, `slice::Iter`, `str::Chars`, and `vec::IntoIter` -/

/-- Mathematical model of `core::ops::Range<usize>` (`[+0] = start`, `[+8] = end`). -/
structure RangeState where
  start : BitVec 64
  end_  : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Emptiness predicate matching `Range::<usize>::is_empty`. -/
def rangeIsEmpty (r : RangeState) : Bool :=
  r.start.toNat >= r.end_.toNat

/-- Unified ownership/read-only predicate for `core::ops::Range<usize>` (16B `[start, end]`). -/
def rangeAtCore (ro : Bool) (ptr : BitVec 64) (r : RangeState) : SepProp :=
  ⌜sretWf 8 16 ptr⌝ ∗ pts64 ro ptr r.start ∗ pts64 ro (ptr + 8#64) r.end_

/-- Exclusive ownership of `core::ops::Range<usize>` (16 bytes `[start, end]`). -/
def rangeAt (ptr : BitVec 64) (r : RangeState) : SepProp := rangeAtCore false ptr r

/-- Duplicable read-only borrow of `core::ops::Range<usize>`. -/
def rangeAtShr (ptr : BitVec 64) (r : RangeState) : SepProp := rangeAtCore true ptr r

/-- `RustTy` for `core::ops::Range<usize>`. -/
def RustTy.range : RustTy RangeState where
  tyName := "core::ops::Range<usize>"
  size   := 16
  align  := 8
  ownAt  := rangeAt
  shrAt  := rangeAtShr

/-- Exclusive ownership of `core::slice::Iter<'a, T>` header (16 bytes `[ptr, end_ptr]`). -/
def sliceIterAt {T : Type} (r : RustTy T) (iterPtr : BitVec 64) (rem : List T) : SepProp :=
  ∃∗ (curPtr : BitVec 64),
    let endPtr := curPtr + BitVec.ofNat 64 (rem.length * r.size)
    ⌜sretWf 8 16 iterPtr ∧ sliceWf r.align r.size curPtr rem.length⌝ ∗
    (iterPtr ↦₆₄ curPtr) ∗
    ((iterPtr + 8#64) ↦₆₄ endPtr) ∗
    sliceElemsShr r curPtr rem

/-- By-value return of `core::slice::Iter<'a, T>` in `(X0 = ptr, X1 = end_ptr)`. -/
def sliceIterRet {OsExt VmExt T : Type} (r : RustTy T) (sf : CpuState OsExt VmExt)
    (rem : List T) : SepProp :=
  let curPtr := sf.readReg64 .x0
  let endPtr := sf.readReg64 .x1
  ⌜sliceWf r.align r.size curPtr rem.length ∧
   endPtr = curPtr + BitVec.ofNat 64 (rem.length * r.size)⌝ ∗
  sliceElemsShr r curPtr rem

/-- Exclusive ownership of `core::str::Chars<'a>` header (16 bytes `[ptr, end_ptr]`). -/
def strCharsAt (iterPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ∃∗ (curPtr : BitVec 64),
    let endPtr := curPtr + BitVec.ofNat 64 bs.length
    ⌜sretWf 8 16 iterPtr⌝ ∗
    (iterPtr ↦₆₄ curPtr) ∗
    ((iterPtr + 8#64) ↦₆₄ endPtr) ∗
    strShr curPtr bs

/-- By-value return of `core::str::Chars<'a>` in `(X0 = ptr, X1 = end_ptr)`. -/
def strCharsRet {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) (bs : List (BitVec 8)) : SepProp :=
  let curPtr := sf.readReg64 .x0
  let endPtr := sf.readReg64 .x1
  ⌜endPtr = curPtr + BitVec.ofNat 64 bs.length⌝ ∗
  strShr curPtr bs

/-- Unified `alloc::vec::IntoIter<T>` predicate (32 bytes `[+0]=buf, [+8]=ptr, [+16]=cap, [+24]=end`),
    optionally attaching an `AllocIfaceFor` token to the backing buffer. -/
def vecIntoIterAtCore {OsExt T : Type} (alloc? : Option (AllocIfaceFor OsExt))
    (r : RustTy T) (iterPtr : BitVec 64) (rem : List T) : SepProp :=
  ∃∗ (bufPtr : BitVec 64),
    ∃∗ (consumed : Nat),
      ∃∗ (cap : BitVec 64),
        let curPtr := bufPtr + BitVec.ofNat 64 (consumed * r.size)
        let endPtr := curPtr + BitVec.ofNat 64 (rem.length * r.size)
        ⌜consumed + rem.length ≤ cap.toNat ∧
         sretWf 8 32 iterPtr ∧
         sliceWf r.align r.size bufPtr cap.toNat⌝ ∗
        (iterPtr ↦₆₄ bufPtr) ∗
        ((iterPtr + 8#64) ↦₆₄ curPtr) ∗
        ((iterPtr + 16#64) ↦₆₄ cap) ∗
        ((iterPtr + 24#64) ↦₆₄ endPtr) ∗
        withAlloc alloc? bufPtr (cap.toNat * r.size) r.align
          (memRegion bufPtr (consumed * r.size) ∗
           sliceElemsOwn r curPtr rem ∗
           memRegion endPtr ((cap.toNat - (consumed + rem.length)) * r.size))

/-- Exclusive ownership of `alloc::vec::IntoIter<T>` (32 bytes). -/
def vecIntoIterAt {T : Type} (r : RustTy T) (iterPtr : BitVec 64) (rem : List T) : SepProp :=
  vecIntoIterAtCore (none : Option (AllocIfaceFor Unit)) r iterPtr rem

/-- Allocator-aware exclusive ownership of `alloc::vec::IntoIter<T>` (32 bytes). -/
def vecIntoIterAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (iterPtr : BitVec 64) (rem : List T) : SepProp :=
  vecIntoIterAtCore (some alloc) r iterPtr rem

/-! ## `VecDeque<T>` and `vec_deque::Iter<'a, T>` -/

/-- Exclusive backing circular ring buffer for `VecDeque<T>`, partitioning `[bufPtr, bufPtr + cap * size)`
    into initialized logical elements and uninitialized spare capacity across both contiguous and
    wrapped regimes. -/
def ringBufferOwn {T : Type} (r : RustTy T) (bufPtr : BitVec 64) (cap head : Nat) (xs : List T) :
    SepProp :=
  let frontLen := Nat.min xs.length (cap - head)
  let backLen  := xs.length - frontLen
  let front    := xs.take frontLen
  let back     := xs.drop frontLen
  if head + xs.length ≤ cap then
    memRegion bufPtr (head * r.size) ∗
    sliceElemsOwn r (bufPtr + BitVec.ofNat 64 (head * r.size)) front ∗
    memRegion (bufPtr + BitVec.ofNat 64 ((head + xs.length) * r.size)) ((cap - head - xs.length) * r.size)
  else
    sliceElemsOwn r bufPtr back ∗
    memRegion (bufPtr + BitVec.ofNat 64 (backLen * r.size)) ((head - backLen) * r.size) ∗
    sliceElemsOwn r (bufPtr + BitVec.ofNat 64 (head * r.size)) front

/-- Read-only circular ring buffer segments for `&VecDeque<T>` (initialized elements only). -/
def ringBufferShr {T : Type} (r : RustTy T) (bufPtr : BitVec 64) (cap head : Nat) (xs : List T) :
    SepProp :=
  let frontLen := Nat.min xs.length (cap - head)
  let front    := xs.take frontLen
  let back     := xs.drop frontLen
  sliceElemsShr r (bufPtr + BitVec.ofNat 64 (head * r.size)) front ∗
  sliceElemsShr r bufPtr back

/-- Unified `alloc::collections::VecDeque<T>` predicate (32 bytes `[+0]=cap, [+8]=bufPtr,
    [+16]=head, [+24]=len`) with explicit backing capacity `cap`. -/
def vecDequeCapAtCore {OsExt T : Type} (ro : Bool) (alloc? : Option (AllocIfaceFor OsExt))
    (r : RustTy T) (dqPtr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  ∃∗ (bufPtr : BitVec 64),
    ∃∗ (head : BitVec 64),
      ⌜xs.length ≤ cap.toNat ∧
       (if cap.toNat = 0 then head.toNat = 0 else head.toNat < cap.toNat) ∧
       sretWf 8 32 dqPtr ∧
       sliceWf r.align r.size bufPtr cap.toNat⌝ ∗
      pts64 ro dqPtr cap ∗
      pts64 ro (dqPtr + 8#64) bufPtr ∗
      pts64 ro (dqPtr + 16#64) head ∗
      pts64 ro (dqPtr + 24#64) (BitVec.ofNat 64 xs.length) ∗
      withAlloc alloc? bufPtr (cap.toNat * r.size) r.align
        (if ro then ringBufferShr r bufPtr cap.toNat head.toNat xs
         else ringBufferOwn r bufPtr cap.toNat head.toNat xs)

/-- Unified `alloc::collections::VecDeque<T>` predicate with existential backing capacity. -/
def vecDequeAtCore {OsExt T : Type} (ro : Bool) (alloc? : Option (AllocIfaceFor OsExt))
    (r : RustTy T) (dqPtr : BitVec 64) (xs : List T) : SepProp :=
  ∃∗ (cap : BitVec 64), vecDequeCapAtCore ro alloc? r dqPtr xs cap

/-- Explicit-capacity exclusive ownership of `alloc::collections::VecDeque<T>`. -/
def vecDequeCapAt {T : Type} (r : RustTy T) (dqPtr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  vecDequeCapAtCore false (none : Option (AllocIfaceFor Unit)) r dqPtr xs cap

/-- Explicit-capacity allocator-aware exclusive ownership of `alloc::collections::VecDeque<T>`. -/
def vecDequeCapAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (dqPtr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  vecDequeCapAtCore false (some alloc) r dqPtr xs cap

/-- Explicit-capacity duplicable read-only borrow of `&VecDeque<T>`. -/
def vecDequeCapAtShr {T : Type} (r : RustTy T) (dqPtr : BitVec 64) (xs : List T) (cap : BitVec 64) : SepProp :=
  vecDequeCapAtCore true (none : Option (AllocIfaceFor Unit)) r dqPtr xs cap

/-- Exclusive ownership of `alloc::collections::VecDeque<T>` (32 bytes `[cap, bufPtr, head, len]`). -/
def vecDequeAt {T : Type} (r : RustTy T) (dqPtr : BitVec 64) (xs : List T) : SepProp :=
  vecDequeAtCore false (none : Option (AllocIfaceFor Unit)) r dqPtr xs

/-- Allocator-aware exclusive ownership of `alloc::collections::VecDeque<T>`. -/
def vecDequeAtAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T)
    (dqPtr : BitVec 64) (xs : List T) : SepProp :=
  vecDequeAtCore false (some alloc) r dqPtr xs

/-- Duplicable read-only borrow of `&VecDeque<T>`. -/
def vecDequeAtShr {T : Type} (r : RustTy T) (dqPtr : BitVec 64) (xs : List T) : SepProp :=
  vecDequeAtCore true (none : Option (AllocIfaceFor Unit)) r dqPtr xs

/-- `RustTy` for `alloc::collections::VecDeque<T>`. -/
def RustTy.vecDeque {T : Type} (r : RustTy T) : RustTy (List T) where
  tyName := s!"VecDeque<{r.tyName}>"
  size   := 32
  align  := 8
  ownAt  := vecDequeAt r
  shrAt  := vecDequeAtShr r

/-- Allocator-aware `RustTy` for `alloc::collections::VecDeque<T>`. -/
def RustTy.vecDequeAlloc {OsExt T : Type} (alloc : AllocIfaceFor OsExt) (r : RustTy T) :
    RustTy (List T) :=
  { RustTy.vecDeque r with ownAt := vecDequeAtAlloc alloc r }

/-- Exclusive ownership of `alloc::collections::vec_deque::Iter<'a, T>` (32 bytes `[p1, e1, p2, e2]`). -/
def vecDequeIterAt {T : Type} (r : RustTy T) (iterPtr : BitVec 64) (rem : List T) : SepProp :=
  ∃∗ (p1 : BitVec 64),
    ∃∗ (p2 : BitVec 64),
      ∃∗ (xs1 : List T),
        ∃∗ (xs2 : List T),
          let e1 := p1 + BitVec.ofNat 64 (xs1.length * r.size)
          let e2 := p2 + BitVec.ofNat 64 (xs2.length * r.size)
          ⌜rem = xs1 ++ xs2 ∧
           sretWf 8 32 iterPtr ∧
           sliceWf r.align r.size p1 xs1.length ∧
           sliceWf r.align r.size p2 xs2.length⌝ ∗
          (iterPtr ↦₆₄ p1) ∗
          ((iterPtr + 8#64) ↦₆₄ e1) ∗
          ((iterPtr + 16#64) ↦₆₄ p2) ∗
          ((iterPtr + 24#64) ↦₆₄ e2) ∗
          sliceElemsShr r p1 xs1 ∗
          sliceElemsShr r p2 xs2

end Specs.Dsl.RustAbi
