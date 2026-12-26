/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Pure.Bytes
public import Specs.Dsl.SepLogic
public import Specs.Dsl.RustAbi
public import Specs.Dsl.Types

/-!
# Rust Memory Layout & AArch64 ABI Predicates (`Specs.Dsl.RustLayout`)

- **Role:** Opt-in OS-independent library specification vocabulary (`Lib::Specs`, `Role::Spec`,
  `0` `Arm64.Trusted.Linux` / `Process` / `Syscalls` / `ProofLib` / `Iris` imports, `0` theorems,
  `0` macros). Isolated via `LIBRARY_SPEC_MODULES`.
- **Purpose:** Provides reusable ground separation-logic layout predicates and empirically verified
  `rustc 1.98.1` AArch64 (`aarch64-unknown-linux-musl` / `aarch64-unknown-linux-gnu`) ABI
  predicates for Rust types:
  1. Mode-parameterized (`ro : Bool`) points-to and inline/spare padding combinators so owned
     (`&mut T`) and shared-borrow (`&T`) layouts stay structurally synchronized;
  2. RFC 3629 UTF-8 validity and Unicode scalar decoding (`utf8Valid`, `utf8Chars`);
  3. Polymorphic in-memory type representation (`RustTy`) with `SemType` adapters and primitive,
     `NonZero<T>`, `Saturating<T>`, `Wrapping<T>`, `Ordering`, `Option`, `Result`, `#[repr(C)]`
     pair, fixed-length array `[T; N]`, and opaque scratch-buffer builders;
  4. Reference, `sret`, and slice well-formedness (`sretWf`, `refWf`, `sliceWf`), contiguous slice
     and `&str` ownership predicates, and borrowed-return spatial encoders;
  5. OS-parametric by-value AArch64 register/niche ABI (`RustValAbi`) and composite tuple,
     `Option`, `Result`, byte-array, and SIMD/FP (`f32`/`f64`) argument/return predicates.
-/

set_option autoImplicit false

@[expose] public section

namespace Specs.Dsl.RustAbi

open Arm64 Specs.Dsl
open scoped Specs.Dsl

/-! ## Mode-Parameterized Spatial Helpers & Alignment -/

/-- Exclusive read-write (`ro = false`) or duplicable read-only (`ro = true`) 8-bit points-to. -/
abbrev pts8 (ro : Bool) (p : BitVec 64) (v : BitVec 8) : SepProp :=
  if ro then pointsTo8RO p v else pointsTo8 p v

/-- Exclusive read-write (`ro = false`) or duplicable read-only (`ro = true`) 16-bit points-to. -/
abbrev pts16 (ro : Bool) (p : BitVec 64) (v : BitVec 16) : SepProp :=
  if ro then pointsTo16RO p v else pointsTo16 p v

/-- Exclusive read-write (`ro = false`) or duplicable read-only (`ro = true`) 32-bit points-to. -/
abbrev pts32 (ro : Bool) (p : BitVec 64) (v : BitVec 32) : SepProp :=
  if ro then pointsTo32RO p v else pointsTo32 p v

/-- Exclusive read-write (`ro = false`) or duplicable read-only (`ro = true`) 64-bit points-to. -/
abbrev pts64 (ro : Bool) (p : BitVec 64) (v : BitVec 64) : SepProp :=
  if ro then pointsTo64RO p v else p ↦₆₄ v

/-- Exclusive read-write (`ro = false`) or duplicable read-only (`ro = true`) 128-bit points-to. -/
abbrev pts128 (ro : Bool) (p : BitVec 64) (v : BitVec 128) : SepProp :=
  if ro then pointsTo128RO p v else pointsTo128 p v

/-- Exclusive read-write (`ro = false`) or duplicable read-only (`ro = true`) byte-list points-to. -/
abbrev ptsBytes (ro : Bool) (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if ro then pointsToBytesRO p bs else pointsToBytes p bs

/-- Append heap spare capacity `memRegion p n` only in exclusive ownership mode (`ro = false`),
    used for container backing capacity where shared borrows only observe initialized elements. -/
abbrev withPad (ro : Bool) (p : BitVec 64) (n : Nat) (P : SepProp) : SepProp :=
  if ro then P else P ∗ memRegion p n

/-- Append inline struct/enum trailing padding (`memRegion` when `ro = false`, `memRegionRO` when
    `ro = true`, elided when `n = 0`) so shared `&T` covers all `dereferenceable(size_of::<T>())`
    bytes. -/
abbrev withInlinePad (ro : Bool) (p : BitVec 64) (n : Nat) (P : SepProp) : SepProp :=
  if n = 0 then P else P ∗ (if ro then memRegionRO p n else memRegion p n)

/-- Prepend interior struct/enum padding (`memRegion` when `ro = false`, `memRegionRO` when
    `ro = true`, elided when `n = 0`), preserving right-associated `∗` structure. -/
abbrev withInlineMidPad (ro : Bool) (p : BitVec 64) (n : Nat) (P : SepProp) : SepProp :=
  if n = 0 then P else (if ro then memRegionRO p n else memRegion p n) ∗ P

/-- Round `n` up to the next multiple of `align` (identity when `align ≤ 1`). -/
def roundUpAlign (n align : Nat) : Nat :=
  if align ≤ 1 then n else ((n + align - 1) / align) * align

/-- Maximum Rust allocation size on 64-bit targets (`isize::MAX = 2^63 - 1`). -/
def isizeMax : Nat := 2 ^ 63 - 1

/-! ## RFC 3629 UTF-8 Validity (`&str` / `String` Invariant) -/

/-- UTF-8 continuation byte test (`10xxxxxx`). -/
def isUtf8Cont (b : BitVec 8) : Bool :=
  (b &&& 0xc0#8) == 0x80#8

/-- Decode a single RFC 3629 UTF-8 scalar value from the front of `bs`. -/
def utf8Step : List (BitVec 8) → Option (BitVec 32 × List (BitVec 8))
  | [] => none
  | b0 :: rest =>
    let n0 := b0.toNat
    if n0 < 0x80 then
      some (BitVec.ofNat 32 n0, rest)
    else if 0xC2 ≤ n0 ∧ n0 ≤ 0xDF then
      match rest with
      | b1 :: r1 =>
        if isUtf8Cont b1 then
          let cp := ((n0 &&& 0x1F) <<< 6) ||| (b1.toNat &&& 0x3F)
          some (BitVec.ofNat 32 cp, r1)
        else none
      | _ => none
    else if 0xE0 ≤ n0 ∧ n0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: r2 =>
        let n1 := b1.toNat
        if isUtf8Cont b1 && isUtf8Cont b2 &&
           !(n0 == 0xE0 && n1 < 0xA0) &&
           !(n0 == 0xED && n1 ≥ 0xA0) then
          let cp := ((n0 &&& 0x0F) <<< 12) ||| ((n1 &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F)
          some (BitVec.ofNat 32 cp, r2)
        else none
      | _ => none
    else if 0xF0 ≤ n0 ∧ n0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        let n1 := b1.toNat
        if isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
           !(n0 == 0xF0 && n1 < 0x90) &&
           !(n0 == 0xF4 && n1 ≥ 0x90) then
          let cp := ((n0 &&& 0x07) <<< 18) ||| ((n1 &&& 0x3F) <<< 12) |||
                    ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F)
          some (BitVec.ofNat 32 cp, r3)
        else none
      | _ => none
    else none

/-- Fuel-bounded total RFC 3629 UTF-8 decoder (invoke with `fuel = bs.length`). -/
def utf8DecodeAux : Nat → List (BitVec 8) → Option (List (BitVec 32))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match utf8Step bs with
    | none => none
    | some (c, rest) =>
      match utf8DecodeAux fuel rest with
      | none => none
      | some cs => some (c :: cs)

/-- Pure RFC 3629 UTF-8 validity invariant for Rust `&str` and `String`. -/
def utf8Valid (bs : List (BitVec 8)) : Prop :=
  (utf8DecodeAux bs.length bs).isSome = true

/-- Sequence of decoded Unicode scalar values (`char`s) of a valid UTF-8 byte sequence. -/
def utf8Chars (bs : List (BitVec 8)) : List (BitVec 32) :=
  (utf8DecodeAux bs.length bs).getD []

/-! ## Polymorphic Rust Type Representation (`RustTy`) -/

/-- Spatial layout and ownership/shared-borrow representation of a Rust value type `T`.
    - `ownAt p v`: exclusive read-write ownership (`&mut T`, owned container elements).
    - `shrAt p v`: duplicable read-only view (`&T`, `&[T]` elements); two `.ro` assertions with
      agreeing bytes are `Heap.Disjoint`, matching Rust's aliasing rules (`&` may alias `&`, while
      `&mut` is disjoint from both `&` and `&mut`). -/
structure RustTy (T : Type) where
  tyName : String
  size   : Nat
  align  : Nat
  ownAt  : BitVec 64 → T → SepProp
  shrAt  : BitVec 64 → T → SepProp
  valWf  : T → Prop := fun _ => True

/-- Read-write (`ro = false`) or read-only (`ro = true`) spatial selector on `RustTy`. -/
abbrev RustTy.atMode {T : Type} (r : RustTy T) (ro : Bool) (p : BitVec 64) (v : T) : SepProp :=
  if ro then r.shrAt p v else r.ownAt p v

/-- Construct a `RustTy` from a single mode-parameterized (`ro : Bool`) layout predicate. -/
abbrev RustTy.ofRo {T : Type} (tyName : String) (size align : Nat)
    (layout : Bool → BitVec 64 → T → SepProp) (valWf : T → Prop := fun _ => True) : RustTy T where
  tyName := tyName
  size   := size
  align  := align
  ownAt  := layout false
  shrAt  := layout true
  valWf  := valWf

/-- Generic `RustTy` builder for 1-byte enum / `bool` types encoded via `toByte`. -/
abbrev mkEnum8Ty {T : Type} (tyName : String) (toByte : T → BitVec 8) : RustTy T :=
  RustTy.ofRo tyName 1 1 (fun ro p v => pts8 ro p (toByte v))

/-- Generic `RustTy` builder for `core::num::NonZero<T>` (`v ≠ 0`). -/
abbrev mkNonZeroTy {w : Nat} (name : String) (inner : RustTy (BitVec w)) : RustTy (BitVec w) :=
  RustTy.ofRo name inner.size inner.align
    (fun ro p v => ⌜v ≠ (0 : BitVec w)⌝ ∗ inner.atMode ro p v)
    (fun v => v ≠ (0 : BitVec w))

/-- Generic `RustTy` builder for `Option<NonZero<T>>` (null niche: `0` = `None`). -/
abbrev mkOptionNonZeroTy {w : Nat} (name : String) (inner : RustTy (BitVec w)) :
    RustTy (Option (BitVec w)) :=
  RustTy.ofRo s!"Option<{name}>" inner.size inner.align
    (fun ro p opt =>
      match opt with
      | none => inner.atMode ro p (0 : BitVec w)
      | some v => ⌜v ≠ (0 : BitVec w)⌝ ∗ inner.atMode ro p v)
    (fun opt => match opt with | none => True | some v => v ≠ (0 : BitVec w))

/-- Generic in-memory `Option<T>` builder for fixed-width tagged scalars (`u8`/`u16`/`u32`):
    `[+0] = tag (0|1)`, `[+r.size] = payload` (or inline padding on `None`). -/
abbrev mkTaggedOptionTy {T : Type} (r : RustTy T) (tagAt : Bool → BitVec 64 → Bool → SepProp) :
    RustTy (Option T) :=
  RustTy.ofRo s!"Option<{r.tyName}>" (2 * r.size) r.align
    (fun ro p opt =>
      match opt with
      | none => withInlinePad ro (p + BitVec.ofNat 64 r.size) r.size (tagAt ro p false)
      | some v => tagAt ro p true ∗ r.atMode ro (p + BitVec.ofNat 64 r.size) v)
    (fun opt => match opt with | none => True | some v => r.valWf v)

/-- `#[repr(i8)]` byte encoding of `core::cmp::Ordering`: `lt = 0xff`, `eq = 0x00`, `gt = 0x01`. -/
def orderingToByte : Ordering → BitVec 8
  | .lt => 0xff#8
  | .eq => 0x00#8
  | .gt => 0x01#8

/-- `Option<core::cmp::Ordering>` niche byte encoding (`rustc 1.98.1`: `None = 0xfe#8`). -/
def optionOrderingToByte : Option Ordering → BitVec 8
  | none => 0xfe#8
  | some o => orderingToByte o

/-! ## Reference, `sret`, and Slice Well-Formedness & Spatial Predicates -/

/-- Pure `sret` (`X8`) / buffer well-formedness: non-null, aligned, and non-wrapping in 64-bit VA. -/
def sretWf (align size : Nat) (ptr : BitVec 64) : Prop :=
  ptr ≠ 0#64 ∧
  (align = 0 ∨ ptr.toNat % align = 0) ∧
  ptr.toNat + size ≤ 2 ^ 64

/-- Pure Rust reference well-formedness (`&T` / `&mut T`): non-null, aligned, and non-wrapping. -/
def refWf {T : Type} (r : RustTy T) (ptr : BitVec 64) : Prop :=
  sretWf r.align r.size ptr

/-- Pure Rust slice well-formedness (`core::slice::from_raw_parts` invariants). -/
def sliceWf (align size : Nat) (ptr : BitVec 64) (len : Nat) : Prop :=
  ptr ≠ 0#64 ∧
  (align = 0 ∨ ptr.toNat % align = 0) ∧
  len * size ≤ isizeMax ∧
  ptr.toNat + len * size ≤ 2 ^ 64

/-- Contiguous exclusive read-write slice ownership (`&mut [T]` or initialized buffer prefix). -/
def sliceElemsOwn {T : Type} (r : RustTy T) (ptr : BitVec 64) : List T → SepProp
  | [] => emp
  | x :: xs => r.ownAt ptr x ∗ sliceElemsOwn r (ptr + BitVec.ofNat 64 r.size) xs

/-- Contiguous duplicable read-only slice ownership (`&[T]`). -/
def sliceElemsShr {T : Type} (r : RustTy T) (ptr : BitVec 64) : List T → SepProp
  | [] => emp
  | x :: xs => r.shrAt ptr x ∗ sliceElemsShr r (ptr + BitVec.ofNat 64 r.size) xs

/-- Mode-parameterized contiguous slice ownership (`ro = true` for `&[T]`, `false` for `&mut [T]`). -/
abbrev sliceElemsAt {T : Type} (ro : Bool) (r : RustTy T) (ptr : BitVec 64) (xs : List T) : SepProp :=
  if ro then sliceElemsShr r ptr xs else sliceElemsOwn r ptr xs

/-- View an exclusive `RustTy T` as a `Specs.Dsl.SemType T` (`refWf` + `valWf` + `ownAt`),
    enabling direct use in `rust_spec` `arg` / `ret` clauses. -/
def RustTy.ownSemType {T : Type} (r : RustTy T) : SemType T where
  tyName := r.tyName
  interp := r.ownAt
  pureWf := fun p v => refWf r p ∧ r.valWf v

/-- View a shared-borrow `RustTy T` as a `Specs.Dsl.SemType T` (`refWf` + `valWf` + `shrAt`),
    enabling direct use in `rust_spec` `arg` / `ret` clauses. -/
def RustTy.shrSemType {T : Type} (r : RustTy T) : SemType T where
  tyName := s!"&{r.tyName}"
  interp := r.shrAt
  pureWf := fun p v => refWf r p ∧ r.valWf v

namespace RustTy

def bool : RustTy Bool := mkEnum8Ty "bool" (fun b => if b then 1#8 else 0#8)

def u8    : RustTy (BitVec 8)   := { tyName := "u8",    size := 1,  align := 1,  ownAt := pointsTo8,   shrAt := pointsTo8RO }
def u16   : RustTy (BitVec 16)  := { tyName := "u16",   size := 2,  align := 2,  ownAt := pointsTo16,  shrAt := pointsTo16RO }
def u32   : RustTy (BitVec 32)  := { tyName := "u32",   size := 4,  align := 4,  ownAt := pointsTo32,  shrAt := pointsTo32RO }
def u64   : RustTy (BitVec 64)  := { tyName := "u64",   size := 8,  align := 8,  ownAt := pointsTo64,  shrAt := pointsTo64RO }
def u128  : RustTy (BitVec 128) := { tyName := "u128",  size := 16, align := 16, ownAt := pointsTo128, shrAt := pointsTo128RO }
def usize : RustTy (BitVec 64)  := { tyName := "usize", size := 8,  align := 8,  ownAt := pointsTo64,  shrAt := pointsTo64RO }
def i8    : RustTy (BitVec 8)   := { tyName := "i8",    size := 1,  align := 1,  ownAt := pointsTo8,   shrAt := pointsTo8RO }
def i16   : RustTy (BitVec 16)  := { tyName := "i16",   size := 2,  align := 2,  ownAt := pointsTo16,  shrAt := pointsTo16RO }
def i32   : RustTy (BitVec 32)  := { tyName := "i32",   size := 4,  align := 4,  ownAt := pointsTo32,  shrAt := pointsTo32RO }
def i64   : RustTy (BitVec 64)  := { tyName := "i64",   size := 8,  align := 8,  ownAt := pointsTo64,  shrAt := pointsTo64RO }
def i128  : RustTy (BitVec 128) := { tyName := "i128",  size := 16, align := 16, ownAt := pointsTo128, shrAt := pointsTo128RO }
def isize : RustTy (BitVec 64)  := { tyName := "isize", size := 8,  align := 8,  ownAt := pointsTo64,  shrAt := pointsTo64RO }
def f32   : RustTy (BitVec 32)  := { tyName := "f32",   size := 4,  align := 4,  ownAt := pointsTo32,  shrAt := pointsTo32RO }
def f64   : RustTy (BitVec 64)  := { tyName := "f64",   size := 8,  align := 8,  ownAt := pointsTo64,  shrAt := pointsTo64RO }

/-- `char`: 4-byte little-endian Unicode scalar value (`charWf`). -/
def char : RustTy (BitVec 32) :=
  RustTy.ofRo "char" 4 4 (fun ro p c => ⌜charWf c⌝ ∗ pts32 ro p c) charWf

def nonZeroU8    : RustTy (BitVec 8)   := mkNonZeroTy "core::num::NonZeroU8"    RustTy.u8
def nonZeroU16   : RustTy (BitVec 16)  := mkNonZeroTy "core::num::NonZeroU16"   RustTy.u16
def nonZeroU32   : RustTy (BitVec 32)  := mkNonZeroTy "core::num::NonZeroU32"   RustTy.u32
def nonZeroU64   : RustTy (BitVec 64)  := mkNonZeroTy "core::num::NonZeroU64"   RustTy.u64
def nonZeroU128  : RustTy (BitVec 128) := mkNonZeroTy "core::num::NonZeroU128"  RustTy.u128
def nonZeroUsize : RustTy (BitVec 64)  := mkNonZeroTy "core::num::NonZeroUsize" RustTy.usize
def nonZeroI8    : RustTy (BitVec 8)   := mkNonZeroTy "core::num::NonZeroI8"    RustTy.i8
def nonZeroI16   : RustTy (BitVec 16)  := mkNonZeroTy "core::num::NonZeroI16"   RustTy.i16
def nonZeroI32   : RustTy (BitVec 32)  := mkNonZeroTy "core::num::NonZeroI32"   RustTy.i32
def nonZeroI64   : RustTy (BitVec 64)  := mkNonZeroTy "core::num::NonZeroI64"   RustTy.i64
def nonZeroI128  : RustTy (BitVec 128) := mkNonZeroTy "core::num::NonZeroI128"  RustTy.i128
def nonZeroIsize : RustTy (BitVec 64)  := mkNonZeroTy "core::num::NonZeroIsize" RustTy.isize

/-- `core::num::Saturating<T>` is `#[repr(transparent)]` over `T`. -/
abbrev saturating {T : Type} (r : RustTy T) : RustTy T := r

/-- `core::num::Wrapping<T>` is `#[repr(transparent)]` over `T`. -/
abbrev wrapping {T : Type} (r : RustTy T) : RustTy T := r

/-- Raw pointers (`*const T` / `*mut T`) as 64-bit addresses. -/
abbrev rawPtr : RustTy (BitVec 64) := RustTy.u64

/-- `core::ptr::NonNull<T>` as a non-zero 64-bit address. -/
abbrev nonNull : RustTy (BitVec 64) := RustTy.nonZeroU64

/-- `core::cmp::Ordering`: 1-byte `#[repr(i8)]` discriminant (`-1`, `0`, `1`). -/
def ordering : RustTy Ordering :=
  mkEnum8Ty "core::cmp::Ordering" orderingToByte

/-- In-memory `Option<T>` for 8-byte-aligned scalar payloads (`r.align ≤ 8`, `r.size % 8 = 0`):
    `[+0] = tag (0|1)`, `[+8] = payload`, delegating to `optionTagged64At`/`optionTagged64ShrAt`. -/
def optionTagged64 {T : Type} (r : RustTy T) : RustTy (Option T) where
  tyName := s!"Option<{r.tyName}>"
  size   := 8 + r.size
  align  := Nat.max 8 r.align
  ownAt  := optionTagged64At r.size r.ownAt
  shrAt  := optionTagged64ShrAt r.size r.shrAt
  valWf  := fun opt => match opt with | none => True | some v => r.valWf v

/-- In-memory `Option<NonZeroU64>`: 8-byte null-niche (`0#64` = `None`, `v ≠ 0#64` = `Some(v)`). -/
def optionNonZeroU64 : RustTy (Option (BitVec 64)) :=
  mkOptionNonZeroTy "core::num::NonZeroU64" RustTy.u64

/-- In-memory `Result<T, E>` for 8-byte-aligned scalar payloads (`[+0] = 0#64` for `Ok`,
    `1#64` for `Err`, `[+8] = payload`, covering trailing union padding when `rOk.size ≠ rErr.size`). -/
def resultTagged64 {T E : Type} (rOk : RustTy T) (rErr : RustTy E) : RustTy (Except E T) :=
  let paySize := Nat.max rOk.size rErr.size
  RustTy.ofRo s!"Result<{rOk.tyName}, {rErr.tyName}>"
    (8 + paySize) (Nat.max 8 (Nat.max rOk.align rErr.align))
    (fun ro p res =>
      match res with
      | .ok v =>
        withInlinePad ro (p + BitVec.ofNat 64 (8 + rOk.size)) (paySize - rOk.size)
          (pts64 ro p 0#64 ∗ rOk.atMode ro (p + 8#64) v)
      | .error e =>
        withInlinePad ro (p + BitVec.ofNat 64 (8 + rErr.size)) (paySize - rErr.size)
          (pts64 ro p 1#64 ∗ rErr.atMode ro (p + 8#64) e))
    (fun res => match res with | .ok v => rOk.valWf v | .error e => rErr.valWf e)

/-- In-memory `#[repr(C)]` two-field struct `(A, B)` with exact alignment, interior padding, and
    trailing padding (also matches Rust tuple `(A, B)` when `rA.align ≥ rB.align`). -/
def reprCPair {A B : Type} (rA : RustTy A) (rB : RustTy B) : RustTy (A × B) :=
  let offB := roundUpAlign rA.size rB.align
  let al   := Nat.max rA.align rB.align
  let tot  := roundUpAlign (offB + rB.size) al
  RustTy.ofRo s!"({rA.tyName}, {rB.tyName})" tot al
    (fun ro p kv =>
      withInlinePad ro (p + BitVec.ofNat 64 (offB + rB.size)) (tot - (offB + rB.size))
        (rA.atMode ro p kv.1 ∗
          withInlineMidPad ro (p + BitVec.ofNat 64 rA.size) (offB - rA.size)
            (rB.atMode ro (p + BitVec.ofNat 64 offB) kv.2)))
    (fun kv => rA.valWf kv.1 ∧ rB.valWf kv.2)

/-- Generic in-memory fixed-length array `[T; n]` (`size = n * r.size`, `align = r.align`). -/
def fixedArray {T : Type} (r : RustTy T) (n : Nat) : RustTy (List T) :=
  RustTy.ofRo s!"[{r.tyName}; {n}]" (n * r.size) r.align
    (fun ro p xs => ⌜xs.length = n⌝ ∗ sliceElemsAt ro r p xs)
    (fun xs => xs.length = n)

/-- Opaque caller-owned scratch buffer of `size` bytes and alignment `align` (e.g.
    `MaybeUninit<[u8; N]>` or fixed formatting scratch buffers). -/
def opaqueBuf (tyName : String) (size align : Nat) : RustTy Unit where
  tyName := tyName
  size   := size
  align  := align
  ownAt  := fun p _ => memRegion p size
  shrAt  := fun p _ => memRegionRO p size

end RustTy

/-- Shared UTF-8 string slice (`&str`): duplicable read-only bytes satisfying `utf8Valid`. -/
def strShr (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜sliceWf 1 1 ptr bs.length ∧ utf8Valid bs⌝ ∗ sliceElemsShr RustTy.u8 ptr bs

/-! ## Borrowed-Return Spatial ABI Encoders -/

/-- Unified reference return encoder (`ro = true` for `&T`, `ro = false` for `&mut T`) in `X0`. -/
abbrev refRetAtMode {OsExt VmExt T : Type} (ro : Bool) (r : RustTy T)
    (sf : CpuState OsExt VmExt) (v : T) : SepProp :=
  let p := sf.readReg64 .x0
  ⌜refWf r p⌝ ∗ r.atMode ro p v

/-- Return encoding for `&T` in `X0`: non-null aligned pointer carrying duplicable `r.shrAt`. -/
def refRetAt {OsExt VmExt T : Type} (r : RustTy T) (sf : CpuState OsExt VmExt) (v : T) : SepProp :=
  refRetAtMode true r sf v

/-- Return encoding for `&mut T` in `X0`: non-null aligned pointer carrying exclusive `r.ownAt`. -/
def mutRefRetAt {OsExt VmExt T : Type} (r : RustTy T) (sf : CpuState OsExt VmExt) (v : T) : SepProp :=
  refRetAtMode false r sf v

/-- Return encoding for `&[T]` in `(X0 = ptr, X1 = len)`: valid slice carrying `sliceElemsShr`. -/
def sliceRefRetAt {OsExt VmExt T : Type} (r : RustTy T) (sf : CpuState OsExt VmExt)
    (xs : List T) : SepProp :=
  let p := sf.readReg64 .x0
  let n := sf.readReg64 .x1
  ⌜sliceWf r.align r.size p xs.length ∧ n = BitVec.ofNat 64 xs.length⌝ ∗
  sliceElemsShr r p xs

/-- Return encoding for `&str` in `(X0 = ptr, X1 = len)`: valid UTF-8 slice carrying `strShr`. -/
def strRefRetAt {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) (bs : List (BitVec 8)) : SepProp :=
  let p := sf.readReg64 .x0
  let n := sf.readReg64 .x1
  ⌜n = BitVec.ofNat 64 bs.length⌝ ∗ strShr p bs

/-- Unified `Option<&T>` / `Option<&mut T>` null-niche return encoder in `X0`. -/
abbrev optionRefRetAtMode {OsExt VmExt T : Type} (ro : Bool) (r : RustTy T)
    (sf : CpuState OsExt VmExt) : Option T → SepProp
  | none => ⌜sf.readReg64 .x0 = 0#64⌝
  | some v => refRetAtMode ro r sf v

/-- Return encoding for `Option<&T>` in `X0` (null niche: `X0 = 0` = `None`). -/
def optionRefRetAt {OsExt VmExt T : Type} (r : RustTy T) (sf : CpuState OsExt VmExt) :
    Option T → SepProp :=
  optionRefRetAtMode true r sf

/-- Return encoding for `Option<&mut T>` in `X0` (null niche: `X0 = 0` = `None`). -/
def optionMutRefRetAt {OsExt VmExt T : Type} (r : RustTy T) (sf : CpuState OsExt VmExt) :
    Option T → SepProp :=
  optionRefRetAtMode false r sf

/-- Unified `Result<&T, &E>` / `Result<&mut T, &mut E>` return encoder in `(X0 = 0|1, X1 = ptr)`. -/
abbrev resultRefRetAtMode {OsExt VmExt T E : Type} (ro : Bool) (rOk : RustTy T) (rErr : RustTy E)
    (sf : CpuState OsExt VmExt) : Except E T → SepProp
  | .ok v =>
    let p := sf.readReg64 .x1
    ⌜sf.readReg64 .x0 = 0#64 ∧ refWf rOk p⌝ ∗ rOk.atMode ro p v
  | .error e =>
    let p := sf.readReg64 .x1
    ⌜sf.readReg64 .x0 = 1#64 ∧ refWf rErr p⌝ ∗ rErr.atMode ro p e

/-- Return encoding for `Result<&T, &E>` in `(X0 = 0|1, X1 = ptr)`. -/
def resultRefRetAt {OsExt VmExt T E : Type} (rOk : RustTy T) (rErr : RustTy E)
    (sf : CpuState OsExt VmExt) : Except E T → SepProp :=
  resultRefRetAtMode true rOk rErr sf

/-- Return encoding for `Result<&mut T, &mut E>` in `(X0 = 0|1, X1 = ptr)`. -/
def resultMutRefRetAt {OsExt VmExt T E : Type} (rOk : RustTy T) (rErr : RustTy E)
    (sf : CpuState OsExt VmExt) : Except E T → SepProp :=
  resultRefRetAtMode false rOk rErr sf

/-- Return encoding for `Option<(&K, &V)>` in `(X0 = pK, X1 = pV)` with null niche on `X0`. -/
def optionPairRefRetAt {OsExt VmExt K V : Type} (rK : RustTy K) (rV : RustTy V)
    (sf : CpuState OsExt VmExt) : Option (K × V) → SepProp
  | none => ⌜sf.readReg64 .x0 = 0#64⌝
  | some (k, v) =>
    let pK := sf.readReg64 .x0
    let pV := sf.readReg64 .x1
    ⌜refWf rK pK ∧ refWf rV pV⌝ ∗ rK.shrAt pK k ∗ rV.shrAt pV v

/-! ## Polymorphic By-Value AArch64 ABI (`RustValAbi`) -/

/-- General-purpose argument register helper for index `idx < 8` (`X0..X7`). -/
def argReg (idx : Nat) : Reg :=
  .gpr (BitVec.ofNat 5 idx)

/-- SIMD/FP argument register index helper for `idx < 8` (`V0..V7` / `S0..S7` / `D0..D7`). -/
def vargReg (idx : Nat) : BitVec 5 :=
  BitVec.ofNat 5 idx

/-- By-value argument and return ABI encoding for a Rust type `T` and `Option<T>` under
    `rustc 1.98.1` AAPCS64, separating `ScalarPair` `Option<u64>` (`X0` tag, `X1` payload) from
    single-register niche types (`Option<NonZeroU64>`, `Option<char>`, `Option<bool>`,
    `Option<Ordering>`). For 128-bit values (`argRegs = 2`), callers supply an even-aligned GP
    register index `idx`. -/
structure RustValAbi (T : Type) where
  ty             : RustTy T
  retHolds       : ∀ {OsExt VmExt : Type}, CpuState OsExt VmExt → T → Prop
  optionRetHolds : ∀ {OsExt VmExt : Type}, CpuState OsExt VmExt → Option T → Prop
  argRegs        : Nat := 1
  argHolds       : ∀ {OsExt VmExt : Type}, CpuState OsExt VmExt → Nat → T → Prop
  optionTy       : RustTy (Option T)
  optionArgRegs  : Nat := 2
  optionArgHolds : ∀ {OsExt VmExt : Type}, CpuState OsExt VmExt → Nat → Option T → Prop

/-- Project a `RustValAbi T` into a `RetEnc T` for use in `rust_spec` `: (RustAbi.valRetEnc ...)`
    return annotations. -/
def valRetEnc {T : Type} (abi : RustValAbi T) : RetEnc T where
  holds sf v := abi.retHolds sf v

/-- Project a `RustValAbi T`'s `Option<T>` encoding into a `RetEnc (Option T)` for use in
    `rust_spec` `: (RustAbi.optionValRetEnc ...)` return annotations. -/
def optionValRetEnc {T : Type} (abi : RustValAbi T) : RetEnc (Option T) where
  holds sf opt := abi.optionRetHolds sf opt

/-- Generic `RustValAbi` builder for 1-byte niche-encoded enums and `bool` (`Option<T>` uses
    `noneByte` in the same 1-byte register/slot). -/
abbrev mkEnum8Abi {T : Type} (ty : RustTy T) (toByte : T → BitVec 8) (noneByte : BitVec 8) :
    RustValAbi T :=
  let optByte : Option T → BitVec 8
    | none => noneByte
    | some v => toByte v
  { ty := ty
    retHolds := fun sf v => (sf.readReg32 .x0).truncate 8 = toByte v
    optionRetHolds := fun sf opt => (sf.readReg32 .x0).truncate 8 = optByte opt
    argRegs := 1
    argHolds := fun s0 idx v => (s0.readReg32 (argReg idx)).truncate 8 = toByte v
    optionTy := mkEnum8Ty s!"Option<{ty.tyName}>" optByte
    optionArgRegs := 1
    optionArgHolds := fun s0 idx opt => (s0.readReg32 (argReg idx)).truncate 8 = optByte opt }

/-- Generic `RustValAbi` builder for `NonZero<T>` across all 12 integer widths (1 GP register
    for `w ≤ 64`, 2 even-aligned GP registers for `w = 128`; `0` = `None`). -/
abbrev mkNonZeroAbi {w : Nat} (name : String) (base : RustValAbi (BitVec w)) :
    RustValAbi (BitVec w) where
  ty := mkNonZeroTy name base.ty
  retHolds sf v := v ≠ (0 : BitVec w) ∧ base.retHolds sf v
  optionRetHolds sf
    | none => base.retHolds sf (0 : BitVec w)
    | some v => v ≠ (0 : BitVec w) ∧ base.retHolds sf v
  argRegs := base.argRegs
  argHolds s0 idx v := v ≠ (0 : BitVec w) ∧ base.argHolds s0 idx v
  optionTy := mkOptionNonZeroTy name base.ty
  optionArgRegs := base.argRegs
  optionArgHolds s0 idx
    | none => base.argHolds s0 idx (0 : BitVec w)
    | some v => v ≠ (0 : BitVec w) ∧ base.argHolds s0 idx v

namespace RustValAbi

/-- `bool` carries LLVM `noundef zeroext` (`i1`), requiring full 32-bit `0#32`/`1#32` in `Wn`,
    whereas `Option<bool>` (`0|1|2` niche) is LLVM `i8` with `ExtKind::None`. -/
def bool : RustValAbi Bool :=
  { mkEnum8Abi RustTy.bool (fun b => if b then 1#8 else 0#8) 2#8 with
    retHolds := fun sf b => sf.readReg32 .x0 = if b then 1#32 else 0#32
    argHolds := fun s0 idx b => s0.readReg32 (argReg idx) = if b then 1#32 else 0#32 }

def u8 : RustValAbi (BitVec 8) where
  ty := RustTy.u8
  retHolds sf v := (sf.readReg32 .x0).truncate 8 = v
  optionRetHolds sf opt := optionU8.holds sf opt
  argRegs := 1
  argHolds s0 idx v := (s0.readReg32 (argReg idx)).truncate 8 = v
  optionTy := mkTaggedOptionTy RustTy.u8 (fun ro p b => pts8 ro p (if b then 1#8 else 0#8))
  optionArgRegs := 2
  optionArgHolds s0 idx
    | none => s0.readReg32 (argReg idx) = 0#32
    | some v =>
      s0.readReg32 (argReg idx) = 1#32 ∧
      (s0.readReg32 (argReg (idx + 1))).truncate 8 = v

def u16 : RustValAbi (BitVec 16) where
  ty := RustTy.u16
  retHolds sf v := (sf.readReg32 .x0).truncate 16 = v
  optionRetHolds sf opt := optionU16.holds sf opt
  argRegs := 1
  argHolds s0 idx v := (s0.readReg32 (argReg idx)).truncate 16 = v
  optionTy := mkTaggedOptionTy RustTy.u16 (fun ro p b => pts16 ro p (if b then 1#16 else 0#16))
  optionArgRegs := 2
  optionArgHolds s0 idx
    | none => (s0.readReg32 (argReg idx)).truncate 16 = 0#16
    | some v =>
      (s0.readReg32 (argReg idx)).truncate 16 = 1#16 ∧
      (s0.readReg32 (argReg (idx + 1))).truncate 16 = v

def u32 : RustValAbi (BitVec 32) where
  ty := RustTy.u32
  retHolds sf v := sf.readReg32 .x0 = v
  optionRetHolds sf opt := optionU32.holds sf opt
  argRegs := 1
  argHolds s0 idx v := s0.readReg32 (argReg idx) = v
  optionTy := mkTaggedOptionTy RustTy.u32 (fun ro p b => pts32 ro p (if b then 1#32 else 0#32))
  optionArgRegs := 2
  optionArgHolds s0 idx
    | none => s0.readReg32 (argReg idx) = 0#32
    | some v => s0.readReg32 (argReg idx) = 1#32 ∧ s0.readReg32 (argReg (idx + 1)) = v

def u64 : RustValAbi (BitVec 64) where
  ty := RustTy.u64
  retHolds sf v := sf.readReg64 .x0 = v
  optionRetHolds sf opt := optionU64.holds sf opt
  argRegs := 1
  argHolds s0 idx v := s0.readReg64 (argReg idx) = v
  optionTy := RustTy.optionTagged64 RustTy.u64
  optionArgRegs := 2
  optionArgHolds s0 idx
    | none => s0.readReg64 (argReg idx) = 0#64
    | some v => s0.readReg64 (argReg idx) = 1#64 ∧ s0.readReg64 (argReg (idx + 1)) = v

def usize : RustValAbi (BitVec 64) :=
  { u64 with ty := RustTy.usize, optionTy := RustTy.optionTagged64 RustTy.usize }

def i8 : RustValAbi (BitVec 8) :=
  { u8 with
    ty := RustTy.i8
    optionTy := mkTaggedOptionTy RustTy.i8 (fun ro p b => pts8 ro p (if b then 1#8 else 0#8)) }

def i16 : RustValAbi (BitVec 16) :=
  { u16 with
    ty := RustTy.i16
    optionTy := mkTaggedOptionTy RustTy.i16 (fun ro p b => pts16 ro p (if b then 1#16 else 0#16)) }

def i32 : RustValAbi (BitVec 32) :=
  { u32 with
    ty := RustTy.i32
    optionTy := mkTaggedOptionTy RustTy.i32 (fun ro p b => pts32 ro p (if b then 1#32 else 0#32)) }

def i64 : RustValAbi (BitVec 64) :=
  { u64 with ty := RustTy.i64, optionTy := RustTy.optionTagged64 RustTy.i64 }

def isize : RustValAbi (BitVec 64) :=
  { u64 with ty := RustTy.isize, optionTy := RustTy.optionTagged64 RustTy.isize }

/-- `char`: `Option<char>` collapses into a single 32-bit register niche (`W0 = 0xffff_ffff#32`
    for `None`, valid Unicode scalar in `W0` for `Some`). -/
def char : RustValAbi (BitVec 32) where
  ty := RustTy.char
  retHolds sf c := charWf c ∧ sf.readReg32 .x0 = c
  optionRetHolds sf opt := optionChar.holds sf opt
  argRegs := 1
  argHolds s0 idx c := charWf c ∧ s0.readReg32 (argReg idx) = c
  optionTy :=
    RustTy.ofRo "Option<char>" 4 4
      (fun ro p opt =>
        match opt with
        | none => pts32 ro p 0xffff_ffff#32
        | some c => ⌜charWf c⌝ ∗ pts32 ro p c)
      (fun opt => match opt with | none => True | some c => charWf c)
  optionArgRegs := 1
  optionArgHolds s0 idx
    | none => s0.readReg32 (argReg idx) = 0xffff_ffff#32
    | some c => charWf c ∧ s0.readReg32 (argReg idx) = c

/-- `u128`: 16-byte aligned value passed in an even-aligned GP register pair `(X_2k = lo, X_{2k+1} = hi)`.
    `Option<u128>` is 32 bytes (align 16): passed in 4 even-aligned GP registers (`X_2k..X_{2k+3}`:
    tag `i128` in `(X_2k, X_{2k+1})`, payload in `(X_{2k+2}, X_{2k+3})`), and returned via `sret`
    (`X8`, using `optionU128At`); `optionRetHolds` fails closed (`False`) because `Option<u128>` is
    never returned in registers under AAPCS64. -/
def u128 : RustValAbi (BitVec 128) where
  ty := RustTy.u128
  retHolds sf v :=
    sf.readReg64 .x0 = v.extractLsb' 0 64 ∧ sf.readReg64 .x1 = v.extractLsb' 64 64
  optionRetHolds _ _ := False
  argRegs := 2
  argHolds s0 idx v :=
    s0.readReg64 (argReg idx) = v.extractLsb' 0 64 ∧
    s0.readReg64 (argReg (idx + 1)) = v.extractLsb' 64 64
  optionTy :=
    { tyName := "Option<u128>", size := 32, align := 16
      ownAt := optionU128At
      shrAt := optionU128ShrAt }
  optionArgRegs := 4
  optionArgHolds s0 idx
    | none =>
      s0.readReg64 (argReg idx) = 0#64 ∧
      s0.readReg64 (argReg (idx + 1)) = 0#64
    | some v =>
      s0.readReg64 (argReg idx) = 1#64 ∧
      s0.readReg64 (argReg (idx + 1)) = 0#64 ∧
      s0.readReg64 (argReg (idx + 2)) = v.extractLsb' 0 64 ∧
      s0.readReg64 (argReg (idx + 3)) = v.extractLsb' 64 64

/-- `i128`: identical AArch64 AAPCS64 register & `sret` layout to `u128`. -/
def i128 : RustValAbi (BitVec 128) :=
  { u128 with ty := RustTy.i128, optionTy := { u128.optionTy with tyName := "Option<i128>" } }

def nonZeroU8    : RustValAbi (BitVec 8)   := mkNonZeroAbi "core::num::NonZeroU8"    RustValAbi.u8
def nonZeroU16   : RustValAbi (BitVec 16)  := mkNonZeroAbi "core::num::NonZeroU16"   RustValAbi.u16
def nonZeroU32   : RustValAbi (BitVec 32)  := mkNonZeroAbi "core::num::NonZeroU32"   RustValAbi.u32
def nonZeroU64   : RustValAbi (BitVec 64)  :=
  { mkNonZeroAbi "core::num::NonZeroU64" RustValAbi.u64 with
    ty := RustTy.nonZeroU64
    optionTy := RustTy.optionNonZeroU64
    optionRetHolds := fun sf opt => optionNonNull64.holds sf opt }
def nonZeroU128  : RustValAbi (BitVec 128) := mkNonZeroAbi "core::num::NonZeroU128"  RustValAbi.u128
def nonZeroUsize : RustValAbi (BitVec 64)  := mkNonZeroAbi "core::num::NonZeroUsize" RustValAbi.usize
def nonZeroI8    : RustValAbi (BitVec 8)   := mkNonZeroAbi "core::num::NonZeroI8"    RustValAbi.i8
def nonZeroI16   : RustValAbi (BitVec 16)  := mkNonZeroAbi "core::num::NonZeroI16"   RustValAbi.i16
def nonZeroI32   : RustValAbi (BitVec 32)  := mkNonZeroAbi "core::num::NonZeroI32"   RustValAbi.i32
def nonZeroI64   : RustValAbi (BitVec 64)  := mkNonZeroAbi "core::num::NonZeroI64"   RustValAbi.i64
def nonZeroI128  : RustValAbi (BitVec 128) := mkNonZeroAbi "core::num::NonZeroI128"  RustValAbi.i128
def nonZeroIsize : RustValAbi (BitVec 64)  := mkNonZeroAbi "core::num::NonZeroIsize" RustValAbi.isize

/-- `core::num::Saturating<T>` is `#[repr(transparent)]` over `T`. -/
abbrev saturating {T : Type} (abi : RustValAbi T) : RustValAbi T := abi

/-- `core::num::Wrapping<T>` is `#[repr(transparent)]` over `T`. -/
abbrev wrapping {T : Type} (abi : RustValAbi T) : RustValAbi T := abi

/-- Raw pointers (`*const T` / `*mut T`) as 64-bit addresses. -/
abbrev rawPtr : RustValAbi (BitVec 64) := RustValAbi.u64

/-- `core::ptr::NonNull<T>` as non-zero 64-bit address with null-niche `Option<NonNull<T>>`. -/
abbrev nonNull : RustValAbi (BitVec 64) := RustValAbi.nonZeroU64

/-- `core::cmp::Ordering`: 1-byte `#[repr(i8)]` register ABI with `0xfe#8` niche for `Option`. -/
def ordering : RustValAbi Ordering :=
  mkEnum8Abi RustTy.ordering orderingToByte 0xfe#8

end RustValAbi

/-! ## Composite Register & `sret` ABI Predicates (`Result`, Nested `Option`, Tuples, Arrays, FP) -/

/-- By-value `Result<T, E>` argument predicate for 64-bit `ScalarPair` types (`X_idx = 0|1`,
    payload in `idx + 1`). -/
def resultValArgHolds {OsExt VmExt T E : Type} (abiOk : RustValAbi T) (abiErr : RustValAbi E)
    (s0 : CpuState OsExt VmExt) (idx : Nat) : Except E T → Prop
  | .ok v => s0.readReg64 (argReg idx) = 0#64 ∧ abiOk.argHolds s0 (idx + 1) v
  | .error e => s0.readReg64 (argReg idx) = 1#64 ∧ abiErr.argHolds s0 (idx + 1) e

/-- By-value `Result<T, E>` return predicate for 64-bit `ScalarPair` types (`X0 = 0|1`, `X1 = payload`). -/
def result64RetHolds {OsExt VmExt T E : Type} (abiOk : RustValAbi T) (abiErr : RustValAbi E)
    (sf : CpuState OsExt VmExt) : Except E T → Prop :=
  resultValArgHolds abiOk abiErr sf 0

/-- By-value `Result<(), E>` argument predicate (`{ i64, i64 }`: `0` = `Ok(())`, `1` = `Err(e)`). -/
def resultUnitArgHolds {OsExt VmExt E : Type} (abiErr : RustValAbi E)
    (s0 : CpuState OsExt VmExt) (idx : Nat) : Except E Unit → Prop
  | .ok () => s0.readReg64 (argReg idx) = 0#64
  | .error e => s0.readReg64 (argReg idx) = 1#64 ∧ abiErr.argHolds s0 (idx + 1) e

/-- By-value `Result<(), E>` return predicate (`X0 = 0` `Ok(())`, `X0 = 1 ∧ X1 = e` `Err(e)`). -/
def resultUnitRetHolds {OsExt VmExt E : Type} (abiErr : RustValAbi E)
    (sf : CpuState OsExt VmExt) : Except E Unit → Prop :=
  resultUnitArgHolds abiErr sf 0

/-- By-value `Result<u8, u8>` / `Result<i8, i8>` argument predicate (`{ i1 zeroext, i8 }` in
    `(W_idx, W_{idx+1}[7:0])`, matching `resultU8`). -/
def resultU8ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (idx : Nat) :
    Except (BitVec 8) (BitVec 8) → Prop
  | .ok v => s0.readReg32 (argReg idx) = 0#32 ∧ (s0.readReg32 (argReg (idx + 1))).truncate 8 = v
  | .error e => s0.readReg32 (argReg idx) = 1#32 ∧ (s0.readReg32 (argReg (idx + 1))).truncate 8 = e

/-- Single-register null-niche `Result<(), NonZeroU64>` / `Result<(), NonNull<T>>` argument
    predicate (`X_idx = 0` `Ok(())`, `X_idx = e ≠ 0` `Err(e)`, matching `resultUnitNonZero64`). -/
def resultUnitNonZero64ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (idx : Nat) :
    Except (BitVec 64) Unit → Prop
  | .ok () => s0.readReg64 (argReg idx) = 0#64
  | .error e => e ≠ 0#64 ∧ s0.readReg64 (argReg idx) = e

/-- Nested niche `Option<Option<NonZeroU64>>` argument predicate (`{ i64, i64 }` `range(0, 2)`,
    matching `optionOptionNonZero64`). -/
def optionOptionNonZero64ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (idx : Nat) :
    Option (Option (BitVec 64)) → Prop
  | none => s0.readReg64 (argReg idx) = 0#64
  | some none => s0.readReg64 (argReg idx) = 1#64 ∧ s0.readReg64 (argReg (idx + 1)) = 0#64
  | some (some v) => v ≠ 0#64 ∧ s0.readReg64 (argReg idx) = 1#64 ∧ s0.readReg64 (argReg (idx + 1)) = v

/-- Nested niche `Result<Option<NonZeroU64>, u64>` argument predicate (`{ i64, i64 }`,
    matching `resultOptionNonZero64`). -/
def resultOptionNonZero64ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (idx : Nat) :
    Except (BitVec 64) (Option (BitVec 64)) → Prop
  | .ok none => s0.readReg64 (argReg idx) = 0#64 ∧ s0.readReg64 (argReg (idx + 1)) = 0#64
  | .ok (some v) => v ≠ 0#64 ∧ s0.readReg64 (argReg idx) = 0#64 ∧ s0.readReg64 (argReg (idx + 1)) = v
  | .error e => s0.readReg64 (argReg idx) = 1#64 ∧ s0.readReg64 (argReg (idx + 1)) = e

/-- Null-niche fat slice pointer `Option<NonNull<[T]>>` argument predicate (`X_idx = 0` `None`,
    `p ≠ 0 ∧ X_idx = p ∧ X_{idx+1} = n` `Some((p, n))`, matching `optionNonNullSlice`). -/
def optionNonNullSliceArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (idx : Nat) :
    Option (BitVec 64 × BitVec 64) → Prop
  | none => s0.readReg64 (argReg idx) = 0#64
  | some (p, n) => p ≠ 0#64 ∧ s0.readReg64 (argReg idx) = p ∧ s0.readReg64 (argReg (idx + 1)) = n

/-- `Option<Option<u64>>` argument predicate (`{ i64, i64 }`: `2` = `None`, `0` = `Some(None)`,
    `1` = `Some(Some(v))`). -/
def optionOption64ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (idx : Nat) :
    Option (Option (BitVec 64)) → Prop
  | none => s0.readReg64 (argReg idx) = 2#64
  | some none => s0.readReg64 (argReg idx) = 0#64
  | some (some v) => s0.readReg64 (argReg idx) = 1#64 ∧ s0.readReg64 (argReg (idx + 1)) = v

/-- `Option<Option<u64>>` return predicate, delegating to `optionOption64`. -/
abbrev optionOption64RetHolds {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) :
    Option (Option (BitVec 64)) → Prop :=
  optionOption64.holds sf

/-- `Option<Result<u64, u64>>` argument predicate (`{ i64, i64 }`: `2` = `None`, `0` = `Some(Ok(v))`,
    `1` = `Some(Err(e))`). -/
def optionResult64ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (idx : Nat) :
    Option (Except (BitVec 64) (BitVec 64)) → Prop
  | none => s0.readReg64 (argReg idx) = 2#64
  | some (.ok v) => s0.readReg64 (argReg idx) = 0#64 ∧ s0.readReg64 (argReg (idx + 1)) = v
  | some (.error e) => s0.readReg64 (argReg idx) = 1#64 ∧ s0.readReg64 (argReg (idx + 1)) = e

/-- `Option<Result<u64, u64>>` return predicate, delegating to `optionResult64`. -/
abbrev optionResult64RetHolds {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) :
    Option (Except (BitVec 64) (BitVec 64)) → Prop :=
  optionResult64.holds sf

/-- `Result<Option<u64>, u64>` 16-byte align-8 `sret` / indirect-ptr layout (`[+0]=0` `Ok(None)`,
    `[+0]=1,[+8]=v` `Ok(Some(v))`, `[+0]=2,[+8]=e` `Err(e)`). -/
def resultOption64Mode (ro : Bool) (p : BitVec 64) : Except (BitVec 64) (Option (BitVec 64)) → SepProp
  | .ok none => withInlinePad ro (p + 8#64) 8 (pts64 ro p 0#64)
  | .ok (some v) => pts64 ro p 1#64 ∗ pts64 ro (p + 8#64) v
  | .error e => pts64 ro p 2#64 ∗ pts64 ro (p + 8#64) e

/-- Exclusive read-write `Result<Option<u64>, u64>` at `p` (16B align 8). -/
def resultOption64At (p : BitVec 64) : Except (BitVec 64) (Option (BitVec 64)) → SepProp :=
  resultOption64Mode false p

/-- Duplicable read-only `Result<Option<u64>, u64>` at `p` (16B align 8). -/
def resultOption64Shr (p : BitVec 64) : Except (BitVec 64) (Option (BitVec 64)) → SepProp :=
  resultOption64Mode true p

/-- By-value `(T, bool)` argument predicate (`w ≤ 64`: `{ iN, i1 zeroext }` in 2 GP regs;
    `u128`/`i128`: 3 GP regs `(X_{2k}, X_{2k+1}, W_{2k+2} = 0#32|1#32)`). -/
def tupleValBoolArgHolds {OsExt VmExt T : Type} (abi : RustValAbi T)
    (s0 : CpuState OsExt VmExt) (idx : Nat) (p : T × Bool) : Prop :=
  abi.argHolds s0 idx p.1 ∧
  s0.readReg32 (argReg (idx + abi.argRegs)) = if p.2 then 1#32 else 0#32

/-- By-value `(T, bool)` return predicate for `w ≤ 64`, delegating to `tupleValBoolRet`. -/
abbrev tupleValBoolRetHolds {OsExt VmExt T : Type} (abi : RustValAbi T)
    (sf : CpuState OsExt VmExt) (p : T × Bool) : Prop :=
  tupleValBoolRet abi.retHolds sf p

/-- `(u128/i128, bool)` 32-byte align-16 layout (`[+0..+16]=val`, `[+16]=bool`, `[+17..+32]` pad). -/
def tupleValBool128Mode (ro : Bool) (p : BitVec 64) (v : BitVec 128 × Bool) : SepProp :=
  pts128 ro p v.1 ∗
  withInlinePad ro (p + 17#64) 15 (pts8 ro (p + 16#64) (if v.2 then 1#8 else 0#8))

/-- Exclusive read-write `(u128/i128, bool)` `sret([32 x i8]) align 16` layout. -/
def tupleValBool128At (p : BitVec 64) (v : BitVec 128 × Bool) : SepProp :=
  tupleValBool128Mode false p v

/-- Duplicable read-only `(u128/i128, bool)` 32-byte align-16 layout. -/
def tupleValBool128Shr (p : BitVec 64) (v : BitVec 128 × Bool) : SepProp :=
  tupleValBool128Mode true p v

/-- By-value `(A, B)` argument predicate in adjacent GP registers (`abiA.argRegs + abiB.argRegs`). -/
def tuplePairArgHolds {OsExt VmExt A B : Type} (abiA : RustValAbi A) (abiB : RustValAbi B)
    (s0 : CpuState OsExt VmExt) (idx : Nat) (p : A × B) : Prop :=
  abiA.argHolds s0 idx p.1 ∧ abiB.argHolds s0 (idx + abiA.argRegs) p.2

/-- By-value `(A, B)` return predicate for `w ≤ 64` scalars (`{ iN, iM }` in `(X0/W0, X1/W1)`).
    For 128-bit pairs returned via `sret`, use `tuplePair128At`. -/
def tuplePairRetHolds {OsExt VmExt A B : Type} (abiA : RustValAbi A) (abiB : RustValAbi B)
    (sf : CpuState OsExt VmExt) (p : A × B) : Prop :=
  abiA.retHolds sf p.1 ∧ abiB.argHolds sf abiA.argRegs p.2

/-- `(u128, u128)` / `(i128, i128)` 32-byte align-16 layout (`[+0..+16]=fst`, `[+16..+32]=snd`). -/
def tuplePair128Mode (ro : Bool) (p : BitVec 64) (v : BitVec 128 × BitVec 128) : SepProp :=
  pts128 ro p v.1 ∗ pts128 ro (p + 16#64) v.2

/-- Exclusive read-write `(u128, u128)` / `(i128, i128)` `sret([32 x i8]) align 16` layout. -/
def tuplePair128At (p : BitVec 64) (v : BitVec 128 × BitVec 128) : SepProp :=
  tuplePair128Mode false p v

/-- Duplicable read-only `(u128, u128)` / `(i128, i128)` 32-byte align-16 layout. -/
def tuplePair128Shr (p : BitVec 64) (v : BitVec 128 × BitVec 128) : SepProp :=
  tuplePair128Mode true p v

/-- Register-passed byte array `[u8; n]` for `n ≤ 8` (little-endian packed `i(8n)` in a single GP
    register, e.g. `n ∈ {1, 2, 4, 8}`). -/
def arrayBytesRegArgHolds {OsExt VmExt : Type} (n : Nat) (s0 : CpuState OsExt VmExt) (idx : Nat)
    (bs : List (BitVec 8)) : Prop :=
  bs.length = n ∧
  (s0.readReg64 (argReg idx)).truncate (n * 8) = (word64OfBytesLE bs 0).truncate (n * 8)

/-- Register-returned byte array `[u8; n]` for `n ≤ 8` in `X0`/`W0`. -/
def arrayBytesRegRetHolds {OsExt VmExt : Type} (n : Nat) (sf : CpuState OsExt VmExt)
    (bs : List (BitVec 8)) : Prop :=
  arrayBytesRegArgHolds n sf 0 bs

/-! ## IEEE-754 `f32` & `f64` AAPCS64 FP-Register ABI (`V0..V7`) -/

/-- `f32` passed in SIMD/FP register `S_{vidx}` (`V_{vidx}[31:0]`). -/
def f32ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (vidx : Nat) (x : BitVec 32) : Prop :=
  s0.readVReg32 (vargReg vidx) = x

/-- `f32` returned in `S0` (`V0[31:0]`). -/
def f32RetHolds {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) (x : BitVec 32) : Prop :=
  f32ArgHolds sf 0 x

/-- `f64` passed in SIMD/FP register `D_{vidx}` (`V_{vidx}[63:0]`). -/
def f64ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (vidx : Nat) (x : BitVec 64) : Prop :=
  s0.readVReg64 (vargReg vidx) = x

/-- `f64` returned in `D0` (`V0[63:0]`). -/
def f64RetHolds {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) (x : BitVec 64) : Prop :=
  f64ArgHolds sf 0 x

/-- `Option<f32>` mixed GP+FP argument ABI (`{ i32, float }` in `(W_{gidx}, S_{vidx})`). -/
def optionF32ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (gidx vidx : Nat) :
    Option (BitVec 32) → Prop
  | none => s0.readReg32 (argReg gidx) = 0#32
  | some x => s0.readReg32 (argReg gidx) = 1#32 ∧ s0.readVReg32 (vargReg vidx) = x

/-- `Option<f32>` mixed GP+FP return ABI, delegating to `optionF32`. -/
abbrev optionF32RetHolds {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) :
    Option (BitVec 32) → Prop :=
  optionF32.holds sf

/-- `Option<f64>` mixed GP+FP argument ABI (`{ i64, double }` in `(X_{gidx}, D_{vidx})`). -/
def optionF64ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (gidx vidx : Nat) :
    Option (BitVec 64) → Prop
  | none => s0.readReg64 (argReg gidx) = 0#64
  | some x => s0.readReg64 (argReg gidx) = 1#64 ∧ s0.readVReg64 (vargReg vidx) = x

/-- `Option<f64>` mixed GP+FP return ABI, delegating to `optionF64`. -/
abbrev optionF64RetHolds {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) :
    Option (BitVec 64) → Prop :=
  optionF64.holds sf

/-- `(f32, f32)` HFA argument ABI (`S_{vidx}`, `S_{vidx+1}`). -/
def pairF32ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (vidx : Nat)
    (p : BitVec 32 × BitVec 32) : Prop :=
  s0.readVReg32 (vargReg vidx) = p.1 ∧ s0.readVReg32 (vargReg (vidx + 1)) = p.2

/-- `(f32, f32)` HFA return ABI, delegating to `pairF32`. -/
abbrev pairF32RetHolds {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) :
    (BitVec 32 × BitVec 32) → Prop :=
  pairF32.holds sf

/-- `(f64, f64)` HFA argument ABI (`D_{vidx}`, `D_{vidx+1}`). -/
def pairF64ArgHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (vidx : Nat)
    (p : BitVec 64 × BitVec 64) : Prop :=
  s0.readVReg64 (vargReg vidx) = p.1 ∧ s0.readVReg64 (vargReg (vidx + 1)) = p.2

/-- `(f64, f64)` HFA return ABI, delegating to `pairF64`. -/
abbrev pairF64RetHolds {OsExt VmExt : Type} (sf : CpuState OsExt VmExt) :
    (BitVec 64 × BitVec 64) → Prop :=
  pairF64.holds sf

end Specs.Dsl.RustAbi
