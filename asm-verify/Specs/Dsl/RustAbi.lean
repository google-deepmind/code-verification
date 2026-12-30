/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.SepLogic

/-!
# Rust ABI `Option` and `Result` Encoders (`Specs.Dsl.RustAbi`)

- **Role:** Opt-in library specification vocabulary (`Lib::Specs`, `Role::Spec`, `0` `ProofLib` /
  `Iris` imports, `0` theorems). Isolated via `LIBRARY_SPEC_MODULES`.
- **Purpose:** Typed return-value encodings (`RetEnc`) and in-memory predicates for common
  `Option<T>` and `Result<T, E>` layouts under `rustc 1.98.1` (`aarch64-unknown-linux-musl` /
  `aarch64-unknown-linux-gnu`).
-/

set_option autoImplicit false

@[expose] public section

namespace Specs.Dsl.RustAbi

open Arm64 Specs.Dsl
open scoped Specs.Dsl

/-- A typed Rust return-value encoding: `holds sf v` says exit state `sf` returns the Rust value
    represented by `v : α` under the AArch64 ABI. -/
structure RetEnc (α : Type) where
  holds : ∀ {OsExt VmExt : Type}, CpuState OsExt VmExt → α → Prop

/-! ## `ScalarPair` `Option<intN>` (tag register + payload register) -/

/-- `Option<u64>` / `Option<i64>` / `Option<usize>`: LLVM `{ i64, i64 }`.
    `none ↔ X0 = 0` (`X1` unconstrained), `some v ↔ X0 = 1 ∧ X1 = v`. -/
def optionU64 : RetEnc (Option (BitVec 64)) where
  holds sf
    | none => sf.readReg64 .x0 = 0#64
    | some v => sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x1 = v

/-- `Option<u32>` / `Option<i32>`: LLVM `{ i32, i32 }` (`W0` tag, `W1` payload). -/
def optionU32 : RetEnc (Option (BitVec 32)) where
  holds sf
    | none => sf.readReg32 .x0 = 0#32
    | some v => sf.readReg32 .x0 = 1#32 ∧ sf.readReg32 .x1 = v

/-- `Option<u16>` / `Option<i16>`: LLVM `{ i16, i16 }` (`W0[15:0]` tag, `W1[15:0]` payload). -/
def optionU16 : RetEnc (Option (BitVec 16)) where
  holds sf
    | none => (sf.readReg32 .x0).truncate 16 = 0#16
    | some v => (sf.readReg32 .x0).truncate 16 = 1#16 ∧ (sf.readReg32 .x1).truncate 16 = v

/-- `Option<u8>` / `Option<i8>`: LLVM `{ i1, i8 }` (`W0 = 0#32`/`1#32` tag, `W1[7:0]` payload). -/
def optionU8 : RetEnc (Option (BitVec 8)) where
  holds sf
    | none => sf.readReg32 .x0 = 0#32
    | some v => sf.readReg32 .x0 = 1#32 ∧ (sf.readReg32 .x1).truncate 8 = v

/-! ## Niche-encoded `Option` and fat-slice pointers -/

/-- `Option<&T>` / `Option<&mut T>` / `Option<Box<T>>` / `Option<NonNull<T>>` /
    `Option<NonZeroU64>`: null niche in `X0`. -/
def optionNonNull64 : RetEnc (Option (BitVec 64)) where
  holds sf
    | none => sf.readReg64 .x0 = 0#64
    | some p => p ≠ 0#64 ∧ sf.readReg64 .x0 = p

/-- `Option<NonZeroU32>`: zero niche in `W0`. -/
def optionNonZero32 : RetEnc (Option (BitVec 32)) where
  holds sf
    | none => sf.readReg32 .x0 = 0#32
    | some v => v ≠ 0#32 ∧ sf.readReg32 .x0 = v

/-- `Option<NonZeroU8>` / `Option<NonZeroI8>`: zero niche in `W0[7:0]` (LLVM `i8`, no `zeroext`). -/
def optionNonZeroU8 : RetEnc (Option (BitVec 8)) where
  holds sf
    | none => (sf.readReg32 .x0).truncate 8 = 0#8
    | some v => v ≠ 0#8 ∧ (sf.readReg32 .x0).truncate 8 = v

/-- `Option<NonZeroU16>` / `Option<NonZeroI16>`: zero niche in `W0[15:0]` (LLVM `i16`, no `zeroext`). -/
def optionNonZeroU16 : RetEnc (Option (BitVec 16)) where
  holds sf
    | none => (sf.readReg32 .x0).truncate 16 = 0#16
    | some v => v ≠ 0#16 ∧ (sf.readReg32 .x0).truncate 16 = v

/-- `Option<NonZeroU128>` / `Option<NonZeroI128>`: zero niche in `(X0, X1)` (LLVM `i128`). -/
def optionNonZeroU128 : RetEnc (Option (BitVec 128)) where
  holds sf
    | none => sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = 0#64
    | some v =>
        v ≠ 0#128 ∧
        sf.readReg64 .x0 = v.extractLsb' 0 64 ∧
        sf.readReg64 .x1 = v.extractLsb' 64 64

/-- Valid Unicode scalar value (`char` invariant): `c ≤ 0x10FFFF` and not a UTF-16 surrogate
    (`0xD800..=0xDFFF`). -/
def charWf (c : BitVec 32) : Prop :=
  c.toNat ≤ 0x10ffff ∧ ¬ (0xd800 ≤ c.toNat ∧ c.toNat ≤ 0xdfff)

/-- `Option<char>`: niche `W0 = 0xffff_ffff#32` (`-1`) for `None`, valid Unicode scalar in `W0`
    for `Some(c)`. -/
def optionChar : RetEnc (Option (BitVec 32)) where
  holds sf
    | none => sf.readReg32 .x0 = 0xffff_ffff#32
    | some c => charWf c ∧ sf.readReg32 .x0 = c

/-- `Option<Option<u64>>` (also `usize`/`i64`): LLVM `{ i64, i64 }` with `X0 = 2` `None`,
    `X0 = 0` `Some(None)`, and `X0 = 1 ∧ X1 = v` `Some(Some(v))`. -/
def optionOption64 : RetEnc (Option (Option (BitVec 64))) where
  holds sf
    | none => sf.readReg64 .x0 = 2#64
    | some none => sf.readReg64 .x0 = 0#64
    | some (some v) => sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x1 = v

/-- `Option<Result<u64, u64>>` (also `usize`/`i64`): LLVM `{ i64, i64 }` with `X0 = 2` `None`,
    `X0 = 0 ∧ X1 = v` `Some(Ok(v))`, and `X0 = 1 ∧ X1 = e` `Some(Err(e))`. -/
def optionResult64 : RetEnc (Option (Except (BitVec 64) (BitVec 64))) where
  holds sf
    | none => sf.readReg64 .x0 = 2#64
    | some (.ok v) => sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = v
    | some (.error e) => sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x1 = e

/-- `Option<Option<NonZeroU64>>` (also `Option<Option<&T>>` / `Option<Option<NonNull<T>>>`):
    LLVM `{ i64, i64 }` `range(0, 2)` (`X0 = 0` `None`, `X0 = 1 ∧ X1 = 0` `Some(None)`,
    `X0 = 1 ∧ X1 = v ≠ 0` `Some(Some(v))`). -/
def optionOptionNonZero64 : RetEnc (Option (Option (BitVec 64))) where
  holds sf
    | none => sf.readReg64 .x0 = 0#64
    | some none => sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x1 = 0#64
    | some (some v) => v ≠ 0#64 ∧ sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x1 = v

/-- Raw fat slice pointer `*const [T]` / `*mut [T]` (and `*const str` / `*mut str`):
    LLVM `{ ptr, i64 }` in `(X0, X1)` (data pointer may be null). -/
def rawSlicePtr : RetEnc (BitVec 64 × BitVec 64) where
  holds sf p := sf.readReg64 .x0 = p.1 ∧ sf.readReg64 .x1 = p.2

/-- Non-null fat slice pointer `NonNull<[T]>` (also `&[T]`, `&mut [T]`, `&str`, `Box<[T]>`):
    LLVM `{ ptr, i64 }` in `(X0, X1)` with non-null data pointer `p.1 ≠ 0#64`. -/
def nonNullSlice : RetEnc (BitVec 64 × BitVec 64) where
  holds sf p := p.1 ≠ 0#64 ∧ sf.readReg64 .x0 = p.1 ∧ sf.readReg64 .x1 = p.2

/-- `Option<&[T]>` / `Option<&str>`: null niche in data pointer `X0`, length in `X1`. -/
def optionSlice : RetEnc (Option (BitVec 64 × BitVec 64)) where
  holds sf
    | none => sf.readReg64 .x0 = 0#64
    | some (p, n) => p ≠ 0#64 ∧ sf.readReg64 .x0 = p ∧ sf.readReg64 .x1 = n

/-- `Option<NonNull<[T]>>`: null niche in data pointer `X0`, length in `X1` (identical to
    `optionSlice`). -/
abbrev optionNonNullSlice : RetEnc (Option (BitVec 64 × BitVec 64)) := optionSlice

/-! ## `ScalarPair` `Result<T, E>` (`0` = `Ok`, `1` = `Err`) -/

/-- `Result<u64, u64>` (also `usize`/`i64`): LLVM `{ i64, i64 }`. -/
def resultU64 : RetEnc (Except (BitVec 64) (BitVec 64)) where
  holds sf
    | .ok v => sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = v
    | .error e => sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x1 = e

/-- `Result<u64, ()>` (also `usize`/`i64`): LLVM `{ i64, i64 }`; `X1` unconstrained on `Err`. -/
def resultU64Unit : RetEnc (Except Unit (BitVec 64)) where
  holds sf
    | .ok v => sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = v
    | .error () => sf.readReg64 .x0 = 1#64

/-- `Result<u32, u32>` (also `i32`): LLVM `{ i32, i32 }`. -/
def resultU32 : RetEnc (Except (BitVec 32) (BitVec 32)) where
  holds sf
    | .ok v => sf.readReg32 .x0 = 0#32 ∧ sf.readReg32 .x1 = v
    | .error e => sf.readReg32 .x0 = 1#32 ∧ sf.readReg32 .x1 = e

/-- `Result<(), u32>`: LLVM `{ i32, i32 }`; `W1` unconstrained on `Ok`. -/
def resultUnitU32 : RetEnc (Except (BitVec 32) Unit) where
  holds sf
    | .ok () => sf.readReg32 .x0 = 0#32
    | .error e => sf.readReg32 .x0 = 1#32 ∧ sf.readReg32 .x1 = e

/-- `Result<u8, E>` (also `i8`): LLVM `{ i1, i8 }` (`W0 = 0#32`/`1#32` tag, `W1[7:0]` payload). -/
def resultU8 : RetEnc (Except (BitVec 8) (BitVec 8)) where
  holds sf
    | .ok v => sf.readReg32 .x0 = 0#32 ∧ (sf.readReg32 .x1).truncate 8 = v
    | .error e => sf.readReg32 .x0 = 1#32 ∧ (sf.readReg32 .x1).truncate 8 = e

/-- `Result<Option<NonZeroU64>, u64>` (also `usize`/`i64` error): LLVM `{ i64, i64 }`
    (`X0 = 0 ∧ X1 = 0` `Ok(None)`, `X0 = 0 ∧ X1 = v ≠ 0` `Ok(Some(v))`, `X0 = 1 ∧ X1 = e` `Err(e)`). -/
def resultOptionNonZero64 : RetEnc (Except (BitVec 64) (Option (BitVec 64))) where
  holds sf
    | .ok none => sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = 0#64
    | .ok (some v) => v ≠ 0#64 ∧ sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = v
    | .error e => sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x1 = e

/-- `Result<(), NonZeroU64>` (also `Result<(), NonNull<T>>`): single-register null niche in `X0`
    (`X0 = 0` `Ok(())`, `X0 = e ≠ 0` `Err(e)`). -/
def resultUnitNonZero64 : RetEnc (Except (BitVec 64) Unit) where
  holds sf
    | .ok () => sf.readReg64 .x0 = 0#64
    | .error e => e ≠ 0#64 ∧ sf.readReg64 .x0 = e

/-! ## Floating-point `Option` / HFA pairs & `(T, bool)` tuples -/

/-- `Option<f32>`: LLVM `{ i32, float }` (`W0 = 0#32` `None`, `W0 = 1#32 ∧ S0 = x` `Some(x)`). -/
def optionF32 : RetEnc (Option (BitVec 32)) where
  holds sf
    | none => sf.readReg32 .x0 = 0#32
    | some x => sf.readReg32 .x0 = 1#32 ∧ sf.readVReg32 0#5 = x

/-- `Option<f64>`: LLVM `{ i64, double }` (`X0 = 0#64` `None`, `X0 = 1#64 ∧ D0 = x` `Some(x)`). -/
def optionF64 : RetEnc (Option (BitVec 64)) where
  holds sf
    | none => sf.readReg64 .x0 = 0#64
    | some x => sf.readReg64 .x0 = 1#64 ∧ sf.readVReg64 0#5 = x

/-- `(f32, f32)` HFA return: LLVM `{ float, float }` in `(S0, S1)`. -/
def pairF32 : RetEnc (BitVec 32 × BitVec 32) where
  holds sf p := sf.readVReg32 0#5 = p.1 ∧ sf.readVReg32 1#5 = p.2

/-- `(f64, f64)` HFA return: LLVM `{ double, double }` in `(D0, D1)`. -/
def pairF64 : RetEnc (BitVec 64 × BitVec 64) where
  holds sf p := sf.readVReg64 0#5 = p.1 ∧ sf.readVReg64 1#5 = p.2

/-- `(T, bool)` return encoder for any single-GP-register `first : RetEnc α` (`X0`/`W0` for `T`,
    full 32-bit `0#32`/`1#32` in `W1` for `bool`, matching `rustc 1.98.1` `{ iN, i1 }`). -/
def pairValBool {α : Type} (first : RetEnc α) : RetEnc (α × Bool) where
  holds sf p :=
    first.holds sf p.1 ∧ sf.readReg32 .x1 = if p.2 then 1#32 else 0#32

/-- Predicate form of `pairValBool`: `(T, bool)` return holds in `sf` when `firstRet sf p.1`
    holds in `X0`/`W0` and `W1 = 0#32`/`1#32` encodes `p.2`. -/
def tupleValBoolRet {α OsExt VmExt : Type} (firstRet : CpuState OsExt VmExt → α → Prop)
    (sf : CpuState OsExt VmExt) (p : α × Bool) : Prop :=
  firstRet sf p.1 ∧ sf.readReg32 .x1 = if p.2 then 1#32 else 0#32

/-- `(u64, bool)` / `(i64, bool)` / `(usize, bool)` return: LLVM `{ i64, i1 }` (`X0`, `W1 = 0|1`). -/
def pairU64Bool : RetEnc (BitVec 64 × Bool) where
  holds sf p :=
    sf.readReg64 .x0 = p.1 ∧ sf.readReg32 .x1 = if p.2 then 1#32 else 0#32

/-- `(u32, bool)` / `(i32, bool)` return: LLVM `{ i32, i1 }` (`W0`, `W1 = 0|1`). -/
def pairU32Bool : RetEnc (BitVec 32 × Bool) where
  holds sf p :=
    sf.readReg32 .x0 = p.1 ∧ sf.readReg32 .x1 = if p.2 then 1#32 else 0#32

/-- `(u16, bool)` / `(i16, bool)` return: LLVM `{ i16, i1 }` (`W0[15:0]`, `W1 = 0|1`). -/
def pairU16Bool : RetEnc (BitVec 16 × Bool) where
  holds sf p :=
    (sf.readReg32 .x0).truncate 16 = p.1 ∧ sf.readReg32 .x1 = if p.2 then 1#32 else 0#32

/-- `(u8, bool)` / `(i8, bool)` return: LLVM `{ i8, i1 }` (`W0[7:0]`, `W1 = 0|1`). -/
def pairU8Bool : RetEnc (BitVec 8 × Bool) where
  holds sf p :=
    (sf.readReg32 .x0).truncate 8 = p.1 ∧ sf.readReg32 .x1 = if p.2 then 1#32 else 0#32

/-! ## In-memory `Option` (sret buffers and struct fields) -/

/-- `Option<T>` of size `size` at `p` with a `usize::MAX` capacity niche at offset 0. -/
def optionCapNicheAt {α : Type} (size : Nat) (inner : BitVec 64 → α → SepProp)
    (p : BitVec 64) : Option α → SepProp
  | none => (p ↦₆₄ 0xffff_ffff_ffff_ffff#64) ∗ memRegion (p + 8#64) (size - 8)
  | some x => inner p x

/-- `Option<T>` at `p` with an explicit 8-byte tag word (`0` = `None`, `1` = `Some`). -/
def optionTagged64At {α : Type} (payloadSize : Nat) (inner : BitVec 64 → α → SepProp)
    (p : BitVec 64) : Option α → SepProp
  | none => (p ↦₆₄ 0#64) ∗ memRegion (p + 8#64) payloadSize
  | some x => (p ↦₆₄ 1#64) ∗ inner (p + 8#64) x

/-- Shared read-only `Option<T>` at `p` with an explicit 8-byte tag word (`0` = `None`,
    `1` = `Some`), mapping the inactive payload via `memRegionRO` so all
    `dereferenceable(8 + payloadSize)` bytes are readable. -/
def optionTagged64ShrAt {α : Type} (payloadSize : Nat) (inner : BitVec 64 → α → SepProp)
    (p : BitVec 64) : Option α → SepProp
  | none => (p ↦₆₄ᵣ 0#64) ∗ memRegionRO (p + 8#64) payloadSize
  | some x => (p ↦₆₄ᵣ 1#64) ∗ inner (p + 8#64) x

/-- `Option<u128>` / `Option<i128>` at `p` (32 bytes, align 16, exclusive read-write):
    16-byte `i128` tag (`0#128` = `None`, `1#128` = `Some`) at `[p, p + 16)` followed by
    16-byte payload (or `memRegion (p + 16#64) 16` on `None`). -/
def optionU128At (p : BitVec 64) : Option (BitVec 128) → SepProp
  | none => (p ↦₁₂₈ 0#128) ∗ memRegion (p + 16#64) 16
  | some v => (p ↦₁₂₈ 1#128) ∗ ((p + 16#64) ↦₁₂₈ v)

/-- Shared read-only `Option<u128>` / `Option<i128>` at `p` (32 bytes, align 16):
    16-byte `i128` tag via `pointsTo128RO` and inactive payload via `memRegionRO` so all 32
    `dereferenceable(32)` bytes are readable. -/
def optionU128ShrAt (p : BitVec 64) : Option (BitVec 128) → SepProp
  | none => (p ↦₁₂₈ᵣ 0#128) ∗ memRegionRO (p + 16#64) 16
  | some v => (p ↦₁₂₈ᵣ 1#128) ∗ ((p + 16#64) ↦₁₂₈ᵣ v)

end Specs.Dsl.RustAbi
