/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Specs.Dsl
import ProofLib.Arm64.Logic.DslBridge

/-!
# Regression & Soundness Tests for `Specs.Dsl.{RustAbi,RustLayout,RustContainers}`

Verifies:
1. RFC 3629 UTF-8 (`utf8Valid`, `utf8Chars`) and Unicode scalar (`charWf`) boundary behavior;
2. Mode-parameterized spatial helpers, `roundUpAlign`, `RustTy` size/alignment/padding invariants
   (primitives, all 12 `NonZero<T>` widths, `Ordering`, `Option`, `Result`, `#[repr(C)]` pairs,
   fixed arrays, opaque buffers, `RcInner`, and nested containers);
3. `RustValAbi` & composite AArch64 register/`sret` ABI agreement with `Specs.Dsl.RustAbi`,
   including `bool` `zeroext`, `u128` fail-closed register `Option`, `Ordering` niche, byte-array
   LE packing, FP scalar/`Option`/HFA pairs, and OS-parametric non-Linux instantiation;
4. Constructive `Specs.Dsl.Heap` soundness proofs: shared-borrow (`shrAt`) self-aliasing vs
   exclusive (`ownAt`) non-aliasing, constructive non-vacuity heap witnesses for every container,
   smart pointer, and iterator (including empty, contiguous, and wrapped `VecDeque` ring buffers),
   and negative boundary rejections (null, misalignment, 64-bit wraparound, `isizeMax`, invalid
   UTF-8, zero `NonZero`, zero refcounts, `len > cap`, `head ≥ cap`);
5. `rust_spec` elaboration with `RustTy.{ownSemType,shrSemType}`, `optionOption64`,
   `optionResult64`, `valRetEnc`/`optionValRetEnc`, `ElfLib.initialEnvWitness`, negative
   `#guard_msgs` checks, and an end-to-end `AtomSep.DslBridge.abiCallOk_to_subroutine_ok` lift.
-/

set_option autoImplicit false

namespace ProofLib.Testing.RustAbiLayoutTests

open Arm64 AtomSep AtomSep.DslBridge Specs.Dsl Specs.Dsl.RustAbi
open scoped Specs.Dsl

/-! ## 1. Unicode Scalar (`charWf`) & RFC 3629 UTF-8 Boundary Tests -/

private local instance (c : BitVec 32) : Decidable (charWf c) :=
  inferInstanceAs (Decidable (c.toNat ≤ 0x10ffff ∧ ¬ (0xd800 ≤ c.toNat ∧ c.toNat ≤ 0xdfff)))

private local instance (bs : List (BitVec 8)) : Decidable (utf8Valid bs) :=
  inferInstanceAs (Decidable ((utf8DecodeAux bs.length bs).isSome = true))

example : charWf 0x0000_0000#32 := by decide
example : charWf 0x0000_007f#32 := by decide
example : charWf 0x0000_d7ff#32 := by decide
example : ¬ charWf 0x0000_d800#32 := by decide
example : ¬ charWf 0x0000_dfff#32 := by decide
example : charWf 0x0000_e000#32 := by decide
example : charWf 0x0010_ffff#32 := by decide
example : ¬ charWf 0x0011_0000#32 := by decide
example : ¬ charWf 0xffff_ffff#32 := by decide

-- Valid UTF-8 across empty and all 1-, 2-, 3-, and 4-byte RFC 3629 boundary classes.
example : utf8Valid [] := rfl
example : utf8Chars [] = [] := rfl
example : utf8Valid [0x68#8, 0x69#8] := rfl
example : utf8Chars [0x68#8, 0x69#8] = [0x68#32, 0x69#32] := rfl
example : utf8Valid [0xc2#8, 0x80#8] ∧ utf8Chars [0xc2#8, 0x80#8] = [0x80#32] := ⟨rfl, rfl⟩
example : utf8Valid [0xdf#8, 0xbf#8] ∧ utf8Chars [0xdf#8, 0xbf#8] = [0x7ff#32] := ⟨rfl, rfl⟩
example : utf8Valid [0xe0#8, 0xa0#8, 0x80#8] ∧ utf8Chars [0xe0#8, 0xa0#8, 0x80#8] = [0x800#32] := ⟨rfl, rfl⟩
example : utf8Valid [0xed#8, 0x9f#8, 0xbf#8] ∧ utf8Chars [0xed#8, 0x9f#8, 0xbf#8] = [0xd7ff#32] := ⟨rfl, rfl⟩
example : utf8Valid [0xee#8, 0x80#8, 0x80#8] ∧ utf8Chars [0xee#8, 0x80#8, 0x80#8] = [0xe000#32] := ⟨rfl, rfl⟩
example : utf8Valid [0xef#8, 0xbf#8, 0xbf#8] ∧ utf8Chars [0xef#8, 0xbf#8, 0xbf#8] = [0xffff#32] := ⟨rfl, rfl⟩
example : utf8Valid [0xf0#8, 0x90#8, 0x80#8, 0x80#8] ∧
    utf8Chars [0xf0#8, 0x90#8, 0x80#8, 0x80#8] = [0x10000#32] := ⟨rfl, rfl⟩
example : utf8Valid [0xf4#8, 0x8f#8, 0xbf#8, 0xbf#8] ∧
    utf8Chars [0xf4#8, 0x8f#8, 0xbf#8, 0xbf#8] = [0x10ffff#32] := ⟨rfl, rfl⟩
example :
    let bs : List (BitVec 8) :=
      [0x41#8, 0xc3#8, 0xa9#8, 0xe2#8, 0x82#8, 0xac#8, 0xf0#8, 0x9f#8, 0x98#8, 0x80#8]
    utf8Valid bs ∧ utf8Chars bs = [0x41#32, 0xe9#32, 0x20ac#32, 0x1f600#32] := ⟨rfl, rfl⟩

-- Invalid UTF-8: bare continuation, overlongs, UTF-16 surrogates, > U+10FFFF, invalid leads, truncated.
example : ¬ utf8Valid [0x80#8] := by decide
example : ¬ utf8Valid [0xc0#8, 0x80#8] := by decide
example : ¬ utf8Valid [0xc1#8, 0xbf#8] := by decide
example : ¬ utf8Valid [0xe0#8, 0x9f#8, 0xbf#8] := by decide
example : ¬ utf8Valid [0xed#8, 0xa0#8, 0x80#8] := by decide
example : ¬ utf8Valid [0xed#8, 0xbf#8, 0xbf#8] := by decide
example : ¬ utf8Valid [0xf0#8, 0x8f#8, 0xbf#8, 0xbf#8] := by decide
example : ¬ utf8Valid [0xf4#8, 0x90#8, 0x80#8, 0x80#8] := by decide
example : ¬ utf8Valid [0xf5#8, 0x80#8, 0x80#8, 0x80#8] := by decide
example : ¬ utf8Valid [0xff#8] := by decide
example : ¬ utf8Valid [0xc2#8] := by decide
example : ¬ utf8Valid [0xe2#8, 0x82#8] := by decide
example : ¬ utf8Valid [0xf0#8, 0x9f#8, 0x98#8] := by decide

/-! ## 2. Spatial Helpers, Alignment, and `RustTy` Layout Invariants -/

example (p : BitVec 64) (v8 : BitVec 8) (v16 : BitVec 16) (v32 : BitVec 32)
    (v64 : BitVec 64) (v128 : BitVec 128) (bs : List (BitVec 8)) (P : Specs.Dsl.SepProp) :
    pts8 false p v8 = (p ↦₈ v8) ∧ pts8 true p v8 = (p ↦₈ᵣ v8) ∧
    pts16 false p v16 = (p ↦₁₆ v16) ∧ pts16 true p v16 = (p ↦₁₆ᵣ v16) ∧
    pts32 false p v32 = (p ↦₃₂ v32) ∧ pts32 true p v32 = (p ↦₃₂ᵣ v32) ∧
    pts64 false p v64 = (p ↦₆₄ v64) ∧ pts64 true p v64 = (p ↦₆₄ᵣ v64) ∧
    pts128 false p v128 = (p ↦₁₂₈ v128) ∧ pts128 true p v128 = (p ↦₁₂₈ᵣ v128) ∧
    ptsBytes false p bs = (p ↦ₛ bs) ∧ ptsBytes true p bs = (p ↦ᵣ bs) ∧
    withPad false p 8 P = (P ∗ memRegion p 8) ∧ withPad true p 8 P = P ∧
    withInlinePad false p 0 P = P ∧ withInlinePad true p 0 P = P ∧
    withInlinePad false p 4 P = (P ∗ memRegion p 4) ∧
    withInlinePad true p 4 P = (P ∗ memRegionRO p 4) ∧
    withInlineMidPad false p 0 P = P ∧ withInlineMidPad true p 0 P = P ∧
    withInlineMidPad false p 4 P = (memRegion p 4 ∗ P) ∧
    withInlineMidPad true p 4 P = (memRegionRO p 4 ∗ P) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    roundUpAlign 0 8 = 0 ∧ roundUpAlign 1 0 = 1 ∧ roundUpAlign 7 1 = 7 ∧
    roundUpAlign 1 8 = 8 ∧ roundUpAlign 8 8 = 8 ∧ roundUpAlign 9 8 = 16 ∧
    roundUpAlign 16 16 = 16 ∧ roundUpAlign 17 16 = 32 ∧ roundUpAlign 25 8 = 32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Exact `(size, align)` table checks across all primitive, wrapper, composite, and container `RustTy`s.
example :
    (RustTy.bool.size, RustTy.bool.align) = (1, 1) ∧
    (RustTy.u8.size, RustTy.u8.align) = (1, 1) ∧
    (RustTy.u16.size, RustTy.u16.align) = (2, 2) ∧
    (RustTy.u32.size, RustTy.u32.align) = (4, 4) ∧
    (RustTy.u64.size, RustTy.u64.align) = (8, 8) ∧
    (RustTy.u128.size, RustTy.u128.align) = (16, 16) ∧
    (RustTy.usize.size, RustTy.usize.align) = (8, 8) ∧
    (RustTy.i8.size, RustTy.i8.align) = (1, 1) ∧
    (RustTy.i16.size, RustTy.i16.align) = (2, 2) ∧
    (RustTy.i32.size, RustTy.i32.align) = (4, 4) ∧
    (RustTy.i64.size, RustTy.i64.align) = (8, 8) ∧
    (RustTy.i128.size, RustTy.i128.align) = (16, 16) ∧
    (RustTy.isize.size, RustTy.isize.align) = (8, 8) ∧
    (RustTy.f32.size, RustTy.f32.align) = (4, 4) ∧
    (RustTy.f64.size, RustTy.f64.align) = (8, 8) ∧
    (RustTy.char.size, RustTy.char.align) = (4, 4) ∧
    (RustTy.ordering.size, RustTy.ordering.align) = (1, 1) ∧
    (RustTy.nonZeroU8.size, RustTy.nonZeroU8.align) = (1, 1) ∧
    (RustTy.nonZeroU16.size, RustTy.nonZeroU16.align) = (2, 2) ∧
    (RustTy.nonZeroU32.size, RustTy.nonZeroU32.align) = (4, 4) ∧
    (RustTy.nonZeroU64.size, RustTy.nonZeroU64.align) = (8, 8) ∧
    (RustTy.nonZeroU128.size, RustTy.nonZeroU128.align) = (16, 16) ∧
    (RustTy.nonZeroI128.size, RustTy.nonZeroI128.align) = (16, 16) ∧
    (RustTy.rawPtr.size, RustTy.rawPtr.align) = (8, 8) ∧
    (RustTy.nonNull.size, RustTy.nonNull.align) = (8, 8) ∧
    (RustTy.optionNonZeroU64.size, RustTy.optionNonZeroU64.align) = (8, 8) ∧
    ((RustTy.optionTagged64 RustTy.u64).size, (RustTy.optionTagged64 RustTy.u64).align) = (16, 8) ∧
    ((RustTy.resultTagged64 RustTy.u64 RustTy.u32).size, (RustTy.resultTagged64 RustTy.u64 RustTy.u32).align) = (16, 8) ∧
    ((RustTy.fixedArray RustTy.u16 8).size, (RustTy.fixedArray RustTy.u16 8).align) = (16, 2) ∧
    ((RustTy.opaqueBuf "scratch" 20 1).size, (RustTy.opaqueBuf "scratch" 20 1).align) = (20, 1) ∧
    ((RustTy.vec RustTy.u64).size, (RustTy.vec RustTy.u64).align) = (24, 8) ∧
    (RustTy.string.size, RustTy.string.align) = (24, 8) ∧
    ((RustTy.box RustTy.u128).size, (RustTy.box RustTy.u128).align) = (8, 8) ∧
    (RustTy.range.size, RustTy.range.align) = (16, 8) ∧
    ((RustTy.vecDeque RustTy.u64).size, (RustTy.vecDeque RustTy.u64).align) = (32, 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Exact `#[repr(C)]` pair layout (zero padding, interior padding, and trailing padding in own/shr).
example (p : BitVec 64) (a b : BitVec 64) (x : BitVec 8) :
    (RustTy.reprCPair RustTy.u64 RustTy.u64).size = 16 ∧
    (RustTy.reprCPair RustTy.u64 RustTy.u64).align = 8 ∧
    (RustTy.reprCPair RustTy.u64 RustTy.u64).ownAt p (a, b) = ((p ↦₆₄ a) ∗ ((p + 8#64) ↦₆₄ b)) ∧
    (RustTy.reprCPair RustTy.u64 RustTy.u64).shrAt p (a, b) = ((p ↦₆₄ᵣ a) ∗ ((p + 8#64) ↦₆₄ᵣ b)) ∧
    (RustTy.reprCPair RustTy.u8 RustTy.u64).size = 16 ∧
    (RustTy.reprCPair RustTy.u8 RustTy.u64).ownAt p (x, a) =
      ((p ↦₈ x) ∗ (memRegion (p + 1#64) 7 ∗ ((p + 8#64) ↦₆₄ a))) ∧
    (RustTy.reprCPair RustTy.u8 RustTy.u64).shrAt p (x, a) =
      ((p ↦₈ᵣ x) ∗ (memRegionRO (p + 1#64) 7 ∗ ((p + 8#64) ↦₆₄ᵣ a))) ∧
    (RustTy.reprCPair RustTy.u64 RustTy.u8).size = 16 ∧
    (RustTy.reprCPair RustTy.u64 RustTy.u8).ownAt p (a, x) =
      (((p ↦₆₄ a) ∗ ((p + 8#64) ↦₈ x)) ∗ memRegion (p + 9#64) 7) ∧
    (RustTy.reprCPair RustTy.u64 RustTy.u8).shrAt p (a, x) =
      (((p ↦₆₄ᵣ a) ∗ ((p + 8#64) ↦₈ᵣ x)) ∗ memRegionRO (p + 9#64) 7) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Exact `resultTagged64` union trailing padding and `mkTaggedOptionTy` inline padding.
example (p : BitVec 64) (v : BitVec 64) (e : BitVec 32) :
    (RustTy.resultTagged64 RustTy.u64 RustTy.u32).ownAt p (.ok v) =
      ((p ↦₆₄ 0#64) ∗ ((p + 8#64) ↦₆₄ v)) ∧
    (RustTy.resultTagged64 RustTy.u64 RustTy.u32).ownAt p (.error e) =
      (((p ↦₆₄ 1#64) ∗ ((p + 8#64) ↦₃₂ e)) ∗ memRegion (p + 12#64) 4) ∧
    (RustTy.resultTagged64 RustTy.u64 RustTy.u32).shrAt p (.error e) =
      (((p ↦₆₄ᵣ 1#64) ∗ ((p + 8#64) ↦₃₂ᵣ e)) ∗ memRegionRO (p + 12#64) 4) ∧
    RustValAbi.u8.optionTy.ownAt p none = ((p ↦₈ 0#8) ∗ memRegion (p + 1#64) 1) ∧
    RustValAbi.u8.optionTy.shrAt p none = ((p ↦₈ᵣ 0#8) ∗ memRegionRO (p + 1#64) 1) ∧
    RustValAbi.i8.optionTy.tyName = "Option<i8>" ∧
    RustValAbi.i16.optionTy.tyName = "Option<i16>" ∧
    RustValAbi.i32.optionTy.tyName = "Option<i32>" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Exact `#[repr(C)] RcInner<T>` field offset, alignment, and total rounded size.
example :
    (rcValOff RustTy.u8, rcInnerAlign RustTy.u8, rcInnerSize RustTy.u8) = (16, 8, 24) ∧
    (rcValOff RustTy.u64, rcInnerAlign RustTy.u64, rcInnerSize RustTy.u64) = (16, 8, 24) ∧
    (rcValOff RustTy.u128, rcInnerAlign RustTy.u128, rcInnerSize RustTy.u128) = (16, 16, 32) ∧
    (let r24a16 : RustTy Unit := RustTy.opaqueBuf "A16" 24 16
     (rcValOff r24a16, rcInnerAlign r24a16, rcInnerSize r24a16) = (16, 16, 48)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. `RustValAbi` & Composite Register/`sret` ABI Agreement & OS-Parametricity -/

-- Exact agreement between `RustValAbi.*.optionRetHolds` and `Specs.Dsl.RustAbi.*` `RetEnc`s.
example (sf : State) (o8 : Option (BitVec 8)) (o16 : Option (BitVec 16))
    (o32 : Option (BitVec 32)) (o64 : Option (BitVec 64)) :
    RustValAbi.u8.optionRetHolds sf o8 = optionU8.holds sf o8 ∧
    RustValAbi.u16.optionRetHolds sf o16 = optionU16.holds sf o16 ∧
    RustValAbi.u32.optionRetHolds sf o32 = optionU32.holds sf o32 ∧
    RustValAbi.u64.optionRetHolds sf o64 = optionU64.holds sf o64 ∧
    RustValAbi.char.optionRetHolds sf o32 = optionChar.holds sf o32 ∧
    RustValAbi.nonZeroU64.optionRetHolds sf o64 = optionNonNull64.holds sf o64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem nonZero_optionRetHolds_iff_retEnc (sf : State) :
    (∀ o : Option (BitVec 8), RustValAbi.nonZeroU8.optionRetHolds sf o ↔ optionNonZeroU8.holds sf o) ∧
    (∀ o : Option (BitVec 16), RustValAbi.nonZeroU16.optionRetHolds sf o ↔ optionNonZeroU16.holds sf o) ∧
    (∀ o : Option (BitVec 32), RustValAbi.nonZeroU32.optionRetHolds sf o ↔ optionNonZero32.holds sf o) ∧
    (∀ o : Option (BitVec 128), RustValAbi.nonZeroU128.optionRetHolds sf o ↔ optionNonZeroU128.holds sf o) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o; cases o <;> rfl
  · intro o; cases o <;> rfl
  · intro o; cases o <;> rfl
  · intro o; cases o <;> simp [RustValAbi.nonZeroU128, RustValAbi.u128, optionNonZeroU128]

-- `bool` enforces full 32-bit `zeroext` (`0x101#32` rejected), while `Option<bool>` uses low byte niche `2#8`.
example (sf : State) (h : sf.readReg32 .x0 = 0x101#32) :
    ¬ RustValAbi.bool.retHolds sf true := by
  simp [RustValAbi.bool, h]

example (sf : State) (h : sf.readReg32 .x0 = 0xab02#32) :
    RustValAbi.bool.optionRetHolds sf none := by
  simp [RustValAbi.bool, h]

-- `Option<u128>` register return fails closed (`False`), while `Option<NonZeroU128>` uses `(X0, X1)`.
example (sf : State) (o : Option (BitVec 128)) :
    RustValAbi.u128.optionRetHolds sf o = False := rfl

example (sf : State) (h0 : sf.readReg64 .x0 = 0#64) (h1 : sf.readReg64 .x1 = 0#64) :
    RustValAbi.nonZeroU128.optionRetHolds sf none := by
  simp [RustValAbi.nonZeroU128, RustValAbi.u128, h0, h1]

-- `Ordering` (`#[repr(i8)]`) and `Option<Ordering>` (`0xfe#8` niche).
example (sf : State) :
    RustValAbi.ordering.retHolds sf .lt = ((sf.readReg32 .x0).truncate 8 = 0xff#8) ∧
    RustValAbi.ordering.retHolds sf .eq = ((sf.readReg32 .x0).truncate 8 = 0x00#8) ∧
    RustValAbi.ordering.retHolds sf .gt = ((sf.readReg32 .x0).truncate 8 = 0x01#8) ∧
    RustValAbi.ordering.optionRetHolds sf none = ((sf.readReg32 .x0).truncate 8 = 0xfe#8) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Composite register/`sret` ABI predicates: `Result`, nested `Option`, tuples, byte arrays, and FP.
example (s0 sf : State) (p : BitVec 64) (v128 w128 : BitVec 128) (f32a f32b : BitVec 32)
    (f64a f64b : BitVec 64) :
    result64RetHolds RustValAbi.u64 RustValAbi.u32 sf (.error 7#32) =
      (sf.readReg64 .x0 = 1#64 ∧ sf.readReg32 .x1 = 7#32) ∧
    resultUnitRetHolds RustValAbi.u64 sf (.ok ()) = (sf.readReg64 .x0 = 0#64) ∧
    resultU8ArgHolds s0 2 (.ok 9#8) =
      (s0.readReg32 (.gpr 2#5) = 0#32 ∧ (s0.readReg32 (.gpr 3#5)).truncate 8 = 9#8) ∧
    resultUnitNonZero64ArgHolds s0 0 (.error 42#64) = (42#64 ≠ 0#64 ∧ s0.readReg64 .x0 = 42#64) ∧
    optionOptionNonZero64ArgHolds s0 0 (some none) =
      (s0.readReg64 .x0 = 1#64 ∧ s0.readReg64 .x1 = 0#64) ∧
    resultOptionNonZero64ArgHolds s0 0 (.ok (some 5#64)) =
      (5#64 ≠ 0#64 ∧ s0.readReg64 .x0 = 0#64 ∧ s0.readReg64 .x1 = 5#64) ∧
    optionNonNullSliceArgHolds s0 0 none = (s0.readReg64 .x0 = 0#64) ∧
    optionOption64RetHolds sf none = (sf.readReg64 .x0 = 2#64) ∧
    optionResult64RetHolds sf (some (.ok 99#64)) =
      (sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = 99#64) ∧
    resultOption64At p (.ok none) = ((p ↦₆₄ 0#64) ∗ memRegion (p + 8#64) 8) ∧
    resultOption64Shr p (.ok none) = ((p ↦₆₄ᵣ 0#64) ∗ memRegionRO (p + 8#64) 8) ∧
    tupleValBoolArgHolds RustValAbi.u128 s0 0 (v128, true) =
      ((s0.readReg64 .x0 = v128.extractLsb' 0 64 ∧ s0.readReg64 .x1 = v128.extractLsb' 64 64) ∧
       s0.readReg32 (.gpr 2#5) = 1#32) ∧
    tupleValBool128At p (v128, false) =
      ((p ↦₁₂₈ v128) ∗ (((p + 16#64) ↦₈ 0#8) ∗ memRegion (p + 17#64) 15)) ∧
    tupleValBool128Shr p (v128, true) =
      ((p ↦₁₂₈ᵣ v128) ∗ (((p + 16#64) ↦₈ᵣ 1#8) ∗ memRegionRO (p + 17#64) 15)) ∧
    tuplePairRetHolds RustValAbi.u64 RustValAbi.u32 sf (p, 3#32) =
      (sf.readReg64 .x0 = p ∧ sf.readReg32 .x1 = 3#32) ∧
    tuplePair128At p (v128, w128) = ((p ↦₁₂₈ v128) ∗ ((p + 16#64) ↦₁₂₈ w128)) ∧
    tuplePair128Shr p (v128, w128) = ((p ↦₁₂₈ᵣ v128) ∗ ((p + 16#64) ↦₁₂₈ᵣ w128)) ∧
    f32RetHolds sf f32a = (sf.readVReg32 0#5 = f32a) ∧
    f64RetHolds sf f64a = (sf.readVReg64 0#5 = f64a) ∧
    optionF32ArgHolds s0 1 2 (some f32a) = (s0.readReg32 .x1 = 1#32 ∧ s0.readVReg32 2#5 = f32a) ∧
    optionF64ArgHolds s0 1 2 (some f64a) = (s0.readReg64 .x1 = 1#64 ∧ s0.readVReg64 2#5 = f64a) ∧
    pairF32ArgHolds s0 2 (f32a, f32b) = (s0.readVReg32 2#5 = f32a ∧ s0.readVReg32 3#5 = f32b) ∧
    pairF64ArgHolds s0 2 (f64a, f64b) = (s0.readVReg64 2#5 = f64a ∧ s0.readVReg64 3#5 = f64b) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl⟩

-- Little-endian byte-array register packing for `n ∈ {1, 2, 4, 8}` and wrong-length rejection.
example (sf : State) (h : sf.readReg64 .x0 = 0x8877_6655_4433_2211#64) :
    arrayBytesRegRetHolds 1 sf [0x11#8] ∧
    arrayBytesRegRetHolds 2 sf [0x11#8, 0x22#8] ∧
    arrayBytesRegRetHolds 4 sf [0x11#8, 0x22#8, 0x33#8, 0x44#8] ∧
    arrayBytesRegRetHolds 8 sf [0x11#8, 0x22#8, 0x33#8, 0x44#8, 0x55#8, 0x66#8, 0x77#8, 0x88#8] ∧
    ¬ arrayBytesRegRetHolds 4 sf [0x11#8, 0x22#8] := by
  have hx0 : sf.readReg64 (argReg 0) = 0x8877_6655_4433_2211#64 := h
  simp [arrayBytesRegRetHolds, arrayBytesRegArgHolds, hx0, word64OfBytesLE, word32OfBytesLE]

-- OS-parametric instantiation over a non-Linux OS extension (zero Linux coupling).
private structure MockAltOs where
  tag : Nat := 0
  deriving DecidableEq, Repr, Inhabited

example (s : CpuState MockAltOs Unit) (alloc : AllocIfaceFor MockAltOs)
    (tls : TlsIfaceFor MockAltOs) (p : BitVec 64) :
    Prop × Specs.Dsl.SepProp :=
  (RustValAbi.u64.retHolds s 7#64,
   alloc.env s ∗ tls.env s ∗ refRetAt RustTy.u64 s 7#64 ∗ vecAtAlloc alloc RustTy.u64 p [7#64])

/-! ## 4. Constructive `Specs.Dsl.Heap` Soundness, Aliasing & Non-Vacuity Proofs -/

section HeapWitnesses

private def dslMemZero : Mem Unit :=
  { cells := fun _ => some (some (Perm.rw, ()), 0#8) }

private theorem heap_disjoint_empty_left (h : Specs.Dsl.Heap) :
    Specs.Dsl.Heap.empty.Disjoint h :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
   fun _ _ _ _ hr => match hr with | .inl ⟨h1, _⟩ => nomatch h1 | .inr ⟨_, h2⟩ => nomatch h2⟩

private theorem heap_disjoint_empty_right (h : Specs.Dsl.Heap) :
    h.Disjoint Specs.Dsl.Heap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
   fun _ _ _ _ hr => match hr with | .inl ⟨_, h2⟩ => nomatch h2 | .inr ⟨h1, _⟩ => nomatch h1⟩

private theorem heap_union_empty_left (h : Specs.Dsl.Heap) :
    Specs.Dsl.Heap.empty.union h = h := rfl

/-- Bounded-support predicate for a pure physical `Specs.Dsl.Heap` (no ghost state): every mapped
    address lies in `[lo, hi)` (unsigned `Nat` bounds). -/
private def PhysSupported (h : Specs.Dsl.Heap) (lo hi : Nat) : Prop :=
  (∀ a, (a.toNat < lo ∨ hi ≤ a.toNat) → h.phys a = none) ∧
  (∀ γ, h.auth γ = none) ∧
  (∀ γ k, h.frag γ k = none)

private theorem physSupported_empty (lo hi : Nat) :
    PhysSupported Specs.Dsl.Heap.empty lo hi :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem physSupported_mono {h : Specs.Dsl.Heap} {lo hi lo' hi' : Nat}
    (hs : PhysSupported h lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    PhysSupported h lo' hi' :=
  ⟨fun a ha => hs.1 a (by omega), hs.2.1, hs.2.2⟩

private theorem physSupported_disjoint {h1 h2 : Specs.Dsl.Heap} {lo1 hi1 lo2 hi2 : Nat}
    (hs1 : PhysSupported h1 lo1 hi1) (hs2 : PhysSupported h2 lo2 hi2)
    (hsep : hi1 ≤ lo2 ∨ hi2 ≤ lo1) :
    h1.Disjoint h2 := by
  refine ⟨fun a => ?_, fun γ => Or.inl (hs1.2.1 γ), fun γ k => Or.inl (hs1.2.2 γ k),
    fun γ _ k _ hr => ?_⟩
  · rcases hsep with h12 | h21
    · by_cases ha : a.toNat < hi1
      · exact Or.inr (Or.inl (hs2.1 a (Or.inl (by omega))))
      · exact Or.inl (hs1.1 a (Or.inr (by omega)))
    · by_cases ha : a.toNat < hi2
      · exact Or.inl (hs1.1 a (Or.inl (by omega)))
      · exact Or.inr (Or.inl (hs2.1 a (Or.inr (by omega))))
  · rcases hr with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hs1.2.1] at h; cases h
    · rw [hs2.2.1] at h; cases h

private theorem physSupported_union {h1 h2 : Specs.Dsl.Heap} {lo1 hi1 lo2 hi2 : Nat}
    (hs1 : PhysSupported h1 lo1 hi1) (hs2 : PhysSupported h2 lo2 hi2) :
    PhysSupported (h1.union h2) (Nat.min lo1 lo2) (Nat.max hi1 hi2) := by
  refine ⟨fun a ha => ?_, fun γ => ?_, fun γ k => ?_⟩
  · have h1n : h1.phys a = none := hs1.1 a (by
      rcases ha with hlt | hge
      · exact Or.inl (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))
      · exact Or.inr (Nat.le_trans (Nat.le_max_left _ _) hge))
    have h2n : h2.phys a = none := hs2.1 a (by
      rcases ha with hlt | hge
      · exact Or.inl (Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _))
      · exact Or.inr (Nat.le_trans (Nat.le_max_right _ _) hge))
    simp [Specs.Dsl.Heap.union, h1n, h2n]
  · simp [Specs.Dsl.Heap.union, hs1.2.1 γ, hs2.2.1 γ]
  · simp [Specs.Dsl.Heap.union, hs1.2.2 γ k, hs2.2.2 γ k]

private theorem exists_sepConj_disjoint {P Q : Specs.Dsl.SepProp} {lo1 hi1 lo2 hi2 : Nat}
    (hP : ∃ h, P.holds h ∧ PhysSupported h lo1 hi1)
    (hQ : ∃ h, Q.holds h ∧ PhysSupported h lo2 hi2)
    (hsep : hi1 ≤ lo2 ∨ hi2 ≤ lo1) :
    ∃ h, (P ∗ Q).holds h ∧ PhysSupported h (Nat.min lo1 lo2) (Nat.max hi1 hi2) := by
  obtain ⟨h1, hp1, hs1⟩ := hP
  obtain ⟨h2, hp2, hs2⟩ := hQ
  exact ⟨h1.union h2, ⟨h1, h2, physSupported_disjoint hs1 hs2 hsep, rfl, hp1, hp2⟩,
    physSupported_union hs1 hs2⟩

private theorem exists_sepConj_lr {P Q : Specs.Dsl.SepProp} {lo1 hi1 lo2 hi2 : Nat}
    (hP : ∃ h, P.holds h ∧ PhysSupported h lo1 hi1)
    (hQ : ∃ h, Q.holds h ∧ PhysSupported h lo2 hi2)
    (hsep : hi1 ≤ lo2) (hlo : lo1 ≤ lo2) (hhi : hi1 ≤ hi2) :
    ∃ h, (P ∗ Q).holds h ∧ PhysSupported h lo1 hi2 := by
  obtain ⟨h, hh, hs⟩ := exists_sepConj_disjoint hP hQ (Or.inl hsep)
  exact ⟨h, hh, physSupported_mono hs (Nat.le_min.mpr ⟨Nat.le_refl _, hlo⟩)
    (Nat.max_le.mpr ⟨hhi, Nat.le_refl _⟩)⟩

private theorem exists_pure_sepConj {φ : Prop} {P : Specs.Dsl.SepProp} {lo hi : Nat}
    (hφ : φ) (hP : ∃ h, P.holds h ∧ PhysSupported h lo hi) :
    ∃ h, (⌜φ⌝ ∗ P).holds h ∧ PhysSupported h lo hi := by
  obtain ⟨h, hp, hs⟩ := hP
  exact ⟨h, ⟨Specs.Dsl.Heap.empty, h, heap_disjoint_empty_left h, rfl, ⟨rfl, hφ⟩, hp⟩, hs⟩

private theorem exists_emp (lo hi : Nat) :
    ∃ h, (Specs.Dsl.emp).holds h ∧ PhysSupported h lo hi :=
  ⟨Specs.Dsl.Heap.empty, rfl, physSupported_empty lo hi⟩

private theorem exists_pointsTo8 (a : BitVec 64) (v : BitVec 8) :
    ∃ h, (a ↦₈ v).holds h ∧ PhysSupported h a.toNat (a.toNat + 1) := by
  refine ⟨Specs.Dsl.Heap.singleton a v, rfl, ?_, fun _ => rfl, fun _ _ => rfl⟩
  intro x hx
  have hne : x ≠ a := fun heq => by subst heq; omega
  simp [Specs.Dsl.Heap.singleton, hne]

private theorem exists_pointsTo8RO (a : BitVec 64) (v : BitVec 8) :
    ∃ h, (a ↦₈ᵣ v).holds h ∧ PhysSupported h a.toNat (a.toNat + 1) := by
  refine ⟨Specs.Dsl.Heap.singletonRO a v, rfl, ?_, fun _ => rfl, fun _ _ => rfl⟩
  intro x hx
  have hne : x ≠ a := fun heq => by subst heq; omega
  simp [Specs.Dsl.Heap.singletonRO, hne]

private theorem exists_pts8 (ro : Bool) (a : BitVec 64) (v : BitVec 8) :
    ∃ h, (pts8 ro a v).holds h ∧ PhysSupported h a.toNat (a.toNat + 1) := by
  cases ro
  · exact exists_pointsTo8 a v
  · exact exists_pointsTo8RO a v

private theorem bv_add_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem exists_pts64 (ro : Bool) (a : BitVec 64) (v : BitVec 64)
    (hfit : a.toNat + 8 < 2 ^ 64) :
    ∃ h, (pts64 ro a v).holds h ∧ PhysSupported h a.toNat (a.toNat + 8) := by
  have step : ∀ (k : Nat) (b : BitVec 8), k < 8 →
      ∃ h, (pts8 ro (a + BitVec.ofNat 64 k) b).holds h ∧
        PhysSupported h (a.toNat + k) (a.toNat + k + 1) := by
    intro k b hk
    have hk' := bv_add_toNat (a := a) (k := k) (by omega)
    obtain ⟨h, hh, hs⟩ := exists_pts8 ro (a + BitVec.ofNat 64 k) b
    rw [hk'] at hs
    exact ⟨h, hh, hs⟩
  have h0 := step 0 (v.extractLsb' 0 8) (by omega)
  have h1 := step 1 (v.extractLsb' 8 8) (by omega)
  have h2 := step 2 (v.extractLsb' 16 8) (by omega)
  have h3 := step 3 (v.extractLsb' 24 8) (by omega)
  have h4 := step 4 (v.extractLsb' 32 8) (by omega)
  have h5 := step 5 (v.extractLsb' 40 8) (by omega)
  have h6 := step 6 (v.extractLsb' 48 8) (by omega)
  have h7 := step 7 (v.extractLsb' 56 8) (by omega)
  have h67 := exists_sepConj_lr h6 h7 (by omega) (by omega) (by omega)
  have h57 := exists_sepConj_lr h5 h67 (by omega) (by omega) (by omega)
  have h47 := exists_sepConj_lr h4 h57 (by omega) (by omega) (by omega)
  have h37 := exists_sepConj_lr h3 h47 (by omega) (by omega) (by omega)
  have h27 := exists_sepConj_lr h2 h37 (by omega) (by omega) (by omega)
  have h17 := exists_sepConj_lr h1 h27 (by omega) (by omega) (by omega)
  have h07 := exists_sepConj_lr h0 h17 (by omega) (by omega) (by omega)
  obtain ⟨h, hh, hs⟩ := h07
  refine ⟨h, ?_, physSupported_mono hs (by omega) (by omega)⟩
  cases ro <;> exact hh

private theorem exists_pts128 (ro : Bool) (a : BitVec 64) (v : BitVec 128)
    (hfit : a.toNat + 16 < 2 ^ 64) :
    ∃ h, (pts128 ro a v).holds h ∧ PhysSupported h a.toNat (a.toNat + 16) := by
  have hlo := exists_pts64 ro a (v.extractLsb' 0 64) (by omega)
  have hhi0 := exists_pts64 ro (a + 8#64) (v.extractLsb' 64 64) (by
    have := bv_add_toNat (a := a) (k := 8) (by omega); omega)
  have h8 : (a + 8#64).toNat = a.toNat + 8 := bv_add_toNat (a := a) (k := 8) (by omega)
  rw [h8] at hhi0
  obtain ⟨h, hh, hs⟩ := exists_sepConj_lr hlo hhi0 (by omega) (by omega) (by omega)
  refine ⟨h, ?_, physSupported_mono hs (by omega) (by omega)⟩
  cases ro <;> exact hh

private theorem exists_memRegion (a : BitVec 64) (n : Nat) (hfit : a.toNat + n < 2 ^ 64) :
    ∃ h, (memRegion a n).holds h ∧ PhysSupported h a.toNat (a.toNat + n) := by
  refine ⟨regionHeap a n dslMemZero, ⟨dslMemZero, rfl⟩, ?_, fun _ => rfl, fun _ _ => rfl⟩
  intro x hx
  have hnot : ¬ InRegion a n x := by
    unfold InRegion
    intro hlt
    have hsub : (x - a).toNat =
        if a.toNat ≤ x.toNat then x.toNat - a.toNat else 2 ^ 64 - a.toNat + x.toNat := by
      bv_omega
    rw [hsub] at hlt
    split at hlt <;> omega
  simp [regionHeap, hnot]

private theorem exists_pointsToBytesRO (a : BitVec 64) (bs : List (BitVec 8))
    (hfit : a.toNat + bs.length < 2 ^ 64) :
    ∃ h, (a ↦ᵣ bs).holds h ∧ PhysSupported h a.toNat (a.toNat + bs.length) := by
  induction bs generalizing a with
  | nil => exact exists_emp a.toNat a.toNat
  | cons b bs ih =>
    have h1 : (a + 1#64).toNat = a.toNat + 1 := bv_add_toNat (a := a) (k := 1) (by simp at hfit; omega)
    have hhd := exists_pointsTo8RO a b
    have htl := ih (a + 1#64) (by simp at hfit; omega)
    rw [h1] at htl
    obtain ⟨h, hh, hs⟩ := exists_sepConj_lr hhd htl (by omega) (by omega) (by omega)
    exact ⟨h, hh, physSupported_mono hs (by omega) (by simp; omega)⟩

private theorem exists_memRegionRO (a : BitVec 64) (n : Nat) (hfit : a.toNat + n < 2 ^ 64) :
    ∃ h, (memRegionRO a n).holds h ∧ PhysSupported h a.toNat (a.toNat + n) := by
  have hbs := exists_pointsToBytesRO a (List.replicate n 0#8) (by simp; omega)
  simp only [List.length_replicate] at hbs
  obtain ⟨h, hh, hs⟩ := exists_pure_sepConj (List.length_replicate (n := n) (a := 0#8)) hbs
  exact ⟨h, ⟨List.replicate n 0#8, hh⟩, hs⟩

private theorem exists_sliceElemsU64 (ro : Bool) (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : a.toNat + xs.length * 8 < 2 ^ 64) :
    ∃ h, (sliceElemsAt ro RustTy.u64 a xs).holds h ∧
      PhysSupported h a.toNat (a.toNat + xs.length * 8) := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨h, hh, hs⟩ := exists_emp a.toNat a.toNat
    refine ⟨h, ?_, by simpa using hs⟩
    cases ro <;> exact hh
  | cons x xs ih =>
    have h8 : (a + 8#64).toNat = a.toNat + 8 := bv_add_toNat (a := a) (k := 8) (by simp at hfit; omega)
    have hhd := exists_pts64 ro a x (by simp at hfit; omega)
    have htl := ih (a + 8#64) (by simp at hfit; omega)
    rw [h8] at htl
    obtain ⟨h, hh, hs⟩ := exists_sepConj_lr hhd htl (by omega) (by omega) (by omega)
    refine ⟨h, ?_, physSupported_mono hs (by omega) (by simp; omega)⟩
    cases ro <;> exact hh

private theorem exists_sliceElemsU8 (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8))
    (hfit : a.toNat + bs.length < 2 ^ 64) :
    ∃ h, (sliceElemsAt ro RustTy.u8 a bs).holds h ∧
      PhysSupported h a.toNat (a.toNat + bs.length) := by
  induction bs generalizing a with
  | nil =>
    obtain ⟨h, hh, hs⟩ := exists_emp a.toNat a.toNat
    refine ⟨h, ?_, by simpa using hs⟩
    cases ro <;> exact hh
  | cons b bs ih =>
    have h1 : (a + 1#64).toNat = a.toNat + 1 := bv_add_toNat (a := a) (k := 1) (by simp at hfit; omega)
    have hhd := exists_pts8 ro a b
    have htl := ih (a + 1#64) (by simp at hfit; omega)
    rw [h1] at htl
    obtain ⟨h, hh, hs⟩ := exists_sepConj_lr hhd htl (by omega) (by omega) (by omega)
    refine ⟨h, ?_, physSupported_mono hs (by omega) (by simp; omega)⟩
    cases ro <;> exact hh

/-- Purely read-only heaps (`∀ a c, h.phys a = some c → ∃ b, c = .ro b`, zero ghost state) are
    self-disjoint and idempotent under `Heap.union`, witnessing Rust `&T` aliasing. -/
private def IsRoOnly (h : Specs.Dsl.Heap) : Prop :=
  (∀ a c, h.phys a = some c → ∃ b, c = .ro b) ∧
  (∀ γ, h.auth γ = none) ∧
  (∀ γ k, h.frag γ k = none)

private theorem isRoOnly_self_disjoint {h : Specs.Dsl.Heap} (hro : IsRoOnly h) :
    h.Disjoint h := by
  refine ⟨fun a => ?_, fun γ => Or.inl (hro.2.1 γ), fun γ k => Or.inl (hro.2.2 γ k),
    fun γ _ k _ hr => ?_⟩
  · cases hp : h.phys a with
    | none => exact Or.inl rfl
    | some c =>
      obtain ⟨b, rfl⟩ := hro.1 a c hp
      exact Or.inr (Or.inr ⟨b, rfl, rfl⟩)
  · rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hro.2.1] at h1 <;> cases h1

private theorem isRoOnly_self_union (h : Specs.Dsl.Heap) : h.union h = h := by
  cases h with
  | mk phys auth frag =>
    simp only [Specs.Dsl.Heap.union]
    congr 1
    · funext a; cases phys a <;> rfl
    · funext γ; cases auth γ <;> rfl
    · funext γ k; cases frag γ k <;> rfl

private theorem isRoOnly_dup {P : Specs.Dsl.SepProp} {h : Specs.Dsl.Heap}
    (hp : P.holds h) (hro : IsRoOnly h) : (P ∗ P).holds h :=
  ⟨h, h, isRoOnly_self_disjoint hro, (isRoOnly_self_union h).symm, hp, hp⟩

private theorem isRoOnly_empty : IsRoOnly Specs.Dsl.Heap.empty :=
  ⟨fun _ _ h => (by cases h), fun _ => rfl, fun _ _ => rfl⟩

private theorem isRoOnly_singletonRO (a : BitVec 64) (v : BitVec 8) :
    IsRoOnly (Specs.Dsl.Heap.singletonRO a v) := by
  refine ⟨fun x c hc => ?_, fun _ => rfl, fun _ _ => rfl⟩
  simp only [Specs.Dsl.Heap.singletonRO] at hc
  split at hc
  · cases hc; exact ⟨v, rfl⟩
  · cases hc

private theorem isRoOnly_union {h1 h2 : Specs.Dsl.Heap} (r1 : IsRoOnly h1) (r2 : IsRoOnly h2) :
    IsRoOnly (h1.union h2) := by
  refine ⟨fun a c hc => ?_, fun γ => ?_, fun γ k => ?_⟩
  · simp only [Specs.Dsl.Heap.union] at hc
    cases h1p : h1.phys a with
    | some c1 => rw [h1p] at hc; cases hc; exact r1.1 a c h1p
    | none => rw [h1p] at hc; exact r2.1 a c hc
  · simp [Specs.Dsl.Heap.union, r1.2.1 γ, r2.2.1 γ]
  · simp [Specs.Dsl.Heap.union, r1.2.2 γ k, r2.2.2 γ k]

private theorem isRoOnly_of_pointsTo8RO {a : BitVec 64} {v : BitVec 8} {h : Specs.Dsl.Heap}
    (hh : (a ↦₈ᵣ v).holds h) : IsRoOnly h := by
  change h = Specs.Dsl.Heap.singletonRO a v at hh; subst hh; exact isRoOnly_singletonRO a v

private theorem isRoOnly_of_sepConj {P Q : Specs.Dsl.SepProp} {h : Specs.Dsl.Heap}
    (hh : (P ∗ Q).holds h)
    (hP : ∀ h1, P.holds h1 → IsRoOnly h1) (hQ : ∀ h2, Q.holds h2 → IsRoOnly h2) :
    IsRoOnly h := by
  obtain ⟨h1, h2, _, rfl, hp1, hp2⟩ := hh
  exact isRoOnly_union (hP h1 hp1) (hQ h2 hp2)

private theorem isRoOnly_of_pure {φ : Prop} {h : Specs.Dsl.Heap}
    (hh : (Specs.Dsl.SepProp.pure φ).holds h) : IsRoOnly h := by
  rcases hh with ⟨rfl, _⟩; exact isRoOnly_empty

private theorem isRoOnly_of_pointsTo64RO {a v : BitVec 64} {h : Specs.Dsl.Heap}
    (hh : (a ↦₆₄ᵣ v).holds h) : IsRoOnly h := by
  unfold pointsTo64RO at hh
  refine isRoOnly_of_sepConj hh (fun _ => isRoOnly_of_pointsTo8RO) (fun _ h1 =>
    isRoOnly_of_sepConj h1 (fun _ => isRoOnly_of_pointsTo8RO) (fun _ h2 =>
      isRoOnly_of_sepConj h2 (fun _ => isRoOnly_of_pointsTo8RO) (fun _ h3 =>
        isRoOnly_of_sepConj h3 (fun _ => isRoOnly_of_pointsTo8RO) (fun _ h4 =>
          isRoOnly_of_sepConj h4 (fun _ => isRoOnly_of_pointsTo8RO) (fun _ h5 =>
            isRoOnly_of_sepConj h5 (fun _ => isRoOnly_of_pointsTo8RO) (fun _ h6 =>
              isRoOnly_of_sepConj h6 (fun _ => isRoOnly_of_pointsTo8RO)
                (fun _ => isRoOnly_of_pointsTo8RO)))))))

private theorem isRoOnly_of_pointsToBytesRO {a : BitVec 64} {bs : List (BitVec 8)}
    {h : Specs.Dsl.Heap} (hh : (a ↦ᵣ bs).holds h) : IsRoOnly h := by
  induction bs generalizing a h with
  | nil => change h = Specs.Dsl.Heap.empty at hh; subst hh; exact isRoOnly_empty
  | cons b bs ih =>
    exact isRoOnly_of_sepConj hh (fun _ => isRoOnly_of_pointsTo8RO) (fun _ => ih)

private theorem isRoOnly_of_memRegionRO {a : BitVec 64} {n : Nat} {h : Specs.Dsl.Heap}
    (hh : (memRegionRO a n).holds h) : IsRoOnly h := by
  obtain ⟨bs, hh⟩ := hh
  exact isRoOnly_of_sepConj hh (fun _ => isRoOnly_of_pure) (fun _ => isRoOnly_of_pointsToBytesRO)

private theorem isRoOnly_of_sliceElemsShr_u8 {a : BitVec 64} {bs : List (BitVec 8)}
    {h : Specs.Dsl.Heap} (hh : (sliceElemsShr RustTy.u8 a bs).holds h) : IsRoOnly h := by
  induction bs generalizing a h with
  | nil => change h = Specs.Dsl.Heap.empty at hh; subst hh; exact isRoOnly_empty
  | cons b bs ih =>
    exact isRoOnly_of_sepConj hh (fun _ => isRoOnly_of_pointsTo8RO) (fun _ => ih)

private theorem isRoOnly_of_sliceElemsShr_u64 {a : BitVec 64} {xs : List (BitVec 64)}
    {h : Specs.Dsl.Heap} (hh : (sliceElemsShr RustTy.u64 a xs).holds h) : IsRoOnly h := by
  induction xs generalizing a h with
  | nil => change h = Specs.Dsl.Heap.empty at hh; subst hh; exact isRoOnly_empty
  | cons x xs ih =>
    exact isRoOnly_of_sepConj hh (fun _ => isRoOnly_of_pointsTo64RO) (fun _ => ih)

/-- Shared borrow (`&T`) aliasing soundness: a valid `&u64`, `&(u64, u8)` (including `memRegionRO`
    padding), and `&str` heap can be duplicated across `∗` (`P ∗ P`). -/
theorem shr_u64_pair_and_str_can_alias :
    (∃ h, (RustTy.u64.shrAt 0x1000#64 42#64 ∗ RustTy.u64.shrAt 0x1000#64 42#64).holds h) ∧
    (∃ h, ((RustTy.reprCPair RustTy.u64 RustTy.u8).shrAt 0x1000#64 (42#64, 7#8) ∗
           (RustTy.reprCPair RustTy.u64 RustTy.u8).shrAt 0x1000#64 (42#64, 7#8)).holds h) ∧
    (∃ h, (strShr 0x2000#64 [0x68#8, 0x69#8] ∗ strShr 0x2000#64 [0x68#8, 0x69#8]).holds h) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h, hh, _⟩ := exists_pts64 true 0x1000#64 42#64 (by decide)
    exact ⟨h, isRoOnly_dup hh (isRoOnly_of_pointsTo64RO hh)⟩
  · have ha := exists_pts64 true 0x1000#64 42#64 (by decide)
    have hb := exists_pointsTo8RO 0x1008#64 7#8
    have hab := exists_sepConj_disjoint ha hb (Or.inl (by decide))
    have hpad := exists_memRegionRO 0x1009#64 7 (by decide)
    obtain ⟨h, hh, _⟩ := exists_sepConj_disjoint hab hpad (Or.inl (by decide))
    have hro : IsRoOnly h :=
      isRoOnly_of_sepConj hh
        (fun _ h1 => isRoOnly_of_sepConj h1 (fun _ => isRoOnly_of_pointsTo64RO)
          (fun _ => isRoOnly_of_pointsTo8RO))
        (fun _ => isRoOnly_of_memRegionRO)
    exact ⟨h, isRoOnly_dup hh hro⟩
  · have hwf : sliceWf 1 1 0x2000#64 2 ∧ utf8Valid [0x68#8, 0x69#8] :=
      ⟨⟨by decide, Or.inr (by decide), by decide, by decide⟩, rfl⟩
    have hbs := exists_sliceElemsU8 true 0x2000#64 [0x68#8, 0x69#8] (by decide)
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj hwf hbs
    have hro : IsRoOnly h :=
      isRoOnly_of_sepConj hh (fun _ => isRoOnly_of_pure) (fun _ => isRoOnly_of_sliceElemsShr_u8)
    exact ⟨h, isRoOnly_dup hh hro⟩

/-- Exclusive ownership (`&mut T`) non-aliasing soundness: two exclusive `pointsTo8` (hence
    `RustTy.u8.ownAt` / `RustTy.u64.ownAt`) assertions at the same address are mutually disjoint
    only vacuously (`False`). -/
theorem own_u8_cannot_alias (p : BitVec 64) (v1 v2 : BitVec 8) :
    ¬ ∃ h, (RustTy.u8.ownAt p v1 ∗ RustTy.u8.ownAt p v2).holds h := by
  rintro ⟨_, h1, h2, hdisj, _, hh1, hh2⟩
  change h1 = Specs.Dsl.Heap.singleton p v1 at hh1
  change h2 = Specs.Dsl.Heap.singleton p v2 at hh2
  subst hh1; subst hh2
  have ha := hdisj.1 p
  simp [Specs.Dsl.Heap.singleton] at ha

/-- Constructive non-vacuity for `vecCapAt`, `vecAt`, `vecAtAlloc`, `vecAtShr` (with self-aliasing),
    `stringCapAt`, `stringAt`, `binaryHeapAt`, and nested `Vec<Vec<u64>>`. -/
private theorem exists_vecCapAt_u64 (ro : Bool) (vecPtr bufPtr : BitVec 64)
    (hvec : vecPtr.toNat ≠ 0 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 < 2 ^ 64)
    (hbuf : bufPtr.toNat ≠ 0 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 32 < 2 ^ 64)
    (hsep : vecPtr.toNat + 24 ≤ bufPtr.toNat) :
    ∃ h, (vecCapAtCore ro (none : Option (AllocIfaceFor Unit)) RustTy.u64 vecPtr [10#64, 20#64] 4#64).holds h ∧
      PhysSupported h vecPtr.toNat (bufPtr.toNat + 32) := by
  have h8 : (vecPtr + 8#64).toNat = vecPtr.toNat + 8 := bv_add_toNat (by omega)
  have h16 : (vecPtr + 16#64).toNat = vecPtr.toNat + 16 := bv_add_toNat (by omega)
  have hb16 : (bufPtr + 16#64).toNat = bufPtr.toNat + 16 := bv_add_toNat (by omega)
  have hw0 := exists_pts64 ro vecPtr 4#64 (by omega)
  have hw1 := exists_pts64 ro (vecPtr + 8#64) bufPtr (by omega)
  rw [h8] at hw1
  have hw2 := exists_pts64 ro (vecPtr + 16#64) 2#64 (by omega)
  rw [h16] at hw2
  have helems := exists_sliceElemsU64 ro bufPtr [10#64, 20#64] (by simp; omega)
  have hbufPart :
      ∃ h, (withPad ro (bufPtr + 16#64) 16 (sliceElemsAt ro RustTy.u64 bufPtr [10#64, 20#64])).holds h ∧
        PhysSupported h bufPtr.toNat (bufPtr.toNat + 32) := by
    cases ro with
    | true =>
      obtain ⟨h, hh, hs⟩ := helems
      exact ⟨h, hh, physSupported_mono hs (by omega) (by simp)⟩
    | false =>
      have hpad := exists_memRegion (bufPtr + 16#64) 16 (by omega)
      rw [hb16] at hpad
      obtain ⟨h, hh, hs⟩ := exists_sepConj_lr helems hpad (by simp) (by omega) (by simp)
      exact ⟨h, hh, physSupported_mono hs (by omega) (by omega)⟩
  have h2b' := exists_sepConj_lr hw2 hbufPart (by omega) (by omega) (by omega)
  have h12b' := exists_sepConj_lr hw1 h2b' (by omega) (by omega) (by omega)
  have h012b' := exists_sepConj_lr hw0 h12b' (by omega) (by omega) (by omega)
  have hpure : [10#64, 20#64].length ≤ (4#64).toNat ∧
      sretWf 8 24 vecPtr ∧ sliceWf RustTy.u64.align RustTy.u64.size bufPtr (4#64).toNat := by
    refine ⟨by decide, ⟨?_, Or.inr hvec.2.1, by omega⟩,
      ⟨?_, Or.inr hbuf.2.1, by decide, by simp [RustTy.u64]; omega⟩⟩
    · intro h0; rw [h0] at hvec; exact hvec.1 rfl
    · intro h0; rw [h0] at hbuf; exact hbuf.1 rfl
  obtain ⟨h, hh, hs⟩ := exists_pure_sepConj hpure h012b'
  exact ⟨h, ⟨bufPtr, hh⟩, hs⟩

theorem vec_string_heap_nonvacuous :
    (∃ h, (vecCapAt RustTy.u64 0x1000#64 [10#64, 20#64] 4#64).holds h) ∧
    (∃ h, (vecAt RustTy.u64 0x1000#64 [10#64, 20#64]).holds h) ∧
    (∃ h, (vecAtShr RustTy.u64 0x1000#64 [10#64, 20#64] ∗
           vecAtShr RustTy.u64 0x1000#64 [10#64, 20#64]).holds h) ∧
    (∃ h, (vecAtAlloc (AllocIfaceFor.none (OsExt := Unit)) RustTy.u64 0x1000#64 [10#64, 20#64]).holds h) ∧
    (∃ h, (binaryHeapAt RustTy.u64 0x1000#64 [10#64, 20#64]).holds h) ∧
    (∃ h, (stringAt 0x1000#64 [0x6f#8, 0x6b#8]).holds h) := by
  have hvOwn := exists_vecCapAt_u64 false 0x1000#64 0x2000#64
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide)
  have hvShr := exists_vecCapAt_u64 true 0x1000#64 0x2000#64
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide)
  refine ⟨⟨hvOwn.choose, hvOwn.choose_spec.1⟩, ⟨hvOwn.choose, ⟨4#64, hvOwn.choose_spec.1⟩⟩,
    ?_, ?_, ⟨hvOwn.choose, ⟨4#64, hvOwn.choose_spec.1⟩⟩, ?_⟩
  · obtain ⟨h, hh, _⟩ := hvShr
    obtain ⟨bufPtr, hh'⟩ := hh
    have hro : IsRoOnly h :=
      isRoOnly_of_sepConj hh' (fun _ => isRoOnly_of_pure) (fun _ h1 =>
        isRoOnly_of_sepConj h1 (fun _ => isRoOnly_of_pointsTo64RO) (fun _ h2 =>
          isRoOnly_of_sepConj h2 (fun _ => isRoOnly_of_pointsTo64RO) (fun _ h3 =>
            isRoOnly_of_sepConj h3 (fun _ => isRoOnly_of_pointsTo64RO)
              (fun _ => isRoOnly_of_sliceElemsShr_u64))))
    exact ⟨h, isRoOnly_dup ⟨4#64, ⟨bufPtr, hh'⟩⟩ hro⟩
  · -- `vecAtAlloc AllocIfaceFor.none` prepends `emp`, leaving the same heap witness.
    obtain ⟨h, ⟨bufPtr, h1, h2, hd, heq, hp, hbody⟩, _⟩ := hvOwn
    refine ⟨h, ⟨4#64, bufPtr, h1, h2, hd, heq, hp, ?_⟩⟩
    obtain ⟨ha, _, hda, rfl, hpa, hb, _, hdb, rfl, hpb, hc, hrest3, hdc, rfl, hpc, htail⟩ := hbody
    exact ⟨ha, hb.union (hc.union hrest3), hda, rfl, hpa,
      ⟨hb, hc.union hrest3, hdb, rfl, hpb,
        ⟨hc, hrest3, hdc, rfl, hpc,
          ⟨Specs.Dsl.Heap.empty, hrest3, heap_disjoint_empty_left hrest3, rfl,
            by simp only [AllocIfaceFor.none]; split <;> rfl, htail⟩⟩⟩⟩
  · -- `stringAt 0x1000#64 [0x6f#8, 0x6b#8]` (`"ok"`, cap = 2, buf = 0x2000).
    have hw0 := exists_pts64 false 0x1000#64 2#64 (by decide)
    have hw1 := exists_pts64 false 0x1008#64 0x2000#64 (by decide)
    have hw2 := exists_pts64 false 0x1010#64 2#64 (by decide)
    have hbs := exists_sliceElemsU8 false 0x2000#64 [0x6f#8, 0x6b#8] (by decide)
    have hpad := exists_memRegion 0x2002#64 0 (by decide)
    have hbuf := exists_sepConj_disjoint hbs hpad (Or.inl (by decide))
    have h2b := exists_sepConj_disjoint hw2 hbuf (Or.inl (by decide))
    have h12b := exists_sepConj_disjoint hw1 h2b (Or.inl (by decide))
    have h012b := exists_sepConj_disjoint hw0 h12b (Or.inl (by decide))
    have hwf : [0x6f#8, 0x6b#8].length ≤ (2#64).toNat ∧
        sretWf 8 24 0x1000#64 ∧ sliceWf 1 1 0x2000#64 2 :=
      ⟨by decide, ⟨by decide, Or.inr (by decide), by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩⟩
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj hwf h012b
    exact ⟨h, ⟨Specs.Dsl.Heap.empty, h, heap_disjoint_empty_left h, rfl, ⟨rfl, rfl⟩,
      ⟨2#64, 0x2000#64, hh⟩⟩⟩

/-- Constructive non-vacuity for `Box<T>`, `Box<[T]>`, `RcInner<u64>`, `RcInner<u128>`,
    `RcInner<u8>` (with 7B tail padding), `rcWeakOnlyAt`, and `rcUnwrappedMem`. -/
theorem smart_ptr_nonvacuous :
    (∃ h, (boxOwnPtr RustTy.u64 0x2000#64 99#64).holds h) ∧
    (∃ h, (boxAt RustTy.u64 0x1000#64 99#64).holds h) ∧
    (∃ h, (boxAtShr RustTy.u64 0x1000#64 99#64).holds h) ∧
    (∃ h, (boxedSliceOwn RustTy.u64 0x2000#64 [1#64, 2#64]).holds h) ∧
    (∃ h, (rcInnerAt RustTy.u64 0x3000#64 ⟨77#64, 1#64, 1#64⟩).holds h) ∧
    (∃ h, (rcInnerAt RustTy.u128 0x3000#64 ⟨123#128, 2#64, 1#64⟩).holds h) ∧
    (∃ h, (rcInnerAt RustTy.u8 0x3000#64 ⟨5#8, 1#64, 2#64⟩).holds h) ∧
    (∃ h, (rcWeakOnlyAt RustTy.u64 0x3000#64 1#64).holds h) ∧
    (∃ h, (rcUnwrappedMem RustTy.u64 0x3000#64 1#64).holds h) ∧
    (∃ h, (rcUnwrappedMem RustTy.u64 0x3000#64 2#64).holds h) := by
  have hboxOwn : ∃ h, (boxOwnPtr RustTy.u64 0x2000#64 99#64).holds h ∧
      PhysSupported h 0x2000 0x2008 :=
    exists_pure_sepConj ⟨by decide, Or.inr (by decide), by decide⟩
      (exists_pts64 false 0x2000#64 99#64 (by decide))
  have hboxAt : ∃ h, (boxAt RustTy.u64 0x1000#64 99#64).holds h := by
    have hslot := exists_pts64 false 0x1000#64 0x2000#64 (by decide)
    obtain ⟨h, hh, _⟩ := exists_sepConj_disjoint hslot hboxOwn (Or.inl (by decide))
    exact ⟨h, ⟨0x2000#64, hh⟩⟩
  have hboxShr : ∃ h, (boxAtShr RustTy.u64 0x1000#64 99#64).holds h := by
    have hslot := exists_pts64 true 0x1000#64 0x2000#64 (by decide)
    have hval := exists_pts64 true 0x2000#64 99#64 (by decide)
    have hboth := exists_sepConj_disjoint hslot hval (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj (⟨by decide, Or.inr (by decide), by decide⟩ : refWf RustTy.u64 0x2000#64) hboth
    exact ⟨h, ⟨0x2000#64, hh⟩⟩
  have hboxSlice : ∃ h, (boxedSliceOwn RustTy.u64 0x2000#64 [1#64, 2#64]).holds h := by
    have helems := exists_sliceElemsU64 false 0x2000#64 [1#64, 2#64] (by decide)
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, Or.inr (by decide), by decide, by decide⟩ : sliceWf 8 8 0x2000#64 2) helems
    exact ⟨h, hh⟩
  have hrc64 : ∃ h, (rcInnerAt RustTy.u64 0x3000#64 ⟨77#64, 1#64, 1#64⟩).holds h := by
    have hs := exists_pts64 false 0x3000#64 1#64 (by decide)
    have hw := exists_pts64 false 0x3008#64 1#64 (by decide)
    have hv := exists_pts64 false 0x3010#64 77#64 (by decide)
    have h2 := exists_sepConj_disjoint hw hv (Or.inl (by decide))
    have h12 := exists_sepConj_disjoint hs h2 (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨⟨by decide, Or.inr (by decide), by decide⟩, by decide, by decide⟩ :
        sretWf 8 24 0x3000#64 ∧ (1#64).toNat ≥ 1 ∧ (1#64).toNat ≥ 1) h12
    exact ⟨h, hh⟩
  have hrc128 : ∃ h, (rcInnerAt RustTy.u128 0x3000#64 ⟨123#128, 2#64, 1#64⟩).holds h := by
    have hs := exists_pts64 false 0x3000#64 2#64 (by decide)
    have hw := exists_pts64 false 0x3008#64 1#64 (by decide)
    have hv := exists_pts128 false 0x3010#64 123#128 (by decide)
    have h2 := exists_sepConj_disjoint hw hv (Or.inl (by decide))
    have h12 := exists_sepConj_disjoint hs h2 (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨⟨by decide, Or.inr (by decide), by decide⟩, by decide, by decide⟩ :
        sretWf 16 32 0x3000#64 ∧ (2#64).toNat ≥ 1 ∧ (1#64).toNat ≥ 1) h12
    exact ⟨h, hh⟩
  have hrc8 : ∃ h, (rcInnerAt RustTy.u8 0x3000#64 ⟨5#8, 1#64, 2#64⟩).holds h := by
    have hs := exists_pts64 false 0x3000#64 1#64 (by decide)
    have hw := exists_pts64 false 0x3008#64 2#64 (by decide)
    have hv := exists_pointsTo8 0x3010#64 5#8
    have hpad := exists_memRegion 0x3011#64 7 (by decide)
    have hvp := exists_sepConj_disjoint hv hpad (Or.inl (by decide))
    have h2 := exists_sepConj_disjoint hw hvp (Or.inl (by decide))
    have h12 := exists_sepConj_disjoint hs h2 (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨⟨by decide, Or.inr (by decide), by decide⟩, by decide, by decide⟩ :
        sretWf 8 24 0x3000#64 ∧ (1#64).toNat ≥ 1 ∧ (2#64).toNat ≥ 1) h12
    exact ⟨h, hh⟩
  have hweak : ∃ h, (rcWeakOnlyAt RustTy.u64 0x3000#64 1#64).holds h := by
    have hs := exists_pts64 false 0x3000#64 0#64 (by decide)
    have hw := exists_pts64 false 0x3008#64 1#64 (by decide)
    have hpad := exists_memRegion 0x3010#64 8 (by decide)
    have h2 := exists_sepConj_disjoint hw hpad (Or.inl (by decide))
    have h12 := exists_sepConj_disjoint hs h2 (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨⟨by decide, Or.inr (by decide), by decide⟩, by decide⟩ :
        sretWf 8 24 0x3000#64 ∧ (1#64).toNat ≥ 1) h12
    exact ⟨h, hh⟩
  exact ⟨⟨hboxOwn.choose, hboxOwn.choose_spec.1⟩, hboxAt, hboxShr, hboxSlice,
    hrc64, hrc128, hrc8, hweak, ⟨Specs.Dsl.Heap.empty, by simp [rcUnwrappedMem]; rfl⟩,
    by simp [rcUnwrappedMem]; exact hweak⟩

/-- Constructive non-vacuity for `Range<usize>`, `slice::Iter`, `str::Chars`, and `vec::IntoIter`
    (with non-empty consumed prefix, live remainder, and uninit suffix). -/
theorem range_and_iter_nonvacuous :
    rangeIsEmpty ⟨3#64, 5#64⟩ = false ∧
    rangeIsEmpty ⟨5#64, 5#64⟩ = true ∧
    rangeIsEmpty ⟨7#64, 5#64⟩ = true ∧
    (∃ h, (rangeAt 0x1000#64 ⟨3#64, 5#64⟩).holds h) ∧
    (∃ h, (rangeAtShr 0x1000#64 ⟨3#64, 5#64⟩).holds h) ∧
    (∃ h, (sliceIterAt RustTy.u64 0x1000#64 [10#64, 20#64]).holds h) ∧
    (∃ h, (strCharsAt 0x1000#64 [0x68#8, 0x69#8]).holds h) ∧
    (∃ h, (vecIntoIterAt RustTy.u64 0x1000#64 [10#64, 20#64]).holds h) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := exists_pts64 false 0x1000#64 3#64 (by decide)
    have h1 := exists_pts64 false 0x1008#64 5#64 (by decide)
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, Or.inr (by decide), by decide⟩ : sretWf 8 16 0x1000#64)
      (exists_sepConj_disjoint h0 h1 (Or.inl (by decide)))
    exact ⟨h, hh⟩
  · have h0 := exists_pts64 true 0x1000#64 3#64 (by decide)
    have h1 := exists_pts64 true 0x1008#64 5#64 (by decide)
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, Or.inr (by decide), by decide⟩ : sretWf 8 16 0x1000#64)
      (exists_sepConj_disjoint h0 h1 (Or.inl (by decide)))
    exact ⟨h, hh⟩
  · have h0 := exists_pts64 false 0x1000#64 0x2000#64 (by decide)
    have h1 := exists_pts64 false 0x1008#64 0x2010#64 (by decide)
    have he := exists_sliceElemsU64 true 0x2000#64 [10#64, 20#64] (by decide)
    have h1e := exists_sepConj_disjoint h1 he (Or.inl (by decide))
    have h01e := exists_sepConj_disjoint h0 h1e (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨⟨by decide, Or.inr (by decide), by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩⟩ :
        sretWf 8 16 0x1000#64 ∧ sliceWf 8 8 0x2000#64 2) h01e
    exact ⟨h, ⟨0x2000#64, hh⟩⟩
  · have h0 := exists_pts64 false 0x1000#64 0x2000#64 (by decide)
    have h1 := exists_pts64 false 0x1008#64 0x2002#64 (by decide)
    have hstr := exists_pure_sepConj
      (⟨⟨by decide, Or.inr (by decide), by decide, by decide⟩, rfl⟩ :
        sliceWf 1 1 0x2000#64 2 ∧ utf8Valid [0x68#8, 0x69#8])
      (exists_sliceElemsU8 true 0x2000#64 [0x68#8, 0x69#8] (by decide))
    have h1s := exists_sepConj_disjoint h1 hstr (Or.inl (by decide))
    have h01s := exists_sepConj_disjoint h0 h1s (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, Or.inr (by decide), by decide⟩ : sretWf 8 16 0x1000#64) h01s
    exact ⟨h, ⟨0x2000#64, hh⟩⟩
  · -- `vecIntoIterAt` with `buf = 0x2000`, `consumed = 1`, `cap = 4`, `rem = [10, 20]`.
    have hw0 := exists_pts64 false 0x1000#64 0x2000#64 (by decide)
    have hw1 := exists_pts64 false 0x1008#64 0x2008#64 (by decide)
    have hw2 := exists_pts64 false 0x1010#64 4#64 (by decide)
    have hw3 := exists_pts64 false 0x1018#64 0x2018#64 (by decide)
    have hpre := exists_memRegion 0x2000#64 8 (by decide)
    have hlive := exists_sliceElemsU64 false 0x2008#64 [10#64, 20#64] (by decide)
    have hsuf := exists_memRegion 0x2018#64 8 (by decide)
    have hls := exists_sepConj_disjoint hlive hsuf (Or.inl (by decide))
    have hbuf := exists_sepConj_disjoint hpre hls (Or.inl (by decide))
    have h3b := exists_sepConj_disjoint hw3 hbuf (Or.inl (by decide))
    have h23b := exists_sepConj_disjoint hw2 h3b (Or.inl (by decide))
    have h123b := exists_sepConj_disjoint hw1 h23b (Or.inl (by decide))
    have h0123b := exists_sepConj_disjoint hw0 h123b (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, ⟨by decide, Or.inr (by decide), by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩⟩ :
        1 + 2 ≤ 4 ∧ sretWf 8 32 0x1000#64 ∧ sliceWf 8 8 0x2000#64 4) h0123b
    exact ⟨h, ⟨0x2000#64, 1, 4#64, hh⟩⟩

/-- Constructive non-vacuity for `VecDeque<T>` across ALL three ring-buffer regimes (empty `cap=0`,
    contiguous `head+len ≤ cap`, and wrapped `head+len > cap`), plus wrapped `&VecDeque<T>`
    self-aliasing and two-segment `vecDequeIterAt`. -/
theorem vecDeque_all_regimes_nonvacuous :
    (∃ h, (vecDequeCapAt RustTy.u64 0x1000#64 [] 0#64).holds h) ∧
    (∃ h, (vecDequeCapAt RustTy.u64 0x1000#64 [10#64, 20#64] 4#64).holds h) ∧
    (∃ h, (vecDequeCapAt RustTy.u64 0x1000#64 [10#64, 20#64, 30#64] 4#64).holds h) ∧
    (∃ h, (vecDequeAtShr RustTy.u64 0x1000#64 [10#64, 20#64, 30#64] ∗
           vecDequeAtShr RustTy.u64 0x1000#64 [10#64, 20#64, 30#64]).holds h) ∧
    (∃ h, (vecDequeIterAt RustTy.u64 0x1000#64 [10#64, 20#64, 30#64]).holds h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Regime 1: empty (`cap = 0, head = 0, xs = []`, dangling non-null aligned `bufPtr = 0x2000`).
    have hw0 := exists_pts64 false 0x1000#64 0#64 (by decide)
    have hw1 := exists_pts64 false 0x1008#64 0x2000#64 (by decide)
    have hw2 := exists_pts64 false 0x1010#64 0#64 (by decide)
    have hw3 := exists_pts64 false 0x1018#64 0#64 (by decide)
    have hr0 := exists_memRegion 0x2000#64 0 (by decide)
    have hr1 := exists_emp 0x2000 0x2000
    have hr2 := exists_memRegion 0x2000#64 0 (by decide)
    have hring := exists_sepConj_disjoint hr0 (exists_sepConj_disjoint hr1 hr2 (Or.inl (by decide))) (Or.inl (by decide))
    have h3r := exists_sepConj_disjoint hw3 hring (Or.inl (by decide))
    have h23r := exists_sepConj_disjoint hw2 h3r (Or.inl (by decide))
    have h123r := exists_sepConj_disjoint hw1 h23r (Or.inl (by decide))
    have h0123r := exists_sepConj_disjoint hw0 h123r (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, by decide, ⟨by decide, Or.inr (by decide), by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩⟩ :
        0 ≤ 0 ∧ (if (0#64).toNat = 0 then (0#64).toNat = 0 else (0#64).toNat < (0#64).toNat) ∧
        sretWf 8 32 0x1000#64 ∧ sliceWf 8 8 0x2000#64 0) h0123r
    exact ⟨h, ⟨0x2000#64, 0#64, hh⟩⟩
  · -- Regime 2: contiguous (`cap = 4, head = 1, xs = [10, 20]`, `1 + 2 ≤ 4`).
    have hw0 := exists_pts64 false 0x1000#64 4#64 (by decide)
    have hw1 := exists_pts64 false 0x1008#64 0x2000#64 (by decide)
    have hw2 := exists_pts64 false 0x1010#64 1#64 (by decide)
    have hw3 := exists_pts64 false 0x1018#64 2#64 (by decide)
    have hpre := exists_memRegion 0x2000#64 8 (by decide)
    have hfront := exists_sliceElemsU64 false 0x2008#64 [10#64, 20#64] (by decide)
    have hsuf := exists_memRegion 0x2018#64 8 (by decide)
    have hring := exists_sepConj_disjoint hpre (exists_sepConj_disjoint hfront hsuf (Or.inl (by decide))) (Or.inl (by decide))
    have h3r := exists_sepConj_disjoint hw3 hring (Or.inl (by decide))
    have h23r := exists_sepConj_disjoint hw2 h3r (Or.inl (by decide))
    have h123r := exists_sepConj_disjoint hw1 h23r (Or.inl (by decide))
    have h0123r := exists_sepConj_disjoint hw0 h123r (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, by decide, ⟨by decide, Or.inr (by decide), by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩⟩ :
        2 ≤ 4 ∧ (if (4#64).toNat = 0 then (1#64).toNat = 0 else (1#64).toNat < (4#64).toNat) ∧
        sretWf 8 32 0x1000#64 ∧ sliceWf 8 8 0x2000#64 4) h0123r
    exact ⟨h, ⟨0x2000#64, 1#64, hh⟩⟩
  · -- Regime 3: wrapped (`cap = 4, head = 3, xs = [10, 20, 30]`, `3 + 3 > 4`:
    --   `back = [20, 30]` at `[0x2000..0x2010)`, uninit gap `[0x2010..0x2018)`, `front = [10]` at `[0x2018..0x2020)`).
    have hw0 := exists_pts64 false 0x1000#64 4#64 (by decide)
    have hw1 := exists_pts64 false 0x1008#64 0x2000#64 (by decide)
    have hw2 := exists_pts64 false 0x1010#64 3#64 (by decide)
    have hw3 := exists_pts64 false 0x1018#64 3#64 (by decide)
    have hback := exists_sliceElemsU64 false 0x2000#64 [20#64, 30#64] (by decide)
    have hgap := exists_memRegion 0x2010#64 8 (by decide)
    have hfront := exists_sliceElemsU64 false 0x2018#64 [10#64] (by decide)
    have hring := exists_sepConj_disjoint hback (exists_sepConj_disjoint hgap hfront (Or.inl (by decide))) (Or.inl (by decide))
    have h3r := exists_sepConj_disjoint hw3 hring (Or.inl (by decide))
    have h23r := exists_sepConj_disjoint hw2 h3r (Or.inl (by decide))
    have h123r := exists_sepConj_disjoint hw1 h23r (Or.inl (by decide))
    have h0123r := exists_sepConj_disjoint hw0 h123r (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, by decide, ⟨by decide, Or.inr (by decide), by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩⟩ :
        3 ≤ 4 ∧ (if (4#64).toNat = 0 then (3#64).toNat = 0 else (3#64).toNat < (4#64).toNat) ∧
        sretWf 8 32 0x1000#64 ∧ sliceWf 8 8 0x2000#64 4) h0123r
    exact ⟨h, ⟨0x2000#64, 3#64, hh⟩⟩
  · -- Wrapped `&VecDeque<u64>` (`head = 3, cap = 4`) is duplicable (`P ∗ P`).
    have hw0 := exists_pts64 true 0x1000#64 4#64 (by decide)
    have hw1 := exists_pts64 true 0x1008#64 0x2000#64 (by decide)
    have hw2 := exists_pts64 true 0x1010#64 3#64 (by decide)
    have hw3 := exists_pts64 true 0x1018#64 3#64 (by decide)
    have hfront := exists_sliceElemsU64 true 0x2018#64 [10#64] (by decide)
    have hback := exists_sliceElemsU64 true 0x2000#64 [20#64, 30#64] (by decide)
    have hring := exists_sepConj_disjoint hfront hback (Or.inr (by decide))
    have h3r := exists_sepConj_disjoint hw3 hring (Or.inl (by decide))
    have h23r := exists_sepConj_disjoint hw2 h3r (Or.inl (by decide))
    have h123r := exists_sepConj_disjoint hw1 h23r (Or.inl (by decide))
    have h0123r := exists_sepConj_disjoint hw0 h123r (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨by decide, by decide, ⟨by decide, Or.inr (by decide), by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩⟩ :
        3 ≤ 4 ∧ (if (4#64).toNat = 0 then (3#64).toNat = 0 else (3#64).toNat < (4#64).toNat) ∧
        sretWf 8 32 0x1000#64 ∧ sliceWf 8 8 0x2000#64 4) h0123r
    have hro : IsRoOnly h :=
      isRoOnly_of_sepConj hh (fun _ => isRoOnly_of_pure) (fun _ h1 =>
        isRoOnly_of_sepConj h1 (fun _ => isRoOnly_of_pointsTo64RO) (fun _ h2 =>
          isRoOnly_of_sepConj h2 (fun _ => isRoOnly_of_pointsTo64RO) (fun _ h3 =>
            isRoOnly_of_sepConj h3 (fun _ => isRoOnly_of_pointsTo64RO) (fun _ h4 =>
              isRoOnly_of_sepConj h4 (fun _ => isRoOnly_of_pointsTo64RO) (fun _ h5 =>
                isRoOnly_of_sepConj h5 (fun _ => isRoOnly_of_sliceElemsShr_u64)
                  (fun _ => isRoOnly_of_sliceElemsShr_u64))))))
    exact ⟨h, isRoOnly_dup ⟨4#64, 0x2000#64, 3#64, hh⟩ hro⟩
  · -- Two-segment `vecDequeIterAt`: `xs1 = [10]` at `0x2018`, `xs2 = [20, 30]` at `0x2000`.
    have hw0 := exists_pts64 false 0x1000#64 0x2018#64 (by decide)
    have hw1 := exists_pts64 false 0x1008#64 0x2020#64 (by decide)
    have hw2 := exists_pts64 false 0x1010#64 0x2000#64 (by decide)
    have hw3 := exists_pts64 false 0x1018#64 0x2010#64 (by decide)
    have hs1 := exists_sliceElemsU64 true 0x2018#64 [10#64] (by decide)
    have hs2 := exists_sliceElemsU64 true 0x2000#64 [20#64, 30#64] (by decide)
    have hss := exists_sepConj_disjoint hs1 hs2 (Or.inr (by decide))
    have h3s := exists_sepConj_disjoint hw3 hss (Or.inl (by decide))
    have h23s := exists_sepConj_disjoint hw2 h3s (Or.inl (by decide))
    have h123s := exists_sepConj_disjoint hw1 h23s (Or.inl (by decide))
    have h0123s := exists_sepConj_disjoint hw0 h123s (Or.inl (by decide))
    obtain ⟨h, hh, _⟩ := exists_pure_sepConj
      (⟨rfl, ⟨by decide, Or.inr (by decide), by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩,
        ⟨by decide, Or.inr (by decide), by decide, by decide⟩⟩ :
        [10#64, 20#64, 30#64] = [10#64] ++ [20#64, 30#64] ∧
        sretWf 8 32 0x1000#64 ∧ sliceWf 8 8 0x2018#64 1 ∧ sliceWf 8 8 0x2000#64 2) h0123s
    exact ⟨h, ⟨0x2018#64, 0x2000#64, [10#64], [20#64, 30#64], hh⟩⟩

-- Negative boundary / well-formedness rejections.
example : ¬ sretWf 8 24 0#64 := by intro h; exact h.1 rfl
example : ¬ refWf RustTy.u64 0x1004#64 := by simp [refWf, sretWf, RustTy.u64]
example : ¬ sretWf 8 24 0xffff_ffff_ffff_fff8#64 := by simp [sretWf]
example : ¬ sliceWf 8 8 0x1004#64 2 := by simp [sliceWf]
example : ¬ sliceWf 8 8 0xffff_ffff_ffff_fff0#64 4 := by simp [sliceWf]
example : ¬ sliceWf 1 1 0x1000#64 (isizeMax + 1) := by simp [sliceWf, isizeMax]

theorem invalid_states_rejected :
    (¬ ∃ h, (strShr 0x1000#64 [0xed#8, 0xa0#8, 0x80#8]).holds h) ∧
    (¬ ∃ h, (stringAt 0x1000#64 [0xed#8, 0xa0#8, 0x80#8]).holds h) ∧
    (¬ ∃ h, (RustTy.nonZeroU64.ownAt 0x1000#64 0#64).holds h) ∧
    (¬ ∃ h, (rcInnerAt RustTy.u128 0x1008#64 ⟨1#128, 1#64, 1#64⟩).holds h) ∧
    (¬ ∃ h, (rcInnerAt RustTy.u64 0x1000#64 ⟨1#64, 0#64, 1#64⟩).holds h) ∧
    (¬ ∃ h, (vecCapAt RustTy.u64 0x1000#64 [1#64, 2#64] 1#64).holds h) ∧
    (¬ ∃ h, (vecDequeCapAt RustTy.u64 0x1000#64 [1#64, 2#64] 1#64).holds h) ∧
    (∀ head : BitVec 64, head.toNat ≥ 4 →
      ¬ (0 ≤ 4 ∧ (if (4#64).toNat = 0 then head.toNat = 0 else head.toNat < (4#64).toNat))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, _, _, ⟨_, _, hutf8⟩, _⟩; exact absurd hutf8 (by simp [utf8Valid, utf8DecodeAux, utf8Step, isUtf8Cont])
  · rintro ⟨_, _, _, _, _, ⟨_, hutf8⟩, _⟩; exact absurd hutf8 (by simp [utf8Valid, utf8DecodeAux, utf8Step, isUtf8Cont])
  · rintro ⟨_, _, _, _, _, ⟨_, hnz⟩, _⟩; exact hnz rfl
  · rintro ⟨_, _, _, _, _, ⟨_, hwf, _, _⟩, _⟩
    exact absurd hwf (by simp [sretWf, rcInnerAlign, rcInnerSize, rcValOff, roundUpAlign, RustTy.u128])
  · rintro ⟨_, _, _, _, _, ⟨_, _, hs, _⟩, _⟩; exact absurd hs (by decide)
  · rintro ⟨_, _, _, _, _, _, ⟨_, hle, _, _⟩, _⟩; exact absurd hle (by decide)
  · rintro ⟨_, _, _, _, _, _, _, ⟨_, hle, _, _, _⟩, _⟩; exact absurd hle (by decide)
  · intro head hge ⟨_, hlt⟩; simp at hlt; omega

end HeapWitnesses

/-! ## 5. `rust_spec` Elaboration, `SemType` Integration, `ElfLib.initialEnvWitness`, & Bridge -/

rust_spec rustTySemTypeSpec
    fn% (dst : ptr, src : ptr, consumed : ptr) : RustAbi.optionOption64
    ∀ (oldVal consVal : BitVec 64) (sBytes : List (BitVec 8)) where
  arg dst : MutRef RustTy.u64.ownSemType oldVal ⇝ (BitVec.ofNat 64 sBytes.length)
  arg src : ShrRef RustTy.string.shrSemType sBytes
  arg consumed : Own RustTy.u64.ownSemType consVal
  returns (if sBytes.isEmpty then some none else some (some (BitVec.ofNat 64 sBytes.length)))

example (dst src consumed oldVal consVal : BitVec 64) (sBytes : List (BitVec 8)) (s0 : State) :
    rustTySemTypeSpec.pre (dst, src, consumed, oldVal, consVal, sBytes) s0 =
      (⌜s0.readReg64 .x0 = dst ∧ s0.readReg64 .x1 = src ∧ s0.readReg64 .x2 = consumed ∧
        RustTy.u64.ownSemType.pureWf dst oldVal ∧
        RustTy.string.shrSemType.pureWf src sBytes ∧
        RustTy.u64.ownSemType.pureWf consumed consVal⌝ ∗
       (RustTy.u64.ownSemType.interp dst oldVal ∗
        (RustTy.string.shrSemType.interp src sBytes ∗
         RustTy.u64.ownSemType.interp consumed consVal))) := rfl

rust_spec rustAbiOptionResult64Spec fn% (x : u64) : RustAbi.optionResult64 where
  returns (if x = 0#64 then none else if x = 1#64 then some (.error 1#64) else some (.ok x))

rust_spec rustAbiOrderingValRetSpec fn% (a : u64, b : u64) :
    (RustAbi.valRetEnc RustAbi.RustValAbi.ordering) where
  returns (if a.toNat < b.toNat then .lt else if a = b then .eq else .gt)

rust_spec rustAbiOrderingOptRetSpec fn% (a : u64, b : u64) :
    (RustAbi.optionValRetEnc RustAbi.RustValAbi.ordering) where
  returns (if a = 0#64 then none else some (if a.toNat < b.toNat then .lt else .gt))

rust_spec rustContainerPushSpec
    (alloc : AllocIfaceFor LinuxOsState)
    fn% (v : ptr, x : u64)
    ∀ (xs : List (BitVec 64)) (cap : BitVec 64) where
  requires alloc.env s0 ∗ vecCapAtAlloc alloc RustTy.u64 v xs cap
  ensures alloc.env sf ∗ vecAtAlloc alloc RustTy.u64 v (xs ++ [x])
  stack 4096

example (lib : ElfLib) (alloc : AllocIfaceFor LinuxOsState) (tls : TlsIfaceFor LinuxOsState) : Prop :=
  lib.initialEnvWitness "anchor_sym" 65536 (fun s => alloc.env s ∗ tls.env s)

/-- error: Rust ABI return encoder 'RustAbi.optionOption64' cannot be used with a named return binder; use an unnamed return type with `returns <Option/Except value>` -/
#guard_msgs in
rust_spec badNamedOptOpt64 fn% (x : u64) : (ret : RustAbi.optionOption64) where
  ensures_pure True

/-- error: Explicit register override '@ (Term.dotIdent "." `x1)' is not supported for Rust ABI return encoder '`RustAbi.optionResult64' -/
#guard_msgs in
rust_spec badRegOverrideOptRes64 fn% (x : u64) : RustAbi.optionResult64 @ .x1 where
  returns none

/-- End-to-end `AtomSep.DslBridge.abiCallOk_to_subroutine_ok` lift for a `rust_spec` returning
    `RustAbi.optionOption64`. -/
rust_spec optOpt64BridgeSpec fn% (x : u64) : RustAbi.optionOption64 where
  returns (if x = 0#64 then none else some (some x))

theorem optOpt64Bridge_abiCallOk_to_subroutine_ok
    {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp} [SepPersistent ctx]
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (habi : ∀ x : BitVec 64,
      AbiCallOk (fun _ => False) entry ctx
        { stackNeed := 0
          pre := fun rb => ⌜rb.x0 = x⌝
          post := fun _ rb' =>
            ⌜if x = 0#64 then rb'.x0 = 2#64 else rb'.x0 = 1#64 ∧ rb'.x1 = x⌝ }) :
    Specs.Dsl.subroutine_ok codeLoaded entry optOpt64BridgeSpec := by
  refine abiCallOk_to_subroutine_ok hfrozen hctx ?_
  intro x s0 h_pre haapcs hwf _hcode hpre_dsl hm_pre
  dsimp only [optOpt64BridgeSpec, Specs.Dsl.SepProp.holds, Specs.Dsl.SepProp.pure] at hpre_dsl
  rcases hpre_dsl with ⟨rfl, hx0⟩
  have hpre_at : GroundHoldsAt s0 (toGroundHeap Specs.Dsl.Heap.empty)
      (StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝) := by
    rw [toGroundHeap_empty]
    have hsig_s0 : SigStateInvState s0 :=
      ⟨hwf.2.1.1, hwf.2.1.2, by
        have hr := hwf.2.2.1
        cases hrl : s0.os.rlimits with
        | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl⟩
    refine (GroundHoldsExact.to_holdsAt hwf.1 hsig_s0
      ((toGroundHeap_matches_iff _ _).mpr hm_pre) GroundHoldsExact.emp hwf.2.2.2
      (aapcsEntry_pendingMovprfx haapcs)).entails ?_
    rw [stackBelow_zero, emp_sepConj]
    exact pure_intro hx0
  refine ⟨0,
    { stackNeed := 0
      pre := fun rb => ⌜rb.x0 = x⌝
      post := fun _ rb' =>
        ⌜if x = 0#64 then rb'.x0 = 2#64 else rb'.x0 = 1#64 ∧ rb'.x1 = x⌝ },
    StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝,
    Nat.le_refl _, habi x, hpre_at, bupd_intro _,
    fun _ => inferInstance, ?_⟩
  intro sf h_post _hpc _hrun _hcs hpost_at
  have hpure : if x = 0#64 then (MachineRegs.ofState sf).x0 = 2#64
      else (MachineRegs.ofState sf).x0 = 1#64 ∧ (MachineRegs.ofState sf).x1 = x :=
    GroundHoldsAt.pure_elim
      (hpost_at.entails (by rw [stackBelow_zero, emp_sepConj]; exact Entails.refl _))
  refine ⟨Specs.Dsl.Heap.empty,
    ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, ?_⟩
  simp only [optOpt64BridgeSpec, Specs.Dsl.SepProp.pure]
  refine ⟨trivial, ?_⟩
  by_cases hx : x = 0#64
  · simp [optionOption64, hx] at hpure ⊢; exact hpure
  · simp [optionOption64, hx] at hpure ⊢; exact hpure

/-! ## 6. Regression Tests for `heapEnvAnon`, Strong Initial/Return Witnesses, and OOM Ground Adequacy -/

section OomAndAllocBridgeTests

-- Backwards compatibility: legacy `AllocIfaceFor` struct literals omitting `heapEnvAnon`
-- still elaborate unchanged and delegate `env s` to `heapEnv s.os s.tpidrEl0`.
private def legacyAllocIface (P : LinuxOsState → BitVec 64 → Specs.Dsl.SepProp) :
    AllocIfaceFor LinuxOsState where
  heapEnv := P
  block := fun _ _ _ => Specs.Dsl.emp

example (P : LinuxOsState → BitVec 64 → Specs.Dsl.SepProp) (s : State) :
    (legacyAllocIface P).env s = P s.os s.tpidrEl0 := rfl

-- `Mem.metaAnon` distinguishes anonymous, non-anonymous, and unmapped bytes, and is
-- invariant under `Mem.write8`.
example (addr : BitVec 64) :
    let mAnon : Memory := { cells := fun a => if a = addr then some (some (Perm.rw, { anon := true }), 0#8) else none }
    let mFile : Memory := { cells := fun a => if a = addr then some (some (Perm.rw, { anon := false }), 0#8) else none }
    mAnon.metaAnon addr = true ∧
    mAnon.metaAnon (addr + 1#64) = true ∧
    mFile.metaAnon addr = false ∧
    (mFile.write8 addr 0x42#8).metaAnon addr = false := by
  refine ⟨by simp [Mem.metaAnon, VmMeta.anon], ?_, by simp [Mem.metaAnon, VmMeta.anon], ?_⟩
  · have hne : addr + 1#64 ≠ addr := by bv_omega
    simp [Mem.metaAnon, hne]
  · rw [mem_write8_metaAnon]
    simp [Mem.metaAnon, VmMeta.anon]

-- Soundness of `AllocIfaceFor.heapEnvAnon` + `toDslAtOomEnv` against the `mremap`
-- non-anonymous trap: a state where `addr` is mapped with `anon := false` cannot satisfy
-- `toDslAtOomEnv s.os s.tpidrEl0 (fun a => s.mem.metaAnon a) (anonRange addr 1)`.
theorem anonRange_rejects_nonAnon_meta (s : State) (addr : BitVec 64)
    (hnonAnon : s.mem.cells addr = some (some (Perm.rw, { anon := false }), 0#8))
    (hwf : Specs.Dsl.WellFormedEntry s) :
    ¬ Specs.Dsl.Satisfies
        (toDslAtOomEnv s.os s.tpidrEl0 (fun a => s.mem.metaAnon a) (anonRange addr 1)) s.mem := by
  rintro ⟨h, hholds, hm⟩
  let s' : State := { s with sve := { s.sve with pendingMovprfx := none } }
  have hat : GroundHoldsAtOom s' (toGroundHeap h) (anonRange addr 1) :=
    toDslAtOomEnv_to_holdsAtOom (s := s') hwf hm hholds rfl
  have hsound := (GroundHoldsAtOom.anonRange_sound hat).2 0 (by omega)
  simp only [BitVec.add_zero] at hsound
  have hperm : (s'.mem.perm addr).mapped = true := by simp [s', Mem.perm, hnonAnon, Option.mapped]
  have hisAnon := hsound hperm
  simp [s', Mem.isAnon, hnonAnon] at hisAnon

-- `ElfLib.initialEnvWitnessStrong` and `ElfLib.normalReturnWitness` compose cleanly with
-- `AllocIfaceFor.env` and `TlsIfaceFor.env`, while rejecting vacuous OOM-only executions.
example (lib : ElfLib) (alloc : AllocIfaceFor LinuxOsState) (tls : TlsIfaceFor LinuxOsState)
    (spec : Specs.Dsl.Spec Unit) : Prop × Prop :=
  (lib.initialEnvWitnessStrong "anchor_sym" 65536 (fun s => alloc.env s ∗ tls.env s),
   lib.normalReturnWitness "anchor_sym" spec)

-- A state halted in `.OutOfMemory` never satisfies `Specs.Dsl.Returned`, confirming
-- `normalReturnWitness` blocks vacuous OOM-only subroutine proofs; and `stepReaches_elim_oom`
-- eliminates the `.OutOfMemory` disjunct when no reachable state hits `.OutOfMemory`.
example (s0 sf : State) (hoom : sf.status = .OutOfMemory) :
    ¬ Specs.Dsl.Returned s0 sf := by
  intro hret
  have hrun : sf.status = .Running := hret.2.2
  rw [hoom] at hrun; cases hrun

example (prog : Program) (Q_oom Q_ok : State → Prop) (s0 : State)
    (hr : StepReaches prog (fun sf => (sf.status = .OutOfMemory ∧ Q_oom sf) ∨ Q_ok sf) s0)
    (hnoOom : ∀ sf, Steps prog s0 sf → sf.status ≠ .OutOfMemory) :
    StepReaches prog Q_ok s0 :=
  stepReaches_elim_oom hr hnoOom

-- `SepAllocEnv` automatic typeclass synthesis across all allocator-environment primitives,
-- plus `SepAllocEnv.of_anyVa_vaSlots1` upgrading a dynamic `vaSlotsAt vg` (the `mallocng`
-- `metaAreaSep` + `MallocngHeapCore` pattern).
example (b0 b1 tp addr u g l a : BitVec 64) (γ γ2 : GName)
    (m : Nat → Option (List (BitVec 8))) (flag : Bool) (vg : VaGranularity) :
    SepAllocEnv
      (oomAllowed ∗
       brkOwn b0 b1 ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full 0#32 ∗
       ptsTo addr .full [1#8] ∗
       ptsTo addr .discarded [2#8] ∗
       ptsToUninit u 8 ∗
       protNoneRange g 4096 ∗
       ptsToLazyFree l 4096 ∗
       anonRange a 4096 ∗
       physMem 0 ∗
       vaSlots 4 ∗
       vmaToken a 4096 ∗
       ghostNatMapAuth γ m ∗
       ghostNatMapFrag γ 0 .full [] ∗
       ghostDfracBytes γ2 .discarded [0#8]) ∧
    SepAllocEnv
      ((if flag then vaSlotsAt vg 2 else AtomSep.emp) ∗ vaSlots 1) := by
  refine ⟨inferInstance, ?_⟩
  haveI : SepAllocEnvAnyVa ((if flag then vaSlotsAt vg 2 else AtomSep.emp) ∗ vaSlots 1) :=
    inferInstance
  exact SepAllocEnv.of_anyVa_vaSlots1 (sepConj_elim_right _ _)

-- End-to-end `abiCallOk_to_subroutine_ok_oom` on an `oom_when True` `rust_spec` with
-- `AllocIfaceFor.heapEnvAnon` backed by `toDslAtOomEnv`, using both `toDslAtOomEnv_to_holdsAtOom`
-- and `GroundPeelOom.peel_toDslExact_and_oomEnv`.
private def testOomAlloc (p : BitVec 64) : AllocIfaceFor LinuxOsState where
  heapEnvAnon := fun os tp anonOk =>
    toDslAtOomEnv os tp anonOk (oomAllowed ∗ anonRange p 4096 ∗ vaSlots 1)
  block := fun _ _ _ => Specs.Dsl.emp

rust_spec oomAllocBridgeSpec (p : BitVec 64) fn% (dst : ptr, v : u64) where
  oom_when True
  requires (testOomAlloc p).env s0 ∗ (dst ↦₆₄ 0#64)
  ensures  (testOomAlloc p).env sf ∗ (dst ↦₆₄ v)

theorem oomAllocBridge_abiCallOk_to_subroutine_ok_oom (p : BitVec 64)
    {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (habi : ∀ dst v : BitVec 64,
      AbiCallOk (fun _ => False) entry ctx
        { stackNeed := 0
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = v⌝ ∗
            (ptsToU64 dst .full 0#64 ∗ (oomAllowed ∗ anonRange p 4096 ∗ vaSlots 1))
          post := fun _ _ =>
            ptsToU64 dst .full v ∗ (oomAllowed ∗ anonRange p 4096 ∗ vaSlots 1) }) :
    Specs.Dsl.subroutine_ok codeLoaded entry (oomAllocBridgeSpec p) := by
  refine abiCallOk_to_subroutine_ok_oom hfrozen hctx
    (hoom := fun _ _ _ _ => ⟨rfl, trivial⟩) ?_
  intro ⟨dst, v⟩ s0 h_pre _haapcs hwf _hcode hpre_dsl hm_pre
  rcases hpre_dsl with ⟨h_pure, h_sp, hd_p, rfl, ⟨rfl, hx0, hx1⟩, ⟨h_env, h_dst, hd_ed, rfl, henv_dsl, hdst_dsl⟩⟩
  have hm_sp : (h_env.union h_dst).Matches s0.mem := by
    have : Specs.Dsl.Heap.empty.union (h_env.union h_dst) = h_env.union h_dst := rfl
    rwa [this] at hm_pre
  have hd_ed_g : (toGroundHeap h_env).Disjoint (toGroundHeap h_dst) :=
    (toGroundHeap_disjoint_iff h_env h_dst).mpr hd_ed
  have hm_ed_g : ((toGroundHeap h_env).union (toGroundHeap h_dst)).Matches s0.mem := by
    rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr hm_sp
  have hm_env : h_env.Matches s0.mem :=
    (toGroundHeap_matches_iff _ _).mp (GroundHeap.matches_union_left hd_ed_g hm_ed_g)
  have hm_dst : h_dst.Matches s0.mem :=
    (toGroundHeap_matches_iff _ _).mp (GroundHeap.matches_union_right hd_ed_g hm_ed_g)
  have henv_at : GroundHoldsAtOom s0 (toGroundHeap h_env) (oomAllowed ∗ anonRange p 4096 ∗ vaSlots 1) :=
    toDslAtOomEnv_to_holdsAtOom hwf hm_env henv_dsl
  have hdst_ex : GroundHoldsExactBupd (toGroundHeap h_dst) (ptsToU64 dst .full 0#64) :=
    dsl_pointsTo64_to_exact hdst_dsl
  obtain ⟨Pdst', hdst_upd, hcomb_at⟩ :=
    GroundHoldsExactBupd.sep_holdsAtOom_bupd (GroundHeap.disjoint_symm hd_ed_g)
      ((toGroundHeap_matches_iff _ _).mpr hm_dst) hdst_ex henv_at
  have hunion_eq :
      toGroundHeap (Specs.Dsl.Heap.empty.union (h_env.union h_dst)) =
      (toGroundHeap h_dst).union (toGroundHeap h_env) := by
    have : Specs.Dsl.Heap.empty.union (h_env.union h_dst) = h_env.union h_dst := rfl
    rw [this, toGroundHeap_union]
    exact GroundHeap.ext
      (funext fun a => by
        dsimp only [GroundHeap.union]
        rcases hd_ed_g.1 a with h1 | h2 | ⟨b, h1, h2⟩
        · rw [h1]; cases (toGroundHeap h_dst).phys a <;> rfl
        · rw [h2]; cases (toGroundHeap h_env).phys a <;> rfl
        · rw [h1, h2])
      (funext fun γ => by
        dsimp only [GroundHeap.union]
        rcases hd_ed_g.2.1 γ with h1 | h2
        · rw [h1]; cases (toGroundHeap h_dst).auth γ <;> rfl
        · rw [h2]; cases (toGroundHeap h_env).auth γ <;> rfl)
      (funext fun γ => funext fun k => by
        dsimp only [GroundHeap.union]
        rcases hd_ed_g.2.2.1 γ k with h1 | h2
        · rw [h1]; cases (toGroundHeap h_dst).frag γ k <;> rfl
        · rw [h2]; cases (toGroundHeap h_env).frag γ k <;> rfl)
  rw [hunion_eq]
  refine ⟨0,
    { stackNeed := 0
      pre := fun rb =>
        ⌜rb.x0 = dst ∧ rb.x1 = v⌝ ∗
        (ptsToU64 dst .full 0#64 ∗ (oomAllowed ∗ anonRange p 4096 ∗ vaSlots 1))
      post := fun _ _ =>
        ptsToU64 dst .full v ∗ (oomAllowed ∗ anonRange p 4096 ∗ vaSlots 1) },
    Pdst' ∗ (oomAllowed ∗ anonRange p 4096 ∗ vaSlots 1),
    Nat.le_refl _, habi dst v, hcomb_at, ?_, fun _ => inferInstance, ?_⟩
  · rw [stackBelow_zero, emp_sepConj]
    refine Entails.trans hdst_upd (bupd_mono ?_)
    exact pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _)
  · intro sf h_post _hpc _hrun _hcs hpost_at
    have hpost_clean : GroundHoldsAtOom sf h_post
        (ptsToU64 dst .full v ∗ (oomAllowed ∗ anonRange p 4096 ∗ vaSlots 1)) :=
      hpost_at.entails (by rw [stackBelow_zero, emp_sepConj]; exact Entails.refl _)
    obtain ⟨h1, g2, hd12, hsub12, hh1, hg2⟩ := peel_oom_ptsToU64_full_to_pointsTo64 hpost_clean
    obtain ⟨h2, hsub2, hh2⟩ := holdsAtOom_to_toDslAtOomEnv hg2
    have hd_g21 : (toGroundHeap h2).Disjoint (toGroundHeap h1) :=
      GroundHeap.sub_disjoint_left hsub2 (GroundHeap.disjoint_symm hd12)
    have hsub_all : (toGroundHeap (h2.union h1)).Sub h_post := by
      have hunion_comm : (toGroundHeap h2).union (toGroundHeap h1) =
          (toGroundHeap h1).union (toGroundHeap h2) :=
        GroundHeap.ext
          (funext fun a => by
            dsimp only [GroundHeap.union]
            rcases hd_g21.1 a with ha | hb | ⟨b, ha, hb⟩
            · rw [ha]; cases (toGroundHeap h1).phys a <;> rfl
            · rw [hb]; cases (toGroundHeap h2).phys a <;> rfl
            · rw [ha, hb])
          (funext fun γ => by
            dsimp only [GroundHeap.union]
            rcases hd_g21.2.1 γ with ha | hb
            · rw [ha]; cases (toGroundHeap h1).auth γ <;> rfl
            · rw [hb]; cases (toGroundHeap h2).auth γ <;> rfl)
          (funext fun γ => funext fun k => by
            dsimp only [GroundHeap.union]
            rcases hd_g21.2.2.1 γ k with ha | hb
            · rw [ha]; cases (toGroundHeap h1).frag γ k <;> rfl
            · rw [hb]; cases (toGroundHeap h2).frag γ k <;> rfl)
      rw [toGroundHeap_union, hunion_comm]
      exact GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hsub2 hd12) hsub12
    exact ⟨h2.union h1, hsub_all,
      ⟨h2, h1, (toGroundHeap_disjoint_iff h2 h1).mp hd_g21, rfl, hh2, hh1⟩⟩

-- Concrete `SYS_mmap` (`svc #0`) OOM execution through `Reaches.ground_adequacy_stepReaches_oom`
-- proving that an arbitrary ground caller frame `h_frame` is preserved across `.OutOfMemory`.
theorem sysMmap_oom_preserves_ground_frame (s0 : State) (h_frame : GroundHeap)
    (hrun : s0.status = .Running)
    (halign : s0.pc.toNat % 4 = 0)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hcode : ∀ i (hi : i < 4),
      s0.mem.perm (s0.pc + BitVec.ofNat 64 i) = some Perm.rx ∧
      s0.mem.isLazyFree (s0.pc + BitVec.ofNat 64 i) = false ∧
      s0.mem.read8 (s0.pc + BitVec.ofNat 64 i) = (leBytes32 svc0InstrWord)[i]'hi)
    (hicache : ∀ i, i < 4 → s0.icache (s0.pc + BitVec.ofNat 64 i) = .synced)
    (hfr : h_frame.Matches s0.mem)
    (hpre : GroundHoldsAtOom s0 GroundHeap.empty (oomAllowed ∗ vaSlots 1))
    (hnr : s0.readReg64 .x8 = SYS_MMAP)
    (hlen : 0 < (s0.readReg64 .x1).toNat)
    (hlen_le : (s0.readReg64 .x1).toNat ≤ 2 ^ 64 - PAGE_SIZE)
    (hprot : s0.readReg64 .x2 = MMAP_PROT_RW)
    (hflags : s0.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON)
    (hoff0 : s0.readReg64 .x5 = 0#64) :
    StepReaches Program.pureMem (fun sf =>
      (sf.status = .OutOfMemory ∧ h_frame.Matches sf.mem) ∨
      (sf.status = .Running ∧ sf.pc = s0.pc + 4#64 ∧ h_frame.Matches sf.mem)) s0 := by
  let frozenDom : BitVec 64 → Bool := addrRangeDom s0.pc (leBytes32 svc0InstrWord).length
  have hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false := by
    intro a ha
    have hlt : (a - s0.pc).toNat < 4 := by
      dsimp only [frozenDom, addrRangeDom] at ha
      have hlen4 : (leBytes32 svc0InstrWord).length = 4 := rfl
      rw [hlen4] at ha
      exact of_decide_eq_true ha
    have ha_eq : s0.pc + BitVec.ofNat 64 (a - s0.pc).toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hc := hcode (a - s0.pc).toNat hlt
    rw [ha_eq] at hc
    exact ⟨Or.inl hc.1, hc.2.1⟩
  have hctx : memPool s0.mem frozenDom ⊢ |==> codeAt s0.pc (leBytes32 svc0InstrWord) := by
    refine Entails.trans ?_ (bupd_intro _)
    rw [memPool_range_rx s0.mem s0.pc (leBytes32 svc0InstrWord) (by simp [leBytes32])
      (fun i hi => hcode i (by simpa [leBytes32] using hi))]
    exact sepConj_elim_left _ _
  have hreaches :
      Reaches (fun _ => False) s0.pc
        (codeAt s0.pc (leBytes32 svc0InstrWord) ∗
          regsOwn (MachineRegs.ofState s0) ∗ (oomAllowed ∗ vaSlots 1))
        (fun pc' => ∃ₛ rb', ⌜pc' = s0.pc + 4#64⌝ ∗ regsOwn rb' ∗ AtomSep.emp) := by
    have hstep := Reaches.step_sys_mmap_anon_rw_oom (onExit := fun _ => False) (pc := s0.pc)
      (rb := MachineRegs.ofState s0) halign hnr hlen hlen_le hprot (Or.inl hflags) hoff0
    refine Reaches.mono_post (fun pc' => ?_) hstep
    refine pure_sepConj_elim_left fun hpc' => ?_
    refine sepExists_elim fun base => ?_
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans ?_ (sepExists_intro _ { MachineRegs.ofState s0 with x0 := base })
    refine pure_sepConj_intro_left hpc' ?_
    rw [sepConj_emp]
    exact sepConj_elim_left _ _
  have hd : GroundHeap.empty.Disjoint h_frame :=
    ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl,
     fun _ _ _ _ hr => match hr with | .inl ⟨h1, _⟩ => nomatch h1 | .inr ⟨_, h2⟩ => nomatch h2⟩
  have hm : (GroundHeap.empty.union h_frame).Matches s0.mem := hfr
  have hreach := Reaches.ground_adequacy_stepReaches_oom hrun rfl hva hsig hd hm hfrozen hctx hpre hreaches
    (hicache := fun a ha _ => by
      have hlt : (a - s0.pc).toNat < 4 := by
        dsimp only [frozenDom, addrRangeDom] at ha
        have hlen4 : (leBytes32 svc0InstrWord).length = 4 := rfl
        rw [hlen4] at ha
        exact of_decide_eq_true ha
      have ha_eq : s0.pc + BitVec.ofNat 64 (a - s0.pc).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hi := hicache (a - s0.pc).toNat hlt
      rwa [ha_eq] at hi)
  have hmono : ∀ s,
      StepReaches Program.pureMem (fun sf =>
        (sf.status = .OutOfMemory ∧ h_frame.Matches sf.mem) ∨
        (sf.status = .Running ∧
         ∃ h_post : GroundHeap,
           sf.pc = s0.pc + 4#64 ∧
           h_post.Disjoint h_frame ∧
           (h_post.union h_frame).Matches sf.mem ∧
           GroundHoldsAtOom sf h_post AtomSep.emp)) s →
      StepReaches Program.pureMem (fun sf =>
        (sf.status = .OutOfMemory ∧ h_frame.Matches sf.mem) ∨
        (sf.status = .Running ∧ sf.pc = s0.pc + 4#64 ∧ h_frame.Matches sf.mem)) s := by
    intro s hr
    induction hr with
    | @here sf hdone =>
      rcases hdone with hoom | ⟨hrun', h_post, hpc', hd', hm', _⟩
      · exact .here (Or.inl hoom)
      · exact .here (Or.inr ⟨hrun', hpc', GroundHeap.matches_union_right hd' hm'⟩)
    | step hr' hp _ ih => exact .step hr' hp ih
  exact hmono s0 hreach

/-! ### Regression Tests for `heapEnvVm`, `toDslAtOomEnvVm`, and `SepAllocEnvVm` (`mappedPageRange`) -/

-- Backwards compatibility: `AllocIfaceFor` struct literals specifying only `heapEnvAnon`
-- (omitting `heapEnvVm`) still elaborate unchanged and reduce definitionally to `heapEnvAnon`.
private def legacyAnonAllocIface
    (P : LinuxOsState → BitVec 64 → (BitVec 64 → Bool) → Specs.Dsl.SepProp) :
    AllocIfaceFor LinuxOsState where
  heapEnvAnon := P
  block := fun _ _ _ => Specs.Dsl.emp

example (P : LinuxOsState → BitVec 64 → (BitVec 64 → Bool) → Specs.Dsl.SepProp) (s : State) :
    (legacyAnonAllocIface P).env s = P s.os s.tpidrEl0 s.mem.metaAnon := rfl

-- `(m.perm a).mapped` distinguishes mapped and unmapped bytes and is invariant under `Mem.write8`.
example (addr : BitVec 64) :
    let m : Memory :=
      { cells := fun a => if a = addr then some (some (Perm.rw, { anon := true }), 0#8) else none }
    (m.perm addr).mapped = true ∧
    (m.perm (addr + 1#64)).mapped = false ∧
    ((m.write8 addr 0x42#8).perm addr).mapped = true ∧
    ((m.write8 addr 0x42#8).perm (addr + 1#64)).mapped = false := by
  have hne : addr + 1#64 ≠ addr := by bv_omega
  refine ⟨by simp [Mem.perm, Option.mapped], by simp [Mem.perm, hne, Option.mapped], ?_, ?_⟩
  · rw [mem_write8_mapped]; simp [Mem.perm, Option.mapped]
  · rw [mem_write8_mapped]; simp [Mem.perm, hne, Option.mapped]

-- Soundness of `AllocIfaceFor.heapEnvVm` + `toDslAtOomEnvVm` against the unmapped interior-page
-- collision trap (issue #2710): even when a caller drops its frame (`R = emp`) leaving an interior
-- page `basePage + 1` of a multi-page (`stride > 4080`) group unobserved in `h_env`, a state where
-- any byte on `basePage + 1` is unmapped cannot satisfy `toDslAtOomEnvVm ... (mappedPageRange basePage 3)`.
theorem mappedPageRange_rejects_unmapped_interior_page (s : State) (basePage off : Nat)
    (hoff : off < 4096)
    (hunmapped : s.mem.perm (BitVec.ofNat 64 ((basePage + 1) * 4096 + off)) = none)
    (hwf : Specs.Dsl.WellFormedEntry s) :
    ¬ Specs.Dsl.Satisfies
        (toDslAtOomEnvVm s.os s.tpidrEl0 (fun a => s.mem.metaAnon a)
          (fun a => (s.mem.perm a).mapped) (mappedPageRange basePage 3)) s.mem := by
  rintro ⟨h, hholds, hm⟩
  let s' : State := { s with sve := { s.sve with pendingMovprfx := none } }
  have hat : GroundHoldsAtOom s' (toGroundHeap h) (mappedPageRange basePage 3) :=
    toDslAtOomEnvVm_to_holdsAtOom (s := s') hwf hm hholds rfl
  have hsound :=
    (GroundHoldsAtOom.mappedPageRange_sound hat (basePage + 1) (by omega) (by omega)).2 off hoff
  change (s.mem.perm (BitVec.ofNat 64 ((basePage + 1) * 4096 + off))).mapped = true at hsound
  rw [hunmapped] at hsound
  cases hsound

-- `SepAllocEnvVm` automatic typeclass synthesis across all allocator-environment primitives PLUS
-- `mappedPageTok` and `mappedPageRange`, plus `SepAllocEnvVm.of_anyVa_vaSlots1`.
example (b0 b1 tp addr u g l a : BitVec 64) (γ γ2 : GName) (pg : Nat)
    (m : Nat → Option (List (BitVec 8))) (flag : Bool) (vg : VaGranularity) :
    SepAllocEnvVm
      (oomAllowed ∗
       brkOwn b0 b1 ∗
       tpidrOwn .discarded tp ∗
       ptsToU32 (tp - 0xa4#64) .full 0#32 ∗
       ptsTo addr .full [1#8] ∗
       ptsTo addr .discarded [2#8] ∗
       ptsToUninit u 8 ∗
       protNoneRange g 4096 ∗
       ptsToLazyFree l 4096 ∗
       anonRange a 12288 ∗
       mappedPageTok pg ∗
       mappedPageRange (pg + 1) 3 ∗
       physMem 0 ∗
       vaSlots 4 ∗
       vmaToken a 12288 ∗
       ghostNatMapAuth γ m ∗
       ghostNatMapFrag γ 0 .full [] ∗
       ghostDfracBytes γ2 .discarded [0#8]) ∧
    SepAllocEnvVm
      ((if flag then vaSlotsAt vg 2 else AtomSep.emp) ∗ mappedPageRange pg 3 ∗ vaSlots 1) := by
  refine ⟨inferInstance, ?_⟩
  haveI : SepAllocEnvVmAnyVa
      ((if flag then vaSlotsAt vg 2 else AtomSep.emp) ∗ mappedPageRange pg 3 ∗ vaSlots 1) :=
    inferInstance
  exact SepAllocEnvVm.of_anyVa_vaSlots1 (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

-- End-to-end `abiCallOk_to_subroutine_ok_oom` on an `oom_when True` `rust_spec` with
-- `AllocIfaceFor.heapEnvVm` backed by `toDslAtOomEnvVm` carrying `mappedPageRange` over a 3-page
-- (`12 KiB`) group, using `toDslAtOomEnvVm_to_holdsAtOom` and `holdsAtOom_to_toDslAtOomEnvVm`.
private def testOomVmAlloc (p : BitVec 64) : AllocIfaceFor LinuxOsState where
  heapEnvVm := fun os tp anonOk mappedOk =>
    toDslAtOomEnvVm os tp anonOk mappedOk
      (oomAllowed ∗ anonRange p 12288 ∗ mappedPageRange (p.toNat / PAGE_SIZE) 3 ∗ vaSlots 1)
  block := fun _ _ _ => Specs.Dsl.emp

rust_spec oomVmAllocBridgeSpec (p : BitVec 64) fn% (dst : ptr, v : u64) where
  oom_when True
  requires (testOomVmAlloc p).env s0 ∗ (dst ↦₆₄ 0#64)
  ensures  (testOomVmAlloc p).env sf ∗ (dst ↦₆₄ v)

theorem oomVmAllocBridge_abiCallOk_to_subroutine_ok_oom (p : BitVec 64)
    {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (habi : ∀ dst v : BitVec 64,
      AbiCallOk (fun _ => False) entry ctx
        { stackNeed := 0
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = v⌝ ∗
            (ptsToU64 dst .full 0#64 ∗
              (oomAllowed ∗ anonRange p 12288 ∗ mappedPageRange (p.toNat / PAGE_SIZE) 3 ∗ vaSlots 1))
          post := fun _ _ =>
            ptsToU64 dst .full v ∗
              (oomAllowed ∗ anonRange p 12288 ∗ mappedPageRange (p.toNat / PAGE_SIZE) 3 ∗ vaSlots 1) }) :
    Specs.Dsl.subroutine_ok codeLoaded entry (oomVmAllocBridgeSpec p) := by
  refine abiCallOk_to_subroutine_ok_oom hfrozen hctx
    (hoom := fun _ _ _ _ => ⟨rfl, trivial⟩) ?_
  intro ⟨dst, v⟩ s0 h_pre _haapcs hwf _hcode hpre_dsl hm_pre
  rcases hpre_dsl with ⟨h_pure, h_sp, hd_p, rfl, ⟨rfl, hx0, hx1⟩, ⟨h_env, h_dst, hd_ed, rfl, henv_dsl, hdst_dsl⟩⟩
  have hm_sp : (h_env.union h_dst).Matches s0.mem := by
    have : Specs.Dsl.Heap.empty.union (h_env.union h_dst) = h_env.union h_dst := rfl
    rwa [this] at hm_pre
  have hd_ed_g : (toGroundHeap h_env).Disjoint (toGroundHeap h_dst) :=
    (toGroundHeap_disjoint_iff h_env h_dst).mpr hd_ed
  have hm_ed_g : ((toGroundHeap h_env).union (toGroundHeap h_dst)).Matches s0.mem := by
    rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr hm_sp
  have hm_env : h_env.Matches s0.mem :=
    (toGroundHeap_matches_iff _ _).mp (GroundHeap.matches_union_left hd_ed_g hm_ed_g)
  have hm_dst : h_dst.Matches s0.mem :=
    (toGroundHeap_matches_iff _ _).mp (GroundHeap.matches_union_right hd_ed_g hm_ed_g)
  have henv_at : GroundHoldsAtOom s0 (toGroundHeap h_env)
      (oomAllowed ∗ anonRange p 12288 ∗ mappedPageRange (p.toNat / PAGE_SIZE) 3 ∗ vaSlots 1) :=
    toDslAtOomEnvVm_to_holdsAtOom hwf hm_env henv_dsl
  have hdst_ex : GroundHoldsExactBupd (toGroundHeap h_dst) (ptsToU64 dst .full 0#64) :=
    dsl_pointsTo64_to_exact hdst_dsl
  obtain ⟨Pdst', hdst_upd, hcomb_at⟩ :=
    GroundHoldsExactBupd.sep_holdsAtOom_bupd (GroundHeap.disjoint_symm hd_ed_g)
      ((toGroundHeap_matches_iff _ _).mpr hm_dst) hdst_ex henv_at
  have hunion_eq :
      toGroundHeap (Specs.Dsl.Heap.empty.union (h_env.union h_dst)) =
      (toGroundHeap h_dst).union (toGroundHeap h_env) := by
    have : Specs.Dsl.Heap.empty.union (h_env.union h_dst) = h_env.union h_dst := rfl
    rw [this, toGroundHeap_union]
    exact GroundHeap.ext
      (funext fun a => by
        dsimp only [GroundHeap.union]
        rcases hd_ed_g.1 a with h1 | h2 | ⟨b, h1, h2⟩
        · rw [h1]; cases (toGroundHeap h_dst).phys a <;> rfl
        · rw [h2]; cases (toGroundHeap h_env).phys a <;> rfl
        · rw [h1, h2])
      (funext fun γ => by
        dsimp only [GroundHeap.union]
        rcases hd_ed_g.2.1 γ with h1 | h2
        · rw [h1]; cases (toGroundHeap h_dst).auth γ <;> rfl
        · rw [h2]; cases (toGroundHeap h_env).auth γ <;> rfl)
      (funext fun γ => funext fun k => by
        dsimp only [GroundHeap.union]
        rcases hd_ed_g.2.2.1 γ k with h1 | h2
        · rw [h1]; cases (toGroundHeap h_dst).frag γ k <;> rfl
        · rw [h2]; cases (toGroundHeap h_env).frag γ k <;> rfl)
  rw [hunion_eq]
  refine ⟨0,
    { stackNeed := 0
      pre := fun rb =>
        ⌜rb.x0 = dst ∧ rb.x1 = v⌝ ∗
        (ptsToU64 dst .full 0#64 ∗
          (oomAllowed ∗ anonRange p 12288 ∗ mappedPageRange (p.toNat / PAGE_SIZE) 3 ∗ vaSlots 1))
      post := fun _ _ =>
        ptsToU64 dst .full v ∗
          (oomAllowed ∗ anonRange p 12288 ∗ mappedPageRange (p.toNat / PAGE_SIZE) 3 ∗ vaSlots 1) },
    Pdst' ∗ (oomAllowed ∗ anonRange p 12288 ∗ mappedPageRange (p.toNat / PAGE_SIZE) 3 ∗ vaSlots 1),
    Nat.le_refl _, habi dst v, hcomb_at, ?_, fun _ => inferInstance, ?_⟩
  · rw [stackBelow_zero, emp_sepConj]
    refine Entails.trans hdst_upd (bupd_mono ?_)
    exact pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _)
  · intro sf h_post _hpc _hrun _hcs hpost_at
    have hpost_clean : GroundHoldsAtOom sf h_post
        (ptsToU64 dst .full v ∗
          (oomAllowed ∗ anonRange p 12288 ∗ mappedPageRange (p.toNat / PAGE_SIZE) 3 ∗ vaSlots 1)) :=
      hpost_at.entails (by rw [stackBelow_zero, emp_sepConj]; exact Entails.refl _)
    obtain ⟨h1, g2, hd12, hsub12, hh1, hg2⟩ := peel_oom_ptsToU64_full_to_pointsTo64 hpost_clean
    obtain ⟨h2, hsub2, hh2⟩ := holdsAtOom_to_toDslAtOomEnvVm hg2
    have hd_g21 : (toGroundHeap h2).Disjoint (toGroundHeap h1) :=
      GroundHeap.sub_disjoint_left hsub2 (GroundHeap.disjoint_symm hd12)
    have hsub_all : (toGroundHeap (h2.union h1)).Sub h_post := by
      have hunion_comm : (toGroundHeap h2).union (toGroundHeap h1) =
          (toGroundHeap h1).union (toGroundHeap h2) :=
        GroundHeap.ext
          (funext fun a => by
            dsimp only [GroundHeap.union]
            rcases hd_g21.1 a with ha | hb | ⟨b, ha, hb⟩
            · rw [ha]; cases (toGroundHeap h1).phys a <;> rfl
            · rw [hb]; cases (toGroundHeap h2).phys a <;> rfl
            · rw [ha, hb])
          (funext fun γ => by
            dsimp only [GroundHeap.union]
            rcases hd_g21.2.1 γ with ha | hb
            · rw [ha]; cases (toGroundHeap h1).auth γ <;> rfl
            · rw [hb]; cases (toGroundHeap h2).auth γ <;> rfl)
          (funext fun γ => funext fun k => by
            dsimp only [GroundHeap.union]
            rcases hd_g21.2.2.1 γ k with ha | hb
            · rw [ha]; cases (toGroundHeap h1).frag γ k <;> rfl
            · rw [hb]; cases (toGroundHeap h2).frag γ k <;> rfl)
      rw [toGroundHeap_union, hunion_comm]
      exact GroundHeap.sub_trans (GroundHeap.sub_union (GroundHeap.sub_refl _) hsub2 hd12) hsub12
    exact ⟨h2.union h1, hsub_all,
      ⟨h2, h1, (toGroundHeap_disjoint_iff h2 h1).mp hd_g21, rfl, hh2, hh1⟩⟩

end OomAndAllocBridgeTests

end ProofLib.Testing.RustAbiLayoutTests
