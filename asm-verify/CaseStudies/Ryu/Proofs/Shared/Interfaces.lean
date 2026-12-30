/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Spec.Top
public import CaseStudies.Ryu.Proofs.Shared.ListMove
public import VerifiedLibraries.Musl.Proofs.Interfaces

/-!
# Compositional `AbiSpec` Contracts & Existential Interfaces (`CaseStudies.Ryu.Proofs.Interfaces`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - Buffer & length constants (`ryuBufferBytes`, `ryuMaxF64Len`, `ryuMaxF32Len`) and pure
    overlapping byte-move helper `listMove`.
  - Placement-generic `AbiSpec` contracts (`memmoveSpec`, `writeMantissaLongSpec`, `format64Spec`,
    `format32Spec`, `ryuFormatF64Spec`, `ryuFormatF32Spec`, `ryuCliMainSpec`) with `@[simp]`
    `FrameX16` / `FrameX30` lemmas.
  - Existential subsystem interfaces (`RyuMemmoveIface`, `RyuWriteMantissaIface`,
    `RyuFormat64Iface`, `RyuFormat32Iface`, `RyuEntryIface`) decoupling callers from generated
    `CodeAtom`s and concrete `LinkPlacement`s.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

/-! ## 1. Leaf Subroutine Contracts (`memmove`, `write_mantissa_long`) -/

/-- AAPCS64 contract for `memmove(dst, src, count)` within one owned buffer `ptsTo buf .full bs`.
    Handles arbitrary overlap (`dst ≤ src` forward loop or `dst > src` backward loop). -/
@[expose] def memmoveSpec (buf : BitVec 64) (bs : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = buf + BitVec.ofNat 64 dstOff ∧
     rb.x1 = buf + BitVec.ofNat 64 srcOff ∧
     dstOff + rb.x2.toNat ≤ bs.length ∧
     srcOff + rb.x2.toNat ≤ bs.length ∧
     buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo buf .full bs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    ptsTo buf .full (listMove bs dstOff srcOff rb.x2.toNat)

#derive_abi_frames memmoveSpec

/-- AAPCS64 contract for `ryu::pretty::mantissa::write_mantissa_long(output, result)`:
    writes the `n = decimalLength d` ASCII decimal digits of `d < 10^17` backwards into
    `[result - n, result)` where `result = buf + (off + n)`. -/
@[expose] def writeMantissaLongSpec (buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 d ∧
     rb.x1 = buf + BitVec.ofNat 64 (off + decimalLength d) ∧
     d < 10 ^ 17 ∧
     off + decimalLength d ≤ bs.length ∧
     buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo buf .full bs
  post := fun _ _ =>
    ptsTo buf .full (AtomSep.Pure.writeSlice bs off (digitsToAscii (natToDigits10 d)))

#derive_abi_frames writeMantissaLongSpec

/-! ## 3. Core Formatter Contracts (`format64`, `format32`) -/

/-- AAPCS64 contract for `ryu::pretty::format64(f: f64, result: *mut u8) -> usize`:
    for finite `x` in `d0` (`rb.simd.v0.truncate 64`), writes `render64 x` at the start of the
    24-byte buffer at `x0` and returns `(render64 x).length` in `x0`. -/
@[expose] def format64Spec (x : BitVec 64) (buf0 : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.simd.v0.truncate 64 = x ∧
     fpFormat64.isNaNRaw x.toNat = false ∧
     fpFormat64.isInfRaw x.toNat = false ∧
     buf0.length = ryuBufferBytes ∧
     rb.x0.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full buf0
  post := fun rb rb' =>
    ∃ₛ buf1 : List (BitVec 8),
      ⌜buf1.length = ryuBufferBytes ∧
       rb'.x0.toNat = (render64 x).length ∧
       rb'.x0.toNat ≤ ryuMaxF64Len ∧
       buf1.take rb'.x0.toNat = render64 x⌝ ∗
      ptsTo rb.x0 .full buf1

#derive_abi_frames format64Spec

/-- AAPCS64 contract for `ryu::pretty::format32(f: f32, result: *mut u8) -> usize`:
    for finite `x` in `s0` (`rb.simd.v0.truncate 32`), writes `render32 x` at the start of the
    24-byte buffer at `x0` and returns `(render32 x).length` in `x0`. -/
@[expose] def format32Spec (x : BitVec 32) (buf0 : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.simd.v0.truncate 32 = x ∧
     fpFormat32.isNaNRaw x.toNat = false ∧
     fpFormat32.isInfRaw x.toNat = false ∧
     buf0.length = ryuBufferBytes ∧
     rb.x0.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full buf0
  post := fun rb rb' =>
    ∃ₛ buf1 : List (BitVec 8),
      ⌜buf1.length = ryuBufferBytes ∧
       rb'.x0.toNat = (render32 x).length ∧
       rb'.x0.toNat ≤ ryuMaxF32Len ∧
       buf1.take rb'.x0.toNat = render32 x⌝ ∗
      ptsTo rb.x0 .full buf1

#derive_abi_frames format32Spec

/-! ## 4. C-ABI Entry Contracts (`ryu_format_f64`, `ryu_format_f32`) & CLI `main` -/

/-- AAPCS64 contract for `ryu_format_f64(buf: *mut Buffer, x: f64) -> RyuStr`:
    returns `(ptr, len)` in `(x0, x1)` together with fractional read ownership of `render64 x`
    at `ptr` (`.discarded` `.rodata` for `NaN`/`±inf`, or `.full` prefix of `buf` for finite `x`)
    and a magic wand restoring full ownership of the 24-byte `buf`. -/
@[expose] def ryuFormatF64Spec (x : BitVec 64) (buf0 : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.simd.v0.truncate 64 = x ∧
     buf0.length = ryuBufferBytes ∧
     rb.x0.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full buf0
  post := fun rb rb' =>
    ∃ₛ dq : Dfrac, ∃ₛ buf1 : List (BitVec 8),
      ⌜buf1.length = ryuBufferBytes ∧
       rb'.x1.toNat = (render64 x).length ∧
       rb'.x1.toNat ≤ ryuMaxF64Len ∧
       rb'.x0.toNat + rb'.x1.toNat ≤ 2 ^ 64 ∧
       rb'.x0.toNat ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 dq (render64 x) ∗
      (ptsTo rb'.x0 dq (render64 x) -∗ ptsTo rb.x0 .full buf1)

#derive_abi_frames ryuFormatF64Spec

/-- AAPCS64 contract for `ryu_format_f32(buf: *mut Buffer, x: f32) -> RyuStr`. -/
@[expose] def ryuFormatF32Spec (x : BitVec 32) (buf0 : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.simd.v0.truncate 32 = x ∧
     buf0.length = ryuBufferBytes ∧
     rb.x0.toNat + ryuBufferBytes ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full buf0
  post := fun rb rb' =>
    ∃ₛ dq : Dfrac, ∃ₛ buf1 : List (BitVec 8),
      ⌜buf1.length = ryuBufferBytes ∧
       rb'.x1.toNat = (render32 x).length ∧
       rb'.x1.toNat ≤ ryuMaxF32Len ∧
       rb'.x0.toNat + rb'.x1.toNat ≤ 2 ^ 64 ∧
       rb'.x0.toNat ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 dq (render32 x) ∗
      (ptsTo rb'.x0 dq (render32 x) -∗ ptsTo rb.x0 .full buf1)

#derive_abi_frames ryuFormatF32Spec

/-- AAPCS64 contract for `main(void)` in `ryu_cli.c`: consumes tagged `f64`/`f32` records from
    `stdinStream rem`, appends formatted decimal lines to `stdoutStream outBytes`, and returns
    `0` on clean EOF or `1` on unknown tag / truncated record. -/
@[expose] def ryuCliMainSpec (rem outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 208
  pre := fun _ =>
    stdinStream rem ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    let (ok, expected) := evalRyuStream rem
    ∃ₛ rem' : List (BitVec 8),
      ⌜rb'.x0.truncate 32 = (if ok then 0#32 else 1#32)⌝ ∗
      stdinStream rem' ∗
      stdoutStream (outBytes ++ expected)

#derive_abi_frames ryuCliMainSpec

/-! ## 5. Existential Subsystem Interfaces -/

/-- Existential interface for `memmove` at `memmoveAddr`. -/
structure RyuMemmoveIface (onExit : ProcessOutcome → Prop) (memmoveAddr : BitVec 64) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  memmove_ok : ∀ (buf : BitVec 64) (bs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit memmoveAddr Ctx (memmoveSpec buf bs dstOff srcOff)

attribute [instance] RyuMemmoveIface.isPers

/-- Existential interface for `ryu::pretty::mantissa::write_mantissa_long` at `wmAddr`. -/
structure RyuWriteMantissaIface (onExit : ProcessOutcome → Prop) (wmAddr : BitVec 64) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  wm_ok : ∀ (buf : BitVec 64) (bs : List (BitVec 8)) (d off : Nat),
    AbiCallOk onExit wmAddr Ctx (writeMantissaLongSpec buf bs d off)

attribute [instance] RyuWriteMantissaIface.isPers

/-- Existential interface for `ryu::pretty::format64` at `fmt64Addr`. -/
structure RyuFormat64Iface (onExit : ProcessOutcome → Prop) (fmt64Addr : BitVec 64) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  fmt64_ok : ∀ (x : BitVec 64) (buf0 : List (BitVec 8)),
    AbiCallOk onExit fmt64Addr Ctx (format64Spec x buf0)

attribute [instance] RyuFormat64Iface.isPers

/-- Existential interface for `ryu::pretty::format32` at `fmt32Addr`. -/
structure RyuFormat32Iface (onExit : ProcessOutcome → Prop) (fmt32Addr : BitVec 64) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  fmt32_ok : ∀ (x : BitVec 32) (buf0 : List (BitVec 8)),
    AbiCallOk onExit fmt32Addr Ctx (format32Spec x buf0)

attribute [instance] RyuFormat32Iface.isPers

/-- Existential interface for C-ABI entry points `ryu_format_f64` and `ryu_format_f32`. -/
structure RyuEntryIface (onExit : ProcessOutcome → Prop) (f64Addr f32Addr : BitVec 64) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  f64_ok : ∀ (x : BitVec 64) (buf0 : List (BitVec 8)),
    AbiCallOk onExit f64Addr Ctx (ryuFormatF64Spec x buf0)
  f32_ok : ∀ (x : BitVec 32) (buf0 : List (BitVec 8)),
    AbiCallOk onExit f32Addr Ctx (ryuFormatF32Spec x buf0)

attribute [instance] RyuEntryIface.isPers

end CaseStudies.Ryu

end
