/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import CaseStudies.Ryu.Spec.Model

/-!
# ISA-Agnostic Whole-Binary & Mathematical Specification for `ryu` v1.0.23 (`CaseStudies.Ryu.Spec.Core`)

- **Layer & Role:** Trusted ISA-agnostic process and mathematical specification (`Role::Spec`, `0`
  theorems; imports **only** `AsmCore.Process.Semantics` and [`Spec/Model.lean`](Model.lean) — zero
  `Arm64` and zero `X86` imports).
- **Observable CLI Protocol (`evalRyuStream` / `RyuStmtFor`):**
  Reads a stream of tagged little-endian IEEE-754 float records from `stdin`:
  - `'d'` (`0x64`) followed by 8 little-endian bytes (`x : BitVec 64`): emits `render64 x ++ "\n"`
    to `stdout`.
  - `'f'` (`0x66`) followed by 4 little-endian bytes (`x : BitVec 32`): emits `render32 x ++ "\n"`
    to `stdout`.
  Exits with status `0` on clean EOF at a record boundary, or `1` on an unknown tag or truncated
  record (having already emitted all complete valid records before the error). Always produces
  `out.signal = none`, empty `stderr`, and unchanged filesystem entries.
- **Declarative Mathematical Adequacy (`RyuRender64DeclarativeStmt`, `RyuRender32DeclarativeStmt`,
  `RyuIntervalIffRoundsTo64Stmt`, `RyuIntervalIffRoundsTo32Stmt`):**
  Shared verbatim across AArch64 and x86-64.
-/

@[expose] public section

namespace CaseStudies.Ryu

open AsmCore AsmCore.Process

/-! ## 1. Streaming Record Specification -/

/-- Decode 4 little-endian bytes into an IEEE-754 `f32` bit-pattern. -/
def u32OfLeBytes (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  b3 ++ b2 ++ b1 ++ b0

/-- Decode 8 little-endian bytes into an IEEE-754 `f64` bit-pattern. -/
def u64OfLeBytes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

/-- Reference stream evaluator for `ryu_cli`: returns `(ok, stdout)` where `ok = true` iff
    `stdin` consists of zero or more complete `'d' + 8 LE bytes` (`f64`) and `'f' + 4 LE bytes`
    (`f32`) records, and `stdout` is the concatenation of `render64 x ++ "\n"` /
    `render32 x ++ "\n"` for every complete valid record before EOF or the first malformed record. -/
def evalRyuStream : List (BitVec 8) → Bool × List (BitVec 8)
  | [] => (true, [])
  | tag :: rest =>
    if tag = asciic!"d" then
      match rest with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail =>
        let x := u64OfLeBytes b0 b1 b2 b3 b4 b5 b6 b7
        let (ok, outTail) := evalRyuStream tail
        (ok, render64 x ++ [asciic!"\n"] ++ outTail)
      | _ => (false, [])
    else if tag = asciic!"f" then
      match rest with
      | b0 :: b1 :: b2 :: b3 :: tail =>
        let x := u32OfLeBytes b0 b1 b2 b3
        let (ok, outTail) := evalRyuStream tail
        (ok, render32 x ++ [asciic!"\n"] ++ outTail)
      | _ => (false, [])
    else
      (false, [])

/-! ## 2. ISA-Agnostic Headline Theorem Statements -/

/-- **Headline (whole binary, ISA-agnostic)**: for every valid Linux `execve(2)` input
    (`M.inputsValid inputs`, with no artificial cap on `stdin` length or physical memory budget),
    `elfBytes` terminates cleanly without signals or OOM, leaves `stderr` empty and the filesystem
    unchanged, and matches `evalRyuStream inputs.stdin` (`exitCode = 0` on clean EOF, `1` on
    unknown tag or truncated record). -/
def RyuStmtFor (M : Machine) (elfBytes : List (BitVec 8)) : Prop :=
  AsmCore.Process.ElfRunsTo M elfBytes
    (fun inputs => M.inputsValid inputs)
    (fun inputs out =>
      let (ok, expected) := evalRyuStream inputs.stdin
      out.exitCode = (if ok then 0#64 else 1#64) ∧
      out.signal = none ∧
      out.stdout = expected ∧
      out.stderr = [] ∧
      out.fs.entries = (initFsState inputs).entries)
    (fun _ _ => False)
    M.defaultProg

/-- **Declarative adequacy and uniqueness of `render64`**:
    1. For every `x : BitVec 64`, `render64 x` satisfies the declarative specification
       `RyuOutputSpec64 x (render64 x)`.
    2. For every finite non-zero `x : BitVec 64`, `chooseDecimal64 x` satisfies `IsRyuDecimal64`
       and is the **unique** pair `(d, k)` satisfying `IsRyuDecimal64 x d' k'`. -/
def RyuRender64DeclarativeStmt : Prop :=
  (∀ x : BitVec 64, RyuOutputSpec64 x (render64 x)) ∧
  (∀ x : BitVec 64,
    !fpFormat64.isNaNRaw x.toNat →
    !fpFormat64.isInfRaw x.toNat →
    !fpFormat64.isZeroRaw x.toNat →
    let (d, k) := chooseDecimal64 x
    IsRyuDecimal64 x d k ∧
    ∀ (d' : Nat) (k' : Int), IsRyuDecimal64 x d' k' → d' = d ∧ k' = k)

/-- **Declarative adequacy and uniqueness of `render32`**:
    1. For every `x : BitVec 32`, `render32 x` satisfies the declarative specification
       `RyuOutputSpec32 x (render32 x)`.
    2. For every finite non-zero `x : BitVec 32`, `chooseDecimal32 x` satisfies `IsRyuDecimal32`
       and is the **unique** pair `(d, k)` satisfying `IsRyuDecimal32 x d' k'`. -/
def RyuRender32DeclarativeStmt : Prop :=
  (∀ x : BitVec 32, RyuOutputSpec32 x (render32 x)) ∧
  (∀ x : BitVec 32,
    !fpFormat32.isNaNRaw x.toNat →
    !fpFormat32.isInfRaw x.toNat →
    !fpFormat32.isZeroRaw x.toNat →
    let (d, k) := chooseDecimal32 x
    IsRyuDecimal32 x d k ∧
    ∀ (d' : Nat) (k' : Int), IsRyuDecimal32 x d' k' → d' = d ∧ k' = k)

/-- **Option A ⇔ Option B (`f64`)**: for every finite non-zero `x : BitVec 64` and candidate `(d, k)`,
    the nearest-float round-trip definition `RoundsTo64 x d k` (Option A) holds if and only if
    `d · 10^k` lies in Ryu's rounding interval `InRyuInterval64 x d k` (Option B). -/
def RyuIntervalIffRoundsTo64Stmt : Prop :=
  ∀ (x : BitVec 64) (d : Nat) (k : Int),
    !fpFormat64.isNaNRaw x.toNat →
    !fpFormat64.isInfRaw x.toNat →
    !fpFormat64.isZeroRaw x.toNat →
    (RoundsTo64 x d k ↔ InRyuInterval64 x d k)

/-- **Option A ⇔ Option B (`f32`)**: for every finite non-zero `x : BitVec 32` and candidate `(d, k)`,
    the nearest-float round-trip definition `RoundsTo32 x d k` (Option A) holds if and only if
    `d · 10^k` lies in Ryu's rounding interval `InRyuInterval32 x d k` (Option B). -/
def RyuIntervalIffRoundsTo32Stmt : Prop :=
  ∀ (x : BitVec 32) (d : Nat) (k : Int),
    !fpFormat32.isNaNRaw x.toNat →
    !fpFormat32.isInfRaw x.toNat →
    !fpFormat32.isZeroRaw x.toNat →
    (RoundsTo32 x d k ↔ InRyuInterval32 x d k)

/-! ## 3. Concrete Stream Witnesses -/

example : evalRyuStream [] = (true, []) := by decide +kernel

example :
    evalRyuStream
      [asciic!"d", 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xf0#8, 0x3f#8,
       asciic!"d", 0x9a#8, 0x99#8, 0x99#8, 0x99#8, 0x99#8, 0x99#8, 0xb9#8, 0x3f#8,
       asciic!"d", 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xf8#8, 0x7f#8,
       asciic!"f", 0x00#8, 0x00#8, 0x80#8, 0x3f#8,
       asciic!"f", 0xcd#8, 0xcc#8, 0xcc#8, 0x3d#8] =
    (true, ascii!"1.0\n0.1\nNaN\n1.0\n0.1\n") := by decide +kernel

example :
    evalRyuStream [asciic!"d", 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xf0#8, 0x3f#8,
      asciic!"x"] = (false, ascii!"1.0\n") := by decide +kernel

example :
    evalRyuStream [asciic!"f", 0x00#8, 0x00#8] = (false, []) := by decide +kernel

end CaseStudies.Ryu
