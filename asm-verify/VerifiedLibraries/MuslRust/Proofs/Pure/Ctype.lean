/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure ASCII `<ctype.h>` Specifications (`VerifiedLibraries.MuslRust.Proofs.Pure.Ctype`)

ISA-free pure models for the POSIX `"C"` locale `<ctype.h>` predicates and case conversions
implemented by stock Rust 1.98.1 `libc.a` (`isspace`, `isdigit`, `isalpha`, `isalnum`, `isxdigit`,
`isblank`, `tolower`, `toupper`). Both exact 32-bit (`int`, including `EOF = -1`) and 8-bit
(`unsigned char`) views are provided along with bridge lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Pure

public section

/-- Exact 32-bit musl `isspace(c)`: `' '` (`0x20`) or `'\t'..'\r'` (`0x09..0x0d`). -/
@[expose] def asciiIsSpace32 (c : BitVec 32) : Bool :=
  c == 0x20#32 || decide ((c - 0x09#32).toNat ≤ 4)

/-- Exact 32-bit musl `isdigit(c)`: `'0'..'9'` (`0x30..0x39`). -/
@[expose] def asciiIsDigit32 (c : BitVec 32) : Bool :=
  decide ((c - 0x30#32).toNat ≤ 9)

/-- Exact 32-bit musl `isalpha(c)`: `'A'..'Z'` or `'a'..'z'`. -/
@[expose] def asciiIsAlpha32 (c : BitVec 32) : Bool :=
  decide (((c ||| 0x20#32) - 0x61#32).toNat ≤ 25)

/-- Exact 32-bit musl `isalnum(c)`: ASCII letter or decimal digit. -/
@[expose] def asciiIsAlnum32 (c : BitVec 32) : Bool :=
  asciiIsAlpha32 c || asciiIsDigit32 c

/-- Exact 32-bit musl `isxdigit(c)`: decimal digit or `'A'..'F'` / `'a'..'f'`. -/
@[expose] def asciiIsXdigit32 (c : BitVec 32) : Bool :=
  asciiIsDigit32 c || decide (((c ||| 0x20#32) - 0x61#32).toNat ≤ 5)

/-- Exact 32-bit musl `isblank(c)`: `' '` (`0x20`) or `'\t'` (`0x09`). -/
@[expose] def asciiIsBlank32 (c : BitVec 32) : Bool :=
  c == 0x20#32 || c == 0x09#32

/-- Exact 32-bit musl `tolower(c)`: maps `'A'..'Z'` to `'a'..'z'`, leaves all other `int` values
    (including `EOF = -1`) unchanged. -/
@[expose] def asciiToLower32 (c : BitVec 32) : BitVec 32 :=
  if (c - 0x41#32).toNat < 26 then c ||| 0x20#32 else c

/-- Exact 32-bit musl `toupper(c)`: maps `'a'..'z'` to `'A'..'Z'`, leaves all other `int` values
    (including `EOF = -1`) unchanged. -/
@[expose] def asciiToUpper32 (c : BitVec 32) : BitVec 32 :=
  if (c - 0x61#32).toNat < 26 then c &&& 0x5f#32 else c

/-- 8-bit ASCII predicates and case conversions (`unsigned char`). -/
@[expose] def asciiIsSpace (b : BitVec 8) : Bool :=
  b == 0x20#8 || (0x09#8 ≤ b && b ≤ 0x0d#8)

@[expose] def asciiIsDigit (b : BitVec 8) : Bool :=
  0x30#8 ≤ b && b ≤ 0x39#8

@[expose] def asciiIsUpper (b : BitVec 8) : Bool :=
  0x41#8 ≤ b && b ≤ 0x5a#8

@[expose] def asciiIsLower (b : BitVec 8) : Bool :=
  0x61#8 ≤ b && b ≤ 0x7a#8

@[expose] def asciiIsAlpha (b : BitVec 8) : Bool :=
  asciiIsUpper b || asciiIsLower b

@[expose] def asciiIsAlnum (b : BitVec 8) : Bool :=
  asciiIsAlpha b || asciiIsDigit b

@[expose] def asciiIsXdigit (b : BitVec 8) : Bool :=
  asciiIsDigit b || (0x41#8 ≤ b && b ≤ 0x46#8) || (0x61#8 ≤ b && b ≤ 0x66#8)

@[expose] def asciiIsBlank (b : BitVec 8) : Bool :=
  b == 0x20#8 || b == 0x09#8

@[expose] def asciiLower (b : BitVec 8) : BitVec 8 :=
  if asciiIsUpper b then b + 0x20#8 else b

@[expose] def asciiUpper (b : BitVec 8) : BitVec 8 :=
  if asciiIsLower b then b - 0x20#8 else b

/-- Zero-extended `Bool` return word (`0#64` or `1#64`) matching AArch64 `cset w0, ...`. -/
@[expose] def boolToBV64 (b : Bool) : BitVec 64 :=
  if b then 1#64 else 0#64

theorem asciiIsSpace32_zext8 (b : BitVec 8) :
    asciiIsSpace32 (b.zeroExtend 32) = asciiIsSpace b := by
  revert b; decide

theorem asciiIsDigit32_zext8 (b : BitVec 8) :
    asciiIsDigit32 (b.zeroExtend 32) = asciiIsDigit b := by
  revert b; decide

theorem asciiIsAlpha32_zext8 (b : BitVec 8) :
    asciiIsAlpha32 (b.zeroExtend 32) = asciiIsAlpha b := by
  revert b; decide

theorem asciiIsAlnum32_zext8 (b : BitVec 8) :
    asciiIsAlnum32 (b.zeroExtend 32) = asciiIsAlnum b := by
  revert b; decide

theorem asciiIsXdigit32_zext8 (b : BitVec 8) :
    asciiIsXdigit32 (b.zeroExtend 32) = asciiIsXdigit b := by
  revert b; decide

theorem asciiIsBlank32_zext8 (b : BitVec 8) :
    asciiIsBlank32 (b.zeroExtend 32) = asciiIsBlank b := by
  revert b; decide

theorem asciiToLower32_zext8 (b : BitVec 8) :
    asciiToLower32 (b.zeroExtend 32) = (asciiLower b).zeroExtend 32 := by
  revert b; decide

theorem asciiToUpper32_zext8 (b : BitVec 8) :
    asciiToUpper32 (b.zeroExtend 32) = (asciiUpper b).zeroExtend 32 := by
  revert b; decide

theorem asciiLower_zero : asciiLower 0#8 = 0#8 := by decide
theorem asciiUpper_zero : asciiUpper 0#8 = 0#8 := by decide

theorem asciiLower_idem (b : BitVec 8) : asciiLower (asciiLower b) = asciiLower b := by
  revert b; decide

theorem asciiUpper_idem (b : BitVec 8) : asciiUpper (asciiUpper b) = asciiUpper b := by
  revert b; decide

theorem asciiIsSpace32_eof : asciiIsSpace32 0xffffffff#32 = false := by decide
theorem asciiIsDigit32_eof : asciiIsDigit32 0xffffffff#32 = false := by decide
theorem asciiIsAlpha32_eof : asciiIsAlpha32 0xffffffff#32 = false := by decide
theorem asciiIsAlnum32_eof : asciiIsAlnum32 0xffffffff#32 = false := by decide
theorem asciiIsXdigit32_eof : asciiIsXdigit32 0xffffffff#32 = false := by decide
theorem asciiIsBlank32_eof : asciiIsBlank32 0xffffffff#32 = false := by decide
theorem asciiToLower32_eof : asciiToLower32 0xffffffff#32 = 0xffffffff#32 := by decide
theorem asciiToUpper32_eof : asciiToUpper32 0xffffffff#32 = 0xffffffff#32 := by decide

end

end VerifiedLibraries.MuslRust.Pure
