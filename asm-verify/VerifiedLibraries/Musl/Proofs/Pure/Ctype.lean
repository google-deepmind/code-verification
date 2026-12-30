/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure ASCII `<ctype.h>` Models (`VerifiedLibraries.Musl.Proofs.Pure.Ctype`)

ISA-free pure ASCII character-classification and case-folding models matching POSIX C-locale /
Zig 0.17.1 musl `<ctype.h>`:
- `asciiIsDigit`, `asciiIsUpper`, `asciiIsLower`, `asciiIsAlpha`, `asciiIsAlnum`
- `asciiLower`, `asciiUpper`
- Algebraic & bit-level equivalence lemmas (idempotence, NUL preservation, involution on letters,
  and exact bitvector match with Zig 0.17.1 musl `tolower`, `toupper`, and `isalnum`).

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-- ASCII decimal digit predicate (`'0'..'9'`). -/
@[expose] def asciiIsDigit (b : BitVec 8) : Bool :=
  0x30#8 ≤ b && b ≤ 0x39#8

/-- ASCII uppercase letter predicate (`'A'..'Z'`). -/
@[expose] def asciiIsUpper (b : BitVec 8) : Bool :=
  0x41#8 ≤ b && b ≤ 0x5a#8

/-- ASCII lowercase letter predicate (`'a'..'z'`). -/
@[expose] def asciiIsLower (b : BitVec 8) : Bool :=
  0x61#8 ≤ b && b ≤ 0x7a#8

/-- ASCII alphabetic predicate (`'A'..'Z'` or `'a'..'z'`). -/
@[expose] def asciiIsAlpha (b : BitVec 8) : Bool :=
  asciiIsUpper b || asciiIsLower b

/-- ASCII alphanumeric predicate (`'0'..'9'`, `'A'..'Z'`, or `'a'..'z'`). -/
@[expose] def asciiIsAlnum (b : BitVec 8) : Bool :=
  asciiIsDigit b || asciiIsAlpha b

/-- ASCII uppercase-to-lowercase fold (`'A'..'Z'` → `'a'..'z'`, all other bytes unchanged). -/
@[expose] def asciiLower (b : BitVec 8) : BitVec 8 :=
  if asciiIsUpper b then b ||| 0x20#8 else b

/-- ASCII lowercase-to-uppercase fold (`'a'..'z'` → `'A'..'Z'`, all other bytes unchanged). -/
@[expose] def asciiUpper (b : BitVec 8) : BitVec 8 :=
  if asciiIsLower b then b ^^^ 0x20#8 else b

theorem asciiIsAlnum_iff (b : BitVec 8) :
    asciiIsAlnum b = true ↔
      (0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39) ∨
      (0x41 ≤ b.toNat ∧ b.toNat ≤ 0x5a) ∨
      (0x61 ≤ b.toNat ∧ b.toNat ≤ 0x7a) := by
  revert b; decide

theorem asciiLower_zero : asciiLower 0#8 = 0#8 := rfl

theorem asciiUpper_zero : asciiUpper 0#8 = 0#8 := rfl

theorem asciiLower_eq_zero_iff (b : BitVec 8) : asciiLower b = 0#8 ↔ b = 0#8 := by
  revert b; decide

theorem asciiUpper_eq_zero_iff (b : BitVec 8) : asciiUpper b = 0#8 ↔ b = 0#8 := by
  revert b; decide

theorem asciiLower_idem (b : BitVec 8) : asciiLower (asciiLower b) = asciiLower b := by
  revert b; decide

theorem asciiUpper_idem (b : BitVec 8) : asciiUpper (asciiUpper b) = asciiUpper b := by
  revert b; decide

theorem asciiLower_asciiUpper (b : BitVec 8) : asciiLower (asciiUpper b) = asciiLower b := by
  revert b; decide

theorem asciiUpper_asciiLower (b : BitVec 8) : asciiUpper (asciiLower b) = asciiUpper b := by
  revert b; decide

theorem asciiLower_eq_add (b : BitVec 8) :
    asciiLower b = if 0x41 ≤ b.toNat ∧ b.toNat ≤ 0x5a then b + 0x20#8 else b := by
  revert b; decide

theorem asciiUpper_eq_sub (b : BitVec 8) :
    asciiUpper b = if 0x61 ≤ b.toNat ∧ b.toNat ≤ 0x7a then b - 0x20#8 else b := by
  revert b; decide

/-- Exact 32-bit unsigned-range bit-twiddling identity used by Zig 0.17.1 musl `tolower`,
    `strcasecmp`, and `strncasecmp`. -/
theorem asciiLower_zext32_eq (b : BitVec 8) :
    ((if BitVec.ult (b.zeroExtend 32 - 0x41#32) 0x1a#32 then 0x20#32 else 0#32) |||
      b.zeroExtend 32) = (asciiLower b).zeroExtend 32 := by
  revert b; decide

/-- Exact 32-bit unsigned-range bit-twiddling identity used by Zig 0.17.1 musl `toupper`. -/
theorem asciiUpper_zext32_eq (b : BitVec 8) :
    ((if BitVec.ult (b.zeroExtend 32 - 0x61#32) 0x1a#32 then 0x20#32 else 0#32) ^^^
      b.zeroExtend 32) = (asciiUpper b).zeroExtend 32 := by
  revert b; decide

/-- Exact 32-bit bit-twiddling identity used by Zig 0.17.1 musl `isalnum`. -/
theorem asciiIsAlnum_bitTwiddle (b : BitVec 8) :
    (BitVec.ult (b.zeroExtend 32 - 0x30#32) 0x0a#32 ||
      BitVec.ult ((b &&& 0xdf#8).zeroExtend 32 - 0x41#32) 0x1a#32) = asciiIsAlnum b := by
  revert b; decide

end

end VerifiedLibraries.Musl.Pure
