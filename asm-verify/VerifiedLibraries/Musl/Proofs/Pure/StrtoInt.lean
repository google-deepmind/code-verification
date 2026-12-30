/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure Integer-Parsing Models (`VerifiedLibraries.Musl.Proofs.Pure.StrtoInt`)

ISA-free pure models for Zig 0.17.1 `c.stdlib.strtoimax` (`strtol` / `strtoll` / `strtoimax`)
and `c.stdlib.strtoul` (`strtoul` / `strtoull` / `strtoumax`), with character/base equivalences,
exact loop step equations, `consumed ≤ bs.length` bounds, and AArch64 `UMULH`/`SMULH`/`ADDS`/`SUBS`
overflow equivalences. Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

public section

/-! ## 1. Constants, Character Predicates, & Result Structure -/

@[expose] def errnoEinval : BitVec 32 := 22#32
@[expose] def errnoErange : BitVec 32 := 34#32
@[expose] def int64Min : BitVec 64 := 0x8000000000000000#64
@[expose] def int64Max : BitVec 64 := 0x7fffffffffffffff#64
@[expose] def uint64Max : BitVec 64 := 0xffffffffffffffff#64

/-- True iff `x` fits in signed 64-bit two's complement range `[-2^63, 2^63 - 1]`. -/
@[expose] def i64Fits (x : Int) : Bool :=
  decide (-(2 ^ 63 : Int) ≤ x ∧ x ≤ 2 ^ 63 - 1)

/-- ASCII whitespace predicate matching `'\t'..'\r'` (`0x09..0x0d`) and `' '` (`0x20`). -/
@[expose] def isAsciiSpace (b : BitVec 8) : Bool :=
  BitVec.ult (b - 9#8) 5#8 || b == 0x20#8

/-- Base-36 digit value of an ASCII byte (`'0'..'9'`, `'A'..'Z'`, `'a'..'z'`), or `none`. -/
@[expose] def charDigitVal? (b : BitVec 8) : Option Nat :=
  if 0x30 ≤ b.toNat && b.toNat ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b.toNat && b.toNat ≤ 0x5a then some (b.toNat - 0x41 + 10)
  else if 0x61 ≤ b.toNat && b.toNat ≤ 0x7a then some (b.toNat - 0x61 + 10)
  else none

/-- Convert an ASCII alphanumeric byte to its numeric digit value in `base`, if `< base`. -/
@[expose] def charToDigit? (b : BitVec 8) (base : Nat) : Option Nat :=
  let ov := charDigitVal? b
  if h : ov.isSome then
    let d := ov.get h
    if d < base then some d else none
  else none

/-- ASCII hexadecimal digit predicate (`'0'..'9'`, `'A'..'F'`, `'a'..'f'`). -/
@[expose] def isHexDigit (b : BitVec 8) : Bool :=
  (charToDigit? b 16).isSome

@[expose] def skipSpacesFuel (bs : List (BitVec 8)) (pos : Nat) : Nat → Nat
  | 0 => pos
  | fuel + 1 => if isAsciiSpace (bs.getD pos 0#8) then skipSpacesFuel bs (pos + 1) fuel else pos

/-- Advance `pos` past contiguous ASCII whitespace bytes in `bs`. -/
@[expose] def skipSpaces (bs : List (BitVec 8)) (pos : Nat) : Nat :=
  skipSpacesFuel bs pos (bs.length - pos)

/-- Result of `strtoimaxPure` / `strtoulPure`: parsed value, consumed byte count (`endptr - buf`),
    and optional `errno` write (`none` leaves `errno` unchanged). -/
structure StrtoResult where
  val : BitVec 64
  consumed : Nat
  errnoOpt : Option (BitVec 32)
deriving DecidableEq, Repr

/-! ## 2. Digit-Accumulation Loops & Top-Level Models -/

/-- Generic checked digit-accumulation loop matching Zig 0.17.1 `parseDigitsWithSignGenericCharacter`:
    on the first overflowing digit (`step acc d = none`), advances `pos` by `1` and returns
    `(true, ovfVal, pos + 1)` immediately without draining subsequent digits. -/
@[expose] def zigParseDigitsLoop (bs : List (BitVec 8)) (base : Nat) (ovfVal : BitVec 64)
    (step : BitVec 64 → Nat → Option (BitVec 64)) (pos : Nat) (acc : BitVec 64) :
    Nat → Bool × BitVec 64 × Nat
  | 0 => (false, acc, pos)
  | fuel + 1 =>
    let od := charToDigit? (bs.getD pos 0#8) base
    if hd : od.isSome then
      let onext := step acc (od.get hd)
      if hn : onext.isSome then
        zigParseDigitsLoop bs base ovfVal step (pos + 1) (onext.get hn) fuel
      else (true, ovfVal, pos + 1)
    else (false, acc, pos)

@[expose] def stepPosI64 (base : Nat) (acc : BitVec 64) (d : Nat) : Option (BitVec 64) :=
  if !i64Fits (acc.toInt * (base : Int)) then none
  else if !i64Fits ((acc * BitVec.ofNat 64 base).toInt + (d : Int)) then none
  else some (acc * BitVec.ofNat 64 base + BitVec.ofNat 64 d)

@[expose] def stepNegI64 (base : Nat) (acc : BitVec 64) (d : Nat) : Option (BitVec 64) :=
  if !i64Fits (acc.toInt * (base : Int)) then none
  else if !i64Fits ((acc * BitVec.ofNat 64 base).toInt - (d : Int)) then none
  else some (acc * BitVec.ofNat 64 base - BitVec.ofNat 64 d)

@[expose] def stepU64 (base : Nat) (acc : BitVec 64) (d : Nat) : Option (BitVec 64) :=
  if acc.toNat * base ≥ 2 ^ 64 then none
  else if (acc * BitVec.ofNat 64 base).toNat + d ≥ 2 ^ 64 then none
  else some (acc * BitVec.ofNat 64 base + BitVec.ofNat 64 d)

/-- Positive signed 64-bit digit accumulation matching Zig 0.17.1 (`(overflowed, val, endPos)`). -/
@[expose] def zigParseDigitsPosI64 (bs : List (BitVec 8)) (pos base : Nat)
    (acc : BitVec 64) : Bool × BitVec 64 × Nat :=
  zigParseDigitsLoop bs base int64Max (stepPosI64 base) pos acc (bs.length - pos)

/-- Negative signed 64-bit digit accumulation matching Zig 0.17.1 (`(overflowed, val, endPos)`). -/
@[expose] def zigParseDigitsNegI64 (bs : List (BitVec 8)) (pos base : Nat)
    (acc : BitVec 64) : Bool × BitVec 64 × Nat :=
  zigParseDigitsLoop bs base int64Min (stepNegI64 base) pos acc (bs.length - pos)

/-- Unsigned 64-bit digit accumulation matching Zig 0.17.1 (`(overflowed, val, endPos)`). -/
@[expose] def zigParseDigitsU64 (bs : List (BitVec 8)) (pos base : Nat)
    (acc : BitVec 64) : Bool × BitVec 64 × Nat :=
  zigParseDigitsLoop bs base uint64Max (stepU64 base) pos acc (bs.length - pos)

/-- Shared whitespace, sign, and base-prefix parser matching Zig 0.17.1 `stringToInteger`.
    Returns `some (neg, realBase, digitPos)` when at least one valid digit exists, or `none`. -/
@[expose] def parseDigitPrefix (bs : List (BitVec 8)) (base32 : BitVec 32) :
    Option (Bool × Nat × Nat) :=
  let pos0 := skipSpaces bs 0
  let b0 := bs.getD pos0 0#8
  let neg := b0 == 0x2d#8
  let pos := if b0 == 0x2d#8 || b0 == 0x2b#8 then pos0 + 1 else pos0
  let c0 := bs.getD pos 0#8
  if c0 == 0x30#8 then
    if (base32 == 0#32 || base32 == 16#32) &&
        ((bs.getD (pos + 1) 0#8 ||| 0x20#8) == 0x78#8) &&
        isHexDigit (bs.getD (pos + 2) 0#8) then
      some (neg, 16, pos + 2)
    else if base32 == 0#32 then some (neg, 8, pos)
    else some (neg, base32.toNat, pos)
  else
    let realBase := if base32 == 0#32 then 10 else base32.toNat
    if (charToDigit? c0 realBase).isNone then none
    else some (neg, realBase, pos)

/-- Pure model of Zig 0.17.1 `c.stdlib.strtoimax` (`strtol`, `strtoll`, `strtoimax`). -/
@[expose] def strtoimaxPure (bs : List (BitVec 8)) (base32 : BitVec 32) : StrtoResult :=
  if base32.toNat > 36 || base32.toNat == 1 then ⟨0#64, 0, some errnoEinval⟩
  else
    let op := parseDigitPrefix bs base32
    if hp : op.isSome then
      let t := op.get hp
      if t.1 then
        let r := zigParseDigitsNegI64 bs t.2.2 t.2.1 0#64
        if r.1 then ⟨int64Min, r.2.2, some errnoErange⟩ else ⟨r.2.1, r.2.2, none⟩
      else
        let r := zigParseDigitsPosI64 bs t.2.2 t.2.1 0#64
        if r.1 then ⟨int64Max, r.2.2, some errnoErange⟩ else ⟨r.2.1, r.2.2, none⟩
    else ⟨0#64, 0, none⟩

/-- Pure model of Zig 0.17.1 `c.stdlib.strtoul` (`strtoul`, `strtoull`, `strtoumax`). -/
@[expose] def strtoulPure (bs : List (BitVec 8)) (base32 : BitVec 32) : StrtoResult :=
  if base32.toNat > 36 || base32.toNat == 1 then ⟨0#64, 0, some errnoEinval⟩
  else
    let op := parseDigitPrefix bs base32
    if hp : op.isSome then
      let t := op.get hp
      let r := zigParseDigitsU64 bs t.2.2 t.2.1 0#64
      if r.1 then ⟨uint64Max, r.2.2, some errnoErange⟩
      else ⟨if t.1 then 0#64 - r.2.1 else r.2.1, r.2.2, none⟩
    else ⟨0#64, 0, none⟩

/-! ## 3. Character & Base Classification Lemmas -/

theorem isAsciiSpace_nul : isAsciiSpace 0#8 = false := by decide

theorem isAsciiSpace_iff (b : BitVec 8) :
    isAsciiSpace b = true ↔ b = 0x20#8 ∨ (0x09#8 ≤ b ∧ b ≤ 0x0d#8) := by
  simp only [isAsciiSpace, Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq,
    BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hb := b.isLt
  constructor
  · rintro (h | rfl); exact Or.inr (by omega); exact Or.inl rfl
  · rintro (rfl | ⟨h1, h2⟩); exact Or.inr rfl; exact Or.inl (by omega)

theorem charToDigit?_nul (base : Nat) : charToDigit? 0#8 base = none := by
  simp [charToDigit?, charDigitVal?]

theorem charToDigit?_zero {base : Nat} (hbase : 0 < base) :
    charToDigit? 0x30#8 base = some 0 := by
  simp [charToDigit?, charDigitVal?, hbase]

private theorem charDigitVal?_lt_36 (b : BitVec 8) :
    (charDigitVal? b).all (fun d => decide (d < 36)) = true := by revert b; decide +kernel

theorem charToDigit?_lt {b : BitVec 8} {base d : Nat} (h : charToDigit? b base = some d) :
    d < base := by
  unfold charToDigit? at h; dsimp only at h
  split at h
  · split at h <;> simp_all
  · cases h

theorem charToDigit?_lt_36 {b : BitVec 8} {base d : Nat} (h : charToDigit? b base = some d) :
    d < 36 := by
  have hall := charDigitVal?_lt_36 b
  unfold charToDigit? at h; dsimp only at h
  split at h
  · rename_i hs
    split at h
    · injection h with hd; subst hd
      rw [← Option.some_get hs] at hall
      simpa only [Option.all_some, decide_eq_true_eq] using hall
    · cases h
  · cases h

private theorem charDigitVal?_eq_bitLevel (b : BitVec 8) :
    charDigitVal? b =
      if BitVec.ult (b - 0x30#8) 10#8 then some (b - 0x30#8).toNat
      else if BitVec.ult ((b ||| 0x20#8) - 0x61#8) 26#8 then
        some (((b ||| 0x20#8) - 0x61#8).toNat + 10)
      else none := by revert b; decide +kernel

/-- Exact equivalence between `charToDigit?` and the bit-level AArch64 check emitted by Zig
    (`b - 0x30 < 10` for digits, `(b | 0x20) - 0x61 < 26` for ASCII letters). -/
theorem charToDigit?_eq_bitLevel (b : BitVec 8) (base : Nat) :
    charToDigit? b base =
      if BitVec.ult (b - 0x30#8) 10#8 then
        let d := (b - 0x30#8).toNat
        if d < base then some d else none
      else if BitVec.ult ((b ||| 0x20#8) - 0x61#8) 26#8 then
        let d := ((b ||| 0x20#8) - 0x61#8).toNat + 10
        if d < base then some d else none
      else none := by
  simp only [charToDigit?, charDigitVal?_eq_bitLevel b]
  split
  · simp
  · split <;> simp

theorem isHexDigit_nul : isHexDigit 0#8 = false := by decide

theorem isHexDigit_eq_bitLevel (b : BitVec 8) :
    isHexDigit b = (BitVec.ult (b - 0x30#8) 10#8 || BitVec.ult ((b ||| 0x20#8) - 0x61#8) 6#8) := by
  revert b; decide +kernel

theorem toLower_eq_x_iff (b : BitVec 8) :
    ((b ||| 0x20#8) == 0x78#8) = (b == 0x58#8 || b == 0x78#8) := by
  revert b; decide +kernel

/-- Unsigned `base32.toNat > 36 || base32.toNat == 1` matches signed `c_int` check
    `base < 0 || base == 1 || base > 36`. -/
theorem invalidBase_iff_signed (base32 : BitVec 32) :
    (base32.toNat > 36 || base32.toNat == 1) =
      (decide (base32.toInt < 0) || base32 == 1#32 || decide (base32.toInt > 36)) := by
  have hlt := base32.isLt
  have hint : base32.toInt =
      if base32.toNat < 2 ^ 31 then (base32.toNat : Int)
      else (base32.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [hint]; apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  split <;> omega

/-! ## 4. Step Equations & Consumption Bounds -/

private theorem getD_eq_of_ge {bs : List (BitVec 8)} {pos : Nat} (h : bs.length ≤ pos) :
    bs.getD pos 0#8 = 0#8 := by simp [List.getD, Nat.not_lt.mpr h]

private theorem lt_length_of_getD_ne_nul {bs : List (BitVec 8)} {i : Nat}
    (h : bs.getD i 0#8 ≠ 0#8) : i < bs.length :=
  match Nat.lt_or_ge i bs.length with
  | Or.inl hlt => hlt
  | Or.inr hge => False.elim (h (getD_eq_of_ge hge))

private theorem lt_length_of_charToDigit?_some {bs : List (BitVec 8)} {pos base d : Nat}
    (h : charToDigit? (bs.getD pos 0#8) base = some d) : pos < bs.length :=
  lt_length_of_getD_ne_nul fun h0 => by rw [h0, charToDigit?_nul] at h; cases h

private theorem sub_eq_succ {n k : Nat} (h : k < n) : n - k = (n - (k + 1)) + 1 := by omega

theorem skipSpaces_ge_length {bs : List (BitVec 8)} {pos : Nat} (h : bs.length ≤ pos) :
    skipSpaces bs pos = pos := by simp [skipSpaces, Nat.sub_eq_zero_of_le h, skipSpacesFuel]

theorem skipSpaces_step_space {bs : List (BitVec 8)} {pos : Nat}
    (hs : isAsciiSpace (bs.getD pos 0#8) = true) :
    skipSpaces bs pos = skipSpaces bs (pos + 1) := by
  have hlt : pos < bs.length :=
    lt_length_of_getD_ne_nul fun h0 => by rw [h0, isAsciiSpace_nul] at hs; exact Bool.false_ne_true hs
  simp only [skipSpaces, sub_eq_succ hlt, skipSpacesFuel, hs, ↓reduceIte]

theorem skipSpaces_step_stop {bs : List (BitVec 8)} {pos : Nat}
    (hs : isAsciiSpace (bs.getD pos 0#8) = false) : skipSpaces bs pos = pos := by
  unfold skipSpaces; generalize bs.length - pos = fuel
  cases fuel with | zero => rfl | succ f => rw [skipSpacesFuel, hs]; rfl

private theorem skipSpacesFuel_bounds (bs : List (BitVec 8)) :
    ∀ (fuel pos : Nat), pos ≤ skipSpacesFuel bs pos fuel ∧ skipSpacesFuel bs pos fuel ≤ pos + fuel
  | 0, pos => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | fuel + 1, pos => by
    unfold skipSpacesFuel; split
    · have ih := skipSpacesFuel_bounds bs fuel (pos + 1); omega
    · omega

theorem le_skipSpaces (bs : List (BitVec 8)) (pos : Nat) : pos ≤ skipSpaces bs pos :=
  (skipSpacesFuel_bounds bs (bs.length - pos) pos).1

theorem skipSpaces_le_length {bs : List (BitVec 8)} {pos : Nat} (h : pos ≤ bs.length) :
    skipSpaces bs pos ≤ bs.length := by
  unfold skipSpaces; have hb := (skipSpacesFuel_bounds bs (bs.length - pos) pos).2; omega

theorem skipSpaces_not_space (bs : List (BitVec 8)) (pos : Nat) :
    isAsciiSpace (bs.getD (skipSpaces bs pos) 0#8) = false := by
  have go : ∀ (fuel p : Nat), bs.length ≤ p + fuel →
      isAsciiSpace (bs.getD (skipSpacesFuel bs p fuel) 0#8) = false := by
    intro fuel; induction fuel with
    | zero => intro p hp; rw [skipSpacesFuel, getD_eq_of_ge (by omega)]; exact isAsciiSpace_nul
    | succ f ih =>
      intro p hp; unfold skipSpacesFuel; split
      · exact ih (p + 1) (by omega)
      · rename_i hns; exact Bool.eq_false_iff.mpr hns
  exact go (bs.length - pos) pos (by omega)

private theorem zigParseDigitsLoop_stop {bs : List (BitVec 8)} {base pos : Nat} {ovfVal acc : BitVec 64}
    {step : BitVec 64 → Nat → Option (BitVec 64)}
    (h : charToDigit? (bs.getD pos 0#8) base = none) :
    zigParseDigitsLoop bs base ovfVal step pos acc (bs.length - pos) = (false, acc, pos) := by
  generalize bs.length - pos = fuel
  cases fuel with | zero => rfl | succ f => rw [zigParseDigitsLoop]; dsimp only; rw [h]; rfl

private theorem zigParseDigitsLoop_ovf {bs : List (BitVec 8)} {base pos d : Nat} {ovfVal acc : BitVec 64}
    {step : BitVec 64 → Nat → Option (BitVec 64)}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d) (hstep : step acc d = none) :
    zigParseDigitsLoop bs base ovfVal step pos acc (bs.length - pos) = (true, ovfVal, pos + 1) := by
  simp only [sub_eq_succ (lt_length_of_charToDigit?_some hd), zigParseDigitsLoop, hd,
    Option.isSome_some, ↓reduceDIte, Option.get_some, hstep, Option.isSome_none, Bool.false_eq_true]

private theorem zigParseDigitsLoop_step {bs : List (BitVec 8)} {base pos d : Nat}
    {ovfVal acc next : BitVec 64} {step : BitVec 64 → Nat → Option (BitVec 64)}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d) (hstep : step acc d = some next) :
    zigParseDigitsLoop bs base ovfVal step pos acc (bs.length - pos) =
      zigParseDigitsLoop bs base ovfVal step (pos + 1) next (bs.length - (pos + 1)) := by
  simp only [sub_eq_succ (lt_length_of_charToDigit?_some hd), zigParseDigitsLoop, hd,
    Option.isSome_some, ↓reduceDIte, Option.get_some, hstep]

private theorem zigParseDigitsLoop_bounds (bs : List (BitVec 8)) (base : Nat) (ovfVal : BitVec 64)
    (step : BitVec 64 → Nat → Option (BitVec 64)) :
    ∀ (fuel pos : Nat) (acc : BitVec 64),
      pos ≤ (zigParseDigitsLoop bs base ovfVal step pos acc fuel).2.2 ∧
        (zigParseDigitsLoop bs base ovfVal step pos acc fuel).2.2 ≤ pos + fuel
  | 0, pos, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | fuel + 1, pos, acc => by
    unfold zigParseDigitsLoop; dsimp only; split
    · rename_i hd
      split
      · rename_i hn
        have ih := zigParseDigitsLoop_bounds bs base ovfVal step fuel (pos + 1)
          ((step acc ((charToDigit? (bs.getD pos 0#8) base).get hd)).get hn)
        omega
      · dsimp only; omega
    · dsimp only; omega

theorem zigParseDigitsPosI64_stop {bs : List (BitVec 8)} {pos base : Nat} {acc : BitVec 64}
    (h : charToDigit? (bs.getD pos 0#8) base = none) :
    zigParseDigitsPosI64 bs pos base acc = (false, acc, pos) := zigParseDigitsLoop_stop h

theorem zigParseDigitsPosI64_mul_ovf {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d)
    (hovf : i64Fits (acc.toInt * (base : Int)) = false) :
    zigParseDigitsPosI64 bs pos base acc = (true, int64Max, pos + 1) :=
  zigParseDigitsLoop_ovf hd (by simp [stepPosI64, hovf])

theorem zigParseDigitsPosI64_add_ovf {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d)
    (hmul : i64Fits (acc.toInt * (base : Int)) = true)
    (hovf : i64Fits ((acc * BitVec.ofNat 64 base).toInt + (d : Int)) = false) :
    zigParseDigitsPosI64 bs pos base acc = (true, int64Max, pos + 1) :=
  zigParseDigitsLoop_ovf hd (by
    simp only [stepPosI64, hmul, hovf, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte])

theorem zigParseDigitsPosI64_step {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d)
    (hmul : i64Fits (acc.toInt * (base : Int)) = true)
    (hadd : i64Fits ((acc * BitVec.ofNat 64 base).toInt + (d : Int)) = true) :
    zigParseDigitsPosI64 bs pos base acc =
      zigParseDigitsPosI64 bs (pos + 1) base (acc * BitVec.ofNat 64 base + BitVec.ofNat 64 d) :=
  zigParseDigitsLoop_step hd (by
    simp only [stepPosI64, hmul, hadd, Bool.not_true, Bool.false_eq_true, ↓reduceIte])

theorem zigParseDigitsNegI64_stop {bs : List (BitVec 8)} {pos base : Nat} {acc : BitVec 64}
    (h : charToDigit? (bs.getD pos 0#8) base = none) :
    zigParseDigitsNegI64 bs pos base acc = (false, acc, pos) := zigParseDigitsLoop_stop h

theorem zigParseDigitsNegI64_mul_ovf {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d)
    (hovf : i64Fits (acc.toInt * (base : Int)) = false) :
    zigParseDigitsNegI64 bs pos base acc = (true, int64Min, pos + 1) :=
  zigParseDigitsLoop_ovf hd (by simp only [stepNegI64, hovf, Bool.not_false, ↓reduceIte])

theorem zigParseDigitsNegI64_sub_ovf {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d)
    (hmul : i64Fits (acc.toInt * (base : Int)) = true)
    (hovf : i64Fits ((acc * BitVec.ofNat 64 base).toInt - (d : Int)) = false) :
    zigParseDigitsNegI64 bs pos base acc = (true, int64Min, pos + 1) :=
  zigParseDigitsLoop_ovf hd (by
    simp only [stepNegI64, hmul, hovf, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte])

theorem zigParseDigitsNegI64_step {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d)
    (hmul : i64Fits (acc.toInt * (base : Int)) = true)
    (hsub : i64Fits ((acc * BitVec.ofNat 64 base).toInt - (d : Int)) = true) :
    zigParseDigitsNegI64 bs pos base acc =
      zigParseDigitsNegI64 bs (pos + 1) base (acc * BitVec.ofNat 64 base - BitVec.ofNat 64 d) :=
  zigParseDigitsLoop_step hd (by
    simp only [stepNegI64, hmul, hsub, Bool.not_true, Bool.false_eq_true, ↓reduceIte])

theorem zigParseDigitsU64_stop {bs : List (BitVec 8)} {pos base : Nat} {acc : BitVec 64}
    (h : charToDigit? (bs.getD pos 0#8) base = none) :
    zigParseDigitsU64 bs pos base acc = (false, acc, pos) := zigParseDigitsLoop_stop h

theorem zigParseDigitsU64_mul_ovf {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d) (hovf : acc.toNat * base ≥ 2 ^ 64) :
    zigParseDigitsU64 bs pos base acc = (true, uint64Max, pos + 1) :=
  zigParseDigitsLoop_ovf hd (by simp only [stepU64, hovf, ↓reduceIte])

theorem zigParseDigitsU64_add_ovf {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d)
    (hmul : acc.toNat * base < 2 ^ 64) (hovf : (acc * BitVec.ofNat 64 base).toNat + d ≥ 2 ^ 64) :
    zigParseDigitsU64 bs pos base acc = (true, uint64Max, pos + 1) :=
  zigParseDigitsLoop_ovf hd (by simp only [stepU64, Nat.not_le.mpr hmul, hovf, ↓reduceIte])

theorem zigParseDigitsU64_step {bs : List (BitVec 8)} {pos base d : Nat} {acc : BitVec 64}
    (hd : charToDigit? (bs.getD pos 0#8) base = some d)
    (hmul : acc.toNat * base < 2 ^ 64) (hadd : (acc * BitVec.ofNat 64 base).toNat + d < 2 ^ 64) :
    zigParseDigitsU64 bs pos base acc =
      zigParseDigitsU64 bs (pos + 1) base (acc * BitVec.ofNat 64 base + BitVec.ofNat 64 d) :=
  zigParseDigitsLoop_step hd (by
    simp only [stepU64, Nat.not_le.mpr hmul, Nat.not_le.mpr hadd, ↓reduceIte])

theorem zigParseDigitsPosI64_endPos_bounds {bs : List (BitVec 8)} {pos base : Nat}
    {acc : BitVec 64} (hpos : pos ≤ bs.length) :
    pos ≤ (zigParseDigitsPosI64 bs pos base acc).2.2 ∧
      (zigParseDigitsPosI64 bs pos base acc).2.2 ≤ bs.length := by
  unfold zigParseDigitsPosI64
  have hb := zigParseDigitsLoop_bounds bs base int64Max (stepPosI64 base) (bs.length - pos) pos acc
  omega

theorem zigParseDigitsNegI64_endPos_bounds {bs : List (BitVec 8)} {pos base : Nat}
    {acc : BitVec 64} (hpos : pos ≤ bs.length) :
    pos ≤ (zigParseDigitsNegI64 bs pos base acc).2.2 ∧
      (zigParseDigitsNegI64 bs pos base acc).2.2 ≤ bs.length := by
  unfold zigParseDigitsNegI64
  have hb := zigParseDigitsLoop_bounds bs base int64Min (stepNegI64 base) (bs.length - pos) pos acc
  omega

theorem zigParseDigitsU64_endPos_bounds {bs : List (BitVec 8)} {pos base : Nat}
    {acc : BitVec 64} (hpos : pos ≤ bs.length) :
    pos ≤ (zigParseDigitsU64 bs pos base acc).2.2 ∧
      (zigParseDigitsU64 bs pos base acc).2.2 ≤ bs.length := by
  unfold zigParseDigitsU64
  have hb := zigParseDigitsLoop_bounds bs base uint64Max (stepU64 base) (bs.length - pos) pos acc
  omega

private theorem parseDigitPrefix_pos_le {bs : List (BitVec 8)} {base32 : BitVec 32}
    {t : Bool × Nat × Nat} (h : parseDigitPrefix bs base32 = some t) : t.2.2 ≤ bs.length := by
  unfold parseDigitPrefix at h; dsimp only at h
  have hpos : (if bs.getD (skipSpaces bs 0) 0#8 == 0x2d#8 ||
      bs.getD (skipSpaces bs 0) 0#8 == 0x2b#8
      then skipSpaces bs 0 + 1 else skipSpaces bs 0) ≤ bs.length := by
    split
    · rename_i hs; exact lt_length_of_getD_ne_nul fun h0 => by rw [h0] at hs; simp at hs
    · exact skipSpaces_le_length (Nat.zero_le _)
  generalize (if bs.getD (skipSpaces bs 0) 0#8 == 0x2d#8 ||
      bs.getD (skipSpaces bs 0) 0#8 == 0x2b#8
      then skipSpaces bs 0 + 1 else skipSpaces bs 0) = pos at h hpos
  split at h
  · split at h
    · rename_i hhex; simp only [Bool.and_eq_true] at hhex
      have hne : bs.getD (pos + 2) 0#8 ≠ 0#8 := fun h0 => by
        rw [h0, isHexDigit_nul] at hhex; exact Bool.false_ne_true hhex.2
      injection h with ht; subst ht; exact Nat.le_of_lt (lt_length_of_getD_ne_nul hne)
    · split at h <;> (injection h with ht; subst ht; exact hpos)
  · generalize (if base32 == 0#32 then 10 else base32.toNat) = rb at h
    split at h
    · cases h
    · injection h with ht; subst ht; exact hpos

theorem strtoimaxPure_consumed_le (bs : List (BitVec 8)) (base32 : BitVec 32) :
    (strtoimaxPure bs base32).consumed ≤ bs.length := by
  unfold strtoimaxPure; split
  · exact Nat.zero_le _
  · dsimp only; split
    · rename_i hp
      have hdp := parseDigitPrefix_pos_le (Option.some_get hp).symm
      split
      · have hb := zigParseDigitsNegI64_endPos_bounds (bs := bs)
          (base := ((parseDigitPrefix bs base32).get hp).2.1) (acc := 0#64) hdp
        split <;> exact hb.2
      · have hb := zigParseDigitsPosI64_endPos_bounds (bs := bs)
          (base := ((parseDigitPrefix bs base32).get hp).2.1) (acc := 0#64) hdp
        split <;> exact hb.2
    · exact Nat.zero_le _

theorem strtoulPure_consumed_le (bs : List (BitVec 8)) (base32 : BitVec 32) :
    (strtoulPure bs base32).consumed ≤ bs.length := by
  unfold strtoulPure; split
  · exact Nat.zero_le _
  · dsimp only; split
    · rename_i hp
      have hdp := parseDigitPrefix_pos_le (Option.some_get hp).symm
      have hb := zigParseDigitsU64_endPos_bounds (bs := bs)
        (base := ((parseDigitPrefix bs base32).get hp).2.1) (acc := 0#64) hdp
      split <;> exact hb.2
    · exact Nat.zero_le _

/-! ## 5. AArch64 Bitvector Overflow Equivalences (`UMULH`, `SMULH`, `ADDS`, `SUBS`) -/

/-- Unsigned 64×64 high-word product (`UMULH`) equals `(a.toNat * b.toNat) / 2^64`. -/
theorem umulh64_toNat (a b : BitVec 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by simpa using Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by simpa using hprod)
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide : 2 ^ 64 < 2 ^ 128)),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2 ^ 64 < 2 ^ 128)),
    Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]

theorem nat_div_2_64_ne_zero_iff (n : Nat) : n / 2 ^ 64 ≠ 0 ↔ n ≥ 2 ^ 64 := by omega

/-- AArch64 `UMULH != 0` iff unsigned 64-bit multiplication overflows `2^64`. -/
theorem umulh64_ne_zero_iff (a b : BitVec 64) :
    ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64 ≠ 0#64 ↔
      a.toNat * b.toNat ≥ 2 ^ 64 := by
  rw [ne_eq, ← BitVec.toNat_inj, umulh64_toNat, BitVec.toNat_ofNat]; simp only [Nat.zero_mod]; omega

/-- Unsigned 64-bit addition wrap check (`a + b < a`) iff `a.toNat + b.toNat ≥ 2^64`. -/
theorem uadd64_wrap_iff (a b : BitVec 64) :
    (a + b).toNat < a.toNat ↔ a.toNat + b.toNat ≥ 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt; rw [BitVec.toNat_add]; omega

/-- AArch64 `ADDS` carry flag (`C`) iff unsigned 64-bit addition overflows `2^64`. -/
theorem adds64_carry_iff (a b : BitVec 64) :
    (AsmCore.AddWithCarry64 a b false).2.c = true ↔ a.toNat + b.toNat ≥ 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  simp only [AsmCore.AddWithCarry64, Bool.false_eq_true, ↓reduceIte, BitVec.msb_eq_decide,
    decide_eq_true_eq, BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 65)]; omega

private theorem toInt_eq_ite_64 (x : BitVec 64) :
    x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
  have hx := x.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem toInt_eq_ite_128 (x : BitVec 128) :
    x.toInt = if x.toNat < 2 ^ 127 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 128 := by
  have hx := x.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem int_mul_bounds {x y m : Int} (hm : 0 ≤ m)
    (hx1 : -m ≤ x) (hx2 : x ≤ m) (hy1 : -m ≤ y) (hy2 : y ≤ m) :
    -(m * m) ≤ x * y ∧ x * y ≤ m * m := by
  have hnn : ∀ {u v : Int}, 0 ≤ u → u ≤ m → 0 ≤ v → v ≤ m → u * v ≤ m * m := fun hu1 hu2 hv1 hv2 =>
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hu2 hv1) (Int.mul_le_mul_of_nonneg_left hv2 hm)
  rcases Int.le_total 0 x with hx | hx <;> rcases Int.le_total 0 y with hy | hy
  · have := Int.mul_nonneg hx hy; have := hnn hx hx2 hy hy2; omega
  · have h1 := hnn hx hx2 (by omega : 0 ≤ -y) (by omega)
    have h2 := Int.mul_nonneg hx (by omega : 0 ≤ -y); rw [Int.mul_neg] at h1 h2; omega
  · have h1 := hnn (by omega : 0 ≤ -x) (by omega) hy hy2
    have h2 := Int.mul_nonneg (by omega : 0 ≤ -x) hy; rw [Int.neg_mul] at h1 h2; omega
  · have h1 := hnn (by omega : 0 ≤ -x) (by omega) (by omega : 0 ≤ -y) (by omega)
    have h2 := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -y)
    rw [Int.neg_mul_neg] at h1 h2; omega

private theorem smul128_toInt (a b : BitVec 64) :
    (a.signExtend 128 * b.signExtend 128).toInt = a.toInt * b.toInt := by
  have ha1 := BitVec.le_toInt (x := a); have ha2 := BitVec.toInt_lt (x := a)
  have hb1 := BitVec.le_toInt (x := b); have hb2 := BitVec.toInt_lt (x := b)
  rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 128),
    BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 128)]
  have hbnd := int_mul_bounds (x := a.toInt) (y := b.toInt) (m := (2 ^ 63 : Int)) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem smul128_truncate_64 (a b : BitVec 64) :
    (a.signExtend 128 * b.signExtend 128).truncate 64 = a * b := by
  have hse (x : BitVec 64) : (x.signExtend 128).setWidth 64 = x := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have h1 : (x.signExtend 128).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 128)
    have h2 := toInt_eq_ite_128 (x.signExtend 128); have h3 := toInt_eq_ite_64 x; have hx := x.isLt
    split at h2 <;> split at h3 <;> omega
  rw [BitVec.truncate, BitVec.setWidth_mul _ _ (by decide : 64 ≤ 128), hse, hse]

private theorem sshiftRight_63_toInt (x : BitVec 64) :
    (x.sshiftRight 63).toInt = if x.toNat < 2 ^ 63 then 0 else -1 := by
  have hx := x.isLt
  rw [BitVec.toInt_sshiftRight, toInt_eq_ite_64]; split
  · rename_i hlt; change Int.ofNat (x.toNat >>> 63) = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
  · rename_i hge
    have heq : (x.toNat : Int) - 2 ^ 64 = Int.negSucc (2 ^ 64 - 1 - x.toNat) := by omega
    rw [heq]; change Int.negSucc ((2 ^ 64 - 1 - x.toNat) >>> 63) = -1
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl

/-- AArch64 `SMULH != (a * b) >>>a 63` iff signed 64-bit multiplication overflows `[-2^63, 2^63 - 1]`. -/
theorem smulh64_ne_sar63_iff (a b : BitVec 64) :
    ((a.signExtend 128 * b.signExtend 128) >>> 64).truncate 64 ≠ (a * b).sshiftRight 63 ↔
      i64Fits (a.toInt * b.toInt) = false := by
  let p := a.signExtend 128 * b.signExtend 128
  let hi := (p >>> 64).truncate 64; let lo := p.truncate 64
  have hlo_eq : lo = a * b := smul128_truncate_64 a b
  have hp_int : p.toInt = a.toInt * b.toInt := smul128_toInt a b
  have hp_lt : p.toNat < 2 ^ 64 * 2 ^ 64 := by simpa using p.isLt
  have hhi_nat : hi.toNat = p.toNat / 2 ^ 64 := by
    simp only [hi, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp_lt)
  have hlo_nat : lo.toNat = p.toNat % 2 ^ 64 := by simp only [lo, BitVec.truncate, BitVec.toNat_setWidth]
  have hp_decomp : p.toInt = hi.toInt * 2 ^ 64 + (lo.toNat : Int) := by
    rw [toInt_eq_ite_128, toInt_eq_ite_64, hhi_nat, hlo_nat]
    have := (Nat.div_add_mod' p.toNat (2 ^ 64)).symm
    split <;> split <;> omega
  change hi ≠ (a * b).sshiftRight 63 ↔ i64Fits (a.toInt * b.toInt) = false
  rw [← hlo_eq, ← hp_int, hp_decomp, ne_eq, ← BitVec.toInt_inj, sshiftRight_63_toInt]
  have hlo_lt := lo.isLt; simp only [i64Fits, decide_eq_false_iff_not]; split <;> omega

/-- `(a * b).toInt ≠ a.toInt * b.toInt` iff signed 64-bit multiplication overflows. -/
theorem smul64_toInt_ne_iff (a b : BitVec 64) :
    (a * b).toInt ≠ a.toInt * b.toInt ↔ i64Fits (a.toInt * b.toInt) = false := by
  have h1 := BitVec.le_toInt (x := a * b); have h2 := BitVec.toInt_lt (x := a * b)
  simp only [i64Fits, decide_eq_false_iff_not]
  constructor
  · intro hne hfits; exact hne (by rw [BitVec.toInt_mul]; exact Int.bmod_eq_of_le (by omega) (by omega))
  · intro hnot heq; omega

/-- AArch64 `SMULH != (a * b) >>>a 63` iff `(a * b).toInt ≠ a.toInt * b.toInt`. -/
theorem smulh64_ne_sar63_iff_toInt_ne (a b : BitVec 64) :
    ((a.signExtend 128 * b.signExtend 128) >>> 64).truncate 64 ≠ (a * b).sshiftRight 63 ↔
      (a * b).toInt ≠ a.toInt * b.toInt :=
  (smulh64_ne_sar63_iff a b).trans (smul64_toInt_ne_iff a b).symm

/-- When `i64Fits (a.toInt * base)` holds with `base < 2^63`, `(a * ofNat 64 base).toInt` is exact. -/
theorem mul_toInt_of_i64Fits {a : BitVec 64} {base : Nat} (hbase : base < 2 ^ 63)
    (hfits : i64Fits (a.toInt * (base : Int)) = true) :
    (a * BitVec.ofNat 64 base).toInt = a.toInt * (base : Int) := by
  have hbase_int : (BitVec.ofNat 64 base).toInt = (base : Int) := by
    rw [toInt_eq_ite_64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [hbase]
  rw [← hbase_int, BitVec.toInt_mul]
  rw [i64Fits, decide_eq_true_eq] at hfits
  rw [hbase_int]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Pure bit-level signed addition overflow predicate matches `!i64Fits (a.toInt + b.toInt)`. -/
theorem sadd64_ovf_iff (a b : BitVec 64) :
    (a.msb == b.msb && (a + b).msb != a.msb) = !i64Fits (a.toInt + b.toInt) := by
  have ha := a.isLt; have hb := b.isLt; apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
    BitVec.msb_eq_decide, i64Fits, decide_eq_false_iff_not, BitVec.toNat_add, toInt_eq_ite_64]
  split <;> split <;> simp <;> omega

/-- AArch64 `ADDS` signed overflow flag (`V`) matches `!i64Fits (a.toInt + b.toInt)`. -/
theorem adds64_ovf_iff (a b : BitVec 64) :
    (AsmCore.AddWithCarry64 a b false).2.v = !i64Fits (a.toInt + b.toInt) := by
  have ha := a.isLt; have hb := b.isLt
  have hssum : (b.signExtend 65 + a.signExtend 65).toInt = a.toInt + b.toInt := by
    rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65),
      BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65)]
    have := BitVec.le_toInt (x := a); have := BitVec.toInt_lt (x := a)
    have := BitVec.le_toInt (x := b); have := BitVec.toInt_lt (x := b)
    rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have hres : ((b.zeroExtend 65 + a.zeroExtend 65).truncate 64).toNat = (a.toNat + b.toNat) % 2 ^ 64 := by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 65), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 65)]
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [AsmCore.AddWithCarry64, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add,
    bne_iff_ne, Bool.not_eq_true', i64Fits, decide_eq_false_iff_not]
  rw [BitVec.msb_eq_toInt, hssum, BitVec.msb_eq_decide, hres, toInt_eq_ite_64 a, toInt_eq_ite_64 b]
  split <;> split <;> simp <;> omega

/-- Pure bit-level signed subtraction overflow predicate matches `!i64Fits (a.toInt - b.toInt)`. -/
theorem ssub64_ovf_iff (a b : BitVec 64) :
    (a.msb != b.msb && (a - b).msb != a.msb) = !i64Fits (a.toInt - b.toInt) := by
  have ha := a.isLt; have hb := b.isLt; apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    BitVec.msb_eq_decide, i64Fits, decide_eq_false_iff_not, BitVec.toNat_sub, toInt_eq_ite_64]
  split <;> split <;> simp <;> omega

/-- AArch64 `SUBS` signed overflow flag (`V`) matches `!i64Fits (a.toInt - b.toInt)`. -/
theorem subs64_ovf_iff (a b : BitVec 64) :
    (AsmCore.AddWithCarry64 a (~~~b) true).2.v = !i64Fits (a.toInt - b.toInt) := by
  have ha := a.isLt; have hb := b.isLt
  have hnot : (~~~b).toInt = -b.toInt - 1 := by
    rw [toInt_eq_ite_64 (~~~b), toInt_eq_ite_64 b, BitVec.toNat_not]; split <;> split <;> omega
  have hssum : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).toInt = a.toInt - b.toInt := by
    have := BitVec.le_toInt (x := a); have := BitVec.toInt_lt (x := a)
    have := BitVec.le_toInt (x := b); have := BitVec.toInt_lt (x := b)
    have hinner : ((~~~b).signExtend 65 + a.signExtend 65).toInt = a.toInt - b.toInt - 1 := by
      rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65),
        BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65), hnot]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
    rw [BitVec.toInt_add, hinner, (by decide : (1#65).toInt = 1)]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]; omega
  have hres : ((1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64).toNat =
      (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_not]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - b.toNat < 2 ^ 65)]; omega
  apply Bool.eq_iff_iff.mpr
  simp only [AsmCore.AddWithCarry64, ↓reduceIte, bne_iff_ne, Bool.not_eq_true',
    i64Fits, decide_eq_false_iff_not]
  rw [BitVec.msb_eq_toInt, hssum, BitVec.msb_eq_decide, hres, toInt_eq_ite_64 a, toInt_eq_ite_64 b]
  split <;> split <;> simp <;> omega

end

/-! ## 6. Concrete Edge-Case Sanity Checks -/

private def asciiBytes (s : String) : List (BitVec 8) :=
  s.toList.map fun c => BitVec.ofNat 8 c.toNat

example : strtoimaxPure (asciiBytes "  -42") 10#32 = ⟨BitVec.ofInt 64 (-42), 5, none⟩ := by decide
example : strtoimaxPure (asciiBytes "\t\n\x0b\x0c\r +42") 10#32 = ⟨42#64, 9, none⟩ := by decide
example : strtoimaxPure (asciiBytes "-9223372036854775808") 10#32 = ⟨int64Min, 20, none⟩ := by decide
example : strtoimaxPure (asciiBytes "-9223372036854775809") 10#32 =
    ⟨int64Min, 20, some errnoErange⟩ := by decide
-- Zig 0.17.1 stops immediately after the first overflowing digit (does NOT drain trailing digits).
example : strtoimaxPure (asciiBytes "-922337203685477580999") 10#32 =
    ⟨int64Min, 20, some errnoErange⟩ := by decide
example : strtoimaxPure (asciiBytes "9223372036854775807") 10#32 = ⟨int64Max, 19, none⟩ := by decide
example : strtoimaxPure (asciiBytes "9223372036854775808") 10#32 =
    ⟨int64Max, 19, some errnoErange⟩ := by decide
example : strtoimaxPure (asciiBytes "0x1f") 0#32 = ⟨0x1f#64, 4, none⟩ := by decide
example : strtoimaxPure (asciiBytes "0X1F") 16#32 = ⟨0x1f#64, 4, none⟩ := by decide
example : strtoimaxPure (asciiBytes "0x") 0#32 = ⟨0#64, 1, none⟩ := by decide
example : strtoimaxPure (asciiBytes "0x") 16#32 = ⟨0#64, 1, none⟩ := by decide
example : strtoimaxPure (asciiBytes "0xg") 16#32 = ⟨0#64, 1, none⟩ := by decide
example : strtoimaxPure (asciiBytes "077") 0#32 = ⟨63#64, 3, none⟩ := by decide
example : strtoimaxPure (asciiBytes "") 10#32 = ⟨0#64, 0, none⟩ := by decide
example : strtoimaxPure (asciiBytes "  +xyz") 10#32 = ⟨0#64, 0, none⟩ := by decide
example : strtoimaxPure (asciiBytes "42") 1#32 = ⟨0#64, 0, some errnoEinval⟩ := by decide
example : strtoimaxPure (asciiBytes "42") 37#32 = ⟨0#64, 0, some errnoEinval⟩ := by decide
example : strtoimaxPure (asciiBytes "42") 0xffffffff#32 = ⟨0#64, 0, some errnoEinval⟩ := by decide
example : strtoulPure (asciiBytes "  -1") 10#32 = ⟨uint64Max, 4, none⟩ := by decide
example : strtoulPure (asciiBytes "18446744073709551615") 10#32 = ⟨uint64Max, 20, none⟩ := by decide
example : strtoulPure (asciiBytes "18446744073709551616") 10#32 =
    ⟨uint64Max, 20, some errnoErange⟩ := by decide
example : strtoulPure (asciiBytes "-18446744073709551616") 10#32 =
    ⟨uint64Max, 21, some errnoErange⟩ := by decide
example : strtoulPure (asciiBytes "0x1f") 0#32 = ⟨0x1f#64, 4, none⟩ := by decide
example : strtoulPure (asciiBytes "0x") 0#32 = ⟨0#64, 1, none⟩ := by decide

end VerifiedLibraries.Musl.Intscan
