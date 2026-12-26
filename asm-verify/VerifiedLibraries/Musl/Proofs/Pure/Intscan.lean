/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure Model for Musl `__intscan` (`VerifiedLibraries.Musl.Proofs.Pure.Intscan`)

ISA-free, kernel-reducible pure specification of Zig 0.17.1 / musl 1.2.5
`__intscan(FILE *f, unsigned base, int pok, unsigned long long lim)` (`src/internal/intscan.c`):
- 257-byte digit table (`intscanTableByte`) and 9-byte power-of-2 shift table (`intscanShiftTable`).
- Unified 64-bit unsigned accumulation with overflow draining (`intscanAccum`), `lim`/`ERANGE`
  clamping (`intscanFinish`), and full entry model (`intscanPure`).
- Equivalence of all three musl two-stage (`u32` then `u64`) accumulation fast paths (base 10,
  power-of-2 shift, general base) with `intscanAccum`.
- Buffer consumption bounds and kernel-checked `decide` sanity tests.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

public section

/-! ## 1. Result Type, Character Predicates, & Lookup Tables -/

/-- Pure result of `__intscan(f, base, pok, lim)` over unread buffer `bs`. -/
structure IntscanResult where
  retVal        : BitVec 64
  consumed      : Nat
  errnoOpt      : Option (BitVec 32)
  didResetShlim : Bool
  deriving DecidableEq, Repr

/-- POSIX C-locale ASCII whitespace predicate matching musl `isspace(c)` (`' '` or `'\t'..'\r'`). -/
@[expose] def intscanIsSpace (b : BitVec 8) : Bool :=
  (b == 0x20#8) || decide ((b - 0x09#8).toNat ≤ 4)

/-- Base-36 digit value matching musl's `table[c + 1]`:
    `'0'..'9' ↦ 0..9`, `'A'..'Z'` / `'a'..'z' ↦ 10..35`, all other bytes `↦ 255`. -/
@[expose] def intscanDigitVal (b : BitVec 8) : Nat :=
  let n := b.toNat
  if 0x30 ≤ n ∧ n ≤ 0x39 then n - 0x30
  else if 0x41 ≤ n ∧ n ≤ 0x5a then n - 0x41 + 10
  else if 0x61 ≤ n ∧ n ≤ 0x7a then n - 0x61 + 10
  else 255

/-- 257-byte digit lookup table (`table[0] = 0xff` for `EOF = -1`, `table[c + 1] = digitVal c`). -/
@[expose] def intscanTableByte (idx : Nat) : BitVec 8 :=
  if idx = 0 ∨ 257 ≤ idx then 0xff#8
  else BitVec.ofNat 8 (intscanDigitVal (BitVec.ofNat 8 (idx - 1)))

/-- Materialized 257-byte `table[]` list. -/
@[expose] def intscanTableBytes : List (BitVec 8) :=
  (List.range 257).map intscanTableByte

/-- 9-byte power-of-2 shift lookup table matching `"\0\1\2\4\7\3\6\5"` (with NUL). -/
@[expose] def intscanShiftTableList : List (BitVec 8) :=
  [0#8, 1#8, 2#8, 4#8, 7#8, 3#8, 6#8, 5#8, 0#8]

/-- Index into the 9-byte power-of-2 shift lookup table. -/
@[expose] def intscanShiftTable (idx : Nat) : BitVec 8 :=
  intscanShiftTableList.getD idx 0#8

/-- Exact `log2(base)` shift amount for power-of-2 bases `{2, 4, 8, 16, 32}`. -/
@[expose] def intscanPow2Shift (base : Nat) : Nat :=
  if base = 2 then 1 else if base = 4 then 2 else if base = 8 then 3
  else if base = 16 then 4 else if base = 32 then 5 else 0

/-! ## 2. Core Pure Model (`intscan.c`) -/

@[expose] def intscanSkipSpacesAux (pos : Nat) : List (BitVec 8) → Nat
  | [] => pos
  | b :: rest => if intscanIsSpace b then intscanSkipSpacesAux (pos + 1) rest else pos

/-- Advance `pos` past leading ASCII whitespace bytes in `bs`. -/
@[expose] def intscanSkipSpaces (bs : List (BitVec 8)) (pos : Nat) : Nat :=
  intscanSkipSpacesAux pos (bs.drop pos)

@[expose] def intscanDrainAux (base pos : Nat) : List (BitVec 8) → Nat
  | [] => pos
  | b :: rest => if intscanDigitVal b < base then intscanDrainAux base (pos + 1) rest else pos

/-- Advance `pos` past all remaining valid digits in `base` (overflow drain loop). -/
@[expose] def intscanDrain (bs : List (BitVec 8)) (pos base : Nat) : Nat :=
  intscanDrainAux base pos (bs.drop pos)

@[expose] def intscanAccumAux (base : Nat) (acc : BitVec 64) (ovf : Bool) (pos : Nat) :
    List (BitVec 8) → BitVec 64 × Bool × Nat
  | [] => (acc, ovf, pos)
  | b :: rest =>
    let d := intscanDigitVal b
    if d < base then
      if !ovf && decide (acc.toNat * base + d < 2 ^ 64) then
        intscanAccumAux base (BitVec.ofNat 64 (acc.toNat * base + d)) false (pos + 1) rest
      else intscanAccumAux base acc true (pos + 1) rest
    else (acc, ovf, pos)

/-- Unified unsigned 64-bit digit accumulation starting at `pos` with overflow flag and
    full digit draining on overflow. Returns `(finalAcc, overflowed64, endPos)`. -/
@[expose] def intscanAccum (bs : List (BitVec 8)) (pos base : Nat)
    (acc : BitVec 64) (ovf : Bool) : BitVec 64 × Bool × Nat :=
  intscanAccumAux base acc ovf pos (bs.drop pos)

/-- Post-loop clamping, sign application, and `ERANGE` (`34`) decision (`intscan.c` L84–99). -/
@[expose] def intscanFinish (neg : Bool) (y : BitVec 64) (ovf : Bool) (lim : BitVec 64) :
    BitVec 64 × Option (BitVec 32) :=
  if ovf then
    if lim.getLsbD 0 then (lim, some 34#32)
    else if neg then (-lim, some 34#32)
    else (lim - 1#64, some 34#32)
  else if lim ≤ y then
    if !lim.getLsbD 0 && !neg then (lim - 1#64, some 34#32)
    else if lim < y then (lim, some 34#32)
    else (if neg then -y else y, none)
  else (if neg then -y else y, none)

@[expose] def intscanRunAccum (bs : List (BitVec 8)) (pos base : Nat)
    (neg : Bool) (lim : BitVec 64) : IntscanResult :=
  let res := intscanAccum bs pos base 0#64 false
  let fin := intscanFinish neg res.1 res.2.1 lim
  { retVal := fin.1, consumed := res.2.2, errnoOpt := fin.2, didResetShlim := false }

@[expose] def intscanBadHexPrefix (cIdx : Nat) (pok : BitVec 32) : IntscanResult :=
  if pok ≠ 0#32 then
    { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
  else { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }

/-- Post-sign prefix (`0`/`0x`), digit accumulation, and epilogue (`intscan.c` L41–99). -/
@[expose] def intscanPureDigits (bs : List (BitVec 8)) (cIdx : Nat) (base : BitVec 32)
    (neg : Bool) (pok : BitVec 32) (lim : BitVec 64) : IntscanResult :=
  if hc0 : cIdx < bs.length then
    if bs[cIdx] = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16) then
      if hc1 : cIdx + 1 < bs.length then
        if (bs[cIdx + 1] ||| 0x20#8) = 0x78#8 then
          if hc2 : cIdx + 2 < bs.length then
            if intscanDigitVal bs[cIdx + 2] < 16 then intscanRunAccum bs (cIdx + 2) 16 neg lim
            else intscanBadHexPrefix cIdx pok
          else intscanBadHexPrefix cIdx pok
        else intscanRunAccum bs (cIdx + 1) (if base.toNat = 0 then 8 else 16) neg lim
      else intscanRunAccum bs (cIdx + 1) (if base.toNat = 0 then 8 else 16) neg lim
    else
      let effBase := if base.toNat = 0 then 10 else base.toNat
      if intscanDigitVal bs[cIdx] < effBase then intscanRunAccum bs cIdx effBase neg lim
      else { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
  else { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }

/-- Complete pure specification of musl 1.2.5 `__intscan(f, base, pok, lim)`. -/
@[expose] def intscanPure (bs : List (BitVec 8)) (base : BitVec 32) (pok : BitVec 32)
    (lim : BitVec 64) : IntscanResult :=
  if base.toNat > 36 ∨ base.toNat = 1 then
    { retVal := 0#64, consumed := 0, errnoOpt := some 22#32, didResetShlim := false }
  else
    let sp := intscanSkipSpaces bs 0
    if hsp : sp < bs.length then
      let b0 := bs[sp]
      let cIdx := if b0 == 0x2b#8 || b0 == 0x2d#8 then sp + 1 else sp
      intscanPureDigits bs cIdx base (b0 == 0x2d#8) pok lim
    else { retVal := 0#64, consumed := sp, errnoOpt := some 22#32, didResetShlim := true }

/-! ## 3. Character, Table, & Shift-Table Bridge Lemmas -/

theorem intscanIsSpace_zero : intscanIsSpace 0#8 = false := by decide
theorem intscanIsSpace_iff (b : BitVec 8) :
    intscanIsSpace b = true ↔ (b = 0x20#8 ∨ BitVec.zeroExtend 32 b - 0x09#32 ≤ 4#32) := by
  revert b; decide
theorem intscanIsSpace_iff_lt5 (b : BitVec 8) :
    intscanIsSpace b = true ↔ (b = 0x20#8 ∨ BitVec.zeroExtend 32 b - 0x09#32 < 5#32) := by
  revert b; decide
theorem intscanDigitVal_le_255 (b : BitVec 8) : intscanDigitVal b ≤ 255 := by revert b; decide
theorem intscanDigitVal_zero : intscanDigitVal 0#8 = 255 := by decide
theorem intscanDigitVal_lt10_iff (b : BitVec 8) :
    intscanDigitVal b < 10 ↔ BitVec.zeroExtend 32 b - 0x30#32 < 10#32 := by revert b; decide
theorem intscanDigitVal_eq_sub30 (b : BitVec 8) (h : intscanDigitVal b < 10) :
    intscanDigitVal b = (b - 0x30#8).toNat := by revert b h; decide
theorem intscanDigitVal_eq_sub30_u32 (b : BitVec 8) (h : intscanDigitVal b < 10) :
    BitVec.ofNat 32 (intscanDigitVal b) = BitVec.zeroExtend 32 b - 0x30#32 := by revert b h; decide
theorem intscanTableByte_zero : intscanTableByte 0 = 0xff#8 := rfl

theorem intscanTableByte_succ (b : BitVec 8) :
    intscanTableByte (b.toNat + 1) = BitVec.ofNat 8 (intscanDigitVal b) := by
  have hlt := b.isLt; unfold intscanTableByte
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      show b.toNat + 1 - 1 = b.toNat by omega, BitVec.ofNat_toNat]; rfl

theorem intscanTableByte_toNat_succ (b : BitVec 8) :
    (intscanTableByte (b.toNat + 1)).toNat = intscanDigitVal b := by
  rw [intscanTableByte_succ, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := intscanDigitVal_le_255 b; omega)

theorem intscanTableBytes_length : intscanTableBytes.length = 257 := by simp [intscanTableBytes]
theorem intscanTableBytes_getElem (i : Nat) (hi : i < intscanTableBytes.length) :
    intscanTableBytes[i] = intscanTableByte i := by simp [intscanTableBytes]
theorem intscanShiftTableList_length : intscanShiftTableList.length = 9 := rfl

theorem pow2_base_cases (base : BitVec 32)
    (hLo : 2 ≤ base.toNat) (hHi : base.toNat ≤ 36) (hPow : (base - 1#32) &&& base = 0#32) :
    base.toNat = 2 ∨ base.toNat = 4 ∨ base.toNat = 8 ∨ base.toNat = 16 ∨ base.toNat = 32 := by
  have hb : base = BitVec.ofNat 32 base.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [hb] at hPow
  have hcheck : ∀ n : Nat, 2 ≤ n → n ≤ 36 →
      (BitVec.ofNat 32 n - 1#32) &&& BitVec.ofNat 32 n = 0#32 →
      n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 := by
    intro n hn1 hn2 hp
    match n with
    | 2 => exact Or.inl rfl | 4 => exact Or.inr (Or.inl rfl)
    | 8 => exact Or.inr (Or.inr (Or.inl rfl))
    | 16 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 32 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24
    | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 33 | 34 | 35 | 36 => exact absurd hp (by decide)
    | 0 | 1 | _ + 37 => omega
  exact hcheck base.toNat hLo hHi hPow

theorem shiftTable_idx_u32 (base : BitVec 32)
    (hPow : base.toNat = 2 ∨ base.toNat = 4 ∨ base.toNat = 8 ∨ base.toNat = 16 ∨ base.toNat = 32) :
    (((base * 0x17#32) >>> 5) &&& 7#32).toNat = ((0x17 * base.toNat) >>> 5) &&& 7 := by
  have hb : base = BitVec.ofNat 32 base.toNat := BitVec.eq_of_toNat_eq (by simp)
  rcases hPow with h | h | h | h | h <;> (rw [hb, h]; decide)

theorem intscanShiftTable_pow2 (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    intscanShiftTable (((0x17 * base) >>> 5) &&& 7) = BitVec.ofNat 8 (intscanPow2Shift base) := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem intscanShiftTable_pow2_two_pow (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    2 ^ (intscanShiftTable (((0x17 * base) >>> 5) &&& 7)).toNat = base := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pow2_two_pow_shift (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    2 ^ intscanPow2Shift base = base := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## 4. Arithmetic, Overflow, & Epilogue Bridge Lemmas -/

/-- `umulh` + `mul` + `cmp` 64-bit unsigned multiply-add overflow check. -/
theorem mul_add_no_ovf_iff (acc base d : Nat) (hd : d < 2 ^ 64) :
    acc * base + d < 2 ^ 64 ↔
      (acc * base / 2 ^ 64 = 0 ∧ (acc * base) % 2 ^ 64 ≤ (2 ^ 64 - 1) - d) := by
  constructor
  · intro h; have hmul : acc * base < 2 ^ 64 := by omega
    exact ⟨Nat.div_eq_of_lt hmul, by rw [Nat.mod_eq_of_lt hmul]; omega⟩
  · rintro ⟨hdiv, hle⟩
    have := Nat.div_add_mod (acc * base) (2 ^ 64); rw [hdiv, Nat.mul_zero, Nat.zero_add] at this; omega

/-- Division-based 64-bit unsigned multiply-add overflow check (`y <= ULLONG_MAX / base && ...`). -/
theorem mul_add_no_ovf_div_iff (acc base d : Nat) (hbase : 0 < base) (hd : d < 2 ^ 64) :
    acc * base + d < 2 ^ 64 ↔ (acc ≤ (2 ^ 64 - 1) / base ∧ acc * base ≤ (2 ^ 64 - 1) - d) :=
  ⟨fun h => ⟨(Nat.le_div_iff_mul_le hbase).mpr (by omega), by omega⟩, fun ⟨_, hle⟩ => by omega⟩

/-- `BitVec 64` form of musl's 64-bit unsigned multiply-add overflow check. -/
theorem mul_add_no_ovf_u64_iff (y : BitVec 64) (base : Nat) (d : BitVec 64)
    (hbase : 0 < base) (hbaseLt : base < 2 ^ 64) :
    y.toNat * base + d.toNat < 2 ^ 64 ↔
      (y ≤ BitVec.ofNat 64 ((2 ^ 64 - 1) / base) ∧ BitVec.ofNat 64 base * y ≤ ~~~d) := by
  have hdivLt : (2 ^ 64 - 1) / base < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [BitVec.le_def, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdivLt, BitVec.toNat_not]
  constructor
  · intro h; refine ⟨(Nat.le_div_iff_mul_le hbase).mpr (by omega), ?_⟩
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)]; omega
  · rintro ⟨hy, hle⟩
    have hmul : y.toNat * base ≤ 2 ^ 64 - 1 := (Nat.le_div_iff_mul_le hbase).mp hy
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)] at hle; omega

/-- Shift-or equals multiply-add when `d < 2^s` and `x * 2^s < 2^w`. -/
theorem shift_or_eq_mul_add {w : Nat} (x d : BitVec w) (s : Nat)
    (hd : d.toNat < 2 ^ s) (hx : x.toNat * 2 ^ s < 2 ^ w) :
    (x <<< s) ||| d = BitVec.ofNat w (x.toNat * 2 ^ s + d.toNat) := by
  have hle : x.toNat * 2 ^ s + d.toNat < 2 ^ w := by
    by_cases hs : s < w
    · have h2w : 2 ^ w = 2 ^ (w - s) * 2 ^ s := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hs)]
      have hxlt : x.toNat < 2 ^ (w - s) := Nat.lt_of_not_le fun hge => by
        have := Nat.mul_le_mul_right (2 ^ s) hge; omega
      have hmul := Nat.mul_le_mul_right (2 ^ s) hxlt; rw [Nat.succ_mul] at hmul; omega
    · have hpowle : 2 ^ w ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hs)
      have hx0 : x.toNat = 0 := Nat.eq_zero_of_le_zero <| Nat.le_of_not_lt fun h1 => by
        have := Nat.mul_le_mul_right (2 ^ s) h1; omega
      rw [hx0, Nat.zero_mul, Nat.zero_add]; exact d.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hx,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.mul_comm x.toNat (2 ^ s),
      Nat.testBit_two_pow_mul_add x.toNat hd i, Nat.testBit_two_pow_mul]
  by_cases hi : i < s
  · simp [hi]; omega
  · have hge : s ≤ i := Nat.le_of_not_lt hi
    have hdi : d.toNat.testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) hge))]; rfl
    simp [hi, hge, hdi]

/-- Power-of-2 shift overflow condition `y * 2^s + d < 2^64` iff `y ≤ (ULLONG_MAX >>> s)`. -/
theorem shift_no_ovf_iff (y : BitVec 64) (s d : Nat) (hs : s ≤ 64) (hd : d < 2 ^ s) :
    y.toNat * 2 ^ s + d < 2 ^ 64 ↔ y ≤ (0xffffffffffffffff#64 >>> s) := by
  have h2_64 : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  have hpow : 0 < 2 ^ s := Nat.two_pow_pos s
  have hpos : 0 < 2 ^ (64 - s) := Nat.two_pow_pos (64 - s)
  have hshr : (0xffffffffffffffff#64 >>> s).toNat = 2 ^ (64 - s) - 1 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 from rfl, h2_64]
    have heq : 2 ^ (64 - s) * 2 ^ s - 1 = (2 ^ (64 - s) - 1) * 2 ^ s + (2 ^ s - 1) := by
      cases hq : 2 ^ (64 - s) with | zero => omega | succ k => simp [Nat.succ_mul]; omega
    rw [heq, Nat.mul_comm (2 ^ (64 - s) - 1), Nat.mul_add_div hpow, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [BitVec.le_def, hshr]
  exact ⟨fun h => Nat.le_of_not_lt fun hgt => by
      have := Nat.mul_le_mul_right (2 ^ s) (show 2 ^ (64 - s) ≤ y.toNat by omega); omega,
    fun hle => by
      have hmul := Nat.mul_le_mul_right (2 ^ s) (show y.toNat + 1 ≤ 2 ^ (64 - s) by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega⟩

/-- Branchless two's-complement negation `(y ^ neg) - neg` (`intscan.c` line 99). -/
theorem neg_xor_sub_eq (neg : Bool) (y : BitVec 64) :
    let mask : BitVec 64 := if neg then 0xffffffffffffffff#64 else 0#64
    (y ^^^ mask) - mask = if neg then -y else y := by
  cases neg with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    rw [show y ^^^ 0xffffffffffffffff#64 = ~~~y by
      rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_neg,
        show (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
    have hlt := y.isLt
    by_cases hy : y.toNat = 0
    · simp [hy]
    · rw [show 2 ^ 64 - (2 ^ 64 - 1) + (2 ^ 64 - 1 - y.toNat) = 2 ^ 64 - y.toNat by omega,
          Nat.mod_eq_of_lt (by omega)]

/-- `intscanFinish` matches executing the C overflow block (L84–86) then `done:` (L90–99). -/
theorem intscanFinish_eq_c_epilogue (neg : Bool) (y : BitVec 64) (ovf : Bool) (lim : BitVec 64) :
    let y1 := if ovf then lim else y
    let neg1 := if ovf && lim.getLsbD 0 then false else neg
    let err1 : Option (BitVec 32) := if ovf then some 34#32 else none
    (if lim ≤ y1 then
      if !lim.getLsbD 0 && !neg1 then (lim - 1#64, some 34#32)
      else if lim < y1 then (lim, some 34#32)
      else (if neg1 then -y1 else y1, err1)
    else (if neg1 then -y1 else y1, err1)) = intscanFinish neg y ovf lim := by
  cases ovf with
  | false => simp [intscanFinish]
  | true =>
    have hle : lim ≤ lim := BitVec.le_def.mpr (Nat.le_refl _)
    have hlt : ¬ lim < lim := by rw [BitVec.lt_def]; omega
    cases hlsb : lim.getLsbD 0 <;> cases neg <;>
      simp only [intscanFinish, hlsb, hle, hlt, Bool.not_false, Bool.not_true,
        Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! ## 5. Step Lemmas & Three Musl Fast-Path Equivalences -/

theorem intscanSkipSpaces_step_space (bs : List (BitVec 8)) (pos : Nat)
    (h : pos < bs.length) (hs : intscanIsSpace bs[pos] = true) :
    intscanSkipSpaces bs pos = intscanSkipSpaces bs (pos + 1) := by
  unfold intscanSkipSpaces; rw [List.drop_eq_getElem_cons h]; simp [intscanSkipSpacesAux, hs]

theorem intscanSkipSpaces_step_stop (bs : List (BitVec 8)) (pos : Nat)
    (h : pos < bs.length) (hs : intscanIsSpace bs[pos] = false) :
    intscanSkipSpaces bs pos = pos := by
  unfold intscanSkipSpaces; rw [List.drop_eq_getElem_cons h]; simp [intscanSkipSpacesAux, hs]

theorem intscanDrain_step_digit (bs : List (BitVec 8)) (pos base : Nat)
    (h : pos < bs.length) (hd : intscanDigitVal bs[pos] < base) :
    intscanDrain bs pos base = intscanDrain bs (pos + 1) base := by
  unfold intscanDrain; rw [List.drop_eq_getElem_cons h]; simp [intscanDrainAux, hd]

theorem intscanDrain_step_stop (bs : List (BitVec 8)) (pos base : Nat)
    (h : pos < bs.length) (hd : ¬ intscanDigitVal bs[pos] < base) :
    intscanDrain bs pos base = pos := by
  unfold intscanDrain; rw [List.drop_eq_getElem_cons h]; simp [intscanDrainAux, hd]

theorem intscanAccum_step_ok (bs : List (BitVec 8)) (pos base : Nat) (acc : BitVec 64)
    (h : pos < bs.length) (hd : intscanDigitVal bs[pos] < base)
    (hno : acc.toNat * base + intscanDigitVal bs[pos] < 2 ^ 64) :
    intscanAccum bs pos base acc false =
      intscanAccum bs (pos + 1) base
        (BitVec.ofNat 64 (acc.toNat * base + intscanDigitVal bs[pos])) false := by
  unfold intscanAccum; rw [List.drop_eq_getElem_cons h]; simp [intscanAccumAux, hd, hno]

theorem intscanAccum_step_ovf (bs : List (BitVec 8)) (pos base : Nat) (acc : BitVec 64)
    (h : pos < bs.length) (hd : intscanDigitVal bs[pos] < base)
    (hovf : ¬ acc.toNat * base + intscanDigitVal bs[pos] < 2 ^ 64) :
    intscanAccum bs pos base acc false = intscanAccum bs (pos + 1) base acc true := by
  unfold intscanAccum; rw [List.drop_eq_getElem_cons h]; simp [intscanAccumAux, hd, hovf]

theorem intscanAccum_step_stop (bs : List (BitVec 8)) (pos base : Nat)
    (acc : BitVec 64) (ovf : Bool) (h : pos < bs.length) (hd : ¬ intscanDigitVal bs[pos] < base) :
    intscanAccum bs pos base acc ovf = (acc, ovf, pos) := by
  unfold intscanAccum; rw [List.drop_eq_getElem_cons h]; simp [intscanAccumAux, hd]

theorem intscanAccum_end (bs : List (BitVec 8)) (pos base : Nat)
    (acc : BitVec 64) (ovf : Bool) (h : ¬ pos < bs.length) :
    intscanAccum bs pos base acc ovf = (acc, ovf, pos) := by
  unfold intscanAccum; rw [List.drop_eq_nil_of_le (by omega)]; rfl

private theorem intscanAccumAux_ovf_true (base : Nat) (acc : BitVec 64) :
    ∀ (l : List (BitVec 8)) (pos : Nat),
      intscanAccumAux base acc true pos l = (acc, true, intscanDrainAux base pos l)
  | [], _ => rfl
  | b :: rest, pos => by
    simp only [intscanAccumAux, intscanDrainAux]
    by_cases hd : intscanDigitVal b < base
    · simp only [hd, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
      exact intscanAccumAux_ovf_true base acc rest (pos + 1)
    · simp [hd]

theorem intscanAccum_ovf_true (bs : List (BitVec 8)) (pos base : Nat) (acc : BitVec 64) :
    intscanAccum bs pos base acc true = (acc, true, intscanDrain bs pos base) :=
  intscanAccumAux_ovf_true base acc (bs.drop pos) pos

private theorem zeroExtend64_toNat (x : BitVec 32) : (BitVec.zeroExtend 64 x).toNat = x.toNat := by
  have := x.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem zeroExtend64_ofNat32 (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

/-! ### Mul-Add Two-Stage Fast Paths (Base 10 & General Base) -/

@[expose] def intscanMulU32Aux (base : Nat) (cap x : BitVec 32) (pos : Nat) :
    List (BitVec 8) → BitVec 32 × Nat × List (BitVec 8)
  | [] => (x, pos, [])
  | b :: rest =>
    let d := intscanDigitVal b
    if d < base ∧ x ≤ cap then
      intscanMulU32Aux base cap (x * BitVec.ofNat 32 base + BitVec.ofNat 32 d) (pos + 1) rest
    else (x, pos, b :: rest)

@[expose] def intscanMulU64Aux (base : Nat) (y : BitVec 64) (pos : Nat) :
    List (BitVec 8) → BitVec 64 × Bool × Nat
  | [] => (y, false, pos)
  | b :: rest =>
    let d := intscanDigitVal b
    if d < base ∧ y ≤ BitVec.ofNat 64 ((2 ^ 64 - 1) / base) ∧
        BitVec.ofNat 64 base * y ≤ ~~~(BitVec.ofNat 64 d) then
      intscanMulU64Aux base (y * BitVec.ofNat 64 base + BitVec.ofNat 64 d) (pos + 1) rest
    else if d < base then (y, true, intscanDrainAux base (pos + 1) rest)
    else (y, false, pos)

@[expose] def intscanAccumMul (bs : List (BitVec 8)) (pos base : Nat) (cap : BitVec 32) :
    BitVec 64 × Bool × Nat :=
  let r1 := intscanMulU32Aux base cap 0#32 pos (bs.drop pos)
  intscanMulU64Aux base (BitVec.zeroExtend 64 r1.1) r1.2.1 r1.2.2

/-- Base-10 two-stage fast path (`intscan.c` L64–69, L82–83). -/
@[expose] def intscanAccumBase10 (bs : List (BitVec 8)) (pos : Nat) : BitVec 64 × Bool × Nat :=
  intscanAccumMul bs pos 10 0x19999998#32

/-- General-base two-stage fast path (`intscan.c` L76–83). -/
@[expose] def intscanAccumGen (bs : List (BitVec 8)) (pos base : Nat) : BitVec 64 × Bool × Nat :=
  intscanAccumMul bs pos base 0x071c71c6#32

theorem intscanMulU32Aux_equiv (base : Nat) (cap : BitVec 32)
    (hHi : base ≤ 36) (hcap : cap.toNat * base + base ≤ 2 ^ 32) :
    ∀ (l : List (BitVec 8)) (x : BitVec 32) (pos : Nat),
      let r := intscanMulU32Aux base cap x pos l
      intscanAccumAux base (BitVec.zeroExtend 64 r.1) false r.2.1 r.2.2 =
        intscanAccumAux base (BitVec.zeroExtend 64 x) false pos l
  | [], _, _ => rfl
  | b :: rest, x, pos => by
    simp only [intscanMulU32Aux]
    split
    · rename_i hcond; rcases hcond with ⟨hd, hx⟩
      have hmulLe := Nat.mul_le_mul_right base (BitVec.le_def.mp hx)
      have h32 : x.toNat * base + intscanDigitVal b < 2 ^ 32 := by omega
      have hzx := zeroExtend64_toNat x
      have h64 : (BitVec.zeroExtend 64 x).toNat * base + intscanDigitVal b < 2 ^ 64 := by
        rw [hzx]; omega
      have hstep32 : x * BitVec.ofNat 32 base + BitVec.ofNat 32 (intscanDigitVal b) =
          BitVec.ofNat 32 (x.toNat * base + intscanDigitVal b) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : x.toNat * base < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal b < 2 ^ 32)]
      rw [intscanMulU32Aux_equiv base cap hHi hcap rest _ (pos + 1), hstep32,
          zeroExtend64_ofNat32 _ h32, ← hzx]
      simp only [intscanAccumAux, hd, h64, ↓reduceIte, Bool.not_false, Bool.true_and, decide_true]
    · rfl

theorem intscanMulU64Aux_equiv (base : Nat) (hLo : 2 ≤ base) (hHi : base ≤ 36) :
    ∀ (l : List (BitVec 8)) (y : BitVec 64) (pos : Nat),
      intscanMulU64Aux base y pos l = intscanAccumAux base y false pos l
  | [], _, _ => rfl
  | b :: rest, y, pos => by
    simp only [intscanMulU64Aux]
    split
    · rename_i hcond; rcases hcond with ⟨hd, hy, hmul⟩
      have hno : y.toNat * base + intscanDigitVal b < 2 ^ 64 := by
        have h := (mul_add_no_ovf_u64_iff y base (BitVec.ofNat 64 (intscanDigitVal b))
          (by omega) (by omega)).mpr ⟨hy, hmul⟩
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      have hnext : y * BitVec.ofNat 64 base + BitVec.ofNat 64 (intscanDigitVal b) =
          BitVec.ofNat 64 (y.toNat * base + intscanDigitVal b) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : y.toNat * base < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : intscanDigitVal b < 2 ^ 64)]
      rw [intscanMulU64Aux_equiv base hLo hHi rest _ (pos + 1), hnext]
      simp [intscanAccumAux, hd, hno]
    · rename_i hnot
      by_cases hd : intscanDigitVal b < base
      · simp only [hd, ↓reduceIte]
        have hovf : ¬ y.toNat * base + intscanDigitVal b < 2 ^ 64 := fun hlt64 => by
          have h := (mul_add_no_ovf_u64_iff y base (BitVec.ofNat 64 (intscanDigitVal b))
            (by omega) (by omega)).mp (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          exact hnot ⟨hd, h.1, h.2⟩
        simp only [intscanAccumAux, hd, hovf, ↓reduceIte, Bool.not_false, Bool.true_and,
          decide_false, Bool.false_eq_true]
        exact (intscanAccumAux_ovf_true base y rest (pos + 1)).symm
      · simp [intscanAccumAux, hd]

theorem intscanAccumMul_eq (bs : List (BitVec 8)) (pos base : Nat) (cap : BitVec 32)
    (hLo : 2 ≤ base) (hHi : base ≤ 36) (hcap : cap.toNat * base + base ≤ 2 ^ 32) :
    intscanAccumMul bs pos base cap = intscanAccum bs pos base 0#64 false := by
  unfold intscanAccumMul intscanAccum
  rw [intscanMulU64Aux_equiv base hLo hHi]
  simpa using intscanMulU32Aux_equiv base cap hHi hcap (bs.drop pos) 0#32 pos

theorem intscanAccumBase10_eq (bs : List (BitVec 8)) (pos : Nat) :
    intscanAccumBase10 bs pos = intscanAccum bs pos 10 0#64 false :=
  intscanAccumMul_eq bs pos 10 0x19999998#32 (by omega) (by omega) (by decide)

theorem intscanAccumGen_eq (bs : List (BitVec 8)) (pos base : Nat)
    (hLo : 2 ≤ base) (hHi : base ≤ 36) :
    intscanAccumGen bs pos base = intscanAccum bs pos base 0#64 false :=
  intscanAccumMul_eq bs pos base 0x071c71c6#32 hLo hHi (by
    rw [show (0x071c71c6#32).toNat = 119304646 from rfl]
    have := Nat.mul_le_mul_left 119304646 hHi; omega)

/-! ### Power-of-2 Shift Two-Stage Fast Path -/

@[expose] def intscanPow2U32Aux (base shift : Nat) (x : BitVec 32) (pos : Nat) :
    List (BitVec 8) → BitVec 32 × Nat × List (BitVec 8)
  | [] => (x, pos, [])
  | b :: rest =>
    let d := intscanDigitVal b
    if d < base ∧ x ≤ 0x07ffffff#32 then
      intscanPow2U32Aux base shift ((x <<< shift) ||| BitVec.ofNat 32 d) (pos + 1) rest
    else (x, pos, b :: rest)

@[expose] def intscanPow2U64Aux (base shift : Nat) (y : BitVec 64) (pos : Nat) :
    List (BitVec 8) → BitVec 64 × Bool × Nat
  | [] => (y, false, pos)
  | b :: rest =>
    let d := intscanDigitVal b
    if d < base ∧ y ≤ (0xffffffffffffffff#64 >>> shift) then
      intscanPow2U64Aux base shift ((y <<< shift) ||| BitVec.ofNat 64 d) (pos + 1) rest
    else if d < base then (y, true, intscanDrainAux base (pos + 1) rest)
    else (y, false, pos)

/-- Combined power-of-2 two-stage fast path + overflow drain (`intscan.c` L70–75, L82–83). -/
@[expose] def intscanAccumPow2 (bs : List (BitVec 8)) (pos base : Nat) : BitVec 64 × Bool × Nat :=
  let shift := (intscanShiftTable (((0x17 * base) >>> 5) &&& 7)).toNat
  let r1 := intscanPow2U32Aux base shift 0#32 pos (bs.drop pos)
  intscanPow2U64Aux base shift (BitVec.zeroExtend 64 r1.1) r1.2.1 r1.2.2

theorem intscanPow2U32Aux_equiv (base shift : Nat) (hs : shift ≤ 5) (hbase : 2 ^ shift = base) :
    ∀ (l : List (BitVec 8)) (x : BitVec 32) (pos : Nat),
      let r := intscanPow2U32Aux base shift x pos l
      intscanAccumAux base (BitVec.zeroExtend 64 r.1) false r.2.1 r.2.2 =
        intscanAccumAux base (BitVec.zeroExtend 64 x) false pos l
  | [], _, _ => rfl
  | b :: rest, x, pos => by
    simp only [intscanPow2U32Aux]
    split
    · rename_i hcond; rcases hcond with ⟨hd, hx⟩
      have hxNat : x.toNat ≤ 0x07ffffff := BitVec.le_def.mp hx
      have hpowLe : 2 ^ shift ≤ 32 := Nat.pow_le_pow_right (by omega) hs
      have hmul32 : x.toNat * 2 ^ shift < 2 ^ 32 := by have := Nat.mul_le_mul hxNat hpowLe; omega
      have hdLt32 : intscanDigitVal b < 2 ^ 32 := by omega
      have hdShift : (BitVec.ofNat 32 (intscanDigitVal b)).toNat < 2 ^ shift := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt32]; omega
      have hstep32 := shift_or_eq_mul_add x (BitVec.ofNat 32 (intscanDigitVal b)) shift hdShift hmul32
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt32, hbase] at hstep32
      have htot32 : x.toNat * base + intscanDigitVal b < 2 ^ 32 := by
        rw [← hbase]; have := Nat.mul_le_mul hxNat hpowLe; omega
      have hzx := zeroExtend64_toNat x
      have h64 : (BitVec.zeroExtend 64 x).toNat * base + intscanDigitVal b < 2 ^ 64 := by
        rw [hzx]; omega
      rw [intscanPow2U32Aux_equiv base shift hs hbase rest _ (pos + 1), hstep32,
          zeroExtend64_ofNat32 _ htot32, ← hzx]
      simp only [intscanAccumAux, hd, h64, ↓reduceIte, Bool.not_false, Bool.true_and, decide_true]
    · rfl

theorem intscanPow2U64Aux_equiv (base shift : Nat) (hs : shift ≤ 5) (hbase : 2 ^ shift = base) :
    ∀ (l : List (BitVec 8)) (y : BitVec 64) (pos : Nat),
      intscanPow2U64Aux base shift y pos l = intscanAccumAux base y false pos l
  | [], _, _ => rfl
  | b :: rest, y, pos => by
    simp only [intscanPow2U64Aux]
    split
    · rename_i hcond; rcases hcond with ⟨hd, hy⟩
      have hdShift : intscanDigitVal b < 2 ^ shift := by omega
      have hno : y.toNat * base + intscanDigitVal b < 2 ^ 64 := by
        rw [← hbase]; exact (shift_no_ovf_iff y shift (intscanDigitVal b) (by omega) hdShift).mpr hy
      have hmul64 : y.toNat * 2 ^ shift < 2 ^ 64 := by rw [← hbase] at hno; omega
      have hdLt64 : intscanDigitVal b < 2 ^ 64 := by have := intscanDigitVal_le_255 b; omega
      have hd64 : (BitVec.ofNat 64 (intscanDigitVal b)).toNat < 2 ^ shift := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt64]; exact hdShift
      have hnext : (y <<< shift) ||| BitVec.ofNat 64 (intscanDigitVal b) =
          BitVec.ofNat 64 (y.toNat * base + intscanDigitVal b) := by
        rw [shift_or_eq_mul_add y (BitVec.ofNat 64 (intscanDigitVal b)) shift hd64 hmul64,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdLt64, hbase]
      rw [intscanPow2U64Aux_equiv base shift hs hbase rest _ (pos + 1), hnext]
      simp [intscanAccumAux, hd, hno]
    · rename_i hnot
      by_cases hd : intscanDigitVal b < base
      · simp only [hd, ↓reduceIte]
        have hovf : ¬ y.toNat * base + intscanDigitVal b < 2 ^ 64 := fun hlt64 => by
          rw [← hbase] at hlt64
          exact hnot ⟨hd, (shift_no_ovf_iff y shift (intscanDigitVal b) (by omega) (by omega)).mp hlt64⟩
        simp only [intscanAccumAux, hd, hovf, ↓reduceIte, Bool.not_false, Bool.true_and,
          decide_false, Bool.false_eq_true]
        exact (intscanAccumAux_ovf_true base y rest (pos + 1)).symm
      · simp [intscanAccumAux, hd]

theorem intscanAccumPow2_eq (bs : List (BitVec 8)) (pos base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    intscanAccumPow2 bs pos base = intscanAccum bs pos base 0#64 false := by
  unfold intscanAccumPow2 intscanAccum
  have hshiftLe : (intscanShiftTable (((0x17 * base) >>> 5) &&& 7)).toNat ≤ 5 := by
    rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide
  have htwoPow := intscanShiftTable_pow2_two_pow base hPow
  rw [intscanPow2U64Aux_equiv base _ hshiftLe htwoPow]
  simpa using intscanPow2U32Aux_equiv base _ hshiftLe htwoPow (bs.drop pos) 0#32 pos

/-! ## 6. Buffer Bounds & Sanity Tests -/

private theorem intscanSkipSpacesAux_le_bound :
    ∀ (l : List (BitVec 8)) (pos j : Nat),
      (∀ (hj : j < l.length), l[j] = 0#8) → intscanSkipSpacesAux pos l ≤ pos + j
  | [], _, _, _ => by simp [intscanSkipSpacesAux]
  | b :: rest, pos, 0, h0 => by
    have hb : b = 0#8 := h0 (Nat.zero_lt_succ _)
    simp [intscanSkipSpacesAux, hb, intscanIsSpace_zero]
  | b :: rest, pos, j + 1, h0 => by
    simp only [intscanSkipSpacesAux]; split
    · have := intscanSkipSpacesAux_le_bound rest (pos + 1) j (fun hj => h0 (Nat.succ_lt_succ hj)); omega
    · omega

private theorem intscanAccumAux_pos_le_bound (base : Nat) (hbase : base ≤ 36) :
    ∀ (l : List (BitVec 8)) (acc : BitVec 64) (ovf : Bool) (pos j : Nat),
      (∀ (hj : j < l.length), l[j] = 0#8) → (intscanAccumAux base acc ovf pos l).2.2 ≤ pos + j
  | [], _, _, _, _, _ => by simp [intscanAccumAux]
  | b :: rest, acc, ovf, pos, 0, h0 => by
    have hb : b = 0#8 := h0 (Nat.zero_lt_succ _)
    simp only [intscanAccumAux, hb, intscanDigitVal_zero]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; dsimp only; omega
  | b :: rest, acc, ovf, pos, j + 1, h0 => by
    simp only [intscanAccumAux]; split
    · split
      · have := intscanAccumAux_pos_le_bound base hbase rest
          (BitVec.ofNat 64 (acc.toNat * base + intscanDigitVal b)) false (pos + 1) j
          (fun hj => h0 (Nat.succ_lt_succ hj)); omega
      · have := intscanAccumAux_pos_le_bound base hbase rest acc true (pos + 1) j
          (fun hj => h0 (Nat.succ_lt_succ hj)); omega
    · dsimp only; omega

private theorem intscanAccum_pos_le_bound (bs : List (BitVec 8)) (pos base bound : Nat)
    (acc : BitVec 64) (ovf : Bool) (hbase : base ≤ 36) (hpos : pos ≤ bound)
    (h0 : ∀ (h : bound < bs.length), bs[bound] = 0#8) :
    (intscanAccum bs pos base acc ovf).2.2 ≤ bound := by
  have h := intscanAccumAux_pos_le_bound base hbase (bs.drop pos) acc ovf pos (bound - pos) fun hj => by
    rw [List.getElem_drop]; have hlt : bound < bs.length := by simp at hj; omega
    have hidx : pos + (bound - pos) = bound := by omega
    simpa [hidx] using h0 hlt
  unfold intscanAccum; omega

theorem intscanSkipSpaces_le (bs : List (BitVec 8)) (pos : Nat) (h : pos ≤ bs.length) :
    intscanSkipSpaces bs pos ≤ bs.length := by
  have := intscanSkipSpacesAux_le_bound (bs.drop pos) pos (bs.length - pos) (fun hj => by simp at hj)
  unfold intscanSkipSpaces; omega

theorem intscanAccum_pos_le (bs : List (BitVec 8)) (pos base : Nat) (acc : BitVec 64) (ovf : Bool)
    (hbase : base ≤ 36) (h : pos ≤ bs.length) :
    (intscanAccum bs pos base acc ovf).2.2 ≤ bs.length :=
  intscanAccum_pos_le_bound bs pos base bs.length acc ovf hbase h (fun hlt => absurd hlt (Nat.lt_irrefl _))

private theorem intscanPure_consumed_le_bound (bs : List (BitVec 8)) (base pok : BitVec 32)
    (lim : BitVec 64) (bound : Nat) (h0 : ∀ (h : bound < bs.length), bs[bound] = 0#8) :
    (intscanPure bs base pok lim).consumed ≤ bound := by
  unfold intscanPure
  by_cases hbad : base.toNat > 36 ∨ base.toNat = 1
  · simp only [hbad, ↓reduceIte]; exact Nat.zero_le _
  · simp only [hbad, ↓reduceIte]
    have hsp : intscanSkipSpaces bs 0 ≤ bound := by
      simpa [intscanSkipSpaces] using intscanSkipSpacesAux_le_bound bs 0 bound h0
    by_cases hspLt : intscanSkipSpaces bs 0 < bs.length
    · simp only [hspLt, ↓reduceDIte]
      have hcIdxLe : (if (bs[intscanSkipSpaces bs 0] == 0x2b#8 ||
          bs[intscanSkipSpaces bs 0] == 0x2d#8) = true
          then intscanSkipSpaces bs 0 + 1 else intscanSkipSpaces bs 0) ≤ bound := by
        split
        · rename_i hsign
          have hne : intscanSkipSpaces bs 0 ≠ bound := fun heq => by
            have hb : bs[intscanSkipSpaces bs 0] = 0#8 := by
              have hlt : bound < bs.length := by omega
              simpa [heq] using h0 hlt
            rw [hb] at hsign; exact absurd hsign (by decide)
          omega
        · exact hsp
      generalize (if (bs[intscanSkipSpaces bs 0] == 0x2b#8 ||
          bs[intscanSkipSpaces bs 0] == 0x2d#8) = true
          then intscanSkipSpaces bs 0 + 1 else intscanSkipSpaces bs 0) = cIdx at hcIdxLe ⊢
      unfold intscanPureDigits
      by_cases hc0 : cIdx < bs.length
      · simp only [hc0, ↓reduceDIte]
        by_cases hz : bs[cIdx] = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16)
        · have hc0Ne : cIdx ≠ bound := fun heq => by
            have hb : bs[cIdx] = 0#8 := by simpa [heq] using h0 (by omega)
            rw [hb] at hz; exact absurd hz.1 (by decide)
          simp only [hz, and_self, ↓reduceIte]
          by_cases hc1 : cIdx + 1 < bs.length
          · simp only [hc1, ↓reduceDIte]
            by_cases hx : (bs[cIdx + 1] ||| 0x20#8) = 0x78#8
            · have hc1Ne : cIdx + 1 ≠ bound := fun heq => by
                have hb : bs[cIdx + 1] = 0#8 := by simpa [heq] using h0 (by omega)
                rw [hb] at hx; exact absurd hx (by decide)
              simp only [hx, ↓reduceIte]
              by_cases hc2 : cIdx + 2 < bs.length
              · simp only [hc2, ↓reduceDIte]
                by_cases hd : intscanDigitVal bs[cIdx + 2] < 16
                · simp only [hd, ↓reduceIte, intscanRunAccum]
                  exact intscanAccum_pos_le_bound bs (cIdx + 2) 16 bound 0#64 false (by omega) (by omega) h0
                · simp only [hd, ↓reduceIte, intscanBadHexPrefix]; split <;> dsimp only <;> omega
              · simp only [hc2, ↓reduceDIte, intscanBadHexPrefix]; split <;> dsimp only <;> omega
            · simp only [hx, ↓reduceIte, intscanRunAccum]
              exact intscanAccum_pos_le_bound bs (cIdx + 1) _ bound 0#64 false (by split <;> omega) (by omega) h0
          · simp only [hc1, ↓reduceDIte, intscanRunAccum]
            exact intscanAccum_pos_le_bound bs (cIdx + 1) _ bound 0#64 false (by split <;> omega) (by omega) h0
        · simp only [hz, ↓reduceIte]
          by_cases hd : intscanDigitVal bs[cIdx] < (if base.toNat = 0 then 10 else base.toNat)
          · simp only [hd, ↓reduceIte, intscanRunAccum]
            exact intscanAccum_pos_le_bound bs cIdx _ bound 0#64 false (by split <;> omega) hcIdxLe h0
          · simp only [hd, ↓reduceIte]; exact hcIdxLe
      · simp only [hc0, ↓reduceDIte]; exact hcIdxLe
    · simp only [hspLt, ↓reduceDIte]; exact hsp

/-- Unconditional consumption bound: `intscanPure` never consumes past `bs.length`. -/
theorem intscanPure_consumed_le (bs : List (BitVec 8)) (base pok : BitVec 32) (lim : BitVec 64) :
    (intscanPure bs base pok lim).consumed ≤ bs.length :=
  intscanPure_consumed_le_bound bs base pok lim bs.length (fun h => absurd h (Nat.lt_irrefl _))

/-- NUL-termination bound: if `bs[k] = 0#8`, `intscanPure` consumes at most `k` (`< bs.length`). -/
theorem intscanPure_consumed_le_of_nul (bs : List (BitVec 8)) (base pok : BitVec 32)
    (lim : BitVec 64) (k : Nat) (hk : k < bs.length) (hnul : bs[k] = 0#8) :
    (intscanPure bs base pok lim).consumed ≤ k :=
  intscanPure_consumed_le_bound bs base pok lim k (fun _ => hnul)

end

private def cstr (s : String) : List (BitVec 8) :=
  s.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]

example : intscanPure (cstr "  -42abc") 10#32 1#32 0x8000000000000000#64 =
    { retVal := -42#64, consumed := 5, errnoOpt := none, didResetShlim := false } := by decide
example : intscanPure (cstr "0x1aZ") 0#32 1#32 0xffffffffffffffff#64 =
    { retVal := 26#64, consumed := 4, errnoOpt := none, didResetShlim := false } := by decide
example : intscanPure (cstr "0xG") 0#32 1#32 0xffffffffffffffff#64 =
    { retVal := 0#64, consumed := 1, errnoOpt := none, didResetShlim := false } := by decide
example : intscanPure (cstr "0xG") 0#32 0#32 0xffffffffffffffff#64 =
    { retVal := 0#64, consumed := 2, errnoOpt := none, didResetShlim := true } := by decide
example : intscanPure (cstr "0779") 0#32 1#32 0xffffffffffffffff#64 =
    { retVal := 63#64, consumed := 3, errnoOpt := none, didResetShlim := false } := by decide
example : intscanPure (cstr "101101") 2#32 1#32 0xffffffffffffffff#64 =
    { retVal := 45#64, consumed := 6, errnoOpt := none, didResetShlim := false } := by decide
example : intscanPure (cstr "1z") 36#32 1#32 0xffffffffffffffff#64 =
    { retVal := 71#64, consumed := 2, errnoOpt := none, didResetShlim := false } := by decide
example : intscanPure (cstr "9223372036854775807") 10#32 1#32 0x8000000000000000#64 =
    { retVal := 0x7fffffffffffffff#64, consumed := 19, errnoOpt := none, didResetShlim := false } := by decide
example : intscanPure (cstr "9223372036854775808") 10#32 1#32 0x8000000000000000#64 =
    { retVal := 0x7fffffffffffffff#64, consumed := 19, errnoOpt := some 34#32, didResetShlim := false } := by decide
example : intscanPure (cstr "-9223372036854775808") 10#32 1#32 0x8000000000000000#64 =
    { retVal := 0x8000000000000000#64, consumed := 20, errnoOpt := none, didResetShlim := false } := by decide
example : intscanPure (cstr "-9223372036854775809") 10#32 1#32 0x8000000000000000#64 =
    { retVal := 0x8000000000000000#64, consumed := 20, errnoOpt := some 34#32, didResetShlim := false } := by decide
example : intscanPure (cstr "18446744073709551616999z") 10#32 1#32 0xffffffffffffffff#64 =
    { retVal := 0xffffffffffffffff#64, consumed := 23, errnoOpt := some 34#32, didResetShlim := false } := by decide
example : intscanPure (cstr "   +xyz") 10#32 1#32 0x8000000000000000#64 =
    { retVal := 0#64, consumed := 4, errnoOpt := some 22#32, didResetShlim := true } := by decide
example : intscanPure (cstr "123") 1#32 1#32 0xffffffffffffffff#64 =
    { retVal := 0#64, consumed := 0, errnoOpt := some 22#32, didResetShlim := false } := by decide

end VerifiedLibraries.Musl.Intscan
