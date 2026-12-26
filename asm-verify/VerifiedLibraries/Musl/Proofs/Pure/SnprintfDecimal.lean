/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure Digit Formatting & `UMULH` Division-by-10 Lemmas (`VerifiedLibraries.Musl.Proofs.Pure.SnprintfDecimal`)

ISA-free, kernel-reducible pure arithmetic and digit-formatting definitions backing Zig 0.17.1 /
musl 1.2.5 `printf_core`'s integer conversion helpers (`fmt_u`, `fmt_x`, `fmt_o`):
- Exact 64-bit (`n < 2^64`) and 32-bit (`n < 2^32`) `UMULH` magic division by `10`
  (`0xcccccccccccccccd`) and ASCII remainder conversion lemmas for `fmt_u`.
- Structurally-recursive, kernel-reducible (`by decide` in `< 1 ms` up to `UINT64_MAX`) decimal,
  hexadecimal, and octal ASCII digit formatters with step equations, length bounds, and
  NUL-freedom lemmas.
- `<ol start="%d">` format constants (`olStartFmtBytes`, `olStartPrefixBytes`, `olStartBytes`)
  and length bounds.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

/-! ## 1. Exact `UMULH` Magic Division by 10 & ASCII Remainder Lemmas -/

/-- Exact 64x64 upper-half unsigned product (`UMULH`) magic division by 10 for all `n < 2^64`. -/
public theorem umulh_div10_64 {n : Nat} (hn : n < 2 ^ 64) :
    ((n * 0xcccccccccccccccd) / 2 ^ 64) / 8 = n / 10 := by
  have h1 : (n * 0xcccccccccccccccd) / 2 ^ 64 / 8 = (n * 0xcccccccccccccccd) / 2 ^ 67 := by
    rw [Nat.div_div_eq_div_mul]
  rw [h1]
  have hdecomp : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
  have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
  have hq : n / 10 ≤ 1844674407370955161 := by omega
  have hexpand : n * 0xcccccccccccccccd =
      (n / 10) * 2 ^ 67 + (2 * (n / 10) + (n % 10) * 0xcccccccccccccccd) := by omega
  have hrem_lt : 2 * (n / 10) + (n % 10) * 0xcccccccccccccccd < 2 ^ 67 := by omega
  rw [hexpand, Nat.add_comm ((n / 10) * 2 ^ 67), Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 67),
    Nat.div_eq_of_lt hrem_lt, Nat.zero_add]

/-- Exact 64x64 `UMULH` magic division by 10 specialized to `n < 2^32`. -/
public theorem umulh_div10 {n : Nat} (hn : n < 2 ^ 32) :
    ((n * 0xcccccccccccccccd) / 2 ^ 64) / 8 = n / 10 :=
  umulh_div10_64 (by omega)

/-- `toNat` characterization of AArch64 `UMULH x, y`. -/
public theorem umulh64_toNat (x y : BitVec 64) :
    (BitVec.setWidth 64 ((BitVec.setWidth 128 x * BitVec.setWidth 128 y) >>> 64)).toNat =
      (x.toNat * y.toNat) / 2 ^ 64 := by
  have hle : 64 ≤ 128 := by omega
  have hmul : (BitVec.setWidth 128 x * BitVec.setWidth 128 y).toNat = x.toNat * y.toNat := by
    have hpow : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
    have hprod : x.toNat * y.toNat < 2 ^ 128 := hpow ▸ Nat.mul_lt_mul'' x.isLt y.isLt
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le hle, BitVec.toNat_setWidth_of_le hle]
    exact Nat.mod_eq_of_lt hprod
  have hshr : ((BitVec.setWidth 128 x * BitVec.setWidth 128 y) >>> 64).toNat =
      (x.toNat * y.toNat) / 2 ^ 64 := by
    rw [BitVec.toNat_ushiftRight, hmul, Nat.shiftRight_eq_div_pow]
  have hdiv : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.isLt y.isLt)
  rw [BitVec.toNat_setWidth, hshr]
  exact Nat.mod_eq_of_lt hdiv

/-- 64-bit bitvector `UMULH` + `LSR #3` division by 10 for any `n < 2^64`. -/
public theorem bv_umulh_div10_64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.setWidth 64 ((BitVec.setWidth 128 (BitVec.ofNat 64 n) *
      BitVec.ofNat 128 0xcccccccccccccccd) >>> 64)) >>> 3 =
      BitVec.ofNat 64 (n / 10) := by
  have hc128 : BitVec.ofNat 128 0xcccccccccccccccd =
      BitVec.setWidth 128 0xcccccccccccccccd#64 := rfl
  rw [hc128]
  apply BitVec.eq_of_toNat_eq
  have hc64 : 0xcccccccccccccccd < 2 ^ 64 := by omega
  have hd64 : n / 10 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, umulh64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc64, Nat.shiftRight_eq_div_pow,
    umulh_div10_64 hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]

/-- 64-bit bitvector `UMULH` + `LSR #3` division by 10 specialized to `n < 2^32`. -/
public theorem bv_umulh_div10 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 ((BitVec.setWidth 128 (BitVec.ofNat 64 n) *
      BitVec.ofNat 128 0xcccccccccccccccd) >>> 64)) >>> 3 =
      BitVec.ofNat 64 (n / 10) :=
  bv_umulh_div10_64 (by omega)

/-- 64-bit bitvector `UMULH` + `LSR #3` division by 10 directly on `x : BitVec 64`. -/
public theorem bv_umulh_div10_bv (x : BitVec 64) :
    (BitVec.setWidth 64 ((BitVec.setWidth 128 x *
      BitVec.ofNat 128 0xcccccccccccccccd) >>> 64)) >>> 3 =
      BitVec.ofNat 64 (x.toNat / 10) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using bv_umulh_div10_64 x.isLt

/-- 32-bit remainder + `ORR 0x3000000030` ASCII digit conversion emitted by LLVM for `fmt_u`. -/
public theorem bv_rem10_ascii {n : Nat} (_hn : n < 2 ^ 32) :
    BitVec.zeroExtend 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 n) -
          BitVec.truncate 32 (BitVec.ofNat 64 (n / 10)) * 10#32) |||
        206158430256#64) =
      BitVec.ofNat 8 (48 + n % 10) := by
  have hsub : BitVec.truncate 32 (BitVec.ofNat 64 n) -
      BitVec.truncate 32 (BitVec.ofNat 64 (n / 10)) * 10#32 = BitVec.ofNat 32 (n % 10) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hsub]
  have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
  generalize n % 10 = d at hmod
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d + 10 => omega

/-- 64-bit remainder subtraction equals `n % 10` for all `n : Nat`. -/
public theorem bv_rem10_sub64 (n : Nat) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 10) * 10#64 = BitVec.ofNat 64 (n % 10) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- 64-bit remainder + `0x30` ASCII digit conversion (`ADD #48`) for all `n : Nat`. -/
public theorem bv_rem10_ascii_64 (n : Nat) :
    BitVec.zeroExtend 8 ((BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 10) * 10#64) + 48#64) =
      BitVec.ofNat 8 (48 + n % 10) := by
  rw [bv_rem10_sub64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- 64-bit remainder + `ORR 0x30` ASCII digit conversion for all `n : Nat`. -/
public theorem bv_rem10_or_ascii_64 (n : Nat) :
    BitVec.zeroExtend 8 ((BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 10) * 10#64) ||| 48#64) =
      BitVec.ofNat 8 (48 + n % 10) := by
  rw [bv_rem10_sub64]
  have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
  generalize n % 10 = d at hmod
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d + 10 => omega

/-- 64-bit remainder + `ORR 0x3000000030` ASCII digit conversion for all `n : Nat`. -/
public theorem bv_rem10_or_ascii_64_hi (n : Nat) :
    BitVec.zeroExtend 8
      ((BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 10) * 10#64) ||| 206158430256#64) =
      BitVec.ofNat 8 (48 + n % 10) := by
  rw [bv_rem10_sub64]
  have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
  generalize n % 10 = d at hmod
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d + 10 => omega

/-- Direct `BitVec 64` variant of `bv_rem10_ascii_64`. -/
public theorem bv_rem10_ascii_bv (x : BitVec 64) :
    BitVec.zeroExtend 8 ((x - BitVec.ofNat 64 (x.toNat / 10) * 10#64) + 48#64) =
      BitVec.ofNat 8 (48 + x.toNat % 10) := by
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using bv_rem10_ascii_64 x.toNat

/-! ## 2. Decimal Digit Formatting (`natDecBytes`, `fmtDecDigitsRaw`, `fmtDecDigits`) -/

public theorem digitChar_lt10 (d : Nat) (hd : d < 10) :
    Nat.digitChar d = Char.ofNat (48 + d) := by
  rw [← Nat.toNat_digitChar_of_lt_ten hd, Char.ofNat_toNat]

public theorem toDigits10_lt10 {n : Nat} (hn : n < 10) :
    Nat.toDigits 10 n = [Char.ofNat (48 + n)] := by
  rw [Nat.toDigits_of_lt_base hn, digitChar_lt10 n hn]

public theorem toDigits10_ge10 {n : Nat} (hn : 10 ≤ n) :
    Nat.toDigits 10 n = Nat.toDigits 10 (n / 10) ++ [Char.ofNat (48 + n % 10)] := by
  rw [Nat.toDigits_of_base_le (by decide : 1 < 10) hn,
    digitChar_lt10 (n % 10) (Nat.mod_lt n (by decide))]

public theorem toDigits10_length_bounds {n : Nat} (hn : n ≤ 999999999) :
    1 ≤ (Nat.toDigits 10 n).length ∧ (Nat.toDigits 10 n).length ≤ 9 := by
  refine ⟨@Nat.length_toDigits_pos 10 n, ?_⟩
  rw [Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 9)]
  omega

/-- Single ASCII decimal digit `'0'..'9'` for `d < 10`. -/
@[expose] public def decDigitByte (d : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (48 + d)

/-- Non-empty ASCII decimal bytes for any natural number `n` (`0 ↦ "0"`). -/
@[expose] public def natDecBytes (n : Nat) : List (BitVec 8) :=
  (Nat.toDigits 10 n).map (fun c => BitVec.ofNat 8 c.toNat)

/-- Structurally-recursive fuel-bounded decimal digit emitter (`[]` on `0`, kernel-reducible). -/
@[expose] public def fmtDecDigitsFuel : Nat → Nat → List (BitVec 8)
  | 0, _     => []
  | k + 1, n => if n = 0 then [] else fmtDecDigitsFuel k (n / 10) ++ [decDigitByte (n % 10)]

/-- Raw musl `fmt_u` digit output for 64-bit values (`n < 2^64 < 10^20`): `[]` on `0`. -/
@[expose] public def fmtDecDigitsRaw (n : Nat) : List (BitVec 8) :=
  fmtDecDigitsFuel 20 n

/-- Non-empty kernel-reducible decimal digits for 64-bit values (`0 ↦ "0"`). -/
@[expose] public def fmtDecDigits (n : Nat) : List (BitVec 8) :=
  if n = 0 then [0x30#8] else fmtDecDigitsRaw n

public theorem natDecBytes_length (n : Nat) :
    (natDecBytes n).length = (Nat.toDigits 10 n).length := by
  unfold natDecBytes; exact List.length_map _

private theorem char_digit_toNat (d : Nat) (hd : d < 10) :
    (Char.ofNat (48 + d)).toNat = 48 + d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | d + 10 => omega

public theorem natDecBytes_lt10 {n : Nat} (hn : n < 10) :
    natDecBytes n = [BitVec.ofNat 8 (48 + n)] := by
  unfold natDecBytes
  rw [toDigits10_lt10 hn, List.map_singleton, char_digit_toNat n hn]

public theorem natDecBytes_ge10 {n : Nat} (hn : 10 ≤ n) :
    natDecBytes n = natDecBytes (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)] := by
  unfold natDecBytes
  rw [toDigits10_ge10 hn, List.map_append, List.map_singleton,
    char_digit_toNat (n % 10) (Nat.mod_lt n (by decide))]

public theorem fmtDecDigitsFuel_zero (k : Nat) : fmtDecDigitsFuel k 0 = [] := by
  cases k <;> rfl

public theorem fmtDecDigitsFuel_succ_eq :
    ∀ (k n : Nat), n < 10 ^ k → fmtDecDigitsFuel (k + 1) n = fmtDecDigitsFuel k n
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | k + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0; rfl
    · conv => lhs; unfold fmtDecDigitsFuel
      conv => rhs; unfold fmtDecDigitsFuel
      simp only [h0, ↓reduceIte]
      have hdiv : n / 10 < 10 ^ k := by
        rw [Nat.pow_succ] at hn
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
      rw [fmtDecDigitsFuel_succ_eq k (n / 10) hdiv]

public theorem fmtDecDigitsRaw_zero : fmtDecDigitsRaw 0 = [] := rfl

public theorem fmtDecDigitsRaw_pos_step {n : Nat} (hpos : 0 < n) (hlt : n < 10 ^ 20) :
    fmtDecDigitsRaw n = fmtDecDigitsRaw (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)] := by
  have hne : n ≠ 0 := by omega
  have hdiv : n / 10 < 10 ^ 19 := by omega
  conv => lhs; unfold fmtDecDigitsRaw fmtDecDigitsFuel
  simp only [hne, ↓reduceIte, decDigitByte]
  rw [← fmtDecDigitsFuel_succ_eq 19 (n / 10) hdiv]
  rfl

public theorem fmtDecDigitsFuel_pos_eq_natDecBytes :
    ∀ (k n : Nat), 0 < n → n < 10 ^ k → fmtDecDigitsFuel k n = natDecBytes n
  | 0, n, hpos, hlt => by omega
  | k + 1, n, hpos, hlt => by
    have hne : n ≠ 0 := by omega
    conv => lhs; unfold fmtDecDigitsFuel
    simp only [hne, ↓reduceIte, decDigitByte]
    by_cases h10 : n < 10
    · have hdiv : n / 10 = 0 := Nat.div_eq_of_lt h10
      have hmod : n % 10 = n := Nat.mod_eq_of_lt h10
      rw [hdiv, hmod, fmtDecDigitsFuel_zero, List.nil_append, natDecBytes_lt10 h10]
    · have hdiv_pos : 0 < n / 10 := by omega
      have hdiv_lt : n / 10 < 10 ^ k := by
        rw [Nat.pow_succ] at hlt
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
      rw [fmtDecDigitsFuel_pos_eq_natDecBytes k (n / 10) hdiv_pos hdiv_lt,
        ← natDecBytes_ge10 (by omega : 10 ≤ n)]

public theorem fmtDecDigitsRaw_pos_eq_natDecBytes {n : Nat} (hpos : 0 < n) (hlt : n < 10 ^ 20) :
    fmtDecDigitsRaw n = natDecBytes n :=
  fmtDecDigitsFuel_pos_eq_natDecBytes 20 n hpos hlt

public theorem fmtDecDigits_eq_natDecBytes {n : Nat} (hlt : n < 10 ^ 20) :
    fmtDecDigits n = natDecBytes n := by
  unfold fmtDecDigits
  by_cases h0 : n = 0
  · subst h0; simp only [↓reduceIte]; rw [natDecBytes_lt10 (by decide : 0 < 10)]
  · simp only [h0, ↓reduceIte]; exact fmtDecDigitsRaw_pos_eq_natDecBytes (by omega) hlt

public theorem natDecBytes_length_u32 {n : Nat} (hn : n < 2 ^ 32) :
    1 ≤ (natDecBytes n).length ∧ (natDecBytes n).length ≤ 10 := by
  rw [natDecBytes_length]
  refine ⟨@Nat.length_toDigits_pos 10 n, ?_⟩
  rw [Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 10)]
  omega

public theorem natDecBytes_length_u64 {n : Nat} (hn : n < 2 ^ 64) :
    1 ≤ (natDecBytes n).length ∧ (natDecBytes n).length ≤ 20 := by
  rw [natDecBytes_length]
  refine ⟨@Nat.length_toDigits_pos 10 n, ?_⟩
  rw [Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 20)]
  omega

public theorem fmtDecDigitsFuel_length_le :
    ∀ (k n : Nat), (fmtDecDigitsFuel k n).length ≤ k
  | 0, _ => by simp [fmtDecDigitsFuel]
  | k + 1, n => by
    unfold fmtDecDigitsFuel
    split
    · simp
    · simp only [List.length_append, List.length_singleton]
      have := fmtDecDigitsFuel_length_le k (n / 10); omega

public theorem fmtDecDigitsRaw_length_le (n : Nat) : (fmtDecDigitsRaw n).length ≤ 20 :=
  fmtDecDigitsFuel_length_le 20 n

public theorem fmtDecDigitsFuel_no_nul :
    ∀ (k n : Nat), 0#8 ∉ fmtDecDigitsFuel k n
  | 0, _ => by simp [fmtDecDigitsFuel]
  | k + 1, n => by
    unfold fmtDecDigitsFuel
    split
    · simp
    · simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨fmtDecDigitsFuel_no_nul k (n / 10), ?_⟩
      intro heq
      have hval := congrArg BitVec.toNat heq
      simp only [decDigitByte, BitVec.toNat_ofNat] at hval
      omega

public theorem fmtDecDigitsRaw_no_nul (n : Nat) : 0#8 ∉ fmtDecDigitsRaw n :=
  fmtDecDigitsFuel_no_nul 20 n

/-! ## 3. Hexadecimal & Octal Digit Formatting (`fmtHexDigits`, `fmtOctDigits`) -/

/-- ASCII hexadecimal digit (`'0'..'9'`, `'a'..'f'` when `lower = true`, `'A'..'F'` otherwise)
    for `d < 16`. -/
@[expose] public def hexDigitByte (lower : Bool) (d : Nat) : BitVec 8 :=
  if d < 10 then BitVec.ofNat 8 (0x30 + d)
  else BitVec.ofNat 8 ((if lower then 0x61 else 0x41) + (d - 10))

/-- Exact musl `xdigits[d] | lower` identity (`lower = 0x20` for `'x'`, `0x00` for `'X'`). -/
public theorem xdigit_or_lower {d : Nat} (hd : d < 16) (lower : Bool) :
    (hexDigitByte false d ||| (if lower then 0x20#8 else 0x00#8)) = hexDigitByte lower d := by
  cases lower <;> (
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
    | d + 16 => omega)

/-- Structurally-recursive fuel-bounded hex digit emitter (`[]` on `0`, kernel-reducible). -/
@[expose] public def fmtHexDigitsFuel : Nat → Bool → Nat → List (BitVec 8)
  | 0, _, _         => []
  | k + 1, lower, n =>
    if n = 0 then [] else fmtHexDigitsFuel k lower (n / 16) ++ [hexDigitByte lower (n % 16)]

/-- Raw musl `fmt_x` digit output for 64-bit values (`n < 2^64 = 16^16`): `[]` on `0`. -/
@[expose] public def fmtHexDigitsRaw (lower : Bool) (n : Nat) : List (BitVec 8) :=
  fmtHexDigitsFuel 16 lower n

/-- Non-empty ASCII hexadecimal digits (`0 ↦ "0"`). -/
@[expose] public def fmtHexDigits (lower : Bool) (n : Nat) : List (BitVec 8) :=
  if n = 0 then [0x30#8] else fmtHexDigitsRaw lower n

public theorem fmtHexDigitsFuel_succ_eq :
    ∀ (k : Nat) (lower : Bool) (n : Nat),
      n < 16 ^ k → fmtHexDigitsFuel (k + 1) lower n = fmtHexDigitsFuel k lower n
  | 0, _, n, hn => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | k + 1, lower, n, hn => by
    by_cases h0 : n = 0
    · subst h0; rfl
    · conv => lhs; unfold fmtHexDigitsFuel
      conv => rhs; unfold fmtHexDigitsFuel
      simp only [h0, ↓reduceIte]
      have hdiv : n / 16 < 16 ^ k := by
        rw [Nat.pow_succ] at hn
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
      rw [fmtHexDigitsFuel_succ_eq k lower (n / 16) hdiv]

public theorem fmtHexDigitsRaw_zero (lower : Bool) : fmtHexDigitsRaw lower 0 = [] := rfl

public theorem fmtHexDigitsRaw_pos_step (lower : Bool) {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    fmtHexDigitsRaw lower n =
      fmtHexDigitsRaw lower (n / 16) ++ [hexDigitByte lower (n % 16)] := by
  have hne : n ≠ 0 := by omega
  have hdiv : n / 16 < 16 ^ 15 := by omega
  conv => lhs; unfold fmtHexDigitsRaw fmtHexDigitsFuel
  simp only [hne, ↓reduceIte]
  rw [← fmtHexDigitsFuel_succ_eq 15 lower (n / 16) hdiv]
  rfl

public theorem fmtHexDigitsFuel_length_le :
    ∀ (k : Nat) (lower : Bool) (n : Nat), (fmtHexDigitsFuel k lower n).length ≤ k
  | 0, _, _ => by simp [fmtHexDigitsFuel]
  | k + 1, lower, n => by
    unfold fmtHexDigitsFuel
    split
    · simp
    · simp only [List.length_append, List.length_singleton]
      have := fmtHexDigitsFuel_length_le k lower (n / 16); omega

public theorem fmtHexDigitsRaw_length_u64 (lower : Bool) (n : Nat) :
    (fmtHexDigitsRaw lower n).length ≤ 16 :=
  fmtHexDigitsFuel_length_le 16 lower n

private theorem hexDigitByte_ne_zero (lower : Bool) {d : Nat} (hd : d < 16) :
    hexDigitByte lower d ≠ 0#8 := by
  cases lower <;> (
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
    | d + 16 => omega)

public theorem fmtHexDigitsFuel_no_nul :
    ∀ (k : Nat) (lower : Bool) (n : Nat), 0#8 ∉ fmtHexDigitsFuel k lower n
  | 0, _, _ => by simp [fmtHexDigitsFuel]
  | k + 1, lower, n => by
    unfold fmtHexDigitsFuel
    split
    · simp
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fmtHexDigitsFuel_no_nul k lower (n / 16),
        (hexDigitByte_ne_zero lower (Nat.mod_lt n (by decide))).symm⟩

public theorem fmtHexDigitsRaw_no_nul (lower : Bool) (n : Nat) :
    0#8 ∉ fmtHexDigitsRaw lower n :=
  fmtHexDigitsFuel_no_nul 16 lower n

/-- Structurally-recursive fuel-bounded octal digit emitter (`[]` on `0`, kernel-reducible). -/
@[expose] public def fmtOctDigitsFuel : Nat → Nat → List (BitVec 8)
  | 0, _     => []
  | k + 1, n => if n = 0 then [] else fmtOctDigitsFuel k (n / 8) ++ [decDigitByte (n % 8)]

/-- Raw musl `fmt_o` digit output for 64-bit values (`n < 2^64 < 8^22`): `[]` on `0`. -/
@[expose] public def fmtOctDigitsRaw (n : Nat) : List (BitVec 8) :=
  fmtOctDigitsFuel 22 n

/-- Non-empty ASCII octal digits (`0 ↦ "0"`). -/
@[expose] public def fmtOctDigits (n : Nat) : List (BitVec 8) :=
  if n = 0 then [0x30#8] else fmtOctDigitsRaw n

public theorem fmtOctDigitsFuel_succ_eq :
    ∀ (k n : Nat), n < 8 ^ k → fmtOctDigitsFuel (k + 1) n = fmtOctDigitsFuel k n
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | k + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0; rfl
    · conv => lhs; unfold fmtOctDigitsFuel
      conv => rhs; unfold fmtOctDigitsFuel
      simp only [h0, ↓reduceIte]
      have hdiv : n / 8 < 8 ^ k := by
        rw [Nat.pow_succ] at hn
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
      rw [fmtOctDigitsFuel_succ_eq k (n / 8) hdiv]

public theorem fmtOctDigitsRaw_zero : fmtOctDigitsRaw 0 = [] := rfl

public theorem fmtOctDigitsRaw_pos_step {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    fmtOctDigitsRaw n = fmtOctDigitsRaw (n / 8) ++ [BitVec.ofNat 8 (48 + n % 8)] := by
  have hne : n ≠ 0 := by omega
  have hdiv : n / 8 < 8 ^ 21 := by omega
  conv => lhs; unfold fmtOctDigitsRaw fmtOctDigitsFuel
  simp only [hne, ↓reduceIte, decDigitByte]
  rw [← fmtOctDigitsFuel_succ_eq 21 (n / 8) hdiv]
  rfl

public theorem fmtOctDigitsFuel_length_le :
    ∀ (k n : Nat), (fmtOctDigitsFuel k n).length ≤ k
  | 0, _ => by simp [fmtOctDigitsFuel]
  | k + 1, n => by
    unfold fmtOctDigitsFuel
    split
    · simp
    · simp only [List.length_append, List.length_singleton]
      have := fmtOctDigitsFuel_length_le k (n / 8); omega

public theorem fmtOctDigitsRaw_length_u64 (n : Nat) : (fmtOctDigitsRaw n).length ≤ 22 :=
  fmtOctDigitsFuel_length_le 22 n

public theorem fmtOctDigitsFuel_no_nul :
    ∀ (k n : Nat), 0#8 ∉ fmtOctDigitsFuel k n
  | 0, _ => by simp [fmtOctDigitsFuel]
  | k + 1, n => by
    unfold fmtOctDigitsFuel
    split
    · simp
    · simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨fmtOctDigitsFuel_no_nul k (n / 8), ?_⟩
      intro heq
      have hval := congrArg BitVec.toNat heq
      simp only [decDigitByte, BitVec.toNat_ofNat] at hval
      omega

public theorem fmtOctDigitsRaw_no_nul (n : Nat) : 0#8 ∉ fmtOctDigitsRaw n :=
  fmtOctDigitsFuel_no_nul 22 n

/-- Bitvector shift/mask helpers for `fmt_x` and `fmt_o`. -/
public theorem bv_shr4_toNat (x : BitVec 64) : (x >>> 4).toNat = x.toNat / 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv_and15_toNat (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem bv_shr3_toNat (x : BitVec 64) : (x >>> 3).toNat = x.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv_and7_toNat (x : BitVec 64) : (x &&& 7#64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-! ## 4. `<ol start="%d">` Format Constants & Length Bounds -/

/-- `"<ol start=\"%d\"\x00"` (15 bytes). -/
public abbrev olStartFmtBytes : List (BitVec 8) :=
  [0x3c#8, 0x6f#8, 0x6c#8, 0x20#8, 0x73#8, 0x74#8, 0x61#8, 0x72#8,
   0x74#8, 0x3d#8, 0x22#8, 0x25#8, 0x64#8, 0x22#8, 0x00#8]

/-- `"<ol start=\""` (11 bytes). -/
public abbrev olStartPrefixBytes : List (BitVec 8) :=
  [0x3c#8, 0x6f#8, 0x6c#8, 0x20#8, 0x73#8, 0x74#8, 0x61#8, 0x72#8,
   0x74#8, 0x3d#8, 0x22#8]

/-- ASCII bytes for `"<ol start=\"" ++ toString start ++ "\""`. -/
@[expose] public def olStartBytes (start : Nat) : List (BitVec 8) :=
  olStartPrefixBytes ++ natDecBytes start ++ [0x22#8]

public theorem olStartBytes_length_bounds {start : Nat} (hstart : start ≤ 999999999) :
    13 ≤ (olStartBytes start).length ∧ (olStartBytes start).length ≤ 21 := by
  have hk := toDigits10_length_bounds hstart
  have hdl := natDecBytes_length start
  unfold olStartBytes
  rw [List.length_append, List.length_append, hdl]
  change 13 ≤ 11 + (Nat.toDigits 10 start).length + 1 ∧
    11 + (Nat.toDigits 10 start).length + 1 ≤ 21
  omega

end VerifiedLibraries.Musl.Pure
