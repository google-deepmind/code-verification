/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.BV.Solve
public import ProofLib.Core.BV.BvSmt
public import ProofLib.Core.BV.Addr
public import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.Core.Eval
public import ProofLib.Core.Pure.Bytes
public import ProofLib.Core.Auto.Solvers.PureCtx
public meta import Lean
public meta import ProofLib.Core.BV.Solve
public meta import ProofLib.Core.BV.BvSmt
public meta import ProofLib.Core.BV.Addr
public meta import ProofLib.Core.Auto.Solvers.PureCtx

/-!
# `BitVec ↔ Nat` Bridge, V5 Bit-Op Normalizer, & Affine Pointer Arithmetic (`BvNat`)

- **Layer / Role**: Untrusted ISA-agnostic solver (`ProofLibCoreAuto`, zero extra axioms).
- **Purpose**:
  1. `bv_nat`: closes mixed `BitVec` / `Nat` / `Int` / `List.length` / `evalCmpPred` /
     `evalOvfPred` / `Bool` goals without triggering `omega` WHNF blowups on `(x + K#64).toNat`
     or `2 ^ 64`. Uses explicit non-`rfl` `toNat` lowering, concrete `2 ^ w` constants, nested
     `mod` collapse, `And`-flattening, and `BitVec.isLt` bound harvesting.
  2. `v5_bv_norm` / `v5_bv_solve`: normalizes V4/V5 bit-ops (`bvInsertBits`, `evalOvfPred`,
     `evalCmpPred`, `evalAdc`, `zext`/`trunc` low-bit masks, `Bool` tag-bit checks) before
     dispatching to `bv_nat`, `bv_solve_fast`, pruned `bv_smt`, and `bv_solve`.
  3. Fast `BitVec 64` affine pointer decomposition (`parseAffineBv64`, `proveBv64Eq?`,
     `resolveAddrDiff?`, `mkCanonAddr`) handling `+`, `-`, two's-complement negative literals
     (`p + 0xffffffffffffffff#64 = p - 1#64`), `BitVec.ofNat 64 (a + b)`, and `LCtx`
     `x.toNat = n` / `x = BitVec.ofNat 64 n` aliases.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Auto.BvNat

open ProofLib.V4

/-! ## 1. Concrete `2 ^ w`, `W.bits`, and Nested-`mod` Collapse Lemmas -/

theorem pow2_8 : (2 : Nat) ^ 8 = 256 := rfl
theorem pow2_16 : (2 : Nat) ^ 16 = 65536 := rfl
theorem pow2_32 : (2 : Nat) ^ 32 = 4294967296 := rfl
theorem pow2_64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
theorem pow2_128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := rfl
theorem pow2_7 : (2 : Nat) ^ 7 = 128 := rfl
theorem pow2_15 : (2 : Nat) ^ 15 = 32768 := rfl
theorem pow2_31 : (2 : Nat) ^ 31 = 2147483648 := rfl
theorem pow2_63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl

theorem mod_128_64 (n : Nat) :
    (n % 340282366920938463463374607431768211456) % 18446744073709551616 =
      n % 18446744073709551616 := by omega
theorem mod_64_128 (n : Nat) :
    (n % 18446744073709551616) % 340282366920938463463374607431768211456 =
      n % 18446744073709551616 := by omega
theorem mod_64_32 (n : Nat) : (n % 18446744073709551616) % 4294967296 = n % 4294967296 := by omega
theorem mod_32_64 (n : Nat) : (n % 4294967296) % 18446744073709551616 = n % 4294967296 := by omega
theorem mod_64_16 (n : Nat) : (n % 18446744073709551616) % 65536 = n % 65536 := by omega
theorem mod_16_64 (n : Nat) : (n % 65536) % 18446744073709551616 = n % 65536 := by omega
theorem mod_64_8 (n : Nat) : (n % 18446744073709551616) % 256 = n % 256 := by omega
theorem mod_8_64 (n : Nat) : (n % 256) % 18446744073709551616 = n % 256 := by omega
theorem mod_32_16 (n : Nat) : (n % 4294967296) % 65536 = n % 65536 := by omega
theorem mod_16_32 (n : Nat) : (n % 65536) % 4294967296 = n % 65536 := by omega
theorem mod_32_8 (n : Nat) : (n % 4294967296) % 256 = n % 256 := by omega
theorem mod_8_32 (n : Nat) : (n % 256) % 4294967296 = n % 256 := by omega
theorem mod_16_8 (n : Nat) : (n % 65536) % 256 = n % 256 := by omega
theorem mod_8_16 (n : Nat) : (n % 256) % 65536 = n % 256 := by omega

theorem w_bits_w8 : W.w8.bits = 8 := rfl
theorem w_bits_w16 : W.w16.bits = 16 := rfl
theorem w_bits_w32 : W.w32.bits = 32 := rfl
theorem w_bits_w64 : W.w64.bits = 64 := rfl

theorem memW_bytes_w8 : MemW.w8.bytes = 1 := rfl
theorem memW_bytes_w16 : MemW.w16.bytes = 2 := rfl
theorem memW_bytes_w32 : MemW.w32.bytes = 4 := rfl
theorem memW_bytes_w64 : MemW.w64.bytes = 8 := rfl
theorem memW_bytes_w128 : MemW.w128.bytes = 16 := rfl

/-! ## 2. Non-`rfl` `BitVec ↔ Nat` Lowering Lemmas -/

theorem bv_eq_iff_toNat_eq {w : Nat} (a b : BitVec w) : (a = b) ↔ (a.toNat = b.toNat) :=
  ⟨fun h => congrArg BitVec.toNat h, BitVec.eq_of_toNat_eq⟩

theorem bv_ne_iff_toNat_ne {w : Nat} (a b : BitVec w) : (a ≠ b) ↔ (a.toNat ≠ b.toNat) := by
  rw [ne_eq, ne_eq, bv_eq_iff_toNat_eq]

theorem bv_toNat_ofNat_inst {w : Nat} (n : Nat) :
    (@OfNat.ofNat (BitVec w) n (@BitVec.instOfNat w n)).toNat = n % 2 ^ w :=
  BitVec.toNat_ofNat n w

theorem bv_toNat_neg {w : Nat} (x : BitVec w) :
    (-x).toNat = (2 ^ w - x.toNat) % 2 ^ w :=
  BitVec.toNat_neg x

theorem bv_toNat_zeroExtend {w : Nat} (v : Nat) (x : BitVec w) :
    (x.zeroExtend v).toNat = x.toNat % 2 ^ v :=
  BitVec.toNat_setWidth v x

theorem bv_toNat_truncate {w : Nat} (v : Nat) (x : BitVec w) :
    (x.truncate v).toNat = x.toNat % 2 ^ v :=
  BitVec.toNat_setWidth v x

theorem bv_toNat_setWidth {w : Nat} (v : Nat) (x : BitVec w) :
    (x.setWidth v).toNat = x.toNat % 2 ^ v :=
  BitVec.toNat_setWidth v x

theorem bv_toNat_and_one {w : Nat} (x : BitVec w) :
    (x &&& BitVec.ofNat w 1).toNat = if w = 0 then 0 else x.toNat % 2 := by
  cases w with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, BitVec.toNat_and, BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ (k + 1) = 1 := Nat.mod_eq_of_lt (by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    rw [h1]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1

theorem bv_toNat_and_one_64 (x : BitVec 64) : (x &&& 1#64).toNat = x.toNat % 2 := by simp

theorem bv_toNat_and_one_32 (x : BitVec 32) : (x &&& 1#32).toNat = x.toNat % 2 := by simp

theorem bv_toNat_and_one_8 (x : BitVec 8) : (x &&& 1#8).toNat = x.toNat % 2 := by simp

theorem bv_toNat_and_0xff_64 (x : BitVec 64) : (x &&& 0xff#64).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 8 - 1) = x.toNat % 256
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem bv_toNat_and_0xff_32 (x : BitVec 32) : (x &&& 0xff#32).toNat = x.toNat % 256 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 8 - 1) = x.toNat % 256
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem bv_toNat_and_0x7f_64 (x : BitVec 64) : (x &&& 0x7f#64).toNat = x.toNat % 128 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 7 - 1) = x.toNat % 128
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem bv_toNat_and_0xffff_64 (x : BitVec 64) : (x &&& 0xffff#64).toNat = x.toNat % 65536 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 16 - 1) = x.toNat % 65536
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem bv_toNat_and_0xffffffff_64 (x : BitVec 64) :
    (x &&& 0xffffffff#64).toNat = x.toNat % 4294967296 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 4294967296
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem bv_toNat_lt_8 (x : BitVec 8) : x.toNat < 256 := x.isLt
theorem bv_toNat_lt_16 (x : BitVec 16) : x.toNat < 65536 := x.isLt
theorem bv_toNat_lt_32 (x : BitVec 32) : x.toNat < 4294967296 := x.isLt
theorem bv_toNat_lt_64 (x : BitVec 64) : x.toNat < 18446744073709551616 := x.isLt

theorem bv_toNat_ofNat_lt {w n : Nat} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv_ofNat_sub_of_le {w a b : Nat} (h : b ≤ a) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  have ha : a = (a - b) + b := by omega
  calc BitVec.ofNat w a - BitVec.ofNat w b
      = BitVec.ofNat w ((a - b) + b) - BitVec.ofNat w b := by rw [← ha]
    _ = (BitVec.ofNat w (a - b) + BitVec.ofNat w b) - BitVec.ofNat w b := by rw [BitVec.ofNat_add]
    _ = BitVec.ofNat w (a - b) := BitVec.add_sub_cancel _ _

theorem bv64_add_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by simp

theorem bv64_eq_add_ofNat_zero {a b : BitVec 64} (h : a = b) : a = b + BitVec.ofNat 64 0 := by
  simpa using h

theorem bv_ofNat_toNat_eq {w : Nat} (x : BitVec w) : BitVec.ofNat w x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## 3. V4/V5 Bit-Op, Overflow, & `zext`/`trunc` Tag-Bit Lemmas -/

@[bv_norm] theorem bvInsertBits_unfold {n : Nat} (lo width : Nat) (dst src : BitVec n) :
    bvInsertBits lo width dst src =
      (dst &&& ~~~(BitVec.ofNat n (2 ^ width - 1) <<< lo)) |||
        ((src &&& BitVec.ofNat n (2 ^ width - 1)) <<< lo) := rfl

@[bv_norm] theorem zext64_trunc32_and_one (x : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 1#64) = (x &&& 1#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_toNat_and_one_64, bv_toNat_and_one_64, bv_toNat_zeroExtend, bv_toNat_truncate,
    pow2_32, pow2_64]
  omega

@[bv_norm] theorem setWidth64_setWidth32_and_one (x : BitVec 64) :
    ((x.setWidth 32).setWidth 64 &&& 1#64) = (x &&& 1#64) :=
  zext64_trunc32_and_one x

@[bv_norm] theorem zext64_trunc8_and_one (x : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 8 x) &&& 1#64) = (x &&& 1#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_toNat_and_one_64, bv_toNat_and_one_64, bv_toNat_zeroExtend, bv_toNat_truncate,
    pow2_8, pow2_64]
  omega

@[bv_norm] theorem setWidth64_setWidth8_and_one (x : BitVec 64) :
    ((x.setWidth 8).setWidth 64 &&& 1#64) = (x &&& 1#64) :=
  zext64_trunc8_and_one x

theorem setWidth_setWidth_and_mask_of_lt {w m : Nat} (x mask : BitVec w)
    (hm : m ≤ w) (hmask : mask.toNat < 2 ^ m) :
    ((x.setWidth m).setWidth w &&& mask) = (x &&& mask) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases him : i < m
  · simp [him]
  · have hzero : mask.getLsbD i = false := by
      change mask.toNat.testBit i = false
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) (by omega))
    have _ := hm
    simp [hzero]

theorem bv_toNat_shiftLeft_nat {w : Nat} (x : BitVec w) (k : Nat) :
    (x <<< k).toNat = (x.toNat * 2 ^ k) % 2 ^ w := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem bv_toNat_ushiftRight_nat {w : Nat} (x : BitVec w) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv_shiftLeft_bv_eq {w v : Nat} (x : BitVec w) (s : BitVec v) :
    x <<< s = x <<< s.toNat :=
  BitVec.shiftLeft_eq'

theorem bv_ushiftRight_bv_eq {w v : Nat} (x : BitVec w) (s : BitVec v) :
    x >>> s = x >>> s.toNat :=
  BitVec.ushiftRight_eq' x s

theorem evalOvfPred_addU (w : W) (a b : BitVec w.bits) :
    evalOvfPred .addU w a b = decide (2 ^ w.bits ≤ a.toNat + b.toNat) := rfl

theorem evalOvfPred_subU (w : W) (a b : BitVec w.bits) :
    evalOvfPred .subU w a b = decide (a.toNat < b.toNat) := rfl

theorem evalOvfPred_addS (w : W) (a b : BitVec w.bits) :
    evalOvfPred .addS w a b =
      decide (a.toInt + b.toInt < -((2 ^ (w.bits - 1) : Nat) : Int) ∨
        ((2 ^ (w.bits - 1) : Nat) : Int) ≤ a.toInt + b.toInt) := rfl

theorem evalOvfPred_subS (w : W) (a b : BitVec w.bits) :
    evalOvfPred .subS w a b =
      decide (a.toInt - b.toInt < -((2 ^ (w.bits - 1) : Nat) : Int) ∨
        ((2 ^ (w.bits - 1) : Nat) : Int) ≤ a.toInt - b.toInt) := rfl

theorem evalOvfPred_negS (w : W) (a b : BitVec w.bits) :
    evalOvfPred .negS w a b =
      decide (a.toInt = -((2 ^ (w.bits - 1) : Nat) : Int)) := rfl

theorem evalOvfPred_mulU (w : W) (a b : BitVec w.bits) :
    evalOvfPred .mulU w a b = decide (2 ^ w.bits ≤ a.toNat * b.toNat) := rfl

theorem bv_ult_eq {w : Nat} (a b : BitVec w) : a.ult b = decide (a.toNat < b.toNat) := rfl
theorem bv_ule_eq {w : Nat} (a b : BitVec w) : a.ule b = decide (a.toNat ≤ b.toNat) := rfl
theorem bv_slt_eq {w : Nat} (a b : BitVec w) : a.slt b = decide (a.toInt < b.toInt) := rfl
theorem bv_sle_eq {w : Nat} (a b : BitVec w) : a.sle b = decide (a.toInt ≤ b.toInt) := rfl

theorem bool_and_eq_true (a b : Bool) : ((a && b) = true) ↔ (a = true ∧ b = true) := by simp
theorem bool_and_eq_false (a b : Bool) : ((a && b) = false) ↔ (a = false ∨ b = false) := Bool.and_eq_false_iff
theorem bool_or_eq_true (a b : Bool) : ((a || b) = true) ↔ (a = true ∨ b = true) := by simp
theorem bool_or_eq_false (a b : Bool) : ((a || b) = false) ↔ (a = false ∧ b = false) := Bool.or_eq_false_iff
theorem bool_not_eq_true (a : Bool) : ((!a) = true) ↔ (a = false) := by simp
theorem bool_not_eq_false (a : Bool) : ((!a) = false) ↔ (a = true) := by simp

theorem readSlice_length_eq (bs : List (BitVec 8)) (off len : Nat) :
    (AtomSep.Pure.readSlice bs off len).length = min len (bs.length - off) := by
  simp [AtomSep.Pure.readSlice, List.length_take, List.length_drop]

theorem writeSlice_length_uncond (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    (AtomSep.Pure.writeSlice bs off patch).length =
      min off bs.length + patch.length + (bs.length - (off + patch.length)) := by
  simp [AtomSep.Pure.writeSlice]; omega

theorem envGet_cons_zero (v : ProofLib.V4.Val) (env : List ProofLib.V4.Val) :
    ProofLib.V4.envGet (v :: env) 0 = v := rfl

theorem envGet_cons_succ (v : ProofLib.V4.Val) (env : List ProofLib.V4.Val) (n : Nat) :
    ProofLib.V4.envGet (v :: env) (n + 1) = ProofLib.V4.envGet env n := rfl

theorem val_asInt_int (w : ProofLib.V4.W) (x : BitVec w.bits) :
    (ProofLib.V4.Val.int w x).asInt w = x := by
  cases w <;> rfl

theorem val_as64_int64 (x : BitVec 64) :
    (ProofLib.V4.Val.int .w64 x).as64 = x := rfl

theorem bv_toNat_ite {w : Nat} (c : Prop) [Decidable c] (a b : BitVec w) :
    (if c then a else b).toNat = if c then a.toNat else b.toNat := by
  split <;> rfl

theorem bv_toNat_if_bool {w : Nat} (b : Bool) (x y : BitVec w) :
    (if b = true then x else y).toNat = if b = true then x.toNat else y.toNat := by
  cases b <;> rfl

/-- Helper relating `bvClz.go` on `bvRbit v` to `bvCtz.go` on `v`. -/
private theorem bvClz_go_bvRbit_eq_bvCtz_go {n : Nat} (v : BitVec n) :
    ∀ k : Nat, k ≤ n → bvClz.go (bvRbit v) k = bvCtz.go v (n - k) k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bvClz.go, bvCtz.go]
    have hlt : k < n := by omega
    rw [bvRbit_getLsbD v hlt]
    have hidx : n - 1 - k = n - (k + 1) := by omega
    rw [hidx]
    split
    · rfl
    · have hnext : n - (k + 1) + 1 = n - k := by omega
      rw [hnext]
      exact ih (by omega)

/-- Bit-reverse followed by count-leading-zeros equals count-trailing-zeros. -/
@[bv_norm]
theorem bvClz_bvRbit_eq_bvCtz {n : Nat} (v : BitVec n) :
    bvClz (bvRbit v) = bvCtz v := by
  simpa [bvClz, bvCtz, Nat.sub_self] using bvClz_go_bvRbit_eq_bvCtz_go v n (Nat.le_refl n)

/-- Count-trailing-zeros of bit-reverse equals count-leading-zeros. -/
@[bv_norm]
theorem bvCtz_bvRbit_eq_bvClz {n : Nat} (v : BitVec n) :
    bvCtz (bvRbit v) = bvClz v := by
  rw [← bvClz_bvRbit_eq_bvCtz (bvRbit v), bvRbit_bvRbit]

@[bv_norm]
theorem bvRbit_bvRbit_norm {n : Nat} (v : BitVec n) : bvRbit (bvRbit v) = v :=
  bvRbit_bvRbit v

@[bv_norm]
theorem bvBswap_bvBswap_norm (w : W) (v : BitVec w.bits) : bvBswap w (bvBswap w v) = v :=
  bvBswap_bvBswap w v

@[bv_norm]
theorem bvClz_zero_norm (n : Nat) : bvClz (BitVec.ofNat n 0) = n :=
  bvClz_zero n

@[bv_norm]
theorem bvCtz_zero_norm (n : Nat) : bvCtz (BitVec.ofNat n 0) = n :=
  bvCtz_zero n

@[bv_norm]
theorem bvRbit_zero_norm (n : Nat) : bvRbit (BitVec.ofNat n 0) = BitVec.ofNat n 0 :=
  bvRbit_zero n

attribute [bv_nat_simp]
  evalOvfPred_addU evalOvfPred_subU evalOvfPred_addS evalOvfPred_subS
  evalOvfPred_negS evalOvfPred_mulU
  w_bits_w8 w_bits_w16 w_bits_w32 w_bits_w64
  memW_bytes_w8 memW_bytes_w16 memW_bytes_w32 memW_bytes_w64 memW_bytes_w128
  bv_ult_eq bv_ule_eq bv_slt_eq bv_sle_eq
  bool_and_eq_true bool_and_eq_false bool_or_eq_true bool_or_eq_false
  bool_not_eq_true bool_not_eq_false
  beq_iff_eq bne_iff_ne beq_eq_false_iff_ne bne_eq_false_iff_eq
  decide_eq_true_eq decide_eq_false_iff_not
  BitVec.lt_def BitVec.le_def BitVec.msb_eq_decide BitVec.toNat_not
  bv_ne_iff_toNat_ne bv_eq_iff_toNat_eq
  bv_shiftLeft_bv_eq bv_ushiftRight_bv_eq
  zext64_trunc32_and_one setWidth64_setWidth32_and_one
  zext64_trunc8_and_one setWidth64_setWidth8_and_one
  bv_toNat_and_one_64 bv_toNat_and_one_32 bv_toNat_and_one_8
  bv_toNat_and_0x7f_64 bv_toNat_and_0xff_64 bv_toNat_and_0xff_32
  bv_toNat_and_0xffff_64 bv_toNat_and_0xffffffff_64
  BitVec.toInt_eq_toNat_cond
  AtomSep.BV.bv_toNat_add AtomSep.BV.bv_toNat_sub
  AtomSep.BV.bv_toNat_mul AtomSep.BV.bv_toNat_ofNat
  bv_toNat_ofNat_inst bv_toNat_neg
  bv_toNat_zeroExtend bv_toNat_truncate bv_toNat_setWidth
  bv_toNat_shiftLeft_nat bv_toNat_ushiftRight_nat bv_toNat_ite
  pow2_7 pow2_8 pow2_15 pow2_16 pow2_31 pow2_32 pow2_63 pow2_64 pow2_128
  Nat.add_mod_mod Nat.mod_add_mod Nat.mod_mod
  mod_128_64 mod_64_128 mod_64_32 mod_32_64 mod_64_16 mod_16_64
  mod_64_8 mod_8_64 mod_32_16 mod_16_32 mod_32_8 mod_8_32 mod_16_8 mod_8_16
  ProofLib.V4.Val.encodeLE_length
  AtomSep.Pure.leBytes16_length AtomSep.Pure.leBytes32_length
  AtomSep.Pure.leBytes64_length AtomSep.Pure.leBytes128_length
  readSlice_length_eq writeSlice_length_uncond AtomSep.Pure.writeSlice_length
  envGet_cons_zero envGet_cons_succ val_asInt_int val_as64_int64
  List.length_nil List.length_cons List.length_append
  List.length_take List.length_drop List.length_set
  List.length_replicate List.length_map List.length_reverse List.length_dropLast
  ne_eq Classical.not_not Nat.not_lt Nat.not_le Int.not_lt Int.not_le
  ite_true ite_false

end ProofLib.Core.Auto.BvNat

end

public meta section

namespace ProofLib.Core.Auto

open Lean Meta Elab Tactic

/-! ## 4. Fast `Nat` / `BitVec 64` Literal & Affine Pointer Helpers -/

private def two64 : Nat := 18446744073709551616
private def two63 : Nat := 9223372036854775808

/-- Evaluate a simple closed `Nat` arithmetic expression (`lit`, `OfNat.ofNat`, `+`, `-`, `*`,
    `^` for small exponents, `Nat.succ`, `Nat.zero`, `MemW.bytes`, `W.bits`) without `whnf`. -/
partial def evalFastNat? (e : Expr) (fuel : Nat := 16) : Option Nat :=
  if fuel == 0 then none
  else
    let e := e.consumeMData
    match e with
    | .lit (.natVal n) => some n
    | _ =>
      if e.isConstOf ``Nat.zero then some 0
      else if e.isAppOfArity ``Nat.succ 1 then
        (evalFastNat? (e.getArg! 0) (fuel - 1)).map (· + 1)
      else if e.isAppOfArity ``OfNat.ofNat 3 then
        if (e.getArg! 0).consumeMData.isConstOf ``Nat then
          evalFastNat? (e.getArg! 1) (fuel - 1)
        else none
      else if e.isAppOfArity ``HAdd.hAdd 6 then
        match evalFastNat? (e.getArg! 4) (fuel - 1), evalFastNat? (e.getArg! 5) (fuel - 1) with
        | some a, some b => some (a + b)
        | _, _ => none
      else if e.isAppOfArity ``Nat.add 2 then
        match evalFastNat? (e.getArg! 0) (fuel - 1), evalFastNat? (e.getArg! 1) (fuel - 1) with
        | some a, some b => some (a + b)
        | _, _ => none
      else if e.isAppOfArity ``HSub.hSub 6 then
        match evalFastNat? (e.getArg! 4) (fuel - 1), evalFastNat? (e.getArg! 5) (fuel - 1) with
        | some a, some b => some (a - b)
        | _, _ => none
      else if e.isAppOfArity ``Nat.sub 2 then
        match evalFastNat? (e.getArg! 0) (fuel - 1), evalFastNat? (e.getArg! 1) (fuel - 1) with
        | some a, some b => some (a - b)
        | _, _ => none
      else if e.isAppOfArity ``HMul.hMul 6 then
        match evalFastNat? (e.getArg! 4) (fuel - 1), evalFastNat? (e.getArg! 5) (fuel - 1) with
        | some a, some b => some (a * b)
        | _, _ => none
      else if e.isAppOfArity ``HPow.hPow 6 then
        match evalFastNat? (e.getArg! 4) (fuel - 1), evalFastNat? (e.getArg! 5) (fuel - 1) with
        | some a, some b => if b ≤ 128 && a ≤ 256 then some (a ^ b) else none
        | _, _ => none
      else if e.isAppOfArity ``ProofLib.V4.MemW.bytes 1 then
        match (e.getArg! 0).consumeMData.constName? with
        | some ``ProofLib.V4.MemW.w8 => some 1
        | some ``ProofLib.V4.MemW.w16 => some 2
        | some ``ProofLib.V4.MemW.w32 => some 4
        | some ``ProofLib.V4.MemW.w64 => some 8
        | some ``ProofLib.V4.MemW.w128 => some 16
        | _ => none
      else if e.isAppOfArity ``ProofLib.V4.W.bits 1 then
        match (e.getArg! 0).consumeMData.constName? with
        | some ``ProofLib.V4.W.w8 => some 8
        | some ``ProofLib.V4.W.w16 => some 16
        | some ``ProofLib.V4.W.w32 => some 32
        | some ``ProofLib.V4.W.w64 => some 64
        | _ => none
      else none

/-- Extract a constant `BitVec 64` value reduced modulo `2 ^ 64` without `whnf`. -/
partial def evalFastBv64Const? (e : Expr) (fuel : Nat := 12) : Option Nat :=
  if fuel == 0 then none
  else
    let e := e.consumeMData
    if e.isAppOfArity ``BitVec.ofNat 2 then
      if evalFastNat? (e.getArg! 0) == some 64 then
        (evalFastNat? (e.getArg! 1)).map (· % two64)
      else none
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      let ty := (e.getArg! 0).consumeMData
      if ty.isAppOfArity ``BitVec 1 && evalFastNat? (ty.getArg! 0) == some 64 then
        (evalFastNat? (e.getArg! 1)).map (· % two64)
      else none
    else if e.isAppOfArity ``BitVec.ofNatLT 3 then
      if evalFastNat? (e.getArg! 0) == some 64 then
        (evalFastNat? (e.getArg! 1)).map (· % two64)
      else none
    else if e.isAppOfArity ``Neg.neg 3 then
      (evalFastBv64Const? (e.getArg! 2) (fuel - 1)).map fun k => (two64 - k % two64) % two64
    else if e.isAppOfArity ``BitVec.ofInt 2 then
      if evalFastNat? (e.getArg! 0) == some 64 then
        let i := (e.getArg! 1).consumeMData
        if i.isAppOfArity ``Int.ofNat 1 then
          (evalFastNat? (i.getArg! 0)).map (· % two64)
        else if i.isAppOfArity ``Int.negSucc 1 then
          (evalFastNat? (i.getArg! 0)).map fun k => (two64 - ((k + 1) % two64)) % two64
        else if i.isAppOfArity ``Neg.neg 3 then
          let inner := (i.getArg! 2).consumeMData
          if inner.isAppOfArity ``OfNat.ofNat 3 then
            (evalFastNat? (inner.getArg! 1)).map fun k => (two64 - (k % two64)) % two64
          else none
        else none
      else none
    else none

/-- Build `BitVec.ofNat 64 n` for a `Nat` expression `n`. -/
def mkBv64OfNat (n : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) n

/-- Build a canonical `BitVec 64` literal `k#64` (`BitVec.ofNat 64 k`). -/
def mkBv64Const (k : Nat) : Expr :=
  mkBv64OfNat (mkNatLit (k % two64))

/-- Build `BitVec 64` type. -/
def bv64Type : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)

/-- Build `a + b` at `BitVec 64` using `mkAppM`. -/
def mkBv64Add (a b : Expr) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[a, b]

/-- Build `a + b` at `Nat`, folding literals when both are constant or one is `0`. -/
def mkNatAddSmart (a b : Expr) : MetaM Expr := do
  match evalFastNat? a, evalFastNat? b with
  | some ka, some kb => return mkNatLit (ka + kb)
  | some 0, _ => return b
  | _, some 0 => return a
  | _, _ => mkAppM ``HAdd.hAdd #[a, b]

/-- Flatten a `Nat` addition tree into `(symTerms, constSum)`. -/
private partial def flattenNatAdd (e : Expr) : Array Expr × Nat :=
  let e := e.consumeMData
  if let some k := evalFastNat? e then (#[], k)
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    let (s1, c1) := flattenNatAdd (e.getArg! 4)
    let (s2, c2) := flattenNatAdd (e.getArg! 5)
    (s1 ++ s2, c1 + c2)
  else if e.isAppOfArity ``Nat.add 2 then
    let (s1, c1) := flattenNatAdd (e.getArg! 0)
    let (s2, c2) := flattenNatAdd (e.getArg! 1)
    (s1 ++ s2, c1 + c2)
  else if e.isAppOfArity ``Nat.succ 1 then
    let (s1, c1) := flattenNatAdd (e.getArg! 0)
    (s1, c1 + 1)
  else (#[e], 0)

/-- Rebuild a clean `Nat` sum from `(symTerms, constSum)`. -/
private def rebuildNatSum (syms : Array Expr) (c : Nat) : MetaM Expr := do
  if syms.isEmpty then return mkNatLit c
  let mut acc := syms[0]!
  for i in [1:syms.size] do
    acc ← mkAppM ``HAdd.hAdd #[acc, syms[i]!]
  if c == 0 then return acc
  mkAppM ``HAdd.hAdd #[acc, mkNatLit c]

/-- Build a simplified `Nat` expression propositionally equal to `a - b` (cancelling matching
    additive constants and identical symbolic summands, e.g. `(56 + k + 1) - 56 ↦ k + 1` and
    `(k + 1) - k ↦ 1`). -/
def mkNatSubSmart (a b : Expr) : MetaM Expr := do
  match evalFastNat? a, evalFastNat? b with
  | some ka, some kb => return mkNatLit (ka - kb)
  | _, some 0 => return a
  | _, _ =>
    let (sa, ca) := flattenNatAdd a
    let (sb, cb) := flattenNatAdd b
    let mut remA := sa.toList
    let mut remB : Array Expr := #[]
    let mut cancelled := false
    for t in sb do
      match remA.findIdx? (· == t) with
      | some idx =>
        remA := remA.eraseIdx idx
        cancelled := true
      | none =>
        remB := remB.push t
    let minC := min ca cb
    if minC > 0 then cancelled := true
    let ca' := ca - minC
    let cb' := cb - minC
    if !cancelled then
      mkAppM ``HSub.hSub #[a, b]
    else if remB.isEmpty && cb' == 0 then
      rebuildNatSum remA.toArray ca'
    else
      let lhs ← rebuildNatSum remA.toArray ca'
      let rhs ← rebuildNatSum remB cb'
      mkAppM ``HSub.hSub #[lhs, rhs]

/-- Syntactic decomposition of a `BitVec 64` pointer into additive/subtractive symbolic atoms
    (either raw `BitVec 64` atoms or `BitVec.ofNat 64 n` `Nat` atoms) plus a constant mod `2^64`. -/
structure AffineBv64 where
  /-- Signed raw `BitVec 64` atoms `(isPos, bvExpr)`. -/
  bvTerms : Array (Bool × Expr) := #[]
  /-- Signed `Nat` atoms `(isPos, natExpr)` originating from `BitVec.ofNat 64 n`. -/
  natTerms : Array (Bool × Expr) := #[]
  /-- Constant offset reduced modulo `2 ^ 64`. -/
  constMod : Nat := 0
  deriving Inhabited

private def addMod64 (a b : Nat) : Nat := (a + b) % two64
private def subMod64 (a b : Nat) : Nat := (a + (two64 - b % two64)) % two64

private partial def parseNatIntoAffine (pos : Bool) (n : Expr) (acc : AffineBv64) : AffineBv64 :=
  let n := n.consumeMData
  if let some k := evalFastNat? n then
    { acc with constMod := if pos then addMod64 acc.constMod k else subMod64 acc.constMod k }
  else if n.isAppOfArity ``HAdd.hAdd 6 then
    parseNatIntoAffine pos (n.getArg! 5) (parseNatIntoAffine pos (n.getArg! 4) acc)
  else if n.isAppOfArity ``Nat.add 2 then
    parseNatIntoAffine pos (n.getArg! 1) (parseNatIntoAffine pos (n.getArg! 0) acc)
  else if n.isAppOfArity ``Nat.succ 1 then
    let acc := parseNatIntoAffine pos (n.getArg! 0) acc
    { acc with constMod := if pos then addMod64 acc.constMod 1 else subMod64 acc.constMod 1 }
  else
    { acc with natTerms := acc.natTerms.push (pos, n) }

private partial def parseAffineAux (pos : Bool) (e : Expr) (acc : AffineBv64) : AffineBv64 :=
  let e := e.consumeMData
  if let some k := evalFastBv64Const? e then
    { acc with constMod := if pos then addMod64 acc.constMod k else subMod64 acc.constMod k }
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    parseAffineAux pos (e.getArg! 5) (parseAffineAux pos (e.getArg! 4) acc)
  else if e.isAppOfArity ``HSub.hSub 6 then
    parseAffineAux (!pos) (e.getArg! 5) (parseAffineAux pos (e.getArg! 4) acc)
  else if e.isAppOfArity ``Neg.neg 3 then
    parseAffineAux (!pos) (e.getArg! 2) acc
  else if e.isAppOfArity ``BitVec.ofNat 2 && evalFastNat? (e.getArg! 0) == some 64 then
    parseNatIntoAffine pos (e.getArg! 1) acc
  else
    { acc with bvTerms := acc.bvTerms.push (pos, e) }

/-- Cancel opposite-signed syntactically identical atoms in a signed array. -/
private def cancelSigned (xs : Array (Bool × Expr)) : Array (Bool × Expr) := Id.run do
  let mut out : Array (Bool × Expr) := #[]
  for (pos, e) in xs do
    match out.findIdx? (fun (p, e') => p != pos && e' == e) with
    | some idx => out := out.eraseIdx! idx
    | none => out := out.push (pos, e)
  return out

/-- Parse a `BitVec 64` pointer expression into canonical syntactic `AffineBv64` form (no `whnf`). -/
def parseAffineBv64 (e : Expr) : AffineBv64 :=
  let raw := parseAffineAux true e {}
  { bvTerms := cancelSigned raw.bvTerms
    natTerms := cancelSigned raw.natTerms
    constMod := raw.constMod % two64 }

/-- Syntactic root pointer of `e` (first positive `bvTerm`, if any), used for fast candidate
    bucketing before invoking `bv_nat`. -/
def affineRoot? (a : AffineBv64) : Option Expr :=
  (a.bvTerms.find? (·.1)).map (·.2)

/-- Cancel opposite-signed atoms up to reducible definitional equality (handles `ab 0` vs
    `ab (OfNat.ofNat 0)`, `let`-bound aliases, and structure projections like `node.addr`). -/
private def cancelSignedM (xs : Array (Bool × Expr)) : MetaM (Array (Bool × Expr)) := do
  let mut out : Array (Bool × Expr) := #[]
  for (pos, e) in xs do
    let mut hit? : Option Nat := none
    for i in [:out.size] do
      let (p, e') := out[i]!
      if p != pos then
        if e' == e then hit? := some i; break
        if !e.hasExprMVar && !e'.hasExprMVar then
          let h1 := e.consumeMData.getAppFn
          let h2 := e'.consumeMData.getAppFn
          if h1 == h2 || h1.isProj || h2.isProj then
            let st ← saveState
            let ok ← try withTransparency .reducible (isDefEq e' e) catch _ => pure false
            restoreState st
            if ok then hit? := some i; break
    match hit? with
    | some idx => out := out.eraseIdx! idx
    | none => out := out.push (pos, e)
  return out

private partial def parseAffineAuxM (pos : Bool) (e0 : Expr) (acc : AffineBv64)
    (fuel : Nat := 24) : MetaM AffineBv64 := do
  let e := e0.consumeMData
  if fuel == 0 then return { acc with bvTerms := acc.bvTerms.push (pos, e) }
  if let some k := evalFastBv64Const? e then
    return { acc with constMod := if pos then addMod64 acc.constMod k else subMod64 acc.constMod k }
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    let acc1 ← parseAffineAuxM pos (e.getArg! 4) acc (fuel - 1)
    parseAffineAuxM pos (e.getArg! 5) acc1 (fuel - 1)
  else if e.isAppOfArity ``HSub.hSub 6 then
    let acc1 ← parseAffineAuxM pos (e.getArg! 4) acc (fuel - 1)
    parseAffineAuxM (!pos) (e.getArg! 5) acc1 (fuel - 1)
  else if e.isAppOfArity ``Neg.neg 3 then
    parseAffineAuxM (!pos) (e.getArg! 2) acc (fuel - 1)
  else if e.isAppOfArity ``BitVec.ofNat 2 && evalFastNat? (e.getArg! 0) == some 64 then
    let n ← whnfR (e.getArg! 1)
    return parseNatIntoAffine pos n acc
  else
    -- Unfold local `let`-bound `FVar`s and reducible structure projections (`node.addr`, `sent`).
    let eW ← whnfR e
    if eW != e then
      parseAffineAuxM pos eW acc (fuel - 1)
    else
      return { acc with bvTerms := acc.bvTerms.push (pos, e) }

/-- `MetaM` version of `parseAffineBv64` that unfolds local `let`s and reducible projections
    and cancels atoms modulo reducible `isDefEq`. -/
def parseAffineBv64M (e : Expr) : MetaM AffineBv64 := do
  let raw ← parseAffineAuxM true e {}
  return {
    bvTerms := ← cancelSignedM raw.bvTerms
    natTerms := ← cancelSignedM raw.natTerms
    constMod := raw.constMod % two64
  }

/-- Return `true` when `l = r` is merely an alignment/mask congruence (`x % k = c` or `x &&& k = c`
    with constant `c`) or a `Bool`-encoded disequality (`(a == b) = false`, `(a != b) = true`),
    which cannot link two distinct pointer bases into an equality. -/
private def isNonLinkingEq (α l r : Expr) : Bool :=
  let l := l.consumeMData
  let r := r.consumeMData
  let isModOrMaskConst (a b : Expr) : Bool :=
    !b.hasFVar &&
    ((a.isAppOfArity ``HMod.hMod 6 && !(a.getArg! 5).hasFVar) ||
     (a.isAppOfArity ``HAnd.hAnd 6 && !(a.getArg! 5).hasFVar))
  if isModOrMaskConst l r || isModOrMaskConst r l then true
  else if α.consumeMData.isConstOf ``Bool then
    let isDiseq (b : Expr) (val : Bool) : Bool :=
      if b.isAppOfArity ``BEq.beq 4 then !val
      else if b.isAppOfArity ``bne 4 then val
      else if b.isAppOfArity ``ProofLib.V4.evalCmpPred 4 then
        let pred := (b.getArg! 0).consumeMData
        (pred.isConstOf ``ProofLib.V4.CmpPred.eq && !val) ||
        (pred.isConstOf ``ProofLib.V4.CmpPred.ne && val)
      else false
    if r.isConstOf ``Bool.true then isDiseq l true
    else if r.isConstOf ``Bool.false then isDiseq l false
    else if l.isConstOf ``Bool.true then isDiseq r true
    else if l.isConstOf ``Bool.false then isDiseq r false
    else false
  else false

/-- Collect `FVarId`s occurring in equality-like (`=`, `==`, `!=`, two-sided `≤`/`<`, or `≤ 0`/`< 1`)
    leaves of a `Prop` expression (peeling `And`), ignoring alignment/mask congruences such as
    `p.toNat % 8 = 0` and `Bool`-encoded disequalities. -/
private partial def collectEqLikeFVars (ty : Expr) (acc : CollectFVars.State) (depth : Nat := 12) :
    CollectFVars.State :=
  let t := ty.consumeMData
  if depth > 0 && t.isAppOfArity ``And 2 then
    collectEqLikeFVars (t.getArg! 1) (collectEqLikeFVars (t.getArg! 0) acc (depth - 1)) (depth - 1)
  else if t.isAppOfArity ``Eq 3 then
    if isNonLinkingEq (t.getArg! 0) (t.getArg! 1) (t.getArg! 2) then acc
    else collectFVars acc t
  else if t.isAppOfArity ``LE.le 4 then
    let l := t.getArg! 2; let r := t.getArg! 3
    if (l.hasFVar && r.hasFVar) || evalFastNat? r == some 0 then
      collectFVars acc t
    else acc
  else if t.isAppOfArity ``LT.lt 4 then
    let l := t.getArg! 2; let r := t.getArg! 3
    if (l.hasFVar && r.hasFVar) || evalFastNat? r == some 1 then
      collectFVars acc t
    else acc
  else if t.isAppOfArity ``Not 1 then
    let inner := (t.getArg! 0).consumeMData
    if inner.isAppOfArity ``Eq 3 then
      -- `¬ (b = true)` can encode `x == y` / `x != y`
      if (inner.getArg! 0).consumeMData.isConstOf ``Bool then
        collectFVars acc inner
      else acc
    else acc
  else acc

/-- Fast heuristic filter before invoking `bv_nat` in `proveBv64Eq?`: returns `false` when an
    uncancelled `bvTerm` is a bare `FVar` (or `FVar`-headed call such as `ab 0`) that appears
    nowhere else in `db`/`dn` and in no equality-like hypothesis in `LCtx`. -/
private def possiblyEqByCtx (db dn : Array (Bool × Expr)) : MetaM Bool := do
  let mut isolated : Array FVarId := #[]
  for i in [:db.size] do
    let e := db[i]!.2.consumeMData
    let fn := e.getAppFn.consumeMData
    if fn.isFVar then
      let fv := fn.fvarId!
      let mut elsewhere := false
      for j in [:db.size] do
        if j != i && db[j]!.2.containsFVar fv then elsewhere := true; break
      if !elsewhere then
        for (_, ne) in dn do
          if ne.containsFVar fv then elsewhere := true; break
      if !elsewhere then isolated := isolated.push fv
  if isolated.isEmpty then return true
  let mut eqSt : CollectFVars.State := {}
  let mut lets : Array (FVarId × Expr) := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    if decl.isLet then
      if let some v := decl.value? then
        if !isHeavyNonPureType decl.type then
          lets := lets.push (decl.fvarId, v)
      continue
    if isHeavyNonPureType decl.type then continue
    let ty := (← instantiateMVars decl.type).consumeMData
    if ty.isConstOf ``False then return true
    eqSt := collectEqLikeFVars ty eqSt
  -- Propagate through `let`-bound aliases ONLY when the `let` variable itself appears in `eqSt`.
  for (lfv, v) in lets.reverse do
    if eqSt.fvarSet.contains lfv then
      eqSt := collectFVars eqSt v
  return isolated.all eqSt.fvarSet.contains

/-- Return `true` when `ty` is an arithmetic / `Bool` / `BitVec` / `List`-length `Prop` that
    `bv_nat` + `omega` can actually use (excludes `∀`, `∃`, `↔`, `∈`, `Nodup`, and opaque user
    predicates so `simp ... at *` never wastes heartbeats on them). -/
private partial def isArithProp (ty : Expr) (depth : Nat := 8) : Bool :=
  let t := ty.consumeMData
  if t.isConstOf ``False || t.isConstOf ``True then true
  else if t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 ||
          t.isAppOfArity ``GE.ge 4 || t.isAppOfArity ``GT.gt 4 ||
          t.isAppOfArity ``Dvd.dvd 4 then true
  else if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 then
    let α := (t.getArg! 0).consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int || α.isConstOf ``Bool ||
    α.isAppOfArity ``BitVec 1 || α.isAppOfArity ``Fin 1 ||
    α.isConstOf ``UInt8 || α.isConstOf ``UInt16 || α.isConstOf ``UInt32 || α.isConstOf ``UInt64 ||
    α.isConstOf ``USize || α.isConstOf ``ByteArray
  else if depth > 0 && t.isAppOfArity ``Not 1 then
    isArithProp (t.getArg! 0) (depth - 1)
  else if depth > 0 && (t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2) then
    isArithProp (t.getArg! 0) (depth - 1) || isArithProp (t.getArg! 1) (depth - 1)
  else false

/-- Clear `Prop` hypotheses that `bv_nat` / `omega` cannot exploit. When `dropHeavyBitwise` is
    `true` (linear/affine targets), also clears hypotheses containing nonlinear bitwise ops. -/
private def clearNonArithHyps (mvarId : MVarId) (dropHeavyBitwise : Bool := false) :
    MetaM MVarId := mvarId.withContext do
  let mut toClear : Array FVarId := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← instantiateMVars decl.type
    if !isArithProp ty || (dropHeavyBitwise && hasHeavyBitwiseOp ty) then
      if ← isProp ty then
        toClear := toClear.push decl.fvarId
  if toClear.isEmpty then return mvarId
  mvarId.tryClearMany toClear

/-- Unfold small local `let`-bound `FVar`s in `mvarId`'s target (e.g. `node.addr`, `sent`,
    `xs'`) so relevance pruning and `simp` see the underlying variables. -/
private def zetaSmallLetsInTarget (mvarId : MVarId) (fuel : Nat := 4) : MetaM MVarId :=
  mvarId.withContext do
    let lctx ← getLCtx
    let tgt0 ← instantiateMVars (← mvarId.getType)
    let mut cur := tgt0
    for _ in [:fuel] do
      let next := cur.replace fun e =>
        match e with
        | .fvar fv =>
          match lctx.find? fv with
          | some d =>
            match d.value? with
            | some v => if v.approxDepth < 10 && !isHeavyNonPureType d.type then some v else none
            | none => none
          | none => none
        | _ => none
      if next == cur then break
      cur := next
    if cur == tgt0 then return mvarId
    try mvarId.replaceTargetDefEq cur catch _ => return mvarId

/-- Return `true` when `a` and `b` are syntactically `same_terms + k1` and `same_terms + k2`
    with `k1 ≠ k2 (mod 2^64)` — hence guaranteed unequal. -/
def definitelyNeqAffine (a b : AffineBv64) : Bool :=
  let db := cancelSigned (a.bvTerms ++ b.bvTerms.map (fun (p, e) => (!p, e)))
  let dn := cancelSigned (a.natTerms ++ b.natTerms.map (fun (p, e) => (!p, e)))
  db.isEmpty && dn.isEmpty && a.constMod != b.constMod

/-- Return `some k` when `a - b` is syntactically a pure constant `k (mod 2^64)`. -/
def affineConstDiff? (a b : AffineBv64) : Option Nat :=
  let db := cancelSigned (a.bvTerms ++ b.bvTerms.map (fun (p, e) => (!p, e)))
  let dn := cancelSigned (a.natTerms ++ b.natTerms.map (fun (p, e) => (!p, e)))
  if db.isEmpty && dn.isEmpty then some (subMod64 a.constMod b.constMod) else none

/-! ## 5. `bv_nat` and `v5_bv_solve` Core -/

/-- Collect `BitVec.toNat x` atoms (for concrete widths `8, 16, 32, 64`) occurring in `e`. -/
private partial def collectBvToNatAtoms (e : Expr) (acc : Array (Nat × Expr)) :
    Array (Nat × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w? := evalFastNat? (e.getArg! 0)
    let x := e.getArg! 1
    match w? with
    | some w =>
      if (w == 8 || w == 16 || w == 32 || w == 64) && !x.hasLooseBVars && !x.hasExprMVar then
        if acc.any (fun (_, y) => y == x) then acc else acc.push (w, x)
      else acc
    | none => acc
  else
    match e with
    | .app f a => collectBvToNatAtoms a (collectBvToNatAtoms f acc)
    | .letE _ _ v b _ => collectBvToNatAtoms b (collectBvToNatAtoms v acc)
    | .forallE _ d b _ =>
      if b.hasLooseBVar 0 then collectBvToNatAtoms d acc
      else collectBvToNatAtoms b (collectBvToNatAtoms d acc)
    | .proj _ _ s => collectBvToNatAtoms s acc
    | _ => acc

/-- Assert `x.toNat < 2^w` (with concrete `Nat` literal RHS) for every surviving `x.toNat` atom
    in `mvarId`'s goal and pure local hypotheses (capped at `32` atoms). -/
def harvestBvBounds (mvarId : MVarId) (maxAtoms : Nat := 32) : MetaM MVarId :=
  mvarId.withContext do
    let mut atoms : Array (Nat × Expr) := #[]
    atoms := collectBvToNatAtoms (← instantiateMVars (← mvarId.getType)) atoms
    for decl in (← getLCtx) do
      if decl.isImplementationDetail || decl.isLet then continue
      if atoms.size >= maxAtoms then break
      let ty ← instantiateMVars decl.type
      if !isHeavyNonPureType ty then
        atoms := collectBvToNatAtoms ty atoms
    if atoms.isEmpty then return mvarId
    let mut hyps : Array Hypothesis := #[]
    for (w, x) in atoms.toSubarray 0 (min atoms.size maxAtoms) do
      let (lem, bound) := match w with
        | 8 => (``BvNat.bv_toNat_lt_8, 256)
        | 16 => (``BvNat.bv_toNat_lt_16, 65536)
        | 32 => (``BvNat.bv_toNat_lt_32, 4294967296)
        | _ => (``BvNat.bv_toNat_lt_64, two64)
      let toNatE := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) x
      let ty ← mkAppM ``LT.lt #[toNatE, mkNatLit bound]
      let pf := mkApp (mkConst lem) x
      hyps := hyps.push { userName := `_hbv_lt, type := ty, value := pf }
    let (_, g') ← mvarId.assertHypotheses hyps
    return g'

/-- Core `bv_nat` tactic on the current main goal. Assumes a single pure `Prop` goal. -/
def bvNatCore (pruneRelevant : Bool := true) : TacticM Unit := do
  -- Peel leading `∀` / `→` binders.
  let g0 ← getMainGoal
  let tgt0 ← g0.withContext do instantiateMVars (← g0.getType)
  if tgt0.isForall then
    evalTactic (← `(tactic| intros))
    if (← getGoals).isEmpty then return
  -- Split top-level `And` goals first.
  let g1 ← getMainGoal
  let subs ← splitAndGoal g1
  if subs.isEmpty then
    setGoals []
    return
  for sg in subs do
    if ← sg.isAssigned then continue
    -- Fast path 0: `rfl` / `And`-peeling assumption.
    if ← tryFastAssumption sg then continue
    -- Fast path 1: `< 1 ms` reflective affine `BitVec` equality.
    if ← AtomSep.BV.Addr.tryCloseBvAffineEq? sg then continue
    -- Unfold small local `let`s in target before BFS pruning, then drop non-arithmetic `Prop` hyps.
    let sg ← zetaSmallLetsInTarget sg
    let sgTy ← sg.withContext do instantiateMVars (← sg.getType)
    let gp0 ← prepPureGoal sg pruneRelevant 48 4
    let gp ← if pruneRelevant then clearNonArithHyps gp0 (!hasTrueBitwiseOp sgTy) else pure gp0
    setGoals [gp]
    -- Fast path 2: try plain `omega` if no `BitVec` / `evalCmpPred` / `evalOvfPred` / `List.length`
    -- wrapper appears in the goal (avoids unnecessary `simp` on pure `Nat` goals).
    let gpTy ← gp.withContext do instantiateMVars (← gp.getType)
    let needsLower :=
      mentionsBitVec gpTy ||
      (gpTy.find? fun e =>
        match e.constName? with
        | some ``ProofLib.V4.evalCmpPred | some ``ProofLib.V4.evalOvfPred
        | some ``ProofLib.V4.evalAdc | some ``ProofLib.V4.evalAdcCarry
        | some ``ProofLib.V4.MemW.bytes | some ``ProofLib.V4.W.bits
        | some ``ProofLib.V4.Val.encodeLE | some ``List.length
        | some ``BEq.beq | some ``bne | some ``decide
        | some ``Bool.and | some ``Bool.or | some ``Bool.not => true
        | _ => false).isSome
    if !needsLower then
      if ← tryCloseWithTactic gp 12000 (evalTactic (← `(tactic| omega))) then
        continue
    -- Lower `Bool` / `evalCmpPred` / `evalOvfPred` / `BitVec` / `List.length` to `Nat`/`Int`
    -- using the pre-indexed `bv_nat_simp` and `auto_pure_simp` extensions.
    evalTactic (← `(tactic|
      simp -failIfUnchanged only [
        bv_nat_simp, auto_pure_simp,
        ProofLib.V4.evalCmpPred, ProofLib.V4.evalAdc, ProofLib.V4.evalAdcCarry
      ] at *))
    if (← getGoals).isEmpty then continue
    let g2 ← getMainGoal
    let g2 ← flattenAndHyps g2
    let g2 ← harvestBvBounds g2
    if ← tryFastAssumption g2 then continue
    setGoals [g2]
    evalTactic (← `(tactic| first | rfl | omega | (split <;> omega)))
    if !(← getGoals).isEmpty then
      throwError "bv_nat: could not close goal"
  setGoals []

/-- Try to prove `prop : Prop` using `bv_nat` under a heartbeat budget. -/
def bvNatProve? (prop : Expr) (budgetOpt : Nat := 30000) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if prop.hasExprMVar then return none
  withCappedMeta? budgetOpt do
    let mv ← mkFreshExprSyntheticOpaqueMVar prop
    let ok ← tryCloseWithTactic mv.mvarId! budgetOpt (bvNatCore true)
    if ok then return some (← instantiateMVars mv)
    return none

/-- Try to close `mvarId` using `bv_nat` (pruned first, then unpruned pure if `allowUnpruned`). -/
def tryBvNat (mvarId : MVarId) (budgetOpt : Nat := 30000) (allowUnpruned : Bool := false) :
    MetaM Bool := do
  if ← tryCloseWithTactic mvarId budgetOpt (bvNatCore true) then return true
  if allowUnpruned then
    return ← tryCloseWithTactic mvarId budgetOpt (bvNatCore false)
  return false

/-- Normalize V4/V5 bit-ops (`bvInsertBits`, `evalOvfPred`, `evalCmpPred`, `zext`/`trunc` masks,
    `BitVec` shift-by-`BitVec`) in goal and hypotheses. -/
def v5BvNormCore : TacticM Unit := do
  evalTactic (← `(tactic|
    simp -failIfUnchanged only [
      auto_pure_simp,
      ProofLib.Core.Auto.BvNat.bvInsertBits_unfold,
      ProofLib.Core.Auto.BvNat.bv_shiftLeft_bv_eq,
      ProofLib.Core.Auto.BvNat.bv_ushiftRight_bv_eq,
      ProofLib.Core.Auto.BvNat.zext64_trunc32_and_one,
      ProofLib.Core.Auto.BvNat.setWidth64_setWidth32_and_one,
      ProofLib.Core.Auto.BvNat.zext64_trunc8_and_one,
      ProofLib.Core.Auto.BvNat.setWidth64_setWidth8_and_one,
      ProofLib.V4.evalCmpPred,
      ProofLib.Core.Auto.BvNat.evalOvfPred_addU,
      ProofLib.Core.Auto.BvNat.evalOvfPred_subU,
      ProofLib.Core.Auto.BvNat.evalOvfPred_addS,
      ProofLib.Core.Auto.BvNat.evalOvfPred_subS,
      ProofLib.Core.Auto.BvNat.evalOvfPred_negS,
      ProofLib.Core.Auto.BvNat.w_bits_w8, ProofLib.Core.Auto.BvNat.w_bits_w16,
      ProofLib.Core.Auto.BvNat.w_bits_w32, ProofLib.Core.Auto.BvNat.w_bits_w64,
      AtomSep.BV.bv_toNat_ofNat,
      ProofLib.Core.Auto.BvNat.bv_toNat_ofNat_inst,
      ProofLib.Core.Auto.BvNat.pow2_8, ProofLib.Core.Auto.BvNat.pow2_16,
      ProofLib.Core.Auto.BvNat.pow2_32, ProofLib.Core.Auto.BvNat.pow2_64,
      bv_norm
    ] at *))

/-- Tiered V5 `BitVec` + `Nat` solver: `bv_nat` → `v5_bv_norm` + `bv_solve_fast` →
    (when `useSmt`) pruned `bv_smt` → `bv_solve`. Pass `skipBvNat := true` when the caller has
    already attempted `tryBvNat` on the same goal. -/
def v5BvSolveCore (useSmt : Bool := true) (skipBvNat : Bool := false) : TacticM Unit := do
  let g ← getMainGoal
  if !skipBvNat then
    if ← tryBvNat g 30000 (allowUnpruned := useSmt) then
      setGoals []
      return
  let okFast ← tryCloseWithTactic g 60000 do
    let g1 ← prepPureGoal (← getMainGoal) true 32 4
    setGoals [g1]
    v5BvNormCore
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| first | rfl | assumption | bv_solve_fast))
  if okFast then
    setGoals []
    return
  if useSmt then
    let okSmt ← tryCloseWithTactic g 80000 do
      let g1 ← prepPureGoal (← getMainGoal) true 32 4
      setGoals [g1]
      v5BvNormCore
      if (← getGoals).isEmpty then return
      ProofLib.BV.BvSmt.bvSmtGoal (← getMainGoal) (some 1500)
      setGoals []
    if okSmt then
      setGoals []
      return
    let okFull ← tryCloseWithTactic g 120000 do
      let g1 ← prepPureGoal (← getMainGoal) true 32 4
      setGoals [g1]
      v5BvNormCore
      if (← getGoals).isEmpty then return
      AtomSep.BV.bvSolveCore (useSat := true)
    if okFull then
      setGoals []
      return
  throwError "v5_bv_solve: could not close goal"

/-! ## 6. Fast `BitVec 64` Equality, Offset Resolution, & Canonicalization -/

/-- Prove `a = b` for `a, b : BitVec 64` in tiered fashion:
    - Tier 0: syntactic / reducible `rfl`
    - Tier 1: `< 1 ms` reflective affine `BitVec` equality (`tryCloseBvAffineEq?`)
    - Tier 2 (if `allowCtx`): `bv_nat` (uses `LCtx` equalities/bounds, skipping guaranteed-unequal
      same-base distinct-constant pairs). -/
def proveBv64Eq? (a b : Expr) (allowCtx : Bool := true) (budgetOpt : Nat := 20000) :
    MetaM (Option Expr) := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a == b then return some (← mkEqRefl a)
  if a.hasExprMVar || b.hasExprMVar then
    let st ← saveState
    if ← (try withTransparency .reducible (isDefEq a b) catch _ => pure false) then
      return some (← mkEqRefl a)
    restoreState st
    return none
  let st0 ← saveState
  if ← (try withTransparency .reducible (isDefEq a b) catch _ => pure false) then
    return some (← mkEqRefl a)
  restoreState st0
  let aa ← parseAffineBv64M a
  let ab ← parseAffineBv64M b
  let db ← cancelSignedM (aa.bvTerms ++ ab.bvTerms.map (fun (p, e) => (!p, e)))
  let dn ← cancelSignedM (aa.natTerms ++ ab.natTerms.map (fun (p, e) => (!p, e)))
  if db.isEmpty && dn.isEmpty && aa.constMod != ab.constMod then return none
  let eqTy ← mkEq a b
  -- Tier 1: reflective affine equality (zero `LCtx`).
  if let some pf ← withCappedMeta? 8000 (do
      let mv ← mkFreshExprSyntheticOpaqueMVar eqTy
      if ← AtomSep.BV.Addr.tryCloseBvAffineEq? mv.mvarId! then
        return some (← instantiateMVars mv)
      return none) then
    return some pf
  if !allowCtx then return none
  -- Skip `bv_nat` immediately on unrelated pointer bases with no linking `LCtx` equality.
  if !(← possiblyEqByCtx db dn) then return none
  -- Tier 2: `bv_nat` using local context equalities/bounds.
  bvNatProve? eqTy budgetOpt

/-- Fast `O(1)` proof of `bs.length = k` for scalar `leBytes*` and `Val.encodeLE` lists. -/
private def fastListLenProof? (e : Expr) : Option (Nat × Expr) :=
  let eC := e.consumeMData
  if !eC.isAppOfArity ``List.length 2 then none
  else
    let bs := (eC.getArg! 1).consumeMData
    if bs.isAppOfArity ``AsmCore.leBytes16 1 then
      some (2, mkApp (mkConst ``AtomSep.Pure.leBytes16_length) (bs.getArg! 0))
    else if bs.isAppOfArity ``AsmCore.leBytes32 1 then
      some (4, mkApp (mkConst ``AtomSep.Pure.leBytes32_length) (bs.getArg! 0))
    else if bs.isAppOfArity ``AsmCore.leBytes64 1 then
      some (8, mkApp (mkConst ``AtomSep.Pure.leBytes64_length) (bs.getArg! 0))
    else if bs.isAppOfArity ``AsmCore.leBytes128 1 then
      some (16, mkApp (mkConst ``AtomSep.Pure.leBytes128_length) (bs.getArg! 0))
    else if bs.isAppOfArity ``ProofLib.V4.Val.encodeLE 2 then
      match evalFastNat? (mkApp (mkConst ``ProofLib.V4.MemW.bytes) (bs.getArg! 0)) with
      | some k => some (k, mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE_length) (bs.getArg! 0) (bs.getArg! 1))
      | none => none
    else none

/-- Peel outer length-preserving byte-buffer updates (`List.set`, `AtomSep.Pure.writeSlice`) inside
    `bs.length`, returning `(bsBase.length, h : bs.length = bsBase.length)` in `O(k)` without
    unfolding `writeSlice` or triggering exponential `take`/`drop` expansion. -/
private partial def peelListLenUpdates? (bs : Expr)
    (proveProp : Expr → MetaM (Option Expr)) (fuel : Nat := 32) :
    MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  let bsC := bs.consumeMData
  if bsC.isAppOfArity ``List.set 4 then
    let α := bsC.getArg! 0
    let inner := bsC.getArg! 1
    let idx := bsC.getArg! 2
    let val := bsC.getArg! 3
    let hStep ← mkAppOptM ``List.length_set #[some α, some inner, some idx, some val]
    if let some (baseLen, hTail) ← peelListLenUpdates? inner proveProp (fuel - 1) then
      return some (baseLen, ← mkEqTrans hStep hTail)
    return some (mkApp2 (mkConst ``List.length [Level.zero]) α inner, hStep)
  if bsC.isAppOfArity ``AtomSep.Pure.writeSlice 3 then
    let inner := bsC.getArg! 0
    let off := bsC.getArg! 1
    let patch := bsC.getArg! 2
    let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
    let pLen := mkApp2 (mkConst ``List.length [Level.zero]) bv8 patch
    let iLen := mkApp2 (mkConst ``List.length [Level.zero]) bv8 inner
    let sumE ← mkAppM ``HAdd.hAdd #[off, pLen]
    let fitTy ← mkAppM ``LE.le #[sumE, iLen]
    let some hFit ← proveProp fitTy | return none
    let hStep := mkApp4 (mkConst ``AtomSep.Pure.writeSlice_length) inner off patch hFit
    if let some (baseLen, hTail) ← peelListLenUpdates? inner proveProp (fuel - 1) then
      return some (baseLen, ← mkEqTrans hStep hTail)
    return some (iLen, hStep)
  return none

/-- Prove a `Nat` equality `a = b` (or `Nat` relation `prop`) quickly. -/
partial def proveNatProp? (prop : Expr) (budgetOpt : Nat := 20000) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if prop.hasExprMVar then return none
  let peelLen (e : Expr) : MetaM (Option (Expr × Expr)) := do
    let eC := e.consumeMData
    if eC.isAppOfArity ``List.length 2 then
      peelListLenUpdates? (eC.getArg! 1) (fun p => proveNatProp? p (Nat.min budgetOpt 12000))
    else return none
  if let some (_, l, r) := prop.eq? then
    if l == r then return some (← mkEqRefl l)
    if let some (l', hL) ← peelLen l then
      if let some hSub ← proveNatProp? (← mkEq l' r) budgetOpt then
        return some (← mkEqTrans hL hSub)
    if let some (r', hR) ← peelLen r then
      if let some hSub ← proveNatProp? (← mkEq l r') budgetOpt then
        return some (← mkEqTrans hSub (← mkEqSymm hR))
    match evalFastNat? l, evalFastNat? r with
    | some kl, some kr =>
      if kl != kr then return none
      return some (← mkEqRefl l)
    | none, some kr =>
      if let some (kl, hLen) := fastListLenProof? l then
        if kl != kr then return none
        return some hLen
    | some kl, none =>
      if let some (kr, hLen) := fastListLenProof? r then
        if kl != kr then return none
        return some (← mkEqSymm hLen)
    | _, _ => pure ()
  if prop.isAppOfArity ``LE.le 4 then
    let l := prop.getArg! 2; let r := prop.getArg! 3
    if let some (r', hR) ← peelLen r then
      if let some hSub ← proveNatProp? (← mkAppM ``LE.le #[l, r']) budgetOpt then
        let mot ← withLocalDeclD `n (mkConst ``Nat) fun n => do
          mkLambdaFVars #[n] (← mkAppM ``LE.le #[l, n])
        return some (← mkEqMPR (← mkCongrArg mot hR) hSub)
    match evalFastNat? l, evalFastNat? r with
    | some kl, some kr =>
      if kl > kr then return none
      let sub0 := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0)
      let pf := mkApp3 (mkConst ``Nat.le_of_sub_eq_zero) l r sub0
      let st ← saveState
      if ← (try isDefEq (← inferType pf) prop catch _ => pure false) then
        return some pf
      restoreState st
    | some kl, none =>
      if let some (kr, _) := fastListLenProof? r then
        if kl > kr then return none
    | _, _ => pure ()
  if prop.isAppOfArity ``LT.lt 4 then
    let l := prop.getArg! 2; let r := prop.getArg! 3
    if let some (r', hR) ← peelLen r then
      if let some hSub ← proveNatProp? (← mkAppM ``LT.lt #[l, r']) budgetOpt then
        let mot ← withLocalDeclD `n (mkConst ``Nat) fun n => do
          mkLambdaFVars #[n] (← mkAppM ``LT.lt #[l, n])
        return some (← mkEqMPR (← mkCongrArg mot hR) hSub)
    match evalFastNat? l, evalFastNat? r with
    | some kl, some kr =>
      if kl >= kr then return none
      let lSucc := mkApp (mkConst ``Nat.succ) l
      let sub0 := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0)
      let pf := mkApp3 (mkConst ``Nat.le_of_sub_eq_zero) lSucc r sub0
      let st ← saveState
      if ← (try isDefEq (← inferType pf) prop catch _ => pure false) then
        return some pf
      restoreState st
    | _, _ => pure ()
  bvNatProve? prop budgetOpt

/-- Look up a `Nat` alias `n` for a `BitVec 64` atom `x` in `LCtx` (from `x.toNat = n`,
    `n = x.toNat`, `x = BitVec.ofNat 64 n`, or `BitVec.ofNat 64 n = x`). -/
private def findBv64NatAlias? (x : Expr) : MetaM (Option Expr) := do
  let xC := x.consumeMData
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).consumeMData
    let some (_, l0, r0) := ty.eq? | continue
    let l := l0.consumeMData
    let r := r0.consumeMData
    if l.isAppOfArity ``BitVec.toNat 2 && (l.getArg! 1).consumeMData == xC then
      return some r
    if r.isAppOfArity ``BitVec.toNat 2 && (r.getArg! 1).consumeMData == xC then
      return some l
    if l == xC && r.isAppOfArity ``BitVec.ofNat 2 && evalFastNat? (r.getArg! 0) == some 64 then
      return some (r.getArg! 1)
    if r == xC && l.isAppOfArity ``BitVec.ofNat 2 && evalFastNat? (l.getArg! 0) == some 64 then
      return some (l.getArg! 1)
  return none

/-- Resolve candidate non-negative `Nat` offsets `(off, h : addr = base + BitVec.ofNat 64 off)`
    such that `addr` sits at or after `base` (skipping wrap-around negative constant diffs
    `≥ 2^63`). When `allowCtx = false`, only considers syntactically matching affine bases. -/
def resolveAddrDiff? (addr base : Expr) (allowCtx : Bool := true) :
    MetaM (Array (Expr × Expr)) := do
  let addr ← instantiateMVars addr
  let base ← instantiateMVars base
  if addr.hasExprMVar || base.hasExprMVar then return #[]
  let aa ← parseAffineBv64M addr
  let ab ← parseAffineBv64M base
  let mut out : Array (Expr × Expr) := #[]
  let db ← cancelSignedM (aa.bvTerms ++ ab.bvTerms.map (fun (p, e) => (!p, e)))
  let dn ← cancelSignedM (aa.natTerms ++ ab.natTerms.map (fun (p, e) => (!p, e)))
  let dc := subMod64 aa.constMod ab.constMod
  -- Case 1: Pure constant difference `dc` (including `0`, e.g. `p + 0xffff... = p - 1#64`).
  if db.isEmpty && dn.isEmpty then
    if dc >= two63 then return #[]
    let offE := mkNatLit dc
    let rhs ← mkBv64Add base (mkBv64OfNat offE)
    if let some h ← proveBv64Eq? addr rhs (allowCtx := false) then
      return #[(offE, h)]
    if allowCtx then
      if let some h ← proveBv64Eq? addr rhs (allowCtx := true) then
        return #[(offE, h)]
    return #[]
  -- Case 2: All remaining diff terms are positive (`base` cancelled cleanly into `addr`),
  -- e.g. `p + ofNat k + 1#64` vs `p`, or `(cur + 56#64) + keyLen` vs `cur`.
  if dc < two63 && db.all (·.1) && dn.all (·.1) && (!ab.bvTerms.isEmpty || !ab.natTerms.isEmpty) then
    let mut natSyms : Array Expr := dn.map (·.2)
    let mut natSymsAliased : Array Expr := dn.map (·.2)
    let mut hadAlias := false
    for (_, bvE) in db do
      natSyms := natSyms.push (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) bvE)
      if let some al ← findBv64NatAlias? bvE then
        natSymsAliased := natSymsAliased.push al
        hadAlias := true
      else
        natSymsAliased := natSymsAliased.push (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) bvE)
    if hadAlias then
      let offAl ← rebuildNatSum natSymsAliased dc
      let rhsAl ← mkBv64Add base (mkBv64OfNat offAl)
      if let some h ← proveBv64Eq? addr rhsAl (allowCtx := true) then
        out := out.push (offAl, h)
    let offE ← rebuildNatSum natSyms dc
    let rhs ← mkBv64Add base (mkBv64OfNat offE)
    if let some h ← proveBv64Eq? addr rhs (allowCtx := allowCtx || !db.isEmpty) then
      out := out.push (offE, h)
    if !out.isEmpty then return out
  -- Case 3: Context-aliased base (e.g. `addr = base` via `LCtx` equality, or `addr - base`
  -- has a known `Nat` alias in `LCtx`, e.g. `p = base + ofNat k`).
  if allowCtx then
    if let some hEq ← proveBv64Eq? addr base (allowCtx := true) 12000 then
      let h0 := mkApp3 (mkConst ``BvNat.bv64_eq_add_ofNat_zero) addr base hEq
      out := out.push (mkNatLit 0, h0)
    -- Also check if `addr` has a single positive `bvTerm` replaced by an `LCtx` alias matching `base`.
    if out.isEmpty && db.size == 1 && !db[0]!.1 && dn.isEmpty then
      pure ()
    else if out.isEmpty && dc < two63 && !db.isEmpty then
      -- Check if cancelling `bvTerms` via `findBv64NatAlias?` matches `base`'s `natTerms`
      -- (e.g. `(cur + 56#64) + keyLen` vs `cur + 56#64 + ofNat key.length`).
      let mut allPos := true
      let mut remPos : Array Expr := #[]
      let mut remNeg : Array Expr := #[]
      for (p, nE) in dn do
        if p then remPos := remPos.push nE else remNeg := remNeg.push nE
      for (p, bvE) in db do
        let t := (← findBv64NatAlias? bvE).getD
          (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) bvE)
        if p then remPos := remPos.push t else remNeg := remNeg.push t
      let mut posL := remPos.toList
      for negT in remNeg do
        match posL.findIdx? (· == negT) with
        | some idx => posL := posL.eraseIdx idx
        | none => allPos := false
      if allPos then
        let offE ← rebuildNatSum posL.toArray dc
        let rhs ← mkBv64Add base (mkBv64OfNat offE)
        if let some h ← proveBv64Eq? addr rhs (allowCtx := true) 15000 then
          out := out.push (offE, h)
  return out

/-- Construct a clean canonical `BitVec 64` address `canon` equal to `base + BitVec.ofNat 64 off`
    together with a proof `h : base + BitVec.ofNat 64 off = canon`:
    - `off = 0` → `base`
    - `base = root + k0#64` and `off = k1` → `root` (if `k0 + k1 ≡ 0`) or `root + (k0 + k1)#64`
    - `base = root + k0#64` and `off = n` → `(root + k0#64) + BitVec.ofNat 64 n` (or `root + ofNat (k0 + n)` if `k0 = 0`). -/
def mkCanonAddr (base off : Expr) : MetaM (Expr × Expr) := do
  let raw ← mkBv64Add base (mkBv64OfNat off)
  if evalFastNat? off == some 0 then
    if let some h ← proveBv64Eq? raw base (allowCtx := false) then
      return (base, h)
  let ab := parseAffineBv64 base
  if let some kOff := evalFastNat? off then
    if ab.bvTerms.size == 1 && ab.bvTerms[0]!.1 && ab.natTerms.isEmpty then
      let root := ab.bvTerms[0]!.2
      let kSum := addMod64 ab.constMod kOff
      let canon ← if kSum == 0 then pure root else mkBv64Add root (mkBv64Const kSum)
      if let some h ← proveBv64Eq? raw canon (allowCtx := false) then
        return (canon, h)
    else if ab.bvTerms.isEmpty && ab.natTerms.isEmpty then
      let canon := mkBv64Const (addMod64 ab.constMod kOff)
      if let some h ← proveBv64Eq? raw canon (allowCtx := false) then
        return (canon, h)
  return (raw, ← mkEqRefl raw)

/-- Canonicalize a standalone `BitVec 64` address (e.g. `cur + 40#64 + 8#64 ↦ cur + 48#64`),
    returning `(canon, h : addr = canon)`. -/
def canonizeAddr (addr : Expr) : MetaM (Expr × Expr) := do
  let aa := parseAffineBv64 addr
  if aa.bvTerms.size == 1 && aa.bvTerms[0]!.1 && aa.natTerms.isEmpty then
    let root := aa.bvTerms[0]!.2
    let canon ← if aa.constMod == 0 then pure root else mkBv64Add root (mkBv64Const aa.constMod)
    if canon != addr then
      if let some h ← proveBv64Eq? addr canon (allowCtx := false) then
        return (canon, h)
  return (addr, ← mkEqRefl addr)

/-! ## 7. User-Facing Tactics -/

/-- Close mixed `BitVec` / `Nat` / `Int` / `List.length` / `evalCmpPred` / `evalOvfPred` goals
    via explicit `toNat` lowering, nested-`mod` collapse, `And`-flattening, and `omega`. -/
elab "bv_nat" : tactic => do
  let g ← getMainGoal
  if ← tryBvNat g 60000 (allowUnpruned := true) then
    replaceMainGoal []
  else
    bvNatCore false

/-- Normalize V4/V5 bit-ops (`bvInsertBits`, `evalOvfPred`, `evalCmpPred`, `zext`/`trunc` masks)
    and `@[bv_norm]` lemmas across the goal and local context. -/
elab "v5_bv_norm" : tactic => v5BvNormCore

/-- Tiered zero-TCB `BitVec` + `Nat` solver (`bv_nat` → `v5_bv_norm` + `bv_solve_fast` →
    pruned `bv_smt` → `bv_solve`). -/
elab "v5_bv_solve" : tactic => v5BvSolveCore (useSmt := true)

/-- Fast variant of `v5_bv_solve` without external SAT/SMT fallback. -/
elab "v5_bv_solve_fast" : tactic => v5BvSolveCore (useSmt := false)

end ProofLib.Core.Auto
