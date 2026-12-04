/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field

/-!
# $\mathbb{F}_p$ ($p = 2^{255} - 19$) field arithmetic, primality, and Fermat's little theorem

Arithmetic and primality proofs modulo `p25519 = 2^255 - 19`:

1. Commutative ring identities for `fpAdd`, `fpSub`, `fpNeg`, `fpMul`, `fpSq`, `fpPow`, and `fpInv`.
2. Modular exponentiation bridge `modPowLoop_eq` / `fpPow_eq_pow_mod`
   ($e < 2^{256} \implies \text{fpPow } a\, e = a^e \bmod p$).
3. Euclid's lemma (`IsPrime.dvd_mul`) and Fermat's little theorem (`IsPrime.pow_sub_one_mod`)
   on `Nat` via Freshman's dream.
4. Pocklington primality tests (`pocklington1`, `pocklington2`) and proof of
   `p25519_prime : IsPrime p25519`.
5. Multiplicative inverse (`fpMul_fpInv_cancel`), integral domain cancellation, difference of
   squares (`fpSq_eq_fpSq_iff`), Euler's non-square criterion (`euler_nonsquare`),
   `edD_nonsquare`, and `fpSq_sqrtM1`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field

open VerifiedLibraries.Common (
  p25519 modPowLoop modPow fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv sqrtM1 edD recoverXEven)
/-! ## 1. Basic Bounds & Modular Normalization -/

theorem p25519_pos : 0 < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.p25519_pos
theorem p25519_gt_one : 1 < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.p25519_gt_one
theorem p25519_ne_zero : p25519 ≠ 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.p25519_ne_zero
theorem p25519_odd : p25519 % 2 = 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.p25519_odd
theorem fpAdd_lt (a b : Nat) : fpAdd a b < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_lt a b
theorem fpSub_lt (a b : Nat) : fpSub a b < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_lt a b
theorem fpNeg_lt (a : Nat) : fpNeg a < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_lt a
theorem fpMul_lt (a b : Nat) : fpMul a b < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_lt a b
theorem fpSq_lt (a : Nat) : fpSq a < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_lt a
theorem edD_lt : edD < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.edD_lt
theorem sqrtM1_lt : sqrtM1 < p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.sqrtM1_lt
@[simp] theorem fpAdd_mod_p (a b : Nat) : fpAdd a b % p25519 = fpAdd a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_mod_p a b
@[simp] theorem fpSub_mod_p (a b : Nat) : fpSub a b % p25519 = fpSub a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_mod_p a b
@[simp] theorem fpNeg_mod_p (a : Nat) : fpNeg a % p25519 = fpNeg a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_mod_p a
@[simp] theorem fpMul_mod_p (a b : Nat) : fpMul a b % p25519 = fpMul a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_mod_p a b
@[simp] theorem fpSq_mod_p (a : Nat) : fpSq a % p25519 = fpSq a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_mod_p a
@[simp] theorem edD_mod_p : edD % p25519 = edD :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.edD_mod_p
@[simp] theorem sqrtM1_mod_p : sqrtM1 % p25519 = sqrtM1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.sqrtM1_mod_p
theorem fpMul_eq_mul_mod (a b : Nat) : fpMul a b = (a * b) % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_eq_mul_mod a b
theorem fpSq_eq_pow2_mod (a : Nat) : fpSq a = a ^ 2 % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_eq_pow2_mod a
@[simp] theorem fpAdd_mod_left (a b : Nat) : fpAdd (a % p25519) b = fpAdd a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_mod_left a b
@[simp] theorem fpAdd_mod_right (a b : Nat) : fpAdd a (b % p25519) = fpAdd a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_mod_right a b
@[simp] theorem fpNeg_mod (a : Nat) : fpNeg (a % p25519) = fpNeg a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_mod a
@[simp] theorem fpSub_mod_left (a b : Nat) : fpSub (a % p25519) b = fpSub a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_mod_left a b
@[simp] theorem fpSub_mod_right (a b : Nat) : fpSub a (b % p25519) = fpSub a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_mod_right a b
@[simp] theorem fpMul_mod_left (a b : Nat) : fpMul (a % p25519) b = fpMul a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_mod_left a b
@[simp] theorem fpMul_mod_right (a b : Nat) : fpMul a (b % p25519) = fpMul a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_mod_right a b
@[simp] theorem fpSq_mod (a : Nat) : fpSq (a % p25519) = fpSq a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_mod a
/-! ## 2. Commutative Ring Identities on $\mathbb{F}_{p_{25519}}$ -/

theorem fpAdd_comm (a b : Nat) : fpAdd a b = fpAdd b a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_comm a b
theorem fpAdd_assoc (a b c : Nat) : fpAdd (fpAdd a b) c = fpAdd a (fpAdd b c) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_assoc a b c
@[simp] theorem fpAdd_zero (a : Nat) : fpAdd a 0 = a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_zero a
@[simp] theorem zero_fpAdd (a : Nat) : fpAdd 0 a = a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.zero_fpAdd a
@[simp] theorem fpNeg_zero : fpNeg 0 = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_zero
theorem fpNeg_of_mod_eq_zero {a : Nat} (h : a % p25519 = 0) : fpNeg a = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_of_mod_eq_zero a h
theorem fpNeg_of_mod_ne_zero {a : Nat} (h : a % p25519 ≠ 0) : fpNeg a = p25519 - a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_of_mod_ne_zero a h
@[simp] theorem fpNeg_fpNeg (a : Nat) : fpNeg (fpNeg a) = a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_fpNeg a
theorem fpSub_eq_fpAdd_fpNeg (a b : Nat) : fpSub a b = fpAdd a (fpNeg b) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_eq_fpAdd_fpNeg a b
@[simp] theorem fpAdd_fpNeg_self (a : Nat) : fpAdd a (fpNeg a) = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_fpNeg_self a
@[simp] theorem fpNeg_fpAdd_self (a : Nat) : fpAdd (fpNeg a) a = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_fpAdd_self a
@[simp] theorem fpSub_self (a : Nat) : fpSub a a = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_self a
@[simp] theorem fpSub_zero (a : Nat) : fpSub a 0 = a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_zero a
@[simp] theorem zero_fpSub (a : Nat) : fpSub 0 a = fpNeg a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.zero_fpSub a
theorem fpNeg_fpAdd (a b : Nat) : fpNeg (fpAdd a b) = fpAdd (fpNeg a) (fpNeg b) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_fpAdd a b
theorem fpNeg_fpSub (a b : Nat) : fpNeg (fpSub a b) = fpSub b a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_fpSub a b
theorem fpAdd_fpSub_cancel (a b : Nat) : fpSub (fpAdd a b) b = a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_fpSub_cancel a b
theorem fpSub_fpAdd_cancel (a b : Nat) : fpAdd (fpSub a b) b = a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_fpAdd_cancel a b
theorem fpSub_eq_zero_iff (a b : Nat) : fpSub a b = 0 ↔ a % p25519 = b % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_eq_zero_iff a b
theorem fpNeg_eq_zero_iff (a : Nat) : fpNeg a = 0 ↔ a % p25519 = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_eq_zero_iff a
theorem fpMul_comm (a b : Nat) : fpMul a b = fpMul b a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_comm a b
theorem fpMul_assoc (a b c : Nat) : fpMul (fpMul a b) c = fpMul a (fpMul b c) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_assoc a b c
@[simp] theorem fpMul_zero (a : Nat) : fpMul a 0 = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_zero a
@[simp] theorem zero_fpMul (a : Nat) : fpMul 0 a = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.zero_fpMul a
@[simp] theorem fpMul_one (a : Nat) : fpMul a 1 = a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_one a
@[simp] theorem one_fpMul (a : Nat) : fpMul 1 a = a % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.one_fpMul a
theorem fpMul_fpAdd (a b c : Nat) : fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_fpAdd a b c
theorem fpAdd_fpMul (a b c : Nat) : fpMul (fpAdd a b) c = fpAdd (fpMul a c) (fpMul b c) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_fpMul a b c
theorem fpMul_fpNeg (a b : Nat) : fpMul a (fpNeg b) = fpNeg (fpMul a b) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_fpNeg a b
theorem fpNeg_fpMul (a b : Nat) : fpMul (fpNeg a) b = fpNeg (fpMul a b) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_fpMul a b
theorem fpNeg_fpMul_fpNeg (a b : Nat) : fpMul (fpNeg a) (fpNeg b) = fpMul a b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_fpMul_fpNeg a b
theorem fpMul_fpSub (a b c : Nat) : fpMul a (fpSub b c) = fpSub (fpMul a b) (fpMul a c) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_fpSub a b c
theorem fpSub_fpMul (a b c : Nat) : fpMul (fpSub a b) c = fpSub (fpMul a c) (fpMul b c) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_fpMul a b c
@[simp] theorem fpSq_zero : fpSq 0 = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_zero
@[simp] theorem fpSq_one : fpSq 1 = 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_one
@[simp] theorem fpSq_fpNeg (a : Nat) : fpSq (fpNeg a) = fpSq a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_fpNeg a
theorem fpSq_fpMul (a b : Nat) : fpSq (fpMul a b) = fpMul (fpSq a) (fpSq b) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_fpMul a b
theorem fpSub_fpSq (a b : Nat) : fpSub (fpSq a) (fpSq b) = fpMul (fpSub a b) (fpAdd a b) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_fpSq a b
/-! ## 3. Universal `Int` Bridge for $\mathbb{F}_{p_{25519}}$ Ring Identities (`fp_ring`) -/

theorem p25519_int_pos : (0 : Int) < (p25519 : Int) :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.p25519_int_pos
theorem nat_cast_fpAdd_emod (a b : Nat) :
    ((fpAdd a b : Nat) : Int) % (p25519 : Int) = ((a : Int) + (b : Int)) % (p25519 : Int) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.nat_cast_fpAdd_emod a b
theorem nat_cast_fpNeg_emod (a : Nat) :
    ((fpNeg a : Nat) : Int) % (p25519 : Int) = (-(a : Int)) % (p25519 : Int) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.nat_cast_fpNeg_emod a
theorem nat_cast_fpSub_emod (a b : Nat) :
    ((fpSub a b : Nat) : Int) % (p25519 : Int) = ((a : Int) - (b : Int)) % (p25519 : Int) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.nat_cast_fpSub_emod a b
theorem nat_cast_fpMul_emod (a b : Nat) :
    ((fpMul a b : Nat) : Int) % (p25519 : Int) = ((a : Int) * (b : Int)) % (p25519 : Int) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.nat_cast_fpMul_emod a b
theorem nat_cast_fpSq_emod (a : Nat) :
    ((fpSq a : Nat) : Int) % (p25519 : Int) = ((a : Int) * (a : Int)) % (p25519 : Int) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.nat_cast_fpSq_emod a
theorem eq_of_int_emod_eq {a b : Nat} (ha : a < p25519) (hb : b < p25519)
    (h : (a : Int) % (p25519 : Int) = (b : Int) % (p25519 : Int)) : a = b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.eq_of_int_emod_eq a b ha hb h
theorem fpPow_lt (a e : Nat) : fpPow a e < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpPow_lt a e
theorem fpInv_lt (a : Nat) : fpInv a < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_lt a
@[simp] theorem fpPow_mod_p (a e : Nat) : fpPow a e % p25519 = fpPow a e :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpPow_mod_p a e
@[simp] theorem fpInv_mod_p (a : Nat) : fpInv a % p25519 = fpInv a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_mod_p a
@[simp] theorem fpPow_mod_left (a e : Nat) : fpPow (a % p25519) e = fpPow a e :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpPow_mod_left a e
@[simp] theorem fpInv_mod (a : Nat) : fpInv (a % p25519) = fpInv a :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_mod a
theorem fpInv_eq_pow_mod (a : Nat) : fpInv a = a ^ (p25519 - 2) % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_eq_pow_mod a
/-! ## 5. Primality, Euclid's Lemma, & Fermat's Little Theorem on `Nat` -/

/-- Primality predicate on `Nat`: `1 < p` and the only divisors of `p` are `1` and `p`. -/
@[expose] def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.gt_one {p : Nat} (hp : IsPrime p) : 1 < p :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.gt_one p hp
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.pos p hp
theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.ne_zero p hp
/-- Euclid's Lemma: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem IsPrime.dvd_mul {p : Nat} (hp : IsPrime p) {a b : Nat} (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.dvd_mul p hp a b h
theorem IsPrime.mul_mod_eq_zero_iff {p : Nat} (hp : IsPrime p) (a b : Nat) :
    (a * b) % p = 0 ↔ a % p = 0 ∨ b % p = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.mul_mod_eq_zero_iff p hp a b
theorem IsPrime.pow_mod_eq_zero_iff {p : Nat} (hp : IsPrime p) (a : Nat) :
    ∀ n > 0, a ^ n % p = 0 ↔ a % p = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.pow_mod_eq_zero_iff p hp a
/-- Freshman's Dream: $(a + 1)^p \equiv a^p + 1 \pmod p$ for prime $p$. -/
theorem IsPrime.add_one_pow_mod {p : Nat} (hp : IsPrime p) (a : Nat) :
    (a + 1) ^ p % p = (a ^ p + 1) % p :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.add_one_pow_mod p hp a
/-- Fermat's Little Theorem (unreduced form): $a^p \equiv a \pmod p$ for all $a : \text{Nat}$. -/
theorem IsPrime.pow_mod_self {p : Nat} (hp : IsPrime p) : ∀ a : Nat, a ^ p % p = a % p :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.pow_mod_self p hp
/-- Fermat's little theorem: if $p$ is prime and $a \bmod p \ne 0$, then $a^{p - 1} \bmod p = 1$. -/
theorem IsPrime.pow_sub_one_mod {p : Nat} (hp : IsPrime p) {a : Nat} (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.IsPrime.pow_sub_one_mod p hp a ha
/-- Computable 1-prime Pocklington certificate check. -/
@[expose] def checkPock1 (n q a : Nat) : Bool :=
  decide (1 < n) && decide (n - 1 < 2 ^ 256) &&
  ((n - 1) % q == 0) && decide (n < q * q) &&
  (modPow a (n - 1) n == 1) &&
  (Nat.gcd (modPow a ((n - 1) / q) n + n - 1) n == 1)

/-- 1-prime Pocklington primality theorem. -/
theorem pocklington1 {n q a : Nat} (hq : IsPrime q) (hchk : checkPock1 n q a = true) :
    IsPrime n :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.pocklington1 n q a hq hchk
/-- Computable 2-prime Pocklington certificate check. -/
@[expose] def checkPock2 (n q1 q2 a : Nat) : Bool :=
  decide (1 < n) && decide (n - 1 < 2 ^ 256) && decide (q2 < q1) &&
  ((n - 1) % q1 == 0) && ((n - 1) % q2 == 0) &&
  decide (n < (q1 * q2) * (q1 * q2)) &&
  (modPow a (n - 1) n == 1) &&
  (Nat.gcd (modPow a ((n - 1) / q1) n + n - 1) n == 1) &&
  (Nat.gcd (modPow a ((n - 1) / q2) n + n - 1) n == 1)

/-- 2-prime Pocklington primality theorem. -/
theorem pocklington2 {n q1 q2 a : Nat} (hq1 : IsPrime q1) (hq2 : IsPrime q2)
    (hchk : checkPock2 n q1 q2 a = true) : IsPrime n :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.pocklington2 n q1 q2 a hq1 hq2 hchk
/-- Trial division primality check for small primes $n < B^2$. -/
@[expose] def checkSmallPrime (n B : Nat) : Bool :=
  decide (1 < n) && decide (n < B * B) &&
  (List.range' 2 (B - 2)).all (fun k => n % k != 0)

theorem smallPrime_of_check {n B : Nat} (h : checkSmallPrime n B = true) : IsPrime n :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.smallPrime_of_check n B h
/-- Primality of $p_{25519} = 2^{255} - 19$, proved via Pocklington's test. -/
theorem p25519_prime : IsPrime p25519 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.p25519_prime
/-! ## 7. Field Inversion, Cancellation, & Euler's Criterion in $\mathbb{F}_{p_{25519}}$ -/

theorem mul_mod_p25519_eq_zero_iff (a b : Nat) :
    (a * b) % p25519 = 0 ↔ a % p25519 = 0 ∨ b % p25519 = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.mul_mod_p25519_eq_zero_iff a b
theorem fpMul_eq_zero_iff (a b : Nat) :
    fpMul a b = 0 ↔ a % p25519 = 0 ∨ b % p25519 = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_eq_zero_iff a b
theorem fpMul_ne_zero {a b : Nat} (ha : a % p25519 ≠ 0) (hb : b % p25519 ≠ 0) :
    fpMul a b ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_ne_zero a b ha hb
theorem fpSq_eq_zero_iff (a : Nat) : fpSq a = 0 ↔ a % p25519 = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_eq_zero_iff a
theorem pow_p25519_sub_one_mod {a : Nat} (ha : a % p25519 ≠ 0) :
    a ^ (p25519 - 1) % p25519 = 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.pow_p25519_sub_one_mod a ha
theorem fpPow_p25519_sub_one {a : Nat} (ha : a % p25519 ≠ 0) :
    fpPow a (p25519 - 1) = 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpPow_p25519_sub_one a ha
@[simp] theorem fpInv_zero : fpInv 0 = 0 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_zero
@[simp] theorem fpInv_one : fpInv 1 = 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_one
/-- Multiplicative inverse in $\mathbb{F}_{p_{25519}}$: `a * a^(p - 2) ≡ 1 (mod p)` for `a % p ≠ 0`. -/
theorem fpMul_fpInv_cancel {a : Nat} (ha : a % p25519 ≠ 0) : fpMul a (fpInv a) = 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_fpInv_cancel a ha
theorem fpInv_fpMul_cancel {a : Nat} (ha : a % p25519 ≠ 0) : fpMul (fpInv a) a = 1 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_fpMul_cancel a ha
theorem fpInv_ne_zero {a : Nat} (ha : a % p25519 ≠ 0) : fpInv a ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_ne_zero a ha
theorem fpMul_cancel_right {a b c : Nat} (hc : c % p25519 ≠ 0) :
    fpMul a c = fpMul b c ↔ a % p25519 = b % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_cancel_right a b c hc
theorem fpMul_cancel_left {a b c : Nat} (ha : a % p25519 ≠ 0) :
    fpMul a b = fpMul a c ↔ b % p25519 = c % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpMul_cancel_left a b c ha
theorem fpInv_eq_of_fpMul_eq_one {a b : Nat} (h : fpMul a b = 1) :
    fpInv a = b % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_eq_of_fpMul_eq_one a b h
theorem fpInv_fpMul (a b : Nat) : fpInv (fpMul a b) = fpMul (fpInv a) (fpInv b) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpInv_fpMul a b
theorem fpSq_eq_fpSq_iff (a b : Nat) :
    fpSq a = fpSq b ↔ a % p25519 = b % p25519 ∨ a % p25519 = fpNeg b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_eq_fpSq_iff a b
/-- Euler's non-square criterion: if $d^{(p - 1)/2} \equiv p - 1 \pmod p$, then $d$ has no
    square root in $\mathbb{F}_p$. -/
theorem euler_nonsquare {d : Nat} (hd : fpPow d ((p25519 - 1) / 2) = p25519 - 1) :
    ¬ ∃ r : Nat, fpSq r = d % p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.euler_nonsquare d hd
/-- `edD` is a non-square in $\mathbb{F}_{p_{25519}}$ (`edD^((p-1)/2) = p - 1`). -/
theorem edD_euler : fpPow edD ((p25519 - 1) / 2) = p25519 - 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.edD_euler
theorem edD_nonsquare : ¬ ∃ r : Nat, fpSq r = edD :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.edD_nonsquare
/-- `sqrtM1^2 ≡ -1 (mod p25519)`. -/
theorem fpSq_sqrtM1 : fpSq sqrtM1 = p25519 - 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_sqrtM1
theorem fpSq_sqrtM1_eq_fpNeg_one : fpSq sqrtM1 = fpNeg 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_sqrtM1_eq_fpNeg_one
/-! ## 8. Non-Vanishing Twisted Edwards Denominators & `recoverXEven` Correctness -/

theorem fpAdd_eq_zero_iff (a b : Nat) : fpAdd a b = 0 ↔ a % p25519 = fpNeg b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_eq_zero_iff a b
/-- For any $z$, $1 - d z^2 \not\equiv 0 \pmod{p_{25519}}$ because $d$ is a non-square. -/
theorem fpSub_one_edD_fpSq_ne_zero (z : Nat) : fpSub 1 (fpMul edD (fpSq z)) ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSub_one_edD_fpSq_ne_zero z
/-- For any $z$, $1 + d z^2 \not\equiv 0 \pmod{p_{25519}}$ because $d$ is a non-square and $-1 = (\sqrt{-1})^2$. -/
theorem fpAdd_one_edD_fpSq_ne_zero (z : Nat) : fpAdd 1 (fpMul edD (fpSq z)) ≠ 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpAdd_one_edD_fpSq_ne_zero z
theorem p25519_mod_two : p25519 % 2 = 1 :=
  LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.p25519_mod_two
theorem fpNeg_mod_two_of_ne_zero {a : Nat} (ha : a % p25519 ≠ 0) :
    (fpNeg a) % 2 = 1 - (a % p25519) % 2 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpNeg_mod_two_of_ne_zero a ha
/-- Canonical even representative in $[0, p)$ of $\pm r \bmod p$. -/
@[expose] def fpEvenRep (r : Nat) : Nat :=
  if (r % p25519) % 2 == 1 then fpNeg r else r % p25519

theorem fpEvenRep_of_lt {r : Nat} (hr : r < p25519) :
    (if r % 2 == 1 then fpNeg r else r) = fpEvenRep r :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpEvenRep_of_lt r hr
theorem fpEvenRep_lt (r : Nat) : fpEvenRep r < p25519 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpEvenRep_lt r
theorem fpEvenRep_mod_p (r : Nat) : (fpEvenRep r) % p25519 = fpEvenRep r :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpEvenRep_mod_p r
theorem fpEvenRep_mod_two (r : Nat) : (fpEvenRep r) % 2 = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpEvenRep_mod_two r
theorem fpSq_fpEvenRep (r : Nat) : fpSq (fpEvenRep r) = fpSq r :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpSq_fpEvenRep r
theorem eq_of_fpSq_eq_of_even {a b : Nat} (ha : a < p25519) (hb : b < p25519)
    (ha2 : a % 2 = 0) (hb2 : b % 2 = 0) (hsq : fpSq a = fpSq b) : a = b :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.eq_of_fpSq_eq_of_even a b ha hb ha2 hb2 hsq
theorem fpEvenRep_eq_of_fpSq_eq {r x : Nat} (hsq : fpSq r = fpSq x) :
    fpEvenRep r = fpEvenRep x :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpEvenRep_eq_of_fpSq_eq r x hsq
theorem fpEvenRep_eq_zero_iff {x : Nat} (hx : x < p25519) :
    fpEvenRep x = 0 ↔ x = 0 :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.fpEvenRep_eq_zero_iff x hx
theorem restore_sign_fpEvenRep {x : Nat} (hx : x < p25519) :
    (if x % 2 == 1 then fpNeg (fpEvenRep x) else fpEvenRep x) = x :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.restore_sign_fpEvenRep x hx
/-- If $(x, y)$ satisfies $(d y^2 + 1) x^2 \equiv y^2 - 1 \pmod{p_{25519}}$, then
    `recoverXEven y = some (fpEvenRep x)`. -/
theorem recoverXEven_of_curve_eq {x y : Nat}
    (hcurve : fpMul (fpAdd (fpMul edD (fpSq y)) 1) (fpSq x) = fpSub (fpSq y) 1) :
    recoverXEven y = some (fpEvenRep x) :=
  @LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field.recoverXEven_of_curve_eq x y hcurve

end LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
