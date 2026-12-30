/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure Hash-Table Bucket & Prime-Table Theory for LLVM 22 `libc++` (`<__hash_table>` & `hash.cpp`)

ISA-free pure models and Mathlib-free number-theoretic foundations for LLVM 22 `libc++`
unordered-container primitives:

1. **Bucket Index Constraining (`<__hash_table>` `__constrain_hash`)**: `constrainHash`,
   power-of-two bitmask vs. conditional modulo equivalence (`constrainHash_toNat_eq_mod`,
   `constrainHash_lt`, `constrainHash_eq_umod`), and branch-specialized rewrite lemmas
   (`constrainHash_eq_and`, `constrainHash_eq_self`, `constrainHash_eq_msub`).
2. **Primality & Lucas/Pratt Certification**: `IsPrime`, trial-division characterization
   (`isPrime_of_no_small_div`, `isPrimeSmall`, `isPrimeNat`), kernel-reducible `modPow`,
   self-contained Lucas primality theorem (`isPrime_of_lucas`), and kernel-verified primality
   of `MAX_U64_PRIME = 2^64 - 59` (`isPrime_max_u64`).
3. **`hash.cpp` `small_primes` & Wheel-210 `indices` Tables**: 48-entry `smallPrimesTable`,
   `smallPrimesLowerBound` (`std::lower_bound` on `small_primes`), 48-entry coprime residue
   table `indicesTable` mod 210, wheel-210 step lemma `wheel_noDiv_advance`, and exact
   specification `IsNextPrime` with uniqueness (`isNextPrime_unique`).

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false
set_option maxRecDepth 2000000

public section

namespace VerifiedLibraries.Libcxx.Pure

/-! ## 1. Bucket Index Constraining (`__constrain_hash`) -/

/-- Exact LLVM `libc++` `__constrain_hash(size_t h, size_t bc)`:
    when `bc` is a power of two (`bc & (bc - 1) == 0`), masks with `bc - 1`;
    otherwise computes `h % bc` via `h < bc ? h : h % bc`. -/
@[expose] def constrainHash (h bc : BitVec 64) : BitVec 64 :=
  if (bc &&& (bc - 1#64)) == 0#64 then
    h &&& (bc - 1#64)
  else if h < bc then
    h
  else
    h - (h / bc) * bc

theorem constrainHash_eq_and {h bc : BitVec 64}
    (hpow : (bc &&& (bc - 1#64)) = 0#64) :
    constrainHash h bc = h &&& (bc - 1#64) := by
  unfold constrainHash
  simp [hpow]

theorem constrainHash_eq_self {h bc : BitVec 64}
    (hnpow : (bc &&& (bc - 1#64)) ≠ 0#64) (hlt : h < bc) :
    constrainHash h bc = h := by
  unfold constrainHash
  simp [hnpow, hlt]

theorem constrainHash_eq_msub {h bc : BitVec 64}
    (hnpow : (bc &&& (bc - 1#64)) ≠ 0#64) (hnlt : ¬ h < bc) :
    constrainHash h bc = h - (h / bc) * bc := by
  unfold constrainHash
  simp [hnpow, hnlt]

theorem constrainHash_zero (h : BitVec 64) :
    constrainHash h 0#64 = h := by
  rw [constrainHash_eq_and (by decide)]
  apply BitVec.eq_of_toNat_eq
  have hmask : (0#64 - 1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h.isLt]

theorem constrainHash_lt {h bc : BitVec 64} (hbc : bc ≠ 0#64) :
    (constrainHash h bc).toNat < bc.toNat := by
  unfold constrainHash
  have hbcPos : 0 < bc.toNat := by
    cases h0 : bc.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hbc
    | succ _ => omega
  have h1le : (1#64 : BitVec 64) ≤ bc := by
    show (1#64 : BitVec 64).toNat ≤ bc.toNat
    have : (1#64 : BitVec 64).toNat = 1 := rfl
    omega
  split
  · have hle : (h &&& (bc - 1#64)).toNat ≤ (bc - 1#64).toNat := by
      rw [BitVec.toNat_and]
      exact Nat.and_le_right
    have hsub : (bc - 1#64).toNat = bc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le h1le]
      rfl
    omega
  · split
    · rename_i hlt
      exact hlt
    · have hq : (h / bc).toNat = h.toNat / bc.toNat := BitVec.toNat_udiv
      have hmul_le : (h.toNat / bc.toNat) * bc.toNat ≤ h.toNat := Nat.div_mul_le_self _ _
      have hmul_lt : (h.toNat / bc.toNat) * bc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le h.isLt
      have hmul_eq : ((h / bc) * bc).toNat = (h.toNat / bc.toNat) * bc.toNat := by
        rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt hmul_lt]
      have hmod : (h - (h / bc) * bc).toNat = h.toNat % bc.toNat := by
        rw [BitVec.toNat_sub_of_le (by show ((h / bc) * bc).toNat ≤ h.toNat; omega), hmul_eq]
        have hdm := Nat.div_add_mod h.toNat bc.toNat
        rw [Nat.mul_comm] at hdm
        omega
      rw [hmod]
      exact Nat.mod_lt _ hbcPos

private theorem nat_pow2_of_and_pred_zero :
    ∀ (n : Nat), 0 < n → n &&& (n - 1) = 0 → ∃ k, n = 2 ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn hand
    by_cases h1 : n = 1
    · exact ⟨0, by omega⟩
    · have heven : n % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | hodd
        · exact h0
        · exfalso
          have hsub_and : (n &&& (n - 1)) = n - 1 := by
            apply Nat.eq_of_testBit_eq
            intro i
            rw [Nat.testBit_and]
            cases i with
            | zero =>
              have hz : (n - 1).testBit 0 = false := by
                rw [Nat.testBit_zero]
                have : (n - 1) % 2 = 0 := by omega
                simp [this]
              simp [hz]
            | succ j =>
              have hdiv : (n - 1) / 2 = n / 2 := by omega
              rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, Bool.and_self]
          omega
      have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      have hhalf_and : (n / 2) &&& (n / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have h := congrArg (fun x => x.testBit (i + 1)) hand
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at h
        have hdiv : (n - 1) / 2 = n / 2 - 1 := by omega
        rw [hdiv] at h
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact h
      rcases ih (n / 2) hhalf_lt hhalf_pos hhalf_and with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- When `bc ≠ 0`, `constrainHash h bc` computes `h.toNat % bc.toNat`. -/
theorem constrainHash_toNat_eq_mod {h bc : BitVec 64} (hbc : bc ≠ 0#64) :
    (constrainHash h bc).toNat = h.toNat % bc.toNat := by
  have hbcPos : 0 < bc.toNat := by
    cases h0 : bc.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq h0) hbc
    | succ _ => omega
  have h1le : (1#64 : BitVec 64) ≤ bc := by
    show (1#64 : BitVec 64).toNat ≤ bc.toNat
    have : (1#64 : BitVec 64).toNat = 1 := rfl
    omega
  unfold constrainHash
  split
  · rename_i hpow
    have hand0 : (bc &&& (bc - 1#64)) = 0#64 := beq_iff_eq.mp hpow
    have hsub : (bc - 1#64).toNat = bc.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le h1le]
      rfl
    have handNat : bc.toNat &&& (bc.toNat - 1) = 0 := by
      have ht := congrArg BitVec.toNat hand0
      rw [BitVec.toNat_and, hsub] at ht
      exact ht
    rcases nat_pow2_of_and_pred_zero bc.toNat hbcPos handNat with ⟨k, hk⟩
    rw [BitVec.toNat_and, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]
  · split
    · rename_i hlt
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hq : (h / bc).toNat = h.toNat / bc.toNat := BitVec.toNat_udiv
      have hmul_le : (h.toNat / bc.toNat) * bc.toNat ≤ h.toNat := Nat.div_mul_le_self _ _
      have hmul_lt : (h.toNat / bc.toNat) * bc.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le h.isLt
      have hmul_eq : ((h / bc) * bc).toNat = (h.toNat / bc.toNat) * bc.toNat := by
        rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt hmul_lt]
      rw [BitVec.toNat_sub_of_le (by show ((h / bc) * bc).toNat ≤ h.toNat; omega), hmul_eq]
      have hdm := Nat.div_add_mod h.toNat bc.toNat
      rw [Nat.mul_comm] at hdm
      omega

/-- When `bc ≠ 0`, `constrainHash h bc` equals unsigned remainder `h % bc`. -/
theorem constrainHash_eq_umod {h bc : BitVec 64} (hbc : bc ≠ 0#64) :
    constrainHash h bc = h % bc := by
  apply BitVec.eq_of_toNat_eq
  rw [constrainHash_toNat_eq_mod hbc, BitVec.toNat_umod]

/-- Whenever `h < bc` (whether or not `bc` is a power of two), `constrainHash h bc = h`. -/
theorem constrainHash_lt_self {h bc : BitVec 64} (hlt : h < bc) :
    constrainHash h bc = h := by
  have hbc : bc ≠ 0#64 := by
    intro h0
    subst h0
    have hltNat : h.toNat < (0#64 : BitVec 64).toNat := hlt
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  apply BitVec.eq_of_toNat_eq
  rw [constrainHash_toNat_eq_mod hbc, Nat.mod_eq_of_lt hlt]

/-- Power-of-two bucket counts `bc = 2^k` (`k < 64`) always take the bitmask fast path. -/
theorem constrainHash_pow2_eq_and {h : BitVec 64} {k : Nat} (hk : k < 64) :
    constrainHash h (1#64 <<< k) = h &&& ((1#64 <<< k) - 1#64) := by
  apply constrainHash_eq_and
  have hpowLt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have hshift : (1#64 <<< k : BitVec 64).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpowLt]
  have h1le : (1#64 : BitVec 64) ≤ (1#64 <<< k) := by
    show (1#64 : BitVec 64).toNat ≤ (1#64 <<< k : BitVec 64).toNat
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [hshift]
    exact hpos
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le h1le, hshift,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  rfl

/-! ## 2. Elementary Primality & Lucas / Pratt Certificate (`MAX_U64_PRIME`) -/

/-- Largest 64-bit unsigned prime: `2^64 - 59 = 18446744073709551557`. -/
@[expose] def MAX_U64_PRIME : Nat := 18446744073709551557

/-- Elementary primality predicate on `Nat`. -/
@[expose] def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → n % d ≠ 0

theorem isPrime_of_no_small_div {n : Nat} (hge : 2 ≤ n)
    (h : ∀ d, 2 ≤ d → d * d ≤ n → n % d ≠ 0) : IsPrime n := by
  refine ⟨hge, fun d hd hlt hmod => ?_⟩
  have hmul : d * (n / d) = n := by
    have := Nat.div_add_mod n d
    omega
  by_cases hdd : d * d ≤ n
  · exact h d hd hdd hmod
  · have hqge : 2 ≤ n / d := by
      cases hq : n / d with
      | zero => rw [hq, Nat.mul_zero] at hmul; omega
      | succ q' =>
        cases q' with
        | zero => rw [hq, Nat.mul_one] at hmul; omega
        | succ q'' => omega
    have hqq : (n / d) * (n / d) ≤ n := by
      have hlt' : n / d < d := Classical.byContradiction fun hge' => by
        have : d * d ≤ d * (n / d) := Nat.mul_le_mul_left d (by omega)
        omega
      have : (n / d) * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right (n / d) (by omega)
      omega
    have hqmod : n % (n / d) = 0 := by
      conv => lhs; arg 1; rw [← hmul]
      exact Nat.mul_mod_left d (n / d)
    exact h (n / d) hqge hqq hqmod

/-- Structurally-recursive trial-division checker for small primes. -/
@[expose] def isPrimeFuel (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeFuel n (d + 1) fuel

/-- Kernel-reducible trial-division primality check for small natural numbers. -/
@[expose] def isPrimeSmall (n : Nat) : Bool :=
  decide (2 ≤ n) && isPrimeFuel n 2 n

/-- Simple decidable primality check via `List.range`. -/
@[expose] def isPrimeNat (p : Nat) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

private theorem isPrimeFuel_sound {n d fuel : Nat} (hd2 : 2 ≤ d)
    (h : isPrimeFuel n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → n % k ≠ 0 := by
  induction fuel generalizing d with
  | zero => simp [isPrimeFuel] at h
  | succ f ih =>
    unfold isPrimeFuel at h
    split at h
    · intro k hk hkk; have : d * d ≤ k * k := Nat.mul_le_mul hk hk; omega
    · split at h
      · simp at h
      · intro k hk hkk
        by_cases heq : k = d
        · subst heq; rename_i hne; simpa using hne
        · exact ih (by omega) h k (by omega) hkk

theorem isPrime_of_isPrimeSmall {n : Nat} (h : isPrimeSmall n = true) : IsPrime n := by
  unfold isPrimeSmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrime_of_no_small_div h.1 (isPrimeFuel_sound (by omega) h.2)

theorem isPrimeSmall_of_isPrime {p : Nat} (hp : IsPrime p) : isPrimeSmall p = true := by
  unfold isPrimeSmall
  have hp2 : 2 ≤ p := hp.1
  simp only [hp2, decide_true, Bool.true_and]
  suffices ∀ d f, 2 ≤ d → d ≤ p + 1 → d + f ≥ p + 2 → isPrimeFuel p d f = true from
    this 2 p (by omega) (by omega) (by omega)
  intro d f
  induction f generalizing d with
  | zero => intro _ hdle hge; omega
  | succ f ih =>
    intro hd hdle hge
    unfold isPrimeFuel
    by_cases hgt : d * d > p
    · simp [hgt]
    · have hle : d * d ≤ p := Nat.le_of_not_lt hgt
      have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
      have h2p : 2 * d ≤ p := Nat.le_trans h2d hle
      have hlt : d < p := by omega
      have hmod : p % d ≠ 0 := hp.2 d hd hlt
      simp [hgt, hmod]
      exact ih (d + 1) (by omega) (by omega) (by omega)

theorem isPrimeNat_eq_true_iff {p : Nat} : isPrimeNat p = true ↔ IsPrime p := by
  unfold isPrimeNat IsPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun d hd hlt => ?_⟩
    rcases hall d hlt with hlt2 | hne
    · omega
    · exact hne
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun d hlt => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · exact Or.inr (hall d (by omega) hlt)

/-- Structurally-recursive binary modular exponentiation (`fuel = 65` covers all 64-bit exponents). -/
@[expose] def modPowGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      modPowGo m fuel ((base * base) % m) (exp / 2) acc'

/-- Fast kernel-reducible modular exponentiation `a^e % m` for `e < 2^65`. -/
@[expose] def modPow (a e m : Nat) : Nat :=
  if m ≤ 1 then 0 else modPowGo m 65 (a % m) e 1

private theorem modPowGo_spec {m : Nat} (hm : m > 1) :
    ∀ (fuel base exp acc : Nat), exp < 2 ^ fuel → acc < m →
      modPowGo m fuel base exp acc = (acc * base ^ exp) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp acc hexp hacc
    have h0 : exp = 0 := by omega
    subst h0
    simp [modPowGo, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    intro base exp acc hexp hacc
    unfold modPowGo
    by_cases h0 : exp = 0
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    · have hne : (exp == 0) = false := by simp [h0]
      rw [hne]; dsimp only
      have hexpHalf : exp / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      by_cases hodd : exp % 2 = 1
      · have hoddB : (exp % 2 == 1) = true := by simp [hodd]
        rw [hoddB]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih ((base * base) % m) (exp / 2) ((acc * base) % m) hexpHalf (Nat.mod_lt _ (by omega))]
        have heq : (2 * (exp / 2)).succ = exp := by omega
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hpow : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
          rw [← Nat.pow_two, ← Nat.pow_mul]
        rw [hpow, Nat.mul_assoc, ← Nat.pow_succ', heq]
      · have hoddB : (exp % 2 == 1) = false := by simp [hodd]
        rw [hoddB]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih ((base * base) % m) (exp / 2) acc hexpHalf hacc]
        have heq : exp = 2 * (exp / 2) := by omega
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hpow : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
          rw [← Nat.pow_two, ← Nat.pow_mul]
        rw [hpow, ← heq]

theorem modPow_eq {a e m : Nat} (hm : m > 1) (he : e < 2 ^ 65) :
    modPow a e m = a ^ e % m := by
  unfold modPow
  rw [ite_eq_right (by omega)]
  rw [modPowGo_spec hm 65 (a % m) e 1 he (by omega)]
  rw [Nat.one_mul, ← Nat.pow_mod]

/-- If `g^a ≡ 1` and `g^b ≡ 1` mod `p`, then `g^(gcd a b) ≡ 1` mod `p` (pure `Nat` Euclidean induction). -/
private theorem pow_gcd_mod_one {g p : Nat} (hp : p > 1) :
    ∀ (a b : Nat), g ^ a % p = 1 → g ^ b % p = 1 → g ^ (Nat.gcd a b) % p = 1 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb
    by_cases h0 : a = 0
    · subst h0; simpa using hb
    · rw [Nat.gcd_rec]
      have hlt : b % a < a := Nat.mod_lt b (by omega)
      have hba : g ^ (b % a) % p = 1 := by
        have hdiv : b = a * (b / a) + b % a := by
          have := Nat.div_add_mod b a; omega
        have h1 : g ^ (a * (b / a)) % p = 1 := by
          rw [Nat.pow_mul, Nat.pow_mod, ha, Nat.one_pow, Nat.mod_eq_of_lt hp]
        have h2 : (g ^ (a * (b / a)) * g ^ (b % a)) % p = 1 := by
          rw [← Nat.pow_add, ← hdiv]; exact hb
        rw [Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod] at h2
        exact h2
      exact ih (b % a) hlt a hba ha

/-- Finite pigeonhole: an injective map `f : Nat → Nat` mapping `{0..n-1}` into `{0..n-1}`
    is surjective onto `{0..n-1}`. -/
private theorem fin_surj_of_inj {n : Nat} {f : Nat → Nat}
    (hbd : ∀ k, k < n → f k < n)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    ∀ y, y < n → ∃ k, k < n ∧ f k = y := by
  have hsub : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp
    | cons a tl ih =>
      intro ys hnd hmem
      rw [List.nodup_cons] at hnd
      have ha : a ∈ ys := hmem a (by simp)
      have hsub' : ∀ x ∈ tl, x ∈ ys.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hmem x (by simp [hx]))
      have hle := ih (ys.erase a) hnd.2 hsub'
      have herLen : (ys.erase a).length + 1 = ys.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : ys.length ≥ 1 := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega
  intro y hy
  refine Classical.byContradiction fun hno => ?_
  have hnotmem : ∀ k, k < n → f k ≠ y := fun k hk heq => hno ⟨k, hk, heq⟩
  let xs := (List.range n).map f
  let ys := (List.range n).erase y
  have hnd : xs.Nodup := by
    suffices ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → (l.map f).Nodup from
      this (List.range n) List.nodup_range (fun x hx => List.mem_range.mp hx)
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a tl ih =>
      intro hndl hall
      rw [List.nodup_cons] at hndl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hndl.2 (fun x hx => hall x (List.mem_cons_of_mem a hx))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      have heq : b = a := hinj b a (hall b (List.mem_cons_of_mem a hb)) (hall a (by simp)) hfb
      exact hndl.1 (heq ▸ hb)
  have hmem : ∀ x ∈ xs, x ∈ ys := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact (List.mem_erase_of_ne (hnotmem k hk)).mpr (List.mem_range.mpr (hbd k hk))
  have hle := hsub xs ys hnd hmem
  have hxlen : xs.length = n := by simp [xs]
  have hylen : ys.length = n - 1 := by
    simp [ys, List.length_erase_of_mem (List.mem_range.mpr hy)]
  omega

/-- Product of a list of natural numbers. -/
@[expose] def natListProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * natListProd xs

/-- Prime divisor existence: every `m ≥ 2` has a prime divisor `q ≤ m`. -/
private theorem exists_prime_dvd : ∀ m, 2 ≤ m → ∃ q, IsPrime q ∧ m % q = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.mod_self m⟩
    · unfold IsPrime at hp
      have hex : ∃ d, 2 ≤ d ∧ d < m ∧ m % d = 0 :=
        Classical.byContradiction fun hall =>
          hp ⟨hm, fun d hd hlt hmod => hall ⟨d, hd, hlt, hmod⟩⟩
      rcases hex with ⟨d, hd, hlt, hmod⟩
      rcases ih d hlt hd with ⟨q, hqp, hqmod⟩
      refine ⟨q, hqp, ?_⟩
      have hd1 : d * (m / d) = m := by have := Nat.div_add_mod m d; omega
      have hq1 : q * (d / q) = d := by have := Nat.div_add_mod d q; omega
      rw [← hd1, ← hq1, Nat.mul_assoc, Nat.mul_mod_right]

/-- Euclid's lemma for `IsPrime`: if `q` is prime and `q ∣ a * b`, then `q ∣ a` or `q ∣ b`. -/
private theorem isPrime_dvd_mul {q a b : Nat} (hq : IsPrime q) (hdvd : (a * b) % q = 0) :
    a % q = 0 ∨ b % q = 0 := by
  have hq2 : 2 ≤ q := hq.1
  by_cases ha : a % q = 0
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd a q = 1 := by
      have hle : Nat.gcd a q ≤ q := Nat.gcd_le_right a (by omega)
      have hpos : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right a (by omega)
      have hdivq : q % Nat.gcd a q = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a q)
      have hdiva : a % Nat.gcd a q = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a q)
      by_cases h1 : Nat.gcd a q = 1
      · exact h1
      · by_cases hqeq : Nat.gcd a q = q
        · rw [hqeq] at hdiva; exact absurd hdiva ha
        · exact absurd hdivq (hq.2 (Nat.gcd a q) (by omega) (by omega))
    have hcop' : Nat.Coprime q a := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
    have hqab : q ∣ a * b := Nat.dvd_of_mod_eq_zero hdvd
    exact Nat.mod_eq_zero_of_dvd (hcop'.dvd_of_dvd_mul_left hqab)

private theorem isPrime_mem_of_dvd_prod {q : Nat} (hq : IsPrime q) :
    ∀ {fs : List Nat}, (∀ r ∈ fs, IsPrime r) → (natListProd fs) % q = 0 → q ∈ fs := by
  intro fs
  induction fs with
  | nil =>
    intro _ hmod
    have : 1 % q = 1 := Nat.mod_eq_of_lt (by have := hq.1; omega)
    simp [natListProd, this] at hmod
  | cons r rs ih =>
    intro hall hmod
    simp only [natListProd] at hmod
    rcases isPrime_dvd_mul hq hmod with hr | hrs
    · have hrp := hall r (by simp)
      by_cases heq : q = r
      · simp [heq]
      · exfalso
        rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
        · exact hrp.2 q hq.1 hlt hr
        · have : r % q = r := Nat.mod_eq_of_lt hgt
          have : r ≥ 2 := hrp.1
          omega
    · exact List.mem_cons_of_mem r (ih (fun x hx => hall x (List.mem_cons_of_mem r hx)) hrs)

/-- **Elementary Lucas / Pratt Primality Theorem:**
    If `2 ≤ p < 2^65`, `fs` is a list of primes with `natListProd fs = p - 1`,
    `modPow g (p - 1) p = 1`, and for every `q ∈ fs`, `modPow g ((p - 1) / q) p ≠ 1`,
    then `IsPrime p`. -/
theorem isPrime_of_lucas {p g : Nat} {fs : List Nat}
    (hp : 2 ≤ p) (hplt : p < 2 ^ 65)
    (hprod : natListProd fs = p - 1)
    (hprimes : ∀ q ∈ fs, IsPrime q)
    (hfermat : modPow g (p - 1) p = 1)
    (hord : ∀ q ∈ fs, modPow g ((p - 1) / q) p ≠ 1) :
    IsPrime p := by
  have hp1 : p > 1 := by omega
  have hpowFull : g ^ (p - 1) % p = 1 := by
    rw [← modPow_eq hp1 (by omega)]; exact hfermat
  have hpowNz : ∀ k, k < p - 1 → g ^ k % p ≠ 0 := by
    intro k hk hzero
    have hsplit : p - 1 = k + (p - 1 - k) := by omega
    have h0 : g ^ (p - 1) % p = 0 := by
      rw [hsplit, Nat.pow_add, Nat.mul_mod, hzero, Nat.zero_mul, Nat.zero_mod]
    omega
  have hinjAux : ∀ i j, i < j → j < p - 1 → g ^ i % p = g ^ j % p → False := by
    intro i j hlt hj heq
    have hdiff : g ^ (j - i) % p = 1 := by
      have h1 : (g ^ i * g ^ (p - 1 - i)) % p = 1 := by
        rw [← Nat.pow_add, show i + (p - 1 - i) = p - 1 by omega]; exact hpowFull
      have h2 : (g ^ j * g ^ (p - 1 - i)) % p = 1 := by
        rw [Nat.mul_mod, ← heq, ← Nat.mul_mod]; exact h1
      have h3 : j + (p - 1 - i) = (p - 1) + (j - i) := by omega
      rw [← Nat.pow_add, h3, Nat.pow_add, Nat.mul_mod, hpowFull, Nat.one_mul, Nat.mod_mod] at h2
      exact h2
    let d := Nat.gcd (j - i) (p - 1)
    have hdPow : g ^ d % p = 1 := pow_gcd_mod_one hp1 (j - i) (p - 1) hdiff hpowFull
    have hdDvd : d ∣ p - 1 := Nat.gcd_dvd_right (j - i) (p - 1)
    have hdPos : 0 < d := Nat.gcd_pos_of_pos_left (p - 1) (by omega)
    have hdLt : d < p - 1 := Nat.lt_of_le_of_lt (Nat.gcd_le_left (p - 1) (by omega)) (by omega)
    have hkGe : 2 ≤ (p - 1) / d := by
      rcases hdDvd with ⟨k, hk⟩
      have hkeq : (p - 1) / d = k := by rw [hk, Nat.mul_div_cancel_left k hdPos]
      rw [hkeq]
      rcases Nat.lt_or_ge k 2 with hkl | hkg
      · have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · exact hkg
    rcases exists_prime_dvd ((p - 1) / d) hkGe with ⟨q, hqp, hqmod⟩
    have hqDvdPm1 : (p - 1) % q = 0 := by
      rcases hdDvd with ⟨k, hk⟩
      have hkeq : (p - 1) / d = k := by rw [hk, Nat.mul_div_cancel_left k hdPos]
      rw [hkeq] at hqmod
      rw [hk, Nat.mul_mod, hqmod, Nat.mul_zero, Nat.zero_mod]
    have hqMem : q ∈ fs := isPrime_mem_of_dvd_prod hqp hprimes (by rw [hprod]; exact hqDvdPm1)
    have hdDvdQ : d ∣ (p - 1) / q := by
      rcases hdDvd with ⟨k, hk⟩
      have hkeq : (p - 1) / d = k := by rw [hk, Nat.mul_div_cancel_left k hdPos]
      rw [hkeq] at hqmod
      rcases Nat.dvd_of_mod_eq_zero hqmod with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hqpos : 0 < q := by have := hqp.1; omega
      rw [hk, hm, show d * (q * m) = q * (d * m) by rw [← Nat.mul_assoc, Nat.mul_comm d q, Nat.mul_assoc]]
      exact Nat.mul_div_cancel_left (d * m) hqpos
    rcases hdDvdQ with ⟨m, hm⟩
    have hcontra : g ^ ((p - 1) / q) % p = 1 := by
      rw [hm, Nat.pow_mul, Nat.pow_mod, hdPow, Nat.one_pow, Nat.mod_eq_of_lt hp1]
    have hdivLt : (p - 1) / q < 2 ^ 65 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    exact hord q hqMem (by rw [modPow_eq hp1 hdivLt]; exact hcontra)
  have hinj : ∀ i j, i < p - 1 → j < p - 1 → g ^ i % p = g ^ j % p → i = j := by
    intro i j hi hj heq
    refine Classical.byContradiction fun hne => ?_
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hinjAux i j hlt hj heq
    · exact hinjAux j i hgt hi heq.symm
  have hsurj := fin_surj_of_inj (n := p - 1) (f := fun k => g ^ k % p - 1)
    (fun k hk => by have := Nat.mod_lt (g ^ k) (by omega : 0 < p); have := hpowNz k hk; omega)
    (fun i j hi hj heq => by
      have hi0 := hpowNz i hi; have hj0 := hpowNz j hj
      exact hinj i j hi hj (by omega))
  refine ⟨hp, fun d hd hlt hmod => ?_⟩
  rcases hsurj (d - 1) (by omega) with ⟨k, hk, hfk⟩
  have hgk : g ^ k % p = d := by have := hpowNz k hk; omega
  have hdDvdGk : g ^ k % d = 0 := by
    have h1 : p * (g ^ k / p) + d = g ^ k := by rw [← hgk]; exact Nat.div_add_mod (g ^ k) p
    rw [← h1, Nat.add_mod, Nat.mul_mod, hmod, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
      Nat.mod_self, Nat.zero_mod]
  have hdDvdFull : g ^ (p - 1) % d = 0 := by
    have hsplit : p - 1 = k + (p - 1 - k) := by omega
    rw [hsplit, Nat.pow_add, Nat.mul_mod, hdDvdGk, Nat.zero_mul, Nat.zero_mod]
  have h1mod : (g ^ (p - 1) % p) % d = 1 := by
    rw [hpowFull, Nat.mod_eq_of_lt (by omega)]
  have h0mod : (g ^ (p - 1) % p) % d = 0 := by
    have h1 : p * (g ^ (p - 1) / p) + g ^ (p - 1) % p = g ^ (p - 1) := Nat.div_add_mod _ _
    have h2 := congrArg (· % d) h1
    rw [Nat.add_mod, Nat.mul_mod, hmod, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
      Nat.mod_mod, hdDvdFull] at h2
    exact h2
  omega

/-- Certify `IsPrime 15331` (leaf of Pratt tree for `2^64 - 59`). -/
theorem isPrime_15331 : IsPrime 15331 :=
  isPrime_of_isPrimeSmall (by decide)

/-- Certify `IsPrime 5594472617641` via Lucas primality (`g = 13`). -/
theorem isPrime_5594472617641 : IsPrime 5594472617641 := by
  refine isPrime_of_lucas (p := 5594472617641) (g := 13)
    (fs := [2, 2, 2, 3, 5, 1427, 2131, 15331]) (by omega) (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_15331
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Kernel-verified primality of `2^64 - 59 = 18446744073709551557`** (Lucas certificate, `g = 2`). -/
theorem isPrime_max_u64 : IsPrime MAX_U64_PRIME := by
  refine isPrime_of_lucas (p := MAX_U64_PRIME) (g := 2)
    (fs := [2, 2, 11, 137, 547, 5594472617641]) (by decide) (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_of_isPrimeSmall (by decide)
    · exact isPrime_5594472617641
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## 3. `hash.cpp` `small_primes` & Wheel-210 `indices` Tables -/

/-- Exact 48-element `std::__1::(anonymous namespace)::small_primes` table (`[0, 2, 3, ..., 211]`). -/
@[expose] def smallPrimesTable : List Nat :=
  [0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
   131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

/-- Pure `std::lower_bound` on `smallPrimesTable` (smallest `p ∈ smallPrimesTable` with `p ≥ n`). -/
@[expose] def smallPrimesLowerBound (n : Nat) : Nat :=
  (smallPrimesTable.find? (fun p => decide (n ≤ p))).getD 211

/-- Exact 48-element `std::__1::(anonymous namespace)::indices` table (`{r < 210 | gcd(r, 210) = 1}`). -/
@[expose] def indicesTable : List Nat :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139,
   143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]

private theorem smallPrimes_all_prime_and_le :
    smallPrimesTable.all (fun p => decide (p ≤ 211) && (decide (p = 0) || isPrimeNat p)) = true := by
  decide

private theorem smallPrimes_mem_211 : 211 ∈ smallPrimesTable := by
  decide

theorem smallPrimesLowerBound_le_211 (n : Nat) :
    smallPrimesLowerBound n ≤ 211 := by
  unfold smallPrimesLowerBound
  cases hfind : smallPrimesTable.find? (fun p => decide (n ≤ p)) with
  | none => exact Nat.le_refl 211
  | some p =>
    have hmem : p ∈ smallPrimesTable := List.mem_of_find?_eq_some hfind
    have hall := List.all_eq_true.mp smallPrimes_all_prime_and_le p hmem
    have hle := (Bool.and_eq_true_iff.mp hall).1
    exact of_decide_eq_true hle

/-- `smallPrimesLowerBound n` is always `≥ n` and prime for all `1 ≤ n ≤ 211`. -/
theorem smallPrimesLowerBound_ge_and_prime :
    ∀ (k : Fin 212),
      k.val ≤ smallPrimesLowerBound k.val ∧
      (0 < k.val → isPrimeNat (smallPrimesLowerBound k.val) = true) := by
  intro k
  unfold smallPrimesLowerBound
  cases hfind : smallPrimesTable.find? (fun p => decide (k.val ≤ p)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind 211 smallPrimes_mem_211
    have hle : decide (k.val ≤ 211) = true := decide_eq_true (by omega)
    rw [hle] at hnone
    exact absurd rfl hnone
  | some p =>
    have hge : k.val ≤ p := of_decide_eq_true (List.find?_some (p := fun q => decide (k.val ≤ q)) hfind)
    have hmem : p ∈ smallPrimesTable := List.mem_of_find?_eq_some hfind
    have hall := List.all_eq_true.mp smallPrimes_all_prime_and_le p hmem
    have hpr := (Bool.and_eq_true_iff.mp hall).2
    refine ⟨hge, fun hkpos => ?_⟩
    have hpne0 : decide (p = 0) = false := decide_eq_false (by omega)
    rw [hpne0, Bool.false_or] at hpr
    exact hpr

theorem smallPrimes_sorted :
    ∀ (i j : Fin 48), i.val < j.val →
      smallPrimesTable[i.val]! < smallPrimesTable[j.val]! := by
  decide

private theorem list_find?_eq_getElem_of_first {l : List Nat} {P : Nat → Bool} {idx : Nat}
    (hidx : idx < l.length)
    (hprev : ∀ i (hi : i < idx), P (l[i]'(Nat.lt_trans hi hidx)) = false)
    (hcur : P (l[idx]'hidx) = true) :
    l.find? P = some (l[idx]'hidx) := by
  induction l generalizing idx with
  | nil => cases hidx
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hcur ⊢
      simp only [List.find?, hcur]
    | succ idx' =>
      have h0 : P a = false := hprev 0 (Nat.succ_pos idx')
      simp only [List.find?, h0, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hidx)
        (fun i hi => hprev (i + 1) (Nat.succ_lt_succ hi)) hcur

theorem smallPrimes_lb_unique (n : Nat) (_hn : n ≤ 211) (lo : Nat) (hlo : lo < 48)
    (hlt : ∀ i < lo, smallPrimesTable[i]! < n)
    (hge : n ≤ smallPrimesTable[lo]!) :
    smallPrimesTable[lo]! = smallPrimesLowerBound n := by
  have hlen : lo < smallPrimesTable.length := hlo
  have hget_bang : ∀ (i : Nat) (hi : i < smallPrimesTable.length),
      smallPrimesTable[i]! = smallPrimesTable[i]'hi := fun i hi => by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hfind : smallPrimesTable.find? (fun p => decide (n ≤ p)) = some (smallPrimesTable[lo]'hlen) := by
    apply list_find?_eq_getElem_of_first hlen
    · intro i hi
      have hlt_i := hlt i hi
      rw [hget_bang i (Nat.lt_trans hi hlen)] at hlt_i
      exact decide_eq_false (by omega)
    · rw [hget_bang lo hlen] at hge
      exact decide_eq_true hge
  unfold smallPrimesLowerBound
  rw [hfind, Option.getD_some, hget_bang lo hlen]

theorem smallPrimesTable_sorted (i j : Nat) (hij : i < j) (hj : j < 48) :
    smallPrimesTable.getD i 0 < smallPrimesTable.getD j 0 := by
  have hall : (List.range 47).all (fun k =>
      decide (smallPrimesTable.getD k 0 < smallPrimesTable.getD (k + 1) 0)) = true := by decide
  rw [List.all_eq_true] at hall
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : smallPrimesTable.getD j 0 < smallPrimesTable.getD (j + 1) 0 :=
      of_decide_eq_true (hall j (List.mem_range.mpr (by omega)))
    by_cases h : i = j
    · subst h; exact hstep
    · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

theorem indicesTable_sorted (i j : Nat) (hij : i < j) (hj : j < 48) :
    indicesTable.getD i 0 < indicesTable.getD j 0 := by
  have hall : (List.range 47).all (fun k =>
      decide (indicesTable.getD k 0 < indicesTable.getD (k + 1) 0)) = true := by decide
  rw [List.all_eq_true] at hall
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : indicesTable.getD j 0 < indicesTable.getD (j + 1) 0 :=
      of_decide_eq_true (hall j (List.mem_range.mpr (by omega)))
    by_cases h : i = j
    · subst h; exact hstep
    · exact Nat.lt_trans (ih (by omega) (by omega)) hstep

theorem smallPrimesTable_prime (i : Nat) (hi1 : 1 ≤ i) (hi2 : i < 48) :
    IsPrime (smallPrimesTable.getD i 0) := by
  have hall : (List.range 47).all (fun k => isPrimeSmall (smallPrimesTable.getD (k + 1) 0)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have := hall (i - 1) (List.mem_range.mpr (by omega))
  rw [show i - 1 + 1 = i by omega] at this
  exact isPrime_of_isPrimeSmall this

theorem smallPrimesTable_complete {p : Nat} (hp : IsPrime p) (hle : p ≤ 211) :
    ∃ i, 1 ≤ i ∧ i < 48 ∧ smallPrimesTable.getD i 0 = p := by
  have hall : (List.range 212).all (fun x =>
      decide (x < 2) || !isPrimeSmall x ||
        (List.range 47).any (fun k => smallPrimesTable.getD (k + 1) 0 == x)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have hx := hall p (List.mem_range.mpr (by omega))
  have hpSmall : isPrimeSmall p = true := isPrimeSmall_of_isPrime hp
  have hge2 : decide (p < 2) = false := by have := hp.1; simp [show ¬(p < 2) by omega]
  simp only [hge2, hpSmall, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range,
    beq_iff_eq] at hx
  rcases hx with ⟨k, hk, heq⟩
  exact ⟨k + 1, by omega, by omega, heq⟩

theorem indicesTable_coprime (i : Nat) (hi : i < 48) :
    Nat.gcd (indicesTable.getD i 0) 210 = 1 ∧ indicesTable.getD i 0 < 210 := by
  have hall : (List.range 48).all (fun k =>
      decide (Nat.gcd (indicesTable.getD k 0) 210 = 1 ∧ indicesTable.getD k 0 < 210)) = true := by
    decide
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall i (List.mem_range.mpr hi))

theorem coprime_210_mem_indices {k : Nat} (hcop : Nat.gcd k 210 = 1) :
    ∃ i, i < 48 ∧ indicesTable.getD i 0 = k % 210 := by
  have hcopMod : Nat.gcd (k % 210) 210 = 1 := by
    have h1 : Nat.gcd 210 k = Nat.gcd (k % 210) 210 := Nat.gcd_rec 210 k
    rw [← h1, Nat.gcd_comm]; exact hcop
  have hall : (List.range 210).all (fun r =>
      decide (Nat.gcd r 210 ≠ 1) ||
        (List.range 48).any (fun i => indicesTable.getD i 0 == r)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have hr := hall (k % 210) (List.mem_range.mpr (Nat.mod_lt k (by decide)))
  simp only [hcopMod, ne_eq, not_true_eq_false, decide_false, Bool.false_or, List.any_eq_true,
    List.mem_range, beq_iff_eq] at hr
  exact hr

theorem isPrime_coprime_210 {p : Nat} (hp : IsPrime p) (hgt : 7 < p) :
    Nat.gcd p 210 = 1 := by
  refine Classical.byContradiction fun hne => ?_
  have hge : 2 ≤ Nat.gcd p 210 := by
    have hpos : 0 < Nat.gcd p 210 := Nat.gcd_pos_of_pos_right p (by omega)
    omega
  rcases exists_prime_dvd (Nat.gcd p 210) hge with ⟨q, hqp, hqmod⟩
  have hqDvdP : p % q = 0 := by
    rcases Nat.gcd_dvd_left p 210 with ⟨m, hm⟩
    rcases Nat.dvd_of_mod_eq_zero hqmod with ⟨k, hk⟩
    rw [hm, hk, Nat.mul_assoc, Nat.mul_mod_right]
  have hqDvd210 : 210 % q = 0 := by
    rcases Nat.gcd_dvd_right p 210 with ⟨m, hm⟩
    rcases Nat.dvd_of_mod_eq_zero hqmod with ⟨k, hk⟩
    rw [hm, hk, Nat.mul_assoc, Nat.mul_mod_right]
  have hqLe7 : q ≤ 7 := Classical.byContradiction fun hgt7 => by
    have hlt210 : q ≤ 210 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero hqDvd210)
    have hall : (List.range 211).all (fun x =>
        decide (x ≤ 7) || decide (210 % x ≠ 0) || !isPrimeSmall x) = true := by decide
    rw [List.all_eq_true] at hall
    have hx := hall q (List.mem_range.mpr (by omega))
    have hprime : isPrimeSmall q = true := isPrimeSmall_of_isPrime hqp
    simp [show ¬(q ≤ 7) by omega, hqDvd210, hprime] at hx
  exact hp.2 q hqp.1 (by omega) hqDvdP

/-- Key wheel-210 step lemma: if `gcd(x, 210) = 1`, `x` has no divisor in `[2, d + a)`,
    `x` is not divisible by `d + a`, and `d % 210 = 1`, then `x` has no divisor in `[2, d + b)`. -/
theorem wheel_noDiv_advance {x d a b : Nat}
    (hcop : Nat.gcd x 210 = 1)
    (hdmod : d % 210 = 1)
    (hab : a < b) (hb : b ≤ 210)
    (hgap : ∀ r, a < r → r < b → Nat.gcd ((1 + r) % 210) 210 ≠ 1)
    (hprev : ∀ k, 2 ≤ k → k < d + a → x % k ≠ 0)
    (hcur : x % (d + a) ≠ 0) :
    ∀ k, 2 ≤ k → k < d + b → x % k ≠ 0 := by
  intro k hk hlt hmod
  by_cases h1 : k < d + a
  · exact hprev k hk h1 hmod
  · by_cases h2 : k = d + a
    · subst h2; exact hcur hmod
    · have hcopK : Nat.gcd k 210 = 1 := Classical.byContradiction fun hne => by
        have hgPos : 0 < Nat.gcd k 210 := Nat.gcd_pos_of_pos_right k (by omega)
        have hgDvdX : Nat.gcd k 210 ∣ x :=
          Nat.dvd_trans (Nat.gcd_dvd_left k 210) (Nat.dvd_of_mod_eq_zero hmod)
        have hgDvd210 : Nat.gcd k 210 ∣ 210 := Nat.gcd_dvd_right k 210
        have hgDvdG : Nat.gcd k 210 ∣ Nat.gcd x 210 := Nat.dvd_gcd hgDvdX hgDvd210
        rw [hcop] at hgDvdG
        have := Nat.le_of_dvd (by omega) hgDvdG
        omega
      let r := k - d
      have hr : a < r ∧ r < b := by omega
      have hkmod : k % 210 = (1 + r) % 210 := by
        have hkeq : k = d + r := by omega
        rw [hkeq, Nat.add_mod, hdmod, Nat.mod_eq_of_lt (show r < 210 by omega)]
      have hcopR : Nat.gcd ((1 + r) % 210) 210 = 1 := by
        have h1 : Nat.gcd 210 k = Nat.gcd (k % 210) 210 := Nat.gcd_rec 210 k
        rw [← hkmod, ← h1, Nat.gcd_comm]; exact hcopK
      exact hgap r hr.1 hr.2 hcopR

/-! ## 4. Exact Specification `IsNextPrime` & Uniqueness -/

/-- Predicate characterizing the exact output of `std::__1::__next_prime(n)`. -/
@[expose] def IsNextPrime (n p : Nat) : Prop :=
  (n = 0 ∧ p = 0) ∨
  (1 ≤ n ∧ n ≤ p ∧ IsPrime p ∧ ∀ k, n ≤ k → k < p → ¬ IsPrime k)

theorem isNextPrime_unique {n p1 p2 : Nat} (h1 : IsNextPrime n p1) (h2 : IsNextPrime n p2) :
    p1 = p2 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨hn1, hle1, hp1, hmin1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hn2, _, _, _⟩
    · rfl
    · omega
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, hle2, hp2, hmin2⟩
    · omega
    · refine Classical.byContradiction fun hne => ?_
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin2 p1 hle1 hlt hp1
      · exact hmin1 p2 hle2 hgt hp2

/-- For every `n ≤ 211`, `smallPrimesLowerBound n` satisfies `IsNextPrime`. -/
theorem smallPrimesLowerBound_isNextPrime {n : Nat} (hn : n ≤ 211) :
    IsNextPrime n (smallPrimesLowerBound n) := by
  by_cases h0 : n = 0
  · subst h0
    exact Or.inl ⟨rfl, by decide⟩
  · right
    have hgp := smallPrimesLowerBound_ge_and_prime ⟨n, by omega⟩
    dsimp only at hgp
    have hle : n ≤ smallPrimesLowerBound n := hgp.1
    have hp : IsPrime (smallPrimesLowerBound n) := isPrimeNat_eq_true_iff.mp (hgp.2 (by omega))
    refine ⟨by omega, hle, hp, fun k hnk hkp hkPrime => ?_⟩
    have hkle211 : k ≤ 211 := Nat.le_trans (Nat.le_of_lt hkp) (smallPrimesLowerBound_le_211 n)
    rcases smallPrimesTable_complete hkPrime hkle211 with ⟨i, _, hi, hget⟩
    have hmem : k ∈ smallPrimesTable := by
      have hi' : i < smallPrimesTable.length := hi
      have hge' : smallPrimesTable[i]'hi' = k := by
        simpa [List.getD, List.getElem?_eq_getElem hi'] using hget
      rw [← hge']
      exact List.getElem_mem hi'
    cases hf : smallPrimesTable.find? (fun q => decide (n ≤ q)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf k hmem
      have htrue : decide (n ≤ k) = true := decide_eq_true hnk
      rw [htrue] at hnone
      exact absurd rfl hnone
    | some p =>
      unfold smallPrimesLowerBound at hkp
      rw [hf, Option.getD_some] at hkp
      rcases List.find?_eq_some_iff_append.mp hf with ⟨_, as, bs, heqL, hnoneAs⟩
      have hmem' : k ∈ as ++ p :: bs := heqL ▸ hmem
      rcases List.mem_append.mp hmem' with hkAs | hkTail
      · have hbad := hnoneAs k hkAs
        simp [hnk] at hbad
      · rcases List.mem_cons.mp hkTail with rfl | hkBs
        · omega
        · rcases List.getElem_of_mem hkBs with ⟨j, hj, hkj⟩
          have hlenEq : smallPrimesTable.length = as.length + 1 + bs.length := by
            rw [heqL, List.length_append, List.length_cons]; omega
          have hlen48 : smallPrimesTable.length = 48 := rfl
          have hpAt : smallPrimesTable.getD as.length 0 = p := by
            have hlt : as.length < smallPrimesTable.length := by omega
            simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            simp [heqL]
          have hkAt : smallPrimesTable.getD (as.length + 1 + j) 0 = k := by
            have hlt : as.length + 1 + j < smallPrimesTable.length := by omega
            simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            have : (as ++ p :: bs)[as.length + 1 + j]'(by rw [← heqL]; exact hlt) = bs[j]'hj := by
              rw [List.getElem_append_right (by omega)]
              have hsub : as.length + 1 + j - as.length = j + 1 := by omega
              simp [hsub]
            rw [← hkj]
            simpa [heqL] using this
          have hsorted := smallPrimesTable_sorted as.length (as.length + 1 + j) (by omega) (by omega)
          rw [hpAt, hkAt] at hsorted
          omega

end VerifiedLibraries.Libcxx.Pure

end
