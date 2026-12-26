/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Float
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable

/-!
# IEEE-754 `f32` Rehash-Trigger & Target-Bucket Models for LLVM `libc++` `<__hash_table>`

AArch64-faithful IEEE-754 single-precision (`f32`) `max_load_factor` rehash trigger and
target-bucket calculations matching AArch64 `ucvtf`/`fmul`/`fcmp`/`fdiv`/`fcvtpu` and
`libc++`'s two-branch `__rehash` logic, plus exact bounds for the default
`max_load_factor = 1.0f` (`0x3f800000#32`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Pure

open AsmCore Arm64

/-! ## 1. IEEE-754 `f32` Rehash Trigger & Target-Bucket Calculations -/

/-- IEEE-754 single-precision load-factor check (`mlf * float(bc) < float(sz + 1)`),
    matching AArch64 `ucvtf s1, x_sz1; ucvtf s2, x_bc; fmul s2, mlf, s2; fcmp s2, s1`. -/
@[expose] public def htRehashTrigger (sz bc : Nat) (mlf : BitVec 32) : Bool :=
  let s1 := evalIntToFp32_64 true (BitVec.ofNat 64 (sz + 1))
  let s2 := evalFp2Op32 0#4 mlf (evalIntToFp32_64 true (BitVec.ofNat 64 bc))
  !(ConditionHolds .PL (evalFpCmp32 false s2 s1))

/-- Rehash predicate for `__node_insert_multi_prepare` (`bc == 0 || mlf * float(bc) < float(sz + 1)`). -/
@[expose] public def htMultiNeedsRehash (sz bc : Nat) (mlf : BitVec 32) : Bool :=
  (bc == 0) || htRehashTrigger sz bc mlf

/-- Minimum bucket count from the load-factor bound (`ceil((sz + 1) / mlf)`),
    matching AArch64 `ucvtf s1, x_sz1; fdiv s0, s1, mlf; fcvtpu x, s0`. -/
@[expose] public def htRehashMinBuckets (sz : Nat) (mlf : BitVec 32) : BitVec 64 :=
  let s1 := evalIntToFp32_64 true (BitVec.ofNat 64 (sz + 1))
  let s0 := evalFp2Op32 1#4 s1 mlf
  evalFpToInt64_32 true 1#2 s0

/-- Nonzero power-of-two test on 64-bit bucket counts (`bc != 0 && (bc & (bc - 1)) == 0`). -/
@[expose] public def htIsPower2 (bc : BitVec 64) : Bool :=
  (bc != 0#64) && ((bc &&& (bc - 1#64)) == 0#64)

/-- `libc++` `__is_hash_power2(bc)`: power of two strictly greater than `2` (`bc ≥ 3`). -/
@[expose] public def htIsHashPower2 (bc : BitVec 64) : Bool :=
  decide (3#64 ≤ bc) && ((bc &&& (bc - 1#64)) == 0#64)

/-- Growth-factor doubling step (`2 * bc + (!__is_hash_power2(bc))` mod `2^64`). -/
@[expose] public def htRehashDoubled (bc : BitVec 64) : BitVec 64 :=
  let chash : BitVec 64 := if htIsHashPower2 bc then 0#64 else 1#64
  (bc <<< 1) ||| chash

/-- Pre-prime target bucket count (`max (2 * bc + (!__is_hash_power2(bc))) (ceil((sz + 1) / mlf))`). -/
@[expose] public def htRehashTarget (sz bc : Nat) (mlf : BitVec 32) : BitVec 64 :=
  let doubled := htRehashDoubled (BitVec.ofNat 64 bc)
  let ceilN := htRehashMinBuckets sz mlf
  if ceilN < doubled then doubled else ceilN

/-- Post-rehash bucket count computed by `libc++`'s two-branch `__rehash` logic given `nextPrime`:
    `1 ↦ 2`, power of two `n ↦ n`, otherwise `nextPrime n`. -/
@[expose] public def htRehashNewBc (sz bc : Nat) (mlf : BitVec 32)
    (nextPrime : BitVec 64 → BitVec 64) : BitVec 64 :=
  let n := htRehashTarget sz bc mlf
  if n == 1#64 then 2#64
  else if (n &&& (n - 1#64)) == 0#64 then n
  else nextPrime n

/-- Relational post-rehash bucket count specification matching `libc++`'s two-branch `__rehash`
    logic against `IsNextPrime`. -/
@[expose] public def htRehashTargetProp (sz bc : Nat) (mlf : BitVec 32)
    (newBc : BitVec 64) : Prop :=
  let n := htRehashTarget sz bc mlf
  if n = 1#64 then newBc = 2#64
  else if (n &&& (n - 1#64)) = 0#64 then newBc = n
  else IsNextPrime n.toNat newBc.toNat

/-- Prime upper bound (`5 * 2^25 + 1 = 167772161 > 2^26`) capping `__next_prime` during rehash
    when `sz + 1 ≤ 2^24` under `max_load_factor = 1.0f`. -/
@[expose] public def htRehashMaxPrime : Nat := 167772161

public theorem htRehashTrigger_toNat (size bc : BitVec 64) (mlf : BitVec 32) :
    htRehashTrigger size.toNat bc.toNat mlf =
      !(ConditionHolds .PL (evalFpCmp32 false
        (evalFp2Op32 0#4 mlf (evalIntToFp32_64 true bc))
        (evalIntToFp32_64 true (size + 1#64)))) := by
  unfold htRehashTrigger
  have hbc : BitVec.ofNat 64 bc.toNat = bc :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bc.isLt)
  have hsz : BitVec.ofNat 64 (size.toNat + 1) = size + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  rw [hbc, hsz]

public theorem htRehashMinBuckets_toNat (size : BitVec 64) (mlf : BitVec 32) :
    htRehashMinBuckets size.toNat mlf =
      evalFpToInt64_32 true 1#2
        (evalFp2Op32 1#4 (evalIntToFp32_64 true (size + 1#64)) mlf) := by
  unfold htRehashMinBuckets
  have hsz : BitVec.ofNat 64 (size.toNat + 1) = size + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  rw [hsz]

private theorem nat_shl1_or1 (x : Nat) : (x <<< 1) ||| 1 = 2 * x + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h1 : (1 : Nat) % 2 = 1 := rfl
    have h2 : (2 * x + 1) % 2 = 1 := by omega
    rw [h1, h2]
    simp
  | succ k =>
    rw [Nat.testBit_or, Nat.testBit_shiftLeft,
      show (1 : Nat).testBit (k + 1) = false by rw [Nat.testBit_succ]; simp,
      Bool.or_false,
      show decide (1 ≤ k + 1) = true from decide_eq_true (by omega),
      Bool.true_and, Nat.succ_sub_one, Nat.testBit_succ,
      show (2 * x + 1) / 2 = x by omega]

public theorem htRehashDoubled_eq_add (bc : BitVec 64) :
    htRehashDoubled bc = 2#64 * bc + (if htIsHashPower2 bc then 0#64 else 1#64) := by
  unfold htRehashDoubled
  dsimp only []
  have hsh : bc <<< 1 = 2#64 * bc := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq, Nat.mul_comm]
  split
  · rw [hsh]
    apply BitVec.eq_of_toNat_eq
    simp
  · rw [hsh]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h2 : (2 % 2 ^ 64 * bc.toNat) % 2 ^ 64 = 2 * (bc.toNat % 2 ^ 63) := by
      have : 2 % 2 ^ 64 = 2 := rfl
      rw [this]
      omega
    have h1 : 1 % 2 ^ 64 = 1 := rfl
    rw [h2, h1, Nat.mod_eq_of_lt (by omega : 2 * (bc.toNat % 2 ^ 63) + 1 < 2 ^ 64)]
    have hmul : 2 * (bc.toNat % 2 ^ 63) = (bc.toNat % 2 ^ 63) <<< 1 := by
      rw [Nat.shiftLeft_eq]; omega
    calc (2 * (bc.toNat % 2 ^ 63)) ||| 1
      _ = ((bc.toNat % 2 ^ 63) <<< 1) ||| 1 := by rw [hmul]
      _ = 2 * (bc.toNat % 2 ^ 63) + 1 := nat_shl1_or1 (bc.toNat % 2 ^ 63)

public theorem htRehashTarget_ge_minBuckets (sz bc : Nat) (mlf : BitVec 32) :
    (htRehashMinBuckets sz mlf).toNat ≤ (htRehashTarget sz bc mlf).toNat := by
  unfold htRehashTarget
  dsimp only []
  split
  · rename_i hlt
    rw [BitVec.lt_def] at hlt
    omega
  · exact Nat.le_refl _

public theorem htRehashTarget_gt {sz bc : Nat} {mlf : BitVec 32} (hbcLt : bc < 2 ^ 63) :
    bc < (htRehashTarget sz bc mlf).toNat := by
  have hdoub : bc < (htRehashDoubled (BitVec.ofNat 64 bc)).toNat := by
    rw [htRehashDoubled_eq_add]
    have hbcNat : (BitVec.ofNat 64 bc).toNat = bc := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    by_cases h0 : bc = 0
    · subst h0
      have hpow : htIsHashPower2 (BitVec.ofNat 64 0) = false := by decide
      simp [hpow]
    · split
      · simp only [BitVec.add_zero, BitVec.toNat_mul, BitVec.toNat_ofNat, hbcNat]
        rw [Nat.mod_eq_of_lt (by omega : 2 % 2 ^ 64 * bc < 2 ^ 64)]
        have : 2 % 2 ^ 64 = 2 := rfl
        omega
      · simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbcNat]
        have h1 : 2 % 2 ^ 64 = 2 := rfl
        have h2 : 1 % 2 ^ 64 = 1 := rfl
        rw [h1, h2, Nat.mod_eq_of_lt (by omega : 2 * bc < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * bc + 1 < 2 ^ 64)]
        omega
  unfold htRehashTarget
  dsimp only []
  split
  · exact hdoub
  · rename_i hnot
    rw [BitVec.lt_def] at hnot
    omega

public theorem htRehashTargetProp_unique {sz bc : Nat} {mlf : BitVec 32} {p1 p2 : BitVec 64}
    (h1 : htRehashTargetProp sz bc mlf p1) (h2 : htRehashTargetProp sz bc mlf p2) :
    p1 = p2 := by
  unfold htRehashTargetProp at h1 h2
  dsimp only [] at h1 h2
  split at h1
  · split at h2
    · exact h1.trans h2.symm
    · contradiction
  · rename_i hne1
    simp only [hne1, ↓reduceIte] at h2
    split at h1
    · rename_i hpow
      simp only [hpow, ↓reduceIte] at h2
      exact h1.trans h2.symm
    · rename_i hnpow
      simp only [hnpow, ↓reduceIte] at h2
      exact BitVec.eq_of_toNat_eq (isNextPrime_unique h1 h2)

public theorem htRehashNewBc_targetProp {sz bc : Nat} {mlf : BitVec 32}
    {nextPrime : BitVec 64 → BitVec 64}
    (hnp : ∀ x : BitVec 64, x.toNat ≤ MAX_U64_PRIME → IsNextPrime x.toNat (nextPrime x).toNat)
    (hle : (htRehashTarget sz bc mlf).toNat ≤ MAX_U64_PRIME) :
    htRehashTargetProp sz bc mlf (htRehashNewBc sz bc mlf nextPrime) := by
  unfold htRehashTargetProp htRehashNewBc
  dsimp only []
  generalize htDef : htRehashTarget sz bc mlf = n at hle ⊢
  by_cases h1 : n = 1#64
  · simp [h1]
  · by_cases hpow : (n &&& (n - 1#64)) = 0#64
    · simp [h1, hpow]
    · simp only [h1, hpow, ↓reduceIte, beq_iff_eq]
      exact hnp n hle

/-! ### IEEE-754 `f32` Helpers for `max_load_factor = 1.0f` (`0x3f800000#32`) -/

private theorem log2_pow_bounds {n : Nat} (hpos : 0 < n) :
    2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) :=
  ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

private theorem log2_le_of_lt_pow {n k : Nat} (h : n < 2 ^ (k + 1)) : Nat.log2 n ≤ k := by
  refine Classical.byContradiction fun hgt => ?_
  have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (fun h0 => by subst h0; simp at hgt)
  omega

private theorem log2_ge_of_pow_le {n k : Nat} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) h
  have hlt := (log2_pow_bounds hpos).2
  refine Classical.byContradiction fun hlt' => ?_
  have hp : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem nat_shift23_or_eq_add {e f : Nat} (hf : f < 2 ^ 23) :
    (e <<< 23) ||| f = e * 2 ^ 23 + f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm e (2 ^ 23),
    Nat.testBit_two_pow_mul_add _ hf]
  by_cases hi : i < 23
  · have hge : ¬ (23 ≤ i) := by omega
    simp [hi, hge]
  · have hge : 23 ≤ i := by omega
    have hfBit : f.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by omega) hge))
    simp [hi, hge, hfBit]

private theorem packNat32_eq {e f : Nat} (he : e < 256) (hf : f < 2 ^ 23) :
    fpFormat32.packNat false e f = e * 2 ^ 23 + f := by
  unfold FpFormat.packNat fpFormat32
  dsimp only []
  rw [Nat.mod_eq_of_lt (show e < 1 <<< 8 by simpa using he),
      Nat.mod_eq_of_lt (show f < 1 <<< 23 by simpa using hf)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or]
  exact nat_shift23_or_eq_add hf

private theorem unpackRaw32_pack {e f : Nat} (he : e < 256) (hf : f < 2 ^ 23) :
    fpFormat32.unpackRaw (e * 2 ^ 23 + f) = (false, e, f) := by
  unfold FpFormat.unpackRaw fpFormat32
  dsimp only []
  have hshr31 : (e * 2 ^ 23 + f) >>> 31 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
  have hshr23 : (e * 2 ^ 23 + f) >>> 23 = e := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm e (2 ^ 23),
      Nat.mul_add_div (Nat.two_pow_pos 23), Nat.div_eq_of_lt hf, Nat.add_zero]
  have handE : e &&& (1 <<< 8 - 1) = e := by
    rw [show (1 <<< 8 - 1 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt he
  have handF : (e * 2 ^ 23 + f) &&& (1 <<< 23 - 1) = f := by
    rw [show (1 <<< 23 - 1 : Nat) = 2 ^ 23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_add_mod_self_right]
    exact Nat.mod_eq_of_lt hf
  simp only [hshr31, hshr23, handE, handF]
  rfl

private theorem fpFormat32_bias : fpFormat32.bias = 127 := by decide
private theorem fpFormat32_maxExp : fpFormat32.maxExp = 255 := by decide
private theorem fpFormat32_fracBits : fpFormat32.fracBits = 23 := by decide
private theorem fpFormat32_minExp2 : fpFormat32.minExp2 = -149 := by decide
private theorem fpFormat32_maxExp2 : fpFormat32.maxExp2 = 104 := by decide

private theorem toNat_ofNat32_fpWidth (k : Nat) (hk : k < 2 ^ 32) :
    @BitVec.toNat fpFormat32.width (BitVec.ofNat 32 k) = k := by
  change (BitVec.ofNat 32 k).toNat = k
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hk

private theorem unpackFp_finite_of_parts (fmt : FpFormat) (x : BitVec fmt.width)
    (raw : Nat) (sign : Bool) (exp frac : Nat) (s : Bool) (sig : Nat) (exp2 : Int)
    (hraw : x.toNat = raw)
    (hur : fmt.unpackRaw raw = (sign, exp, frac))
    (hneMax : (exp == fmt.maxExp) = false)
    (hne0 : (exp == 0) = false)
    (huf : fmt.unpackFinite raw = (s, sig, exp2)) :
    fmt.unpackFp x = .finite s sig exp2 := by
  unfold FpFormat.unpackFp
  dsimp only []
  rw [hraw, hur]
  dsimp only []
  rw [hneMax, hne0]
  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  rw [huf]

private theorem unpackFinite32_pack {e f : Nat} (he1 : 1 ≤ e) (he2 : e < 255) (hf : f < 2 ^ 23) :
    fpFormat32.unpackFinite (e * 2 ^ 23 + f) = (false, 2 ^ 23 + f, Int.ofNat e - 150) := by
  unfold FpFormat.unpackFinite
  rw [unpackRaw32_pack (by omega) hf]
  have hne0 : (e == 0) = false := beq_false_of_ne (by omega)
  dsimp only []
  rw [hne0, fpFormat32_bias, fpFormat32_fracBits]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hor : (1 <<< 23) ||| f = 2 ^ 23 + f := by
    have h := nat_shift23_or_eq_add (e := 1) hf
    rw [Nat.one_mul] at h; exact h
  have hexp : Int.ofNat e - (127 : Int) - Int.ofNat 23 = Int.ofNat e - 150 := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hor, hexp]

private theorem unpackFp32_pack {e f : Nat} (he1 : 1 ≤ e) (he2 : e < 255) (hf : f < 2 ^ 23) :
    fpFormat32.unpackFp (BitVec.ofNat 32 (e * 2 ^ 23 + f)) =
      .finite false (2 ^ 23 + f) (Int.ofNat e - 150) :=
  unpackFp_finite_of_parts fpFormat32 (BitVec.ofNat 32 (e * 2 ^ 23 + f))
    (e * 2 ^ 23 + f) false e f false (2 ^ 23 + f) (Int.ofNat e - 150)
    (toNat_ofNat32_fpWidth _ (by omega))
    (unpackRaw32_pack (by omega) hf)
    (by rw [fpFormat32_maxExp]; exact beq_false_of_ne (by omega))
    (beq_false_of_ne (by omega))
    (unpackFinite32_pack he1 he2 hf)

private theorem rshiftWithRoundSticky_shl_exact {maxW x k : Nat}
    (hk1 : 1 ≤ k) (hkLe : k ≤ maxW) :
    rshiftWithRoundSticky maxW (x <<< k) k false = (x, false, false) := by
  unfold rshiftWithRoundSticky
  have hle : ¬ (k > maxW) := by omega
  simp only [hle, ↓reduceIte, Bool.or_false]
  have hq : (x <<< k) >>> k = x := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
  have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have h := Nat.pow_succ 2 (k - 1)
    rw [show (k - 1).succ = k by omega] at h
    rw [h, Nat.mul_comm]
  have hr : ((x <<< k) >>> (k - 1)) &&& 1 = 0 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hp, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.and_one_is_mod]
    omega
  have hs : (x <<< k) &&& ((1 <<< (k - 1)) - 1) = 0 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
      hp, ← Nat.mul_assoc, Nat.mul_mod_left]
  rw [hq, hr, hs]
  rfl

private theorem roundDyadic32_of_parts (sig bits : Nat) (exp2 eNorm : Int)
    (q : Nat) (rb sb : Bool) (qR qF : Nat) (eF : Int)
    (hpos : 1 ≤ sig) (hbits : Nat.log2 sig + 1 = bits)
    (heNorm : exp2 + Int.ofNat bits - 24 = eNorm)
    (hnotTiny : ¬ (eNorm < -149))
    (hqrs : (if exp2 - eNorm ≥ 0 then
              (sig <<< (exp2 - eNorm).toNat, false, false)
            else rshiftWithRoundSticky (bits + 1) sig (-(exp2 - eNorm)).toNat false) = (q, rb, sb))
    (hqR : (if fpRoundIncrement false .RNE ((q &&& 1) != 0) rb sb = true then q + 1 else q) = qR)
    (hqFeF : (if qR ≥ 2 ^ 24 then (qR >>> 1, eNorm + 1) else (qR, eNorm)) = (qF, eF))
    (hnotMax : ¬ (eF > 104)) (hqLo : 2 ^ 23 ≤ qF) :
    (roundDyadic fpFormat32 .RNE false sig exp2 false).1 =
      fpFormat32.packNat false ((eF - (-149 : Int) + 1).toNat) (qF - 2 ^ 23) := by
  unfold roundDyadic
  have hsig0 : (sig == 0) = false := beq_false_of_ne (by omega)
  have htiny : decide (eNorm < -149) = false := decide_eq_false hnotTiny
  have h1sh24 : (1 <<< (23 + 1) : Nat) = 2 ^ 24 := rfl
  have h1sh23 : (1 <<< 23 : Nat) = 2 ^ 23 := rfl
  have h24 : Int.ofNat (23 + 1) = (24 : Int) := rfl
  have h0 : (false && !false) = false := rfl
  rw [hsig0, h0, fpFormat32_fracBits, fpFormat32_minExp2, fpFormat32_maxExp2, h1sh24, h1sh23]
  simp only [Bool.false_eq_true, ↓reduceIte, hbits, h24, heNorm, htiny, hqrs, hqR, hqFeF]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnotMax),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (qF < 2 ^ 23)))]

private theorem evalIntToFp32_exact_lt24 {n : Nat} (hpos : 1 ≤ n) (hlt : n < 2 ^ 24) :
    let bits := Nat.log2 n + 1
    let e := bits + 126
    let f := (n <<< (24 - bits)) - 2 ^ 23
    127 ≤ e ∧ e ≤ 150 ∧ f < 2 ^ 23 ∧
    evalIntToFp32_64 true (BitVec.ofNat 64 n) = BitVec.ofNat 32 (e * 2 ^ 23 + f) := by
  dsimp only []
  have hbnd := log2_pow_bounds (by omega : 0 < n)
  have hlogLe : Nat.log2 n ≤ 23 := log2_le_of_lt_pow (k := 23) hlt
  generalize hbitsDef : Nat.log2 n + 1 = bits
  have hshBounds : 2 ^ 23 ≤ n <<< (24 - bits) ∧ n <<< (24 - bits) < 2 ^ 24 := by
    have hp1 : 2 ^ Nat.log2 n * 2 ^ (24 - bits) = 2 ^ 23 := by rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ (Nat.log2 n + 1) * 2 ^ (24 - bits) = 2 ^ 24 := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.shiftLeft_eq]
    exact ⟨calc 2 ^ 23 = 2 ^ Nat.log2 n * 2 ^ (24 - bits) := hp1.symm
        _ ≤ n * 2 ^ (24 - bits) := Nat.mul_le_mul_right _ hbnd.1,
      calc n * 2 ^ (24 - bits) < 2 ^ (Nat.log2 n + 1) * 2 ^ (24 - bits) :=
          Nat.mul_lt_mul_of_pos_right hbnd.2 (Nat.two_pow_pos _)
        _ = 2 ^ 24 := hp2⟩
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold evalIntToFp32_64 evalFixedToFp32_64 fixedToFp
  have htoNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnz : (BitVec.ofNat 64 n == 0#64) = false := beq_false_of_ne fun h => by
    have := congrArg BitVec.toNat h; rw [htoNat] at this; simp at this; omega
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and, htoNat,
    show (-Int.ofNat 0 : Int) = 0 from rfl]
  have hshEq : ((0 : Int) - (0 + Int.ofNat bits - 24)).toNat = 24 - bits := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hbiEq : ((0 : Int) + Int.ofNat bits - 24 - (-149 : Int) + 1).toNat = bits + 126 := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hr := roundDyadic32_of_parts n bits 0 (0 + Int.ofNat bits - 24)
    (n <<< (24 - bits)) false false (n <<< (24 - bits)) (n <<< (24 - bits))
    (0 + Int.ofNat bits - 24) hpos hbitsDef rfl
    (by simp only [Int.ofNat_eq_natCast]; omega)
    (by simp only [show (0 : Int) - (0 + Int.ofNat bits - 24) ≥ 0 by simp only [Int.ofNat_eq_natCast]; omega,
          ↓reduceIte, hshEq])
    (by simp [fpRoundIncrement])
    (by simp only [show ¬ (n <<< (24 - bits) ≥ 2 ^ 24) by omega, ↓reduceIte])
    (by simp only [Int.ofNat_eq_natCast]; omega) hshBounds.1
  rw [hr, hbiEq, packNat32_eq (by omega) (by omega)]
  rfl

private theorem evalIntToFp32_ge_pow24 {n : Nat} (hge : 2 ^ 24 ≤ n) (hlt : n < 2 ^ 64) :
    ∃ e f : Nat, Nat.log2 n + 127 ≤ e ∧ e ≤ Nat.log2 n + 128 ∧ f < 2 ^ 23 ∧
      evalIntToFp32_64 true (BitVec.ofNat 64 n) = BitVec.ofNat 32 (e * 2 ^ 23 + f) := by
  have hlogGe : 24 ≤ Nat.log2 n := log2_ge_of_pow_le hge
  have hlogLe : Nat.log2 n ≤ 63 := log2_le_of_lt_pow (k := 63) hlt
  have hbnd := log2_pow_bounds (by omega : 0 < n)
  generalize hbitsDef : Nat.log2 n + 1 = bits
  unfold evalIntToFp32_64 evalFixedToFp32_64 fixedToFp
  have htoNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hnz : (BitVec.ofNat 64 n == 0#64) = false := beq_false_of_ne fun h => by
    have := congrArg BitVec.toNat h; rw [htoNat] at this; simp at this; omega
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and, htoNat,
    show (-Int.ofNat 0 : Int) = 0 from rfl]
  have hshEq : (-((0 : Int) - (0 + Int.ofNat bits - 24))).toNat = bits - 24 := by
    simp only [Int.ofNat_eq_natCast]; omega
  generalize hrDef : rshiftWithRoundSticky (bits + 1) n (bits - 24) false = r
  rcases r with ⟨q, rb, sb⟩
  have hqBounds : 2 ^ 23 ≤ q ∧ q < 2 ^ 24 := by
    have hqEq : q = n >>> (bits - 24) := by
      have := congrArg Prod.fst hrDef.symm
      unfold rshiftWithRoundSticky at this
      simp only [show ¬ (bits - 24 > bits + 1) by omega, ↓reduceIte] at this
      exact this
    rw [hqEq, Nat.shiftRight_eq_div_pow]
    have hp1 : 2 ^ Nat.log2 n = 2 ^ 23 * 2 ^ (bits - 24) := by rw [← Nat.pow_add]; congr 1; omega
    have hp2 : 2 ^ (Nat.log2 n + 1) = 2 ^ 24 * 2 ^ (bits - 24) := by rw [← Nat.pow_add]; congr 1; omega
    exact ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (hp1 ▸ hbnd.1),
           (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hp2 ▸ hbnd.2)⟩
  generalize hqRDef : (if fpRoundIncrement false .RNE ((q &&& 1) != 0) rb sb = true then q + 1 else q) = qR
  have hqRBounds : 2 ^ 23 ≤ qR ∧ qR ≤ 2 ^ 24 := by rw [← hqRDef]; split <;> omega
  have hbi : ((0 : Int) + Int.ofNat bits - 24 - (-149 : Int) + 1).toNat = bits + 126 := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hshiftNeg : ¬ ((0 : Int) - (0 + Int.ofNat bits - 24) ≥ 0) := by
    simp only [Int.ofNat_eq_natCast]; omega
  by_cases hcarry : qR ≥ 2 ^ 24
  · have hshr : qR >>> 1 = 2 ^ 23 := by
      rw [show qR = 2 ^ 24 by omega, Nat.shiftRight_eq_div_pow,
        show 2 ^ 24 = 2 ^ 23 * 2 ^ 1 from rfl, Nat.mul_div_cancel _ (by omega)]
    have hr := roundDyadic32_of_parts n bits 0 (0 + Int.ofNat bits - 24)
      q rb sb qR (2 ^ 23) (0 + Int.ofNat bits - 24 + 1) (by omega) hbitsDef rfl
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [hshiftNeg, ↓reduceIte, hshEq, hrDef])
      hqRDef (by simp only [hcarry, ↓reduceIte, hshr])
      (by simp only [Int.ofNat_eq_natCast]; omega) (by omega)
    have hbi1 : ((0 : Int) + Int.ofNat bits - 24 + 1 - (-149 : Int) + 1).toNat = bits + 127 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hbi1, Nat.sub_self, packNat32_eq (by omega) (by omega)] at hr
    exact ⟨bits + 127, 0, by omega, by omega, by omega, by change BitVec.ofNat 32 _ = _; rw [hr]⟩
  · have hr := roundDyadic32_of_parts n bits 0 (0 + Int.ofNat bits - 24)
      q rb sb qR qR (0 + Int.ofNat bits - 24) (by omega) hbitsDef rfl
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [hshiftNeg, ↓reduceIte, hshEq, hrDef])
      hqRDef (by simp only [hcarry, ↓reduceIte])
      (by simp only [Int.ofNat_eq_natCast]; omega) (by omega)
    rw [hbi, packNat32_eq (by omega) (by omega)] at hr
    exact ⟨bits + 126, qR - 2 ^ 23, by omega, by omega, by omega,
      by change BitVec.ofNat 32 _ = _; rw [hr]⟩

private theorem evalIntToFp32_pow24 :
    evalIntToFp32_64 true (BitVec.ofNat 64 (2 ^ 24)) = BitVec.ofNat 32 (151 * 2 ^ 23 + 0) := by
  have hlog : Nat.log2 (2 ^ 24) + 1 = 25 := by
    have := log2_ge_of_pow_le (n := 2 ^ 24) (k := 24) (Nat.le_refl _)
    have := log2_le_of_lt_pow (n := 2 ^ 24) (k := 24) (by omega)
    omega
  unfold evalIntToFp32_64 evalFixedToFp32_64 fixedToFp
  have htoNat : (BitVec.ofNat 64 (2 ^ 24)).toNat = 2 ^ 24 := by rw [BitVec.toNat_ofNat]
  have hnz : (BitVec.ofNat 64 (2 ^ 24) == 0#64) = false := beq_false_of_ne fun h => by
    have := congrArg BitVec.toNat h; rw [htoNat] at this; simp at this
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and, htoNat,
    show (-Int.ofNat 0 : Int) = 0 from rfl]
  have hsh1 : (-((0 : Int) - (0 + Int.ofNat 25 - 24))).toNat = 1 := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hrsh : rshiftWithRoundSticky (25 + 1) (2 ^ 24) 1 false = (2 ^ 23, false, false) := by
    have h := rshiftWithRoundSticky_shl_exact (maxW := 26) (x := 2 ^ 23) (k := 1) (by omega) (by omega)
    simpa [Nat.shiftLeft_eq] using h
  have hr := roundDyadic32_of_parts (2 ^ 24) 25 0 (0 + Int.ofNat 25 - 24)
    (2 ^ 23) false false (2 ^ 23) (2 ^ 23) (0 + Int.ofNat 25 - 24) (by omega) hlog rfl
    (by simp only [Int.ofNat_eq_natCast]; omega)
    (by simp only [show ¬ ((0 : Int) - (0 + Int.ofNat 25 - 24) ≥ 0) by
          simp only [Int.ofNat_eq_natCast]; omega, ↓reduceIte, hsh1, hrsh])
    (by simp [fpRoundIncrement])
    (by simp only [show ¬ (2 ^ 23 ≥ 2 ^ 24) by omega, ↓reduceIte])
    (by simp only [Int.ofNat_eq_natCast]; omega) (by omega)
  have hbi : ((0 : Int) + Int.ofNat 25 - 24 - (-149 : Int) + 1).toNat = 151 := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hr, hbi, Nat.sub_self, packNat32_eq (by omega) (by omega)]
  rfl

private theorem unpackFp32_one :
    fpFormat32.unpackFp 0x3f800000#32 = .finite false (2 ^ 23) (-23) := by
  have h := unpackFp32_pack (e := 127) (f := 0) (by omega) (by omega) (by omega)
  have hbv : BitVec.ofNat 32 (127 * 2 ^ 23 + 0) = 0x3f800000#32 := rfl
  rw [hbv, Nat.add_zero, show (Int.ofNat 127 - 150 : Int) = -23 from rfl] at h
  exact h

private theorem fpDiv32_finite_eq (a b : BitVec 32)
    (sA sB : Bool) (sigA sigB : Nat) (expA expB : Int)
    (ha : fpFormat32.unpackFp a = .finite sA sigA expA)
    (hb : fpFormat32.unpackFp b = .finite sB sigB expB)
    (hma : a.msb = false) (hmb : b.msb = false) :
    evalFp2Op32 1#4 a b =
      BitVec.ofNat 32
        (roundDyadic fpFormat32 .RNE false
          ((sigA <<< (2 * 23 + 4)) / sigB)
          (expA - expB - Int.ofNat (2 * 23 + 4))
          ((sigA <<< (2 * 23 + 4)) % sigB != 0)).1 := by
  change (fpDiv fpFormat32 .RNE a b).1 = _
  unfold fpDiv
  have hnan : processNaNs2 fpFormat32 a b = none := by unfold processNaNs2; rw [ha, hb]
  rw [hnan, ha, hb]
  change BitVec.ofNat 32
    (roundDyadic fpFormat32 .RNE (a.msb != b.msb)
      ((sigA <<< (2 * fpFormat32.fracBits + 4)) / sigB)
      (expA - expB - Int.ofNat (2 * fpFormat32.fracBits + 4))
      ((sigA <<< (2 * fpFormat32.fracBits + 4)) % sigB != 0)).1 = _
  rw [hma, hmb, fpFormat32_fracBits]
  rfl

private theorem fpMul32_finite_eq (a b : BitVec 32)
    (sA sB : Bool) (sigA sigB : Nat) (expA expB : Int)
    (ha : fpFormat32.unpackFp a = .finite sA sigA expA)
    (hb : fpFormat32.unpackFp b = .finite sB sigB expB)
    (hma : a.msb = false) (hmb : b.msb = false) :
    evalFp2Op32 0#4 a b =
      BitVec.ofNat 32
        (roundDyadic fpFormat32 .RNE false (sigA * sigB) (expA + expB) false).1 := by
  change (fpMul fpFormat32 .RNE a b).1 = _
  unfold fpMul
  have hnan : processNaNs2 fpFormat32 a b = none := by unfold processNaNs2; rw [ha, hb]
  rw [hnan, ha, hb]
  change BitVec.ofNat 32
    (roundDyadic fpFormat32 .RNE (a.msb != b.msb) (sigA * sigB) (expA + expB) false).1 = _
  rw [hma, hmb]
  rfl

private theorem fpDiv32_by_one {e f : Nat} (he1 : 1 ≤ e) (he2 : e < 255) (hf : f < 2 ^ 23) :
    evalFp2Op32 1#4 (BitVec.ofNat 32 (e * 2 ^ 23 + f)) 0x3f800000#32 =
      BitVec.ofNat 32 (e * 2 ^ 23 + f) := by
  have hmsbA : (BitVec.ofNat 32 (e * 2 ^ 23 + f)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : e * 2 ^ 23 + f < 2 ^ 32)]
    exact decide_eq_false (by omega)
  have hmsb1 : (0x3f800000#32 : BitVec 32).msb = false := by decide
  rw [fpDiv32_finite_eq _ _ _ _ _ _ _ _ (unpackFp32_pack he1 he2 hf) unpackFp32_one hmsbA hmsb1]
  let sig := 2 ^ 23 + f
  have hp50 : 2 ^ 50 = 2 ^ 27 * 2 ^ 23 := (Nat.pow_add 2 27 23).symm
  have hdiv : (sig <<< (2 * 23 + 4)) / 2 ^ 23 = sig <<< 27 := by
    change (sig <<< 50) / 2 ^ 23 = sig <<< 27
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hp50, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos 23)]
  have hmod : (sig <<< (2 * 23 + 4)) % 2 ^ 23 = 0 := by
    change (sig <<< 50) % 2 ^ 23 = 0
    rw [Nat.shiftLeft_eq, hp50, ← Nat.mul_assoc, Nat.mul_mod_left]
  rw [hdiv, hmod]; simp only [bne_self_eq_false]
  have hlog : Nat.log2 (sig <<< 27) + 1 = 51 := by
    have h1 : 2 ^ 50 ≤ sig <<< 27 := by
      rw [Nat.shiftLeft_eq, show 2 ^ 50 = 2 ^ 23 * 2 ^ 27 from Nat.pow_add 2 23 27]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : sig <<< 27 < 2 ^ 51 := by
      rw [Nat.shiftLeft_eq, show 2 ^ 51 = 2 ^ 24 * 2 ^ 27 from Nat.pow_add 2 24 27]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos 27)
    have := log2_ge_of_pow_le h1; have := log2_le_of_lt_pow (k := 50) h2; omega
  have hsh27 : (-((Int.ofNat e - 150 - -23 - Int.ofNat (2 * 23 + 4)) -
      ((Int.ofNat e - 150 - -23 - Int.ofNat (2 * 23 + 4)) + Int.ofNat 51 - 24))).toNat = 27 := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hr := roundDyadic32_of_parts (sig <<< 27) 51
    (Int.ofNat e - 150 - -23 - Int.ofNat (2 * 23 + 4))
    ((Int.ofNat e - 150 - -23 - Int.ofNat (2 * 23 + 4)) + Int.ofNat 51 - 24)
    sig false false sig sig ((Int.ofNat e - 150 - -23 - Int.ofNat (2 * 23 + 4)) + Int.ofNat 51 - 24)
    (by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos 27)) hlog rfl
    (by simp only [Int.ofNat_eq_natCast]; omega)
    (by simp only [show ¬ ((Int.ofNat e - 150 - -23 - Int.ofNat (2 * 23 + 4)) -
          ((Int.ofNat e - 150 - -23 - Int.ofNat (2 * 23 + 4)) + Int.ofNat 51 - 24) ≥ 0) by
          simp only [Int.ofNat_eq_natCast]; omega, ↓reduceIte, hsh27]
        exact rshiftWithRoundSticky_shl_exact (by omega) (by omega))
    (by simp [fpRoundIncrement])
    (by simp only [show ¬ (sig ≥ 2 ^ 24) by omega, ↓reduceIte])
    (by simp only [Int.ofNat_eq_natCast]; omega) (by omega)
  have hbi : ((Int.ofNat e - 150 - -23 - Int.ofNat (2 * 23 + 4)) + Int.ofNat 51 - 24 - (-149 : Int) + 1).toNat = e := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hr, hbi, show sig - 2 ^ 23 = f from by omega, packNat32_eq (by omega) hf]

private theorem fpMul32_one_left {e f : Nat} (he1 : 1 ≤ e) (he2 : e < 255) (hf : f < 2 ^ 23) :
    evalFp2Op32 0#4 0x3f800000#32 (BitVec.ofNat 32 (e * 2 ^ 23 + f)) =
      BitVec.ofNat 32 (e * 2 ^ 23 + f) := by
  have hmsbB : (BitVec.ofNat 32 (e * 2 ^ 23 + f)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : e * 2 ^ 23 + f < 2 ^ 32)]
    exact decide_eq_false (by omega)
  have hmsb1 : (0x3f800000#32 : BitVec 32).msb = false := by decide
  rw [fpMul32_finite_eq _ _ _ _ _ _ _ _ unpackFp32_one (unpackFp32_pack he1 he2 hf) hmsb1 hmsbB]
  let sig := 2 ^ 23 + f
  rw [show 2 ^ 23 * sig = sig <<< 23 by rw [Nat.shiftLeft_eq, Nat.mul_comm]]
  have hlog : Nat.log2 (sig <<< 23) + 1 = 47 := by
    have h1 : 2 ^ 46 ≤ sig <<< 23 := by
      rw [Nat.shiftLeft_eq, show 2 ^ 46 = 2 ^ 23 * 2 ^ 23 from Nat.pow_add 2 23 23]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : sig <<< 23 < 2 ^ 47 := by
      rw [Nat.shiftLeft_eq, show 2 ^ 47 = 2 ^ 24 * 2 ^ 23 from Nat.pow_add 2 24 23]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos 23)
    have := log2_ge_of_pow_le h1; have := log2_le_of_lt_pow (k := 46) h2; omega
  have hsh23 : (-((-23 + (Int.ofNat e - 150)) -
      ((-23 + (Int.ofNat e - 150)) + Int.ofNat 47 - 24))).toNat = 23 := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hr := roundDyadic32_of_parts (sig <<< 23) 47
    (-23 + (Int.ofNat e - 150)) ((-23 + (Int.ofNat e - 150)) + Int.ofNat 47 - 24)
    sig false false sig sig ((-23 + (Int.ofNat e - 150)) + Int.ofNat 47 - 24)
    (by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos 23)) hlog rfl
    (by simp only [Int.ofNat_eq_natCast]; omega)
    (by simp only [show ¬ ((-23 + (Int.ofNat e - 150)) -
          ((-23 + (Int.ofNat e - 150)) + Int.ofNat 47 - 24) ≥ 0) by
          simp only [Int.ofNat_eq_natCast]; omega, ↓reduceIte, hsh23]
        exact rshiftWithRoundSticky_shl_exact (by omega) (by omega))
    (by simp [fpRoundIncrement])
    (by simp only [show ¬ (sig ≥ 2 ^ 24) by omega, ↓reduceIte])
    (by simp only [Int.ofNat_eq_natCast]; omega) (by omega)
  have hbi : ((-23 + (Int.ofNat e - 150)) + Int.ofNat 47 - 24 - (-149 : Int) + 1).toNat = e := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hr, hbi, show sig - 2 ^ 23 = f from by omega, packNat32_eq (by omega) hf]

private theorem fpCmp32_nonneg_lt_iff (x2 x0 : BitVec 32)
    (hx2 : x2.toNat < 255 * 2 ^ 23) (hx0 : x0.toNat < 255 * 2 ^ 23) :
    (!(ConditionHolds .PL (evalFpCmp32 false x2 x0))) = decide (x2.toNat < x0.toNat) := by
  have hx2Msb : (@BitVec.msb fpFormat32.width x2) = false := by
    change x2.msb = false; rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  have hx0Msb : (@BitVec.msb fpFormat32.width x0) = false := by
    change x0.msb = false; rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  have habs2 : fpAbs fpFormat32 x2 = x2 := by
    apply BitVec.eq_of_toNat_eq
    change (x2 &&& BitVec.ofNat 32 (2 ^ 31 - 1)).toNat = x2.toNat
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (2 ^ 31 - 1) % 2 ^ 32 = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have habs0 : fpAbs fpFormat32 x0 = x0 := by
    apply BitVec.eq_of_toNat_eq
    change (x0 &&& BitVec.ofNat 32 (2 ^ 31 - 1)).toNat = x0.toNat
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (2 ^ 31 - 1) % 2 ^ 32 = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hnan2 : fpIsNaN fpFormat32 x2 = false := by
    unfold fpIsNaN; rw [habs2]
    change decide (BitVec.ofNat 32 (255 * 2 ^ 23) < x2) = false
    rw [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat]
    change ¬ ((255 * 2 ^ 23) % 2 ^ 32 < x2.toNat); omega
  have hnan0 : fpIsNaN fpFormat32 x0 = false := by
    unfold fpIsNaN; rw [habs0]
    change decide (BitVec.ofNat 32 (255 * 2 ^ 23) < x0) = false
    rw [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat]
    change ¬ ((255 * 2 ^ 23) % 2 ^ 32 < x0.toNat); omega
  have hlt : fpLt fpFormat32 x2 x0 = decide (x2.toNat < x0.toNat) := by
    unfold fpLt; rw [hnan2, hnan0, hx2Msb, hx0Msb, habs2, habs0]
    simp only [Bool.not_false, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    change ((! (fpIsZero fpFormat32 x2 && fpIsZero fpFormat32 x0)) && decide (x2 < x0)) = _
    by_cases hcmp : x2.toNat < x0.toNat
    · have hx0Nz : fpIsZero fpFormat32 x0 = false := by
        unfold fpIsZero; rw [habs0]
        change (x0 == 0#32) = false
        exact beq_false_of_ne (fun h => by have := congrArg BitVec.toNat h; simp at this; omega)
      have hbvLt : decide (x2 < x0) = true := decide_eq_true (by rw [BitVec.lt_def]; exact hcmp)
      rw [hx0Nz, Bool.and_false, Bool.not_false, Bool.true_and, hbvLt, decide_eq_true hcmp]
    · have hbvLt : decide (x2 < x0) = false := decide_eq_false (by rw [BitVec.lt_def]; exact hcmp)
      rw [hbvLt, Bool.and_false, decide_eq_false hcmp]
  change (!(!(evalFpCmp32 false x2 x0).n)) = _
  unfold evalFpCmp32 fpCmp
  rw [hnan2, hnan0, hlt]
  by_cases heq : fpEq fpFormat32 x2 x0 = true
  · have hzero : decide (x2.toNat < x0.toNat) = false := by
      unfold fpEq at heq; rw [hnan2, hnan0] at heq
      simp only [Bool.not_false, Bool.true_and] at heq
      rcases Bool.or_eq_true _ _ |>.mp heq with hzz | hbe
      · rcases Bool.and_eq_true _ _ |>.mp hzz with ⟨hz2, hz0⟩
        unfold fpIsZero at hz2 hz0; rw [habs2] at hz2; rw [habs0] at hz0
        change (x2 == 0#32) = true at hz2
        change (x0 == 0#32) = true at hz0
        have h20 : x2 = 0#32 := beq_iff_eq.mp hz2
        have h00 : x0 = 0#32 := beq_iff_eq.mp hz0
        subst h20 h00; rfl
      · change (x2 == x0) = true at hbe
        have h20 : x2 = x0 := beq_iff_eq.mp hbe
        subst h20; exact decide_eq_false (Nat.lt_irrefl _)
    simp [heq, hzero]
  · cases decide (x2.toNat < x0.toNat) <;> simp [heq]

/-- With `max_load_factor = 1.0f` and any non-overflowing `sz + 1 < 2^64`, `bc = 0` always
    triggers a rehash (`1.0f * 0.0f < float(sz + 1)`). -/
public theorem htRehashTrigger_bc_zero {sz : Nat} (hsz : sz + 1 < 2 ^ 64) :
    htRehashTrigger sz 0 0x3f800000#32 = true := by
  unfold htRehashTrigger
  have h0int : evalIntToFp32_64 true (BitVec.ofNat 64 0) = 0#32 := by
    unfold evalIntToFp32_64 evalFixedToFp32_64 fixedToFp; rfl
  have hzero : evalFp2Op32 0#4 0x3f800000#32 0#32 = 0#32 := by
    have hu0 : fpFormat32.unpackFp 0#32 = .zero false := by
      unfold FpFormat.unpackFp FpFormat.unpackRaw fpFormat32; rfl
    change (fpMul fpFormat32 .RNE 0x3f800000#32 0#32).1 = 0#32
    unfold fpMul
    have hnan : processNaNs2 fpFormat32 0x3f800000#32 0#32 = none := by
      unfold processNaNs2; rw [unpackFp32_one, hu0]
    rw [hnan, unpackFp32_one, hu0]; rfl
  rw [h0int, hzero]
  have ⟨e, f, he1, he2, hf, hs1⟩ :
      ∃ e f : Nat, 127 ≤ e ∧ e ≤ 191 ∧ f < 2 ^ 23 ∧
        evalIntToFp32_64 true (BitVec.ofNat 64 (sz + 1)) = BitVec.ofNat 32 (e * 2 ^ 23 + f) := by
    by_cases hlt24 : sz + 1 < 2 ^ 24
    · have ⟨he1, he2, hf, hfp⟩ := evalIntToFp32_exact_lt24 (n := sz + 1) (by omega) hlt24
      exact ⟨_, _, he1, by omega, hf, hfp⟩
    · have ⟨e, f, he1, he2, hf, hfp⟩ := evalIntToFp32_ge_pow24 (n := sz + 1) (by omega) hsz
      have hlog : Nat.log2 (sz + 1) ≤ 63 := log2_le_of_lt_pow (k := 63) hsz
      exact ⟨e, f, by omega, by omega, hf, hfp⟩
  rw [hs1, fpCmp32_nonneg_lt_iff _ _ (by decide) (by rw [BitVec.toNat_ofNat]; omega)]
  have hx1 : (BitVec.ofNat 32 (e * 2 ^ 23 + f)).toNat = e * 2 ^ 23 + f := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hx1]
  exact decide_eq_true (by simp; omega)

private theorem fpToInt64_32_finite_ge (x : BitVec 32) (sig : Nat) (exp2 : Int) (mag : Nat)
    (hu : fpFormat32.unpackFp x = .finite false sig exp2)
    (hge : exp2 ≥ 0) (hle70 : ¬ (exp2 > 70))
    (hmag : sig <<< exp2.toNat = mag) (hlt64 : mag < 2 ^ 64) :
    evalFpToInt64_32 true 1#2 x = BitVec.ofNat 64 mag := by
  unfold evalFpToInt64_32 evalFpToIntRound64_32 fpToInt
  rw [hu]
  have h1 : (exp2 + Int.ofNat 0) = exp2 := by simp only [Int.ofNat_eq_natCast]; omega
  have hmin : ¬ (Int.ofNat mag < (0 : Int)) := by simp only [Int.ofNat_eq_natCast]; omega
  have hmax : ¬ (Int.ofNat mag > Int.ofNat ((1 <<< 64) - 1)) := by
    simp only [Int.ofNat_eq_natCast]
    change ¬ ((mag : Int) > ((2 ^ 64 - 1 : Nat) : Int)); omega
  simp only [Bool.false_eq_true, ↓reduceIte, h1, hge, hle70, hmag, hmin, hmax]
  rfl

private theorem fpToInt64_32_finite_neg (x : BitVec 32) (sig : Nat) (exp2 : Int) (q : Nat)
    (hu : fpFormat32.unpackFp x = .finite false sig exp2)
    (hneg : ¬ (exp2 ≥ 0))
    (hrsh : rshiftWithRoundSticky 120 sig (-exp2).toNat false = (q, false, false))
    (hlt64 : q < 2 ^ 64) :
    evalFpToInt64_32 true 1#2 x = BitVec.ofNat 64 q := by
  unfold evalFpToInt64_32 evalFpToIntRound64_32 fpToInt
  rw [hu]
  have h1 : (exp2 + Int.ofNat 0) = exp2 := by simp only [Int.ofNat_eq_natCast]; omega
  have hrm : FpRoundMode.ofBits2 1#2 = .RTP := rfl
  have hmin : ¬ (Int.ofNat q < (0 : Int)) := by simp only [Int.ofNat_eq_natCast]; omega
  have hmax : ¬ (Int.ofNat q > Int.ofNat ((1 <<< 64) - 1)) := by
    simp only [Int.ofNat_eq_natCast]
    change ¬ ((q : Int) > ((2 ^ 64 - 1 : Nat) : Int)); omega
  simp only [Bool.false_eq_true, ↓reduceIte, h1, hneg, hrsh, hrm, fpRoundIncrement,
    Bool.or_false, Bool.and_false, hmin, hmax]
  rfl

/-- Under `max_load_factor = 1.0f`, `htRehashMinBuckets sz 1.0f = sz + 1` exactly for all
    `sz + 1 ≤ 2^24` (exact IEEE-754 `f32` integer range). -/
public theorem htRehashMinBuckets_mlf1 {sz : Nat} (hsz : sz + 1 ≤ 2 ^ 24) :
    htRehashMinBuckets sz 0x3f800000#32 = BitVec.ofNat 64 (sz + 1) := by
  unfold htRehashMinBuckets
  dsimp only []
  by_cases heq : sz + 1 = 2 ^ 24
  · rw [heq, evalIntToFp32_pow24, fpDiv32_by_one (by omega) (by omega) (by omega)]
    exact fpToInt64_32_finite_ge _ _ _ (2 ^ 24)
      (unpackFp32_pack (e := 151) (f := 0) (by omega) (by omega) (by omega))
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by rw [show (Int.ofNat 151 - 150 : Int).toNat = 1 from rfl, Nat.add_zero, Nat.shiftLeft_eq])
      (by omega)
  · have hlt : sz + 1 < 2 ^ 24 := by omega
    have ⟨he1, he2, hf, hfp⟩ := evalIntToFp32_exact_lt24 (n := sz + 1) (by omega) hlt
    let bits := Nat.log2 (sz + 1) + 1
    let e := bits + 126
    let f := ((sz + 1) <<< (24 - bits)) - 2 ^ 23
    rw [hfp, fpDiv32_by_one (by omega) (by omega) hf]
    have hsig : 2 ^ 23 + f = (sz + 1) <<< (24 - bits) := by
      have hbnd := log2_pow_bounds (by omega : 0 < sz + 1)
      have hlogLe : Nat.log2 (sz + 1) ≤ 23 := log2_le_of_lt_pow (k := 23) hlt
      have hp : 2 ^ Nat.log2 (sz + 1) * 2 ^ (24 - bits) = 2 ^ 23 := by
        rw [← Nat.pow_add]; congr 1; omega
      have hsh : 2 ^ 23 ≤ (sz + 1) <<< (24 - bits) := by
        rw [Nat.shiftLeft_eq]
        calc 2 ^ 23 = 2 ^ Nat.log2 (sz + 1) * 2 ^ (24 - bits) := hp.symm
          _ ≤ (sz + 1) * 2 ^ (24 - bits) := Nat.mul_le_mul_right _ hbnd.1
      omega
    have hu : fpFormat32.unpackFp (BitVec.ofNat 32 (e * 2 ^ 23 + f)) =
        .finite false ((sz + 1) <<< (24 - bits)) (Int.ofNat bits - 24) := by
      rw [unpackFp32_pack (by omega) (by omega) hf, hsig,
        show (Int.ofNat e - 150 : Int) = Int.ofNat bits - 24 by simp only [Int.ofNat_eq_natCast]; omega]
    by_cases h24 : bits = 24
    · exact fpToInt64_32_finite_ge _ _ _ (sz + 1) hu
        (by simp only [Int.ofNat_eq_natCast]; omega)
        (by simp only [Int.ofNat_eq_natCast]; omega)
        (by rw [show (Int.ofNat bits - 24 : Int).toNat = 0 by simp only [Int.ofNat_eq_natCast]; omega,
              show 24 - bits = 0 by omega, Nat.shiftLeft_zero, Nat.shiftLeft_zero])
        (by omega)
    · have hlt24 : bits < 24 := by have := log2_le_of_lt_pow (k := 23) hlt; omega
      have hnegNat : (-(Int.ofNat bits - 24 : Int)).toNat = 24 - bits := by
        simp only [Int.ofNat_eq_natCast]; omega
      exact fpToInt64_32_finite_neg _ _ _ (sz + 1) hu
        (by simp only [Int.ofNat_eq_natCast]; omega)
        (by rw [hnegNat]; exact rshiftWithRoundSticky_shl_exact (by omega) (by omega))
        (by omega)

/-- Under `max_load_factor = 1.0f`, once `bc ≥ 2^25` (and `< 2^63`), no rehash is triggered for
    `sz + 1 ≤ 2^24`. -/
public theorem htRehashTrigger_false_of_ge_pow25 {sz bc : Nat}
    (hbcGe : 2 ^ 25 ≤ bc) (hbcLt : bc < 2 ^ 63) (hsz : sz + 1 ≤ 2 ^ 24) :
    htRehashTrigger sz bc 0x3f800000#32 = false := by
  have ⟨e0, f0, he0a, he0b, hf0, hs1⟩ :
      ∃ e0 f0 : Nat, 127 ≤ e0 ∧ e0 ≤ 151 ∧ f0 < 2 ^ 23 ∧
        evalIntToFp32_64 true (BitVec.ofNat 64 (sz + 1)) = BitVec.ofNat 32 (e0 * 2 ^ 23 + f0) := by
    by_cases heq : sz + 1 = 2 ^ 24
    · exact ⟨151, 0, by omega, by omega, by omega, by rw [heq]; exact evalIntToFp32_pow24⟩
    · have ⟨he1, he2, hf, hfp⟩ := evalIntToFp32_exact_lt24 (n := sz + 1) (by omega) (by omega)
      exact ⟨_, _, he1, by omega, hf, hfp⟩
  have ⟨e2, f2, he2a, he2b, hf2, hs2⟩ := evalIntToFp32_ge_pow24 (n := bc) (by omega) (by omega)
  have hlogGe : 25 ≤ Nat.log2 bc := log2_ge_of_pow_le hbcGe
  have hlogLe : Nat.log2 bc ≤ 62 := log2_le_of_lt_pow (k := 62) hbcLt
  unfold htRehashTrigger
  rw [hs1, hs2, fpMul32_one_left (by omega) (by omega) hf2]
  dsimp only []
  have hx2 : (BitVec.ofNat 32 (e2 * 2 ^ 23 + f2)).toNat = e2 * 2 ^ 23 + f2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx0 : (BitVec.ofNat 32 (e0 * 2 ^ 23 + f0)).toNat = e0 * 2 ^ 23 + f0 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [fpCmp32_nonneg_lt_iff _ _ (by rw [hx2]; omega) (by rw [hx0]; omega), hx2, hx0]
  exact decide_eq_false (by omega)

private theorem pow_double_mod {a e1 e2 r r' p : Nat}
    (he : e2 = e1 + e1) (h1 : a ^ e1 % p = r) (h2 : (r * r) % p = r') :
    a ^ e2 % p = r' := by
  subst he; rw [Nat.pow_add, Nat.mul_mod, h1, h2]

private theorem pow_mul5_mod {a e1 e2 r r2 r4 r5 p : Nat}
    (he : e2 = e1 * 5) (h : a ^ e1 % p = r)
    (h2 : (r * r) % p = r2) (h4 : (r2 * r2) % p = r4) (h5 : (r4 * r) % p = r5) :
    a ^ e2 % p = r5 := by
  subst he; rw [Nat.pow_mul]
  have heq : (a ^ e1) ^ 5 = (((a ^ e1) * (a ^ e1)) * ((a ^ e1) * (a ^ e1))) * (a ^ e1) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [heq]
  have ha2 : ((a ^ e1) * (a ^ e1)) % p = r2 := by rw [Nat.mul_mod, h, h2]
  have ha4 : (((a ^ e1) * (a ^ e1)) * ((a ^ e1) * (a ^ e1))) % p = r4 := by rw [Nat.mul_mod, ha2, h4]
  rw [Nat.mul_mod, ha4, h, h5]

private theorem pow3_mod_167772161 :
    3 ^ 33554432 % 167772161 = 124765 ∧
    3 ^ 83886080 % 167772161 = 167772160 ∧
    3 ^ 167772160 % 167772161 = 1 := by
  have h0 : 3 ^ 1 % 167772161 = 3 := rfl
  have h1 := pow_double_mod (e2 := 2) rfl h0 (r' := 9) rfl
  have h2 := pow_double_mod (e2 := 4) rfl h1 (r' := 81) rfl
  have h3 := pow_double_mod (e2 := 8) rfl h2 (r' := 6561) rfl
  have h4 := pow_double_mod (e2 := 16) rfl h3 (r' := 43046721) rfl
  have h5 := pow_double_mod (e2 := 32) rfl h4 (r' := 158709381) rfl
  have h6 := pow_double_mod (e2 := 64) rfl h5 (r' := 113277884) rfl
  have h7 := pow_double_mod (e2 := 128) rfl h6 (r' := 88024218) rfl
  have h8 := pow_double_mod (e2 := 256) rfl h7 (r' := 138869079) rfl
  have h9 := pow_double_mod (e2 := 512) rfl h8 (r' := 60059263) rfl
  have h10 := pow_double_mod (e2 := 1024) rfl h9 (r' := 21058128) rfl
  have h11 := pow_double_mod (e2 := 2048) rfl h10 (r' := 116327488) rfl
  have h12 := pow_double_mod (e2 := 4096) rfl h11 (r' := 46355356) rfl
  have h13 := pow_double_mod (e2 := 8192) rfl h12 (r' := 70457337) rfl
  have h14 := pow_double_mod (e2 := 16384) rfl h13 (r' := 28389775) rfl
  have h15 := pow_double_mod (e2 := 32768) rfl h14 (r' := 17612854) rfl
  have h16 := pow_double_mod (e2 := 65536) rfl h15 (r' := 54842545) rfl
  have h17 := pow_double_mod (e2 := 131072) rfl h16 (r' := 28054988) rfl
  have h18 := pow_double_mod (e2 := 262144) rfl h17 (r' := 62096608) rfl
  have h19 := pow_double_mod (e2 := 524288) rfl h18 (r' := 114888901) rfl
  have h20 := pow_double_mod (e2 := 1048576) rfl h19 (r' := 73579452) rfl
  have h21 := pow_double_mod (e2 := 2097152) rfl h20 (r' := 95407373) rfl
  have h22 := pow_double_mod (e2 := 4194304) rfl h21 (r' := 147321604) rfl
  have h23 := pow_double_mod (e2 := 8388608) rfl h22 (r' := 154314873) rfl
  have h24 := pow_double_mod (e2 := 16777216) rfl h23 (r' := 128794553) rfl
  have h25 := pow_double_mod (e2 := 33554432) rfl h24 (r' := 124765) rfl
  have hfermatPow : 3 ^ 167772160 % 167772161 = 1 :=
    pow_mul5_mod (a := 3) (e1 := 33554432) (e2 := 167772160) (p := 167772161)
      (by decide) h25 (r2 := 131266413) (r4 := 165175535) (r5 := 1) (by decide) (by decide) (by decide)
  have hord2Pow : 3 ^ 83886080 % 167772161 = 167772160 :=
    pow_mul5_mod (a := 3) (e1 := 16777216) (e2 := 83886080) (p := 167772161)
      (by decide) h24 (r2 := 124765) (r4 := 131266413) (r5 := 167772160) (by decide) (by decide) (by decide)
  exact ⟨h25, hord2Pow, hfermatPow⟩

/-- `htRehashMaxPrime = 167772161 = 5 * 2^25 + 1` is prime (via Lucas primality). -/
public theorem htRehashMaxPrime_prime : IsPrime htRehashMaxPrime := by
  have hp2 : IsPrime 2 := isPrime_of_isPrimeSmall (by decide)
  have hp5 : IsPrime 5 := isPrime_of_isPrimeSmall (by decide)
  have hfermat : modPow 3 (htRehashMaxPrime - 1) htRehashMaxPrime = 1 := by
    unfold htRehashMaxPrime
    rw [modPow_eq (by decide) (by decide), show (167772161 - 1 : Nat) = 167772160 from rfl]
    exact pow3_mod_167772161.2.2
  have hord5 : modPow 3 ((htRehashMaxPrime - 1) / 5) htRehashMaxPrime ≠ 1 := by
    unfold htRehashMaxPrime
    rw [modPow_eq (by decide) (by decide), show (167772161 - 1) / 5 = 33554432 from rfl,
      pow3_mod_167772161.1]
    decide
  have hord2 : modPow 3 ((htRehashMaxPrime - 1) / 2) htRehashMaxPrime ≠ 1 := by
    unfold htRehashMaxPrime
    rw [modPow_eq (by decide) (by decide), show (167772161 - 1) / 2 = 83886080 from rfl,
      pow3_mod_167772161.2.1]
    decide
  refine isPrime_of_lucas (p := htRehashMaxPrime) (g := 3) (fs := 5 :: List.replicate 25 2)
    (by unfold htRehashMaxPrime; decide) (by unfold htRehashMaxPrime; decide)
    (by unfold htRehashMaxPrime; decide)
    (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hrep
      · exact hp5
      · rw [List.eq_of_mem_replicate hrep]; exact hp2)
    hfermat
    (fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hrep
      · exact hord5
      · rw [List.eq_of_mem_replicate hrep]; exact hord2)

/-- End-to-end bounds when a rehash is triggered under `max_load_factor = 1.0f` for `sz + 1 ≤ 2^24`
    and `bc < 2^63`: the pre-prime target fits below `2^26 ≤ MAX_U64_PRIME`, and every post-rehash
    bucket count `newBc` satisfies `0 < newBc ≤ htRehashMaxPrime < 2^63`, `bc < newBc` (so the
    shrink path is dead), `htRehashMinBuckets ≤ newBc`, and `newBc * 8 < 2^64`. -/
public theorem htRehashTarget_mlf1_bounds {sz bc : Nat}
    (hbcLt : bc < 2 ^ 63) (hsz : sz + 1 ≤ 2 ^ 24)
    (hneed : htMultiNeedsRehash sz bc 0x3f800000#32 = true) :
    (htRehashTarget sz bc 0x3f800000#32).toNat < 2 ^ 26 ∧
    (htRehashTarget sz bc 0x3f800000#32).toNat ≤ MAX_U64_PRIME ∧
    bc < (htRehashTarget sz bc 0x3f800000#32).toNat ∧
    ∀ newBc : BitVec 64, htRehashTargetProp sz bc 0x3f800000#32 newBc →
      0 < newBc.toNat ∧
      bc < newBc.toNat ∧
      (htRehashMinBuckets sz 0x3f800000#32).toNat ≤ newBc.toNat ∧
      newBc.toNat ≤ htRehashMaxPrime ∧
      newBc.toNat < 2 ^ 63 ∧
      newBc.toNat * 8 < 2 ^ 64 := by
  have hbcLt25 : bc < 2 ^ 25 := by
    refine Classical.byContradiction fun hge => ?_
    have hne0 : (bc == 0) = false := beq_false_of_ne (by omega)
    have htr := htRehashTrigger_false_of_ge_pow25 (by omega) hbcLt hsz
    unfold htMultiNeedsRehash at hneed
    rw [hne0, htr] at hneed; simp at hneed
  have hgt := htRehashTarget_gt (sz := sz) (mlf := 0x3f800000#32) hbcLt
  have hgeMin := htRehashTarget_ge_minBuckets sz bc 0x3f800000#32
  have htargetLt : (htRehashTarget sz bc 0x3f800000#32).toNat < 2 ^ 26 := by
    have hceil := htRehashMinBuckets_mlf1 hsz
    have hdoubLt : (htRehashDoubled (BitVec.ofNat 64 bc)).toNat < 2 ^ 26 := by
      rw [htRehashDoubled_eq_add]
      have hbcNat : (BitVec.ofNat 64 bc).toNat = bc := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      split
      · simp only [BitVec.add_zero, BitVec.toNat_mul, BitVec.toNat_ofNat, hbcNat]
        have : 2 % 2 ^ 64 = 2 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega : 2 * bc < 2 ^ 64)]
        omega
      · simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbcNat]
        have h1 : 2 % 2 ^ 64 = 2 := rfl
        have h2 : 1 % 2 ^ 64 = 1 := rfl
        rw [h1, h2, Nat.mod_eq_of_lt (by omega : 2 * bc < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * bc + 1 < 2 ^ 64)]
        omega
    unfold htRehashTarget
    dsimp only []
    rw [hceil]
    split
    · exact hdoubLt
    · rw [BitVec.toNat_ofNat]; omega
  have hmaxP : (htRehashTarget sz bc 0x3f800000#32).toNat ≤ MAX_U64_PRIME := by
    have hmp : 2 ^ 26 ≤ MAX_U64_PRIME := by decide
    omega
  refine ⟨htargetLt, hmaxP, hgt, fun newBc htgt => ?_⟩
  unfold htRehashTargetProp at htgt
  dsimp only [] at htgt
  generalize hnDef : htRehashTarget sz bc 0x3f800000#32 = n at htargetLt hmaxP hgt hgeMin htgt
  by_cases h1 : n = 1#64
  · simp only [h1, ↓reduceIte] at htgt
    subst htgt
    have hn1 : n.toNat = 1 := by rw [h1]; rfl
    have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
    refine ⟨by omega, by omega, by omega, by unfold htRehashMaxPrime; omega, by omega, by omega⟩
  · simp only [h1, ↓reduceIte] at htgt
    by_cases hpow : (n &&& (n - 1#64)) = 0#64
    · simp only [hpow, ↓reduceIte] at htgt
      subst htgt
      refine ⟨by omega, hgt, hgeMin, by unfold htRehashMaxPrime; omega, by omega, by omega⟩
    · simp only [hpow, ↓reduceIte] at htgt
      rcases htgt with ⟨hn0, _⟩ | ⟨_, hle, _, hmin⟩
      · omega
      · have htLe : newBc.toNat ≤ htRehashMaxPrime := by
          refine Classical.byContradiction fun hgtP => ?_
          exact hmin htRehashMaxPrime (by unfold htRehashMaxPrime; omega) (by omega)
            htRehashMaxPrime_prime
        refine ⟨by omega, by omega, by omega, htLe,
          by unfold htRehashMaxPrime at htLe; omega,
          by unfold htRehashMaxPrime at htLe; omega⟩

end VerifiedLibraries.Libcxx.Pure
