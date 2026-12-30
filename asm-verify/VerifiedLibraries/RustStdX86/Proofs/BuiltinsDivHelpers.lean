/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.StepCommon

import ProofLib.Core.BV.Solve
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers

/-!
# Verified 128-bit Unsigned Division `compiler_builtins` (`VerifiedLibraries.RustStdX86.Proofs.BuiltinsDiv`)

Placement-generic `FnSpecAt` proofs for the three x86-64 128-bit unsigned division builtins:
- `__udivti3(aLo, aHi, bLo, bHi)` (`udivti3Atom`): returns 128-bit quotient `(aHi ++ aLo) / (bHi ++ bLo)` in `(rax, rdx)`.
- `__umodti3(aLo, aHi, bLo, bHi)` (`umodti3Atom`): returns 128-bit remainder `(aHi ++ aLo) % (bHi ++ bLo)` in `(rax, rdx)`.
- `__udivmodti4(aLo, aHi, bLo, bHi, remPtr)` (`udivmodti4Atom`): returns 128-bit quotient in `(rax, rdx)` and, when `remPtr ≠ 0`, stores the 128-bit remainder at `[remPtr, remPtr + 16)`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.ABI ProofLib.X86.V4
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

public section

/-- Calling-convention ID for `sysv6Ret2Cc` (`x86CertCallConvTable`, `rdi..r9 -> (rax, rdx)`). -/
abbrev ccSysv6Ret2DivId : CallConvId := 10

/-- Exact 128-bit unsigned quotient `(aHi ++ aLo) / (bHi ++ bLo)`. -/
@[expose] def udiv128 (aLo aHi bLo bHi : BitVec 64) : BitVec 128 :=
  (aHi ++ aLo) / (bHi ++ bLo)

/-- Exact 128-bit unsigned remainder `(aHi ++ aLo) % (bHi ++ bLo)`. -/
@[expose] def umod128 (aLo aHi bLo bHi : BitVec 64) : BitVec 128 :=
  (aHi ++ aLo) % (bHi ++ bLo)

/-- Canonical `ABI.FnSpec` for `__udivti3(aLo, aHi, bLo, bHi)` when `b ≠ 0`. -/
@[expose] def udivti3FnSpec (aLo aHi bLo bHi : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 0
  tls := tls
  spec :=
    { cc := ccSysv6Ret2DivId
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, _, _] =>
          ⌜x0 = aLo ∧ x1 = aHi ∧ x2 = bLo ∧ x3 = bHi ∧ (bHi ++ bLo) ≠ 0#128⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        let q := udiv128 aLo aHi bLo bHi
        ⌜rets = [.int .w64 (q.truncate 64), .int .w64 ((q >>> 64).truncate 64)]⌝ }

/-- Canonical `ABI.FnSpec` for `__umodti3(aLo, aHi, bLo, bHi)` when `b ≠ 0`. -/
@[expose] def umodti3FnSpec (aLo aHi bLo bHi : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 0
  tls := tls
  spec :=
    { cc := ccSysv6Ret2DivId
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, _, _] =>
          ⌜x0 = aLo ∧ x1 = aHi ∧ x2 = bLo ∧ x3 = bHi ∧ (bHi ++ bLo) ≠ 0#128⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        let r := umod128 aLo aHi bLo bHi
        ⌜rets = [.int .w64 (r.truncate 64), .int .w64 ((r >>> 64).truncate 64)]⌝ }

/-- Canonical `ABI.FnSpec` for `__udivmodti4(aLo, aHi, bLo, bHi, remPtr)` when `b ≠ 0`. -/
@[expose] def udivmodti4FnSpec (aLo aHi bLo bHi remPtr : BitVec 64)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := 8
  tls := tls
  spec :=
    { cc := ccSysv6Ret2DivId
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, _] =>
          ⌜x0 = aLo ∧ x1 = aHi ∧ x2 = bLo ∧ x3 = bHi ∧ x4 = remPtr ∧ (bHi ++ bLo) ≠ 0#128⌝ ∗
          (if remPtr = 0#64 then X86.emp else X86.ptsToUninit remPtr 16)
        | _ => ⌜False⌝
      post := fun _ rets =>
        let q := udiv128 aLo aHi bLo bHi
        let r := umod128 aLo aHi bLo bHi
        ⌜rets = [.int .w64 (q.truncate 64), .int .w64 ((q >>> 64).truncate 64)]⌝ ∗
        (if remPtr = 0#64 then X86.emp
         else X86.ptsToU64 remPtr .full (r.truncate 64) ∗
              X86.ptsToU64 (remPtr + 8#64) .full ((r >>> 64).truncate 64)) }

end

/-! ## Pure 128-bit Unsigned Division Arithmetic -/

public theorem bv64_and_mask64' (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

public theorem nat_mul_pow_or_add {hi lo k : Nat} (hlo : lo < 2 ^ k) :
    hi * 2 ^ k ||| lo = hi * 2 ^ k + lo := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  have hadd : (hi * 2 ^ k + lo).testBit i =
      if i < k then lo.testBit i else hi.testBit (i - k) := by
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlo]
  rw [hadd]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
    simp [show ¬(k ≤ i) by omega]
  · simp only [hik, ↓reduceIte]
    have hlo0 : lo.testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [hlo0, Bool.or_false, Nat.mul_comm, Nat.testBit_two_pow_mul]
    simp [show k ≤ i by omega]

public theorem bv128_toNat_append (hi lo : BitVec 64) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  exact nat_mul_pow_or_add lo.isLt

public theorem bv128_ne_zero_iff (hi lo : BitVec 64) :
    (hi ++ lo) ≠ 0#128 ↔ hi ≠ 0#64 ∨ lo ≠ 0#64 := by
  constructor
  · intro h
    by_cases h1 : hi = 0#64
    · right; intro h2; apply h; subst h1; subst h2; rfl
    · exact Or.inl h1
  · rintro (h | h) heq
    · have ht := congrArg BitVec.toNat heq
      rw [bv128_toNat_append] at ht
      have h0 : (0#128 : BitVec 128).toNat = 0 := rfl
      rw [h0] at ht
      apply h; apply BitVec.eq_of_toNat_eq; show hi.toNat = 0; omega
    · have ht := congrArg BitVec.toNat heq
      rw [bv128_toNat_append] at ht
      have h0 : (0#128 : BitVec 128).toNat = 0 := rfl
      rw [h0] at ht
      apply h; apply BitVec.eq_of_toNat_eq; show lo.toNat = 0; omega

public theorem bv128_lo_hi_of_toNat (x : BitVec 128) (lo hi : BitVec 64)
    (h : x.toNat = hi.toNat * 2 ^ 64 + lo.toNat) :
    x.truncate 64 = lo ∧ (x >>> 64).truncate 64 = hi := by
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.isLt
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, h]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, h]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 ^ 64),
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.mod_eq_of_lt hhi]

public theorem highestSetBitAux_eq_some_bsr64 {v : BitVec 64} (hv : v ≠ 0#64) :
    X86.highestSetBitAux v 64 = some (bsr64 v) ∧
    bsr64 v < 64 ∧ 2 ^ bsr64 v ≤ v.toNat ∧ v.toNat < 2 ^ (bsr64 v + 1) := by
  have hpos : 0 < v.toNat := by
    have : v.toNat ≠ 0 := fun h0 => hv (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega
  have hlt64 : v.toNat < 2 ^ 64 := v.isLt
  have hLogLt : Nat.log2 v.toNat < 64 := (Nat.log2_lt (by omega)).mpr hlt64
  have hAux : ∀ k : Nat, (∀ j, k ≤ j → v.getLsbD j = false) →
      (∃ j < k, v.getLsbD j = true) →
      X86.highestSetBitAux v k = some (Nat.log2 v.toNat) := by
    intro k
    induction k with
    | zero => intro _ ⟨j, hj, _⟩; omega
    | succ k ih =>
      intro hall ⟨j, hj, hjb⟩
      unfold X86.highestSetBitAux
      by_cases hk : v.getLsbD k = true
      · simp only [hk, ↓reduceIte]
        have hge : 2 ^ k ≤ v.toNat := by
          have htb : v.toNat.testBit k = true := by simpa [BitVec.getLsbD] using hk
          have hne : v.toNat / 2 ^ k ≠ 0 := by
            intro hz; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hz] at htb
          have hdiv := Nat.div_pos_iff.mp (Nat.pos_of_ne_zero hne)
          omega
        have hlt : v.toNat < 2 ^ (k + 1) := by
          by_cases hlt' : v.toNat < 2 ^ (k + 1)
          · exact hlt'
          · exfalso
            have hge2 : 2 ^ (k + 1) ≤ v.toNat := by omega
            have hlog_ge : k + 1 ≤ Nat.log2 v.toNat := (Nat.le_log2 (by omega)).mpr hge2
            have htb : v.toNat.testBit (Nat.log2 v.toNat) = true := Nat.testBit_log2 (by omega)
            have hfalse := hall (Nat.log2 v.toNat) (by omega)
            simp [BitVec.getLsbD, htb] at hfalse
        have h1 : k ≤ Nat.log2 v.toNat := (Nat.le_log2 (by omega)).mpr hge
        have h2 : Nat.log2 v.toNat < k + 1 := (Nat.log2_lt (by omega)).mpr hlt
        congr 1; omega
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        apply ih
        · intro j' hj'
          by_cases heq : j' = k
          · subst heq; exact Bool.eq_false_iff.mpr hk
          · exact hall j' (by omega)
        · refine ⟨j, ?_, hjb⟩
          by_cases heq : j = k
          · subst heq; exact absurd hjb hk
          · omega
  have hEq : X86.highestSetBitAux v 64 = some (Nat.log2 v.toNat) := by
    apply hAux 64
    · intro j hj
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    · exact ⟨Nat.log2 v.toNat, hLogLt, by simpa [BitVec.getLsbD] using Nat.testBit_log2 (by omega)⟩
  have hbsr : bsr64 v = Nat.log2 v.toNat := by simp [bsr64, hEq]
  rw [hbsr]
  refine ⟨hEq, hLogLt, (Nat.le_log2 (by omega)).mp (Nat.le_refl _),
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)⟩

public theorem bv64_xor3f_of_lt64 {r : Nat} (hr : r < 64) :
    (BitVec.ofNat 64 r ^^^ (0x3f#64 &&& 0xffffffff#64)) &&& 0xffffffff#64 =
      BitVec.ofNat 64 (63 - r) := by
  have hall : ∀ x : Fin 64,
      (BitVec.ofNat 64 x.val ^^^ (0x3f#64 &&& 0xffffffff#64)) &&&
        0xffffffff#64 = BitVec.ofNat 64 (63 - x.val) := by decide
  exact hall ⟨r, hr⟩

public theorem bv64_shrd_bHi_eq_div {bLo bHi : BitVec 64} (hbHi : bHi ≠ 0#64) :
    let r := bsr64 bHi
    let d : BitVec 64 :=
      if r = 63 then bHi
      else (((bLo >>> (r + 1)) ||| (bHi <<< (64 - (r + 1)))) &&& 0xffffffffffffffff#64)
    d.toNat = (bHi ++ bLo).toNat / 2 ^ (r + 1) ∧ 2 ^ 63 ≤ d.toNat ∧ d ≠ 0#64 := by
  obtain ⟨_, hrlt, hrge, hrlt2⟩ := highestSetBitAux_eq_some_bsr64 hbHi
  intro r d
  have hB : (bHi ++ bLo).toNat = bHi.toNat * 2 ^ 64 + bLo.toNat := bv128_toNat_append bHi bLo
  have hlo : bLo.toNat < 2 ^ 64 := bLo.isLt
  by_cases hr63 : r = 63
  · have hd : d = bHi := by simp [d, hr63]
    rw [hd, hB, hr63]
    have hdiv : (bHi.toNat * 2 ^ 64 + bLo.toNat) / 2 ^ 64 = bHi.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 ^ 64),
        Nat.div_eq_of_lt hlo, Nat.zero_add]
    refine ⟨hdiv.symm, by simpa [r, hr63] using hrge, hbHi⟩
  · have hr62 : r < 63 := by omega
    have hd : d = (bLo >>> (r + 1)) ||| (bHi <<< (63 - r)) := by
      simp only [d, hr63, ↓reduceIte, bv64_and_mask64', show 64 - (r + 1) = 63 - r by omega]
    have hshl_lt : bHi.toNat * 2 ^ (63 - r) < 2 ^ 64 := by
      have hpow : 2 ^ (r + 1) * 2 ^ (63 - r) = 2 ^ 64 := by
        rw [← Nat.pow_add, show r + 1 + (63 - r) = 64 by omega]
      calc bHi.toNat * 2 ^ (63 - r) < 2 ^ (r + 1) * 2 ^ (63 - r) :=
            Nat.mul_lt_mul_of_pos_right hrlt2 (Nat.pow_pos (by omega))
        _ = 2 ^ 64 := hpow
    have hshr_lt : bLo.toNat / 2 ^ (r + 1) < 2 ^ (63 - r) := by
      have hpow : 2 ^ (63 - r) * 2 ^ (r + 1) = 2 ^ 64 := by
        rw [← Nat.pow_add, show 63 - r + (r + 1) = 64 by omega]
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (by rw [hpow]; exact hlo)
    have hdNat : d.toNat = bHi.toNat * 2 ^ (63 - r) + bLo.toNat / 2 ^ (r + 1) := by
      rw [hd, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hshl_lt, Nat.or_comm]
      exact nat_mul_pow_or_add hshr_lt
    have hdiv : (bHi ++ bLo).toNat / 2 ^ (r + 1) =
        bHi.toNat * 2 ^ (63 - r) + bLo.toNat / 2 ^ (r + 1) := by
      rw [hB]
      have hpow : 2 ^ 64 = 2 ^ (63 - r) * 2 ^ (r + 1) := by
        rw [← Nat.pow_add, show 63 - r + (r + 1) = 64 by omega]
      rw [hpow, ← Nat.mul_assoc, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.add_comm]
    have hge63 : 2 ^ 63 ≤ d.toNat := by
      rw [hdNat]
      have hpow : 2 ^ r * 2 ^ (63 - r) = 2 ^ 63 := by
        rw [← Nat.pow_add, show r + (63 - r) = 63 by omega]
      have h1 : 2 ^ 63 ≤ bHi.toNat * 2 ^ (63 - r) := by
        rw [← hpow]; exact Nat.mul_le_mul_right _ hrge
      exact Nat.le_add_right_of_le h1
    have hne : d ≠ 0#64 := fun h0 => by
      have ht := congrArg BitVec.toNat h0
      have h0' : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [h0'] at ht; rw [ht] at hge63; omega
    exact ⟨by rw [hdNat, hdiv], hge63, hne⟩

public theorem bv64_shld63_div2 (aLo aHi : BitVec 64) :
    let numHi : BitVec 64 := aHi >>> 1
    let numLo : BitVec 64 := ((aHi <<< 63) ||| (aLo >>> 1)) &&& 0xffffffffffffffff#64
    (numHi.toNat <<< 64 ||| numLo.toNat) = (aHi ++ aLo).toNat / 2 ∧ numHi.toNat < 2 ^ 63 := by
  intro numHi numLo
  have haHi : aHi.toNat < 2 ^ 64 := aHi.isLt
  have haLo : aLo.toNat < 2 ^ 64 := aLo.isLt
  have hnumHi : numHi.toNat = aHi.toNat / 2 := by
    simp [numHi, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hshl63 : (aHi <<< 63).toNat = (aHi.toNat % 2) * 2 ^ 63 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1 : aHi.toNat = 2 * (aHi.toNat / 2) + aHi.toNat % 2 := (Nat.div_add_mod _ 2).symm
    have h2 : aHi.toNat * 2 ^ 63 = (aHi.toNat % 2) * 2 ^ 63 + (aHi.toNat / 2) * 2 ^ 64 := by
      calc aHi.toNat * 2 ^ 63 = (2 * (aHi.toNat / 2) + aHi.toNat % 2) * 2 ^ 63 := by rw [← h1]
        _ = (aHi.toNat % 2) * 2 ^ 63 + (aHi.toNat / 2) * (2 * 2 ^ 63) := by omega
        _ = (aHi.toNat % 2) * 2 ^ 63 + (aHi.toNat / 2) * 2 ^ 64 := by rfl
    rw [h2, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by have := Nat.mod_lt aHi.toNat (by omega : 0 < 2); omega)]
  have hshr1 : (aLo >>> 1).toNat = aLo.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnumLo : numLo.toNat = (aHi.toNat % 2) * 2 ^ 63 + aLo.toNat / 2 := by
    have heq : numLo = (aHi <<< 63) ||| (aLo >>> 1) := by simp only [numLo, bv64_and_mask64']
    rw [heq, BitVec.toNat_or, hshl63, hshr1]
    exact nat_mul_pow_or_add (by omega : aLo.toNat / 2 < 2 ^ 63)
  have hcomb : numHi.toNat <<< 64 ||| numLo.toNat = numHi.toNat * 2 ^ 64 + numLo.toNat := by
    rw [Nat.shiftLeft_eq]; exact nat_mul_pow_or_add numLo.isLt
  rw [hcomb, hnumHi, hnumLo, bv128_toNat_append]
  omega

/-- Core Knuth 2-by-1 single-adjustment correctness theorem for `bHi ≠ 0`. -/
public theorem knuth_div128_correct {aLo aHi bLo bHi : BitVec 64} (hbHi : bHi ≠ 0#64) :
    let A := (aHi ++ aLo).toNat
    let B := (bHi ++ bLo).toNat
    let r := bsr64 bHi
    let d := B / 2 ^ (r + 1)
    let q0 := (A / 2) / d
    let q1 := q0 / 2 ^ r
    let q2 := if q1 = 0 then 0 else q1 - 1
    q0 < 2 ^ 64 ∧
    q2 < 2 ^ 64 ∧
    q2 * B ≤ A ∧
    A - q2 * B < 2 * B ∧
    (let rem2 := A - q2 * B
     let qFin := if rem2 < B then q2 else q2 + 1
     let rFin := if rem2 < B then rem2 else rem2 - B
     qFin = A / B ∧ rFin = A % B ∧ qFin < 2 ^ 64) := by
  obtain ⟨_, hrlt, hrge, hrlt2⟩ := highestSetBitAux_eq_some_bsr64 hbHi
  intro A B r d q0 q1 q2
  have hA : A < 2 ^ 128 := (aHi ++ aLo).isLt
  have hB_eq : B = bHi.toNat * 2 ^ 64 + bLo.toNat := bv128_toNat_append bHi bLo
  have hB_ge : 2 ^ 64 ≤ B := by
    have : 1 ≤ bHi.toNat := by
      have : bHi.toNat ≠ 0 := fun h0 => hbHi (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    have := Nat.mul_le_mul_right (2 ^ 64) this
    omega
  have hs_pos : 0 < 2 ^ (r + 1) := Nat.pow_pos (by omega)
  have hd_ge : 2 ^ 63 ≤ d := by
    obtain ⟨heq, hge, _⟩ := bv64_shrd_bHi_eq_div hbHi
    dsimp only [d, B, r]; rw [← heq]; exact hge
  have hd_pos : 0 < d := by omega
  have hq0_lt : q0 < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul hd_pos).mpr
    have h1 : A / 2 < 2 ^ 127 := by omega
    have h2 : 2 ^ 127 ≤ 2 ^ 64 * d := by
      calc 2 ^ 127 = 2 ^ 64 * 2 ^ 63 := by decide
        _ ≤ 2 ^ 64 * d := Nat.mul_le_mul_left _ hd_ge
    omega
  have hq1_eq : q1 = A / (d * 2 ^ (r + 1)) := by
    show ((A / 2) / d) / 2 ^ r = A / (d * 2 ^ (r + 1))
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ r)]
  have hds_le_B : d * 2 ^ (r + 1) ≤ B := Nat.div_mul_le_self B (2 ^ (r + 1))
  have hB_lt_ds : B < (d + 1) * 2 ^ (r + 1) := by
    have hmod := Nat.mod_lt B hs_pos
    have hdm := Nat.div_add_mod B (2 ^ (r + 1))
    have hmul : (d + 1) * 2 ^ (r + 1) = 2 ^ (r + 1) * d + 2 ^ (r + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    change 2 ^ (r + 1) * d + B % 2 ^ (r + 1) = B at hdm
    omega
  have hQ_le_q1 : A / B ≤ q1 := by
    rw [hq1_eq]
    exact Nat.div_le_div_left hds_le_B (Nat.mul_pos hd_pos hs_pos)
  have hq1_le_Q1 : q1 ≤ A / B + 1 := by
    by_cases hle : q1 ≤ A / B + 1
    · exact hle
    · exfalso
      have hge2 : A / B + 2 ≤ q1 := by omega
      let Q := A / B
      let s := 2 ^ (r + 1)
      have h1 : (Q + 2) * (d * s) ≤ A := by
        calc (Q + 2) * (d * s) ≤ q1 * (d * s) := Nat.mul_le_mul_right _ hge2
          _ ≤ A := by rw [hq1_eq]; exact Nat.div_mul_le_self A (d * s)
      have h2 : A < (Q + 1) * B := by
        have hdm := Nat.div_add_mod A B
        have hmod := Nat.mod_lt A (by omega : 0 < B)
        have hmul : (Q + 1) * B = B * (A / B) + B := by
          dsimp only [Q]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have h3 : (Q + 1) * B ≤ (Q + 1) * (d * s + (s - 1)) := by
        apply Nat.mul_le_mul_left
        have hmul : (d + 1) * s = d * s + s := by rw [Nat.add_mul, Nat.one_mul]
        have hltB : B < (d + 1) * s := hB_lt_ds
        omega
      have h4 : d * s < (Q + 1) * (s - 1) := by
        have hl : (Q + 2) * (d * s) = (Q + 1) * (d * s) + d * s := by
          rw [show Q + 2 = (Q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        have hr' : (Q + 1) * (d * s + (s - 1)) = (Q + 1) * (d * s) + (Q + 1) * (s - 1) := Nat.mul_add _ _ _
        omega
      have hQds_lt : Q * (d * s) < 2 ^ 128 := by
        have : Q * (d * s) ≤ A := by
          calc Q * (d * s) ≤ Q * B := Nat.mul_le_mul_left _ hds_le_B
            _ ≤ A := by dsimp only [Q]; exact Nat.div_mul_le_self A B
        omega
      by_cases hr0 : r = 0
      · have hs2 : s = 2 := by simp [s, hr0]
        rw [hs2] at h4 hQds_lt
        have hQ_ge : 2 * d ≤ Q := by omega
        have hprod : 2 ^ 128 ≤ Q * (d * 2) := by
          calc 2 ^ 128 = (2 * 2 ^ 63) * (2 ^ 63 * 2) := by decide
            _ ≤ (2 * d) * (d * 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd_ge) (Nat.mul_le_mul_right 2 hd_ge)
            _ ≤ Q * (d * 2) := Nat.mul_le_mul_right _ hQ_ge
        omega
      · have hs_ge4 : 4 ≤ s := by
          have : 2 ≤ r + 1 := by omega
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) this
        have hQ_ge_d : d ≤ Q := by
          by_cases hdQ : d ≤ Q
          · exact hdQ
          · exfalso
            have hle' : Q + 1 ≤ d := by omega
            have hmul : (Q + 1) * (s - 1) ≤ d * (s - 1) := Nat.mul_le_mul_right _ hle'
            have hlt_ds : d * (s - 1) < d * s := Nat.mul_lt_mul_of_pos_left (by omega) hd_pos
            omega
        have hprod : 2 ^ 128 ≤ Q * (d * s) := by
          calc 2 ^ 128 = 2 ^ 63 * (2 ^ 63 * 4) := by decide
            _ ≤ d * (d * s) := Nat.mul_le_mul hd_ge (Nat.mul_le_mul hd_ge hs_ge4)
            _ ≤ Q * (d * s) := Nat.mul_le_mul_right _ hQ_ge_d
        omega
  have hQ_lt : A / B < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr
    calc A < 2 ^ 128 := hA
      _ = 2 ^ 64 * 2 ^ 64 := by decide
      _ ≤ 2 ^ 64 * B := Nat.mul_le_mul_left _ hB_ge
  have hq2_le_Q : q2 ≤ A / B := by
    dsimp only [q2]; by_cases hq1 : q1 = 0
    · simp only [hq1, ↓reduceIte]; exact Nat.zero_le _
    · simp only [hq1, ↓reduceIte]; exact Nat.sub_le_of_le_add hq1_le_Q1
  have hQ_le_q2_1 : A / B ≤ q2 + 1 := by
    dsimp only [q2]; by_cases hq1 : q1 = 0
    · simp only [hq1, ↓reduceIte]; rw [hq1] at hQ_le_q1; omega
    · simp only [hq1, ↓reduceIte]; rw [show q1 - 1 + 1 = q1 by omega]; exact hQ_le_q1
  have hq2_lt : q2 < 2 ^ 64 := by omega
  have hq2B_le : q2 * B ≤ A := by
    calc q2 * B ≤ (A / B) * B := Nat.mul_le_mul_right _ hq2_le_Q
      _ ≤ A := Nat.div_mul_le_self A B
  have hrem2_lt : A - q2 * B < 2 * B := by
    have hdm := Nat.div_add_mod A B
    have hmod := Nat.mod_lt A (by omega : 0 < B)
    have h1 : A < (A / B + 1) * B := by
      have : (A / B + 1) * B = B * (A / B) + B := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2 : (A / B + 1) * B ≤ (q2 + 2) * B := Nat.mul_le_mul_right _ (by omega)
    have h3 : (q2 + 2) * B = q2 * B + 2 * B := by rw [Nat.add_mul]
    omega
  refine ⟨hq0_lt, hq2_lt, hq2B_le, hrem2_lt, ?_⟩
  dsimp only []
  by_cases hlt : A - q2 * B < B
  · simp only [hlt, ↓reduceIte]
    have hEq : (A - q2 * B) + q2 * B = A := by omega
    have hq : A / B = q2 := by
      have hdiv := Nat.add_mul_div_right (A - q2 * B) q2 (by omega : 0 < B)
      rw [hEq, Nat.div_eq_of_lt hlt, Nat.zero_add] at hdiv
      exact hdiv
    have hr' : A % B = A - q2 * B := by
      have hmod := Nat.add_mul_mod_self_right (A - q2 * B) q2 B
      rw [hEq, Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    exact ⟨hq.symm, hr'.symm, hq2_lt⟩
  · simp only [hlt, ↓reduceIte]
    have hEq : (A - q2 * B - B) + (q2 + 1) * B = A := by
      have : (q2 + 1) * B = q2 * B + B := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hrlt' : A - q2 * B - B < B := by omega
    have hq : A / B = q2 + 1 := by
      have hdiv := Nat.add_mul_div_right (A - q2 * B - B) (q2 + 1) (by omega : 0 < B)
      rw [hEq, Nat.div_eq_of_lt hrlt', Nat.zero_add] at hdiv
      exact hdiv
    have hr' : A % B = A - q2 * B - B := by
      have hmod := Nat.add_mul_mod_self_right (A - q2 * B - B) (q2 + 1) B
      rw [hEq, Nat.mod_eq_of_lt hrlt'] at hmod
      exact hmod
    exact ⟨hq.symm, hr'.symm, by omega⟩

public theorem div128_bHi_zero_lt {aLo aHi bLo : BitVec 64} (hb : bLo ≠ 0#64)
    (hlt : aHi.toNat < bLo.toNat) :
    let dividend := aHi.toNat <<< 64 ||| aLo.toNat
    dividend = (aHi ++ aLo).toNat ∧
    dividend / bLo.toNat < 2 ^ 64 ∧
    (udiv128 aLo aHi bLo 0#64).truncate 64 = BitVec.ofNat 64 (dividend / bLo.toNat) ∧
    ((udiv128 aLo aHi bLo 0#64) >>> 64).truncate 64 = 0#64 ∧
    (umod128 aLo aHi bLo 0#64).truncate 64 = BitVec.ofNat 64 (dividend % bLo.toNat) ∧
    ((umod128 aLo aHi bLo 0#64) >>> 64).truncate 64 = 0#64 := by
  intro dividend
  have hB : (0#64 ++ bLo : BitVec 128).toNat = bLo.toNat := by
    rw [bv128_toNat_append]; simp
  have hpos : 0 < bLo.toNat := by
    have : bLo.toNat ≠ 0 := fun h0 => hb (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega
  have hdivEq : dividend = (aHi ++ aLo).toNat := (BitVec.toNat_append aHi aLo).symm
  have hqLt : dividend / bLo.toNat < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [hdivEq, bv128_toNat_append]
    have h1 : (aHi.toNat + 1) * 2 ^ 64 ≤ bLo.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    have h2 : (aHi.toNat + 1) * 2 ^ 64 = aHi.toNat * 2 ^ 64 + 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]
    have haLo := aLo.isLt
    have : bLo.toNat * 2 ^ 64 = 2 ^ 64 * bLo.toNat := Nat.mul_comm _ _
    omega
  have hrLt : dividend % bLo.toNat < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ hpos) bLo.isLt
  have hqPair := bv128_lo_hi_of_toNat (udiv128 aLo aHi bLo 0#64)
    (BitVec.ofNat 64 (dividend / bLo.toNat)) 0#64 (by
      simp only [udiv128, BitVec.toNat_udiv, hB, ← hdivEq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hqLt]; omega)
  have hrPair := bv128_lo_hi_of_toNat (umod128 aLo aHi bLo 0#64)
    (BitVec.ofNat 64 (dividend % bLo.toNat)) 0#64 (by
      simp only [umod128, BitVec.toNat_umod, hB, ← hdivEq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrLt]; omega)
  exact ⟨hdivEq, hqLt, hqPair.1, hqPair.2, hrPair.1, hrPair.2⟩

public theorem div128_bHi_zero_ge {aLo aHi bLo : BitVec 64} (hb : bLo ≠ 0#64) :
    let qHi := aHi.toNat / bLo.toNat
    let r1 := aHi.toNat % bLo.toNat
    let d2 := r1 <<< 64 ||| aLo.toNat
    let qLo := d2 / bLo.toNat
    let rLo := d2 % bLo.toNat
    qHi < 2 ^ 64 ∧ r1 < 2 ^ 64 ∧ qLo < 2 ^ 64 ∧ rLo < 2 ^ 64 ∧
    (udiv128 aLo aHi bLo 0#64).truncate 64 = BitVec.ofNat 64 qLo ∧
    ((udiv128 aLo aHi bLo 0#64) >>> 64).truncate 64 = BitVec.ofNat 64 qHi ∧
    (umod128 aLo aHi bLo 0#64).truncate 64 = BitVec.ofNat 64 rLo ∧
    ((umod128 aLo aHi bLo 0#64) >>> 64).truncate 64 = 0#64 := by
  intro qHi r1 d2 qLo rLo
  have hpos : 0 < bLo.toNat := by
    have : bLo.toNat ≠ 0 := fun h0 => hb (BitVec.eq_of_toNat_eq (by simpa using h0))
    omega
  have hB : (0#64 ++ bLo : BitVec 128).toNat = bLo.toNat := by
    rw [bv128_toNat_append]; simp
  have hqHiLt : qHi < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) aHi.isLt
  have hr1LtB : r1 < bLo.toNat := Nat.mod_lt _ hpos
  have hr1Lt : r1 < 2 ^ 64 := Nat.lt_trans hr1LtB bLo.isLt
  have hd2 : d2 = r1 * 2 ^ 64 + aLo.toNat := by
    rw [show d2 = r1 * 2 ^ 64 ||| aLo.toNat from by simp [d2, Nat.shiftLeft_eq]]
    exact nat_mul_pow_or_add aLo.isLt
  have hqLoLt : qLo < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [hd2]
    have h1 : (r1 + 1) * 2 ^ 64 ≤ bLo.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    have h2 : (r1 + 1) * 2 ^ 64 = r1 * 2 ^ 64 + 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul]
    have haLo := aLo.isLt
    have : bLo.toNat * 2 ^ 64 = 2 ^ 64 * bLo.toNat := Nat.mul_comm _ _
    omega
  have hrLoLt : rLo < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ hpos) bLo.isLt
  have hA_decomp : (aHi ++ aLo).toNat = (qHi * 2 ^ 64 + qLo) * bLo.toNat + rLo := by
    rw [bv128_toNat_append]
    have h1 : aHi.toNat = bLo.toNat * qHi + r1 := (Nat.div_add_mod aHi.toNat bLo.toNat).symm
    have h2 : r1 * 2 ^ 64 + aLo.toNat = bLo.toNat * qLo + rLo := by
      rw [← hd2]; exact (Nat.div_add_mod d2 bLo.toNat).symm
    have h3 : (bLo.toNat * qHi + r1) * 2 ^ 64 = bLo.toNat * qHi * 2 ^ 64 + r1 * 2 ^ 64 := Nat.add_mul _ _ _
    have h4 : (qHi * 2 ^ 64 + qLo) * bLo.toNat = bLo.toNat * qHi * 2 ^ 64 + bLo.toNat * qLo := by
      rw [Nat.add_mul, Nat.mul_comm qLo, Nat.mul_comm (qHi * 2 ^ 64), Nat.mul_assoc]
    rw [h1, h3, Nat.add_assoc, h2, ← Nat.add_assoc, ← h4]
  have hrLoLtB : rLo < bLo.toNat := Nat.mod_lt _ hpos
  have hqTot : (aHi ++ aLo).toNat / bLo.toNat = qHi * 2 ^ 64 + qLo := by
    rw [hA_decomp, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hrLoLtB, Nat.zero_add]
  have hrTot : (aHi ++ aLo).toNat % bLo.toNat = rLo := by
    rw [hA_decomp, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLoLtB]
  have hqPair := bv128_lo_hi_of_toNat (udiv128 aLo aHi bLo 0#64)
    (BitVec.ofNat 64 qLo) (BitVec.ofNat 64 qHi) (by
      simp only [udiv128, BitVec.toNat_udiv, hB, hqTot, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hqHiLt, Nat.mod_eq_of_lt hqLoLt])
  have hrPair := bv128_lo_hi_of_toNat (umod128 aLo aHi bLo 0#64)
    (BitVec.ofNat 64 rLo) 0#64 (by
      simp only [umod128, BitVec.toNat_umod, hB, hrTot, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrLoLt]; omega)
  exact ⟨hqHiLt, hr1Lt, hqLoLt, hrLoLt, hqPair.1, hqPair.2, hrPair.1, hrPair.2⟩

/-! ## Compact Register-Only Step Lemmas -/

private theorem bv64_add_ofNat (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

public theorem agree_gpr {m : BitVec 16} {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept m fm rb1 rb2) (r : Reg64) (hm : m.getLsbD r.toNat = false := by simp) :
    rb1.readReg64 r = rb2.readReg64 r := h.1 r hm

public theorem agree_cf {m : BitVec 16} {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept m fm rb1 rb2) (hm : fm.cf = false := by decide) :
    rb1.rflags.cf = rb2.rflags.cf := h.2.2.1.1 hm

public theorem agree_zf {m : BitVec 16} {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept m fm rb1 rb2) (hm : fm.zf = false := by decide) :
    rb1.rflags.zf = rb2.rflags.zf := h.2.2.1.2.2.2.1 hm

public theorem agree_df {m : BitVec 16} {fm : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : X86Regs.agreeExcept m fm rb1 rb2) :
    rb1.rflags.df = rb2.rflags.df := h.2.2.1.2.2.2.2.2.2

public theorem rflags_writeReg64' (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

public theorem rflags_setRFlags' (rb : X86Regs) (rf : RFlags) :
    (rb.setRFlags rf).rflags = rf := rfl

public theorem reaches_abstract_rb {cfg : RunCfg} {pc : BitVec 64}
    {C : X86.SepProp} {rbVal : X86Regs} {F : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ rb' : X86Regs, rb' = rbVal → X86.Reaches cfg pc (C ∗ X86.regsOwn rb' ∗ F) Q) :
    X86.Reaches cfg pc (C ∗ X86.regsOwn rbVal ∗ F) Q := h rbVal rfl

public theorem step_xor_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg dst) (.imm imm), bs.length)) :
    let res := (((rb.readReg64 dst).truncate 32).zeroExtend 64 ^^^ (imm &&& 0xffffffff#64)) &&& 0xffffffff#64
    let rf := (computeLogicFlags .D32 res rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 dst ((res.truncate 32).zeroExtend 64)).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro res rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg32,
    CpuState.writeReg32, opSizeMask, computeLogicFlags, res, rf]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_sub_reg8_reg8 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg8} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .B8 (.reg8 dst) (.reg8 src), bs.length)) :
    let res := computeSub .B8 ((rb.readReg8 dst).zeroExtend 64) ((rb.readReg8 src).zeroExtend 64) false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg8 dst (res.1.truncate 8)).setRFlags res.2)) := by
  intro res
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    writeRmOperand, res]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem reaches_weaken_flags_all {cfg : RunCfg} {pc pcNext : BitVec 64}
    {P : X86.SepProp} {rb : X86Regs} {rf : RFlags} {uf : RFlagsMask}
    (hdf : rf.df = rb.rflags.df)
    (h : X86.Reaches cfg pc P (fun pc' => ⌜pc' = pcNext⌝ ∗
      ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 uf (rb.setRFlags rf) rb'⌝ ∗ X86.regsOwn rb')) :
    X86.Reaches cfg pc P (fun pc' => ⌜pc' = pcNext⌝ ∗
      ∃ₛ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all rb rb'⌝ ∗ X86.regsOwn rb') := by
  refine X86.Reaches.conseq (X86.Entails.refl _) (fun pc' => ?_) h
  refine X86.sepConj_mono_right _ ?_
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.pure_sepConj_elim_left fun hAgree => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left ?_ (X86.Entails.refl _)
  refine ⟨fun r hr => hAgree.1 r hr, hAgree.2.1, ?_, hAgree.2.2.2⟩
  refine ⟨fun hm => absurd hm (by decide), fun hm => absurd hm (by decide),
    fun hm => absurd hm (by decide), fun hm => absurd hm (by decide),
    fun hm => absurd hm (by decide), fun hm => absurd hm (by decide), ?_⟩
  have h1 := hAgree.2.2.1.2.2.2.2.2.2
  rw [rflags_setRFlags', hdf] at h1
  exact h1

public theorem step_shrd_reg64_reg64_cl_nonzero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shrd .Q64 (.reg dst) src .cl, bs.length))
    (hcntPos : 1 ≤ (rb.readReg8 .cl).toNat &&& 63) :
    let cnt := (rb.readReg8 .cl).toNat &&& 63
    let val := (((rb.readReg64 dst >>> cnt) ||| (rb.readReg64 src <<< (64 - cnt))) &&& 0xffffffffffffffff#64)
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 dst val) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro cnt val
  let rf : RFlags :=
    { cf := (rb.readReg64 dst).getLsbD (cnt - 1), pf := parity8 (val.truncate 8),
      af := false, zf := val == 0#64, sf := val.getLsbD 63,
      of := if cnt == 1 then (val.getLsbD 63 != (rb.readReg64 dst).getLsbD 63) else false,
      df := rb.rflags.df }
  refine reaches_weaken_flags_all (rf := rf) (uf := { af := true, of := cnt != 1 }) rfl ?_
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hc_le : cnt ≤ 63 := Nat.and_le_right
  have hnotgt : ¬(cnt > 64) := by omega
  have hneq64 : (cnt == 64) = false := by simp [beq_eq_false_iff_ne]; omega
  have hneq0 : (cnt == 0) = false := by simp [beq_eq_false_iff_ne]; omega
  dsimp only [execInstPure, execInstWithSvc, evalShldShrd, readRmOperand, readShiftCount,
    CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte,
    show ((s.readReg8 .cl).toNat &&& 63) = cnt from rfl, hneq0, hnotgt, hneq64, Bool.false_eq_true]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_shrd_reg64_reg64_cl_zero {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shrd .Q64 (.reg dst) src .cl, bs.length))
    (hcntZero : (rb.readReg8 .cl).toNat &&& 63 = 0) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShldShrd, readRmOperand, writeRmOperand,
    readShiftCount, CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  have hz : (s.readReg8 .cl).toNat &&& 63 = 0 := hcntZero
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, hz, beq_self_eq_true, ↓reduceIte,
    EvalResult.pure]
  have hw : X86Regs.ofState ((s.writeReg64 dst (s.readReg64 dst)).setRip (s.rip + BitVec.ofNat 64 bs.length)) =
      X86Regs.ofState s := by
    cases s with | mk r m p st => cases r; cases dst <;> rfl
  exact ⟨hrun, rfl, hw, rfl, rfl, rfl, rfl, trivial, trivial⟩

public theorem step_shld_reg64_reg64_imm {cfg : RunCfg} {pc : BitVec 64} {imm : BitVec 8}
    {bs : List (BitVec 8)} {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shld .Q64 (.reg dst) src (.imm imm), bs.length))
    (hcntPos : 1 ≤ imm.toNat &&& 63) :
    let cnt := imm.toNat &&& 63
    let val := (((rb.readReg64 dst <<< cnt) ||| (rb.readReg64 src >>> (64 - cnt))) &&& 0xffffffffffffffff#64)
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 dst val) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro cnt val
  let rf : RFlags :=
    { cf := (rb.readReg64 dst).getLsbD (64 - cnt), pf := parity8 (val.truncate 8),
      af := false, zf := val == 0#64, sf := val.getLsbD 63,
      of := if cnt == 1 then (val.getLsbD 63 != (rb.readReg64 dst).getLsbD 63) else false,
      df := rb.rflags.df }
  refine reaches_weaken_flags_all (rf := rf) (uf := { af := true, of := cnt != 1 }) rfl ?_
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hc_le : cnt ≤ 63 := Nat.and_le_right
  have hnotgt : ¬(cnt > 64) := by omega
  have hneq64 : (cnt == 64) = false := by simp [beq_eq_false_iff_ne]; omega
  have hneq0 : (cnt == 0) = false := by simp [beq_eq_false_iff_ne]; omega
  dsimp only [execInstPure, execInstWithSvc, evalShldShrd, readRmOperand, readShiftCount,
    CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte,
    show (imm.toNat &&& 63) = cnt from rfl, hneq0, hnotgt, hneq64, Bool.false_eq_true]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_shr_reg64_one {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .Q64 (.reg dst) .one, bs.length)) :
    let v := rb.readReg64 dst >>> 1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 dst v) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro v
  let rf : RFlags :=
    { cf := (rb.readReg64 dst).getLsbD 0, pf := parity8 (v.truncate 8),
      af := false, zf := v == 0#64, sf := v.getLsbD 63,
      of := (rb.readReg64 dst).getLsbD 63, df := rb.rflags.df }
  refine reaches_weaken_flags_all (rf := rf) (uf := { af := true, of := false }) rfl ?_
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, readShiftCount,
    CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  simp only [show (OpSize.Q64 == OpSize.Q64) = true from rfl, ↓reduceIte,
    show ((1 &&& 63) == 0) = false from rfl, Bool.false_eq_true]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_shr_reg64_imm32 {cfg : RunCfg} {pc : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.shift .shr .Q64 (.reg dst) (.imm 0x20#8), bs.length)) :
    let v := rb.readReg64 dst >>> 32
    let rf : RFlags :=
      { cf := (rb.readReg64 dst).getLsbD 31, pf := parity8 (v.truncate 8),
        af := false, zf := v == 0#64, sf := v.getLsbD 63, of := false, df := rb.rflags.df }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true, of := true } ((rb.writeReg64 dst v).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro v rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalShift, readRmOperand, readShiftCount,
    CpuState.readRegSize, CpuState.writeRegSize, OpSize.bits, opSizeMask]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_div_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mulDiv .div .Q64 (.reg src), bs.length))
    (hNz : rb.readReg64 src ≠ 0#64)
    (hNoOvf : ((rb.readReg64 .rdx).toNat <<< 64 ||| (rb.readReg64 .rax).toNat) /
      (rb.readReg64 src).toNat < 2 ^ 64) :
    let dividend := (rb.readReg64 .rdx).toNat <<< 64 ||| (rb.readReg64 .rax).toNat
    let q := BitVec.ofNat 64 (dividend / (rb.readReg64 src).toNat)
    let r := BitVec.ofNat 64 (dividend % (rb.readReg64 src).toNat)
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all ((rb.writeReg64 .rax q).writeReg64 .rdx r) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro dividend q r
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hbe : (s.readReg64 src == 0#64) = false := beq_false_of_ne hNz
  have hsh : (1 <<< 64 : Nat) = 2 ^ 64 := by decide
  have hge : ¬(dividend / (s.readReg64 src).toNat ≥ 1 <<< 64) := by
    dsimp only [dividend]; rw [hsh]; exact Nat.not_le.mpr hNoOvf
  dsimp only [execInstPure, execInstWithSvc, evalMulDiv, readRmOperand,
    CpuState.readRegSize, OpSize.bits, opSizeMask]
  simp only [hbe, Bool.false_eq_true, ↓reduceIte]
  have hge' : ¬(((s.readReg64 .rdx).toNat <<< 64 ||| (s.readReg64 .rax).toNat) /
      (s.readReg64 src).toNat ≥ 1 <<< 64) := hge
  simp only [hge', ↓reduceIte]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

public theorem step_div_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mulDiv .div .D32 (.reg src), bs.length))
    (hNz : ((rb.readReg64 src).truncate 32).zeroExtend 64 ≠ 0#64)
    (hNoOvf : ((((rb.readReg64 .rdx).truncate 32).zeroExtend 64).toNat <<< 32 |||
      (((rb.readReg64 .rax).truncate 32).zeroExtend 64).toNat) /
      (((rb.readReg64 src).truncate 32).zeroExtend 64).toNat < 2 ^ 32) :
    let d := (((rb.readReg64 src).truncate 32).zeroExtend 64).toNat
    let dividend := (((rb.readReg64 .rdx).truncate 32).zeroExtend 64).toNat <<< 32 |||
      (((rb.readReg64 .rax).truncate 32).zeroExtend 64).toNat
    let q := (BitVec.ofNat 32 (dividend / d)).zeroExtend 64
    let r := (BitVec.ofNat 32 (dividend % d)).zeroExtend 64
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all ((rb.writeReg64 .rax q).writeReg64 .rdx r) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro d dividend q r
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hbe : (((s.readReg32 src).zeroExtend 64) == 0#64) = false := beq_false_of_ne hNz
  have hsh : (1 <<< 32 : Nat) = 2 ^ 32 := by decide
  have hge : ¬(dividend / d ≥ 1 <<< 32) := by
    dsimp only [dividend, d]; rw [hsh]; exact Nat.not_le.mpr hNoOvf
  dsimp only [execInstPure, execInstWithSvc, evalMulDiv, readRmOperand,
    CpuState.readRegSize, CpuState.writeReg32, OpSize.bits, opSizeMask]
  simp only [hbe, Bool.false_eq_true, ↓reduceIte]
  have hge' : ¬((((s.readReg32 .rdx).zeroExtend 64).toNat <<< 32 |||
      ((s.readReg32 .rax).zeroExtend 64).toNat) /
      ((s.readReg32 src).zeroExtend 64).toNat ≥ 1 <<< 32) := hge
  simp only [hge', ↓reduceIte]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩

public theorem step_adc_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .adc .Q64 (.reg dst) (.imm imm), bs.length)) :
    let res := computeAdd .Q64 (rb.readReg64 dst) imm rb.rflags.cf rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res.1).setRFlags res.2)) := by
  intro res
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, opSizeMask, res]
  rw [bv64_and_mask64']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_sbb_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sbb .Q64 (.reg dst) (.reg src), bs.length)) :
    let res := computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) rb.rflags.cf rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res.1).setRFlags res.2)) := by
  intro res
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, res]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_sbb_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sbb .Q64 (.reg dst) (.imm imm), bs.length)) :
    let res := computeSub .Q64 (rb.readReg64 dst) imm rb.rflags.cf rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 dst res.1).setRFlags res.2)) := by
  intro res
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, opSizeMask, res]
  rw [bv64_and_mask64']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_imul2_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.imul2 .Q64 dst (.reg src), bs.length)) :
    let prod := rb.readReg64 dst * rb.readReg64 src
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 RFlagsMask.all (rb.writeReg64 dst prod) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro prod
  let sprod : Int := sInt .Q64 (rb.readReg64 dst) * sInt .Q64 (rb.readReg64 src)
  let ovf : Bool := sprod != sInt .Q64 prod
  let rf : RFlags := { rb.rflags with cf := ovf, of := ovf }
  refine reaches_weaken_flags_all (rf := rf) (uf := mulUndefFlags) rfl ?_
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  have hmul : BitVec.ofInt 64 (sInt .Q64 (s.readReg64 dst) * sInt .Q64 (s.readReg64 src)) =
      s.readReg64 dst * s.readReg64 src := by
    have hEq : ∀ x : BitVec 64, BitVec.ofInt 64 (sInt .Q64 x) = x := fun x => by
      simp only [sInt, OpSize.bits, opSizeMask, bv64_and_mask64']
      split
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt]
        have hx := x.isLt
        have hsh : (1 <<< 64 : Nat) = 2 ^ 64 := by decide
        rw [hsh]
        have hm : (((x.toNat : Int) - (2 ^ 64 : Int)) % (2 ^ 64 : Int)) = (x.toNat : Int) := by omega
        change (((x.toNat : Int) - (2 ^ 64 : Int)) % (2 ^ 64 : Int)).toNat = x.toNat
        rw [hm]; rfl
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt]
        have hx := x.isLt
        have hm : ((x.toNat : Int) % (2 ^ 64 : Int)) = (x.toNat : Int) := by omega
        change ((x.toNat : Int) % (2 ^ 64 : Int)).toNat = x.toNat
        rw [hm]; rfl
    rw [BitVec.ofInt_mul, hEq, hEq]
  dsimp only [execInstPure, execInstWithSvc, evalImul2, evalImulBin, readRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, opSizeMask]
  rw [hmul, bv64_and_mask64']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem step_or_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .or .Q64 (.reg dst) (.reg src), bs.length)) :
    let v := rb.readReg64 dst ||| rb.readReg64 src
    let rf := (computeLogicFlags .Q64 v rb.rflags.df).1
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜X86Regs.agreeExcept 0#16 { af := true } ((rb.writeReg64 dst v).setRFlags rf) rb'⌝ ∗
          X86.regsOwn rb') := by
  intro v rf
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, evalAlu, readRmOperand, readOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, opSizeMask, computeLogicFlags, v, rf]
  rw [bv64_and_mask64']
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 128-bit `mul`/`sub`/`sbb` Arithmetic Bridge & Return Helper -/

public theorem computeSub_Q64_cf (a b : BitVec 64) (bin df : Bool) :
    (computeSub .Q64 a b bin df).2.cf = decide (a.toNat < b.toNat + if bin then 1 else 0) := by
  simp only [computeSub, opSizeMask, bv64_and_mask64']

public theorem computeSub_Q64_val (a b : BitVec 64) (bin df : Bool) :
    (computeSub .Q64 a b bin df).1 = a - b - (if bin then 1#64 else 0#64) := by
  simp only [computeSub, opSizeMask, bv64_and_mask64']

public theorem bv64_sub128_exact {xLo xHi yLo yHi : BitVec 64} {df1 df2 : Bool}
    (hle : yHi.toNat * 2 ^ 64 + yLo.toNat ≤ xHi.toNat * 2 ^ 64 + xLo.toNat) :
    let s1 := computeSub .Q64 xLo yLo false df1
    let s2 := computeSub .Q64 xHi yHi s1.2.cf df2
    s2.1.toNat * 2 ^ 64 + s1.1.toNat =
      (xHi.toNat * 2 ^ 64 + xLo.toNat) - (yHi.toNat * 2 ^ 64 + yLo.toNat) := by
  intro s1 s2
  have hcf1 : s1.2.cf = decide (xLo.toNat < yLo.toNat) := by
    simp [s1, computeSub_Q64_cf]
  have hv1 : s1.1 = xLo - yLo := by simp [s1, computeSub_Q64_val]
  have hv2 : s2.1 = xHi - yHi - (if s1.2.cf then 1#64 else 0#64) := by
    simp [s2, computeSub_Q64_val]
  have hxLo := xLo.isLt; have hyLo := yLo.isLt; have hxHi := xHi.isLt; have hyHi := yHi.isLt
  by_cases hlt : xLo.toNat < yLo.toNat
  · have hc : s1.2.cf = true := by rw [hcf1]; exact decide_eq_true hlt
    have hv1Nat : s1.1.toNat = xLo.toNat + 2 ^ 64 - yLo.toNat := by
      rw [hv1, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]; omega
    have hhiGe : yHi.toNat + 1 ≤ xHi.toNat := by
      by_cases h : yHi.toNat + 1 ≤ xHi.toNat
      · exact h
      · exfalso
        have hle' : xHi.toNat ≤ yHi.toNat := by omega
        have hmul : xHi.toNat * 2 ^ 64 ≤ yHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hle'
        omega
    have hv2Nat : s2.1.toNat = xHi.toNat - (yHi.toNat + 1) := by
      rw [hv2, hc]; simp only [↓reduceIte]
      have h1 : (xHi - yHi).toNat = xHi.toNat - yHi.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - yHi.toNat + xHi.toNat = (xHi.toNat - yHi.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub, h1]
      have h1v : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1v]
      have : 2 ^ 64 - 1 + (xHi.toNat - yHi.toNat) = (xHi.toNat - (yHi.toNat + 1)) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hv1Nat, hv2Nat]
    have hmul : (xHi.toNat - (yHi.toNat + 1)) * 2 ^ 64 =
        xHi.toNat * 2 ^ 64 - (yHi.toNat * 2 ^ 64 + 2 ^ 64) := by
      rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul]
    rw [hmul]
    have hge2 : yHi.toNat * 2 ^ 64 + 2 ^ 64 ≤ xHi.toNat * 2 ^ 64 := by
      have := Nat.mul_le_mul_right (2 ^ 64) hhiGe
      rwa [Nat.add_mul, Nat.one_mul] at this
    omega
  · have hc : s1.2.cf = false := by rw [hcf1]; exact decide_eq_false hlt
    have hv1Nat : s1.1.toNat = xLo.toNat - yLo.toNat := by
      rw [hv1, BitVec.toNat_sub]
      have : 2 ^ 64 - yLo.toNat + xLo.toNat = (xLo.toNat - yLo.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hhiGe : yHi.toNat ≤ xHi.toNat := by
      by_cases h : yHi.toNat ≤ xHi.toNat
      · exact h
      · exfalso
        have hlt' : xHi.toNat + 1 ≤ yHi.toNat := by omega
        have hmul := Nat.mul_le_mul_right (2 ^ 64) hlt'
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
    have hv2Nat : s2.1.toNat = xHi.toNat - yHi.toNat := by
      rw [hv2, hc]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.toNat_sub]
      have : 2 ^ 64 - yHi.toNat + xHi.toNat = (xHi.toNat - yHi.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hv1Nat, hv2Nat, Nat.sub_mul]
    have hmul := Nat.mul_le_mul_right (2 ^ 64) hhiGe
    omega

public theorem bv64_cmp128_cf {xLo xHi yLo yHi : BitVec 64} {df1 df2 : Bool} :
    let c1 := computeSub .Q64 xLo yLo false df1
    let c2 := computeSub .Q64 xHi yHi c1.2.cf df2
    c2.2.cf = decide (xHi.toNat * 2 ^ 64 + xLo.toNat < yHi.toNat * 2 ^ 64 + yLo.toNat) := by
  intro c1 c2
  have hc1 : c1.2.cf = decide (xLo.toNat < yLo.toNat) := by simp [c1, computeSub_Q64_cf]
  have hc2 : c2.2.cf = decide (xHi.toNat < yHi.toNat + if c1.2.cf then 1 else 0) :=
    computeSub_Q64_cf xHi yHi c1.2.cf df2
  rw [hc2, hc1]
  have hxLo := xLo.isLt; have hyLo := yLo.isLt
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  by_cases hlo : xLo.toNat < yLo.toNat
  · simp only [hlo, ↓reduceIte]
    constructor
    · intro hlt
      have h1 := Nat.mul_le_mul_right (2 ^ 64) (show xHi.toNat + 1 ≤ yHi.toNat + 1 by omega)
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h1; omega
    · intro hlt
      by_cases h : xHi.toNat < yHi.toNat + 1
      · exact h
      · exfalso
        have h1 := Nat.mul_le_mul_right (2 ^ 64) (show yHi.toNat + 1 ≤ xHi.toNat by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
  · simp only [hlo, ↓reduceIte, Nat.add_zero]
    constructor
    · intro hlt
      have h1 := Nat.mul_le_mul_right (2 ^ 64) (show xHi.toNat + 1 ≤ yHi.toNat by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · intro hlt
      by_cases h : xHi.toNat < yHi.toNat
      · exact h
      · exfalso
        have h1 := Nat.mul_le_mul_right (2 ^ 64) (show yHi.toNat ≤ xHi.toNat by omega)
        omega

public theorem bv64_mul_sub_sbb_knuth {aLo aHi bLo bHi q2 : BitVec 64} {df1 df2 df3 df4 df5 df6 df7 : Bool}
    (hle : q2.toNat * (bHi ++ bLo).toNat ≤ (aHi ++ aLo).toNat) :
    let A := (aHi ++ aLo).toNat
    let B := (bHi ++ bLo).toNat
    let pNat := bLo.toNat * q2.toNat
    let pLo : BitVec 64 := BitVec.ofNat 64 pNat
    let pHi : BitVec 64 := BitVec.ofNat 64 (pNat >>> 64) + bHi * q2
    let sub1 := computeSub .Q64 aLo pLo false df1
    let sub2 := computeSub .Q64 aHi pHi sub1.2.cf df2
    let rem2Lo := sub1.1
    let rem2Hi := sub2.1
    let cmp1 := computeSub .Q64 rem2Lo bLo false df3
    let cmp2 := computeSub .Q64 rem2Hi bHi cmp1.2.cf df4
    let cf3 := cmp2.2.cf
    let rem2 := A - q2.toNat * B
    rem2Hi.toNat * 2 ^ 64 + rem2Lo.toNat = rem2 ∧
    cf3 = decide (rem2 < B) ∧
    (computeSub .Q64 q2 0xffffffffffffffff#64 cf3 df5).1 =
      BitVec.ofNat 64 (if rem2 < B then q2.toNat else q2.toNat + 1) ∧
    (let adjLo := if cf3 then 0#64 else bLo
     let adjHi := if cf3 then 0#64 else bHi
     let sLo := computeSub .Q64 rem2Lo adjLo false df6
     let sHi := computeSub .Q64 rem2Hi adjHi sLo.2.cf df7
     sHi.1.toNat * 2 ^ 64 + sLo.1.toNat = if rem2 < B then rem2 else rem2 - B) := by
  intro A B pNat pLo pHi sub1 sub2 rem2Lo rem2Hi cmp1 cmp2 cf3 rem2
  have hA_eq : A = aHi.toNat * 2 ^ 64 + aLo.toNat := bv128_toNat_append aHi aLo
  have hB_eq : B = bHi.toNat * 2 ^ 64 + bLo.toNat := bv128_toNat_append bHi bLo
  have hqB_lt : q2.toNat * B < 2 ^ 128 := Nat.lt_of_le_of_lt hle (aHi ++ aLo).isLt
  have hpDiv : pNat = (pNat >>> 64) * 2 ^ 64 + pNat % 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]; exact (Nat.div_add_mod pNat (2 ^ 64)).symm
  have hqB_decomp : q2.toNat * B = (bHi.toNat * q2.toNat + (pNat >>> 64)) * 2 ^ 64 + pNat % 2 ^ 64 := by
    have h1 : q2.toNat * B = bHi.toNat * q2.toNat * 2 ^ 64 + pNat := by
      rw [hB_eq, Nat.mul_add, Nat.mul_comm q2.toNat bLo.toNat, ← Nat.mul_assoc,
        Nat.mul_comm q2.toNat bHi.toNat]
    rw [h1, Nat.add_mul, Nat.add_assoc, ← hpDiv]
  have hpHi_nat_lt : bHi.toNat * q2.toNat + (pNat >>> 64) < 2 ^ 64 := by
    have h1 : (bHi.toNat * q2.toNat + (pNat >>> 64)) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by
      have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hpLo_toNat : pLo.toNat = pNat % 2 ^ 64 := by simp [pLo, BitVec.toNat_ofNat]
  have hpHi_toNat : pHi.toNat = bHi.toNat * q2.toNat + (pNat >>> 64) := by
    simp only [pHi, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show pNat >>> 64 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show bHi.toNat * q2.toNat < 2 ^ 64 by omega), Nat.add_comm]
    exact Nat.mod_eq_of_lt hpHi_nat_lt
  have hqB_prod : pHi.toNat * 2 ^ 64 + pLo.toNat = q2.toNat * B := by
    rw [hpHi_toNat, hpLo_toNat, hqB_decomp]
  have hrem2_eq : rem2Hi.toNat * 2 ^ 64 + rem2Lo.toNat = rem2 := by
    have h1 := bv64_sub128_exact (xLo := aLo) (xHi := aHi) (yLo := pLo) (yHi := pHi)
      (df1 := df1) (df2 := df2) (by rw [hqB_prod, ← hA_eq]; exact hle)
    rwa [hqB_prod, ← hA_eq] at h1
  have hcf3_eq : cf3 = decide (rem2 < B) := by
    have h1 := bv64_cmp128_cf (xLo := rem2Lo) (xHi := rem2Hi) (yLo := bLo) (yHi := bHi)
      (df1 := df3) (df2 := df4)
    rwa [hrem2_eq, ← hB_eq] at h1
  have hqAdj : (computeSub .Q64 q2 0xffffffffffffffff#64 cf3 df5).1 =
      BitVec.ofNat 64 (if rem2 < B then q2.toNat else q2.toNat + 1) := by
    rw [computeSub_Q64_val, hcf3_eq]
    by_cases hlt : rem2 < B
    · simp only [hlt, decide_true, ↓reduceIte]
      have h1 : q2 - 0xffffffffffffffff#64 - 1#64 = q2 := by bv_omega
      rw [h1]; apply BitVec.eq_of_toNat_eq; simp
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : q2 - 0xffffffffffffffff#64 - 0#64 = q2 + 1#64 := by bv_omega
      rw [h1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨hrem2_eq, hcf3_eq, hqAdj, ?_⟩
  dsimp only []
  rw [hcf3_eq]
  by_cases hlt : rem2 < B
  · simp only [hlt, decide_true, ↓reduceIte]
    have h1 := bv64_sub128_exact (xLo := rem2Lo) (xHi := rem2Hi) (yLo := 0#64) (yHi := 0#64)
      (df1 := df6) (df2 := df7) (by simp)
    simpa [hrem2_eq] using h1
  · simp only [hlt, decide_false, ↓reduceIte]
    have h1 := bv64_sub128_exact (xLo := rem2Lo) (xHi := rem2Hi) (yLo := bLo) (yHi := bHi)
      (df1 := df6) (df2 := df7) (by rw [hrem2_eq, ← hB_eq]; omega)
    rwa [hrem2_eq, ← hB_eq] at h1

public theorem bv64_adc_neg1_dec (q1 : BitVec 64) (df : Bool) :
    let cmp := computeSub .Q64 q1 1#64 false df
    let res := computeAdd .Q64 q1 0xffffffffffffffff#64 cmp.2.cf df
    res.1 = BitVec.ofNat 64 (if q1.toNat = 0 then 0 else q1.toNat - 1) := by
  have hcf : (computeSub .Q64 q1 1#64 false df).2.cf = decide (q1.toNat < 1) := by
    simp [computeSub_Q64_cf]
  dsimp only []; rw [hcf]
  simp only [computeAdd, opSizeMask, bv64_and_mask64']
  by_cases h0 : q1.toNat = 0
  · have hq0 : q1 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
    subst hq0; decide
  · have hlt : ¬(q1.toNat < 1) := by omega
    simp only [h0, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq
    have hq := q1.isLt
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q1.toNat - 1 < 2 ^ 64 by omega),
      show (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 by decide]
    have : q1.toNat + (2 ^ 64 - 1) = (q1.toNat - 1) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

public theorem readCallConvArgs_sysv6Ret2 (rb : X86Regs) :
    readCallConvArgs sysv6Ret2Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl

public theorem readCallConvRets_sysv6Ret2 (rb : X86Regs) :
    readCallConvRets sysv6Ret2Cc rb =
      [.int .w64 (rb.readReg64 .rax), .int .w64 (rb.readReg64 .rdx)] := rfl

public theorem ret_sysv6Ret2 {runCfg : RunCfg} {base retAddr : BitVec 64} {off cap : Nat}
    {slice : List (BitVec 8)}
    {rb0 rb : X86Regs} {Drop Post : X86.SepProp} {qLo qHi : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCode : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0xc3#8])
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hRbp : rb.readReg64 .rbp = rb0.readReg64 .rbp)
    (hRbx : rb.readReg64 .rbx = rb0.readReg64 .rbx)
    (hR12 : rb.readReg64 .r12 = rb0.readReg64 .r12)
    (hR13 : rb.readReg64 .r13 = rb0.readReg64 .r13)
    (hR14 : rb.readReg64 .r14 = rb0.readReg64 .r14)
    (hR15 : rb.readReg64 .r15 = rb0.readReg64 .r15)
    (hDf : rb.rflags.df = rb0.rflags.df)
    (hRax : rb.readReg64 .rax = qLo)
    (hRdx : rb.readReg64 .rdx = qHi) :
    X86.Reaches runCfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗ Post ∗ Drop)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLo, .int .w64 qHi]⌝ ∗ Post) := by
  have hret := X86.step_ret (cfg := runCfg) (pc := base + BitVec.ofNat 64 off)
    (rb := rb) (retAddr := retAddr) (q := .full) (hNoExt _)
  rw [hRsp] at hret
  refine X86.Reaches.bupd_post (X86.Reaches.conseq
    (by
      dsimp only [X86.retSlot]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr) ∗
          (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ Post ∗ Drop))) ?_
      exact X86.sepConj_mono_left _ (X86.sepConj_mono_left _ hCode))
    (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ Post ∗ Drop) hret))
  dsimp only [X86.retSlot]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((⌜pc' = retAddr⌝ ∗
      (X86.regsOwn (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) ∗
       X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗ Post)) ∗ Drop)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)))
  refine X86.pure_sepConj_intro_left ?_ ?_
  · refine ⟨by simp [readReg64_writeReg64_self], ?_, ?_⟩
    · simpa [rflags_writeReg64'] using hDf
    · intro loc hloc
      simp only [sysv6Ret2Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil,
        or_false] at hloc
      rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [x86LocEnv, readReg64_writeReg64_of_ne, hRbx]
      · simp [x86LocEnv, readReg64_writeReg64_of_ne, hRbp]
      · simp [x86LocEnv, readReg64_writeReg64_of_ne, hR12]
      · simp [x86LocEnv, readReg64_writeReg64_of_ne, hR13]
      · simp [x86LocEnv, readReg64_writeReg64_of_ne, hR14]
      · simp [x86LocEnv, readReg64_writeReg64_of_ne, hR15]
  · refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.regsOwn (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) ∗
            X86.ptsToU64 (rb0.readReg64 .rsp) .full retAddr ∗
            X86.stackBytes (rb0.readReg64 .rsp) cap) ∗ Post)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left (show readCallConvRets sysv6Ret2Cc
          (rb.writeReg64 .rsp (rb0.readReg64 .rsp + 8#64)) = [.int .w64 qLo, .int .w64 qHi] by
        simp [readCallConvRets_sysv6Ret2, readReg64_writeReg64_of_ne, hRax, hRdx])
        (X86.Entails.refl _))) ?_
    sep_perm

public theorem ret_sysv6Ret2_pure {runCfg : RunCfg} {base retAddr : BitVec 64} {off cap : Nat}
    {slice : List (BitVec 8)}
    {rb0 rb : X86Regs} {Drop : X86.SepProp} {qLo qHi : BitVec 64}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCode : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [0xc3#8])
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp)
    (hRbp : rb.readReg64 .rbp = rb0.readReg64 .rbp)
    (hRbx : rb.readReg64 .rbx = rb0.readReg64 .rbx)
    (hR12 : rb.readReg64 .r12 = rb0.readReg64 .r12)
    (hR13 : rb.readReg64 .r13 = rb0.readReg64 .r13)
    (hR14 : rb.readReg64 .r14 = rb0.readReg64 .r14)
    (hR15 : rb.readReg64 .r15 = rb0.readReg64 .r15)
    (hDf : rb.rflags.df = rb0.rflags.df)
    (hRax : rb.readReg64 .rax = qLo)
    (hRdx : rb.readReg64 .rdx = qHi) :
    X86.Reaches runCfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗ X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb0.readReg64 .rsp) cap ∗ Drop)
      (fun pc' => ⌜pc' = retAddr⌝ ∗
        ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Ret2Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗
          X86.retSlot (rb0.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb0.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Ret2Cc rbOut = [.int .w64 qLo, .int .w64 qHi]⌝) := by
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (ret_sysv6Ret2 (base := base) (retAddr := retAddr) (off := off) (cap := cap)
      (rb0 := rb0) (rb := rb) (Post := X86.emp) (Drop := Drop) (qLo := qLo) (qHi := qHi)
      hNoExt hCode hRsp hRbp hRbx hR12 hR13 hR14 hR15 hDf hRax hRdx)
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rbOut => ?_)
  sep_perm

public theorem readReg8_al (rb : X86Regs) : rb.readReg8 .al = (rb.readReg64 .rax).truncate 8 := rfl
public theorem readReg8_cl (rb : X86Regs) : rb.readReg8 .cl = (rb.readReg64 .rcx).truncate 8 := rfl
public theorem readReg8_dl (rb : X86Regs) : rb.readReg8 .dl = (rb.readReg64 .rdx).truncate 8 := rfl

public theorem readReg8_al_writeReg8_al (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .al v).readReg8 .al = v := by
  change ((rb.writeReg64 .rax ((rb.readReg64 .rax &&& 0xffffffffffffff00#64) ||| v.zeroExtend 64)).readReg64 .rax).truncate 8 = v
  rw [readReg64_writeReg64_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, show i < 64 by omega, BitVec.getLsbD_or, BitVec.getLsbD_and]
  have hm : (0xffffffffffffff00#64 : BitVec 64).getLsbD i = false := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [hm]

public theorem readReg64_writeReg8_al_of_ne (rb : X86Regs) (v : BitVec 8) {r : Reg64} (hr : .rax ≠ r) :
    (rb.writeReg8 .al v).readReg64 r = rb.readReg64 r := by
  change (rb.writeReg64 .rax ((rb.readReg64 .rax &&& 0xffffffffffffff00#64) ||| v.zeroExtend 64)).readReg64 r = rb.readReg64 r
  exact readReg64_writeReg64_of_ne rb hr _

public theorem rflags_writeReg8_al (rb : X86Regs) (v : BitVec 8) :
    (rb.writeReg8 .al v).rflags = rb.rflags := rfl

public theorem bv64_trunc32_zext64_trunc8 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]

public theorem bv64_al_sub_clz {r : Nat} (hr : r < 64) (df : Bool) :
    let dl : BitVec 8 := (BitVec.ofNat 64 (63 - r)).truncate 8
    let sub := computeSub .B8 ((0x40#8 : BitVec 8).zeroExtend 64) (dl.zeroExtend 64) false df
    sub.1.truncate 8 = BitVec.ofNat 8 (r + 1) ∧
    ((sub.1.truncate 8).toNat &&& 63 = if r = 63 then 0 else r + 1) ∧
    ((computeLogicFlags .B8 (((sub.1.truncate 8).zeroExtend 64 &&& (0x40#64 &&& 0xff#64)) &&& 0xff#64) df).1.zf =
      decide (r ≠ 63)) := by
  have hall : ∀ x : Fin 64,
      let dl : BitVec 8 := (BitVec.ofNat 64 (63 - x.val)).truncate 8
      let sub := computeSub .B8 ((0x40#8 : BitVec 8).zeroExtend 64) (dl.zeroExtend 64) false df
      sub.1.truncate 8 = BitVec.ofNat 8 (x.val + 1) ∧
      ((sub.1.truncate 8).toNat &&& 63 = if x.val = 63 then 0 else x.val + 1) ∧
      ((computeLogicFlags .B8 (((sub.1.truncate 8).zeroExtend 64 &&& (0x40#64 &&& 0xff#64)) &&& 0xff#64) df).1.zf =
        decide (x.val ≠ 63)) := by
    cases df <;> decide
  exact hall ⟨r, hr⟩

public theorem bv64_or_shr32_zero {a b : BitVec 64} (h : (a ||| b) >>> 32 = 0#64) :
    ((a.truncate 32).zeroExtend 64) = a ∧ ((b.truncate 32).zeroExtend 64) = b := by
  have hbit : ∀ i, 32 ≤ i → i < 64 → a.getLsbD i = false ∧ b.getLsbD i = false := by
    intro i hi1 hi2
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD (i - 32)) h
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_zero,
      show 32 + (i - 32) = i by omega, Bool.or_eq_false_iff] at h0
    exact h0
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · simp [h32, (hbit i (by omega) hi).1]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · simp [h32, (hbit i (by omega) hi).2]


end VerifiedLibraries.RustStdX86
