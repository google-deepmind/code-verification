/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Atoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.NextPrimeWheel
import VerifiedLibraries.Libcxx.Generated.NextPrimeDecomp

/-!
# ProofLib V5 Machine Proof for LLVM 22 `libc++` `std::__1::__next_prime(size_t)`

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code verification of LLVM 22 `libc++`
`std::__1::__next_prime(unsigned long)` (`_ZNSt3__112__next_primeEm`, `nextPrimeCanonAtom`,
`1816` B / `454` insns) parameterized over any downstream atoms matching `isNextPrimeAtom`,
`isSmallPrimesAtom`, and (for full-range `n ≤ MAX_U64_PRIME`) `isIndicesAtom` by `decide`.

Public exports (in `namespace VerifiedLibraries.Libcxx.Hash`):
- Fast path (`n ≤ 211`, requiring only `smallPrimesAtom`):
  `nextPrimeSmallCallSpec`, `nextPrimeSmallSpec`, `nextPrimeSmall_isNextPrime`,
  `libcxx_next_prime_small_fnSpecAt`, `libcxx_next_prime_small_abi_ok`
- Full 64-bit range (`n ≤ Pure.MAX_U64_PRIME`, requiring `smallPrimesAtom` and `indicesAtom`):
  `nextPrimeCallSpec`, `nextPrimeSpec`,
  `libcxx_next_prime_fnSpecAt`, `libcxx_next_prime_abi_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.NextPrimeDecomp

/-! ## 1. Public Contracts (`nextPrimeSmall` & Full-Range `nextPrime`) -/

public section

/-- V2 `CallSpec` for the `n ≤ 211` `small_primes` binary-search fast path of
    `std::__1::__next_prime(unsigned long)`. -/
@[expose] def nextPrimeSmallCallSpec (n : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 16)
    (pre := fun x0 => ⌜n.toNat ≤ 211 ∧ x0 = n⌝)
    (post := fun _ r0 => ⌜r0 = BitVec.ofNat 64 (Pure.smallPrimesLowerBound n.toNat)⌝)

/-- V1 `AbiSpec` for the `n ≤ 211` `small_primes` binary-search fast path of
    `std::__1::__next_prime(unsigned long)`. -/
@[expose] def nextPrimeSmallSpec (n : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre rb := ⌜n.toNat ≤ 211 ∧ rb.x0 = n⌝
  post _ rb' := ⌜rb'.x0 = BitVec.ofNat 64 (Pure.smallPrimesLowerBound n.toNat)⌝

/-- Corollary tying the `nextPrimeSmall` return value to `Pure.IsNextPrime`. -/
theorem nextPrimeSmall_isNextPrime {n res : BitVec 64}
    (hn : n.toNat ≤ 211)
    (hres : res = BitVec.ofNat 64 (Pure.smallPrimesLowerBound n.toNat)) :
    Pure.IsNextPrime n.toNat res.toNat := by
  subst hres
  have hle : Pure.smallPrimesLowerBound n.toNat ≤ 211 := Pure.smallPrimesLowerBound_le_211 n.toNat
  have hlt : Pure.smallPrimesLowerBound n.toNat < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact Pure.smallPrimesLowerBound_isNextPrime hn

/-- V2 `CallSpec` for full-range `std::__1::__next_prime(unsigned long)` (`n ≤ 2^64 - 59`). -/
@[expose] def nextPrimeCallSpec (n : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 16)
    (pre := fun x0 => ⌜n.toNat ≤ Pure.MAX_U64_PRIME ∧ x0 = n⌝)
    (post := fun _ r0 => ⌜Pure.IsNextPrime n.toNat r0.toNat⌝)

/-- V1 `AbiSpec` for full-range `std::__1::__next_prime(unsigned long)` (`n ≤ 2^64 - 59`). -/
@[expose] def nextPrimeSpec (n : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre rb := ⌜n.toNat ≤ Pure.MAX_U64_PRIME ∧ rb.x0 = n⌝
  post _ rb' := ⌜Pure.IsNextPrime n.toNat rb'.x0.toNat⌝

end

/-! ## 2. `MidProg` Setup, `.rodata` Slice Helpers, & Pure Arithmetic Lemmas -/

private def nextPrimeProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := nextPrime_l2, cc := 0 }

private abbrev nextPrimeExt (spAddr idxAddr fnAddr : BitVec 64) : Arm64EnvCtx :=
  { symAddr := fun s => if s == 0 then spAddr else if s == 1 then idxAddr else fnAddr
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := nextPrime_ccTable }

private def nextPrimeSmallPost (n : BitVec 64) (rets : List Val) : SepProp :=
  match rets with
  | [.int .w64 r0] => ⌜r0 = BitVec.ofNat 64 (Pure.smallPrimesLowerBound n.toNat)⌝
  | _ => ⌜False⌝

private def nextPrimeFullPost (n : BitVec 64) (rets : List Val) : SepProp :=
  match rets with
  | [.int .w64 r0] => ⌜Pure.IsNextPrime n.toNat r0.toNat⌝
  | _ => ⌜False⌝

private abbrev nextPrimeCtx (onExit : ProcessOutcome → Prop)
    (spAddr idxAddr fnAddr : BitVec 64) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := nextPrimeProg, ext := nextPrimeExt spAddr idxAddr fnAddr,
    cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o,
    fn := nextPrime_l2, ab := ab, post := post }

private theorem smallPrimes_decode32 (i : Nat) (hi : i < 48) :
    Val.decodeLE .w32 ((smallPrimesCanonAtom.bytes.drop (4 * i)).take MemW.w32.bytes) =
      .int .w32 (BitVec.ofNat 32 (Pure.smallPrimesTable.getD i 0)) := by
  have hall : (List.range 48).all (fun k =>
      decide (Val.decodeLE .w32 ((smallPrimesCanonAtom.bytes.drop (4 * k)).take MemW.w32.bytes) =
        .int .w32 (BitVec.ofNat 32 (Pure.smallPrimesTable.getD k 0)))) = true := by decide
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall i (List.mem_range.mpr hi))

private theorem indices_decode32 (i : Nat) (hi : i < 48) :
    Val.decodeLE .w32 ((indicesCanonAtom.bytes.drop (4 * i)).take MemW.w32.bytes) =
      .int .w32 (BitVec.ofNat 32 (Pure.indicesTable.getD i 0)) := by
  have hall : (List.range 48).all (fun k =>
      decide (Val.decodeLE .w32 ((indicesCanonAtom.bytes.drop (4 * k)).take MemW.w32.bytes) =
        .int .w32 (BitVec.ofNat 32 (Pure.indicesTable.getD k 0)))) = true := by decide
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall i (List.mem_range.mpr hi))

private theorem smallPrimes_entry_le_211 (i : Nat) (hi : i < 48) :
    Pure.smallPrimesTable.getD i 0 ≤ 211 := by
  have h47 : Pure.smallPrimesTable.getD 47 0 = 211 := rfl
  by_cases h : i = 47
  · rw [h, h47]; omega
  · have := Pure.smallPrimesTable_sorted i 47 (by omega) (by omega); omega

private theorem smallPrimes_entry_ge_11 {j : Nat} (hj1 : 5 ≤ j) (hj2 : j < 48) :
    11 ≤ Pure.smallPrimesTable.getD j 0 := by
  have h5 : Pure.smallPrimesTable.getD 5 0 = 11 := rfl
  by_cases h : j = 5
  · rw [h, h5]; omega
  · have := Pure.smallPrimesTable_sorted 5 j (by omega) hj2; omega

private theorem smallPrimes_getBang_eq_getD (i : Nat) :
    Pure.smallPrimesTable[i]! = Pure.smallPrimesTable.getD i 0 := by
  simp only [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl

private theorem wpOps_load_smallPrime
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {spAddr : BitVec 64} {F : SepProp} {idx : Nat}
    (hAddr : (envGet env addrVar).as64 = spAddr + BitVec.ofNat 64 (4 * idx))
    (hIdx : idx < 48)
    (hCont : (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w32 (BitVec.ofNat 32 (Pure.smallPrimesTable.getD idx 0)) :: env) k) :
    (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w32 addrVar :: rest) env k := by
  refine wpOps_load_slice_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := 4 * idx) hAddr (by rw [smallPrimesCanonAtom_bytes_length]; simp only [MemW.bytes]; omega) ?_
  rw [smallPrimes_decode32 idx hIdx]; exact hCont

private theorem wpOps_load_index
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {spAddr idxAddr : BitVec 64} {idx : Nat}
    (hAddr : (envGet env addrVar).as64 = idxAddr + BitVec.ofNat 64 (4 * idx))
    (hIdx : idx < 48)
    (hCont : (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ ptsTo idxAddr .discarded indicesCanonAtom.bytes) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w32 (BitVec.ofNat 32 (Pure.indicesTable.getD idx 0)) :: env) k) :
    (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ ptsTo idxAddr .discarded indicesCanonAtom.bytes) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w32 addrVar :: rest) env k := by
  refine wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (hPull := sepConj_comm _ _) (off := 4 * idx) hAddr
    (by rw [indicesCanonAtom_bytes_length]; simp only [MemW.bytes]; omega) ?_
  rw [indices_decode32 idx hIdx]; exact hCont

private theorem bv64_mid_addr (base : BitVec 64) {lo len : Nat} (hlo : lo + len ≤ 48) :
    base + BitVec.ofNat 64 (4 * lo) + ((BitVec.ofNat 64 len >>> 1) <<< 2) =
      base + BitVec.ofNat 64 (4 * (lo + len / 2)) := by
  have h1 : (BitVec.ofNat 64 len >>> 1) <<< 2 = BitVec.ofNat 64 (4 * (len / 2)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]; omega
  rw [h1, bv64_add_ofNat]
  exact congrArg (fun k => base + BitVec.ofNat 64 k) (by omega)

private theorem bv64_mid_next (base : BitVec 64) (mid : Nat) :
    base + BitVec.ofNat 64 (4 * mid) + 4#64 = base + BitVec.ofNat 64 (4 * (mid + 1)) := by
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  exact congrArg (fun k => base + BitVec.ofNat 64 k) (by omega)

private theorem bv64_bsearch_rem_len {len : Nat} (hlen1 : 1 ≤ len) (hlen : len ≤ 48) :
    BitVec.ofNat 64 len + ~~~(BitVec.ofNat 64 len >>> 1) =
      BitVec.ofNat 64 (len - len / 2 - 1) := by
  have hhalf : BitVec.ofNat 64 len >>> 1 = BitVec.ofNat 64 (len / 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]; omega
  rw [hhalf]
  have hnot : ∀ x : BitVec 64, ~~~x = -(x + 1#64) := by intro x; bv_omega
  rw [hnot, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_plain]
  have hlenEq : len = (len - len / 2 - 1) + (len / 2 + 1) := by omega
  have hbv : BitVec.ofNat 64 len =
      BitVec.ofNat 64 (len - len / 2 - 1) + BitVec.ofNat 64 (len / 2 + 1) := by
    conv => lhs; rw [hlenEq]
    exact (bv64_add_ofNat_plain _ _).symm
  rw [hbv]; bv_omega

private theorem bv64_bsearch_half {len : Nat} (hlen : len ≤ 48) :
    BitVec.ofNat 64 len >>> 1 = BitVec.ofNat 64 (len / 2) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight]; omega

private theorem bv32_zext64_ofNat_small {a : Nat} (ha : a ≤ 211) :
    (BitVec.ofNat 32 a).zeroExtend 64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]

private theorem bv64_shl2_small {k : Nat} (_hk : k < 48) :
    BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega

private theorem bv64_sub_ashr2_small (base : BitVec 64) {lo : Nat} (hlo : lo < 48) :
    (base + BitVec.ofNat 64 (4 * lo) - base).sshiftRight 2 = BitVec.ofNat 64 lo := by
  have hsub : base + BitVec.ofNat 64 (4 * lo) - base = BitVec.ofNat 64 (4 * lo) := by bv_omega
  rw [hsub]
  have hall : (List.range 48).all (fun k =>
      (BitVec.ofNat 64 (4 * k)).sshiftRight 2 == BitVec.ofNat 64 k) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall lo (List.mem_range.mpr hlo))

private theorem evalOvfPred_addU_58_false {n : BitVec 64} (hn : n.toNat ≤ Pure.MAX_U64_PRIME) :
    evalOvfPred .addU .w64 n 0x3a#64 = false := by
  simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat]
  exact decide_eq_false (by unfold Pure.MAX_U64_PRIME at hn; omega)

private theorem bv64_sub_mul210 (n : BitVec 64) :
    n - BitVec.ofNat 64 (n.toNat / 210) * 0xd2#64 = BitVec.ofNat 64 (n.toNat % 210) := by
  have hmul : BitVec.ofNat 64 (n.toNat / 210) * 0xd2#64 = BitVec.ofNat 64 (210 * (n.toNat / 210)) := by
    rw [show (0xd2#64 : BitVec 64) = BitVec.ofNat 64 210 from rfl, bv64_mul_ofNat_plain, Nat.mul_comm]
  rw [hmul]
  apply BitVec.eq_of_toNat_eq
  have hle : 210 * (n.toNat / 210) ≤ n.toNat := by have := Nat.div_add_mod n.toNat 210; omega
  have hlt : 210 * (n.toNat / 210) < 2 ^ 64 := Nat.lt_of_le_of_lt hle n.isLt
  have hbvLe : BitVec.ofNat 64 (210 * (n.toNat / 210)) ≤ n := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hle
  rw [BitVec.toNat_sub_of_le hbvLe, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt n.toNat (by decide)) (by decide))]
  have := Nat.div_add_mod n.toNat 210; omega

private theorem wheel_candidate_coprime (q k : Nat) (hk : k < 48) :
    Nat.gcd (210 * q + Pure.indicesTable.getD k 0) 210 = 1 := by
  have hcop := (Pure.indicesTable_coprime k hk).1
  have hmod : (210 * q + Pure.indicesTable.getD k 0) % 210 = Pure.indicesTable.getD k 0 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Pure.indicesTable_coprime k hk).2]
  have h1 : Nat.gcd 210 (210 * q + Pure.indicesTable.getD k 0) =
      Nat.gcd ((210 * q + Pure.indicesTable.getD k 0) % 210) 210 := Nat.gcd_rec _ _
  rw [Nat.gcd_comm, h1, hmod]; exact hcop

private theorem wheel_next_candidate_ok {n q k : Nat}
    (hn : 211 < n) (hk : k < 48)
    (hcLe : 210 * q + Pure.indicesTable.getD k 0 ≤ Pure.MAX_U64_PRIME)
    (hgeN : n ≤ 210 * q + Pure.indicesTable.getD k 0)
    (hNoPrev : ∀ t, n ≤ t → t < 210 * q + Pure.indicesTable.getD k 0 → ¬ Pure.IsPrime t)
    (hNotPrime : ¬ Pure.IsPrime (210 * q + Pure.indicesTable.getD k 0)) :
    let q' := if k + 1 = 48 then q + 1 else q
    let k' := if k + 1 = 48 then 0 else k + 1
    k' < 48 ∧
    210 * q + Pure.indicesTable.getD k 0 < 210 * q' + Pure.indicesTable.getD k' 0 ∧
    210 * q' + Pure.indicesTable.getD k' 0 ≤ Pure.MAX_U64_PRIME ∧
    ∀ t, n ≤ t → t < 210 * q' + Pure.indicesTable.getD k' 0 → ¬ Pure.IsPrime t := by
  dsimp only
  have hgt : 210 * q + Pure.indicesTable.getD k 0 <
      210 * (if k + 1 = 48 then q + 1 else q) +
        Pure.indicesTable.getD (if k + 1 = 48 then 0 else k + 1) 0 := by
    by_cases h47 : k + 1 = 48
    · have hk47 : k = 47 := by omega
      have hidx47 : Pure.indicesTable.getD 47 0 = 209 := rfl
      have hidx0 : Pure.indicesTable.getD 0 0 = 1 := rfl
      simp only [↓reduceIte, hk47, hidx47, hidx0]; omega
    · simp only [h47, ↓reduceIte]
      have := Pure.indicesTable_sorted k (k + 1) (by omega) (by omega); omega
  have hNoBetween : ∀ t, 210 * q + Pure.indicesTable.getD k 0 < t →
      t < 210 * (if k + 1 = 48 then q + 1 else q) +
        Pure.indicesTable.getD (if k + 1 = 48 then 0 else k + 1) 0 → ¬ Pure.IsPrime t := by
    intro t ht1 ht2 hpt
    have hcop := Pure.isPrime_coprime_210 hpt (by omega)
    rcases Pure.coprime_210_mem_indices hcop with ⟨i, hi, hiMod⟩
    have hdiv := Nat.div_add_mod t 210
    by_cases h47 : k + 1 = 48
    · have hk47 : k = 47 := by omega
      have hidx47 : Pure.indicesTable.getD 47 0 = 209 := rfl
      have hidx0 : Pure.indicesTable.getD 0 0 = 1 := rfl
      simp only [↓reduceIte, hk47, hidx47, hidx0] at ht1 ht2
      have hmod0 : t % 210 = 0 := by omega
      have := (Pure.indicesTable_coprime i hi).1
      rw [hiMod, hmod0] at this; exact absurd this (by decide)
    · simp only [h47, ↓reduceIte] at ht2
      have hqEq : t / 210 = q := by
        have hlt210 := (Pure.indicesTable_coprime (k + 1) (by omega)).2
        have hltK := (Pure.indicesTable_coprime k hk).2
        omega
      have hrEq : t % 210 = t - 210 * q := by omega
      rw [hrEq] at hiMod
      by_cases hik : i ≤ k
      · by_cases heq : i = k
        · subst heq; omega
        · have := Pure.indicesTable_sorted i k (by omega) hk; omega
      · by_cases heq : i = k + 1
        · subst heq; omega
        · have := Pure.indicesTable_sorted (k + 1) i (by omega) hi; omega
  have hNoNew : ∀ t, n ≤ t →
      t < 210 * (if k + 1 = 48 then q + 1 else q) +
        Pure.indicesTable.getD (if k + 1 = 48 then 0 else k + 1) 0 → ¬ Pure.IsPrime t := by
    intro t htn htt
    by_cases hlt : t < 210 * q + Pure.indicesTable.getD k 0
    · exact hNoPrev t htn hlt
    · by_cases heq : t = 210 * q + Pure.indicesTable.getD k 0
      · subst heq; exact hNotPrime
      · exact hNoBetween t (by omega) htt
  have hleMax : 210 * (if k + 1 = 48 then q + 1 else q) +
      Pure.indicesTable.getD (if k + 1 = 48 then 0 else k + 1) 0 ≤ Pure.MAX_U64_PRIME :=
    Classical.byContradiction fun hbad =>
      hNoNew Pure.MAX_U64_PRIME (by omega) (Nat.lt_of_not_le hbad) Pure.isPrime_max_u64
  refine ⟨by split <;> omega, hgt, hleMax, hNoNew⟩

private theorem nextPrime_wheel_blocks_ok : checkWheelBlocks nextPrime_l2 = true := by decide

/-! ## 3. Fast-Path Blocks (`0..4`, `n ≤ 211`) -/

section Blocks

variable (onExit : ProcessOutcome → Prop) (spAddr idxAddr fnAddr n : BitVec 64)
  (ab : AllocaId → BitVec 64)

private theorem wp_blk3_gen (post : List Val → SepProp) (F : SepProp)
    (hn : n.toNat ≤ 211) (lo : Nat) (hlo : lo < 48)
    (hlt : ∀ i < lo, Pure.smallPrimesTable.getD i 0 < n.toNat)
    (hge : n.toNat ≤ Pure.smallPrimesTable.getD lo 0)
    (hPost : (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
      post [.int .w64 (BitVec.ofNat 64 (Pure.smallPrimesLowerBound n.toNat))]) :
    (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
      (nextPrimeCtx onExit spAddr idxAddr fnAddr ab post).wpBlk 3
        [.int .w64 (spAddr + BitVec.ofNat 64 (4 * lo))] := by
  prog_enter
  refine wpOps_load_smallPrime (idx := lo) rfl hlo ?_
  prog_pure_n 1; prog_term; prog_term
  prog_enter; prog_term; prog_term
  have hvalLe : Pure.smallPrimesTable.getD lo 0 ≤ 211 := smallPrimes_entry_le_211 lo hlo
  have hlb : Pure.smallPrimesTable.getD lo 0 = Pure.smallPrimesLowerBound n.toNat := by
    rw [← smallPrimes_getBang_eq_getD]
    exact Pure.smallPrimes_lb_unique n.toNat hn lo hlo
      (fun i hi => by rw [smallPrimes_getBang_eq_getD]; exact hlt i hi)
      (by rw [smallPrimes_getBang_eq_getD]; exact hge)
  rw [bv32_zext64_ofNat_small hvalLe, hlb]
  exact hPost

private theorem wp_blk2_loop_gen (post : List Val → SepProp) (F : SepProp)
    (hn : n.toNat ≤ 211)
    (hPost : (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
      post [.int .w64 (BitVec.ofNat 64 (Pure.smallPrimesLowerBound n.toNat))]) :
    ∀ (len lo : Nat), 1 ≤ len → lo + len ≤ 48 →
      (∀ i < lo, Pure.smallPrimesTable.getD i 0 < n.toNat) →
      (lo + len < 48 → n.toNat ≤ Pure.smallPrimesTable.getD (lo + len) 0) →
      (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
        (nextPrimeCtx onExit spAddr idxAddr fnAddr ab post).wpBlk 2
          [.int .w64 n, .int .w64 (spAddr + BitVec.ofNat 64 (4 * lo)), .int .w64 (BitVec.ofNat 64 len)] := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo hlen1 hloLen hltLo hgeHi
    let half := len / 2
    let mid := lo + half
    have hmidLt : mid < 48 := by dsimp [mid, half]; omega
    have hvalLe : Pure.smallPrimesTable.getD mid 0 ≤ 211 := smallPrimes_entry_le_211 mid hmidLt
    have hmidAddr :
        spAddr + BitVec.ofNat 64 (4 * lo) + ((BitVec.ofNat 64 len >>> 1) <<< 2) =
          spAddr + BitVec.ofNat 64 (4 * mid) := bv64_mid_addr spAddr hloLen
    have hhalfEq : BitVec.ofNat 64 len >>> 1 = BitVec.ofNat 64 half := bv64_bsearch_half (by omega)
    have hremEq : BitVec.ofNat 64 len + ~~~(BitVec.ofNat 64 len >>> 1) =
        BitVec.ofNat 64 (len - half - 1) := bv64_bsearch_rem_len hlen1 (by omega)
    prog_enter; prog_pure_n 9
    refine wpOps_load_smallPrime (idx := mid)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hmidAddr)
      hmidLt ?_
    prog_pure_n 7; prog_term; prog_term
    rw [bv32_zext64_ofNat_small hvalLe, hmidAddr, bv64_mid_next spAddr mid, hremEq, hhalfEq]
    have hult : BitVec.ult (BitVec.ofNat 64 (Pure.smallPrimesTable.getD mid 0)) n =
        decide (Pure.smallPrimesTable.getD mid 0 < n.toNat) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Pure.smallPrimesTable.getD mid 0 < 2 ^ 64)]
    rw [hult]
    by_cases hgt : Pure.smallPrimesTable.getD mid 0 < n.toNat
    · simp only [hgt, decide_true, ↓reduceIte]
      have hltNew : ∀ i < mid + 1, Pure.smallPrimesTable.getD i 0 < n.toNat := fun i hi => by
        by_cases him : i = mid
        · subst him; exact hgt
        · exact Nat.lt_trans (Pure.smallPrimesTable_sorted i mid (by omega) hmidLt) hgt
      by_cases hrem0 : len - half - 1 = 0
      · have hneFalse : (BitVec.ofNat 64 (len - half - 1) != 0#64) = false := by simp [hrem0]
        simp only [hneFalse, Bool.false_eq_true, ↓reduceIte]
        have hlo'Lt : mid + 1 < 48 := by
          by_cases h47 : mid = 47
          · rw [h47] at hgt; have : Pure.smallPrimesTable.getD 47 0 = 211 := rfl; omega
          · omega
        have hgeFin : n.toNat ≤ Pure.smallPrimesTable.getD (mid + 1) 0 := by
          rw [show mid + 1 = lo + len by dsimp [mid, half] at *; omega]; exact hgeHi (by omega)
        exact wp_blk3_gen onExit spAddr idxAddr fnAddr n ab post F hn (mid + 1) hlo'Lt hltNew hgeFin hPost
      · have hneTrue : (BitVec.ofNat 64 (len - half - 1) != 0#64) = true := by
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            bv64_bne_ofNat_eq (by omega) (by decide)]
          exact decide_eq_true hrem0
        simp only [hneTrue, ↓reduceIte]
        exact ih (len - half - 1) (by dsimp [half]; omega) (mid + 1)
          (by omega) (by dsimp [mid, half]; omega) hltNew
          (fun h => by rw [show mid + 1 + (len - half - 1) = lo + len by dsimp [mid, half]; omega]; exact hgeHi (by dsimp [mid, half] at h; omega))
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hgeNew : lo + half < 48 → n.toNat ≤ Pure.smallPrimesTable.getD (lo + half) 0 :=
        fun _ => Nat.le_of_not_lt hgt
      by_cases hhalf0 : half = 0
      · have hneFalse : (BitVec.ofNat 64 half != 0#64) = false := by simp [hhalf0]
        simp only [hneFalse, Bool.false_eq_true, ↓reduceIte]
        have hmidEqLo : mid = lo := by dsimp [mid]; omega
        rw [hmidEqLo] at hgt
        exact wp_blk3_gen onExit spAddr idxAddr fnAddr n ab post F hn lo (by omega) hltLo (Nat.le_of_not_lt hgt) hPost
      · have hneTrue : (BitVec.ofNat 64 half != 0#64) = true := by
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            bv64_bne_ofNat_eq (by omega) (by decide)]
          exact decide_eq_true hhalf0
        simp only [hneTrue, ↓reduceIte]
        exact ih half (by dsimp [half]; omega) lo (by omega) (by dsimp [half]; omega) hltLo hgeNew

private theorem wp_entry_small_gen (post : List Val → SepProp) (F : SepProp)
    (hn : n.toNat ≤ 211)
    (hPost : (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
      post [.int .w64 (BitVec.ofNat 64 (Pure.smallPrimesLowerBound n.toNat))]) :
    (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
      (nextPrimeCtx onExit spAddr idxAddr fnAddr ab post).wpFn [.int .w64 n] := by
  prog_enter; prog_pure_n 2; prog_term; prog_term
  have hNotGt : BitVec.ult 0xd3#64 n = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [hNotGt, Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_pure_n 2; prog_term; prog_term
  have hsp0 : spAddr + BitVec.ofNat 64 (4 * 0) = spAddr := by bv_omega
  change (ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ F) ⊢
    (nextPrimeCtx onExit spAddr idxAddr fnAddr ab post).wpBlk 2 [.int .w64 n, .int .w64 spAddr, .int .w64 48#64]
  simpa only [hsp0] using
    wp_blk2_loop_gen onExit spAddr idxAddr fnAddr n ab post F hn hPost 48 0 (by omega) (by omega)
      (fun _ hi => by omega) (fun h => by omega)

/-! ## 4. Full-Range Blocks (`5..13`, `110`, & Wheel-210 Composition, `211 < n ≤ MAX_U64_PRIME`) -/

private abbrev fullMem (spAddr idxAddr : BitVec 64) : SepProp :=
  ptsTo spAddr .discarded smallPrimesCanonAtom.bytes ∗ ptsTo idxAddr .discarded indicesCanonAtom.bytes

private abbrev fctx := nextPrimeCtx onExit spAddr idxAddr fnAddr ab (nextPrimeFullPost n)

private theorem wp_blk4_full {c : Nat} (hc64 : c < 2 ^ 64) (hNext : Pure.IsNextPrime n.toNat c) :
    fullMem spAddr idxAddr ⊢
      (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 4 [.int .w64 (BitVec.ofNat 64 c)] := by
  prog_enter; prog_term; prog_term
  dsimp only [nextPrimeFullPost]
  refine Entails.trans (affine_elim _) (pure_intro ?_)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
  exact hNext

private theorem wp_blk10_smallDiv {c q k : Nat}
    (hc2 : 2 ≤ c) (hc64 : c < 2 ^ 64) (hcop : Nat.gcd c 210 = 1)
    (hPrime : Pure.IsPrime c → fullMem spAddr idxAddr ⊢
      (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 4 [.int .w64 (BitVec.ofNat 64 c)])
    (hComp : ¬ Pure.IsPrime c → fullMem spAddr idxAddr ⊢
      (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 110
        [.int .w64 (BitVec.ofNat 64 q), .int .w64 idxAddr, .int .w64 (BitVec.ofNat 64 k),
         .int .w64 spAddr, .int .w64 0xd2#64]) :
    ∀ rem, rem ≤ 42 → rem > 0 →
      let j := 47 - rem
      (∀ t, 2 ≤ t → t < Pure.smallPrimesTable.getD j 0 → c % t ≠ 0) →
      fullMem spAddr idxAddr ⊢
        (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 10
          [.int .w64 (BitVec.ofNat 64 c), .int .w64 (BitVec.ofNat 64 q), .int .w64 idxAddr,
           .int .w64 (BitVec.ofNat 64 k), .int .w64 spAddr, .int .w64 (BitVec.ofNat 64 (4 * j)),
           .int .w64 0xd2#64] := by
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem ih =>
    intro hrem _
    dsimp only
    intro hnoDiv
    let j := 47 - (rem + 1)
    have hj1 : 5 ≤ j := by dsimp [j]; omega
    have hj2 : j < 47 := by dsimp [j]; omega
    have hd11 : 11 ≤ Pure.smallPrimesTable.getD j 0 := smallPrimes_entry_ge_11 hj1 (by omega)
    have hdLe : Pure.smallPrimesTable.getD j 0 ≤ 211 := smallPrimes_entry_le_211 j (by omega)
    prog_enter; prog_pure_n 1
    refine wpOps_load_smallPrime (idx := j) rfl (by omega) ?_
    prog_pure_n 3; prog_term; prog_term
    rw [bv32_zext64_ofNat_small hdLe, evalBinOp_udiv_ofNat hc64 (by omega) (by omega),
      bv64_ult_ofNat_eq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc64) (by omega)]
    by_cases hq : c / Pure.smallPrimesTable.getD j 0 < Pure.smallPrimesTable.getD j 0
    · simp only [hq, decide_true, ↓reduceIte]
      exact hPrime (wheel_prime_of_q_lt_d (dk := Pure.smallPrimesTable.getD j 0) hc2 (by omega) hnoDiv hq)
    · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_pure_n 2; prog_term; prog_term
      have hmulLt : c / Pure.smallPrimesTable.getD j 0 * Pure.smallPrimesTable.getD j 0 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hc64
      rw [bv64_mul_ofNat_plain, bv64_beq_ofNat_eq hc64 hmulLt]
      by_cases hdvd : c = c / Pure.smallPrimesTable.getD j 0 * Pure.smallPrimesTable.getD j 0
      · rw [decide_eq_true hdvd]; simp only [↓reduceIte]
        exact hComp (wheel_comp_of_dvd (by omega) (Nat.le_of_not_lt hq) hdvd.symm)
      · rw [decide_eq_false hdvd]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotDvd : c % Pure.smallPrimesTable.getD j 0 ≠ 0 := wheel_not_dvd_of_mul_ne (Ne.symm hdvd)
        have hnoDivNext : ∀ t, 2 ≤ t → t < Pure.smallPrimesTable.getD (j + 1) 0 → c % t ≠ 0 :=
          noDiv_advance_smallPrime hj1 hj2 hnoDiv hnotDvd
        prog_enter; prog_pure_n 4; prog_term; prog_term
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
          show (0xbc#64 : BitVec 64) = BitVec.ofNat 64 188 from rfl,
          bv64_add_ofNat_plain (4 * j) 4, show 4 * j + 4 = 4 * (j + 1) by omega,
          bv64_bne_ofNat_eq (by omega) (by decide)]
        by_cases h47 : j + 1 = 47
        · have hneFalse : decide (4 * (j + 1) ≠ 188) = false := decide_eq_false (by omega)
          rw [hneFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_enter; prog_pure_n 1; prog_term; prog_term
          have h211 : Pure.smallPrimesTable.getD 47 0 = 211 := rfl
          rw [h47, h211] at hnoDivNext
          exact wp_wheel_loop (fctx onExit spAddr idxAddr fnAddr n ab)
            (BitVec.ofNat 64 q) idxAddr (BitVec.ofNat 64 k) spAddr 0xd2#64 (fullMem spAddr idxAddr)
            nextPrime_wheel_blocks_ok hc2 hc64 hcop hPrime hComp 211 (by omega) (by decide)
            (by decide) hnoDivNext
        · have hneTrue : decide (4 * (j + 1) ≠ 188) = true := decide_eq_true (by omega)
          rw [hneTrue]; simp only [↓reduceIte]
          have hremPos : rem > 0 := by dsimp [j] at h47; omega
          have hjeq : 47 - rem = j + 1 := by dsimp [j]; omega
          have hnext := ih (by omega) hremPos (by rw [hjeq]; exact hnoDivNext)
          simpa only [hjeq] using hnext

private theorem wp_blk9_outer (hn : 211 < n.toNat) :
    ∀ (fuel q k : Nat),
      k < 48 →
      n.toNat ≤ 210 * q + Pure.indicesTable.getD k 0 →
      210 * q + Pure.indicesTable.getD k 0 ≤ Pure.MAX_U64_PRIME →
      Pure.MAX_U64_PRIME - (210 * q + Pure.indicesTable.getD k 0) ≤ fuel →
      (∀ t, n.toNat ≤ t → t < 210 * q + Pure.indicesTable.getD k 0 → ¬ Pure.IsPrime t) →
      fullMem spAddr idxAddr ⊢
        (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 9
          [.int .w64 (BitVec.ofNat 64 q), .int .w64 idxAddr, .int .w64 (BitVec.ofNat 64 k),
           .int .w64 spAddr, .int .w64 (BitVec.ofNat 64 (210 * q)),
           .int .w64 (idxAddr + BitVec.ofNat 64 (4 * k)), .int .w64 0xd2#64] := by
  intro fuel
  induction fuel with
  | zero =>
    intro q k hk hgeN hleMax hfuel hNoPrev
    let c := 210 * q + Pure.indicesTable.getD k 0
    have hcEqMax : c = Pure.MAX_U64_PRIME := by dsimp [c]; omega
    have hc64 : c < 2 ^ 64 := by unfold Pure.MAX_U64_PRIME at hcEqMax; omega
    have hcop : Nat.gcd c 210 = 1 := wheel_candidate_coprime q k hk
    have hidxLt : Pure.indicesTable.getD k 0 ≤ 211 := by
      have := (Pure.indicesTable_coprime k hk).2; omega
    prog_enter
    refine wpOps_load_index (idx := k) rfl hk ?_
    prog_pure_n 3; prog_term; prog_term
    rw [bv32_zext64_ofNat_small hidxLt, bv64_add_ofNat_plain]
    have hPrime : Pure.IsPrime c → fullMem spAddr idxAddr ⊢
        (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 4 [.int .w64 (BitVec.ofNat 64 c)] :=
      fun hp => wp_blk4_full onExit spAddr idxAddr fnAddr n ab hc64 (Or.inr ⟨by omega, hgeN, hp, hNoPrev⟩)
    have hComp : ¬ Pure.IsPrime c → fullMem spAddr idxAddr ⊢
        (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 110
          [.int .w64 (BitVec.ofNat 64 q), .int .w64 idxAddr, .int .w64 (BitVec.ofNat 64 k),
           .int .w64 spAddr, .int .w64 0xd2#64] :=
      fun hnp => False.elim (hnp (hcEqMax ▸ Pure.isPrime_max_u64))
    exact wp_blk10_smallDiv onExit spAddr idxAddr fnAddr n ab (by omega) hc64 hcop hPrime hComp
      42 (Nat.le_refl 42) (by omega) (coprime_210_noDiv_lt_11 hcop)
  | succ fuel ih =>
    intro q k hk hgeN hleMax hfuel hNoPrev
    let c := 210 * q + Pure.indicesTable.getD k 0
    have hc64 : c < 2 ^ 64 := by unfold Pure.MAX_U64_PRIME at hleMax; omega
    have hcop : Nat.gcd c 210 = 1 := wheel_candidate_coprime q k hk
    have hidxLt : Pure.indicesTable.getD k 0 ≤ 211 := by
      have := (Pure.indicesTable_coprime k hk).2; omega
    prog_enter
    refine wpOps_load_index (idx := k) rfl hk ?_
    prog_pure_n 3; prog_term; prog_term
    rw [bv32_zext64_ofNat_small hidxLt, bv64_add_ofNat_plain]
    have hPrime : Pure.IsPrime c → fullMem spAddr idxAddr ⊢
        (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 4 [.int .w64 (BitVec.ofNat 64 c)] :=
      fun hp => wp_blk4_full onExit spAddr idxAddr fnAddr n ab hc64 (Or.inr ⟨by omega, hgeN, hp, hNoPrev⟩)
    have hComp : ¬ Pure.IsPrime c → fullMem spAddr idxAddr ⊢
        (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 110
          [.int .w64 (BitVec.ofNat 64 q), .int .w64 idxAddr, .int .w64 (BitVec.ofNat 64 k),
           .int .w64 spAddr, .int .w64 0xd2#64] := by
      intro hnp
      obtain ⟨hk', hcGt, hc'Le, hNoNew⟩ := wheel_next_candidate_ok hn hk hleMax hgeN hNoPrev hnp
      prog_enter; prog_pure_n 16; prog_term; prog_term
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        show (0x30#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
        show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        show (0xd2#64 : BitVec 64) = BitVec.ofNat 64 210 from rfl,
        bv64_add_ofNat_plain k 1, bv64_add_ofNat_plain q 1,
        bv64_beq_ofNat_eq (by omega) (by decide), bv64_bne_ofNat_eq (by omega) (by decide)]
      by_cases h48 : k + 1 = 48
      · simp only [h48, decide_true, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte] at hk' hcGt hc'Le hNoNew ⊢
        rw [bv64_mul_ofNat_plain, Nat.mul_comm (q + 1) 210, bv64_shl2_small (by omega)]
        exact ih (q + 1) 0 hk' (by omega) hc'Le (by omega) hNoNew
      · simp only [h48, decide_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_false_eq_true,
          decide_true] at hk' hcGt hc'Le hNoNew ⊢
        rw [bv64_mul_ofNat_plain, Nat.mul_comm q 210, bv64_shl2_small hk']
        exact ih q (k + 1) hk' (by omega) hc'Le (by omega) hNoNew
    exact wp_blk10_smallDiv onExit spAddr idxAddr fnAddr n ab (by omega) hc64 hcop hPrime hComp
      42 (Nat.le_refl 42) (by omega) (coprime_210_noDiv_lt_11 hcop)

private theorem wp_blk8_start (hn : 211 < n.toNat) (hnMax : n.toNat ≤ Pure.MAX_U64_PRIME)
    (lo : Nat) (hlo : lo < 48)
    (hlt : ∀ i < lo, Pure.indicesTable.getD i 0 < n.toNat % 210)
    (hge : n.toNat % 210 ≤ Pure.indicesTable.getD lo 0) :
    fullMem spAddr idxAddr ⊢
      (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 8
        [.int .w64 (BitVec.ofNat 64 (n.toNat / 210)), .int .w64 idxAddr,
         .int .w64 (BitVec.ofNat 64 (210 * (n.toNat / 210))),
         .int .w64 (idxAddr + BitVec.ofNat 64 (4 * lo))] := by
  let q := n.toNat / 210
  have hdiv := Nat.div_add_mod n.toNat 210
  have hgeN : n.toNat ≤ 210 * q + Pure.indicesTable.getD lo 0 := by dsimp [q]; omega
  have hNoPrev : ∀ t, n.toNat ≤ t → t < 210 * q + Pure.indicesTable.getD lo 0 → ¬ Pure.IsPrime t := by
    intro t htn htt hpt
    have hcop := Pure.isPrime_coprime_210 hpt (by omega)
    rcases Pure.coprime_210_mem_indices hcop with ⟨i, hi, hiMod⟩
    have htDiv := Nat.div_add_mod t 210
    have hloLt210 := (Pure.indicesTable_coprime lo hlo).2
    have hqEq : t / 210 = q := by dsimp [q] at *; omega
    have hrLt : t % 210 < Pure.indicesTable.getD lo 0 := by dsimp [q] at *; omega
    have hrGe : n.toNat % 210 ≤ t % 210 := by dsimp [q] at *; omega
    rw [← hiMod] at hrLt hrGe
    by_cases hilo : i < lo
    · have := hlt i hilo; omega
    · by_cases heq : i = lo
      · subst heq; omega
      · have := Pure.indicesTable_sorted lo i (by omega) hi; omega
  have hleMax : 210 * q + Pure.indicesTable.getD lo 0 ≤ Pure.MAX_U64_PRIME :=
    Classical.byContradiction fun hbad =>
      hNoPrev Pure.MAX_U64_PRIME hnMax (Nat.lt_of_not_le hbad) Pure.isPrime_max_u64
  prog_enter; prog_pure_n 5; prog_term; prog_term
  rw [bv64_sub_ashr2_small idxAddr hlo]
  change fullMem spAddr idxAddr ⊢
    (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 9
      [.int .w64 (BitVec.ofNat 64 q), .int .w64 idxAddr, .int .w64 (BitVec.ofNat 64 lo),
       .int .w64 spAddr, .int .w64 (BitVec.ofNat 64 (210 * q)),
       .int .w64 (idxAddr + BitVec.ofNat 64 (4 * lo)), .int .w64 0xd2#64]
  exact wp_blk9_outer onExit spAddr idxAddr fnAddr n ab hn
    (Pure.MAX_U64_PRIME - (210 * q + Pure.indicesTable.getD lo 0)) q lo hlo
    hgeN hleMax (Nat.le_refl _) hNoPrev

private theorem wp_blk7_indices (hn : 211 < n.toNat) (hnMax : n.toNat ≤ Pure.MAX_U64_PRIME) :
    ∀ (len lo : Nat), 1 ≤ len → lo + len ≤ 48 →
      (∀ i < lo, Pure.indicesTable.getD i 0 < n.toNat % 210) →
      (lo + len < 48 → n.toNat % 210 ≤ Pure.indicesTable.getD (lo + len) 0) →
      fullMem spAddr idxAddr ⊢
        (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 7
          [.int .w64 (BitVec.ofNat 64 (n.toNat / 210)), .int .w64 idxAddr,
           .int .w64 (BitVec.ofNat 64 (n.toNat % 210)), .int .w64 (BitVec.ofNat 64 len),
           .int .w64 (BitVec.ofNat 64 (210 * (n.toNat / 210))),
           .int .w64 (idxAddr + BitVec.ofNat 64 (4 * lo))] := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo hlen1 hloLen hltLo hgeHi
    let half := len / 2
    let mid := lo + half
    have hmidLt : mid < 48 := by dsimp [mid, half]; omega
    have hvalLe : Pure.indicesTable.getD mid 0 ≤ 211 := by
      have := (Pure.indicesTable_coprime mid hmidLt).2; omega
    have hmidAddr :
        idxAddr + BitVec.ofNat 64 (4 * lo) + ((BitVec.ofNat 64 len >>> 1) <<< 2) =
          idxAddr + BitVec.ofNat 64 (4 * mid) := bv64_mid_addr idxAddr hloLen
    have hhalfEq : BitVec.ofNat 64 len >>> 1 = BitVec.ofNat 64 half := bv64_bsearch_half (by omega)
    have hremEq : BitVec.ofNat 64 len + ~~~(BitVec.ofNat 64 len >>> 1) =
        BitVec.ofNat 64 (len - half - 1) := bv64_bsearch_rem_len hlen1 (by omega)
    have hremLt : n.toNat % 210 < 210 := Nat.mod_lt n.toNat (by decide)
    prog_enter; prog_pure_n 9
    refine wpOps_load_index (idx := mid)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hmidAddr)
      hmidLt ?_
    prog_pure_n 7; prog_term; prog_term
    rw [bv32_zext64_ofNat_small hvalLe, hmidAddr, bv64_mid_next idxAddr mid, hremEq, hhalfEq,
      bv64_ult_ofNat_eq (by omega) (by omega)]
    by_cases hgt : Pure.indicesTable.getD mid 0 < n.toNat % 210
    · simp only [hgt, decide_true, ↓reduceIte]
      have hltNew : ∀ i < mid + 1, Pure.indicesTable.getD i 0 < n.toNat % 210 := fun i hi => by
        by_cases him : i = mid
        · subst him; exact hgt
        · exact Nat.lt_trans (Pure.indicesTable_sorted i mid (by omega) hmidLt) hgt
      by_cases hrem0 : len - half - 1 = 0
      · have hneFalse : (BitVec.ofNat 64 (len - half - 1) != 0#64) = false := by simp [hrem0]
        simp only [hneFalse, Bool.false_eq_true, ↓reduceIte]
        have hlo'Lt : mid + 1 < 48 := by
          by_cases h47 : mid = 47
          · rw [h47] at hgt; have : Pure.indicesTable.getD 47 0 = 209 := rfl; omega
          · omega
        have hgeFin : n.toNat % 210 ≤ Pure.indicesTable.getD (mid + 1) 0 := by
          rw [show mid + 1 = lo + len by dsimp [mid, half] at *; omega]; exact hgeHi (by omega)
        exact wp_blk8_start onExit spAddr idxAddr fnAddr n ab hn hnMax (mid + 1) hlo'Lt hltNew hgeFin
      · have hneTrue : (BitVec.ofNat 64 (len - half - 1) != 0#64) = true := by
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            bv64_bne_ofNat_eq (by omega) (by decide)]
          exact decide_eq_true hrem0
        simp only [hneTrue, ↓reduceIte]
        exact ih (len - half - 1) (by dsimp [half]; omega) (mid + 1)
          (by omega) (by dsimp [mid, half]; omega) hltNew
          (fun h => by rw [show mid + 1 + (len - half - 1) = lo + len by dsimp [mid, half]; omega]; exact hgeHi (by dsimp [mid, half] at h; omega))
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hgeNew : lo + half < 48 → n.toNat % 210 ≤ Pure.indicesTable.getD (lo + half) 0 :=
        fun _ => Nat.le_of_not_lt hgt
      by_cases hhalf0 : half = 0
      · have hneFalse : (BitVec.ofNat 64 half != 0#64) = false := by simp [hhalf0]
        simp only [hneFalse, Bool.false_eq_true, ↓reduceIte]
        have hmidEqLo : mid = lo := by dsimp [mid]; omega
        rw [hmidEqLo] at hgt
        exact wp_blk8_start onExit spAddr idxAddr fnAddr n ab hn hnMax lo (by omega) hltLo (Nat.le_of_not_lt hgt)
      · have hneTrue : (BitVec.ofNat 64 half != 0#64) = true := by
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            bv64_bne_ofNat_eq (by omega) (by decide)]
          exact decide_eq_true hhalf0
        simp only [hneTrue, ↓reduceIte]
        exact ih half (by dsimp [half]; omega) lo (by omega) (by dsimp [half]; omega) hltLo hgeNew

private theorem wp_entry_full (hnMax : n.toNat ≤ Pure.MAX_U64_PRIME) :
    fullMem spAddr idxAddr ⊢
      (fctx onExit spAddr idxAddr fnAddr n ab).wpFn [.int .w64 n] := by
  by_cases hSmall : n.toNat ≤ 211
  · refine wp_entry_small_gen onExit spAddr idxAddr fnAddr n ab (nextPrimeFullPost n)
      (ptsTo idxAddr .discarded indicesCanonAtom.bytes) hSmall ?_
    dsimp only [nextPrimeFullPost]
    exact Entails.trans (affine_elim _) (pure_intro (nextPrimeSmall_isNextPrime hSmall rfl))
  · prog_enter; prog_pure_n 2; prog_term; prog_term
    have hGt : BitVec.ult 0xd3#64 n = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    simp only [hGt, ↓reduceIte]
    prog_enter; prog_pure_n 2; prog_term; prog_term
    rw [evalOvfPred_addU_58_false hnMax]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 15; prog_term; prog_term
    rw [evalBinOp_mulhU_div210 n, bv64_sub_mul210 n,
      show (0xd2#64 : BitVec 64) = BitVec.ofNat 64 210 from rfl,
      bv64_mul_ofNat_plain, Nat.mul_comm (n.toNat / 210) 210]
    have hidx0 : idxAddr + BitVec.ofNat 64 (4 * 0) = idxAddr := by bv_omega
    change fullMem spAddr idxAddr ⊢
      (fctx onExit spAddr idxAddr fnAddr n ab).wpBlk 7
        [.int .w64 (BitVec.ofNat 64 (n.toNat / 210)), .int .w64 idxAddr,
         .int .w64 (BitVec.ofNat 64 (n.toNat % 210)), .int .w64 (BitVec.ofNat 64 48),
         .int .w64 (BitVec.ofNat 64 (210 * (n.toNat / 210))), .int .w64 idxAddr]
    simpa only [hidx0] using
      wp_blk7_indices onExit spAddr idxAddr fnAddr n ab (by omega) hnMax 48 0
        (by omega) (by omega) (fun _ hi => by omega) (fun h => by omega)

end Blocks

/-! ## 5. Public `FnSpecAt` & `AbiCallOk` Exports -/

private theorem nextPrime_cc_eq : nextPrime_cc = aapcs64CallConv 1 1 0 0 false := rfl
private theorem nextPrime_stack_eq :
    nextPrime_hints.frameSize + nextPrime_hints.maxCalleeStack = 16 := rfl
private theorem nextPrime_lookup0 :
    nextPrime_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := rfl

private theorem nextPrime_syms_ok (pl' : LinkPlacement) (spAddr idxAddr fnAddr : BitVec 64)
    (hSp : spAddr = pl'.atomAddr canonSmallPrimesId)
    (hIdx : idxAddr = pl'.atomAddr canonIndicesId) :
    ∀ desc ∈ nextPrime_hints.syms,
      (nextPrimeExt spAddr idxAddr fnAddr).symAddr desc.sym =
        pl'.resolveTarget desc.target desc.addend := by
  intro desc hMem
  simp only [nextPrime_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · simp [LinkPlacement.resolveTarget, hSp]
  · simp [LinkPlacement.resolveTarget, hIdx]

private theorem matchGprList_1_ctx_elim {ctx Q : SepProp}
    {f : List (BitVec 64) → SepProp} {args : List Val}
    (h : ∀ x0 : BitVec 64, args = [.int .w64 x0] → (ctx ∗ f [x0]) ⊢ Q) :
    (ctx ∗ Bridges.matchGprList 1 args f) ⊢ Q := by
  have hFalse : (ctx ∗ (⌜False⌝ : SepProp)) ⊢ Q :=
    Entails.trans (sepConj_mono (affine_elim _) (Entails.refl _))
      (by rw [emp_sepConj]; exact pure_elim False.elim)
  rcases args with _ | ⟨a0, r0⟩
  · exact hFalse
  · rcases a0 with ⟨w0, x0⟩ | _ | _
    · cases w0 <;> try exact hFalse
      rcases r0 with _ | ⟨_, _⟩
      · exact h x0 rfl
      · exact hFalse
    · exact hFalse
    · exact hFalse

private theorem nextPrime_roSlice_192 {atom : ObjDataAtom} {pl' : LinkPlacement}
    (hRel : atom.relocs = []) (hLen : atom.bytes.length = 192) (hSize : atom.size = 192) :
    RODataAtomLoaded atom pl' ⊢ ptsTo (pl'.atomAddr atom.id) .discarded atom.bytes := by
  have hSlice := RODataAtomLoaded.to_ptsTo_slice (atom := atom) (pl := pl')
    (off := 0) (len := 192) hRel (by omega) (by omega)
  have hTake : (atom.bytes.drop 0).take 192 = atom.bytes := by rw [List.drop_zero, ← hLen, List.take_length]
  have hAddr0 : pl'.atomAddr atom.id + BitVec.ofNat 64 0 = pl'.atomAddr atom.id := by bv_omega
  rwa [hTake, hAddr0] at hSlice

private theorem nextPrime_fnSpecAt_core
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (smallPrimesId indicesId overflowStrId : AtomId)
    (throwOverflowSym : String) (spec : CallSpec)
    (hSig : spec.sig = CallSig.c 1 1 16 .sysv)
    (hMatchCode : isNextPrimeAtom codeAtom smallPrimesId indicesId overflowStrId throwOverflowSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hBody : ∀ (ab : AllocaId → BitVec 64) (x0 : BitVec 64),
      (ctx ∗ spec.pre [AbiVal.gpr x0]) ⊢
        wpFnTerm (progArch arm64V4Arch .erased nextPrimeProg
            (nextPrimeExt (pl.atomAddr smallPrimesId) (pl.atomAddr indicesId) (pl.atomAddr codeAtom.id))
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
          (nextPrimeExt (pl.atomAddr smallPrimesId) (pl.atomAddr indicesId) (pl.atomAddr codeAtom.id))
          { tlsBase := 0#64 } nextPrime_l2 ab
          (fun rets => Bridges.matchGprList 1 rets fun rs => spec.post [AbiVal.gpr x0] (rs.map AbiVal.gpr))
          (fun rets => Bridges.matchGprList 1 rets fun rs => spec.post [AbiVal.gpr x0] (rs.map AbiVal.gpr))
          (fun o _ => onExit o) [.int .w64 x0]) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr codeAtom.id) spec := by
  let idMap := hashIdMap codeAtom.id smallPrimesId indicesId overflowStrId
  let symMap := hashSymMap throwOverflowSym
  let pl' := pullPlacement0 pl idMap symMap
  have hAtomAddr : pl'.atomAddr nextPrimeCanonAtom.id = pl.atomAddr codeAtom.id := by
    change pl.atomAddr (idMap canonNextPrimeId) = pl.atomAddr codeAtom.id
    simp [idMap, hashIdMap]
  have hSpAddr : pl'.atomAddr canonSmallPrimesId = pl.atomAddr smallPrimesId := by
    change pl.atomAddr (idMap canonSmallPrimesId) = pl.atomAddr smallPrimesId
    simp [idMap, hashIdMap, canonNextPrimeId, canonSmallPrimesId]
  have hIdxAddr : pl'.atomAddr canonIndicesId = pl.atomAddr indicesId := by
    change pl.atomAddr (idMap canonIndicesId) = pl.atomAddr indicesId
    simp [idMap, hashIdMap, canonNextPrimeId, canonSmallPrimesId, canonIndicesId]
  have hCode' : ctx ⊢ CodeAtomLoaded nextPrimeCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_nextPrime_match hMatchCode)
  have hVen' : ctx ⊢ AtomVeneersLoaded nextPrimeCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_nextPrime_match hMatchCode)
  let spAddr := pl.atomAddr smallPrimesId
  let idxAddr := pl.atomAddr indicesId
  let fnAddr := pl.atomAddr codeAtom.id
  let ext := nextPrimeExt spAddr idxAddr fnAddr
  have hEntryAddr : ext.symAddr 2 = pl.atomAddr codeAtom.id := rfl
  rw [← hEntryAddr]
  refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 1) (nRets := 1)
    (sn := 16) (stackNeed := 16) hSig (Nat.le_refl 16) ?_
  refine abiCallOk_of_singleMidFn_noTpidr_ctx (ext := ext) (stackOf := fun _ => 16)
    (sym := 2) (ccId := 0) (cc := aapcs64CallConv 1 1 0 0 false)
    (sig := CallSig.c 1 1 16 .sysv) (fn := nextPrime_l2)
    (hExt := fun _ _ _ _ _ hCalls => False.elim hCalls)
    (hLookup := nextPrime_lookup0)
    (hSig := ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 16 .sysv (by omega) (by omega))
    (hLower := fun envCtx hSym _ _ _ => by
      have hL := nextPrime_lowerSound onExit pl' ctx envCtx hCode' hVen' (by
        intro desc hMem; rw [hSym]
        exact nextPrime_syms_ok pl' spAddr idxAddr fnAddr hSpAddr.symm hIdxAddr.symm desc hMem)
      rw [hAtomAddr, ← hEntryAddr, nextPrime_cc_eq, nextPrime_stack_eq] at hL
      exact hL) ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec]
  refine matchGprList_1_ctx_elim fun x0 hArgs => ?_
  subst hArgs
  prog_inline
  intro ab _
  refine Entails.trans (hBody ab x0) ?_
  dsimp only [nextPrimeProg]
  refine wpFnTerm_mono (A := progArch arm64V4Arch .erased
    (MidProg.empty.add 2 { fn := nextPrime_l2, cc := 0 }) ext { tlsBase := 0#64 }
    (fun o _ => onExit o)) _ _ _ _ _ ?_ ?_ (fun _ _ h => h) _
  all_goals
    intro rets
    dsimp only [Bridges.matchGprList, List.map]
    exact Entails.refl _

public section

/-- Placement-generic `FnSpecAt` theorem for the `n ≤ 211` fast path of LLVM 22 `libc++`
    `std::__1::__next_prime(unsigned long)`, verified on ProofLib V5 Tier 0 (`MidProg`). -/
theorem libcxx_next_prime_small_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (smallPrimesAtom : ObjDataAtom)
    (indicesId overflowStrId : AtomId)
    (n : BitVec 64)
    (throwOverflowSym : String := stdThrowOverflowErrorSym)
    (hMatchCode : isNextPrimeAtom codeAtom smallPrimesAtom.id indicesId overflowStrId throwOverflowSym = true)
    (hMatchSp : isSmallPrimesAtom smallPrimesAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hSp : ctx ⊢ RODataAtomLoaded smallPrimesAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr codeAtom.id) (nextPrimeSmallCallSpec n) := by
  let idMap := hashIdMap codeAtom.id smallPrimesAtom.id indicesId overflowStrId
  let pl' := pullPlacement0 pl idMap (hashSymMap throwOverflowSym)
  have hSpAddr : pl'.atomAddr canonSmallPrimesId = pl.atomAddr smallPrimesAtom.id := by
    change pl.atomAddr (idMap canonSmallPrimesId) = pl.atomAddr smallPrimesAtom.id
    simp [idMap, hashIdMap, canonNextPrimeId, canonSmallPrimesId]
  have hSpPts : ctx ⊢ ptsTo (pl.atomAddr smallPrimesAtom.id) .discarded smallPrimesCanonAtom.bytes := by
    have hSp' : ctx ⊢ RODataAtomLoaded smallPrimesCanonAtom pl' :=
      Entails.trans hSp (roDataAtomLoaded_of_smallPrimes_match
        (by simp [idMap, hashIdMap, canonNextPrimeId, canonSmallPrimesId]) hMatchSp)
    have hSl := nextPrime_roSlice_192 rfl smallPrimesCanonAtom_bytes_length rfl (pl' := pl')
    rw [show pl'.atomAddr smallPrimesCanonAtom.id = pl.atomAddr smallPrimesAtom.id from hSpAddr] at hSl
    exact Entails.trans hSp' hSl
  refine nextPrime_fnSpecAt_core onExit pl ctx codeAtom smallPrimesAtom.id indicesId overflowStrId
    throwOverflowSym (nextPrimeSmallCallSpec n) rfl hMatchCode hCode hVen fun ab x0 => ?_
  dsimp only [nextPrimeSmallCallSpec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  ipm enter as [hCtx, [pure hn, pure hx0]]
  subst x0
  ipm have hSpMem borrowing hCtx by hSpPts
  ipm exit
  refine Entails.trans (sepConj_mono (pers_elim _) (affine_elim _)) ?_
  refine Entails.trans (wp_entry_small_gen onExit (pl.atomAddr smallPrimesAtom.id)
    (pl.atomAddr indicesId) (pl.atomAddr codeAtom.id) n ab (nextPrimeSmallPost n) emp hn
    (Entails.trans (affine_elim _) (pure_intro rfl))) ?_
  dsimp only [nextPrimeCtx, MidBlockCtx.wpFn]
  refine wpFnTerm_mono (A := progArch arm64V4Arch .erased nextPrimeProg
    (nextPrimeExt (pl.atomAddr smallPrimesAtom.id) (pl.atomAddr indicesId) (pl.atomAddr codeAtom.id))
    { tlsBase := 0#64 } (fun o _ => onExit o)) _ _ _ _ _ ?_ ?_ (fun _ _ h => h) _
  all_goals
    intro rets
    rcases rets with _ | ⟨r0, rest⟩
    · exact pure_elim False.elim
    · rcases r0 with ⟨w, r⟩ | _ | _
      · cases w <;> try exact pure_elim False.elim
        rcases rest with _ | ⟨_, _⟩
        · dsimp only [nextPrimeSmallPost, Bridges.matchGprList, List.map, CallSpec.listGetD]
          exact Entails.refl _
        · exact pure_elim False.elim
      · exact pure_elim False.elim
      · exact pure_elim False.elim

/-- Placement-generic `AbiCallOk` theorem for the `n ≤ 211` fast path of LLVM 22 `libc++`
    `std::__1::__next_prime(unsigned long)`. -/
theorem libcxx_next_prime_small_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (smallPrimesAtom : ObjDataAtom)
    (indicesId overflowStrId : AtomId)
    (n : BitVec 64)
    (throwOverflowSym : String := stdThrowOverflowErrorSym)
    (hMatchCode : isNextPrimeAtom codeAtom smallPrimesAtom.id indicesId overflowStrId throwOverflowSym = true)
    (hMatchSp : isSmallPrimesAtom smallPrimesAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hSp : ctx ⊢ RODataAtomLoaded smallPrimesAtom pl) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id) ctx (nextPrimeSmallSpec n) .sysv :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl 16)
    (fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (libcxx_next_prime_small_fnSpecAt onExit pl ctx codeAtom smallPrimesAtom indicesId overflowStrId
      n throwOverflowSym hMatchCode hMatchSp hCode hVen hSp)

/-- Placement-generic `FnSpecAt` theorem for full-range (`n ≤ 2^64 - 59`) LLVM 22 `libc++`
    `std::__1::__next_prime(unsigned long)`, verified on ProofLib V5 Tier 0 (`MidProg`). -/
theorem libcxx_next_prime_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (smallPrimesAtom indicesAtom : ObjDataAtom)
    (overflowStrId : AtomId)
    (n : BitVec 64)
    (throwOverflowSym : String := stdThrowOverflowErrorSym)
    (hMatchCode : isNextPrimeAtom codeAtom smallPrimesAtom.id indicesAtom.id overflowStrId throwOverflowSym = true)
    (hMatchSp : isSmallPrimesAtom smallPrimesAtom = true)
    (hMatchIdx : isIndicesAtom indicesAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hSp : ctx ⊢ RODataAtomLoaded smallPrimesAtom pl)
    (hIdx : ctx ⊢ RODataAtomLoaded indicesAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr codeAtom.id) (nextPrimeCallSpec n) := by
  let idMap := hashIdMap codeAtom.id smallPrimesAtom.id indicesAtom.id overflowStrId
  let pl' := pullPlacement0 pl idMap (hashSymMap throwOverflowSym)
  have hSpAddr : pl'.atomAddr canonSmallPrimesId = pl.atomAddr smallPrimesAtom.id := by
    change pl.atomAddr (idMap canonSmallPrimesId) = pl.atomAddr smallPrimesAtom.id
    simp [idMap, hashIdMap, canonNextPrimeId, canonSmallPrimesId]
  have hIdxAddr : pl'.atomAddr canonIndicesId = pl.atomAddr indicesAtom.id := by
    change pl.atomAddr (idMap canonIndicesId) = pl.atomAddr indicesAtom.id
    simp [idMap, hashIdMap, canonNextPrimeId, canonSmallPrimesId, canonIndicesId]
  have hSpPts : ctx ⊢ ptsTo (pl.atomAddr smallPrimesAtom.id) .discarded smallPrimesCanonAtom.bytes := by
    have hSp' : ctx ⊢ RODataAtomLoaded smallPrimesCanonAtom pl' :=
      Entails.trans hSp (roDataAtomLoaded_of_smallPrimes_match
        (by simp [idMap, hashIdMap, canonNextPrimeId, canonSmallPrimesId]) hMatchSp)
    have hSl := nextPrime_roSlice_192 rfl smallPrimesCanonAtom_bytes_length rfl (pl' := pl')
    rw [show pl'.atomAddr smallPrimesCanonAtom.id = pl.atomAddr smallPrimesAtom.id from hSpAddr] at hSl
    exact Entails.trans hSp' hSl
  have hIdxPts : ctx ⊢ ptsTo (pl.atomAddr indicesAtom.id) .discarded indicesCanonAtom.bytes := by
    have hIdx' : ctx ⊢ RODataAtomLoaded indicesCanonAtom pl' :=
      Entails.trans hIdx (roDataAtomLoaded_of_indices_match
        (by simp [idMap, hashIdMap, canonNextPrimeId, canonSmallPrimesId, canonIndicesId]) hMatchIdx)
    have hSl := nextPrime_roSlice_192 rfl indicesCanonAtom_bytes_length rfl (pl' := pl')
    rw [show pl'.atomAddr indicesCanonAtom.id = pl.atomAddr indicesAtom.id from hIdxAddr] at hSl
    exact Entails.trans hIdx' hSl
  refine nextPrime_fnSpecAt_core onExit pl ctx codeAtom smallPrimesAtom.id indicesAtom.id overflowStrId
    throwOverflowSym (nextPrimeCallSpec n) rfl hMatchCode hCode hVen fun ab x0 => ?_
  dsimp only [nextPrimeCallSpec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  ipm enter as [hCtx, [pure hnMax, pure hx0]]
  subst x0
  ipm have hSpMem borrowing hCtx by hSpPts
  ipm have hIdxMem borrowing hCtx by hIdxPts
  ipm exit
  refine Entails.trans (sepConj_mono (pers_elim _) (affine_elim _)) ?_
  rw [sepConj_emp]
  refine Entails.trans (wp_entry_full onExit (pl.atomAddr smallPrimesAtom.id)
    (pl.atomAddr indicesAtom.id) (pl.atomAddr codeAtom.id) n ab hnMax) ?_
  dsimp only [fctx, nextPrimeCtx, MidBlockCtx.wpFn]
  refine wpFnTerm_mono (A := progArch arm64V4Arch .erased nextPrimeProg
    (nextPrimeExt (pl.atomAddr smallPrimesAtom.id) (pl.atomAddr indicesAtom.id) (pl.atomAddr codeAtom.id))
    { tlsBase := 0#64 } (fun o _ => onExit o)) _ _ _ _ _ ?_ ?_ (fun _ _ h => h) _
  all_goals
    intro rets
    rcases rets with _ | ⟨r0, rest⟩
    · exact pure_elim False.elim
    · rcases r0 with ⟨w, r⟩ | _ | _
      · cases w <;> try exact pure_elim False.elim
        rcases rest with _ | ⟨_, _⟩
        · dsimp only [nextPrimeFullPost, Bridges.matchGprList, List.map, CallSpec.listGetD]
          exact Entails.refl _
        · exact pure_elim False.elim
      · exact pure_elim False.elim
      · exact pure_elim False.elim

/-- Placement-generic `AbiCallOk` theorem for full-range (`n ≤ 2^64 - 59`) LLVM 22 `libc++`
    `std::__1::__next_prime(unsigned long)`. -/
theorem libcxx_next_prime_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (codeAtom : CodeAtom) (smallPrimesAtom indicesAtom : ObjDataAtom)
    (overflowStrId : AtomId)
    (n : BitVec 64)
    (throwOverflowSym : String := stdThrowOverflowErrorSym)
    (hMatchCode : isNextPrimeAtom codeAtom smallPrimesAtom.id indicesAtom.id overflowStrId throwOverflowSym = true)
    (hMatchSp : isSmallPrimesAtom smallPrimesAtom = true)
    (hMatchIdx : isIndicesAtom indicesAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded codeAtom pl)
    (hSp : ctx ⊢ RODataAtomLoaded smallPrimesAtom pl)
    (hIdx : ctx ⊢ RODataAtomLoaded indicesAtom pl) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id) ctx (nextPrimeSpec n) .sysv :=
  abiCallOk_of_fnSpecAt_conseq (Nat.le_refl 16)
    (fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (libcxx_next_prime_fnSpecAt onExit pl ctx codeAtom smallPrimesAtom indicesAtom overflowStrId
      n throwOverflowSym hMatchCode hMatchSp hMatchIdx hCode hVen hSp hIdx)

end

end VerifiedLibraries.Libcxx.Hash
