/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatched
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalAlu
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEvalCryptoSimd
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
public import BugInjection.Proofs.Spec.CliExec.InstKeepsFrozen
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore

/-!
# Auxiliary Bitvector, Tag, Memory-Bijection, and Pigeonhole Lemmas (`PartialEvalSoundAux`)

100% spec-free foundational lemmas for `PartialEvalSoundCore`:
1. Byte/register/vector tag extensionality (`ByteTag8`, `RegTag`, `VRegTag`);
2. Page-aligned low-12 bitvector identities and `[MMAP_MIN_ADDR, 2 ^ 51)` flag-equivalence
   lemmas for relocatable pointers (`partialAddSub64Tag_sound`, `partialLogical64Tag_sound`,
   `partialLogical32Tag_sound`, `byteWiseAndMask_sound`, `byteWiseOrr_sound`);
3. `ResolvedAddr` memory-bijection, read, write, `KeepsFrozen`, and `GuardedPreserved` lemmas;
4. Pure `List` pigeonhole lemma `exists_validMmapAddr_of_pigeonhole` guaranteeing existence of a
   free `ValidMmapAddr` slot for non-fixed `SYS_mmap`;
5. `fsOfState` concrete-projection bridge for reusing unchanged `FastEval` soundness lemmas.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundAux

open Arm64 Arm64.Mem Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.FastFs
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar
open Symbolic.BugInjection.Proofs.CliExec.FastEval
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound
open Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore

/-! ## 1. Bitvector Byte-Slice Extensionality & Low-12 / Range Lemmas -/

theorem bv64_eq_of_bytes_eq {a b : BitVec 64}
    (h : ∀ j < 8, a.extractLsb' (8 * j) 8 = b.extractLsb' (8 * j) 8) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 8 := by omega
  have hmod : i % 8 < 8 := by omega
  have hbyte := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) hj)
  simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hbyte
  have heq : 8 * (i / 8) + i % 8 = i := by omega
  rwa [heq] at hbyte

theorem bv128_eq_of_bytes_eq {a b : BitVec 128}
    (h : ∀ j < 16, a.extractLsb' (8 * j) 8 = b.extractLsb' (8 * j) 8) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 16 := by omega
  have hmod : i % 8 < 8 := by omega
  have hbyte := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) hj)
  simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hbyte
  have heq : 8 * (i / 8) + i % 8 = i := by omega
  rwa [heq] at hbyte

theorem bv64_truncate_eq_of_low_bytes {a b : BitVec 64} {n : Nat} (_hn : n ≤ 8)
    (h : ∀ j < n, a.extractLsb' (8 * j) 8 = b.extractLsb' (8 * j) 8) :
    a.truncate (8 * n) = b.truncate (8 * n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hj : i / 8 < n := by omega
  have hmod : i % 8 < 8 := by omega
  have hbyte := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) hj)
  simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hbyte
  have heq : 8 * (i / 8) + i % 8 = i := by omega
  rwa [heq] at hbyte

theorem bv128_truncate_eq_of_low_bytes {a b : BitVec 128} {n : Nat} (_hn : n ≤ 16)
    (h : ∀ j < n, a.extractLsb' (8 * j) 8 = b.extractLsb' (8 * j) 8) :
    a.truncate (8 * n) = b.truncate (8 * n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hj : i / 8 < n := by omega
  have hmod : i % 8 < 8 := by omega
  have hbyte := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) hj)
  simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and] at hbyte
  have heq : 8 * (i / 8) + i % 8 = i := by omega
  rwa [heq] at hbyte

theorem bv_msb_eq_decide {w : Nat} (hw : 0 < w) (v : BitVec w) :
    v.msb = decide (2 ^ (w - 1) ≤ v.toNat) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : v.toNat < 2 ^ w := v.isLt
  have hpow : 2 ^ w = 2 ^ (w - 1) * 2 := by
    have heq : w = (w - 1) + 1 := by omega
    calc 2 ^ w = 2 ^ ((w - 1) + 1) := by rw [← heq]
      _ = 2 ^ (w - 1) * 2 := Nat.pow_succ 2 (w - 1)
  have hdiv : v.toNat / 2 ^ (w - 1) < 2 := by
    rw [hpow] at hlt
    exact Nat.div_lt_of_lt_mul (by omega)
  by_cases hge : 2 ^ (w - 1) ≤ v.toNat
  · have hq : v.toNat / 2 ^ (w - 1) = 1 := by
      have h1 : 1 ≤ v.toNat / 2 ^ (w - 1) :=
        Nat.le_div_iff_mul_le (Nat.two_pow_pos (w - 1)) |>.mpr (by omega)
      omega
    simp [hge, hq]
  · have hq : v.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hq]

/-- For any 4096-aligned base `B`, bits `0..11` of `B + off` equal bits `0..11` of `off`. -/
theorem bv64_add_getLsbD_lt12 {B off : BitVec 64} (hB : B.toNat % PAGE_SIZE = 0)
    {i : Nat} (hi : i < 12) :
    (B + off).getLsbD i = off.getLsbD i := by
  have hpow2 : 2 ^ (i + 1) ∣ 4096 := by
    have : 2 ^ 12 = 4096 := by decide
    rw [← this]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hB4096 : B.toNat % 4096 = 0 := hB
  have hBmod : B.toNat % 2 ^ (i + 1) = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hpow2 (Nat.dvd_of_mod_eq_zero hB4096))
  have h2pow64 : 2 ^ (i + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : ∀ x : Nat, x / 2 ^ i % 2 = x % 2 ^ (i + 1) / 2 ^ i := fun x => by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  rw [hdiv, hdiv]
  have hm : (B.toNat + off.toNat) % 2 ^ 64 % 2 ^ (i + 1) = off.toNat % 2 ^ (i + 1) := by
    rw [Nat.mod_mod_of_dvd _ h2pow64, Nat.add_mod, hBmod, Nat.zero_add, Nat.mod_mod]
  rw [hm]

theorem bv64_add_mod_4096 {B off : BitVec 64} (hB : B.toNat % PAGE_SIZE = 0) :
    (B + off).toNat % PAGE_SIZE = off.toNat % PAGE_SIZE := by
  have hdvd : PAGE_SIZE ∣ 2 ^ 64 := by
    have : PAGE_SIZE = 2 ^ 12 := by decide
    rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hB, Nat.zero_add, Nat.mod_mod]

/-- `(B + off) &&& m = off &&& m` whenever `B % 4096 = 0` and `m ≤ 0xfff`. -/
theorem bv64_add_and_low12 {B off m : BitVec 64} (hB : B.toNat % PAGE_SIZE = 0)
    (hm : m.toNat ≤ 0xfff) :
    (B + off) &&& m = off &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases hi12 : i < 12
  · rw [bv64_add_getLsbD_lt12 hB hi12]
  · have hm0 : m.getLsbD i = false := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hge : 4096 ≤ 2 ^ i := by
        have h12 : 2 ^ 12 = 4096 := by decide
        rw [← h12]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv : m.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [hm0]

/-- `(B + off) ||| m = B + (off ||| m)` whenever `B % 4096 = 0` and `m ≤ 0xfff`. -/
theorem bv64_add_or_low12 {B off m : BitVec 64} (hB : B.toNat % PAGE_SIZE = 0)
    (hm : m.toNat ≤ 0xfff) :
    (B + off) ||| m = B + (off ||| m) := by
  have hsplit : ∀ x : BitVec 64, x.toNat = (x.toNat / 4096) * 4096 + x.toNat % 4096 := fun x =>
    by omega
  have hBdiv : B.toNat = (B.toNat / 4096) * 4096 := by
    have : PAGE_SIZE = 4096 := rfl; rw [this] at hB; omega
  have h12 : ∀ a b : BitVec 64,
      (∀ i < 12, a.getLsbD i = b.getLsbD i) →
      a.toNat / 4096 = b.toNat / 4096 → a = b := by
    intro a b hlo hhi
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h12' : i < 12
    · exact hlo i h12'
    · simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 4096 * 2 ^ (i - 12) := by
        have h1 : 4096 = 2 ^ 12 := by decide
        rw [h1, ← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhi]
  apply h12
  · intro i hi12
    simp only [BitVec.getLsbD_or]
    rw [bv64_add_getLsbD_lt12 hB hi12, bv64_add_getLsbD_lt12 hB hi12]
    simp only [BitVec.getLsbD_or]
  · -- High 52 bits (`x / 4096`) are unaffected by ORing with `m < 4096`!
    have hor_hi : ∀ x : BitVec 64, (x ||| m).toNat / 4096 = x.toNat / 4096 := by
      intro x
      have hdiv_eq : ∀ u v : BitVec 64,
          (∀ k < 52, u.getLsbD (k + 12) = v.getLsbD (k + 12)) →
          u.toNat / 4096 = v.toNat / 4096 := by
        intro u v hk
        have hlt : u.toNat / 4096 < 2 ^ 52 := by have := u.isLt; omega
        have hlt' : v.toNat / 4096 < 2 ^ 52 := by have := v.isLt; omega
        have hbv : BitVec.ofNat 52 (u.toNat / 4096) = BitVec.ofNat 52 (v.toNat / 4096) := by
          apply BitVec.eq_of_getLsbD_eq; intro k hk52
          have h1 := hk k hk52
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt',
            Nat.testBit_eq_decide_div_mod_eq] at h1 ⊢
          have hpow : 2 ^ (k + 12) = 4096 * 2 ^ k := by
            have h12 : 4096 = 2 ^ 12 := by decide
            rw [h12, Nat.mul_comm, ← Nat.pow_add]
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
          exact h1
        have hnat := congrArg BitVec.toNat hbv
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] using hnat
      apply hdiv_eq
      intro k hk
      simp only [BitVec.getLsbD_or]
      have hm0 : m.getLsbD (k + 12) = false := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        have hge : 4096 ≤ 2 ^ (k + 12) := by
          have : 4096 = 2 ^ 12 := by decide
          rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : m.toNat / 2 ^ (k + 12) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [hm0]
    rw [hor_hi (B + off)]
    have hadd_hi : ∀ x : BitVec 64,
        (B + x).toNat / 4096 = (B.toNat / 4096 + x.toNat / 4096) % 2 ^ 52 := by
      intro x
      have hx := hsplit x
      have h2 : 2 ^ 64 = 2 ^ 52 * 4096 := by
        have h12 : 4096 = 2 ^ 12 := by decide
        rw [h12, ← Nat.pow_add]
      rw [BitVec.toNat_add, hBdiv, hx]
      have heq : B.toNat / 4096 * 4096 + (x.toNat / 4096 * 4096 + x.toNat % 4096) =
          (B.toNat / 4096 + x.toNat / 4096) * 4096 + x.toNat % 4096 := by
        rw [Nat.add_mul, Nat.add_assoc]
      rw [heq, h2]
      have hmod_lt : x.toNat % 4096 < 4096 := Nat.mod_lt _ (by omega)
      set q := B.toNat / 4096 + x.toNat / 4096
      set r := x.toNat % 4096
      have hrem : (q * 4096 + r) % (2 ^ 52 * 4096) = (q % 2 ^ 52) * 4096 + r := by
        have hmul : q * 4096 + r = (q / 2 ^ 52) * (2 ^ 52 * 4096) + ((q % 2 ^ 52) * 4096 + r) := by
          have h1 : (q / 2 ^ 52) * (2 ^ 52 * 4096) + ((q % 2 ^ 52) * 4096 + r) =
              ((2 ^ 52 * (q / 2 ^ 52) + q % 2 ^ 52) * 4096) + r := by
            rw [Nat.add_mul, Nat.mul_comm (2 ^ 52) (q / 2 ^ 52), Nat.mul_assoc, Nat.add_assoc]
          rw [h1, Nat.div_add_mod]
        rw [hmul, Nat.mul_comm (q / 2 ^ 52), Nat.mul_add_mod, Nat.mod_eq_of_lt]
        have : q % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (Nat.two_pow_pos 52)
        omega
      rw [hrem]
      omega
    rw [hadd_hi off, hadd_hi (off ||| m), hor_hi off]

/-- `(B + off) &&& m = B + (off &&& m)` whenever `B % 4096 = 0` and `(m ||| 0xfff) = ~~~0`. -/
theorem bv64_add_and_hi52 {B off m : BitVec 64} (hB : B.toNat % PAGE_SIZE = 0)
    (hm : (m ||| 0xfff#64) = ~~~0#64) :
    (B + off) &&& m = B + (off &&& m) := by
  have hm_hi : ∀ i, 12 ≤ i → i < 64 → m.getLsbD i = true := by
    intro i hi12 hi64
    have h := congrArg (fun x : BitVec 64 => x.getLsbD i) hm
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi64, decide_true,
      Bool.true_and, Bool.not_false] at h
    have h0 : (0xfff#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hge : 4096 ≤ 2 ^ i := by
        have : 4096 = 2 ^ 12 := by decide
        rw [this]; exact Nat.pow_le_pow_right (by omega) hi12
      have hdiv : 4095 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      change decide (4095 / 2 ^ i % 2 = 1) = false
      simp [hdiv]
    rw [h0, Bool.or_false] at h
    exact h
  have hand_hi : ∀ x : BitVec 64, (x &&& m).toNat / 4096 = x.toNat / 4096 := by
    intro x
    have hlt : (x &&& m).toNat / 4096 < 2 ^ 52 := by have := (x &&& m).isLt; omega
    have hlt' : x.toNat / 4096 < 2 ^ 52 := by have := x.isLt; omega
    have hbv : BitVec.ofNat 52 ((x &&& m).toNat / 4096) = BitVec.ofNat 52 (x.toNat / 4096) := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk52
      have hbit : (x &&& m).getLsbD (k + 12) = x.getLsbD (k + 12) := by
        simp only [BitVec.getLsbD_and, hm_hi (k + 12) (by omega) (by omega), Bool.and_true]
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt',
        Nat.testBit_eq_decide_div_mod_eq] at hbit ⊢
      have hpow : 2 ^ (k + 12) = 4096 * 2 ^ k := by
        have h12 : 4096 = 2 ^ 12 := by decide
        rw [h12, Nat.mul_comm, ← Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hbit
      exact hbit
    have hnat := congrArg BitVec.toNat hbv
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] using hnat
  have hBdiv : B.toNat = (B.toNat / 4096) * 4096 := by
    have : PAGE_SIZE = 4096 := rfl; rw [this] at hB; omega
  have hadd_hi : ∀ x : BitVec 64,
      (B + x).toNat / 4096 = (B.toNat / 4096 + x.toNat / 4096) % 2 ^ 52 := by
    intro x
    have hx : x.toNat = (x.toNat / 4096) * 4096 + x.toNat % 4096 := by omega
    have h2 : 2 ^ 64 = 2 ^ 52 * 4096 := by
      have h12 : 4096 = 2 ^ 12 := by decide
      rw [h12, ← Nat.pow_add]
    rw [BitVec.toNat_add, hBdiv, hx]
    have heq : B.toNat / 4096 * 4096 + (x.toNat / 4096 * 4096 + x.toNat % 4096) =
        (B.toNat / 4096 + x.toNat / 4096) * 4096 + x.toNat % 4096 := by
      rw [Nat.add_mul, Nat.add_assoc]
    rw [heq, h2]
    have hmod_lt : x.toNat % 4096 < 4096 := Nat.mod_lt _ (by omega)
    set q := B.toNat / 4096 + x.toNat / 4096
    set r := x.toNat % 4096
    have hrem : (q * 4096 + r) % (2 ^ 52 * 4096) = (q % 2 ^ 52) * 4096 + r := by
      have hmul : q * 4096 + r = (q / 2 ^ 52) * (2 ^ 52 * 4096) + ((q % 2 ^ 52) * 4096 + r) := by
        have h1 : (q / 2 ^ 52) * (2 ^ 52 * 4096) + ((q % 2 ^ 52) * 4096 + r) =
            ((2 ^ 52 * (q / 2 ^ 52) + q % 2 ^ 52) * 4096) + r := by
          rw [Nat.add_mul, Nat.mul_comm (2 ^ 52) (q / 2 ^ 52), Nat.mul_assoc, Nat.add_assoc]
        rw [h1, Nat.div_add_mod]
      rw [hmul, Nat.mul_comm (q / 2 ^ 52), Nat.mul_add_mod, Nat.mod_eq_of_lt]
      have : q % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (Nat.two_pow_pos 52)
      omega
    rw [hrem]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hi12 : i < 12
  · simp only [BitVec.getLsbD_and]
    rw [bv64_add_getLsbD_lt12 hB hi12, bv64_add_getLsbD_lt12 hB hi12]
    simp only [BitVec.getLsbD_and]
  · simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 4096 * 2 ^ (i - 12) := by
      have h12 : 4096 = 2 ^ 12 := by decide
      rw [h12, ← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        hand_hi (B + off), hadd_hi off, hadd_hi (off &&& m), hand_hi off]

/-- Shadow base `shadowBaseOfId id` lies in `[2 ^ 49, 2 ^ 50)` and is 4096-aligned when
`id < MAX_MMAP_COUNT`. -/
theorem shadowBaseOfId_props {id : Nat} (hid : id < MAX_MMAP_COUNT) :
    (shadowBaseOfId id).toNat = SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE ∧
    2 ^ 49 ≤ (shadowBaseOfId id).toNat ∧
    (shadowBaseOfId id).toNat + MAX_MMAP_SIZE ≤ 2 ^ 50 ∧
    (shadowBaseOfId id).toNat % PAGE_SIZE = 0 := by
  have hlt : SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE < 2 ^ 64 := by
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_COUNT at *; omega
  have hto : (shadowBaseOfId id).toNat = SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE := by
    unfold shadowBaseOfId; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine ⟨hto, ?_, ?_, ?_⟩
  · rw [hto]; unfold SHADOW_MMAP_BASE; omega
  · rw [hto]; unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_SIZE MAX_MMAP_COUNT at *; omega
  · rw [hto]; unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE PAGE_SIZE; omega

/-- Two distinct shadow `mmap` regions (`id1 ≠ id2`, both `< MAX_MMAP_COUNT`) are strictly
disjoint. -/
theorem shadowBaseOfId_disjoint {id1 id2 sz1 sz2 : Nat}
    (h1 : id1 < MAX_MMAP_COUNT) (h2 : id2 < MAX_MMAP_COUNT)
    (hs1 : sz1 ≤ MAX_MMAP_SIZE) (hs2 : sz2 ≤ MAX_MMAP_SIZE) (hne : id1 ≠ id2) :
    (shadowBaseOfId id1).toNat + sz1 ≤ (shadowBaseOfId id2).toNat ∨
    (shadowBaseOfId id2).toNat + sz2 ≤ (shadowBaseOfId id1).toNat := by
  have hp1 := (shadowBaseOfId_props h1).1
  have hp2 := (shadowBaseOfId_props h2).1
  rw [hp1, hp2]
  unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_SIZE at *
  by_cases hlt : id1 < id2
  · left
    have hm : (id1 + 1) * 2 ^ 29 ≤ id2 * 2 ^ 29 := Nat.mul_le_mul_right (2 ^ 29) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  · right
    have hm : (id2 + 1) * 2 ^ 29 ≤ id1 * 2 ^ 29 := Nat.mul_le_mul_right (2 ^ 29) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega

/-! ## 2. Tag Agreement Extensionality Lemmas -/

theorem byteTag8_isAllConc_iff (bs : ByteTag8) :
    bs.isAllConc = true ↔ ∀ j < 8, bs.get j = .conc := by
  unfold ByteTag8.isAllConc
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ j hj
    match j, hj with
    | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
    | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
      h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩

theorem regTag_toByteTag8_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 64} {t : RegTag}
    (h : RegTag.Agrees ρ n sh re t) :
    ∀ j < 8, ByteTag.Agrees ρ n (sh.extractLsb' (8 * j) 8) (re.extractLsb' (8 * j) 8)
      (t.toByteTag8.get j) := by
  cases t with
  | conc =>
    intro j hj
    have hg : ByteTag8.allConc.get j = .conc := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [RegTag.toByteTag8, hg]; simp only [ByteTag.Agrees]; rw [show re = sh from h]
  | unknown =>
    intro j hj
    have hg : ByteTag8.allUnknown.get j = .unknown := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [RegTag.toByteTag8, hg]; trivial
  | relPtr id off =>
    rcases h with ⟨hid, rfl, rfl⟩
    intro j hj
    have hg : (ByteTag8.ofRelPtr id off).get j = .relByte id j off := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [RegTag.toByteTag8, hg]
    exact ⟨hid, hj, rfl, rfl⟩
  | bytes bs => exact h

theorem regTag_ofByteTag8_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 64} {bs : ByteTag8}
    (h : ∀ j < 8, ByteTag.Agrees ρ n (sh.extractLsb' (8 * j) 8) (re.extractLsb' (8 * j) 8) (bs.get j)) :
    RegTag.Agrees ρ n sh re (RegTag.ofByteTag8 bs) := by
  unfold RegTag.ofByteTag8
  by_cases hc : bs.isAllConc = true
  · simp only [hc, ↓reduceIte, RegTag.Agrees]
    have hall := (byteTag8_isAllConc_iff bs).mp hc
    apply bv64_eq_of_bytes_eq; intro j hj
    have := h j hj; rw [hall j hj] at this; exact this
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : bs.isAllUnknown = true
    · simp only [hu, ↓reduceIte, RegTag.Agrees]
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      rcases bs with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
      dsimp only
      split
      · rename_i id0 off0 id1 off1 id2 off2 id3 off3 id4 off4 id5 off5 id6 off6 id7 off7
        split
        · rename_i heq
          simp only [Bool.and_eq_true, beq_iff_eq] at heq
          rcases heq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hid1, hid2⟩, hid3⟩, hid4⟩, hid5⟩, hid6⟩, hid7⟩,
            hoff1⟩, hoff2⟩, hoff3⟩, hoff4⟩, hoff5⟩, hoff6⟩, hoff7⟩
          subst hid1 hid2 hid3 hid4 hid5 hid6 hid7 hoff1 hoff2 hoff3 hoff4 hoff5 hoff6 hoff7
          have h0 := h 0 (by omega)
          have h1 := h 1 (by omega)
          have h2 := h 2 (by omega)
          have h3 := h 3 (by omega)
          have h4 := h 4 (by omega)
          have h5 := h 5 (by omega)
          have h6 := h 6 (by omega)
          have h7 := h 7 (by omega)
          dsimp only [ByteTag8.get, ByteTag.Agrees] at h0 h1 h2 h3 h4 h5 h6 h7
          refine ⟨h0.1, ?_, ?_⟩
          · apply bv64_eq_of_bytes_eq; intro j hj
            match j, hj with
            | 0, _ => exact h0.2.2.1 | 1, _ => exact h1.2.2.1
            | 2, _ => exact h2.2.2.1 | 3, _ => exact h3.2.2.1
            | 4, _ => exact h4.2.2.1 | 5, _ => exact h5.2.2.1
            | 6, _ => exact h6.2.2.1 | 7, _ => exact h7.2.2.1
          · apply bv64_eq_of_bytes_eq; intro j hj
            match j, hj with
            | 0, _ => exact h0.2.2.2 | 1, _ => exact h1.2.2.2
            | 2, _ => exact h2.2.2.2 | 3, _ => exact h3.2.2.2
            | 4, _ => exact h4.2.2.2 | 5, _ => exact h5.2.2.2
            | 6, _ => exact h6.2.2.2 | 7, _ => exact h7.2.2.2
        · exact h
      · exact h

theorem vregTag_byteTag_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 128} {t : VRegTag}
    (h : VRegTag.Agrees ρ n sh re t) :
    ∀ j < 16, ByteTag.Agrees ρ n (sh.extractLsb' (8 * j) 8) (re.extractLsb' (8 * j) 8) (t.byteTag j) := by
  cases t with
  | conc =>
    intro j hj
    have hg : VRegTag.conc.byteTag j = .conc := by
      unfold VRegTag.byteTag VRegTag.lo8 VRegTag.hi8
      by_cases hj8 : j < 8
      · simp only [hj8, ↓reduceIte]
        match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · simp only [hj8, ↓reduceIte]
        have hlt : j - 8 < 8 := by omega
        match j - 8, hlt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [hg]; simp only [ByteTag.Agrees]; rw [show re = sh from h]
  | unknown =>
    intro j hj
    have hg : VRegTag.unknown.byteTag j = .unknown := by
      unfold VRegTag.byteTag VRegTag.lo8 VRegTag.hi8
      by_cases hj8 : j < 8
      · simp only [hj8, ↓reduceIte]
        match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · simp only [hj8, ↓reduceIte]
        have hlt : j - 8 < 8 := by omega
        match j - 8, hlt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [hg]; trivial
  | hiUnknown =>
    intro j hj
    unfold VRegTag.byteTag VRegTag.lo8 VRegTag.hi8
    by_cases hj8 : j < 8
    · simp only [hj8, ↓reduceIte]
      have hg : ByteTag8.allConc.get j = .conc := by
        match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      rw [hg]; simp only [ByteTag.Agrees]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have htr := congrArg (fun x : BitVec 64 => x.getLsbD (8 * j + k)) h
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + k < 64 by omega, decide_true,
        Bool.true_and] at htr
      simpa only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and] using htr
    · simp only [hj8, ↓reduceIte]
      have hg : ByteTag8.allUnknown.get (j - 8) = .unknown := by
        have hlt : j - 8 < 8 := by omega
        match j - 8, hlt with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      rw [hg]; trivial
  | bytes lo hi =>
    intro j hj
    unfold VRegTag.byteTag VRegTag.lo8 VRegTag.hi8
    by_cases hj8 : j < 8
    · simp only [hj8, ↓reduceIte]; exact h.1 j hj8
    · simp only [hj8, ↓reduceIte]
      have h2 := h.2 (j - 8) (by omega)
      have heq : j - 8 + 8 = j := by omega
      rwa [heq] at h2

theorem vregTag_ofByteTag8s_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 128}
    {lo hi : ByteTag8}
    (hlo : ∀ j < 8, ByteTag.Agrees ρ n (sh.extractLsb' (8 * j) 8) (re.extractLsb' (8 * j) 8) (lo.get j))
    (hhi : ∀ j < 8, ByteTag.Agrees ρ n (sh.extractLsb' (8 * (j + 8)) 8)
      (re.extractLsb' (8 * (j + 8)) 8) (hi.get j)) :
    VRegTag.Agrees ρ n sh re (VRegTag.ofByteTag8s lo hi) := by
  unfold VRegTag.ofByteTag8s
  by_cases hhc : hi.isAllConc = true
  · simp only [hhc, ↓reduceIte]
    by_cases hlc : lo.isAllConc = true
    · simp only [hlc, ↓reduceIte, VRegTag.Agrees]
      have hl := (byteTag8_isAllConc_iff lo).mp hlc
      have hh := (byteTag8_isAllConc_iff hi).mp hhc
      apply bv128_eq_of_bytes_eq; intro j hj
      by_cases hj8 : j < 8
      · have := hlo j hj8; rwa [hl j hj8] at this
      · have := hhi (j - 8) (by omega); rw [hh (j - 8) (by omega)] at this
        have heq : j - 8 + 8 = j := by omega
        rwa [heq] at this
    · simp only [hlc, Bool.false_eq_true, ↓reduceIte]; exact ⟨hlo, hhi⟩
  · simp only [hhc, Bool.false_eq_true, ↓reduceIte]
    by_cases hhu : hi.isAllUnknown = true
    · simp only [hhu, ↓reduceIte]
      by_cases hlc : lo.isAllConc = true
      · simp only [hlc, ↓reduceIte, VRegTag.Agrees]
        have hl := (byteTag8_isAllConc_iff lo).mp hlc
        apply BitVec.eq_of_getLsbD_eq; intro i hi64
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and]
        have hj : i / 8 < 8 := by omega
        have hm : i % 8 < 8 := by omega
        have hb := hlo (i / 8) hj; rw [hl (i / 8) hj] at hb
        have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hb
        simp only [BitVec.getLsbD_extractLsb', hm, decide_true, Bool.true_and] at hbit
        have heq : 8 * (i / 8) + i % 8 = i := by omega
        rwa [heq] at hbit
      · simp only [hlc, Bool.false_eq_true, ↓reduceIte]
        by_cases hlu : lo.isAllUnknown = true
        · simp only [hlu, ↓reduceIte, VRegTag.Agrees]
        · simp only [hlu, Bool.false_eq_true, ↓reduceIte]; exact ⟨hlo, hhi⟩
    · simp only [hhu, Bool.false_eq_true, ↓reduceIte]; exact ⟨hlo, hhi⟩

theorem vregTag_poisonHi64_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re re' : BitVec 128}
    {t : VRegTag} (h : VRegTag.Agrees ρ n sh re t)
    (hlo : re'.truncate 64 = re.truncate 64) :
    VRegTag.Agrees ρ n sh re' t.poisonHi64 := by
  have hbytes : ∀ j < 8, re'.extractLsb' (8 * j) 8 = re.extractLsb' (8 * j) 8 := by
    intro j hj
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (8 * j + k)) hlo
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + k < 64 by omega, decide_true,
      Bool.true_and] at hbit
    simpa only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and] using hbit
  cases t with
  | conc =>
    simp only [VRegTag.poisonHi64, VRegTag.Agrees]
    rw [hlo, h]
  | hiUnknown =>
    simp only [VRegTag.poisonHi64, VRegTag.Agrees]
    rw [hlo, h]
  | unknown =>
    simp only [VRegTag.poisonHi64, VRegTag.Agrees]
  | bytes lo hi =>
    simp only [VRegTag.poisonHi64]
    refine vregTag_ofByteTag8s_agrees (fun j hj => ?_) (fun j hj => ?_)
    · rw [hbytes j hj]; exact h.1 j hj
    · have hg : ByteTag8.allUnknown.get j = .unknown := by
        match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      rw [hg]; trivial

theorem regTag_trunc32_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 64} {t : RegTag}
    (h : RegTag.Agrees ρ n sh re t) :
    RegTag.Agrees ρ n ((sh.truncate 32).zeroExtend 64) ((re.truncate 32).zeroExtend 64)
      t.trunc32 := by
  have hb := regTag_toByteTag8_agrees h
  have hslice : ∀ (v : BitVec 64) (j : Nat), j < 8 →
      ((v.truncate 32).zeroExtend 64).extractLsb' (8 * j) 8 =
        if j < 4 then v.extractLsb' (8 * j) 8 else 0#8 := by
    intro v j hj
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hj4 : j < 4
    · simp only [hj4, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
        BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + k < 64 by omega,
        show 8 * j + k < 32 by omega]
    · simp only [hj4, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true,
        BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        show ¬ (8 * j + k < 32) by omega, decide_false, Bool.false_and, Bool.and_false]
  have htrunc_of_bt : ∀ bs : ByteTag8,
      (∀ j < 8, ByteTag.Agrees ρ n (sh.extractLsb' (8 * j) 8) (re.extractLsb' (8 * j) 8) (bs.get j)) →
      RegTag.Agrees ρ n ((sh.truncate 32).zeroExtend 64) ((re.truncate 32).zeroExtend 64)
        (RegTag.ofByteTag8 ⟨bs.b0, bs.b1, bs.b2, bs.b3, .conc, .conc, .conc, .conc⟩) := by
    intro bs hbs
    apply regTag_ofByteTag8_agrees; intro j hj
    rw [hslice sh j hj, hslice re j hj]
    by_cases hj4 : j < 4
    · simp only [hj4, ↓reduceIte]
      have hg : (⟨bs.b0, bs.b1, bs.b2, bs.b3, .conc, .conc, .conc, .conc⟩ : ByteTag8).get j =
          bs.get j := by
        match j, hj4 with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      rw [hg]; exact hbs j hj
    · simp only [hj4, ↓reduceIte]
      have hg : (⟨bs.b0, bs.b1, bs.b2, bs.b3, .conc, .conc, .conc, .conc⟩ : ByteTag8).get j = .conc := by
        match j, hj, hj4 with | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
      rw [hg]; rfl
  unfold RegTag.trunc32
  cases t with
  | conc => simp only [RegTag.Agrees] at h ⊢; rw [h]
  | unknown => exact htrunc_of_bt RegTag.unknown.toByteTag8 hb
  | relPtr id off => exact htrunc_of_bt (RegTag.relPtr id off).toByteTag8 hb
  | bytes bs => exact htrunc_of_bt (RegTag.bytes bs).toByteTag8 hb

theorem readReg64_agrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) (r : Reg) :
    RegTag.Agrees ρ ps.mmaps.length (ps.fs.readReg64 r) (s.readReg64 r) (ps.getGprTag r) := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31
      simp only [PartialFastState.getGprTag, beq_self_eq_true, ↓reduceIte, RegTag.Agrees,
        FastState.readReg64, CpuState.readReg64, beq_self_eq_true]
    · exact h.gprs idx h31
  | sp =>
    simp only [PartialFastState.getGprTag, RegTag.Agrees, FastState.readReg64, CpuState.readReg64]
    exact h.sp.symm
  | xzr =>
    simp only [PartialFastState.getGprTag, RegTag.Agrees, FastState.readReg64, CpuState.readReg64]

theorem readReg64_eq_of_conc {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {r : Reg} (hc : ps.getGprTag r = .conc) :
    ps.fs.readReg64 r = s.readReg64 r := by
  have ha := readReg64_agrees h r
  rw [hc] at ha
  exact ha.symm

theorem regTagLowBytesConc_eq {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 64} {t : RegTag}
    (h : RegTag.Agrees ρ n sh re t) {nb : Nat} (hnb : nb ≤ 8)
    (hc : regTagLowBytesConc t nb = true) :
    ∀ j < nb, sh.extractLsb' (8 * j) 8 = re.extractLsb' (8 * j) 8 := by
  cases t with
  | conc => intro j _; rw [h]
  | unknown => simp [regTagLowBytesConc] at hc
  | relPtr _ _ => simp [regTagLowBytesConc] at hc
  | bytes bs =>
    unfold regTagLowBytesConc at hc
    intro j hj
    have hbj : bs.get j = .conc := by
      cases nb with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          simp only [beq_iff_eq] at hc
          have : j = 0 := by omega
          subst this; exact hc
        | succ k2 =>
          cases k2 with
          | zero =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            match j, hj with | 0, _ => exact hc.1 | 1, _ => exact hc.2
          | succ k3 =>
            cases k3 with
            | zero => exact (byteTag8_isAllConc_iff bs).mp hc j (by omega)
            | succ k4 =>
              cases k4 with
              | zero =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                match j, hj with
                | 0, _ => exact hc.1.1.1 | 1, _ => exact hc.1.1.2
                | 2, _ => exact hc.1.2 | 3, _ => exact hc.2
              | succ _ => exact (byteTag8_isAllConc_iff bs).mp hc j (by omega)
    have hja := h j (by omega)
    rw [hbj] at hja
    exact hja.symm

theorem readReg_eq_of_concForWidth {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {w : Width} {r : Reg}
    (hc : regTagIsConcForWidth w (ps.getGprTag r) = true) :
    ps.fs.readReg w r = s.readReg w r := by
  cases w with
  | W64 =>
    simp only [regTagIsConcForWidth, beq_iff_eq] at hc
    exact readReg64_eq_of_conc h hc
  | W32 =>
    simp only [FastState.readReg, CpuState.readReg, FastState.readReg32, CpuState.readReg32]
    congr 1
    exact bv64_truncate_eq_of_low_bytes (n := 4) (by omega)
      (regTagLowBytesConc_eq (readReg64_agrees h r) (by omega) hc)

theorem readReg32_eq_of_low4 {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {r : Reg} (hc : regTagLowBytesConc (ps.getGprTag r) 4 = true) :
    ps.fs.readReg32 r = s.readReg32 r :=
  bv64_truncate_eq_of_low_bytes (n := 4) (by omega)
    (regTagLowBytesConc_eq (readReg64_agrees h r) (by omega) hc)

theorem vregTagLowBytesConc_eq {ρ : Nat → BitVec 64} {n : Nat} {sh re : BitVec 128} {t : VRegTag}
    (h : VRegTag.Agrees ρ n sh re t) {nb : Nat} (hnb : nb ≤ 16)
    (hc : vregTagLowBytesConc t nb = true) :
    ∀ j < nb, sh.extractLsb' (8 * j) 8 = re.extractLsb' (8 * j) 8 := by
  have hb := vregTag_byteTag_agrees h
  cases t with
  | conc => intro j _; rw [h]
  | hiUnknown =>
    simp only [vregTagLowBytesConc, decide_eq_true_eq] at hc
    intro j hj
    have hja := hb j (by omega)
    have hbt : VRegTag.hiUnknown.byteTag j = .conc := by
      unfold VRegTag.byteTag VRegTag.lo8
      simp only [show j < 8 by omega, ↓reduceIte]
      have hj8 : j < 8 := by omega
      match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [hbt] at hja; exact hja.symm
  | unknown =>
    simp only [vregTagLowBytesConc, beq_iff_eq, decide_eq_true_eq] at hc
    intro j hj; omega
  | bytes lo hi =>
    have hgo : ∀ (rem start : Nat),
        vregTagLowBytesConc.go lo hi start rem = true →
        ∀ j, start ≤ j → j < start + rem →
          (if j < 8 then lo.get j else hi.get (j - 8)) = .conc := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _; omega
      | succ r ih =>
        intro start hrec j hge hlt
        unfold vregTagLowBytesConc.go at hrec
        simp only [Bool.and_eq_true, beq_iff_eq] at hrec
        by_cases hjs : j = start
        · subst hjs; exact hrec.1
        · exact ih (start + 1) hrec.2 j (by omega) (by omega)
    intro j hj
    have hja := hb j (by omega)
    have hconc := hgo nb 0 hc j (by omega) (by omega)
    have hbt : (VRegTag.bytes lo hi).byteTag j = (if j < 8 then lo.get j else hi.get (j - 8)) := by
      unfold VRegTag.byteTag VRegTag.lo8 VRegTag.hi8; rfl
    rw [hbt, hconc] at hja; exact hja.symm

theorem readVReg128_eq_of_conc {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {idx : BitVec 5} (hc : ps.getVRegTag idx = .conc) :
    ps.fs.readVReg128 idx = s.readVReg128 idx := by
  have ha := h.vregs idx; rw [hc] at ha; exact ha.symm

theorem readVReg64_eq_of_low8 {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {idx : BitVec 5} (hc : vregTagLowBytesConc (ps.getVRegTag idx) 8 = true) :
    ps.fs.readVReg64 idx = s.readVReg64 idx :=
  bv128_truncate_eq_of_low_bytes (n := 8) (by omega)
    (vregTagLowBytesConc_eq (h.vregs idx) (by omega) hc)

theorem readVReg32_eq_of_low4 {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {idx : BitVec 5} (hc : vregTagLowBytesConc (ps.getVRegTag idx) 4 = true) :
    ps.fs.readVReg32 idx = s.readVReg32 idx :=
  bv128_truncate_eq_of_low_bytes (n := 4) (by omega)
    (vregTagLowBytesConc_eq (h.vregs idx) (by omega) hc)

/-! ## 3. Relocatable Pointer Arithmetic, Flags, & Byte-Wise ALU Soundness -/

theorem mmap_bounds_of_lt {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {id : Nat} (hid : id < ps.mmaps.length) :
    MMAP_MIN_ADDR ≤ (ρ id).toNat ∧
    (ρ id).toNat % PAGE_SIZE = 0 ∧
    (ρ id).toNat < USER_VA_LIMIT ∧
    id < MAX_MMAP_COUNT := by
  obtain ⟨hlen, hwf, hex, _⟩ := hm.mmapsWf
  obtain ⟨r, hrmem, hrid⟩ := hex id hid
  obtain ⟨_, hpos, _, _⟩ := hwf r hrmem
  obtain ⟨hmin, halign, hlim⟩ := hm.relBounds r hrmem
  rw [hrid] at hmin halign hlim
  exact ⟨hmin, halign, by omega, by omega⟩

/-- Both `shadowBaseOfId id + off` and `ρ id + off` lie in `[MMAP_MIN_ADDR, 2 ^ 51)` whenever
`id < ps.mmaps.length` and `relPtrInUserRange off = true`. -/
theorem relPtr_in_safe_interval {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {id : Nat} (hid : id < ps.mmaps.length)
    {off : BitVec 64} (hoff : relPtrInUserRange off = true) :
    MMAP_MIN_ADDR ≤ (shadowBaseOfId id + off).toNat ∧
    (shadowBaseOfId id + off).toNat < 2 ^ 51 ∧
    MMAP_MIN_ADDR ≤ (ρ id + off).toNat ∧
    (ρ id + off).toNat < 2 ^ 51 ∧
    (shadowBaseOfId id + off).toNat = (shadowBaseOfId id).toNat + off.toNat ∧
    (ρ id + off).toNat = (ρ id).toNat + off.toNat := by
  obtain ⟨hmin, _, hlim, hcnt⟩ := mmap_bounds_of_lt hm hid
  obtain ⟨_, hsh_lo, hsh_hi, _⟩ := shadowBaseOfId_props hcnt
  simp only [relPtrInUserRange, decide_eq_true_eq] at hoff
  unfold MMAP_MIN_ADDR USER_VA_LIMIT MAX_MMAP_SIZE at *
  have hsh_add : (shadowBaseOfId id + off).toNat = (shadowBaseOfId id).toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hre_add : (ρ id + off).toNat = (ρ id).toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega, by omega, hsh_add, hre_add⟩

theorem bv64_signExtend65_toNat (v : BitVec 64) :
    (v.signExtend 65).toNat = if v.toNat < 2 ^ 63 then v.toNat else v.toNat + 2 ^ 64 := by
  have hlt : v.toNat < 2 ^ 64 := v.isLt
  have hmsb := bv_msb_eq_decide (w := 64) (by omega) v
  have hse : v.signExtend 65 = BitVec.ofNat 65 (if v.toNat < 2 ^ 63 then v.toNat else v.toNat + 2 ^ 64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_signExtend]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hi64 : i < 64
    · simp only [hi64, ↓reduceIte]
      by_cases hlt63 : v.toNat < 2 ^ 63
      · simp only [hlt63, ↓reduceIte, BitVec.getLsbD, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show v.toNat < 2 ^ 65 by omega)]
      · simp only [hlt63, ↓reduceIte, BitVec.getLsbD, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show v.toNat + 2 ^ 64 < 2 ^ 65 by omega),
          Nat.testBit_eq_decide_div_mod_eq]
        have hq : (v.toNat + 2 ^ 64) / 2 ^ i = v.toNat / 2 ^ i + 2 ^ (64 - i) := by
          have hpow : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        have heven : 2 ^ (64 - i) % 2 = 0 := by
          have h1 : 64 - i = (63 - i) + 1 := by omega
          rw [h1, Nat.pow_succ]; omega
        rw [hq, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    · have hi_eq : i = 64 := by omega
      subst hi_eq
      simp only [show ¬ (64 < 64) by omega, ↓reduceIte, hmsb]
      by_cases hlt63 : v.toNat < 2 ^ 63
      · simp only [hlt63, ↓reduceIte, show ¬ (2 ^ 63 ≤ v.toNat) by omega, decide_false,
          BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v.toNat < 2 ^ 65 by omega),
          Nat.testBit_eq_decide_div_mod_eq]
        have : v.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
        simp [this]
      · simp only [hlt63, ↓reduceIte, show 2 ^ 63 ≤ v.toNat by omega, decide_true,
          BitVec.getLsbD, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show v.toNat + 2 ^ 64 < 2 ^ 65 by omega),
          Nat.testBit_eq_decide_div_mod_eq]
        have hq : (v.toNat + 2 ^ 64) / 2 ^ 64 = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hlt]
        simp [hq]
  rw [hse, BitVec.toNat_ofNat]
  split <;> exact Nat.mod_eq_of_lt (by omega)

theorem addWithCarry64_res_eq (x y : BitVec 64) (c : Bool) :
    (AddWithCarry64 x y c).1 = x + y + (if c then 1#64 else 0#64) := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  cases c <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem addWithCarry64_flags_spec (x y : BitVec 64) (c : Bool) :
    let ci : Nat := if c then 1 else 0
    let res := (AddWithCarry64 x y c).1
    let fl := (AddWithCarry64 x y c).2
    fl.n = decide (2 ^ 63 ≤ res.toNat) ∧
    fl.z = decide (res.toNat = 0) ∧
    fl.c = decide (2 ^ 64 ≤ ci + y.toNat + x.toNat) ∧
    fl.v = (decide (2 ^ 64 ≤
      (ci + ((if y.toNat < 2 ^ 63 then y.toNat else y.toNat + 2 ^ 64) +
             (if x.toNat < 2 ^ 63 then x.toNat else x.toNat + 2 ^ 64))) % 2 ^ 65) !=
      decide (2 ^ 63 ≤ res.toNat)) := by
  unfold AddWithCarry64
  have hx := x.isLt; have hy := y.isLt
  have hcin : (if c then (1#65 : BitVec 65) else 0#65).toNat = if c then 1 else 0 := by
    cases c <;> rfl
  have hz : ∀ v : BitVec 64, (v == 0#64) = decide (v.toNat = 0) := fun v => by
    by_cases h0 : v.toNat = 0
    · have hv : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
      simp [hv]
    · have hne : v ≠ 0#64 := fun h => h0 (by rw [h]; rfl)
      simp [h0, beq_false_of_ne hne]
  have husum : ((if c then (1#65 : BitVec 65) else 0#65) +
      (y.zeroExtend 65 + x.zeroExtend 65)).toNat = (if c then 1 else 0) + y.toNat + x.toNat := by
    simp only [BitVec.toNat_add, hcin, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show y.toNat < 2 ^ 65 by omega),
      Nat.mod_eq_of_lt (show x.toNat < 2 ^ 65 by omega)]
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hssum : ((if c then (1#65 : BitVec 65) else 0#65) +
      (y.signExtend 65 + x.signExtend 65)).toNat =
      ((if c then 1 else 0) +
       ((if y.toNat < 2 ^ 63 then y.toNat else y.toNat + 2 ^ 64) +
        (if x.toNat < 2 ^ 63 then x.toNat else x.toNat + 2 ^ 64))) % 2 ^ 65 := by
    simp only [BitVec.toNat_add, hcin, bv64_signExtend65_toNat]
    cases c <;> split <;> split <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bv_msb_eq_decide (w := 64) (by omega) _
  · exact hz _
  · change (((if c then 1#65 else 0#65) + (y.zeroExtend 65 + x.zeroExtend 65)).msb) = _
    rw [bv_msb_eq_decide (w := 65) (by omega), husum]
  · change (((if c then 1#65 else 0#65) + (y.signExtend 65 + x.signExtend 65)).msb !=
        (((if c then 1#65 else 0#65) + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64).msb) = _
    rw [bv_msb_eq_decide (w := 65) (by omega), bv_msb_eq_decide (w := 64) (by omega), hssum]

theorem evalAddSub64_flags_eq_of_safe_range {a b y : BitVec 64}
    (ha_lo : MMAP_MIN_ADDR ≤ a.toNat) (ha_hi : a.toNat < 2 ^ 51)
    (hb_lo : MMAP_MIN_ADDR ≤ b.toNat) (hb_hi : b.toNat < 2 ^ 51) :
    (∀ (_hy : y.toNat ≤ 4096),
      (evalAddSub .W64 .ADDS a y none).2 = (evalAddSub .W64 .ADDS b y none).2) ∧
    (∀ (_hy : y.toNat < MMAP_MIN_ADDR ∨ 2 ^ 64 - 4096 ≤ y.toNat),
      (evalAddSub .W64 .SUBS a y none).2 = (evalAddSub .W64 .SUBS b y none).2) ∧
    ((evalAddSub .W64 .SUBS 0#64 a none).2 = (evalAddSub .W64 .SUBS 0#64 b none).2) := by
  unfold MMAP_MIN_ADDR at *
  have hp_eq : ∀ p1 p2 : PState, p1.n = p2.n → p1.z = p2.z → p1.c = p2.c → p1.v = p2.v → p1 = p2 := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl rfl rfl; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hy
    simp only [evalAddSub, Bool.false_eq_true, ↓reduceIte]
    congr 1
    have ha := addWithCarry64_flags_spec a y false
    have hb := addWithCarry64_flags_spec b y false
    have hra : (AddWithCarry64 a y false).1.toNat = a.toNat + y.toNat := by
      rw [addWithCarry64_res_eq]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero,
        BitVec.toNat_add]; omega
    have hrb : (AddWithCarry64 b y false).1.toNat = b.toNat + y.toNat := by
      rw [addWithCarry64_res_eq]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero,
        BitVec.toNat_add]; omega
    apply hp_eq
    · rw [ha.1, hb.1, hra, hrb, decide_eq_false (by omega), decide_eq_false (by omega)]
    · rw [ha.2.1, hb.2.1, hra, hrb, decide_eq_false (by omega), decide_eq_false (by omega)]
    · rw [ha.2.2.1, hb.2.2.1]; simp only [Bool.false_eq_true, ↓reduceIte,
        decide_eq_false (show ¬ (2 ^ 64 ≤ 0 + y.toNat + a.toNat) by omega),
        decide_eq_false (show ¬ (2 ^ 64 ≤ 0 + y.toNat + b.toNat) by omega)]
    · rw [ha.2.2.2, hb.2.2.2, hra, hrb]
      simp only [Bool.false_eq_true, ↓reduceIte, show y.toNat < 2 ^ 63 by omega,
        show a.toNat < 2 ^ 63 by omega, show b.toNat < 2 ^ 63 by omega,
        decide_eq_false (show ¬ (2 ^ 63 ≤ a.toNat + y.toNat) by omega),
        decide_eq_false (show ¬ (2 ^ 63 ≤ b.toNat + y.toNat) by omega),
        decide_eq_false (show ¬ (2 ^ 64 ≤ (0 + (y.toNat + a.toNat)) % 2 ^ 65) by omega),
        decide_eq_false (show ¬ (2 ^ 64 ≤ (0 + (y.toNat + b.toNat)) % 2 ^ 65) by omega)]
  · intro hy
    simp only [evalAddSub, ↓reduceIte]
    congr 1
    have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
    have ha := addWithCarry64_flags_spec a (~~~y) true
    have hb := addWithCarry64_flags_spec b (~~~y) true
    rcases hy with hy_lo | hy_hi
    · have hra : (AddWithCarry64 a (~~~y) true).1.toNat = a.toNat - y.toNat := by
        rw [addWithCarry64_res_eq]; simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, hny]
        omega
      have hrb : (AddWithCarry64 b (~~~y) true).1.toNat = b.toNat - y.toNat := by
        rw [addWithCarry64_res_eq]; simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, hny]
        omega
      apply hp_eq
      · rw [ha.1, hb.1, hra, hrb, decide_eq_false (by omega), decide_eq_false (by omega)]
      · rw [ha.2.1, hb.2.1, hra, hrb, decide_eq_false (by omega), decide_eq_false (by omega)]
      · rw [ha.2.2.1, hb.2.2.1, hny]; simp only [↓reduceIte,
          decide_eq_true (show 2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat) + a.toNat by omega),
          decide_eq_true (show 2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat) + b.toNat by omega)]
      · rw [ha.2.2.2, hb.2.2.2, hra, hrb, hny]
        simp only [↓reduceIte, show ¬ (2 ^ 64 - 1 - y.toNat < 2 ^ 63) by omega,
          show a.toNat < 2 ^ 63 by omega, show b.toNat < 2 ^ 63 by omega,
          decide_eq_false (show ¬ (2 ^ 63 ≤ a.toNat - y.toNat) by omega),
          decide_eq_false (show ¬ (2 ^ 63 ≤ b.toNat - y.toNat) by omega),
          decide_eq_false (show ¬ (2 ^ 64 ≤ (1 + (2 ^ 64 - 1 - y.toNat + 2 ^ 64 + a.toNat)) % 2 ^ 65) by omega),
          decide_eq_false (show ¬ (2 ^ 64 ≤ (1 + (2 ^ 64 - 1 - y.toNat + 2 ^ 64 + b.toNat)) % 2 ^ 65) by omega)]
    · have hy_lt := y.isLt
      have hra : (AddWithCarry64 a (~~~y) true).1.toNat = a.toNat + (2 ^ 64 - y.toNat) := by
        rw [addWithCarry64_res_eq]; simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, hny]
        omega
      have hrb : (AddWithCarry64 b (~~~y) true).1.toNat = b.toNat + (2 ^ 64 - y.toNat) := by
        rw [addWithCarry64_res_eq]; simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, hny]
        omega
      apply hp_eq
      · rw [ha.1, hb.1, hra, hrb, decide_eq_false (by omega), decide_eq_false (by omega)]
      · rw [ha.2.1, hb.2.1, hra, hrb, decide_eq_false (by omega), decide_eq_false (by omega)]
      · rw [ha.2.2.1, hb.2.2.1, hny]; simp only [↓reduceIte,
          decide_eq_false (show ¬ (2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat) + a.toNat) by omega),
          decide_eq_false (show ¬ (2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat) + b.toNat) by omega)]
      · rw [ha.2.2.2, hb.2.2.2, hra, hrb, hny]
        simp only [↓reduceIte, show 2 ^ 64 - 1 - y.toNat < 2 ^ 63 by omega,
          show a.toNat < 2 ^ 63 by omega, show b.toNat < 2 ^ 63 by omega,
          decide_eq_false (show ¬ (2 ^ 63 ≤ a.toNat + (2 ^ 64 - y.toNat)) by omega),
          decide_eq_false (show ¬ (2 ^ 63 ≤ b.toNat + (2 ^ 64 - y.toNat)) by omega),
          decide_eq_false (show ¬ (2 ^ 64 ≤ (1 + (2 ^ 64 - 1 - y.toNat + a.toNat)) % 2 ^ 65) by omega),
          decide_eq_false (show ¬ (2 ^ 64 ≤ (1 + (2 ^ 64 - 1 - y.toNat + b.toNat)) % 2 ^ 65) by omega)]
  · simp only [evalAddSub, ↓reduceIte]
    congr 1
    have hna : (~~~a).toNat = 2 ^ 64 - 1 - a.toNat := by rw [BitVec.toNat_not]
    have hnb : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := by rw [BitVec.toNat_not]
    have ha := addWithCarry64_flags_spec 0#64 (~~~a) true
    have hb := addWithCarry64_flags_spec 0#64 (~~~b) true
    have hra : (AddWithCarry64 0#64 (~~~a) true).1.toNat = 2 ^ 64 - a.toNat := by
      rw [addWithCarry64_res_eq]; simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, hna]
      omega
    have hrb : (AddWithCarry64 0#64 (~~~b) true).1.toNat = 2 ^ 64 - b.toNat := by
      rw [addWithCarry64_res_eq]; simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, hnb]
      omega
    apply hp_eq
    · rw [ha.1, hb.1, hra, hrb, decide_eq_true (by omega), decide_eq_true (by omega)]
    · rw [ha.2.1, hb.2.1, hra, hrb, decide_eq_false (by omega), decide_eq_false (by omega)]
    · rw [ha.2.2.1, hb.2.2.1, hna, hnb]; simp only [↓reduceIte, BitVec.toNat_ofNat,
        decide_eq_false (show ¬ (2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - a.toNat) + 0) by omega),
        decide_eq_false (show ¬ (2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - b.toNat) + 0) by omega)]
    · rw [ha.2.2.2, hb.2.2.2, hra, hrb, hna, hnb]
      simp only [↓reduceIte, BitVec.toNat_ofNat, show (0 : Nat) < 2 ^ 63 by omega,
        show ¬ (2 ^ 64 - 1 - a.toNat < 2 ^ 63) by omega,
        show ¬ (2 ^ 64 - 1 - b.toNat < 2 ^ 63) by omega,
        decide_eq_true (show 2 ^ 63 ≤ 2 ^ 64 - a.toNat by omega),
        decide_eq_true (show 2 ^ 63 ≤ 2 ^ 64 - b.toNat by omega),
        decide_eq_true (show 2 ^ 64 ≤ (1 + (2 ^ 64 - 1 - a.toNat + 2 ^ 64 + 0)) % 2 ^ 65 by omega),
        decide_eq_true (show 2 ^ 64 ≤ (1 + (2 ^ 64 - 1 - b.toNat + 2 ^ 64 + 0)) % 2 ^ 65 by omega)]

theorem evalAddSub64_sameBase_subs_eq {B1 B2 off1 off2 : BitVec 64}
    (h1 : (B1 + off1).toNat = B1.toNat + off1.toNat)
    (h2 : (B1 + off2).toNat = B1.toNat + off2.toNat)
    (h3 : (B2 + off1).toNat = B2.toNat + off1.toNat)
    (h4 : (B2 + off2).toNat = B2.toNat + off2.toNat)
    (h1_lt : (B1 + off1).toNat < 2 ^ 63) (h2_lt : (B1 + off2).toNat < 2 ^ 63)
    (h3_lt : (B2 + off1).toNat < 2 ^ 63) (h4_lt : (B2 + off2).toNat < 2 ^ 63) :
    evalAddSub .W64 .SUBS (B1 + off1) (B1 + off2) none =
      evalAddSub .W64 .SUBS (B2 + off1) (B2 + off2) none := by
  have hdiff : ∀ B : BitVec 64, (AddWithCarry64 (B + off1) (~~~(B + off2)) true).1 = off1 - off2 := by
    intro B
    rw [addWithCarry64_res_eq]; simp only [↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hnot : (~~~(B + off2)).toNat = 2 ^ 64 - 1 - (B + off2).toNat := by
      rw [BitVec.toNat_not]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hnot]
    have := B.isLt; have := off1.isLt; have := off2.isLt; omega
  have hp_eq : ∀ p1 p2 : PState, p1.n = p2.n → p1.z = p2.z → p1.c = p2.c → p1.v = p2.v → p1 = p2 := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl rfl rfl; rfl
  simp only [evalAddSub, ↓reduceIte]
  have ha := addWithCarry64_flags_spec (B1 + off1) (~~~(B1 + off2)) true
  have hb := addWithCarry64_flags_spec (B2 + off1) (~~~(B2 + off2)) true
  have hn1 : (~~~(B1 + off2)).toNat = 2 ^ 64 - 1 - (B1.toNat + off2.toNat) := by
    rw [BitVec.toNat_not, h2]
  have hn2 : (~~~(B2 + off2)).toNat = 2 ^ 64 - 1 - (B2.toNat + off2.toNat) := by
    rw [BitVec.toNat_not, h4]
  apply Prod.ext
  · change (AddWithCarry64 (B1 + off1) (~~~(B1 + off2)) true).1 =
        (AddWithCarry64 (B2 + off1) (~~~(B2 + off2)) true).1
    rw [hdiff B1, hdiff B2]
  · change some (AddWithCarry64 (B1 + off1) (~~~(B1 + off2)) true).2 =
        some (AddWithCarry64 (B2 + off1) (~~~(B2 + off2)) true).2
    congr 1; apply hp_eq
    · rw [ha.1, hb.1, hdiff B1, hdiff B2]
    · rw [ha.2.1, hb.2.1, hdiff B1, hdiff B2]
    · rw [ha.2.2.1, hb.2.2.1, h1, h3, hn1, hn2]; simp only [↓reduceIte]
      have hiff : (2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - (B1.toNat + off2.toNat)) + (B1.toNat + off1.toNat)) ↔
          (2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - (B2.toNat + off2.toNat)) + (B2.toNat + off1.toNat)) := by omega
      simp only [hiff]
    · rw [ha.2.2.2, hb.2.2.2, hdiff B1, hdiff B2, hn1, hn2]; simp only [↓reduceIte]
      have hiff : (2 ^ 64 ≤ (1 + (2 ^ 64 - 1 - (B1.toNat + off2.toNat) + 2 ^ 64 + (B1 + off1).toNat)) % 2 ^ 65) ↔
          (2 ^ 64 ≤ (1 + (2 ^ 64 - 1 - (B2.toNat + off2.toNat) + 2 ^ 64 + (B2 + off1).toNat)) % 2 ^ 65) := by
        omega
      simp only [show ¬ (2 ^ 64 - 1 - (B1.toNat + off2.toNat) < 2 ^ 63) by omega,
        show ¬ (2 ^ 64 - 1 - (B2.toNat + off2.toNat) < 2 ^ 63) by omega,
        h1_lt, h3_lt, ↓reduceIte, hiff]

theorem partialAddSub64Tag_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {op : AddSubOp}
    {t1 t2 resTag : RegTag} {xSh xRe ySh yRe : BitVec 64}
    (h1 : RegTag.Agrees ρ ps.mmaps.length xSh xRe t1)
    (h2 : RegTag.Agrees ρ ps.mmaps.length ySh yRe t2)
    (htag : partialAddSub64Tag op t1 xSh t2 ySh = some resTag) :
    RegTag.Agrees ρ ps.mmaps.length
      (evalAddSub .W64 op xSh ySh none).1 (evalAddSub .W64 op xRe yRe none).1 resTag ∧
    (op.setsFlags = true →
      (evalAddSub .W64 op xSh ySh none).2 = (evalAddSub .W64 op xRe yRe none).2) := by
  have heval_add : ∀ a b : BitVec 64, (evalAddSub .W64 .ADD a b none).1 = a + b := fun a b => by
    simp only [evalAddSub, Bool.false_eq_true, ↓reduceIte, addWithCarry64_res_eq, BitVec.add_zero]
  have heval_adds : ∀ a b : BitVec 64, (evalAddSub .W64 .ADDS a b none).1 = a + b := fun a b => by
    simp only [evalAddSub, Bool.false_eq_true, ↓reduceIte, addWithCarry64_res_eq, BitVec.add_zero]
  have heval_sub : ∀ a b : BitVec 64, (evalAddSub .W64 .SUB a b none).1 = a - b := fun a b => by
    simp only [evalAddSub, ↓reduceIte, addWithCarry64_res_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
    have := a.isLt; have := b.isLt; omega
  have heval_subs : ∀ a b : BitVec 64, (evalAddSub .W64 .SUBS a b none).1 = a - b := fun a b => by
    simp only [evalAddSub, ↓reduceIte, addWithCarry64_res_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
    have := a.isLt; have := b.isLt; omega
  have hadd_sub : ∀ a b c : BitVec 64, a + b - c = a + (b - c) := fun a b c => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have := a.isLt; have := b.isLt; have := c.isLt; omega
  have hsub_same : ∀ a b c : BitVec 64, (a + b) - (a + c) = b - c := fun a b c => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have := a.isLt; have := b.isLt; have := c.isLt; omega
  unfold partialAddSub64Tag at htag
  cases t1 with
  | conc =>
    rw [show xRe = xSh from h1]
    cases t2 with
    | conc =>
      rw [show yRe = ySh from h2]
      injection htag with htag; subst htag
      exact ⟨rfl, fun _ => rfl⟩
    | relPtr id off =>
      rcases h2 with ⟨hid, rfl, rfl⟩
      cases op with
      | ADD =>
        have htag' : some (RegTag.relPtr id (off + xSh)) = some resTag := htag
        injection htag' with htag'; subst htag'
        refine ⟨?_, fun h => nomatch h⟩
        rw [heval_add, heval_add]
        refine ⟨hid, ?_, ?_⟩ <;>
          (rw [BitVec.add_comm xSh _, BitVec.add_assoc])
      | ADDS =>
        change (if (relPtrInUserRange off && decide (xSh.toNat ≤ 4096)) = true then
            some (RegTag.relPtr id (off + xSh)) else none) = some resTag at htag
        split at htag
        · rename_i hcond
          injection htag with htag; subst htag
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hsh_lo, hsh_hi, hre_lo, hre_hi, _, _⟩ := relPtr_in_safe_interval hm hid hcond.1
          have hfl := (evalAddSub64_flags_eq_of_safe_range (y := xSh) hsh_lo hsh_hi hre_lo hre_hi).1 hcond.2
          have hcomm : ∀ a b : BitVec 64,
              (evalAddSub .W64 .ADDS a b none).2 = (evalAddSub .W64 .ADDS b a none).2 := by
            intro a b; simp only [evalAddSub, AddWithCarry64, Bool.false_eq_true, ↓reduceIte]
            simp only [BitVec.add_comm (b.zeroExtend 65) (a.zeroExtend 65),
              BitVec.add_comm (b.signExtend 65) (a.signExtend 65)]
          refine ⟨?_, fun _ => by rw [hcomm xSh _, hcomm xSh _]; exact hfl⟩
          rw [heval_adds, heval_adds]
          refine ⟨hid, ?_, ?_⟩ <;>
            (rw [BitVec.add_comm xSh _, BitVec.add_assoc])
        · nomatch htag
      | SUB => cases htag
      | SUBS =>
        change (if (xSh == 0#64 && relPtrInUserRange off) = true then some RegTag.unknown else none) =
          some resTag at htag
        split at htag
        · rename_i hcond
          injection htag with htag; subst htag
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨hx0, hoff⟩
          subst hx0
          obtain ⟨hsh_lo, hsh_hi, hre_lo, hre_hi, _, _⟩ := relPtr_in_safe_interval hm hid hoff
          exact ⟨trivial, fun _ => (evalAddSub64_flags_eq_of_safe_range (y := 0#64) hsh_lo hsh_hi hre_lo hre_hi).2.2⟩
        · nomatch htag
    | unknown | bytes _ =>
      dsimp only at htag
      cases op with
      | ADD =>
        simp only [AddSubOp.setsFlags, Bool.not_false, ↓reduceIte] at htag
        split at htag
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1.2
        · split at htag
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            injection htag with htag; subst htag
            rw [hc.2, heval_add, heval_add, BitVec.zero_add, BitVec.zero_add]
            exact ⟨h2, fun h => nomatch h⟩
          · split at htag
            · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1.2
            · nomatch htag
      | SUB =>
        simp only [AddSubOp.setsFlags, Bool.not_false, ↓reduceIte] at htag
        split at htag
        · rename_i hc; simp only [Bool.and_eq_true] at hc; cases hc.1.1
        · split at htag
          · rename_i hc; simp only [Bool.and_eq_true] at hc; cases hc.1.1
          · split at htag
            · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1.2
            · nomatch htag
      | ADDS | SUBS =>
        simp only [AddSubOp.setsFlags, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htag
        nomatch htag
  | relPtr id1 off1 =>
    rcases h1 with ⟨hid1, rfl, rfl⟩
    cases t2 with
    | conc =>
      rw [show yRe = ySh from h2]
      cases op with
      | ADD =>
        have htag' : some (RegTag.relPtr id1 (off1 + ySh)) = some resTag := htag
        injection htag' with htag'; subst htag'
        rw [heval_add, heval_add]
        exact ⟨⟨hid1, BitVec.add_assoc _ _ _, BitVec.add_assoc _ _ _⟩, fun h => nomatch h⟩
      | SUB =>
        have htag' : some (RegTag.relPtr id1 (off1 - ySh)) = some resTag := htag
        injection htag' with htag'; subst htag'
        rw [heval_sub, heval_sub]
        exact ⟨⟨hid1, hadd_sub _ _ _, hadd_sub _ _ _⟩, fun h => nomatch h⟩
      | ADDS =>
        change (if (!relPtrInUserRange off1) = true then none else
          if decide (ySh.toNat ≤ 4096) = true then some (RegTag.relPtr id1 (off1 + ySh)) else none) =
          some resTag at htag
        split at htag
        · nomatch htag
        · rename_i hoff
          have hoff' : relPtrInUserRange off1 = true := by
            cases hr : relPtrInUserRange off1 <;> simp [hr] at hoff ⊢
          split at htag
          · rename_i hy
            injection htag with htag; subst htag
            have hy' : ySh.toNat ≤ 4096 := of_decide_eq_true hy
            obtain ⟨hsh_lo, hsh_hi, hre_lo, hre_hi, _, _⟩ := relPtr_in_safe_interval hm hid1 hoff'
            rw [heval_adds, heval_adds]
            exact ⟨⟨hid1, BitVec.add_assoc _ _ _, BitVec.add_assoc _ _ _⟩,
              fun _ => (evalAddSub64_flags_eq_of_safe_range (y := ySh) hsh_lo hsh_hi hre_lo hre_hi).1 hy'⟩
          · nomatch htag
      | SUBS =>
        change (if (!relPtrInUserRange off1) = true then none else
          if (decide (ySh.toNat < MMAP_MIN_ADDR) || decide (2 ^ 64 - 4096 ≤ ySh.toNat)) = true then
            some (RegTag.relPtr id1 (off1 - ySh)) else none) = some resTag at htag
        split at htag
        · nomatch htag
        · rename_i hoff
          have hoff' : relPtrInUserRange off1 = true := by
            cases hr : relPtrInUserRange off1 <;> simp [hr] at hoff ⊢
          split at htag
          · rename_i hy
            injection htag with htag; subst htag
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hy
            obtain ⟨hsh_lo, hsh_hi, hre_lo, hre_hi, _, _⟩ := relPtr_in_safe_interval hm hid1 hoff'
            rw [heval_subs, heval_subs]
            exact ⟨⟨hid1, hadd_sub _ _ _, hadd_sub _ _ _⟩,
              fun _ => (evalAddSub64_flags_eq_of_safe_range (y := ySh) hsh_lo hsh_hi hre_lo hre_hi).2.1 hy⟩
          · nomatch htag
    | relPtr id2 off2 =>
      rcases h2 with ⟨hid2, rfl, rfl⟩
      cases op with
      | ADD | ADDS => cases htag
      | SUB =>
        change (if (id1 == id2) = true then some RegTag.conc else none) = some resTag at htag
        split at htag
        · rename_i hid_eq
          have hid_eq' : id1 = id2 := eq_of_beq hid_eq
          subst hid_eq'
          injection htag with htag; subst htag
          rw [heval_sub, heval_sub, hsub_same, hsub_same]
          exact ⟨rfl, fun h => nomatch h⟩
        · nomatch htag
      | SUBS =>
        change (if (id1 == id2) = true then
          if (relPtrInUserRange off1 && relPtrInUserRange off2) = true then some RegTag.conc else none
          else none) = some resTag at htag
        split at htag
        · rename_i hid_eq
          have hid_eq' : id1 = id2 := eq_of_beq hid_eq
          subst hid_eq'
          split at htag
          · rename_i hrng
            injection htag with htag; subst htag
            simp only [Bool.and_eq_true] at hrng
            obtain ⟨_, hsh1_hi, _, hre1_hi, hsh1_eq, hre1_eq⟩ := relPtr_in_safe_interval hm hid1 hrng.1
            obtain ⟨_, hsh2_hi, _, hre2_hi, hsh2_eq, hre2_eq⟩ := relPtr_in_safe_interval hm hid1 hrng.2
            have heq := evalAddSub64_sameBase_subs_eq hsh1_eq hsh2_eq hre1_eq hre2_eq
              (by omega) (by omega) (by omega) (by omega)
            rw [heval_subs, heval_subs, hsub_same, hsub_same]
            exact ⟨rfl, fun _ => congrArg Prod.snd heq⟩
          · nomatch htag
        · nomatch htag
    | unknown | bytes _ =>
      dsimp only at htag
      cases op with
      | ADD | SUB =>
        simp only [AddSubOp.setsFlags, Bool.not_false, ↓reduceIte] at htag
        split at htag
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1.2
        · split at htag
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1.2
          · split at htag
            · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1.2
            · nomatch htag
      | ADDS | SUBS =>
        simp only [AddSubOp.setsFlags, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htag
        nomatch htag
  | unknown | bytes _ =>
    dsimp only at htag
    cases op with
    | ADD =>
      simp only [AddSubOp.setsFlags, Bool.not_false, ↓reduceIte] at htag
      split at htag
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨_, ht2⟩, hy0⟩
        subst ht2 hy0
        rw [show yRe = 0#64 from h2]
        injection htag with htag; subst htag
        rw [heval_add, heval_add, BitVec.add_zero, BitVec.add_zero]
        exact ⟨h1, fun h => nomatch h⟩
      · split at htag
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; cases hc.1.2
        · split at htag
          · rename_i hc; simp only [Bool.and_eq_true] at hc; cases hc.1.1
          · nomatch htag
    | SUB =>
      simp only [AddSubOp.setsFlags, Bool.not_false, ↓reduceIte] at htag
      split at htag
      · rename_i hc; simp only [Bool.and_eq_true] at hc; cases hc.1.1
      · split at htag
        · rename_i hc; simp only [Bool.and_eq_true] at hc; cases hc.1.1
        · split at htag
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rcases hc with ⟨⟨_, ht2⟩, hy0⟩
            subst ht2 hy0
            rw [show yRe = 0#64 from h2]
            injection htag with htag; subst htag
            rw [heval_sub, heval_sub, BitVec.sub_zero, BitVec.sub_zero]
            exact ⟨h1, fun h => nomatch h⟩
          · nomatch htag
    | ADDS | SUBS =>
      simp only [AddSubOp.setsFlags, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htag
      nomatch htag

theorem byteWiseAndMask_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {bs : ByteTag8} {xSh xRe mask : BitVec 64}
    (h : ∀ j < 8, ByteTag.Agrees ρ ps.mmaps.length (xSh.extractLsb' (8 * j) 8)
      (xRe.extractLsb' (8 * j) 8) (bs.get j)) :
    ∀ j < 8, ByteTag.Agrees ρ ps.mmaps.length
      ((xSh &&& mask).extractLsb' (8 * j) 8) ((xRe &&& mask).extractLsb' (8 * j) 8)
      ((byteWiseAndMask bs mask).get j) := by
  have hex_and : ∀ (a b : BitVec 64) (j : Nat),
      (a &&& b).extractLsb' (8 * j) 8 = a.extractLsb' (8 * j) 8 &&& b.extractLsb' (8 * j) 8 := by
    intro a b j; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_and]
  have hbyte : ∀ j < 8,
      ByteTag.Agrees ρ ps.mmaps.length
        (xSh.extractLsb' (8 * j) 8 &&& mask.extractLsb' (8 * j) 8)
        (xRe.extractLsb' (8 * j) 8 &&& mask.extractLsb' (8 * j) 8)
        (let mj := mask.extractLsb' (8 * j) 8
         if mj == 0#8 then .conc
         else if mj == 0xff#8 then bs.get j
         else
           match bs.get j with
           | .conc => .conc
           | .relByte _ idx _ =>
             if idx == 0 then .conc
             else if idx == 1 && (mj &&& 0xf0#8) == 0#8 then .conc
             else .unknown
           | .unknown => .unknown) := by
    intro j hj
    dsimp only
    set mj := mask.extractLsb' (8 * j) 8
    by_cases h0 : (mj == 0#8) = true
    · have h0' : mj = 0#8 := eq_of_beq h0
      simp only [h0, ↓reduceIte]; rw [h0']; simp only [ByteTag.Agrees, BitVec.and_zero]
    · simp only [Bool.eq_false_iff.mpr h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hff : (mj == 0xff#8) = true
      · have hff' : mj = 0xff#8 := eq_of_beq hff
        have hall1 : ∀ v : BitVec 8, v &&& 0xff#8 = v := fun v => by
          simpa [show (0xff#8 : BitVec 8) = BitVec.allOnes 8 by rfl] using BitVec.and_allOnes (x := v)
        simp only [hff, ↓reduceIte]; rw [hff', hall1, hall1]
        exact h j hj
      · simp only [Bool.eq_false_iff.mpr hff, Bool.false_eq_true, ↓reduceIte]
        have hja := h j hj
        cases ht : bs.get j with
        | conc =>
          rw [ht] at hja; simp only [ByteTag.Agrees] at hja ⊢; rw [hja]
        | unknown => trivial
        | relByte id idx off =>
          rw [ht] at hja
          rcases hja with ⟨hid, _, hsh_eq, hre_eq⟩
          obtain ⟨_, hre_al, _, hcnt⟩ := mmap_bounds_of_lt hm hid
          have hsh_al := (shadowBaseOfId_props hcnt).2.2.2
          by_cases hidx0 : (idx == 0) = true
          · have hidx0' : idx = 0 := eq_of_beq hidx0
            subst hidx0'
            simp only [hidx0, ↓reduceIte, ByteTag.Agrees]
            rw [hsh_eq, hre_eq]
            congr 1
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.mul_zero,
              Nat.zero_add]
            rw [bv64_add_getLsbD_lt12 hsh_al (by omega), bv64_add_getLsbD_lt12 hre_al (by omega)]
          · simp only [Bool.eq_false_iff.mpr hidx0, Bool.false_eq_true, ↓reduceIte]
            by_cases hidx1 : (idx == 1 && (mj &&& 0xf0#8) == 0#8) = true
            · simp only [hidx1, ↓reduceIte, ByteTag.Agrees]
              simp only [Bool.and_eq_true, beq_iff_eq] at hidx1
              rcases hidx1 with ⟨rfl, hmj_hi⟩
              rw [hsh_eq, hre_eq]
              apply BitVec.eq_of_getLsbD_eq; intro k hk
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', hk, decide_true,
                Bool.true_and]
              by_cases hk4 : k < 4
              · rw [bv64_add_getLsbD_lt12 hsh_al (by omega),
                    bv64_add_getLsbD_lt12 hre_al (by omega)]
              · have hmj0 : mj.getLsbD k = false := by
                  have hk_bit := congrArg (fun x : BitVec 8 => x.getLsbD k) hmj_hi
                  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hk_bit
                  have hf0 : (0xf0#8 : BitVec 8).getLsbD k = true := by
                    match k, hk, hk4 with | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => decide
                  rw [hf0, Bool.and_true] at hk_bit; exact hk_bit
                simp [hmj0]
            · simp only [Bool.eq_false_iff.mpr hidx1, Bool.false_eq_true, ↓reduceIte]; trivial
  intro j hj
  rw [hex_and xSh mask j, hex_and xRe mask j]
  unfold byteWiseAndMask
  match j, hj with
  | 0, _ => exact hbyte 0 (by omega) | 1, _ => exact hbyte 1 (by omega)
  | 2, _ => exact hbyte 2 (by omega) | 3, _ => exact hbyte 3 (by omega)
  | 4, _ => exact hbyte 4 (by omega) | 5, _ => exact hbyte 5 (by omega)
  | 6, _ => exact hbyte 6 (by omega) | 7, _ => exact hbyte 7 (by omega)

theorem byteWiseOrr_sound {ρ : Nat → BitVec 64} {n : Nat}
    {bs1 bs2 : ByteTag8} {xSh xRe ySh yRe : BitVec 64}
    (h1 : ∀ j < 8, ByteTag.Agrees ρ n (xSh.extractLsb' (8 * j) 8)
      (xRe.extractLsb' (8 * j) 8) (bs1.get j))
    (h2 : ∀ j < 8, ByteTag.Agrees ρ n (ySh.extractLsb' (8 * j) 8)
      (yRe.extractLsb' (8 * j) 8) (bs2.get j)) :
    ∀ j < 8, ByteTag.Agrees ρ n
      ((xSh ||| ySh).extractLsb' (8 * j) 8) ((xRe ||| yRe).extractLsb' (8 * j) 8)
      ((byteWiseOrr bs1 xSh bs2 ySh).get j) := by
  have hex_or : ∀ (a b : BitVec 64) (j : Nat),
      (a ||| b).extractLsb' (8 * j) 8 = a.extractLsb' (8 * j) 8 ||| b.extractLsb' (8 * j) 8 := by
    intro a b j; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_or]
  have hor_ff_l : ∀ v : BitVec 8, 0xff#8 ||| v = 0xff#8 := fun v => by
    simpa [show (0xff#8 : BitVec 8) = BitVec.allOnes 8 by rfl] using BitVec.allOnes_or (x := v)
  have hor_ff_r : ∀ v : BitVec 8, v ||| 0xff#8 = 0xff#8 := fun v => by
    simpa [show (0xff#8 : BitVec 8) = BitVec.allOnes 8 by rfl] using BitVec.or_allOnes (x := v)
  have hbyte : ∀ j < 8,
      ByteTag.Agrees ρ n
        (xSh.extractLsb' (8 * j) 8 ||| ySh.extractLsb' (8 * j) 8)
        (xRe.extractLsb' (8 * j) 8 ||| yRe.extractLsb' (8 * j) 8)
        (let b1 := xSh.extractLsb' (8 * j) 8
         let b2 := ySh.extractLsb' (8 * j) 8
         if bs1.get j == .conc && b1 == 0#8 then bs2.get j
         else if bs2.get j == .conc && b2 == 0#8 then bs1.get j
         else if (bs1.get j == .conc && b1 == 0xff#8) || (bs2.get j == .conc && b2 == 0xff#8) then .conc
         else if bs1.get j == .conc && bs2.get j == .conc then .conc
         else .unknown) := by
    intro j hj
    dsimp only
    have ha1 := h1 j hj; have ha2 := h2 j hj
    split
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.1] at ha1; simp only [ByteTag.Agrees] at ha1
      rw [ha1, hc.2, BitVec.zero_or, BitVec.zero_or]; exact ha2
    · split
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [hc.1] at ha2; simp only [ByteTag.Agrees] at ha2
        rw [ha2, hc.2, BitVec.or_zero, BitVec.or_zero]; exact ha1
      · split
        · rename_i hc; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          simp only [ByteTag.Agrees]
          rcases hc with ⟨ht1, hb1⟩ | ⟨ht2, hb2⟩
          · rw [ht1] at ha1; simp only [ByteTag.Agrees] at ha1
            rw [ha1, hb1, hor_ff_l, hor_ff_l]
          · rw [ht2] at ha2; simp only [ByteTag.Agrees] at ha2
            rw [ha2, hb2, hor_ff_r, hor_ff_r]
        · split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rw [hc.1] at ha1; rw [hc.2] at ha2
            simp only [ByteTag.Agrees] at ha1 ha2 ⊢
            rw [ha1, ha2]
          · trivial
  intro j hj
  rw [hex_or xSh ySh j, hex_or xRe yRe j]
  unfold byteWiseOrr
  match j, hj with
  | 0, _ => exact hbyte 0 (by omega) | 1, _ => exact hbyte 1 (by omega)
  | 2, _ => exact hbyte 2 (by omega) | 3, _ => exact hbyte 3 (by omega)
  | 4, _ => exact hbyte 4 (by omega) | 5, _ => exact hbyte 5 (by omega)
  | 6, _ => exact hbyte 6 (by omega) | 7, _ => exact hbyte 7 (by omega)

theorem partialAnd64Tag_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {sf : Bool} {t resTag : RegTag} {xSh xRe mask : BitVec 64}
    (h : RegTag.Agrees ρ ps.mmaps.length xSh xRe t)
    (htag : partialAnd64Tag sf t mask = some resTag) :
    RegTag.Agrees ρ ps.mmaps.length (xSh &&& mask) (xRe &&& mask) resTag ∧
    (sf = true →
      ((xSh &&& mask).msb = (xRe &&& mask).msb ∧
       ((xSh &&& mask) == 0#64) = ((xRe &&& mask) == 0#64))) := by
  have hmsb_lt : ∀ v : BitVec 64, v.toNat < 2 ^ 63 → v.msb = false := fun v hv => by
    rw [bv_msb_eq_decide (w := 64) (by omega), decide_eq_false (by omega)]
  unfold partialAnd64Tag at htag
  cases t with
  | conc =>
    injection htag with htag; subst htag
    rw [show xRe = xSh from h]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | relPtr id off =>
    rcases h with ⟨hid, rfl, rfl⟩
    obtain ⟨_, hre_al, _, hcnt⟩ := mmap_bounds_of_lt hm hid
    have hsh_al := (shadowBaseOfId_props hcnt).2.2.2
    by_cases hm0 : (mask == 0#64) = true
    · simp only [hm0, ↓reduceIte, Option.some.injEq] at htag; subst htag
      have hm0' : mask = 0#64 := eq_of_beq hm0; subst hm0'
      simp [BitVec.and_zero, RegTag.Agrees]
    · simp only [Bool.eq_false_iff.mpr hm0, Bool.false_eq_true, ↓reduceIte] at htag
      by_cases hm1 : (mask == ~~~0#64) = true
      · simp only [hm1, ↓reduceIte] at htag
        have hm1' : mask = ~~~0#64 := eq_of_beq hm1; subst hm1'
        have hand1 : ∀ v : BitVec 64, v &&& ~~~0#64 = v := fun v => by
          simpa [show (~~~0#64 : BitVec 64) = BitVec.allOnes 64 by rfl] using BitVec.and_allOnes (x := v)
        split at htag
        · rename_i hok
          injection htag with htag; subst htag
          rw [hand1, hand1]
          refine ⟨⟨hid, rfl, rfl⟩, fun hsf => ?_⟩
          simp only [hsf, Bool.not_true, Bool.false_or] at hok
          obtain ⟨hsh_lo, hsh_hi, hre_lo, hre_hi, _, _⟩ := relPtr_in_safe_interval hm hid hok
          unfold MMAP_MIN_ADDR at *
          have hza : (shadowBaseOfId id + off == 0#64) = false := beq_false_of_ne (fun hz => by
            have := congrArg BitVec.toNat hz; rw [BitVec.toNat_zero] at this; omega)
          have hzb : (ρ id + off == 0#64) = false := beq_false_of_ne (fun hz => by
            have := congrArg BitVec.toNat hz; rw [BitVec.toNat_zero] at this; omega)
          exact ⟨by rw [hmsb_lt _ (by omega), hmsb_lt _ (by omega)], by rw [hza, hzb]⟩
        · nomatch htag
      · simp only [Bool.eq_false_iff.mpr hm1, Bool.false_eq_true, ↓reduceIte] at htag
        by_cases hlo12 : decide (mask.toNat ≤ 0xfff) = true
        · simp only [hlo12, ↓reduceIte, Option.some.injEq] at htag; subst htag
          have hlo12' : mask.toNat ≤ 0xfff := of_decide_eq_true hlo12
          have heq : (shadowBaseOfId id + off) &&& mask = (ρ id + off) &&& mask := by
            rw [bv64_add_and_low12 hsh_al hlo12', bv64_add_and_low12 hre_al hlo12']
          rw [heq]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
        · simp only [Bool.eq_false_iff.mpr hlo12, Bool.false_eq_true, ↓reduceIte] at htag
          by_cases hhi52 : ((mask ||| 0xfff#64) == ~~~0#64) = true
          · simp only [hhi52, ↓reduceIte] at htag
            have hhi52' : (mask ||| 0xfff#64) = ~~~0#64 := eq_of_beq hhi52
            split at htag
            · rename_i hok
              injection htag with htag; subst htag
              rw [bv64_add_and_hi52 hsh_al hhi52', bv64_add_and_hi52 hre_al hhi52']
              refine ⟨⟨hid, rfl, rfl⟩, fun hsf => ?_⟩
              simp only [hsf, Bool.not_true, Bool.false_or] at hok
              have hoff_le : (off &&& mask).toNat ≤ off.toNat := by
                rw [BitVec.toNat_and]; exact Nat.and_le_left
              have hoff' : relPtrInUserRange (off &&& mask) = true := by
                simp only [relPtrInUserRange, decide_eq_true_eq] at hok ⊢; omega
              obtain ⟨hsh_lo, hsh_hi, hre_lo, hre_hi, _, _⟩ := relPtr_in_safe_interval hm hid hoff'
              unfold MMAP_MIN_ADDR at *
              have hza : (shadowBaseOfId id + (off &&& mask) == 0#64) = false := beq_false_of_ne (fun hz => by
                have := congrArg BitVec.toNat hz; rw [BitVec.toNat_zero] at this; omega)
              have hzb : (ρ id + (off &&& mask) == 0#64) = false := beq_false_of_ne (fun hz => by
                have := congrArg BitVec.toNat hz; rw [BitVec.toNat_zero] at this; omega)
              exact ⟨by rw [hmsb_lt _ (by omega), hmsb_lt _ (by omega)], by rw [hza, hzb]⟩
            · nomatch htag
          · simp only [Bool.eq_false_iff.mpr hhi52, Bool.false_eq_true, ↓reduceIte] at htag
            split at htag
            · rename_i hnsf
              injection htag with htag; subst htag
              refine ⟨regTag_ofByteTag8_agrees
                (byteWiseAndMask_sound hm (regTag_toByteTag8_agrees ⟨hid, rfl, rfl⟩)), fun hsf => ?_⟩
              rw [hsf] at hnsf; nomatch hnsf
            · nomatch htag
  | bytes bs =>
    dsimp only at htag
    split at htag
    · rename_i hok
      injection htag with htag; subst htag
      have hag := regTag_ofByteTag8_agrees (byteWiseAndMask_sound hm (mask := mask) h)
      refine ⟨hag, fun hsf => ?_⟩
      simp only [hsf, Bool.not_true, Bool.false_or, beq_iff_eq] at hok
      rw [hok] at hag; simp only [RegTag.Agrees] at hag
      rw [hag]; exact ⟨rfl, rfl⟩
    · nomatch htag
  | unknown =>
    by_cases hm0 : (mask == 0#64) = true
    · simp only [hm0, ↓reduceIte, Option.some.injEq] at htag; subst htag
      have hm0' : mask = 0#64 := eq_of_beq hm0; subst hm0'
      simp [BitVec.and_zero, RegTag.Agrees]
    · simp only [Bool.eq_false_iff.mpr hm0, Bool.false_eq_true, ↓reduceIte] at htag
      split at htag
      · rename_i hnsf
        injection htag with htag; subst htag
        have hu : ∀ j < 8, ByteTag.Agrees ρ ps.mmaps.length (xSh.extractLsb' (8 * j) 8)
            (xRe.extractLsb' (8 * j) 8) (ByteTag8.allUnknown.get j) :=
          regTag_toByteTag8_agrees (t := .unknown) trivial
        refine ⟨regTag_ofByteTag8_agrees (byteWiseAndMask_sound hm hu), fun hsf => ?_⟩
        rw [hsf] at hnsf; nomatch hnsf
      · nomatch htag

theorem partialLogical64Tag_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {op : LogicalOp}
    {t1 t2 resTag : RegTag} {xSh xRe ySh yRe : BitVec 64} {sameRegZero : Bool}
    (h1 : RegTag.Agrees ρ ps.mmaps.length xSh xRe t1)
    (h2 : RegTag.Agrees ρ ps.mmaps.length ySh yRe t2)
    (hsame : sameRegZero = true → xSh = ySh ∧ xRe = yRe)
    (htag : partialLogical64Tag op t1 xSh t2 ySh sameRegZero = some resTag)
    (pSh pRe : PState) :
    let (rSh, fSh) := evalLogical .W64 op xSh ySh pSh
    let (rRe, fRe) := evalLogical .W64 op xRe yRe pRe
    RegTag.Agrees ρ ps.mmaps.length rSh rRe resTag ∧
    ((op == .ANDS || op == .BICS) = true → fSh = fRe) := by
  unfold partialLogical64Tag at htag
  by_cases hcc : (t1 == .conc && t2 == .conc) = true
  · simp only [hcc, ↓reduceIte, Option.some.injEq] at htag; subst htag
    simp only [Bool.and_eq_true, beq_iff_eq] at hcc
    rcases hcc with ⟨rfl, rfl⟩
    rw [show xRe = xSh from h1, show yRe = ySh from h2]
    cases op <;> simp [evalLogical, RegTag.Agrees]
  · simp only [Bool.eq_false_iff.mpr hcc, Bool.false_eq_true, ↓reduceIte] at htag
    by_cases hsr : (sameRegZero && (op == .EOR || op == .BIC || op == .BICS)) = true
    · simp only [hsr, ↓reduceIte, Option.some.injEq] at htag; subst htag
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hsr
      obtain ⟨rfl, rfl⟩ := hsame hsr.1
      have hbic : ∀ v : BitVec 64, v &&& ~~~v = 0#64 := BitVec.and_not_self
      have hop := hsr.2
      cases op with
      | EOR => simp [evalLogical, RegTag.Agrees]
      | BIC => simp [evalLogical, hbic, RegTag.Agrees]
      | BICS => simp [evalLogical, hbic, RegTag.Agrees]
      | AND | ORR | ORN | EON | ANDS => rcases hop with (h | h) | h <;> cases h
    · simp only [Bool.eq_false_iff.mpr hsr, Bool.false_eq_true, ↓reduceIte] at htag
      cases op with
      | AND =>
        dsimp only at htag
        split at htag
        · rename_i ht2; have ht2' : t2 = .conc := eq_of_beq ht2; subst ht2'
          rw [show yRe = ySh from h2]
          have ha := (partialAnd64Tag_sound hm h1 htag).1
          exact ⟨by simpa [evalLogical] using ha, fun h => nomatch h⟩
        · split at htag
          · rename_i ht1; have ht1' : t1 = .conc := eq_of_beq ht1; subst ht1'
            rw [show xRe = xSh from h1]
            have ha := (partialAnd64Tag_sound hm h2 htag).1
            rw [BitVec.and_comm ySh xSh, BitVec.and_comm yRe xSh] at ha
            exact ⟨by simpa [evalLogical] using ha, fun h => nomatch h⟩
          · nomatch htag
      | ANDS =>
        dsimp only at htag
        split at htag
        · rename_i ht2; have ht2' : t2 = .conc := eq_of_beq ht2; subst ht2'
          rw [show yRe = ySh from h2]
          obtain ⟨ha, hfl⟩ := partialAnd64Tag_sound hm h1 htag
          obtain ⟨hmsb, hze⟩ := hfl rfl
          exact ⟨by simpa [evalLogical] using ha, fun _ => by simp [hmsb, hze]⟩
        · split at htag
          · rename_i ht1; have ht1' : t1 = .conc := eq_of_beq ht1; subst ht1'
            rw [show xRe = xSh from h1]
            obtain ⟨ha, hfl⟩ := partialAnd64Tag_sound hm h2 htag
            obtain ⟨hmsb, hze⟩ := hfl rfl
            rw [BitVec.and_comm ySh xSh, BitVec.and_comm yRe xSh] at ha hmsb hze
            exact ⟨by simpa [evalLogical] using ha, fun _ => by simp [hmsb, hze]⟩
          · nomatch htag
      | BIC =>
        dsimp only at htag
        split at htag
        · rename_i ht2; have ht2' : t2 = .conc := eq_of_beq ht2; subst ht2'
          rw [show yRe = ySh from h2]
          have ha := (partialAnd64Tag_sound hm h1 htag).1
          exact ⟨by simpa [evalLogical] using ha, fun h => nomatch h⟩
        · nomatch htag
      | BICS =>
        dsimp only at htag
        split at htag
        · rename_i ht2; have ht2' : t2 = .conc := eq_of_beq ht2; subst ht2'
          rw [show yRe = ySh from h2]
          obtain ⟨ha, hfl⟩ := partialAnd64Tag_sound hm h1 htag
          obtain ⟨hmsb, hze⟩ := hfl rfl
          exact ⟨by simpa [evalLogical] using ha, fun _ => by simp [hmsb, hze]⟩
        · nomatch htag
      | ORR =>
        dsimp only at htag
        by_cases hz1 : (t1 == .conc && xSh == 0#64) = true
        · simp only [hz1, ↓reduceIte, Option.some.injEq] at htag; subst htag
          simp only [Bool.and_eq_true, beq_iff_eq] at hz1
          rcases hz1 with ⟨rfl, rfl⟩
          rw [show xRe = 0#64 from h1]
          exact ⟨by simpa [evalLogical] using h2, fun h => nomatch h⟩
        · simp only [Bool.eq_false_iff.mpr hz1, Bool.false_eq_true, ↓reduceIte] at htag
          by_cases hz2 : (t2 == .conc && ySh == 0#64) = true
          · simp only [hz2, ↓reduceIte, Option.some.injEq] at htag; subst htag
            simp only [Bool.and_eq_true, beq_iff_eq] at hz2
            rcases hz2 with ⟨rfl, rfl⟩
            rw [show yRe = 0#64 from h2]
            exact ⟨by simpa [evalLogical] using h1, fun h => nomatch h⟩
          · simp only [Bool.eq_false_iff.mpr hz2, Bool.false_eq_true, ↓reduceIte] at htag
            have hb1 := regTag_toByteTag8_agrees h1
            have hb2 := regTag_toByteTag8_agrees h2
            cases t1 with
            | relPtr id off =>
              cases t2 with
              | conc =>
                dsimp only at htag
                have hyRe : yRe = ySh := h2
                rw [hyRe] at hb2 ⊢
                split at htag
                · rename_i hlo; injection htag with htag; subst htag
                  rcases h1 with ⟨hid, rfl, rfl⟩
                  obtain ⟨_, hre_al, _, hcnt⟩ := mmap_bounds_of_lt hm hid
                  have hsh_al := (shadowBaseOfId_props hcnt).2.2.2
                  have hlo' : ySh.toNat ≤ 0xfff := of_decide_eq_true hlo
                  exact ⟨by
                    simp only [RegTag.Agrees]
                    exact ⟨hid, bv64_add_or_low12 hsh_al hlo', bv64_add_or_low12 hre_al hlo'⟩,
                    fun h => nomatch h⟩
                · injection htag with htag; subst htag
                  exact ⟨by simpa [evalLogical, RegTag.toByteTag8] using
                    regTag_ofByteTag8_agrees (byteWiseOrr_sound hb1 hb2),
                    fun h => nomatch h⟩
              | _ =>
                injection htag with htag; subst htag
                exact ⟨by simpa [evalLogical] using regTag_ofByteTag8_agrees (byteWiseOrr_sound hb1 hb2),
                  fun h => nomatch h⟩
            | conc =>
              cases t2 with
              | relPtr id off =>
                dsimp only at htag
                have hxRe : xRe = xSh := h1
                rw [hxRe] at hb1 ⊢
                split at htag
                · rename_i hlo; injection htag with htag; subst htag
                  rcases h2 with ⟨hid, rfl, rfl⟩
                  obtain ⟨_, hre_al, _, hcnt⟩ := mmap_bounds_of_lt hm hid
                  have hsh_al := (shadowBaseOfId_props hcnt).2.2.2
                  have hlo' : xSh.toNat ≤ 0xfff := of_decide_eq_true hlo
                  exact ⟨by
                    simp only [RegTag.Agrees, BitVec.or_comm xSh _]
                    exact ⟨hid, bv64_add_or_low12 hsh_al hlo', bv64_add_or_low12 hre_al hlo'⟩,
                    fun h => nomatch h⟩
                · injection htag with htag; subst htag
                  exact ⟨by simpa [evalLogical, RegTag.toByteTag8] using
                    regTag_ofByteTag8_agrees (byteWiseOrr_sound hb1 hb2),
                    fun h => nomatch h⟩
              | _ =>
                injection htag with htag; subst htag
                exact ⟨by simpa [evalLogical] using regTag_ofByteTag8_agrees (byteWiseOrr_sound hb1 hb2),
                  fun h => nomatch h⟩
            | unknown | bytes _ =>
              injection htag with htag; subst htag
              exact ⟨by simpa [evalLogical] using regTag_ofByteTag8_agrees (byteWiseOrr_sound hb1 hb2),
                fun h => nomatch h⟩
      | ORN =>
        dsimp only at htag
        split at htag
        · rename_i ht2; have ht2' : t2 = .conc := eq_of_beq ht2; subst ht2'
          rw [show yRe = ySh from h2]
          by_cases hny : (~~~ySh == 0#64) = true
          · simp only [hny, ↓reduceIte, Option.some.injEq] at htag; subst htag
            have hny' : ~~~ySh = 0#64 := eq_of_beq hny
            exact ⟨by simpa [evalLogical, hny'] using h1, fun h => nomatch h⟩
          · simp only [Bool.eq_false_iff.mpr hny, Bool.false_eq_true, ↓reduceIte] at htag
            have hb1 := regTag_toByteTag8_agrees h1
            have hb2 : ∀ j < 8, ByteTag.Agrees ρ ps.mmaps.length
                ((~~~ySh).extractLsb' (8 * j) 8) ((~~~ySh).extractLsb' (8 * j) 8)
                (ByteTag8.allConc.get j) :=
              regTag_toByteTag8_agrees (t := .conc) rfl
            cases t1 with
            | relPtr id off =>
              dsimp only at htag
              split at htag
              · rename_i hlo; injection htag with htag; subst htag
                rcases h1 with ⟨hid, rfl, rfl⟩
                obtain ⟨_, hre_al, _, hcnt⟩ := mmap_bounds_of_lt hm hid
                have hsh_al := (shadowBaseOfId_props hcnt).2.2.2
                have hlo' : (~~~ySh).toNat ≤ 0xfff := of_decide_eq_true hlo
                exact ⟨by
                  simp only [RegTag.Agrees]
                  exact ⟨hid, bv64_add_or_low12 hsh_al hlo', bv64_add_or_low12 hre_al hlo'⟩,
                  fun h => nomatch h⟩
              · injection htag with htag; subst htag
                exact ⟨by simpa [evalLogical] using regTag_ofByteTag8_agrees (byteWiseOrr_sound hb1 hb2),
                  fun h => nomatch h⟩
            | _ =>
              injection htag with htag; subst htag
              exact ⟨by simpa [evalLogical] using regTag_ofByteTag8_agrees (byteWiseOrr_sound hb1 hb2),
                fun h => nomatch h⟩
        · nomatch htag
      | EOR | EON => nomatch htag

theorem partialLogical32Tag_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {op : LogicalOp}
    {t1 t2 resTag : RegTag} {xSh xRe ySh yRe : BitVec 64} {sameRegZero : Bool}
    (h1 : RegTag.Agrees ρ ps.mmaps.length xSh xRe t1)
    (h2 : RegTag.Agrees ρ ps.mmaps.length ySh yRe t2)
    (hsame : sameRegZero = true → xSh.truncate 32 = ySh.truncate 32 ∧ xRe.truncate 32 = yRe.truncate 32)
    (htag : partialLogical32Tag op t1 xSh t2 ySh sameRegZero = some resTag)
    (pSh pRe : PState) :
    let xSh32 := (xSh.truncate 32).zeroExtend 64
    let xRe32 := (xRe.truncate 32).zeroExtend 64
    let ySh32 := (ySh.truncate 32).zeroExtend 64
    let yRe32 := (yRe.truncate 32).zeroExtend 64
    let (rSh, fSh) := evalLogical .W32 op xSh32 ySh32 pSh
    let (rRe, fRe) := evalLogical .W32 op xRe32 yRe32 pRe
    RegTag.Agrees ρ ps.mmaps.length ((rSh.truncate 32).zeroExtend 64) ((rRe.truncate 32).zeroExtend 64) resTag ∧
    ((op == .ANDS || op == .BICS) = true → fSh = fRe) := by
  have htr32_idem : ∀ v : BitVec 64, (((v.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
      (v.truncate 32).zeroExtend 64 := fun v => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    cases decide (k < 32) <;> rfl
  have hand32_tr : ∀ a b : BitVec 64,
      ((((a.truncate 32).zeroExtend 64 &&& (b.truncate 32).zeroExtend 64).truncate 32).zeroExtend 64) =
      ((a.truncate 32).zeroExtend 64 &&& (b.truncate 32).zeroExtend 64) := fun a b => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hk32 : k < 32
    · simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        hk, hk32, decide_true, Bool.true_and]
    · simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        hk, hk32, decide_true, decide_false, Bool.true_and, Bool.false_and]
  have hlow4_eq : ∀ {a b : BitVec 64} {t : RegTag},
      RegTag.Agrees ρ ps.mmaps.length a b t →
      regTagLowBytesConc t 4 = true →
      (a.truncate 32).zeroExtend 64 = (b.truncate 32).zeroExtend 64 := by
    intro a b t hag hc
    congr 1
    exact bv64_truncate_eq_of_low_bytes (n := 4) (by omega)
      (regTagLowBytesConc_eq hag (by omega) hc)
  have hand_low12_32 : ∀ {B off mask : BitVec 64},
      B.toNat % PAGE_SIZE = 0 → mask.toNat ≤ 0xfff →
      ((B + off).truncate 32).zeroExtend 64 &&& mask =
        (off.truncate 32).zeroExtend 64 &&& mask := by
    intro B off mask hB hmlo
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_and]
    by_cases hk12 : k < 12
    · simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk, show k < 32 by omega,
        decide_true, Bool.true_and]
      rw [bv64_add_getLsbD_lt12 hB hk12]
    · have hm0 : mask.getLsbD k = false := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        have hge : 4096 ≤ 2 ^ k := by
          have : 4096 = 2 ^ 12 := by decide
          rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : mask.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [hm0]
  unfold partialLogical32Tag at htag
  dsimp only at htag
  by_cases hcc : (regTagLowBytesConc t1 4 && regTagLowBytesConc t2 4) = true
  · simp only [hcc, ↓reduceIte, Option.some.injEq] at htag; subst htag
    simp only [Bool.and_eq_true] at hcc
    rw [hlow4_eq h1 hcc.1, hlow4_eq h2 hcc.2]
    cases op <;> simp [evalLogical, RegTag.Agrees]
  · simp only [Bool.eq_false_iff.mpr hcc, Bool.false_eq_true, ↓reduceIte] at htag
    by_cases hsr : (sameRegZero && (op == .EOR || op == .BIC || op == .BICS)) = true
    · simp only [hsr, ↓reduceIte, Option.some.injEq] at htag; subst htag
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hsr
      obtain ⟨heqSh, heqRe⟩ := hsame hsr.1
      have hbic : ∀ v : BitVec 64, v &&& ~~~v = 0#64 := BitVec.and_not_self
      have hop := hsr.2
      cases op with
      | EOR => simp [evalLogical, heqSh, heqRe, RegTag.Agrees]
      | BIC => simp [evalLogical, heqSh, heqRe, hbic, RegTag.Agrees]
      | BICS => simp [evalLogical, heqSh, heqRe, hbic, RegTag.Agrees]
      | AND | ORR | ORN | EON | ANDS => rcases hop with (h | h) | h <;> cases h
    · simp only [Bool.eq_false_iff.mpr hsr, Bool.false_eq_true, ↓reduceIte] at htag
      cases op with
      | ORR =>
        dsimp only at htag
        by_cases hz1 : (regTagLowBytesConc t1 4 && (xSh.truncate 32).zeroExtend 64 == 0#64) = true
        · simp only [hz1, ↓reduceIte, Option.some.injEq] at htag; subst htag
          simp only [Bool.and_eq_true, beq_iff_eq] at hz1
          have hxRe0 : (xRe.truncate 32).zeroExtend 64 = 0#64 := by
            rw [← hlow4_eq h1 hz1.1, hz1.2]
          simp only [evalLogical, hz1.2, hxRe0, BitVec.zero_or, htr32_idem]
          exact ⟨regTag_trunc32_agrees h2, fun h => nomatch h⟩
        · simp only [Bool.eq_false_iff.mpr hz1, Bool.false_eq_true, ↓reduceIte] at htag
          by_cases hz2 : (regTagLowBytesConc t2 4 && (ySh.truncate 32).zeroExtend 64 == 0#64) = true
          · simp only [hz2, ↓reduceIte, Option.some.injEq] at htag; subst htag
            simp only [Bool.and_eq_true, beq_iff_eq] at hz2
            have hyRe0 : (yRe.truncate 32).zeroExtend 64 = 0#64 := by
              rw [← hlow4_eq h2 hz2.1, hz2.2]
            simp only [evalLogical, hz2.2, hyRe0, BitVec.or_zero, htr32_idem]
            exact ⟨regTag_trunc32_agrees h1, fun h => nomatch h⟩
          · simp only [Bool.eq_false_iff.mpr hz2, Bool.false_eq_true, ↓reduceIte] at htag
            nomatch htag
      | AND =>
        dsimp only at htag
        have hstep : ∀ {ta : RegTag} {aSh aRe b32 : BitVec 64},
            RegTag.Agrees ρ ps.mmaps.length aSh aRe ta →
            (match ta with
             | .relPtr _ _ => if decide (b32.toNat ≤ 0xfff) then some .conc else none
             | _ =>
               let res := RegTag.ofByteTag8 (byteWiseAndMask (regTagTrunc32 ta).toByteTag8 b32)
               if !false || res == .conc then some res else none) = some resTag →
            RegTag.Agrees ρ ps.mmaps.length
              ((aSh.truncate 32).zeroExtend 64 &&& b32)
              ((aRe.truncate 32).zeroExtend 64 &&& b32) resTag := by
          intro ta aSh aRe b32 ha hst
          cases ta with
          | relPtr id off =>
            dsimp only at hst
            split at hst
            · rename_i hlo; injection hst with hst; subst hst
              rcases ha with ⟨hid, rfl, rfl⟩
              obtain ⟨_, hre_al, _, hcnt⟩ := mmap_bounds_of_lt hm hid
              have hsh_al := (shadowBaseOfId_props hcnt).2.2.2
              have hlo' : b32.toNat ≤ 0xfff := of_decide_eq_true hlo
              exact ((hand_low12_32 hsh_al hlo').trans (hand_low12_32 hre_al hlo').symm).symm
            · nomatch hst
          | conc | unknown | bytes _ =>
            dsimp only at hst
            injection hst with hst; subst hst
            exact regTag_ofByteTag8_agrees
              (byteWiseAndMask_sound hm (regTag_toByteTag8_agrees (regTag_trunc32_agrees ha)))
        split at htag
        · rename_i hc2
          rw [← hlow4_eq h2 hc2]
          exact ⟨by simpa only [evalLogical, hand32_tr] using hstep h1 htag, fun h => nomatch h⟩
        · split at htag
          · rename_i hc1
            rw [← hlow4_eq h1 hc1]
            have hag := hstep h2 htag
            rw [BitVec.and_comm ((ySh.truncate 32).zeroExtend 64),
                BitVec.and_comm ((yRe.truncate 32).zeroExtend 64)] at hag
            exact ⟨by simpa only [evalLogical, hand32_tr] using hag, fun h => nomatch h⟩
          · nomatch htag
      | ANDS =>
        dsimp only at htag
        have hstep : ∀ {ta : RegTag} {aSh aRe b32 : BitVec 64},
            RegTag.Agrees ρ ps.mmaps.length aSh aRe ta →
            (match ta with
             | .relPtr _ _ => if decide (b32.toNat ≤ 0xfff) then some .conc else none
             | _ =>
               let res := RegTag.ofByteTag8 (byteWiseAndMask (regTagTrunc32 ta).toByteTag8 b32)
               if !true || res == .conc then some res else none) = some resTag →
            RegTag.Agrees ρ ps.mmaps.length
              ((aSh.truncate 32).zeroExtend 64 &&& b32)
              ((aRe.truncate 32).zeroExtend 64 &&& b32) resTag ∧
            ((aSh.truncate 32).zeroExtend 64 &&& b32) =
            ((aRe.truncate 32).zeroExtend 64 &&& b32) := by
          intro ta aSh aRe b32 ha hst
          cases ta with
          | relPtr id off =>
            dsimp only at hst
            split at hst
            · rename_i hlo; injection hst with hst; subst hst
              rcases ha with ⟨hid, rfl, rfl⟩
              obtain ⟨_, hre_al, _, hcnt⟩ := mmap_bounds_of_lt hm hid
              have hsh_al := (shadowBaseOfId_props hcnt).2.2.2
              have hlo' : b32.toNat ≤ 0xfff := of_decide_eq_true hlo
              have heq := (hand_low12_32 (off := off) hsh_al hlo').trans
                (hand_low12_32 (off := off) hre_al hlo').symm
              exact ⟨heq.symm, heq⟩
            · nomatch hst
          | conc | unknown | bytes _ =>
            dsimp only at hst
            split at hst
            · rename_i hok; injection hst with hst; subst hst
              have hag := regTag_ofByteTag8_agrees
                (byteWiseAndMask_sound hm (mask := b32) (regTag_toByteTag8_agrees (regTag_trunc32_agrees ha)))
              simp only [Bool.not_true, Bool.false_or, beq_iff_eq, regTagTrunc32] at hok
              refine ⟨hag, ?_⟩
              rw [hok] at hag; exact hag.symm
            · nomatch hst
        split at htag
        · rename_i hc2
          rw [← hlow4_eq h2 hc2]
          obtain ⟨hag, heq⟩ := hstep h1 htag
          exact ⟨by simpa only [evalLogical, hand32_tr] using hag, fun _ => by simp [heq]⟩
        · split at htag
          · rename_i hc1
            rw [← hlow4_eq h1 hc1]
            obtain ⟨hag, heq⟩ := hstep h2 htag
            rw [BitVec.and_comm ((ySh.truncate 32).zeroExtend 64),
                BitVec.and_comm ((yRe.truncate 32).zeroExtend 64)] at hag heq
            exact ⟨by simpa only [evalLogical, hand32_tr] using hag, fun _ => by simp [heq]⟩
          · nomatch htag
      | BIC =>
        dsimp only at htag
        split at htag
        · rename_i hc2
          rw [← hlow4_eq h2 hc2]
          set ny32 := ((~~~((ySh.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64
          have hbic_eq : ∀ v : BitVec 64,
              ((((v.truncate 32).zeroExtend 64 &&& ~~~((ySh.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64) =
              ((v.truncate 32).zeroExtend 64 &&& ny32) := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            by_cases hk32 : k < 32
            · simp only [ny32, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                BitVec.getLsbD_and, BitVec.getLsbD_not, hk, hk32, decide_true, Bool.true_and]
            · simp only [ny32, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                BitVec.getLsbD_and, BitVec.getLsbD_not, hk, hk32, decide_true, decide_false,
                Bool.true_and, Bool.false_and, Bool.and_false]
          have hbic_tr : ∀ v : BitVec 64,
              ((((v.truncate 32).zeroExtend 64 &&& ny32).truncate 32).zeroExtend 64) =
              ((v.truncate 32).zeroExtend 64 &&& ny32) := fun v => by
            rw [← hbic_eq v, htr32_idem]
          injection htag with htag; subst htag
          have hag := regTag_ofByteTag8_agrees
            (byteWiseAndMask_sound hm (mask := ny32) (regTag_toByteTag8_agrees (regTag_trunc32_agrees h1)))
          exact ⟨by simpa only [evalLogical, hbic_eq, hbic_tr, regTagTrunc32] using hag,
            fun h => nomatch h⟩
        · nomatch htag
      | BICS =>
        dsimp only at htag
        split at htag
        · rename_i hc2
          rw [← hlow4_eq h2 hc2]
          set ny32 := ((~~~((ySh.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64
          have hbic_eq : ∀ v : BitVec 64,
              ((((v.truncate 32).zeroExtend 64 &&& ~~~((ySh.truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64) =
              ((v.truncate 32).zeroExtend 64 &&& ny32) := fun v => by
            apply BitVec.eq_of_getLsbD_eq; intro k hk
            by_cases hk32 : k < 32
            · simp only [ny32, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                BitVec.getLsbD_and, BitVec.getLsbD_not, hk, hk32, decide_true, Bool.true_and]
            · simp only [ny32, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                BitVec.getLsbD_and, BitVec.getLsbD_not, hk, hk32, decide_true, decide_false,
                Bool.true_and, Bool.false_and, Bool.and_false]
          have hbic_tr : ∀ v : BitVec 64,
              ((((v.truncate 32).zeroExtend 64 &&& ny32).truncate 32).zeroExtend 64) =
              ((v.truncate 32).zeroExtend 64 &&& ny32) := fun v => by
            rw [← hbic_eq v, htr32_idem]
          split at htag
          · rename_i hok; injection htag with htag; subst htag
            have hag := regTag_ofByteTag8_agrees
              (byteWiseAndMask_sound hm (mask := ny32) (regTag_toByteTag8_agrees (regTag_trunc32_agrees h1)))
            refine ⟨by simpa only [evalLogical, hbic_eq, hbic_tr, regTagTrunc32] using hag, fun _ => ?_⟩
            have hok' : RegTag.ofByteTag8 (byteWiseAndMask t1.trunc32.toByteTag8 ny32) = .conc := by
              have hbe : (LogicalOp.BICS == LogicalOp.BICS) = true := rfl
              simp only [hbe, Bool.not_true, Bool.false_or, beq_iff_eq, regTagTrunc32] at hok
              exact hok
            rw [hok'] at hag; simp only [RegTag.Agrees] at hag
            have htr_eq : (((xSh.truncate 32).zeroExtend 64 &&&
                ~~~((ySh.truncate 32).zeroExtend 64)).truncate 32) =
                (((xRe.truncate 32).zeroExtend 64 &&&
                ~~~((ySh.truncate 32).zeroExtend 64)).truncate 32) := by
              have h64 := (hbic_eq xSh).trans (hag.symm.trans (hbic_eq xRe).symm)
              apply BitVec.eq_of_getLsbD_eq; intro k hk
              have hbit := congrArg (fun v : BitVec 64 => v.getLsbD k) h64
              simpa only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hk,
                show k < 64 by omega, decide_true, Bool.true_and] using hbit
            simp [htr_eq]
          · nomatch htag
        · nomatch htag
      | EOR | EON | ORN => nomatch htag

/-! ## 4. `ResolvedAddr` Memory Bijection, Read, and Write Soundness -/

/-- Validated resolution invariant connecting `ra : ResolvedAddr` to `ps` and `s.mem`. -/
@[expose] def resolvedAddrValid (ps : PartialFastState) (len : Nat) :
    ResolvedAddr → Prop
  | .static a => a.toNat + len ≤ USER_VA_LIMIT
  | .rel id sz off =>
      ∃ r ∈ ps.mmaps, r.id = id ∧ r.size = sz ∧ r.active = true ∧ off.toNat + len ≤ sz

theorem findMmap_mem {mmaps : List MmapRegion} {id : Nat} {r : MmapRegion}
    (h : findMmap mmaps id = some r) : r ∈ mmaps ∧ r.id = id := by
  unfold findMmap at h
  have hs := List.find?_some (p := fun r : MmapRegion => r.id == id) h
  exact ⟨List.mem_of_find?_eq_some h, eq_of_beq hs⟩

theorem resolvePtrVal_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (_hm : MemAgrees ρ ps m) {valSh valRe : BitVec 64} {tag : RegTag} {len : Nat} {ra : ResolvedAddr}
    (hag : RegTag.Agrees ρ ps.mmaps.length valSh valRe tag)
    (hres : ps.resolvePtrVal valSh tag len = some ra) :
    resolvedAddrValid ps len ra ∧ ra.shadowEa = valSh ∧ ra.realEa ρ = valRe := by
  unfold resolvePtrVal at hres
  cases tag with
  | conc =>
    dsimp only at hres
    split at hres
    · rename_i hbnd; injection hres with hres; subst hres
      exact ⟨show valSh.toNat + len ≤ USER_VA_LIMIT from of_decide_eq_true hbnd, rfl, hag.symm⟩
    · nomatch hres
  | relPtr id off =>
    dsimp only at hres
    rcases hag with ⟨_, rfl, rfl⟩
    cases hf : findMmap ps.mmaps id with
    | none => rw [hf] at hres; nomatch hres
    | some r =>
      rw [hf] at hres; dsimp only at hres
      split at hres
      · rename_i hcond; injection hres with hres; subst hres
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨hrmem, hrid⟩ := findMmap_mem hf
        exact ⟨⟨r, hrmem, hrid, rfl, hcond.1, hcond.2⟩, rfl, rfl⟩
      · nomatch hres
  | unknown | bytes _ => dsimp only at hres; nomatch hres

theorem resolvePtr_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {r : Reg} {len : Nat} {ra : ResolvedAddr}
    (hres : ps.resolvePtr r len = some ra) :
    resolvedAddrValid ps len ra ∧ ra.shadowEa = ps.fs.readReg64 r ∧ ra.realEa ρ = s.readReg64 r :=
  resolvePtrVal_sound h.mem (readReg64_agrees h r) hres

theorem resolveAddrMode_sound {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) {addr : AddrMode} {len : Nat} {ra : ResolvedAddr} {wb : PartialWriteback}
    (hres : ps.resolveAddrMode addr len = some (ra, wb)) :
    resolvedAddrValid ps len ra ∧
    ra.realEa ρ = (evalAddrMode s addr).1 ∧
    (match wb, (evalAddrMode s addr).2 with
     | none, none => True
     | some (r1, sh1, t1), some (r2, re2) =>
       r1 = r2 ∧ (r1 = .sp → t1 = .conc) ∧ RegTag.Agrees ρ ps.mmaps.length sh1 re2 t1
     | _, _ => False) := by
  unfold resolveAddrMode at hres
  cases addr with
  | Offset base off | UnscaledOffset base off =>
    dsimp only at hres
    have hb := readReg64_agrees h base
    cases ht : ps.getGprTag base with
    | conc =>
      rw [ht] at hres hb; dsimp only at hres; simp only [RegTag.Agrees] at hb
      split at hres
      · rename_i hbnd; injection hres with hp; injection hp with h1 h2; subst h1 h2
        exact ⟨show _ ≤ USER_VA_LIMIT from of_decide_eq_true hbnd,
          by simp only [evalAddrMode, ResolvedAddr.realEa, hb], trivial⟩
      · nomatch hres
    | relPtr id boff =>
      rw [ht] at hres hb; dsimp only at hres; rcases hb with ⟨hid, hsh, hre⟩
      cases hr : ps.resolvePtrVal (shadowBaseOfId id + (boff + off)) (.relPtr id (boff + off)) len with
      | none => rw [hr] at hres; nomatch hres
      | some ra' =>
        rw [hr] at hres; injection hres with hp; injection hp with h1 h2; subst h1 h2
        obtain ⟨hv, _, hrea⟩ := resolvePtrVal_sound h.mem
          (valRe := ρ id + (boff + off)) (tag := .relPtr id (boff + off)) ⟨hid, rfl, rfl⟩ hr
        refine ⟨hv, ?_, trivial⟩
        simp only [evalAddrMode, hre, hrea]; exact (BitVec.add_assoc _ _ _).symm
    | unknown | bytes _ => rw [ht] at hres; dsimp only at hres; nomatch hres
  | PreIndex base off =>
    dsimp only at hres
    have hb := readReg64_agrees h base
    cases ht : ps.getGprTag base with
    | conc =>
      rw [ht] at hres hb; dsimp only at hres; simp only [RegTag.Agrees] at hb
      split at hres
      · rename_i hbnd; injection hres with hp; injection hp with h1 h2; subst h1 h2
        dsimp only [evalAddrMode, ResolvedAddr.realEa]
        exact ⟨show _ ≤ USER_VA_LIMIT from of_decide_eq_true hbnd, by rw [hb],
          ⟨rfl, fun _ => rfl, by simp only [RegTag.Agrees, hb]⟩⟩
      · nomatch hres
    | relPtr id boff =>
      rw [ht] at hres hb; dsimp only at hres; rcases hb with ⟨hid, hsh, hre⟩
      by_cases hsp : (base == .sp) = true
      · simp only [hsp, ↓reduceIte] at hres; nomatch hres
      · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hres
        have hnotsp : base ≠ .sp := fun heq => hsp (by rw [heq]; rfl)
        cases hr : ps.resolvePtrVal (shadowBaseOfId id + (boff + off)) (.relPtr id (boff + off)) len with
        | none => rw [hr] at hres; nomatch hres
        | some ra' =>
          rw [hr] at hres; injection hres with hp; injection hp with h1 h2; subst h1 h2
          obtain ⟨hv, _, hrea⟩ := resolvePtrVal_sound h.mem
            (valRe := ρ id + (boff + off)) (tag := .relPtr id (boff + off)) ⟨hid, rfl, rfl⟩ hr
          dsimp only [evalAddrMode]
          refine ⟨hv, ?_, rfl, fun hsp' => absurd hsp' hnotsp, ?_⟩
          · rw [hre, hrea]; exact (BitVec.add_assoc _ _ _).symm
          · dsimp only [RegTag.Agrees]
            rw [hre]
            exact ⟨hid, rfl, BitVec.add_assoc _ _ _⟩
    | unknown | bytes _ => rw [ht] at hres; dsimp only at hres; nomatch hres
  | PostIndex base off =>
    dsimp only at hres
    have hb := readReg64_agrees h base
    cases ht : ps.getGprTag base with
    | conc =>
      rw [ht] at hres hb; dsimp only at hres; simp only [RegTag.Agrees] at hb
      split at hres
      · rename_i hbnd; injection hres with hp; injection hp with h1 h2; subst h1 h2
        dsimp only [evalAddrMode, ResolvedAddr.realEa]
        exact ⟨show _ ≤ USER_VA_LIMIT from of_decide_eq_true hbnd, by rw [hb],
          ⟨rfl, fun _ => rfl, by simp only [RegTag.Agrees, hb]⟩⟩
      · nomatch hres
    | relPtr id boff =>
      rw [ht] at hres hb; dsimp only at hres; rcases hb with ⟨hid, hsh, hre⟩
      by_cases hsp : (base == .sp) = true
      · simp only [hsp, ↓reduceIte] at hres; nomatch hres
      · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hres
        have hnotsp : base ≠ .sp := fun heq => hsp (by rw [heq]; rfl)
        rw [hsh] at hres
        cases hr : ps.resolvePtrVal (shadowBaseOfId id + boff) (.relPtr id boff) len with
        | none => rw [hr] at hres; nomatch hres
        | some ra' =>
          rw [hr] at hres; injection hres with hp; injection hp with h1 h2; subst h1 h2
          obtain ⟨hv, _, hrea⟩ := resolvePtrVal_sound h.mem
            (valRe := ρ id + boff) (tag := .relPtr id boff) ⟨hid, rfl, rfl⟩ hr
          dsimp only [evalAddrMode]
          refine ⟨hv, ?_, rfl, fun hsp' => absurd hsp' hnotsp, ?_⟩
          · rw [hre, hrea]
          · dsimp only [RegTag.Agrees]
            rw [hre]
            exact ⟨hid, rfl, BitVec.add_assoc _ _ _⟩
    | unknown | bytes _ => rw [ht] at hres; dsimp only at hres; nomatch hres
  | RegOffset base index ext amount =>
    dsimp only at hres
    have hb := readReg64_agrees h base
    have hi := readReg64_agrees h index
    cases htb : ps.getGprTag base with
    | conc =>
      rw [htb] at hres hb; simp only [RegTag.Agrees] at hb
      cases hti : ps.getGprTag index with
      | conc =>
        rw [hti] at hres hi; dsimp only at hres; simp only [RegTag.Agrees] at hi
        split at hres
        · rename_i hbnd; injection hres with hp; injection hp with h1 h2; subst h1 h2
          exact ⟨show _ ≤ USER_VA_LIMIT from of_decide_eq_true hbnd,
            by simp only [evalAddrMode, ResolvedAddr.realEa, hb, hi], trivial⟩
        · nomatch hres
      | relPtr id ioff =>
        rw [hti] at hres hi; dsimp only at hres; rcases hi with ⟨hid, hsh, hre⟩
        split at hres
        · rename_i hext
          have hext_eq : extendVal .W64 (s.readReg64 index) ext amount = ρ id + ioff := by
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hext
            have hamt : amount = 0 := eq_of_beq hext.2
            subst hamt
            have hext1 := hext.1
            cases ext with
            | UXTX | SXTX => simp [extendVal, hre]
            | UXTB | UXTH | UXTW | SXTB | SXTH | SXTW => rcases hext1 with h | h <;> cases h
          cases hr : ps.resolvePtrVal (shadowBaseOfId id + (ioff + ps.fs.readReg64 base))
              (.relPtr id (ioff + ps.fs.readReg64 base)) len with
          | none => rw [hr] at hres; nomatch hres
          | some ra' =>
            rw [hr] at hres; injection hres with hp; injection hp with h1 h2; subst h1 h2
            obtain ⟨hv, _, hrea⟩ := resolvePtrVal_sound h.mem
              (valRe := ρ id + (ioff + ps.fs.readReg64 base))
              (tag := .relPtr id (ioff + ps.fs.readReg64 base)) ⟨hid, rfl, rfl⟩ hr
            refine ⟨hv, ?_, trivial⟩
            simp only [evalAddrMode, hb, hext_eq, hrea]
            rw [BitVec.add_comm (ps.fs.readReg64 base), BitVec.add_assoc]
        · nomatch hres
      | unknown | bytes _ => rw [hti] at hres; dsimp only at hres; nomatch hres
    | relPtr id boff =>
      rw [htb] at hres hb; rcases hb with ⟨hid, hsh, hre⟩
      cases hti : ps.getGprTag index with
      | conc =>
        rw [hti] at hres hi; dsimp only at hres; simp only [RegTag.Agrees] at hi
        set idxVal := extendVal .W64 (ps.fs.readReg64 index) ext amount
        cases hr : ps.resolvePtrVal (shadowBaseOfId id + (boff + idxVal))
            (.relPtr id (boff + idxVal)) len with
        | none => rw [hr] at hres; nomatch hres
        | some ra' =>
          rw [hr] at hres; injection hres with hp; injection hp with h1 h2; subst h1 h2
          obtain ⟨hv, _, hrea⟩ := resolvePtrVal_sound h.mem
            (valRe := ρ id + (boff + idxVal)) (tag := .relPtr id (boff + idxVal)) ⟨hid, rfl, rfl⟩ hr
          refine ⟨hv, ?_, trivial⟩
          simp only [evalAddrMode, hre, hrea, idxVal, hi]; exact (BitVec.add_assoc _ _ _).symm
      | _ => rw [hti] at hres; dsimp only at hres; nomatch hres
    | unknown | bytes _ => rw [htb] at hres; dsimp only at hres; nomatch hres

/-- Canonical `Memory` view of a `FastMem` (`fm.Agrees fm.toMemory` holds by `rfl`). -/
@[expose] def fastMemToMemory (fm : FastMem) : Memory :=
  { cells := fun a => fm.cellAt a }

theorem fastMem_agrees_toMemory (fm : FastMem) : fm.Agrees (fastMemToMemory fm) :=
  fun _ => rfl

/-- Byte-level memory correspondence at `ra.shadowEa + k` ↔ `ra.realEa ρ + k` for any `k < len`
whenever either `ra` is `.rel` or `ra` is `.static` and mapped in `ps.fs.mem`. -/
theorem resolved_byte_corresp {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) {k : Nat} (hk : k < len)
    (hmapped : match ra with
      | .static a => (ps.fs.mem.perm (a + BitVec.ofNat 64 k)).mapped = true ∨
          (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r (a + BitVec.ofNat 64 k))
      | .rel _ _ _ => True) :
    let sh := ra.shadowEa + BitVec.ofNat 64 k
    let re := ra.realEa ρ + BitVec.ofNat 64 k
    m.perm re = ps.fs.mem.perm sh ∧
    m.isAnon re = ps.fs.mem.isAnon sh ∧
    m.isLazyFree re = false ∧
    ps.fs.mem.isLazyFree sh = false ∧
    ((ps.fs.mem.perm sh).mapped = true →
      ByteTag.Agrees ρ ps.mmaps.length (ps.fs.mem.read8 sh) (m.read8 re) (ps.getMemTag sh)) := by
  cases ra with
  | static a =>
    have ha_lt : (a + BitVec.ofNat 64 k).toNat < USER_VA_LIMIT := by
      have : a.toNat + len ≤ USER_VA_LIMIT := hv
      unfold USER_VA_LIMIT at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
    have hnot_in : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r (a + BitVec.ofNat 64 k) := by
      rcases hmapped with hmp | hno
      · intro r hrmem ⟨hact, hlo, hhi⟩
        set x := a + BitVec.ofNat 64 k
        have hoff : x.toNat - (ρ r.id).toNat < r.size := by omega
        have hdis := hm.relDisjointStatic r hrmem hact (x.toNat - (ρ r.id).toNat) hoff
        have hxe : ρ r.id + BitVec.ofNat 64 (x.toNat - (ρ r.id).toNat) = x := by
          apply BitVec.eq_of_toNat_eq
          have hrb := (hm.relBounds r hrmem).2.2
          unfold USER_VA_LIMIT at *
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
        rw [hxe] at hdis; rw [hmp] at hdis; cases hdis
      · exact hno
    obtain ⟨hp, han, hbt⟩ := hm.staticCells (a + BitVec.ofNat 64 k) ha_lt hnot_in
    exact ⟨hp, han, hm.noLazyFree _, hm.shadowNoLazyFree _ ha_lt, hbt⟩
  | rel id sz off =>
    rcases hv with ⟨r, hrmem, rfl, rfl, hact, hle⟩
    have hoff_lt : off.toNat + k < r.size := by omega
    obtain ⟨hp, han, hbt⟩ := hm.mmapCells r hrmem hact (off.toNat + k) hoff_lt
    have hsh_perm := hm.shadowPerm r hrmem hact (off.toNat + k) hoff_lt
    have hsum : BitVec.ofNat 64 (off.toNat + k) = off + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    have hsh_eq : r.shadowBase + BitVec.ofNat 64 (off.toNat + k) =
        (shadowBaseOfId r.id + off) + BitVec.ofNat 64 k := by
      unfold MmapRegion.shadowBase
      rw [hsum]; exact (BitVec.add_assoc (shadowBaseOfId r.id) off _).symm
    have hre_eq : ρ r.id + BitVec.ofNat 64 (off.toNat + k) =
        (ρ r.id + off) + BitVec.ofNat 64 k := by
      rw [hsum]; exact (BitVec.add_assoc (ρ r.id) off _).symm
    rw [hsh_eq] at hp han hbt hsh_perm
    rw [hre_eq] at hp han hbt
    exact ⟨hp, han, hm.noLazyFree _, hsh_perm.2.1, fun _ => hbt⟩

theorem resolved_canRead_of_shadow {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra)
    (hcr : ps.fs.mem.canRead ra.shadowEa len = true) :
    m.canRead (ra.realEa ρ) len = true := by
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.canRead_eq hagSh] at hcr
  have hloop : ∀ (n k : Nat), k + n ≤ len →
      (fastMemToMemory ps.fs.mem).allPerm (·.r) (ra.shadowEa + BitVec.ofNat 64 k) n = true →
      m.allPerm (·.r) (ra.realEa ρ + BitVec.ofNat 64 k) n = true := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro k hk ha
      unfold Mem.allPerm at ha ⊢
      simp only [Bool.and_eq_true] at ha ⊢
      have hpeq : (fastMemToMemory ps.fs.mem).perm (ra.shadowEa + BitVec.ofNat 64 k) =
          ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k) :=
        (FastMem.perm_eq hagSh _).symm
      have hmp : (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k)).mapped = true := by
        have hr := ha.1; rw [hpeq] at hr
        cases hpm : ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k) with
        | none => rw [hpm] at hr; cases hr
        | some p => rfl
      have hcor := resolved_byte_corresp hm hv (k := k) (by omega)
        (by cases ra with | static _ => exact Or.inl hmp | rel _ _ _ => trivial)
      refine ⟨by rw [hcor.1, ← hpeq]; exact ha.1, ?_⟩
      have ha1 : ∀ x : BitVec 64, (x + BitVec.ofNat 64 k) + 1#64 = x + BitVec.ofNat 64 (k + 1) := by
        intro x; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha1] at ha ⊢
      exact ih (k + 1) (by omega) ha.2
  have hnlf : ∀ (n k : Nat), m.allMetaReadable (ra.realEa ρ + BitVec.ofNat 64 k) n = true := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ r ih =>
      intro k; unfold Mem.allMetaReadable
      simp only [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have hlf := hm.noLazyFree (ra.realEa ρ + BitVec.ofNat 64 k)
        unfold Mem.metaReadable; unfold Mem.isLazyFree at hlf
        cases hc : m.cells (ra.realEa ρ + BitVec.ofNat 64 k) with
        | none => rfl
        | some c =>
          rcases c with ⟨_ | ⟨p, v⟩, b⟩
          · rfl
          · rw [hc] at hlf; simp only [VmMeta.readable, hlf, Bool.not_false]
      · have ha1 : (ra.realEa ρ + BitVec.ofNat 64 k) + 1#64 = ra.realEa ρ + BitVec.ofNat 64 (k + 1) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [ha1]; exact ih (k + 1)
  unfold Mem.canRead at hcr ⊢
  simp only [Bool.and_eq_true] at hcr ⊢
  refine ⟨?_, ?_⟩
  · simpa only [BitVec.add_zero] using hloop len 0 (by omega) (by simpa only [BitVec.add_zero] using hcr.1)
  · simpa only [BitVec.add_zero] using hnlf len 0

theorem resolved_canWrite_of_shadow {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra)
    (hcw : ps.fs.mem.canWrite ra.shadowEa len = true) :
    m.canWrite (ra.realEa ρ) len = true := by
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.canWrite_eq hagSh] at hcw
  have hloop : ∀ (n k : Nat), k + n ≤ len →
      (fastMemToMemory ps.fs.mem).allPerm (fun p => p.w && !p.x) (ra.shadowEa + BitVec.ofNat 64 k) n = true →
      m.allPerm (fun p => p.w && !p.x) (ra.realEa ρ + BitVec.ofNat 64 k) n = true := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro k hk ha
      unfold Mem.allPerm at ha ⊢
      simp only [Bool.and_eq_true] at ha ⊢
      have hpeq : (fastMemToMemory ps.fs.mem).perm (ra.shadowEa + BitVec.ofNat 64 k) =
          ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k) :=
        (FastMem.perm_eq hagSh _).symm
      have hmp : (ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k)).mapped = true := by
        have hw := ha.1; rw [hpeq] at hw
        cases hpm : ps.fs.mem.perm (ra.shadowEa + BitVec.ofNat 64 k) with
        | none => simp [hpm] at hw
        | some p => rfl
      have hcor := resolved_byte_corresp hm hv (k := k) (by omega)
        (by cases ra with | static _ => exact Or.inl hmp | rel _ _ _ => trivial)
      refine ⟨by rw [hcor.1, ← hpeq]; exact ha.1, ?_⟩
      have ha1 : ∀ x : BitVec 64, (x + BitVec.ofNat 64 k) + 1#64 = x + BitVec.ofNat 64 (k + 1) := by
        intro x; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha1] at ha ⊢
      exact ih (k + 1) (by omega) ha.2
  unfold Mem.canWrite at hcw ⊢
  simpa only [BitVec.add_zero] using hloop len 0 (by omega) (by simpa only [BitVec.add_zero] using hcw)

private theorem isAligned_add_eq_of_low12_mask (B1 B2 off : BitVec 64)
    (hmask : ∀ mask : BitVec 64, mask.toNat ≤ 0xfff → (B1 + off) &&& mask = (B2 + off) &&& mask)
    (sz : MemWidth) :
    sz.isAligned (B1 + off) = sz.isAligned (B2 + off) := by
  have h1_le : (0b1#64 : BitVec 64).toNat ≤ 0xfff := by
    rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  have h3_le : (0b11#64 : BitVec 64).toNat ≤ 0xfff := by
    rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  have h7_le : (0b111#64 : BitVec 64).toNat ≤ 0xfff := by
    rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  cases sz with
  | B8 => rfl
  | H16 => simp only [MemWidth.isAligned]; rw [hmask 0b1#64 h1_le]
  | W32 => simp only [MemWidth.isAligned]; rw [hmask 0b11#64 h3_le]
  | X64 => simp only [MemWidth.isAligned]; rw [hmask 0b111#64 h7_le]

theorem resolved_isAligned_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {ra : ResolvedAddr} {len : Nat}
    (hv : resolvedAddrValid ps len ra) (sz : MemWidth) :
    sz.isAligned ra.shadowEa = sz.isAligned (ra.realEa ρ) := by
  cases ra with
  | static _ => rfl
  | rel id sz' off =>
    rcases hv with ⟨r, hrmem, rfl, rfl, _, _⟩
    obtain ⟨_, hre_al, _, hcnt⟩ := mmap_bounds_of_lt hm (hm.mmapsWf.2.1 r hrmem).1
    have hsh_al := (shadowBaseOfId_props hcnt).2.2.2
    exact isAligned_add_eq_of_low12_mask (shadowBaseOfId r.id) (ρ r.id) off
      (fun mask hmlo => (bv64_add_and_low12 hsh_al hmlo).trans (bv64_add_and_low12 hre_al hmlo).symm)
      sz

/-! ## 5. Pure `List` Pigeonhole Lemma for Non-Fixed `SYS_mmap` -/

private theorem filter_in_interval_le (lo w : Nat) :
    ∀ (L : List Nat), L.Nodup →
      (L.filter fun k => decide (lo ≤ k ∧ k < lo + w)).length ≤ w := by
  intro L hnd
  have hsub : ∀ x ∈ L.filter (fun k => decide (lo ≤ k ∧ k < lo + w)), x ∈ List.range' lo w 1 := by
    intro x hx
    rw [List.mem_filter] at hx
    simp only [decide_eq_true_eq] at hx
    rw [List.mem_range']
    refine ⟨x - lo, by omega, by omega⟩
  have hnd' : (L.filter fun k => decide (lo ≤ k ∧ k < lo + w)).Nodup := hnd.filter _
  have hlen_sub : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro B hnda hsubA
      rw [List.nodup_cons] at hnda
      have haB : a ∈ B := hsubA a (List.mem_cons_self ..)
      have herase : ∀ x ∈ as, x ∈ B.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => hnda.1 (h ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hsubA x (List.mem_cons_of_mem _ hx))
      have hlen_e : (B.erase a).length + 1 = B.length := by
        have := List.length_erase_of_mem haB
        have hpos : 0 < B.length := List.length_pos_of_mem haB
        omega
      have hrec := ih (B.erase a) hnda.2 herase
      simp only [List.length_cons]
      omega
  exact Nat.le_trans (hlen_sub _ (List.range' lo w 1) hnd' hsub) (by rw [List.length_range']; exact Nat.le_refl _)

theorem exists_free_slot_pigeonhole (gLo size : Nat) (hsz : 0 < size)
    (ρ : Nat → BitVec 64) (mmaps : List MmapRegion) :
    let needed := mmaps.foldl (fun acc r => if r.active then acc + r.size / size + 2 else acc) 0
    ∃ k < needed + 1,
      ∀ r ∈ mmaps, r.active = true →
        gLo + (k + 1) * size ≤ (ρ r.id).toNat ∨ (ρ r.id).toNat + r.size ≤ gLo + k * size := by
  have hgen : ∀ (rs : List MmapRegion) (L : List Nat), L.Nodup →
      rs.foldl (fun acc r => if r.active then acc + r.size / size + 2 else acc) 0 < L.length →
      ∃ k ∈ L, ∀ r ∈ rs, r.active = true →
        gLo + (k + 1) * size ≤ (ρ r.id).toNat ∨ (ρ r.id).toNat + r.size ≤ gLo + k * size := by
    have hfold_add : ∀ (rs : List MmapRegion) (acc : Nat),
        rs.foldl (fun a r => if r.active then a + r.size / size + 2 else a) acc =
          acc + rs.foldl (fun a r => if r.active then a + r.size / size + 2 else a) 0 := by
      intro rs
      induction rs with
      | nil => intro acc; simp
      | cons r rest ih =>
        intro acc
        simp only [List.foldl_cons]
        cases r.active with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
        | true =>
          simp only [↓reduceIte, Nat.zero_add]
          rw [ih (acc + r.size / size + 2), ih (r.size / size + 2)]
          omega
    intro rs
    induction rs with
    | nil =>
      intro L _ hlt
      cases L with
      | nil => simp at hlt
      | cons k ks => exact ⟨k, List.mem_cons_self .., fun _ hr => nomatch hr⟩
    | cons r rest ih =>
      intro L hnd hlt
      simp only [List.foldl_cons] at hlt
      cases hact : r.active with
      | false =>
        simp only [hact, Bool.false_eq_true, ↓reduceIte] at hlt
        obtain ⟨k, hkL, hkrest⟩ := ih L hnd hlt
        refine ⟨k, hkL, fun r' hr' hact' => ?_⟩
        rcases List.mem_cons.mp hr' with rfl | hmem
        · rw [hact] at hact'; cases hact'
        · exact hkrest r' hmem hact'
      | true =>
        simp only [hact, ↓reduceIte, Nat.zero_add] at hlt
        rw [hfold_add rest (r.size / size + 2)] at hlt
        let a := (ρ r.id).toNat
        let kLo := (a - gLo) / size
        let wR := r.size / size + 2
        let L' := L.filter (fun k => !decide (kLo ≤ k ∧ k < kLo + wR))
        have hnd' : L'.Nodup := hnd.filter _
        have hblk := filter_in_interval_le kLo wR L hnd
        have hsum_gen : ∀ (p : Nat → Bool) (M : List Nat),
            (M.filter p).length + (M.filter (fun k => !p k)).length = M.length := by
          intro p M
          induction M with
          | nil => rfl
          | cons x xs ihM =>
            simp only [List.filter_cons, List.length_cons]
            cases p x <;> simp <;> omega
        have hsum : (L.filter fun k => decide (kLo ≤ k ∧ k < kLo + wR)).length + L'.length = L.length :=
          hsum_gen (fun k => decide (kLo ≤ k ∧ k < kLo + wR)) L
        have hlt' : rest.foldl (fun acc q => if q.active then acc + q.size / size + 2 else acc) 0 < L'.length := by
          omega
        obtain ⟨k, hkL', hkrest⟩ := ih L' hnd' hlt'
        have hkL : k ∈ L := (List.mem_filter.mp hkL').1
        have hnot_blk : ¬ (kLo ≤ k ∧ k < kLo + wR) := by
          have h := (List.mem_filter.mp hkL').2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact h
        refine ⟨k, hkL, fun r' hr' hact' => ?_⟩
        rcases List.mem_cons.mp hr' with rfl | hmem
        · by_cases hleft : k < kLo
          · left
            have hgLo_le : gLo ≤ a := by
              by_cases hle : gLo ≤ a
              · exact hle
              · exfalso
                have h0 : a - gLo = 0 := by omega
                dsimp only [kLo] at hleft
                rw [h0, Nat.zero_div] at hleft; omega
            have : (k + 1) * size ≤ a - gLo := by
              have hdiv : (k + 1) ≤ (a - gLo) / size := hleft
              have := Nat.mul_le_mul_right size hdiv
              exact Nat.le_trans this (Nat.div_mul_le_self (a - gLo) size)
            omega
          · right
            have hge : kLo + wR ≤ k := by omega
            have h1 : a - gLo < (kLo + 1) * size := by
              have := Nat.lt_div_mul_add (a := a - gLo) hsz
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : r'.size < (r'.size / size + 1) * size := by
              have := Nat.lt_div_mul_add (a := r'.size) hsz
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h3 : (kLo + wR) * size ≤ k * size := Nat.mul_le_mul_right size hge
            have h4 : (kLo + 1) * size + (r'.size / size + 1) * size = (kLo + wR) * size := by
              dsimp only [wR]; rw [← Nat.add_mul]; congr 1; omega
            omega
        · exact hkrest r' hmem hact'
  dsimp only
  set needed := mmaps.foldl (fun acc r => if r.active then acc + r.size / size + 2 else acc) 0
  have hnd : (List.range (needed + 1)).Nodup := List.nodup_range
  have hlt : needed < (List.range (needed + 1)).length := by simp
  obtain ⟨k, hkmem, hkdisj⟩ := hgen mmaps (List.range (needed + 1)) hnd hlt
  exact ⟨k, List.mem_range.mp hkmem, hkdisj⟩

theorem exists_validMmapAddr_of_pigeonhole {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) {size : Nat}
    (hsize_al : size % PAGE_SIZE = 0) (hgap : hasMmapPigeonholeGap ps size = true) :
    ∃ base : BitVec 64, ValidMmapAddr m base size := by
  unfold hasMmapPigeonholeGap at hgap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgap
  obtain ⟨hpos, hbound⟩ := hgap
  set gLo := max MMAP_MIN_ADDR (Arm64.pageAlignUp ps.staticLoEnd)
  set gHi := min USER_VA_LIMIT ps.staticHiStart
  obtain ⟨k, hk, hdisj⟩ := exists_free_slot_pigeonhole gLo size hpos ρ ps.mmaps
  have hbase_end : gLo + (k + 1) * size ≤ gHi := by
    have hmul : (k + 1) * size ≤
        (ps.mmaps.foldl (fun acc r => if r.active then acc + r.size / size + 2 else acc) 0 + 1) * size :=
      Nat.mul_le_mul_right size hk
    omega
  have hgHi_lim : gHi ≤ USER_VA_LIMIT := Nat.min_le_left _ _
  have hgHi_stat : gHi ≤ ps.staticHiStart := Nat.min_le_right _ _
  have hgLo_min : MMAP_MIN_ADDR ≤ gLo := Nat.le_max_left _ _
  have hgLo_stat : ps.staticLoEnd ≤ gLo := by
    have hpa : ps.staticLoEnd ≤ Arm64.pageAlignUp ps.staticLoEnd := by
      unfold Arm64.pageAlignUp PAGE_SIZE; omega
    exact Nat.le_trans hpa (Nat.le_max_right _ _)
  have hgLo_al : gLo % PAGE_SIZE = 0 := by
    dsimp only [gLo]
    by_cases hmax : MMAP_MIN_ADDR ≤ Arm64.pageAlignUp ps.staticLoEnd
    · rw [Nat.max_eq_right hmax]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
    · rw [Nat.max_eq_left (by omega)]; unfold MMAP_MIN_ADDR PAGE_SIZE; decide
  set base : BitVec 64 := BitVec.ofNat 64 (gLo + k * size) with hbase_def
  have hbase_nat : base.toNat = gLo + k * size := by
    rw [hbase_def]; unfold USER_VA_LIMIT at *
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [Nat.add_mul, Nat.one_mul] at hbase_end; omega)]
  have hbase_al : base.toNat % PAGE_SIZE = 0 := by
    rw [hbase_nat, Nat.add_mod, hgLo_al, Nat.zero_add, Nat.mul_mod, hsize_al, Nat.mul_zero]; rfl
  have hbase_lim : base.toNat + size ≤ USER_VA_LIMIT := by
    rw [hbase_nat]; rw [Nat.add_mul, Nat.one_mul] at hbase_end; omega
  refine ⟨base, hpos, hsize_al, by omega, hbase_al, hbase_lim, ?_⟩
  have hall : ∀ (n i : Nat), i + n ≤ size → m.allPerm (fun p => !p.mapped) (base + BitVec.ofNat 64 i) n = true := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro i hi
      unfold Mem.allPerm
      simp only [Bool.and_eq_true]
      set x := base + BitVec.ofNat 64 i with hx_def
      have hx_nat : x.toNat = gLo + k * size + i := by
        rw [hx_def]; unfold USER_VA_LIMIT at *
        rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hx_lt : x.toNat < USER_VA_LIMIT := by omega
      have hnot_in : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r x := by
        intro r hrmem ⟨hact, hlo, hhi⟩
        rcases hdisj r hrmem hact with hL | hR
        · rw [Nat.add_mul, Nat.one_mul] at hL; omega
        · omega
      have hp_eq := (hm.staticCells x hx_lt hnot_in).1
      have hsh_unm : (ps.fs.mem.perm x).mapped = false := by
        cases hpm : (ps.fs.mem.perm x).mapped with
        | false => rfl
        | true =>
          rcases hm.staticGapUnmapped x hx_lt hpm with hlt | hge
          · omega
          · rw [Nat.add_mul, Nat.one_mul] at hbase_end; omega
      refine ⟨by rw [hp_eq, hsh_unm]; rfl, ?_⟩
      have ha1 : (base + BitVec.ofNat 64 i) + 1#64 = base + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha1]; exact ih (i + 1) (by omega)
  unfold Mem.canMap
  simpa only [BitVec.add_zero] using hall size 0 (by omega)

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundAux

end
