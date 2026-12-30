/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.F128Extenddftf2V4
import VerifiedLibraries.Musl.Generated.F128Extendsftf2V4
import VerifiedLibraries.Musl.Generated.F128FrexplV4

/-!
# ProofLib V5 IEEE-754 `binary128` Widening & `frexpl` (`VerifiedLibraries.Musl.Proofs.F128.Extend`)

Canonical ProofLib V5 (Tier 0 `MidProg`) proofs for stock Zig 0.17.1 `compiler_rt` / musl
`binary128` widening and decomposition routines, backed by out-of-source generated `NoTpidr` V4/V5
certificates (`Generated/F128{Extenddftf2,Extendsftf2,Frexpl}V4`):
1. `__extenddftf2` (`47` insns, `stackNeed = 32`, `0` relocs): `extenddftf2Spec`, `extenddftf2_{codeAtom,atom,codeAtom_sym,sym}_ok`
2. `__extendsftf2` (`47` insns, `stackNeed = 32`, `0` relocs): `extendsftf2Spec`, `extendsftf2_{codeAtom,atom,codeAtom_sym,sym}_ok`
3. `frexpl` (`67` insns, `stackNeed = 80 + unordStack`, `1` `.sym "__unordtf2"` call reloc):
   `frexplUnordCalleeSpec`, `frexplSpec`, `frexpl_{codeAtom,atom,codeAtom_sym,sym}_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.F128Extenddftf2V4
open VerifiedLibraries.Musl.Generated.F128Extendsftf2V4
open VerifiedLibraries.Musl.Generated.F128FrexplV4

/-! ## 1. Template, Stack-Packing, & Bitvector Helpers -/

private theorem matches_extenddftf2AtomOf (id : AtomId) :
    matchesNoRelocAtom extenddftf2CanonAtom (extenddftf2AtomOf id) = true := by
  simp [matchesNoRelocAtom, extenddftf2AtomOf, extenddftf2CanonAtom]

private theorem matches_extendsftf2AtomOf (id : AtomId) :
    matchesNoRelocAtom extendsftf2CanonAtom (extendsftf2AtomOf id) = true := by
  simp [matchesNoRelocAtom, extendsftf2AtomOf, extendsftf2CanonAtom]

private theorem v128_eq_hi_append_lo (x : BitVec 128) :
    x = x.extractLsb' 64 64 ++ x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64]
  · have hlt : i - 64 < 64 := by omega
    have hadd : 64 + (i - 64) = i := by omega
    simp [h64, hlt, hadd]

private theorem ptsTo_leBytes128_eq (a : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsTo a dq (AsmCore.leBytes128 (hi ++ lo)) =
      ptsTo a dq (AsmCore.leBytes64 lo) ∗ ptsTo (a + 8#64) dq (AsmCore.leBytes64 hi) := by
  rw [ProofLib.Core.V5.leBytes128_append64]
  have hlen : (AsmCore.leBytes64 lo ++ AsmCore.leBytes64 hi).length = 16 := by simp
  have h := ptsTo_split_at (L := AtomSep.IPM.instIpmLogicAtomSep)
    (addr := a) (dq := dq) (bs := AsmCore.leBytes64 lo ++ AsmCore.leBytes64 hi) (n := 8)
    (by omega) (by omega)
  simpa [List.take_left' (ProofLib.Core.V5.leBytes64_len lo),
    List.drop_left' (ProofLib.Core.V5.leBytes64_len lo)] using h

private theorem ptsTo_encodeLE_w128_split (a : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo a dq (Val.encodeLE .w128 (.v128 v)) =
      ptsTo a dq (AsmCore.leBytes64 (v.extractLsb' 0 64)) ∗
        ptsTo (a + 8#64) dq (AsmCore.leBytes64 (v.extractLsb' 64 64)) := by
  rw [show Val.encodeLE .w128 (.v128 v) = AsmCore.leBytes128 v from rfl]
  rw [← ptsTo_leBytes128_eq, ← v128_eq_hi_append_lo]

private theorem ptsTo_merge_w64_to_w128 (a : BitVec 64) (lo hi : BitVec 64) (R : SepProp) :
    (ptsTo (a + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi)) ∗
      ptsTo a .full (Val.encodeLE .w64 (.int .w64 lo)) ∗ R) ⊢
      (ptsTo a .full (AsmCore.leBytes128 (hi ++ lo)) ∗ R) := by
  rw [ptsTo_leBytes128_eq]
  change (ptsTo (a + 8#64) .full (AsmCore.leBytes64 hi) ∗
    ptsTo a .full (AsmCore.leBytes64 lo) ∗ R) ⊢ _
  sep_perm

private theorem bvClz_go_eq {n : Nat} (v : BitVec n) (k : Nat) (hk : k < n)
    (ht : v.getLsbD k = true) (hf : ∀ j, k < j → j < n → v.getLsbD j = false) :
    ∀ m, k < m → m ≤ n → bvClz.go v m = n - 1 - k
  | 0, hm, _ => absurd hm (Nat.not_lt_zero k)
  | m + 1, hm, hle => by
    unfold bvClz.go
    by_cases heq : m = k
    · subst heq; simp [ht]
    · have hgt : k < m := by omega
      have hlt : m < n := by omega
      simp only [hf m hgt hlt, Bool.false_eq_true, ↓reduceIte]
      exact bvClz_go_eq v k hk ht hf m hgt (by omega)

private theorem bvClz_eq_sub_log2 {n : Nat} (v : BitVec n) (hne : v ≠ 0) :
    bvClz v = n - 1 - Nat.log2 v.toNat := by
  have hnz : v.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
  let k := Nat.log2 v.toNat
  have hle : 2 ^ k ≤ v.toNat := Nat.log2_self_le hnz
  have hlt : v.toNat < 2 ^ (k + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self k)
  have hkn : k < n := by
    have hv := v.isLt
    by_cases h : k < n
    · exact h
    · have hge : n ≤ k := by omega
      have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      omega
  have ht : v.getLsbD k = true := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hdiv : v.toNat / 2 ^ k = 1 := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hge1 : 1 ≤ v.toNat / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hle)
      have hlt2 : v.toNat / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    rw [hdiv]; decide
  have hf : ∀ j, k < j → j < n → v.getLsbD j = false := by
    intro j hkj _
    rw [BitVec.getLsbD]
    have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)
  exact bvClz_go_eq v k hkn ht hf n hkn (Nat.le_refl n)

private theorem bv64_or_sign_append (hi lo : BitVec 64) (d : BitVec 64) :
    ((hi ||| (d &&& 9223372036854775808#64)) ++ lo) =
      (if d.msb then 1#128 <<< 127 else 0#128) ||| (hi ++ lo) := by
  have hmsb : d.msb = d.getLsbD 63 := by rw [BitVec.msb_eq_getLsbD_last]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi128
  rw [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte]
    have h127 : (if d.msb then (1#128 <<< 127) else 0#128).getLsbD i = false := by
      cases d.msb
      · simp
      · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft]
        have : ¬(127 ≤ i) := by omega
        simp [this]
    rw [h127, Bool.false_or]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_and]
    have h63 : (9223372036854775808#64).getLsbD (i - 64) = decide (i = 127) := by
      rw [BitVec.getLsbD, show (9223372036854775808#64).toNat = 2 ^ 63 by decide,
        Nat.testBit_two_pow]
      by_cases h : i = 127
      · subst h; decide
      · have : ¬(63 = i - 64) := by omega
        simp [h, this]
    by_cases h127 : i = 127
    · subst h127
      have h63t : (9223372036854775808#64).getLsbD (127 - 64) = true := by decide
      rw [h63t, hmsb]
      cases hm : d.getLsbD 63 <;> simp [Bool.or_comm]
    · have hlt127 : ¬(127 ≤ i) := by omega
      have hs0 : (if d.msb then (1#128 <<< 127) else 0#128).getLsbD i = false := by
        cases d.msb
        · simp
        · simp only [↓reduceIte]
          rw [BitVec.getLsbD_shiftLeft]
          simp [hlt127]
      rw [h63, hs0]
      simp [h127]

private theorem bv32_sign_lsl32_eq (s : BitVec 32) :
    BitVec.zeroExtend 64 (s &&& 2147483648#32) <<< 32 =
      if s.msb then 9223372036854775808#64 else 0#64 := by
  have hmsb : s.msb = s.getLsbD 31 := by rw [BitVec.msb_eq_getLsbD_last]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  rw [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and]
  by_cases h63 : i = 63
  · subst h63
    rw [hmsb]
    cases hm : s.getLsbD 31 <;> decide
  · have h63f : (9223372036854775808#64).getLsbD i = false := by
      rw [BitVec.getLsbD, show (9223372036854775808#64).toNat = 2 ^ 63 by decide,
        Nat.testBit_two_pow]
      have : ¬(63 = i) := fun h => h63 h.symm
      simp [this]
    have hr : (if s.msb then 9223372036854775808#64 else 0#64).getLsbD i = false := by
      cases s.msb <;> simp [h63f]
    rw [hr]
    by_cases h32 : 32 ≤ i
    · have hne31 : i - 32 ≠ 31 := by omega
      have h31f : (2147483648#32).getLsbD (i - 32) = false := by
        rw [BitVec.getLsbD, show (2147483648#32).toNat = 2 ^ 31 by decide, Nat.testBit_two_pow]
        have : ¬(31 = i - 32) := fun h => hne31 h.symm
        simp [this]
      simp [h31f]
    · simp [h32]

private theorem bv64_or_sign32_append (hi lo : BitVec 64) (s : BitVec 32) :
    ((hi ||| (BitVec.zeroExtend 64 (s &&& 2147483648#32) <<< 32)) ++ lo) =
      (if s.msb then 1#128 <<< 127 else 0#128) ||| (hi ++ lo) := by
  rw [bv32_sign_lsl32_eq]
  cases h : s.msb
  · simp
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi128
    rw [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_append]
    by_cases h64 : i < 64
    · simp only [h64, ↓reduceIte]
      have h127 : (1#128 <<< 127).getLsbD i = false := by
        rw [BitVec.getLsbD_shiftLeft]; simp [show ¬(127 ≤ i) by omega]
      rw [h127, Bool.false_or]
    · simp only [h64, ↓reduceIte]
      have h127 : (1#128 <<< 127).getLsbD i = decide (i = 127) := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases he : i = 127
        · subst he; decide
        · simp [he, show ¬(127 ≤ i) by omega]
      have h63 : (9223372036854775808#64).getLsbD (i - 64) = decide (i = 127) := by
        rw [BitVec.getLsbD, show (9223372036854775808#64).toNat = 2 ^ 63 by decide,
          Nat.testBit_two_pow]
        by_cases he : i = 127
        · subst he; decide
        · simp [he, show ¬(63 = i - 64) by omega]
      rw [h127, h63, Bool.or_comm]

private theorem xor_pow48_of_hi48 (x : BitVec 64) (hlo : 2 ^ 48 ≤ x.toNat) (hhi : x.toNat < 2 ^ 49) :
    (x ^^^ 281474976710656#64).toNat = x.toNat - 2 ^ 48 := by
  have hrem_lt : x.toNat - 2 ^ 48 < 2 ^ 48 := by omega
  have hxeq : x.toNat = 2 ^ 48 + (x.toNat - 2 ^ 48) := by omega
  have hbv : x ^^^ 281474976710656#64 = BitVec.ofNat 64 (x.toNat - 2 ^ 48) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    rw [BitVec.getLsbD_xor, BitVec.getLsbD, BitVec.getLsbD, BitVec.getLsbD,
      show (281474976710656#64).toNat = 2 ^ 48 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hrem_lt (by decide)),
      Nat.testBit_two_pow]
    by_cases h48 : i < 48
    · have hne48 : ¬(48 = i) := by omega
      have hdiv : x.toNat / 2 ^ i = 2 ^ (48 - i) + (x.toNat - 2 ^ 48) / 2 ^ i := by
        have hp : 2 ^ 48 = 2 ^ i * 2 ^ (48 - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have h := Nat.mul_add_div (Nat.pow_pos (a := 2) (n := i) (by decide)) (2 ^ (48 - i)) (x.toNat - 2 ^ 48)
        rwa [← hp, ← hxeq] at h
      have heven : 2 ^ (48 - i) % 2 = 0 := by
        let m := 48 - i - 1
        have h2 : 2 ^ (48 - i) = 2 ^ m * 2 := by
          rw [show 48 - i = m + 1 by omega, Nat.pow_succ]
        rw [h2]; omega
      simp only [hne48, decide_false, Bool.xor_false, Nat.testBit, Nat.shiftRight_eq_div_pow,
        hdiv, Nat.one_and_eq_mod_two]
      rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
    · by_cases he : i = 48
      · subst he
        have h1 : x.toNat / 2 ^ 48 = 1 := by
          have hpos : 0 < 2 ^ 48 := by decide
          have h1' : x.toNat = 2 ^ 48 * 1 + (x.toNat - 2 ^ 48) := by omega
          rw [h1', Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
        have h0 : (x.toNat - 2 ^ 48).testBit 48 = false := Nat.testBit_lt_two_pow hrem_lt
        rw [h0]
        simp only [decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow, h1]; decide
      · have hne48 : ¬(48 = i) := by omega
        have hge49 : 49 ≤ i := by omega
        have hp : 2 ^ 49 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge49
        have hb1 : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (by omega)
        have hb2 : (x.toNat - 2 ^ 48).testBit i = false := Nat.testBit_lt_two_pow (by omega)
        simp [hne48, hb1, hb2]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hrem_lt (by decide))]

private theorem or_lsl48_eq_add (m : BitVec 64) (e : Nat)
    (hm : m.toNat < 2 ^ 48) (he : e < 2 ^ 16) :
    (m ||| BitVec.ofNat 64 e <<< 48).toNat = e * 2 ^ 48 + m.toNat := by
  have hlt : e * 2 ^ 48 + m.toNat < 2 ^ 64 := by omega
  have hbv : (m ||| BitVec.ofNat 64 e <<< 48) = BitVec.ofNat 64 (e * 2 ^ 48 + m.toNat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat]
    by_cases h48 : i < 48
    · have hdiv : (e * 2 ^ 48 + m.toNat) / 2 ^ i = e * 2 ^ (48 - i) + m.toNat / 2 ^ i := by
        have hp : 2 ^ 48 = 2 ^ i * 2 ^ (48 - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm e (2 ^ i), Nat.mul_assoc,
          Nat.mul_add_div (Nat.pow_pos (by decide))]
      have heven : (e * 2 ^ (48 - i)) % 2 = 0 := by
        have h2 : 2 ^ (48 - i) = 2 ^ (48 - i - 1) * 2 := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [h2, ← Nat.mul_assoc]; omega
      simp only [h48, decide_true, Bool.not_true, Bool.false_and, Bool.or_false, hi64,
        Bool.true_and, BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv,
        Nat.one_and_eq_mod_two]
      rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
    · have hge48 : 48 ≤ i := by omega
      have hmi : m.getLsbD i = false := by
        rw [BitVec.getLsbD]
        have hp : 2 ^ 48 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge48
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hp)
      have hdiv : (e * 2 ^ 48 + m.toNat) / 2 ^ i = e / 2 ^ (i - 48) := by
        have hp : 2 ^ i = 2 ^ 48 * 2 ^ (i - 48) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' hge48]
        rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_comm e (2 ^ 48),
          Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm, Nat.add_zero]
      have hi48lt : i - 48 < 64 := by omega
      simp only [hmi, Bool.false_or, h48, decide_false, Bool.not_false, hi48lt, hi64,
        decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem testBit6_eq_decide (x : BitVec 64) (hlt : x.toNat < 128) :
    (x &&& 64#64 != 0#64) = decide (64 ≤ x.toNat) := by
  by_cases h : 64 ≤ x.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq]
    intro hz
    have htb := congrArg (fun b : BitVec 64 => b.toNat.testBit 6) hz
    rw [BitVec.toNat_and, Nat.testBit_and, show (64#64).toNat = 64 by rfl,
      show (0#64).toNat = 0 by rfl, Nat.zero_testBit] at htb
    have h64 : (64 : Nat).testBit 6 = true := by decide
    have hx : x.toNat.testBit 6 = true := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      have : x.toNat / 2 ^ 6 = 1 := by omega
      simp [this]
    simp [h64, hx] at htb
  · simp only [h, decide_false, bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (64#64).toNat = 64 by rfl, show (0#64).toNat = 0 by rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    have h64tb : (64 : Nat).testBit i = decide (6 = i) := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, Nat.testBit_two_pow]
    rw [h64tb]
    by_cases hi6 : 6 = i
    · subst hi6
      have hlt6 : x.toNat < 2 ^ 6 := by omega
      simp [Nat.testBit_lt_two_pow hlt6]
    · simp [hi6]

private theorem f64_abs_decomp (d : BitVec 64) :
    let absD := d &&& 9223372036854775807#64
    let exp := (d.extractLsb' 52 11).toNat
    let mant := (d.extractLsb' 0 52).toNat
    absD.toNat = exp * 2 ^ 52 + mant ∧ exp < 2048 ∧ mant < 2 ^ 52 := by
  intro absD exp mant
  have hd := d.isLt
  have hexp : exp = (d.toNat % 2 ^ 63) / 2 ^ 52 := by
    dsimp only [exp]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hmant : mant = d.toNat % 2 ^ 52 := by
    dsimp only [mant]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have habs : absD.toNat = d.toNat % 2 ^ 63 := by
    dsimp only [absD]
    rw [BitVec.toNat_and, show (9223372036854775807#64).toNat = 2 ^ 63 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, (d.extractLsb' 52 11).isLt, (d.extractLsb' 0 52).isLt⟩
  rw [habs, hexp, hmant]
  omega

private theorem f64_normal_cond (absD : BitVec 64) (habs : absD.toNat < 2 ^ 63) :
    ((1022#64).ult ((absD + 18442240474082181120#64) >>> 53)) =
      decide (absD.toNat / 2 ^ 52 = 0 ∨ absD.toNat / 2 ^ 52 = 2047) := by
  have hc : (18442240474082181120#64).toNat = 2 ^ 64 - 2 ^ 52 := by decide
  rw [BitVec.ult, BitVec.toNat_ushiftRight, BitVec.toNat_add, hc,
    show (1022#64).toNat = 1022 by rfl, Nat.shiftRight_eq_div_pow]
  by_cases h0 : absD.toNat / 2 ^ 52 = 0
  · simp only [h0, true_or, decide_true, decide_eq_true_eq]; omega
  · by_cases h2047 : absD.toNat / 2 ^ 52 = 2047
    · simp only [h2047, or_true, decide_true, decide_eq_true_eq]; omega
    · simp only [h0, h2047, or_self, decide_false, decide_eq_false_iff_not]; omega

private theorem bv64_append_toNat_eq_add (a b : BitVec 64) :
    (a ++ b).toNat = a.toNat * 2 ^ 64 + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  have hb := b.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases h64 : i < 64
  · have ha0 : (a.toNat * 2 ^ 64).testBit i = false := by
      have hp : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (a.toNat * 2 ^ 64) / 2 ^ i = a.toNat * 2 ^ (64 - i) := by
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm a.toNat (2 ^ i), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
      have heven : (a.toNat * 2 ^ (64 - i)) % 2 = 0 := by
        have h2 : 2 ^ (64 - i) = 2 ^ (64 - i - 1) * 2 := by
          rw [← Nat.pow_succ, show (64 - i - 1).succ = 64 - i by omega]
        rw [h2, ← Nat.mul_assoc]; omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two, heven]
      decide
    have hdiv : (a.toNat * 2 ^ 64 + b.toNat) / 2 ^ i = a.toNat * 2 ^ (64 - i) + b.toNat / 2 ^ i := by
      have hp : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm a.toNat (2 ^ i), Nat.mul_assoc]
      exact Nat.mul_add_div (Nat.pow_pos (a := 2) (by decide)) (a.toNat * 2 ^ (64 - i)) b.toNat
    have heven : (a.toNat * 2 ^ (64 - i)) % 2 = 0 := by
      have h2 : 2 ^ (64 - i) = 2 ^ (64 - i - 1) * 2 := by
        rw [← Nat.pow_succ, show (64 - i - 1).succ = 64 - i by omega]
      rw [h2, ← Nat.mul_assoc]; omega
    rw [ha0, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
    rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  · have hge : 64 ≤ i := by omega
    have hb0 : b.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    have hdiv1 : (a.toNat * 2 ^ 64) / 2 ^ i = a.toNat / 2 ^ (i - 64) := by
      have hp : 2 ^ i = 2 ^ 64 * 2 ^ (i - 64) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by decide)]
    have hdiv2 : (a.toNat * 2 ^ 64 + b.toNat) / 2 ^ i = a.toNat / 2 ^ (i - 64) := by
      have hp : 2 ^ i = 2 ^ 64 * 2 ^ (i - 64) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_comm a.toNat (2 ^ 64),
        Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hb0, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1, hdiv2]

private theorem f64_normal_hi_lo (d : BitVec 64)
    (hge1 : 1 ≤ (d.extractLsb' 52 11).toNat) (hle2046 : (d.extractLsb' 52 11).toNat ≤ 2046) :
    let absD := d &&& 9223372036854775807#64
    let exp := (d.extractLsb' 52 11).toNat
    let mant := (d.extractLsb' 0 52).toNat
    ((4323455642275676160#64 + (absD >>> 4)) ++ (absD <<< 60)) =
      BitVec.ofNat 128 ((exp + 15360) * 2 ^ 112 + mant * 2 ^ 60) := by
  intro absD exp mant
  have ⟨habs_eq, hexp_lt, hmant_lt⟩ := f64_abs_decomp d
  apply BitVec.eq_of_toNat_eq
  rw [bv64_append_toNat_eq_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    show (4323455642275676160#64).toNat = 15360 * 2 ^ 48 by decide,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, habs_eq]
  have hdiv4 : (exp * 2 ^ 52 + mant) / 2 ^ 4 = exp * 2 ^ 48 + mant / 16 := by omega
  have hmod16 : (exp * 2 ^ 52 + mant) * 2 ^ 60 % 2 ^ 64 = (mant % 16) * 2 ^ 60 := by omega
  have hhi_lt : 15360 * 2 ^ 48 + (exp * 2 ^ 48 + mant / 16) < 2 ^ 64 := by omega
  have hlt128 : (exp + 15360) * 2 ^ 112 + mant * 2 ^ 60 < 2 ^ 128 := by
    have hm112 : mant * 2 ^ 60 < 2 ^ 112 := by
      calc mant * 2 ^ 60 < 2 ^ 52 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hmant_lt (by decide)
        _ = 2 ^ 112 := by rw [← Nat.pow_add]
    have h2 : 2 ^ 128 = 2 ^ 16 * 2 ^ 112 := by rw [← Nat.pow_add]
    have hle : (exp + 15360) * 2 ^ 112 + 2 ^ 112 ≤ 2 ^ 16 * 2 ^ 112 := by
      rw [show (exp + 15360) * 2 ^ 112 + 2 ^ 112 = (exp + 15360 + 1) * 2 ^ 112 by
        rw [Nat.add_mul (exp + 15360) 1, Nat.one_mul]]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [h2]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm112 _) hle
  rw [hdiv4, hmod16, Nat.mod_eq_of_lt hhi_lt, Nat.mod_eq_of_lt hlt128]
  have hp48 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by rw [← Nat.pow_add]
  have h16 : (mant / 16) * 2 ^ 64 + (mant % 16) * 2 ^ 60 = mant * 2 ^ 60 := by
    have hp4 : 2 ^ 64 = 16 * 2 ^ 60 := by
      show 2 ^ 64 = 2 ^ 4 * 2 ^ 60; rw [← Nat.pow_add]
    rw [hp4, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (mant / 16) 16, Nat.div_add_mod]
  have hadd : 15360 * 2 ^ 48 + exp * 2 ^ 48 = (exp + 15360) * 2 ^ 48 := by
    rw [Nat.add_comm, ← Nat.add_mul]
  calc (15360 * 2 ^ 48 + (exp * 2 ^ 48 + mant / 16)) * 2 ^ 64 + mant % 16 * 2 ^ 60
      = ((exp + 15360) * 2 ^ 48 + mant / 16) * 2 ^ 64 + mant % 16 * 2 ^ 60 := by
          rw [← Nat.add_assoc, hadd]
    _ = (exp + 15360) * (2 ^ 48 * 2 ^ 64) + ((mant / 16) * 2 ^ 64 + mant % 16 * 2 ^ 60) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    _ = (exp + 15360) * 2 ^ 112 + mant * 2 ^ 60 := by rw [hp48, h16]

private theorem f64_infnan_hi_lo (d : BitVec 64) (hexp2047 : (d.extractLsb' 52 11).toNat = 2047) :
    let absD := d &&& 9223372036854775807#64
    let mant := (d.extractLsb' 0 52).toNat
    (((absD >>> 4) ||| 9223090561878065152#64) ++ (absD <<< 60)) =
      BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant * 2 ^ 60) := by
  intro absD mant
  have ⟨habs_eq, _, hmant_lt⟩ := f64_abs_decomp d
  have hdiv4 : (absD >>> 4).toNat = 2047 * 2 ^ 48 + mant / 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, habs_eq, hexp2047]; omega
  have hor_hi : ((absD >>> 4) ||| 9223090561878065152#64).toNat = 0x7fff * 2 ^ 48 + mant / 16 := by
    have hbv : (absD >>> 4) ||| 9223090561878065152#64 =
        BitVec.ofNat 64 (0x7fff * 2 ^ 48 + mant / 16) := by
      have hm48 : (BitVec.ofNat 64 (mant / 16)).toNat < 2 ^ 48 := by
        rw [BitVec.toNat_ofNat]; omega
      have h1 : absD >>> 4 = BitVec.ofNat 64 (mant / 16) ||| BitVec.ofNat 64 2047 <<< 48 := by
        apply BitVec.eq_of_toNat_eq
        rw [hdiv4, or_lsl48_eq_add _ 2047 hm48 (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (9223090561878065152#64 : BitVec 64) = BitVec.ofNat 64 0x7fff <<< 48 := by decide
      have h3 : (BitVec.ofNat 64 2047 <<< 48 ||| BitVec.ofNat 64 0x7fff <<< 48) =
          BitVec.ofNat 64 0x7fff <<< 48 := by decide
      rw [h1, h2, BitVec.or_assoc, h3]
      apply BitVec.eq_of_toNat_eq
      rw [or_lsl48_eq_add _ 0x7fff hm48 (by decide), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_append_toNat_eq_add, hor_hi, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, habs_eq, hexp2047]
  have hmod16 : (2047 * 2 ^ 52 + mant) * 2 ^ 60 % 2 ^ 64 = mant % 16 * 2 ^ 60 := by omega
  have hlt128 : 0x7fff * 2 ^ 112 + mant * 2 ^ 60 < 2 ^ 128 := by omega
  rw [hmod16, Nat.mod_eq_of_lt hlt128]
  omega

private theorem f64_subnormal_hi_lo (d : BitVec 64)
    (hexp0 : (d.extractLsb' 52 11).toNat = 0) (hmant_ne : (d.extractLsb' 0 52).toNat ≠ 0) :
    let absD := d &&& 9223372036854775807#64
    let mant := (d.extractLsb' 0 52).toNat
    let k := Nat.log2 mant
    let clz := BitVec.ofNat 64 (bvClz absD)
    let sh32 := BitVec.truncate 32 clz + 49#32
    let sh64 := BitVec.zeroExtend 64 sh32
    let exp32 := 15361#32 - (BitVec.truncate 32 clz + 117#32 &&& 127#32)
    let hiPre := if (sh64 &&& 64#64 != 0#64) = true then
        absD <<< (sh64.toNat % 64)
      else
        absD >>> 1 >>> ((BitVec.zeroExtend 64 (~~~sh32)).toNat % 64)
    let hi := (hiPre ^^^ 281474976710656#64) ||| (BitVec.zeroExtend 64 exp32 <<< 48)
    let lo := if (sh64 &&& 64#64 != 0#64) = true then 0#64 else absD <<< (sh64.toNat % 64)
    (hi ++ lo) = BitVec.ofNat 128 ((15309 + k) * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k)) := by
  intro absD mant k clz sh32 sh64 exp32 hiPre hi lo
  have ⟨habs_eq, _, hmant_lt⟩ := f64_abs_decomp d
  have habs_mant : absD.toNat = mant := by rw [habs_eq, hexp0]; omega
  have habs_ne : absD ≠ 0#64 := fun h => hmant_ne (by
    have h0 := congrArg BitVec.toNat h
    rw [habs_mant] at h0
    exact h0)
  have hk_le : 2 ^ k ≤ mant := Nat.log2_self_le hmant_ne
  have hk_lt : mant < 2 ^ (k + 1) := (Nat.log2_lt hmant_ne).mp (Nat.lt_succ_self k)
  have hk52 : k < 52 := by
    by_cases h : k < 52
    · exact h
    · have : 2 ^ 52 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hclz : bvClz absD = 63 - k := by
    rw [bvClz_eq_sub_log2 absD habs_ne, habs_mant]
  have hsh32_toNat : sh32.toNat = 112 - k := by
    simp only [sh32, clz, hclz, BitVec.toNat_add, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hsh64_toNat : sh64.toNat = 112 - k := by
    simp only [sh64, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hsh32_toNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hexp32_toNat : exp32.toNat = 15309 + k := by
    simp only [exp32, clz, hclz, BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_add,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h127 : (127 : Nat) = 2 ^ 7 - 1 := by decide
    have hm : ((63 - k) % 2 ^ 64 % 2 ^ 32 + 117) % 2 ^ 32 &&& 127 =
        (((63 - k) % 2 ^ 64 % 2 ^ 32 + 117) % 2 ^ 32) % 128 := by
      rw [h127, Nat.and_two_pow_sub_one_eq_mod]
    rw [hm]; omega
  have hexp64 : BitVec.zeroExtend 64 exp32 = BitVec.ofNat 64 (15309 + k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hexp32_toNat, BitVec.toNat_ofNat]
  have hbit6 : (sh64 &&& 64#64 != 0#64) = decide (k ≤ 48) := by
    rw [testBit6_eq_decide sh64 (by omega), hsh64_toNat]
    by_cases h : k ≤ 48
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  have hlt128 : (15309 + k) * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 128 := by
    have hdiff : mant - 2 ^ k < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have hm112 : (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 112 := by
      calc (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ k * 2 ^ (112 - k) :=
            Nat.mul_lt_mul_of_pos_right hdiff (Nat.pow_pos (by decide))
        _ = 2 ^ 112 := by rw [← Nat.pow_add, show k + (112 - k) = 112 by omega]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [bv64_append_toNat_eq_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
  by_cases hk48 : k ≤ 48
  · have hmod : sh64.toNat % 64 = 48 - k := by omega
    have hhiPre_eq : hiPre = absD <<< (48 - k) := by
      simp only [hiPre, hbit6, hk48, decide_true, ↓reduceIte, hmod]
    have hlo_eq : lo = 0#64 := by
      simp only [lo, hbit6, hk48, decide_true, ↓reduceIte]
    have hhiPre_toNat : hiPre.toNat = mant * 2 ^ (48 - k) := by
      rw [hhiPre_eq, BitVec.toNat_shiftLeft, habs_mant, Nat.shiftLeft_eq]
      have hbound : mant * 2 ^ (48 - k) < 2 ^ 49 := by
        calc mant * 2 ^ (48 - k) < 2 ^ (k + 1) * 2 ^ (48 - k) :=
              Nat.mul_lt_mul_of_pos_right hk_lt (Nat.pow_pos (by decide))
          _ = 2 ^ 49 := by rw [← Nat.pow_add, show (k + 1) + (48 - k) = 49 by omega]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hbound (by decide))
    have hpow48 : 2 ^ 48 = 2 ^ k * 2 ^ (48 - k) := by
      rw [← Nat.pow_add, show k + (48 - k) = 48 by omega]
    have hhiPre_ge : 2 ^ 48 ≤ hiPre.toNat := by
      rw [hhiPre_toNat, hpow48]; exact Nat.mul_le_mul_right _ hk_le
    have hhiPre_lt : hiPre.toNat < 2 ^ 49 := by
      rw [hhiPre_toNat]
      calc mant * 2 ^ (48 - k) < 2 ^ (k + 1) * 2 ^ (48 - k) :=
            Nat.mul_lt_mul_of_pos_right hk_lt (Nat.pow_pos (by decide))
        _ = 2 ^ 49 := by rw [← Nat.pow_add, show (k + 1) + (48 - k) = 49 by omega]
    have hxor : (hiPre ^^^ 281474976710656#64).toNat = (mant - 2 ^ k) * 2 ^ (48 - k) := by
      rw [xor_pow48_of_hi48 hiPre hhiPre_ge hhiPre_lt, hhiPre_toNat, hpow48, Nat.sub_mul]
    have hxor_lt : (hiPre ^^^ 281474976710656#64).toNat < 2 ^ 48 := by
      rw [xor_pow48_of_hi48 hiPre hhiPre_ge hhiPre_lt]; omega
    have hhi_toNat : hi.toNat = (15309 + k) * 2 ^ 48 + (mant - 2 ^ k) * 2 ^ (48 - k) := by
      dsimp only [hi]
      rw [hexp64, or_lsl48_eq_add _ (15309 + k) hxor_lt (by omega), hxor]
    rw [hhi_toNat, hlo_eq, show (0#64).toNat = 0 by rfl, Nat.add_zero]
    have hp1 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by rw [← Nat.pow_add]
    have hp2 : 2 ^ (48 - k) * 2 ^ 64 = 2 ^ (112 - k) := by
      rw [← Nat.pow_add, show (48 - k) + 64 = 112 - k by omega]
    rw [Nat.add_mul, Nat.mul_assoc, hp1, Nat.mul_assoc, hp2]
  · have hmod : sh64.toNat % 64 = 112 - k := by omega
    have hnot_sh : (BitVec.zeroExtend 64 (~~~sh32)).toNat % 64 = k - 49 := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, hsh32_toNat]
      omega
    have hhiPre_eq : hiPre = absD >>> 1 >>> (k - 49) := by
      simp only [hiPre, hbit6, hk48, decide_false, Bool.false_eq_true, ↓reduceIte, hnot_sh]
    have hlo_eq : lo = absD <<< (112 - k) := by
      simp only [lo, hbit6, hk48, decide_false, Bool.false_eq_true, ↓reduceIte, hmod]
    have hhiPre_toNat : hiPre.toNat = mant / 2 ^ (k - 48) := by
      rw [hhiPre_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, habs_mant,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← Nat.pow_add, show 1 + (k - 49) = k - 48 by omega]
    have hhiPre_ge : 2 ^ 48 ≤ hiPre.toNat := by
      rw [hhiPre_toNat]
      have hp : 2 ^ k = 2 ^ 48 * 2 ^ (k - 48) := by
        rw [← Nat.pow_add, show 48 + (k - 48) = k by omega]
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
    have hhiPre_lt : hiPre.toNat < 2 ^ 49 := by
      rw [hhiPre_toNat]
      have hp : 2 ^ (k + 1) = 2 ^ 49 * 2 ^ (k - 48) := by
        rw [← Nat.pow_add, show 49 + (k - 48) = k + 1 by omega]
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)
    have hxor : (hiPre ^^^ 281474976710656#64).toNat = (mant - 2 ^ k) / 2 ^ (k - 48) := by
      rw [xor_pow48_of_hi48 hiPre hhiPre_ge hhiPre_lt, hhiPre_toNat]
      have hp : 2 ^ k = 2 ^ 48 * 2 ^ (k - 48) := by
        rw [← Nat.pow_add, show 48 + (k - 48) = k by omega]
      have hsub : mant = (mant - 2 ^ k) + 2 ^ 48 * 2 ^ (k - 48) := by omega
      have hdiv_sub : ((mant - 2 ^ k) + 2 ^ 48 * 2 ^ (k - 48)) / 2 ^ (k - 48) =
          (mant - 2 ^ k) / 2 ^ (k - 48) + 2 ^ 48 :=
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))
      rw [← hsub] at hdiv_sub
      omega
    have hxor_lt : (hiPre ^^^ 281474976710656#64).toNat < 2 ^ 48 := by
      rw [xor_pow48_of_hi48 hiPre hhiPre_ge hhiPre_lt]; omega
    have hhi_toNat : hi.toNat = (15309 + k) * 2 ^ 48 + (mant - 2 ^ k) / 2 ^ (k - 48) := by
      dsimp only [hi]
      rw [hexp64, or_lsl48_eq_add _ (15309 + k) hxor_lt (by omega), hxor]
    have hlo_toNat : lo.toNat = ((mant - 2 ^ k) * 2 ^ (112 - k)) % 2 ^ 64 := by
      rw [hlo_eq, BitVec.toNat_shiftLeft, habs_mant, Nat.shiftLeft_eq]
      have hsub : mant * 2 ^ (112 - k) = (mant - 2 ^ k) * 2 ^ (112 - k) + 2 ^ 48 * 2 ^ 64 := by
        have hp1 : 2 ^ k * 2 ^ (112 - k) = 2 ^ 112 := by
          rw [← Nat.pow_add, show k + (112 - k) = 112 by omega]
        have hp2 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by rw [← Nat.pow_add]
        have hsum : mant = (mant - 2 ^ k) + 2 ^ k := by omega
        calc mant * 2 ^ (112 - k)
            = ((mant - 2 ^ k) + 2 ^ k) * 2 ^ (112 - k) := by rw [← hsum]
          _ = (mant - 2 ^ k) * 2 ^ (112 - k) + 2 ^ k * 2 ^ (112 - k) := Nat.add_mul _ _ _
          _ = (mant - 2 ^ k) * 2 ^ (112 - k) + 2 ^ 48 * 2 ^ 64 := by rw [hp1, ← hp2]
      rw [hsub, Nat.add_mul_mod_self_right]
    have hdiv64_eq : ((mant - 2 ^ k) * 2 ^ (112 - k)) / 2 ^ 64 = (mant - 2 ^ k) / 2 ^ (k - 48) := by
      have hp : 2 ^ 64 = 2 ^ (112 - k) * 2 ^ (k - 48) := by
        rw [← Nat.pow_add, show (112 - k) + (k - 48) = 64 by omega]
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    rw [hhi_toNat, hlo_toNat]
    have hp1 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by rw [← Nat.pow_add]
    rw [Nat.add_mul, Nat.mul_assoc, hp1, ← hdiv64_eq, Nat.add_assoc]
    have hdm := Nat.div_add_mod ((mant - 2 ^ k) * 2 ^ (112 - k)) (2 ^ 64)
    rw [Nat.mul_comm (2 ^ 64)] at hdm
    rw [hdm]

/-! ## 2. `__extenddftf2` (`47` insns, `stackNeed = 32`, `0` relocs) -/

public section

/-- `compiler_rt` `__extenddftf2(d)` contract: exact widening conversion from `binary64` (`d0`)
    to `binary128` (`q0`). -/
@[expose] def extenddftf2Spec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = f64ToF128 (rb.simd.v0.truncate 64)⌝

#derive_abi_frames extenddftf2Spec

end

private def extenddftf2V4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ v0 : BitVec 128, args = [.v128 v0]⌝
  post := fun args rets =>
    match args with
    | [.v128 v0] => ⌜rets = [.v128 (f64ToF128 (v0.truncate 64))]⌝
    | _ => ⌜False⌝

private theorem extenddftf2_wp (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64) :
    let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr extenddftf2_ccTable
    let P : MidProg := MidProg.add MidProg.empty 0 { fn := extenddftf2_l2, cc := 0 }
    ∀ args, extenddftf2V4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 args (extenddftf2V4Spec.post args) := by
  intro ext P args
  simp only [extenddftf2V4Spec]
  refine pure_elim fun ⟨v0, hArgs⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8]
  prog_enter
  refine wpOps_isaRaw_fmovXFromD rfl ?_
  prog_steps
  have ⟨habs_eq, hexp_lt, hmant_lt⟩ := f64_abs_decomp (v0.truncate 64)
  have habs_lt : (v0.truncate 64 &&& 9223372036854775807#64).toNat < 2 ^ 63 := by omega
  have habs_div : (v0.truncate 64 &&& 9223372036854775807#64).toNat / 2 ^ 52 =
      ((v0.truncate 64).extractLsb' 52 11).toNat := by omega
  split
  · rename_i hspec
    have h0or2047 : ((v0.truncate 64).extractLsb' 52 11).toNat = 0 ∨
        ((v0.truncate 64).extractLsb' 52 11).toNat = 2047 := by
      rw [f64_normal_cond _ habs_lt, habs_div] at hspec
      simpa using hspec
    prog_steps
    split
    · rename_i hnot2047
      have hexp0 : ((v0.truncate 64).extractLsb' 52 11).toNat = 0 := by
        have hne2047 : ((v0.truncate 64).extractLsb' 52 11).toNat ≠ 2047 := by
          simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            show (2047#64).toNat = 2047 by rfl, habs_div, decide_eq_true_eq] at hnot2047
          omega
        rcases h0or2047 with h | h
        · exact h
        · exact absurd h hne2047
      prog_steps
      split
      · rename_i hzero
        have hz : v0.truncate 64 &&& 9223372036854775807#64 = 0#64 := by
          simpa [beq_iff_eq] using hzero
        have hmant0 : ((v0.truncate 64).extractLsb' 0 52).toNat = 0 := by
          have := congrArg BitVec.toNat hz
          rw [habs_eq, hexp0] at this
          have : (0#64).toNat = 0 := rfl
          omega
        prog_steps
        refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
        prog_steps; prog_reclaim
        refine pure_intro (congrArg (fun v => [Val.v128 v]) ?_)
        rw [bv64_or_sign_append, hz]
        simp [f64ToF128, hexp0, hmant0]
      · rename_i hnz
        have hmant_ne : ((v0.truncate 64).extractLsb' 0 52).toNat ≠ 0 := by
          intro h0
          apply hnz
          simp only [beq_iff_eq]
          apply BitVec.eq_of_toNat_eq
          rw [habs_eq, hexp0, h0]; rfl
        prog_enter; prog_pure_n 14; prog_steps
        refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
        prog_steps; prog_reclaim
        refine pure_intro (congrArg (fun v => [Val.v128 v]) ?_)
        rw [bv64_or_sign_append, f64_subnormal_hi_lo (v0.truncate 64) hexp0 hmant_ne]
        have hbeq0 : (((v0.truncate 64).extractLsb' 0 52).toNat == 0) = false :=
          beq_eq_false_iff_ne.mpr hmant_ne
        simp only [f64ToF128, hexp0, beq_self_eq_true, ↓reduceIte, hbeq0, Bool.false_eq_true]
    · rename_i h2047
      have hexp2047 : ((v0.truncate 64).extractLsb' 52 11).toNat = 2047 := by
        simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          show (2047#64).toNat = 2047 by rfl, habs_div, decide_eq_true_eq, Nat.not_lt] at h2047
        omega
      prog_steps
      refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
      prog_steps; prog_reclaim
      refine pure_intro (congrArg (fun v => [Val.v128 v]) ?_)
      rw [bv64_or_sign_append, f64_infnan_hi_lo (v0.truncate 64) hexp2047]
      simp only [f64ToF128, hexp2047, beq_self_eq_true, ↓reduceIte]
      rfl
  · rename_i hnorm
    have hbounds : 1 ≤ ((v0.truncate 64).extractLsb' 52 11).toNat ∧
        ((v0.truncate 64).extractLsb' 52 11).toNat ≤ 2046 := by
      rw [f64_normal_cond _ habs_lt, habs_div] at hnorm
      simp only [decide_eq_true_eq, not_or] at hnorm
      omega
    prog_steps
    refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
    prog_steps; prog_reclaim
    refine pure_intro (congrArg (fun v => [Val.v128 v]) ?_)
    rw [bv64_or_sign_append, f64_normal_hi_lo (v0.truncate 64) hbounds.1 hbounds.2]
    have hne0 : (((v0.truncate 64).extractLsb' 52 11).toNat == 0) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    have hne2047 : (((v0.truncate 64).extractLsb' 52 11).toNat == 2047) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    simp only [f64ToF128, hne0, hne2047, Bool.false_eq_true, ↓reduceIte]

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `__extenddftf2`. -/
theorem extenddftf2_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom extenddftf2CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) extenddftf2Spec := by
  let pl' := constAtomAddrPlacement atom.id pl
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr atom.id) extenddftf2_ccTable
  have hOk : AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec extenddftf2_cc 32 extenddftf2V4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 32) (sym := 0)
      (ccId := 0) (cc := extenddftf2_cc) (sig := CallSig.mixed 0 1 0 1 32 .sysv)
      (fn := extenddftf2_l2) (spec := extenddftf2V4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl ?_ ?_
    · intro envCtx _ _ _ _
      exact extenddftf2_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
        (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
    · exact extenddftf2_wp onExit (fun _ => pl.atomAddr atom.id)
  refine hOk.conseq (Nat.le_refl 32) ?_ ?_
  · intro rb
    exact pure_intro ⟨rb.simd.v0, rfl⟩
  · intro rb rb'
    refine pure_elim fun h => ?_
    injection h with h0
    injection h0 with hval
    exact pure_intro hval

/-- `AtomId`-parametric ProofLib V5 proof for `__extenddftf2` over `extenddftf2AtomOf id`. -/
theorem extenddftf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (extenddftf2AtomOf id) pl) extenddftf2Spec :=
  extenddftf2_codeAtom_ok onExit (extenddftf2AtomOf id) pl (matches_extenddftf2AtomOf id)

/-- Symbol-address ProofLib V5 proof for `__extenddftf2` over any matching `CodeAtom`. -/
theorem extenddftf2_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__extenddftf2" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom extenddftf2CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx extenddftf2Spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (extenddftf2_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `__extenddftf2` over `extenddftf2AtomOf id`. -/
theorem extenddftf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__extenddftf2" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (extenddftf2AtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx extenddftf2Spec :=
  extenddftf2_codeAtom_sym_ok hsym hcode (matches_extenddftf2AtomOf id)

end

/-! ## 3. `__extendsftf2` (`47` insns, `stackNeed = 32`, `0` relocs) -/

private theorem f32_abs_decomp (s : BitVec 32) :
    let absS := s &&& 2147483647#32
    let exp := (s.extractLsb' 23 8).toNat
    let mant := (s.extractLsb' 0 23).toNat
    absS.toNat = exp * 2 ^ 23 + mant ∧ exp < 256 ∧ mant < 2 ^ 23 := by
  intro absS exp mant
  have hs := s.isLt
  have hexp : exp = (s.toNat % 2 ^ 31) / 2 ^ 23 := by
    dsimp only [exp]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  have hmant : mant = s.toNat % 2 ^ 23 := by
    dsimp only [mant]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have habs : absS.toNat = s.toNat % 2 ^ 31 := by
    dsimp only [absS]
    rw [BitVec.toNat_and, show (2147483647#32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, (s.extractLsb' 23 8).isLt, (s.extractLsb' 0 23).isLt⟩
  rw [habs, hexp, hmant]
  omega

private theorem f32_normal_cond (absS : BitVec 32) (habs : absS.toNat < 2 ^ 31) :
    ((126#32).ult ((absS - 8388608#32) >>> 24)) =
      decide (absS.toNat / 2 ^ 23 = 0 ∨ absS.toNat / 2 ^ 23 = 255) := by
  rw [BitVec.ult, BitVec.toNat_ushiftRight, BitVec.toNat_sub,
    show (8388608#32).toNat = 2 ^ 23 by decide,
    show (126#32).toNat = 126 by rfl, Nat.shiftRight_eq_div_pow]
  by_cases h0 : absS.toNat / 2 ^ 23 = 0
  · simp only [h0, true_or, decide_true, decide_eq_true_eq]; omega
  · by_cases h255 : absS.toNat / 2 ^ 23 = 255
    · simp only [h255, or_true, decide_true, decide_eq_true_eq]; omega
    · simp only [h0, h255, or_self, decide_false, decide_eq_false_iff_not]; omega

private theorem f32_normal_hi_lo (s : BitVec 32)
    (hge1 : 1 ≤ (s.extractLsb' 23 8).toNat) (hle254 : (s.extractLsb' 23 8).toNat ≤ 254) :
    let absS := s &&& 2147483647#32
    let exp := (s.extractLsb' 23 8).toNat
    let mant := (s.extractLsb' 0 23).toNat
    ((4575657221408423936#64 + (BitVec.zeroExtend 64 absS <<< 25)) ++ 0#64) =
      BitVec.ofNat 128 ((exp + 16256) * 2 ^ 112 + mant * 2 ^ 89) := by
  intro absS exp mant
  have ⟨habs_eq, hexp_lt, hmant_lt⟩ := f32_abs_decomp s
  apply BitVec.eq_of_toNat_eq
  rw [bv64_append_toNat_eq_add, show (0#64).toNat = 0 by rfl, Nat.add_zero,
    BitVec.toNat_add, show (4575657221408423936#64).toNat = 16256 * 2 ^ 48 by decide,
    BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans absS.isLt (by decide)), Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, habs_eq]
  have h1 : (exp * 2 ^ 23 + mant) * 2 ^ 25 < 2 ^ 64 := by omega
  have h2 : 16256 * 2 ^ 48 + (exp * 2 ^ 23 + mant) * 2 ^ 25 < 2 ^ 64 := by
    have hm48 : (exp * 2 ^ 23 + mant) * 2 ^ 25 < 256 * 2 ^ 48 := by omega
    have h64 : 2 ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← Nat.pow_add]
    have hle : 16256 * 2 ^ 48 + 256 * 2 ^ 48 ≤ 2 ^ 16 * 2 ^ 48 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
    rw [h64]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm48 _) hle
  have hlt128 : (exp + 16256) * 2 ^ 112 + mant * 2 ^ 89 < 2 ^ 128 := by
    have hm112 : mant * 2 ^ 89 < 2 ^ 112 := by
      calc mant * 2 ^ 89 < 2 ^ 23 * 2 ^ 89 := Nat.mul_lt_mul_of_pos_right hmant_lt (by decide)
        _ = 2 ^ 112 := by rw [← Nat.pow_add]
    have h128 : 2 ^ 128 = 2 ^ 16 * 2 ^ 112 := by rw [← Nat.pow_add]
    have hle : (exp + 16256) * 2 ^ 112 + 2 ^ 112 ≤ 2 ^ 16 * 2 ^ 112 := by
      rw [show (exp + 16256) * 2 ^ 112 + 2 ^ 112 = (exp + 16256 + 1) * 2 ^ 112 by
        rw [Nat.add_mul (exp + 16256) 1, Nat.one_mul]]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [h128]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm112 _) hle
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hlt128]
  have hp48 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by rw [← Nat.pow_add]
  have hp25 : 2 ^ 23 * 2 ^ 25 = 2 ^ 48 := by rw [← Nat.pow_add]
  have hp89 : 2 ^ 25 * 2 ^ 64 = 2 ^ 89 := by rw [← Nat.pow_add]
  have hadd : 16256 * 2 ^ 48 + exp * 2 ^ 48 = (exp + 16256) * 2 ^ 48 := by
    rw [Nat.add_comm, ← Nat.add_mul]
  calc (16256 * 2 ^ 48 + (exp * 2 ^ 23 + mant) * 2 ^ 25) * 2 ^ 64
      = (16256 * 2 ^ 48 + (exp * (2 ^ 23 * 2 ^ 25) + mant * 2 ^ 25)) * 2 ^ 64 := by
          rw [Nat.add_mul (exp * 2 ^ 23) mant (2 ^ 25), Nat.mul_assoc]
    _ = ((exp + 16256) * 2 ^ 48 + mant * 2 ^ 25) * 2 ^ 64 := by
          rw [hp25, ← Nat.add_assoc, hadd]
    _ = (exp + 16256) * (2 ^ 48 * 2 ^ 64) + mant * (2 ^ 25 * 2 ^ 64) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    _ = (exp + 16256) * 2 ^ 112 + mant * 2 ^ 89 := by rw [hp48, hp89]

private theorem zext64_and_mask32 (x : BitVec 32) :
    BitVec.zeroExtend 64 x &&& 4294967295#64 = BitVec.zeroExtend 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    show (4294967295#64).toNat = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]

private theorem f32_infnan_hi_lo (s : BitVec 32) (hexp255 : (s.extractLsb' 23 8).toNat = 255) :
    let absS := s &&& 2147483647#32
    let mant := (s.extractLsb' 0 23).toNat
    (((BitVec.zeroExtend 64 absS <<< 25) ||| 9223090561878065152#64) ++ 0#64) =
      BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant * 2 ^ 89) := by
  intro absS mant
  have ⟨habs_eq, _, hmant_lt⟩ := f32_abs_decomp s
  have hlsl : (BitVec.zeroExtend 64 absS <<< 25).toNat = 255 * 2 ^ 48 + mant * 2 ^ 25 := by
    rw [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans absS.isLt (by decide)), Nat.shiftLeft_eq, habs_eq, hexp255]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hor_hi : ((BitVec.zeroExtend 64 absS <<< 25) ||| 9223090561878065152#64).toNat =
      0x7fff * 2 ^ 48 + mant * 2 ^ 25 := by
    have hm48 : (BitVec.ofNat 64 (mant * 2 ^ 25)).toNat < 2 ^ 48 := by
      rw [BitVec.toNat_ofNat]; omega
    have h1 : BitVec.zeroExtend 64 absS <<< 25 =
        BitVec.ofNat 64 (mant * 2 ^ 25) ||| BitVec.ofNat 64 255 <<< 48 := by
      apply BitVec.eq_of_toNat_eq
      rw [hlsl, or_lsl48_eq_add _ 255 hm48 (by decide), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : (9223090561878065152#64 : BitVec 64) = BitVec.ofNat 64 0x7fff <<< 48 := by decide
    have h3 : (BitVec.ofNat 64 255 <<< 48 ||| BitVec.ofNat 64 0x7fff <<< 48) =
        BitVec.ofNat 64 0x7fff <<< 48 := by decide
    rw [h1, h2, BitVec.or_assoc, h3, or_lsl48_eq_add _ 0x7fff hm48 (by decide),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_append_toNat_eq_add, show (0#64).toNat = 0 by rfl, Nat.add_zero, hor_hi,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem f32_subnormal_hi_lo (s : BitVec 32)
    (hexp0 : (s.extractLsb' 23 8).toNat = 0) (hmant_ne : (s.extractLsb' 0 23).toNat ≠ 0) :
    let absS := s &&& 2147483647#32
    let mant := (s.extractLsb' 0 23).toNat
    let k := Nat.log2 mant
    let clz32 := BitVec.ofNat 32 (bvClz absS)
    let w9 := clz32 + 56#32 &&& 63#32
    let w10 := w9 + 89#32
    let sh64 := BitVec.zeroExtend 64 w10
    let exp32 := 16257#32 - w9
    (sh64 &&& 64#64 != 0#64) = true ∧
    ((((BitVec.zeroExtend 64 absS <<< (sh64.toNat % 64)) ^^^ 281474976710656#64) |||
        (BitVec.zeroExtend 64 exp32 <<< 48)) ++ 0#64) =
      BitVec.ofNat 128 ((16234 + k) * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k)) := by
  intro absS mant k clz32 w9 w10 sh64 exp32
  have ⟨habs_eq, _, hmant_lt⟩ := f32_abs_decomp s
  have habs_mant : absS.toNat = mant := by rw [habs_eq, hexp0]; omega
  have habs_ne : absS ≠ 0#32 := fun h => hmant_ne (by
    have h0 := congrArg BitVec.toNat h
    rw [habs_mant] at h0
    exact h0)
  have hk_le : 2 ^ k ≤ mant := Nat.log2_self_le hmant_ne
  have hk_lt : mant < 2 ^ (k + 1) := (Nat.log2_lt hmant_ne).mp (Nat.lt_succ_self k)
  have hk23 : k < 23 := by
    by_cases h : k < 23
    · exact h
    · have : 2 ^ 23 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hclz : bvClz absS = 31 - k := by
    rw [bvClz_eq_sub_log2 absS habs_ne, habs_mant]
  have hw9 : w9.toNat = 23 - k := by
    simp only [w9, clz32, hclz, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h63 : (63 : Nat) = 2 ^ 6 - 1 := by decide
    have hm : ((31 - k) % 2 ^ 32 + 56) % 2 ^ 32 &&& 63 =
        (((31 - k) % 2 ^ 32 + 56) % 2 ^ 32) % 64 := by
      rw [h63, Nat.and_two_pow_sub_one_eq_mod]
    rw [hm]; omega
  have hsh64 : sh64.toNat = 112 - k := by
    simp only [sh64, w10, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_add, hw9, show (89#32).toNat = 89 by rfl]
    omega
  have hbit6 : (sh64 &&& 64#64 != 0#64) = true := by
    rw [testBit6_eq_decide sh64 (by omega), hsh64]
    simp [show 64 ≤ 112 - k by omega]
  refine ⟨hbit6, ?_⟩
  have hmod : sh64.toNat % 64 = 48 - k := by omega
  have hexp64 : BitVec.zeroExtend 64 exp32 = BitVec.ofNat 64 (16234 + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [exp32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_sub, hw9, BitVec.toNat_ofNat]
    omega
  have hshift_toNat : (BitVec.zeroExtend 64 absS <<< (48 - k)).toNat = mant * 2 ^ (48 - k) := by
    rw [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans absS.isLt (by decide)), habs_mant, Nat.shiftLeft_eq]
    have hbound : mant * 2 ^ (48 - k) < 2 ^ 49 := by
      calc mant * 2 ^ (48 - k) < 2 ^ (k + 1) * 2 ^ (48 - k) :=
            Nat.mul_lt_mul_of_pos_right hk_lt (Nat.pow_pos (by decide))
        _ = 2 ^ 49 := by rw [← Nat.pow_add, show (k + 1) + (48 - k) = 49 by omega]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hbound (by decide))
  have hpow48 : 2 ^ 48 = 2 ^ k * 2 ^ (48 - k) := by
    rw [← Nat.pow_add, show k + (48 - k) = 48 by omega]
  have hshift_ge : 2 ^ 48 ≤ (BitVec.zeroExtend 64 absS <<< (48 - k)).toNat := by
    rw [hshift_toNat, hpow48]; exact Nat.mul_le_mul_right _ hk_le
  have hshift_lt : (BitVec.zeroExtend 64 absS <<< (48 - k)).toNat < 2 ^ 49 := by
    rw [hshift_toNat]
    calc mant * 2 ^ (48 - k) < 2 ^ (k + 1) * 2 ^ (48 - k) :=
          Nat.mul_lt_mul_of_pos_right hk_lt (Nat.pow_pos (by decide))
      _ = 2 ^ 49 := by rw [← Nat.pow_add, show (k + 1) + (48 - k) = 49 by omega]
  have hxor : ((BitVec.zeroExtend 64 absS <<< (48 - k)) ^^^ 281474976710656#64).toNat =
      (mant - 2 ^ k) * 2 ^ (48 - k) := by
    rw [xor_pow48_of_hi48 _ hshift_ge hshift_lt, hshift_toNat, hpow48, Nat.sub_mul]
  have hlt128 : (16234 + k) * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 128 := by
    have hdiff : mant - 2 ^ k < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have hm112 : (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 112 := by
      calc (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ k * 2 ^ (112 - k) :=
            Nat.mul_lt_mul_of_pos_right hdiff (Nat.pow_pos (by decide))
        _ = 2 ^ 112 := by rw [← Nat.pow_add, show k + (112 - k) = 112 by omega]
    omega
  have hxor_lt : ((BitVec.zeroExtend 64 absS <<< (48 - k)) ^^^ 281474976710656#64).toNat < 2 ^ 48 := by
    rw [xor_pow48_of_hi48 _ hshift_ge hshift_lt]; omega
  apply BitVec.eq_of_toNat_eq
  rw [bv64_append_toNat_eq_add, show (0#64).toNat = 0 by rfl, Nat.add_zero, hmod, hexp64,
    or_lsl48_eq_add _ (16234 + k) hxor_lt (by omega), hxor,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
  have hp1 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by rw [← Nat.pow_add]
  have hp2 : 2 ^ (48 - k) * 2 ^ 64 = 2 ^ (112 - k) := by
    rw [← Nat.pow_add, show (48 - k) + 64 = 112 - k by omega]
  rw [Nat.add_mul, Nat.mul_assoc, hp1, Nat.mul_assoc, hp2]

public section

/-- `compiler_rt` `__extendsftf2(s)` contract: exact widening conversion from `binary32` (`s0`)
    to `binary128` (`q0`). -/
@[expose] def extendsftf2Spec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0 = f32ToF128 (rb.simd.v0.truncate 32)⌝

#derive_abi_frames extendsftf2Spec

end

private def extendsftf2V4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ v0 : BitVec 128, args = [.v128 v0]⌝
  post := fun args rets =>
    match args with
    | [.v128 v0] => ⌜rets = [.v128 (f32ToF128 (v0.truncate 32))]⌝
    | _ => ⌜False⌝

private theorem extendsftf2_wp (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64) :
    let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr extendsftf2_ccTable
    let P : MidProg := MidProg.add MidProg.empty 0 { fn := extendsftf2_l2, cc := 0 }
    ∀ args, extendsftf2V4Spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 args (extendsftf2V4Spec.post args) := by
  intro ext P args
  simp only [extendsftf2V4Spec]
  refine pure_elim fun ⟨v0, hArgs⟩ => ?_
  subst hArgs
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8]
  prog_enter
  refine wpOps_isaRaw_fmovWFromS rfl ?_
  prog_steps
  have ⟨habs_eq, hexp_lt, hmant_lt⟩ := f32_abs_decomp (v0.truncate 32)
  have habs_lt : (v0.truncate 32 &&& 2147483647#32).toNat < 2 ^ 31 := by omega
  have habs_div : (v0.truncate 32 &&& 2147483647#32).toNat / 2 ^ 23 =
      ((v0.truncate 32).extractLsb' 23 8).toNat := by omega
  split
  · rename_i hspec
    have h0or255 : ((v0.truncate 32).extractLsb' 23 8).toNat = 0 ∨
        ((v0.truncate 32).extractLsb' 23 8).toNat = 255 := by
      rw [f32_normal_cond _ habs_lt, habs_div] at hspec
      simpa using hspec
    prog_steps
    split
    · rename_i hnot255
      have hexp0 : ((v0.truncate 32).extractLsb' 23 8).toNat = 0 := by
        have hne255 : ((v0.truncate 32).extractLsb' 23 8).toNat ≠ 255 := by
          simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            show (255#32).toNat = 255 by rfl, habs_div, decide_eq_true_eq] at hnot255
          omega
        rcases h0or255 with h | h
        · exact h
        · exact absurd h hne255
      prog_steps
      split
      · rename_i hzero
        have hz : v0.truncate 32 &&& 2147483647#32 = 0#32 := by
          simpa [beq_iff_eq] using hzero
        have hmant0 : ((v0.truncate 32).extractLsb' 0 23).toNat = 0 := by
          have := congrArg BitVec.toNat hz
          rw [habs_eq, hexp0] at this
          have : (0#32).toNat = 0 := rfl
          omega
        prog_steps
        refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
        prog_steps; prog_reclaim
        refine pure_intro (congrArg (fun v => [Val.v128 v]) ?_)
        rw [bv32_sign_lsl32_eq]
        simp only [f32ToF128, hexp0, hmant0, beq_self_eq_true, ↓reduceIte]
        cases (v0.truncate 32).msb <;> decide
      · rename_i hnz
        have hmant_ne : ((v0.truncate 32).extractLsb' 0 23).toNat ≠ 0 := by
          intro h0
          apply hnz
          simp only [beq_iff_eq]
          apply BitVec.eq_of_toNat_eq
          rw [habs_eq, hexp0, h0]; rfl
        prog_enter; prog_pure_n 14; prog_steps
        refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
        prog_steps; prog_reclaim
        refine pure_intro (congrArg (fun v => [Val.v128 v]) ?_)
        have ⟨hbit6, hval⟩ := f32_subnormal_hi_lo (v0.truncate 32) hexp0 hmant_ne
        rw [bv64_or_sign32_append]
        simp only [hbit6, ↓reduceIte]
        rw [hval]
        have hbeq0 : (((v0.truncate 32).extractLsb' 0 23).toNat == 0) = false :=
          beq_eq_false_iff_ne.mpr hmant_ne
        simp only [f32ToF128, hexp0, beq_self_eq_true, ↓reduceIte, hbeq0, Bool.false_eq_true]
    · rename_i h255
      have hexp255 : ((v0.truncate 32).extractLsb' 23 8).toNat = 255 := by
        simp only [BitVec.ult, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          show (255#32).toNat = 255 by rfl, habs_div, decide_eq_true_eq, Nat.not_lt] at h255
        omega
      prog_steps
      refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
      prog_steps; prog_reclaim
      refine pure_intro (congrArg (fun v => [Val.v128 v]) ?_)
      rw [bv64_or_sign32_append, zext64_and_mask32, f32_infnan_hi_lo (v0.truncate 32) hexp255]
      simp only [f32ToF128, hexp255, beq_self_eq_true, ↓reduceIte]
      rfl
  · rename_i hnorm
    have hbounds : 1 ≤ ((v0.truncate 32).extractLsb' 23 8).toNat ∧
        ((v0.truncate 32).extractLsb' 23 8).toNat ≤ 254 := by
      rw [f32_normal_cond _ habs_lt, habs_div] at hnorm
      simp only [decide_eq_true_eq, not_or] at hnorm
      omega
    prog_steps
    refine Entails.trans (ptsTo_merge_w64_to_w128 (ab 0) _ _ _) ?_
    prog_steps; prog_reclaim
    refine pure_intro (congrArg (fun v => [Val.v128 v]) ?_)
    rw [bv64_or_sign32_append, f32_normal_hi_lo (v0.truncate 32) hbounds.1 hbounds.2]
    have hne0 : (((v0.truncate 32).extractLsb' 23 8).toNat == 0) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    have hne255 : (((v0.truncate 32).extractLsb' 23 8).toNat == 255) = false :=
      beq_eq_false_iff_ne.mpr (by omega)
    simp only [f32ToF128, hne0, hne255, Bool.false_eq_true, ↓reduceIte]

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `__extendsftf2`. -/
theorem extendsftf2_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom extendsftf2CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) extendsftf2Spec := by
  let pl' := constAtomAddrPlacement atom.id pl
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr atom.id) extendsftf2_ccTable
  have hOk : AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec extendsftf2_cc 32 extendsftf2V4Spec) .sysv := by
    refine abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 32) (sym := 0)
      (ccId := 0) (cc := extendsftf2_cc) (sig := CallSig.mixed 0 1 0 1 32 .sysv)
      (fn := extendsftf2_l2) (spec := extendsftf2V4Spec)
      (fun _ _ _ _ _ h => False.elim h) rfl rfl ?_ ?_
    · intro envCtx _ _ _ _
      exact extendsftf2_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx
        (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
        (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
    · exact extendsftf2_wp onExit (fun _ => pl.atomAddr atom.id)
  refine hOk.conseq (Nat.le_refl 32) ?_ ?_
  · intro rb
    exact pure_intro ⟨rb.simd.v0, rfl⟩
  · intro rb rb'
    refine pure_elim fun h => ?_
    injection h with h0
    injection h0 with hval
    exact pure_intro hval

/-- `AtomId`-parametric ProofLib V5 proof for `__extendsftf2` over `extendsftf2AtomOf id`. -/
theorem extendsftf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (extendsftf2AtomOf id) pl) extendsftf2Spec :=
  extendsftf2_codeAtom_ok onExit (extendsftf2AtomOf id) pl (matches_extendsftf2AtomOf id)

/-- Symbol-address ProofLib V5 proof for `__extendsftf2` over any matching `CodeAtom`. -/
theorem extendsftf2_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__extendsftf2" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom extendsftf2CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__extendsftf2") ctx extendsftf2Spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (extendsftf2_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-address ProofLib V5 proof for `__extendsftf2` over `extendsftf2AtomOf id`. -/
theorem extendsftf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__extendsftf2" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (extendsftf2AtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__extendsftf2") ctx extendsftf2Spec :=
  extendsftf2_codeAtom_sym_ok hsym hcode (matches_extendsftf2AtomOf id)

end

/-! ## 4. `frexpl` (`67` insns, `stackNeed = 80 + unordStack`, `1` `.sym "__unordtf2"` call reloc) -/

public section

/-- Callee contract for `__unordtf2(a, b)` required by `frexpl` (`stackNeed` parameterized so
    `Extend.lean` stays independent of any sibling proof module). -/
@[expose] def frexplUnordCalleeSpec (unordStack : Nat := 48) : AbiSpec where
  stackNeed := unordStack
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = f128Unord rb.simd.v0 rb.simd.v1⌝

#derive_abi_frames frexplUnordCalleeSpec

/-- Musl / Zig 0.17.1 `frexpl(long double x, int *e)` contract: stores the base-2 exponent
    `(frexplModel x).2` at `*e` and returns `(frexplModel x).1` in `q0`. -/
@[expose] def frexplSpec (ePtr : BitVec 64) (oldE : BitVec 32)
    (unordStack : Nat := 48) : AbiSpec where
  stackNeed := 80 + unordStack
  pre := fun rb => ⌜rb.x0 = ePtr⌝ ∗ ptsToU32 ePtr .full oldE
  post := fun rb rb' =>
    ptsToU32 ePtr .full (frexplModel rb.simd.v0).2 ∗
      ⌜rb'.simd.v0 = (frexplModel rb.simd.v0).1⌝

#derive_abi_frames frexplSpec

end

private def frexplUnordV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args => ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post := fun args rets =>
    match args with
    | [.v128 a, .v128 b] => ⌜rets = [.int .w64 (f128Unord a b)]⌝
    | _ => ⌜False⌝

private def frexplV4Spec (ePtr : BitVec 64) (oldE : BitVec 32) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ v0 : BitVec 128, args = [.int .w64 ePtr, .v128 v0]⌝ ∗ ptsToU32 ePtr .full oldE
  post := fun args rets =>
    match args with
    | [.int .w64 _, .v128 v0] =>
      ptsToU32 ePtr .full (frexplModel v0).2 ∗ ⌜rets = [.v128 (frexplModel v0).1]⌝
    | _ => ⌜False⌝

private theorem sep_intro_pure_left {φ : Prop} {P : SepProp} (h : φ) : P ⊢ ⌜φ⌝ ∗ P := by
  have h1 : (emp ∗ P) ⊢ (⌜φ⌝ ∗ P) := sepConj_mono (pure_intro h) (Entails.refl P)
  rwa [emp_sepConj] at h1

private theorem ptsTo_encodeLE_w32_eq_ptsToU32 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (Val.encodeLE MemW.w32 (Val.int W.w32 w)) = ptsToU32 p .full w := by
  rfl

private theorem ptsTo_merge_w64_at16 (base : BitVec 64) (lo hi : BitVec 64) (R : SepProp) :
    (ptsTo (base + 24#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 hi)) ∗
      ptsTo (base + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 lo)) ∗ R) ⊢
    (ptsTo (base + 16#64) .full (AsmCore.leBytes128 (hi ++ lo)) ∗ R) := by
  rw [show base + 24#64 = (base + 16#64) + 8#64 by bv_omega]
  exact ptsTo_merge_w64_to_w128 (base + 16#64) lo hi R

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi64)
    · have hi := congrArg (fun v => v.getLsbD i) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi
      rw [BitVec.getLsbD_zero]
      exact (Bool.or_eq_false_iff.mp hi).1
    · have hi := congrArg (fun v => v.getLsbD i) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi
      rw [BitVec.getLsbD_zero]
      exact (Bool.or_eq_false_iff.mp hi).2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem or_lsl_eq_add (a b : BitVec 64) (s : Nat) (hs : s ≤ 64)
    (ha : a.toNat < 2 ^ s) (hb : b.toNat < 2 ^ (64 - s)) :
    (a ||| (b <<< s)).toNat = b.toNat * 2 ^ s + a.toNat := by
  have hlt : b.toNat * 2 ^ s + a.toNat < 2 ^ 64 := by
    have h1 : (b.toNat + 1) * 2 ^ s ≤ 2 ^ (64 - s) * 2 ^ s :=
      Nat.mul_le_mul_right _ (by omega)
    have hp : 2 ^ (64 - s) * 2 ^ s = 2 ^ 64 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hs]
    rw [hp, Nat.add_mul, Nat.one_mul] at h1
    omega
  have hbv : a ||| (b <<< s) = BitVec.ofNat 64 (b.toNat * 2 ^ s + a.toNat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hlt_s : i < s
    · simp only [hlt_s, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
      rw [BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hp : 2 ^ s = 2 ^ i * 2 ^ (s - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (b.toNat * 2 ^ s + a.toNat) / 2 ^ i = b.toNat * 2 ^ (s - i) + a.toNat / 2 ^ i := by
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm b.toNat (2 ^ i), Nat.mul_assoc]
        exact Nat.mul_add_div (Nat.pow_pos (a := 2) (n := i) (by decide)) (b.toNat * 2 ^ (s - i)) a.toNat
      have heven : (b.toNat * 2 ^ (s - i)) % 2 = 0 := by
        let m := s - i - 1
        have h2 : 2 ^ (s - i) = 2 ^ m * 2 := by
          rw [show s - i = m + 1 by omega, Nat.pow_succ]
        rw [h2, ← Nat.mul_assoc]; omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
      rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
    · have hge : s ≤ i := by omega
      have ha0 : a.getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
      have hdiv : (b.toNat * 2 ^ s + a.toNat) / 2 ^ i = b.toNat / 2 ^ (i - s) := by
        have hp : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
        rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_comm b.toNat (2 ^ s),
          Nat.mul_add_div (Nat.pow_pos (a := 2) (n := s) (by decide)),
          Nat.div_eq_of_lt ha, Nat.add_zero]
      rw [ha0, Bool.false_or]
      simp only [hlt_s, decide_false, Bool.not_false, Bool.true_and, hi64, decide_true,
        BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem f128_sign_eq_hi_msb (x : BitVec 128) :
    f128Sign x = (x.extractLsb' 64 64).msb := by
  have hx := v128_eq_hi_append_lo x
  have hx_nat : x.toNat = (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat := by
    rw [← bv64_append_toNat_eq_add, ← hx]
  have hlo := (x.extractLsb' 0 64).isLt
  have h2_127 : 2 ^ 127 = 2 ^ 63 * 2 ^ 64 := by rw [← Nat.pow_add]
  have hmsb : (x.extractLsb' 64 64).msb = decide (2 ^ 63 ≤ (x.extractLsb' 64 64).toNat) := by
    rw [BitVec.msb_eq_decide]
  rw [f128Sign, hmsb, hx_nat, h2_127]
  by_cases h : 2 ^ 63 ≤ (x.extractLsb' 64 64).toNat
  · simp only [h, decide_true, decide_eq_true_eq]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro hge
    have hle : ((x.extractLsb' 64 64).toNat + 1) * 2 ^ 64 ≤ 2 ^ 63 * 2 ^ 64 :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega

private theorem f128_exp_toNat_eq (x : BitVec 128) :
    (f128Exp x).toNat = ((x.extractLsb' 64 64 >>> 48) &&& 32767#64).toNat := by
  have hx := v128_eq_hi_append_lo x
  have hlo := (x.extractLsb' 0 64).isLt
  have hx_nat : x.toNat = (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat := by
    rw [← bv64_append_toNat_eq_add, ← hx]
  have h112 : 2 ^ 112 = 2 ^ 64 * 2 ^ 48 := by rw [← Nat.pow_add]
  have hdiv : x.toNat / 2 ^ 112 = (x.extractLsb' 64 64).toNat / 2 ^ 48 := by
    rw [hx_nat, h112, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ (2 ^ 64),
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo, Nat.add_zero]
  rw [f128Exp, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (32767#64).toNat = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, hdiv]

private theorem f128_exp_trunc32 (x : BitVec 128) :
    (BitVec.truncate 32 ((x.extractLsb' 64 64 >>> 48) &&& 32767#64)).toNat = (f128Exp x).toNat := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, ← f128_exp_toNat_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (f128Exp x).isLt (by decide))

private theorem f128_hi_mant_decomp (x : BitVec 128) :
    (f128Mant x).toNat =
      (x.extractLsb' 64 64 &&& 281474976710655#64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat := by
  have hx := v128_eq_hi_append_lo x
  have hlo := (x.extractLsb' 0 64).isLt
  have hx_nat : x.toNat = (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat := by
    rw [← bv64_append_toNat_eq_add, ← hx]
  have h112 : 2 ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
  rw [f128Mant, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one,
    hx_nat, BitVec.toNat_and, show (281474976710655#64).toNat = 2 ^ 48 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  let hi := (x.extractLsb' 64 64).toNat
  let lo := (x.extractLsb' 0 64).toNat
  have hsplit : hi * 2 ^ 64 + lo = (hi / 2 ^ 48) * 2 ^ 112 + (hi % 2 ^ 48 * 2 ^ 64 + lo) := by
    have hdm := Nat.div_add_mod hi (2 ^ 48)
    rw [Nat.mul_comm (2 ^ 48)] at hdm
    calc hi * 2 ^ 64 + lo
        = (hi / 2 ^ 48 * 2 ^ 48 + hi % 2 ^ 48) * 2 ^ 64 + lo := by rw [hdm]
      _ = hi / 2 ^ 48 * (2 ^ 48 * 2 ^ 64) + (hi % 2 ^ 48 * 2 ^ 64 + lo) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      _ = hi / 2 ^ 48 * 2 ^ 112 + (hi % 2 ^ 48 * 2 ^ 64 + lo) := by rw [← h112]
  have hlt : hi % 2 ^ 48 * 2 ^ 64 + lo < 2 ^ 112 := by
    have hrem : hi % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
    have hle : (hi % 2 ^ 48 + 1) * 2 ^ 64 ≤ 2 ^ 48 * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, ← h112] at hle
    omega
  rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem f128_hi_of_exp0 (x : BitVec 128) (hexp0 : (f128Exp x).toNat = 0) :
    (x.extractLsb' 64 64).toNat =
      (if f128Sign x then 2 ^ 63 else 0) + (x.extractLsb' 64 64 &&& 281474976710655#64).toNat := by
  have hexp := f128_exp_toNat_eq x
  rw [hexp0, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (32767#64).toNat = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hexp
  have hhi_lt := (x.extractLsb' 64 64).isLt
  have hsign := f128_sign_eq_hi_msb x
  rw [BitVec.toNat_and, show (281474976710655#64).toNat = 2 ^ 48 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  have hmsb : (x.extractLsb' 64 64).msb = decide (2 ^ 63 ≤ (x.extractLsb' 64 64).toNat) := by
    rw [BitVec.msb_eq_decide]
  rw [hsign, hmsb]
  by_cases h : 2 ^ 63 ≤ (x.extractLsb' 64 64).toNat
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem nat_log2_div_pow (m s : Nat) (hge : 2 ^ s ≤ m) :
    Nat.log2 (m / 2 ^ s) = Nat.log2 m - s := by
  have hm_ne : m ≠ 0 := by
    have : 0 < 2 ^ s := Nat.pow_pos (a := 2) (n := s) (by decide)
    omega
  have hq_ne : m / 2 ^ s ≠ 0 := by
    have : 0 < 2 ^ s := Nat.pow_pos (a := 2) (n := s) (by decide)
    exact Nat.ne_of_gt ((Nat.le_div_iff_mul_le this).mpr (by omega))
  have hs_le : s ≤ Nat.log2 m := (Nat.le_log2 hm_ne).mpr hge
  have hk_le : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm_ne
  have hk_lt : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hm_ne).mp (Nat.lt_succ_self _)
  have hq_ge : 2 ^ (Nat.log2 m - s) ≤ m / 2 ^ s := by
    have hp : 2 ^ Nat.log2 m = 2 ^ (Nat.log2 m - s) * 2 ^ s := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hs_le]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (a := 2) (n := s) (by decide))).mpr (by omega)
  have hq_lt : m / 2 ^ s < 2 ^ (Nat.log2 m - s + 1) := by
    have hp : 2 ^ (Nat.log2 m + 1) = 2 ^ (Nat.log2 m - s + 1) * 2 ^ s := by
      rw [← Nat.pow_add, show Nat.log2 m - s + 1 + s = Nat.log2 m + 1 by omega]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (a := 2) (n := s) (by decide))).mpr (by omega)
  have h1 : Nat.log2 m - s ≤ Nat.log2 (m / 2 ^ s) := (Nat.le_log2 hq_ne).mpr hq_ge
  have h2 : Nat.log2 (m / 2 ^ s) < Nat.log2 m - s + 1 := (Nat.log2_lt hq_ne).mpr hq_lt
  omega

private theorem nat_log2_mul_pow (m s : Nat) (hm_ne : m ≠ 0) :
    Nat.log2 (m * 2 ^ s) = Nat.log2 m + s := by
  have hp_pos : 0 < 2 ^ s := Nat.pow_pos (a := 2) (n := s) (by decide)
  have hms_ne : m * 2 ^ s ≠ 0 := Nat.mul_ne_zero hm_ne (Nat.ne_of_gt hp_pos)
  have hk_le : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm_ne
  have hk_lt : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hm_ne).mp (Nat.lt_succ_self _)
  have hge : 2 ^ (Nat.log2 m + s) ≤ m * 2 ^ s := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hk_le
  have hlt : m * 2 ^ s < 2 ^ (Nat.log2 m + s + 1) := by
    rw [show Nat.log2 m + s + 1 = (Nat.log2 m + 1) + s by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hk_lt hp_pos
  have h1 : Nat.log2 m + s ≤ Nat.log2 (m * 2 ^ s) := (Nat.le_log2 hms_ne).mpr hge
  have h2 : Nat.log2 (m * 2 ^ s) < Nat.log2 m + s + 1 := (Nat.log2_lt hms_ne).mpr hlt
  omega

private theorem frexpl_subnormal_eq (x : BitVec 128)
    (hexp0 : (f128Exp x).toNat = 0) (hmant_ne : (f128Mant x).toNat ≠ 0) :
    let lo := x.extractLsb' 0 64
    let hi := x.extractLsb' 64 64
    let x11 := lo >>> 48 ||| hi <<< 16
    let w10 :=
      if (x11 != 0#64) = true then
        BitVec.truncate 32 (BitVec.ofNat 64 (bvClz x11))
      else
        BitVec.truncate 32 (BitVec.ofNat 64 (bvClz (lo <<< 16))) + 64#32
    let w11 := w10 + 1#32
    let sh64 := BitVec.zeroExtend 64 w11
    let hiPre :=
      if (sh64 &&& 64#64 != 0#64) = true then
        lo <<< (sh64.toNat % 64)
      else
        hi <<< (sh64.toNat % 64) ||| lo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~w11)).toNat % 64)
    let loPre :=
      if (sh64 &&& 64#64 != 0#64) = true then 0#64 else lo <<< (sh64.toNat % 64)
    let hiMantOut :=
      if ((w10 &&& 127#32).ult 111#32) = true then hiPre &&& 281474976710655#64 else 0#64
    let loOut :=
      if ((w10 &&& 127#32).ult 111#32) = true then loPre else 0#64
    let hiOut := ((hi &&& 9223372036854775808#64) ||| hiMantOut) ||| 4611123068473966592#64
    (hiOut ++ loOut) = (frexplModel x).1 ∧
    (4294950914#32 - w10) = (frexplModel x).2 := by
  intro lo hi x11 w10 w11 sh64 hiPre loPre hiMantOut loOut hiOut
  let hiMant := hi &&& 281474976710655#64
  let mant := (f128Mant x).toNat
  let k := Nat.log2 mant
  have hmant_eq : mant = hiMant.toNat * 2 ^ 64 + lo.toNat := f128_hi_mant_decomp x
  have hhi_eq : hi.toNat = (if f128Sign x then 2 ^ 63 else 0) + hiMant.toNat := f128_hi_of_exp0 x hexp0
  have hhiMant_lt : hiMant.toNat < 2 ^ 48 := by
    rw [show hiMant = hi &&& 281474976710655#64 from rfl, BitVec.toNat_and,
      show (281474976710655#64).toNat = 2 ^ 48 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hlo_lt : lo.toNat < 2 ^ 64 := lo.isLt
  have hmant_lt : mant < 2 ^ 112 := (f128Mant x).isLt
  have hk_le : 2 ^ k ≤ mant := Nat.log2_self_le hmant_ne
  have hk_lt : mant < 2 ^ (k + 1) := (Nat.log2_lt hmant_ne).mp (Nat.lt_succ_self k)
  have hk112 : k < 112 := by
    by_cases h : k < 112
    · exact h
    · have : 2 ^ 112 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  -- `x11 = (lo >>> 48) ||| (hi <<< 16)` equals `mant / 2 ^ 48`
  have hhi_lsl16 : hi <<< 16 = hiMant <<< 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hhi_eq]
    cases f128Sign x
    · simp
    · simp only [↓reduceIte, Nat.add_mul]
      have h2_79 : 2 ^ 63 * 2 ^ 16 = 2 ^ 15 * 2 ^ 64 := by decide
      rw [h2_79, Nat.add_comm, Nat.add_mul_mod_self_right]
  have hx11_toNat : x11.toNat = mant / 2 ^ 48 := by
    have hlo48 : (lo >>> 48).toNat < 2 ^ 16 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    have h1 : x11.toNat = hiMant.toNat * 2 ^ 16 + lo.toNat / 2 ^ 48 := by
      dsimp only [x11]
      rw [hhi_lsl16, or_lsl_eq_add _ hiMant 16 (by decide) hlo48 hhiMant_lt,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h2 : mant / 2 ^ 48 = hiMant.toNat * 2 ^ 16 + lo.toNat / 2 ^ 48 := by
      rw [hmant_eq]
      have hp : 2 ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← Nat.pow_add]
      rw [hp, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ 48), Nat.mul_add_div (by decide)]
    rw [h1, h2]
  -- `w10.toNat = 111 - k`
  have hw10_toNat : w10.toNat = 111 - k := by
    by_cases hk48 : 48 ≤ k
    · have hge48 : 2 ^ 48 ≤ mant :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) hk48) hk_le
      have hx11_pos : 0 < x11.toNat := by
        rw [hx11_toNat]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      have hx11_ne : x11 ≠ 0#64 := fun h => by
        have h0 := congrArg BitVec.toNat h; rw [show (0#64).toNat = 0 by rfl] at h0; omega
      have hcond : (x11 != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]; exact hx11_ne
      have hclz : bvClz x11 = 111 - k := by
        rw [bvClz_eq_sub_log2 x11 hx11_ne, hx11_toNat, nat_log2_div_pow mant 48 hge48]
        omega
      dsimp only [w10]
      simp only [hcond, ↓reduceIte, hclz, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]
      omega
    · have hmant_lt48 : mant < 2 ^ 48 :=
        Nat.lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have hx11_zero : x11 = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hx11_toNat]; exact Nat.div_eq_of_lt hmant_lt48
      have hcond : (x11 != 0#64) = false := by simp [hx11_zero]
      have hhiMant0 : hiMant.toNat = 0 := by omega
      have hlo_mant : lo.toNat = mant := by rw [hmant_eq, hhiMant0]; omega
      have hlo16_toNat : (lo <<< 16).toNat = mant * 2 ^ 16 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hlo_mant]
        exact Nat.mod_eq_of_lt (by omega)
      have hlo16_ne : lo <<< 16 ≠ 0#64 := fun h => by
        have h0 := congrArg BitVec.toNat h
        rw [hlo16_toNat, show (0#64).toNat = 0 by rfl] at h0
        omega
      have hclz : bvClz (lo <<< 16) = 47 - k := by
        rw [bvClz_eq_sub_log2 (lo <<< 16) hlo16_ne, hlo16_toNat, nat_log2_mul_pow mant 16 hmant_ne]
        omega
      dsimp only [w10]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hclz, BitVec.toNat_add,
        BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  -- Common `frexplModel` unfolding in the subnormal case
  have hbeq_mant : ((f128Mant x).toNat == 0) = false := beq_eq_false_iff_ne.mpr hmant_ne
  have h0ne7fff : (0 == 32767) = false := rfl
  -- Part 2: exponent output matches `BitVec.ofInt 32 ((k : Int) - 16493)`
  have hexp_out : (4294950914#32 - w10) = (frexplModel x).2 := by
    simp only [frexplModel, hexp0, h0ne7fff, beq_self_eq_true, hbeq_mant,
      Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, show (4294950914#32).toNat = 2 ^ 32 - 16382 by decide, hw10_toNat,
      BitVec.toNat_ofInt]
    have hInt : (((k : Int) - 16493) % ((2 ^ 32 : Nat) : Int)) =
        ((2 ^ 32 - 16493 + k : Nat) : Int) := by omega
    rw [show (f128Mant x).toNat.log2 = k from rfl, hInt, Int.toNat_natCast]
    omega
  refine ⟨?_, hexp_out⟩
  -- Part 1: mantissa normalization
  simp only [frexplModel, hexp0, h0ne7fff, beq_self_eq_true, hbeq_mant,
    Bool.false_eq_true, ↓reduceIte]
  have hw11_toNat : w11.toNat = 112 - k := by
    dsimp only [w11]; rw [BitVec.toNat_add, hw10_toNat, show (1#32).toNat = 1 by rfl]; omega
  have hsh64_toNat : sh64.toNat = 112 - k := by
    dsimp only [sh64]; rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hw11_toNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hbit6 : (sh64 &&& 64#64 != 0#64) = decide (k ≤ 48) := by
    rw [testBit6_eq_decide sh64 (by omega), hsh64_toNat]
    by_cases h : k ≤ 48
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  have hult111 : ((w10 &&& 127#32).ult 111#32) = decide (1 ≤ k) := by
    rw [BitVec.ult, BitVec.toNat_and, hw10_toNat,
      show (127#32).toNat = 2 ^ 7 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      show (111#32).toNat = 111 by rfl]
    by_cases h : 1 ≤ k
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  -- Prove `(hiMantOut ++ loOut).toNat = (mant - 2 ^ k) * 2 ^ (112 - k)` and `hiMantOut.toNat < 2 ^ 48`
  have hhiMantOut_lt : hiMantOut.toNat < 2 ^ 48 := by
    dsimp only [hiMantOut]
    split
    · rw [BitVec.toNat_and, show (281474976710655#64).toNat = 2 ^ 48 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    · decide
  have hnewMant_lt : (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 112 := by
    have hdiff : mant - 2 ^ k < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    calc (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ k * 2 ^ (112 - k) :=
          Nat.mul_lt_mul_of_pos_right hdiff (Nat.pow_pos (a := 2) (by decide))
      _ = 2 ^ 112 := by rw [← Nat.pow_add, show k + (112 - k) = 112 by omega]
  have hmantOut_nat : hiMantOut.toNat * 2 ^ 64 + loOut.toNat = (mant - 2 ^ k) * 2 ^ (112 - k) := by
    by_cases hk0 : k = 0
    · have hk_le0 : 1 ≤ mant := by simpa [hk0] using hk_le
      have hk_lt0 : mant < 2 := by simpa [hk0] using hk_lt
      have hmant1 : mant = 1 := by omega
      have hult_f : ((w10 &&& 127#32).ult 111#32) = false := by rw [hult111, hk0]; decide
      have hhi0 : hiMantOut = 0#64 := by dsimp only [hiMantOut]; simp [hult_f]
      have hlo0 : loOut = 0#64 := by dsimp only [loOut]; simp [hult_f]
      rw [hhi0, hlo0, show (0#64).toNat = 0 by rfl, hk0, hmant1]
    · have hk1 : 1 ≤ k := by omega
      have hult_t : ((w10 &&& 127#32).ult 111#32) = true := by rw [hult111]; simp [hk1]
      have hhi_simp : hiMantOut = hiPre &&& 281474976710655#64 := by
        dsimp only [hiMantOut]; simp [hult_t]
      have hlo_simp : loOut = loPre := by
        dsimp only [loOut]; simp [hult_t]
      rw [hhi_simp, hlo_simp]
      by_cases hk48 : k ≤ 48
      · have hmod : sh64.toNat % 64 = 48 - k := by omega
        have hhiPre_eq : hiPre = lo <<< (48 - k) := by
          dsimp only [hiPre]; simp only [hbit6, hk48, decide_true, ↓reduceIte, hmod]
        have hloPre_eq : loPre = 0#64 := by
          dsimp only [loPre]; simp only [hbit6, hk48, decide_true, ↓reduceIte]
        have hmant_lt49 : mant < 2 ^ 49 :=
          Nat.lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hhiMant0 : hiMant.toNat = 0 := by
          have : 2 ^ 49 < 2 ^ 64 := by decide
          omega
        have hlo_mant : lo.toNat = mant := by rw [hmant_eq, hhiMant0]; omega
        have hshift_toNat : (lo <<< (48 - k)).toNat = mant * 2 ^ (48 - k) := by
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hlo_mant]
          have hbound : mant * 2 ^ (48 - k) < 2 ^ 49 := by
            calc mant * 2 ^ (48 - k) < 2 ^ (k + 1) * 2 ^ (48 - k) :=
                  Nat.mul_lt_mul_of_pos_right hk_lt (Nat.pow_pos (a := 2) (by decide))
              _ = 2 ^ 49 := by rw [← Nat.pow_add, show (k + 1) + (48 - k) = 49 by omega]
          exact Nat.mod_eq_of_lt (Nat.lt_trans hbound (by decide))
        have hpow48 : 2 ^ 48 = 2 ^ k * 2 ^ (48 - k) := by
          rw [← Nat.pow_add, show k + (48 - k) = 48 by omega]
        have hdiff_lt48 : (mant - 2 ^ k) * 2 ^ (48 - k) < 2 ^ 48 := by
          have hdiff : mant - 2 ^ k < 2 ^ k := by
            have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
            omega
          calc (mant - 2 ^ k) * 2 ^ (48 - k) < 2 ^ k * 2 ^ (48 - k) :=
                Nat.mul_lt_mul_of_pos_right hdiff (Nat.pow_pos (a := 2) (by decide))
            _ = 2 ^ 48 := hpow48.symm
        have hmant_split : mant * 2 ^ (48 - k) = 2 ^ 48 + (mant - 2 ^ k) * 2 ^ (48 - k) := by
          rw [hpow48, ← Nat.add_mul, Nat.add_sub_cancel' hk_le]
        rw [hhiPre_eq, hloPre_eq, show (0#64).toNat = 0 by rfl, Nat.add_zero,
          BitVec.toNat_and, show (281474976710655#64).toNat = 2 ^ 48 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, hshift_toNat, hmant_split,
          Nat.add_mod_left, Nat.mod_eq_of_lt hdiff_lt48, Nat.mul_assoc,
          ← Nat.pow_add, show (48 - k) + 64 = 112 - k by omega]
      · -- `49 ≤ k < 112`, `1 ≤ sh ≤ 63` where `sh = 112 - k`
        let sh := 112 - k
        have hsh_bounds : 1 ≤ sh ∧ sh ≤ 63 := by dsimp only [sh]; omega
        have hmod : sh64.toNat % 64 = sh := by dsimp only [sh]; omega
        have hnot_w11 : (BitVec.zeroExtend 64 (~~~w11)).toNat % 64 = k - 49 := by
          rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not, hw11_toNat]
          omega
        have hhiPre_eq : hiPre = hi <<< sh ||| lo >>> 1 >>> (k - 49) := by
          dsimp only [hiPre]; simp only [hbit6, hk48, decide_false, Bool.false_eq_true, ↓reduceIte,
            hmod, hnot_w11]
        have hloPre_eq : loPre = lo <<< sh := by
          dsimp only [loPre]; simp only [hbit6, hk48, decide_false, Bool.false_eq_true, ↓reduceIte,
            hmod]
        have hlo_lsr : (lo >>> 1 >>> (k - 49)).toNat = lo.toNat / 2 ^ (64 - sh) := by
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
            show 1 + (k - 49) = 64 - sh by dsimp only [sh]; omega]
        have hlo_lsr_lt : (lo >>> 1 >>> (k - 49)).toNat < 2 ^ sh := by
          rw [hlo_lsr]
          have hp : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (a := 2) (by decide))).mpr (by omega)
        have hhi_lsl : hi <<< sh = BitVec.ofNat 64 (hiMant.toNat % 2 ^ (64 - sh)) <<< sh := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
            BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (a := 2) (by decide)))
              (Nat.pow_le_pow_right (by decide) (by omega)))]
          have hp64 : 2 ^ 64 = 2 ^ (64 - sh) * 2 ^ sh := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hsign_mod : (if f128Sign x then 2 ^ 63 else 0) * 2 ^ sh % 2 ^ 64 = 0 := by
            cases f128Sign x
            · simp
            · simp only [↓reduceIte]
              have hp : 2 ^ 63 * 2 ^ sh = 2 ^ (sh - 1) * 2 ^ 64 := by
                rw [← Nat.pow_add, ← Nat.pow_add, show 63 + sh = (sh - 1) + 64 by omega]
              rw [hp, Nat.mul_mod_left]
          have hhi_split : hiMant.toNat * 2 ^ sh =
              (hiMant.toNat / 2 ^ (64 - sh)) * 2 ^ 64 + (hiMant.toNat % 2 ^ (64 - sh)) * 2 ^ sh := by
            have hdm := Nat.div_add_mod hiMant.toNat (2 ^ (64 - sh))
            rw [Nat.mul_comm (2 ^ (64 - sh))] at hdm
            calc hiMant.toNat * 2 ^ sh
                = (hiMant.toNat / 2 ^ (64 - sh) * 2 ^ (64 - sh) + hiMant.toNat % 2 ^ (64 - sh)) * 2 ^ sh := by
                    rw [hdm]
              _ = hiMant.toNat / 2 ^ (64 - sh) * (2 ^ (64 - sh) * 2 ^ sh) +
                    hiMant.toNat % 2 ^ (64 - sh) * 2 ^ sh := by rw [Nat.add_mul, Nat.mul_assoc]
              _ = hiMant.toNat / 2 ^ (64 - sh) * 2 ^ 64 + hiMant.toNat % 2 ^ (64 - sh) * 2 ^ sh := by
                    rw [← hp64]
          rw [hhi_eq, Nat.add_mul, Nat.add_mod, hsign_mod, Nat.zero_add, Nat.mod_mod,
            hhi_split, Nat.add_comm, Nat.add_mul_mod_self_right]
        have hhiPre_toNat : hiPre.toNat =
            (hiMant.toNat % 2 ^ (64 - sh)) * 2 ^ sh + lo.toNat / 2 ^ (64 - sh) := by
          rw [hhiPre_eq, BitVec.or_comm, hhi_lsl]
          have hbmod : (BitVec.ofNat 64 (hiMant.toNat % 2 ^ (64 - sh))).toNat < 2 ^ (64 - sh) := by
            rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (a := 2) (by decide)))
                (Nat.pow_le_pow_right (by decide) (by omega)))]
            exact Nat.mod_lt _ (Nat.pow_pos (a := 2) (by decide))
          rw [or_lsl_eq_add _ _ sh (by omega) hlo_lsr_lt hbmod, hlo_lsr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (a := 2) (by decide)))
              (Nat.pow_le_pow_right (by decide) (by omega)))]
        have hhiPre_mod48 : hiPre.toNat % 2 ^ 48 = ((mant - 2 ^ k) * 2 ^ sh) / 2 ^ 64 := by
          have hp64 : 2 ^ 64 = 2 ^ (64 - sh) * 2 ^ sh := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hp112 : 2 ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
          have hdiv_lo : (lo.toNat * 2 ^ sh) / 2 ^ 64 = lo.toNat / 2 ^ (64 - sh) := by
            rw [hp64, Nat.mul_comm (2 ^ (64 - sh)), ← Nat.div_div_eq_div_mul,
              Nat.mul_div_cancel _ (Nat.pow_pos (a := 2) (by decide))]
          have hdiv_mant : (mant * 2 ^ sh) / 2 ^ 64 = hiMant.toNat * 2 ^ sh + lo.toNat / 2 ^ (64 - sh) := by
            rw [hmant_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 64) (2 ^ sh),
              ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide), hdiv_lo]
          have hmant_sub : mant * 2 ^ sh = 2 ^ 48 * 2 ^ 64 + (mant - 2 ^ k) * 2 ^ sh := by
            have hpk : 2 ^ k * 2 ^ sh = 2 ^ 48 * 2 ^ 64 := by
              rw [← Nat.pow_add, ← hp112, show k + sh = 112 by dsimp only [sh]; omega]
            rw [← hpk, ← Nat.add_mul, Nat.add_sub_cancel' hk_le]
          have hdiv_sub : (mant * 2 ^ sh) / 2 ^ 64 = 2 ^ 48 + ((mant - 2 ^ k) * 2 ^ sh) / 2 ^ 64 := by
            rw [hmant_sub, Nat.mul_comm (2 ^ 48), Nat.mul_add_div (by decide)]
          have hhi_diff : hiMant.toNat * 2 ^ sh =
              (hiMant.toNat / 2 ^ (64 - sh)) * 2 ^ 16 * 2 ^ 48 + (hiMant.toNat % 2 ^ (64 - sh)) * 2 ^ sh := by
            have hdm := Nat.div_add_mod hiMant.toNat (2 ^ (64 - sh))
            rw [Nat.mul_comm (2 ^ (64 - sh))] at hdm
            have hp64' : 2 ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← Nat.pow_add]
            calc hiMant.toNat * 2 ^ sh
                = (hiMant.toNat / 2 ^ (64 - sh) * 2 ^ (64 - sh) + hiMant.toNat % 2 ^ (64 - sh)) * 2 ^ sh := by
                    rw [hdm]
              _ = hiMant.toNat / 2 ^ (64 - sh) * (2 ^ (64 - sh) * 2 ^ sh) +
                    hiMant.toNat % 2 ^ (64 - sh) * 2 ^ sh := by rw [Nat.add_mul, Nat.mul_assoc]
              _ = hiMant.toNat / 2 ^ (64 - sh) * 2 ^ 16 * 2 ^ 48 +
                    hiMant.toNat % 2 ^ (64 - sh) * 2 ^ sh := by rw [← hp64, hp64', Nat.mul_assoc]
          have hq_lt48 : ((mant - 2 ^ k) * 2 ^ sh) / 2 ^ 64 < 2 ^ 48 := by
            exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← hp112]; exact hnewMant_lt)
          have hmod_eq : (hiMant.toNat * 2 ^ sh + lo.toNat / 2 ^ (64 - sh)) % 2 ^ 48 =
              hiPre.toNat % 2 ^ 48 := by
            rw [hhi_diff, Nat.add_assoc, Nat.add_comm (_ * 2 ^ 48), Nat.add_mul_mod_self_right, hhiPre_toNat]
          rw [← hmod_eq, ← hdiv_mant, hdiv_sub, Nat.add_mod_left, Nat.mod_eq_of_lt hq_lt48]
        have hloPre_toNat : loPre.toNat = ((mant - 2 ^ k) * 2 ^ sh) % 2 ^ 64 := by
          rw [hloPre_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          have hmant_sub : mant * 2 ^ sh = 2 ^ 48 * 2 ^ 64 + (mant - 2 ^ k) * 2 ^ sh := by
            have hp112 : 2 ^ 112 = 2 ^ 48 * 2 ^ 64 := by rw [← Nat.pow_add]
            have hpk : 2 ^ k * 2 ^ sh = 2 ^ 48 * 2 ^ 64 := by
              rw [← Nat.pow_add, ← hp112, show k + sh = 112 by dsimp only [sh]; omega]
            rw [← hpk, ← Nat.add_mul, Nat.add_sub_cancel' hk_le]
          have h1 : (mant * 2 ^ sh) % 2 ^ 64 = (lo.toNat * 2 ^ sh) % 2 ^ 64 := by
            rw [hmant_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 64) (2 ^ sh),
              ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
          rw [← h1, hmant_sub, Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [BitVec.toNat_and, show (281474976710655#64).toNat = 2 ^ 48 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, hhiPre_mod48, hloPre_toNat]
        have hdm := Nat.div_add_mod ((mant - 2 ^ k) * 2 ^ sh) (2 ^ 64)
        rw [Nat.mul_comm (2 ^ 64)] at hdm
        exact hdm
  -- Combine sign + `0x3ffe` + `(hiMantOut, loOut)`
  have hhiOut_comm : hiOut =
      (hiMantOut ||| (BitVec.ofNat 64 0x3ffe <<< 48)) ||| (hi &&& 9223372036854775808#64) := by
    dsimp only [hiOut]
    have hconst : (4611123068473966592#64 : BitVec 64) = BitVec.ofNat 64 0x3ffe <<< 48 := by decide
    rw [hconst, BitVec.or_comm (hi &&& 9223372036854775808#64) hiMantOut, BitVec.or_assoc,
      BitVec.or_comm (hi &&& 9223372036854775808#64) (BitVec.ofNat 64 0x3ffe <<< 48), ← BitVec.or_assoc]
  rw [hhiOut_comm, bv64_or_sign_append, ← f128_sign_eq_hi_msb]
  refine congrArg (fun v => (if f128Sign x = true then 1#128 <<< 127 else 0#128) ||| v) ?_
  apply BitVec.eq_of_toNat_eq
  have hlt128 : 0x3ffe * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k) < 2 ^ 128 := by
    have h128 : 2 ^ 128 = 2 ^ 16 * 2 ^ 112 := by rw [← Nat.pow_add]
    have hle : 0x3ffe * 2 ^ 112 + 2 ^ 112 ≤ 2 ^ 16 * 2 ^ 112 := by
      rw [show 0x3ffe * 2 ^ 112 + 2 ^ 112 = (0x3ffe + 1) * 2 ^ 112 by
        rw [Nat.add_mul 0x3ffe 1, Nat.one_mul]]
      exact Nat.mul_le_mul_right _ (by decide)
    rw [h128]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hnewMant_lt _) hle
  rw [bv64_append_toNat_eq_add, or_lsl48_eq_add hiMantOut 0x3ffe hhiMantOut_lt (by decide),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128, Nat.add_mul, Nat.mul_assoc,
    show 2 ^ 48 * 2 ^ 64 = 2 ^ 112 by rw [← Nat.pow_add], Nat.add_assoc, hmantOut_nat]

private abbrev frexplMidFn : MidFn :=
  { fn := frexpl_l2
    cc := 0
    abPred := FrameChunksAbLayout frexpl_hints.frameSize frexpl_hints.chunks }

private theorem frexpl_wp (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (ePtr : BitVec 64) (oldE : BitVec 32) :
    let ext : Arm64EnvCtx :=
      (Arm64EnvCtx.empty symAddr frexpl_ccTable).withCall 0 1 frexplUnordV4Spec
    let P : MidProg := MidProg.empty.add 1 frexplMidFn
    ∀ args, (frexplV4Spec ePtr oldE).pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 args
        ((frexplV4Spec ePtr oldE).post args) := by
  intro ext P args
  refine pure_sepConj_elim_left fun ⟨v0, hargs⟩ => ?_
  subst hargs
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [16, 8, 8, 16]
  prog_enter
  prog_steps
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (spec := frexplUnordV4Spec) rfl
    (Arm64EnvCtx.withCall_self _ 0 1 frexplUnordV4Spec)
    (Entails.trans (sep_intro_pure_left ⟨v0, v0 ||| v0, rfl⟩) (bupd_intro _)) ?_
  intro rets
  refine pure_sepConj_elim_left fun hrets => ?_
  subst hrets
  rw [BitVec.or_self]
  prog_steps
  split
  · -- Branch 1: NaN (`f128Unord v0 v0 ≠ 0`)
    rename_i hnan
    have hisNaN : f128IsNaN v0 = true := by
      simp only [f128Unord, Bool.or_self] at hnan
      cases h : f128IsNaN v0
      · simp [h] at hnan
      · rfl
    have hexp7fff : (f128Exp v0).toNat = 0x7fff := by
      simp only [f128IsNaN, Bool.and_eq_true, beq_iff_eq] at hisNaN
      rw [hisNaN.1]; rfl
    have hmodel : frexplModel v0 = (v0, 0#32) := by
      simp only [frexplModel, hexp7fff, beq_self_eq_true, ↓reduceIte]
    prog_steps
    prog_reclaim
    dsimp only [frexplV4Spec]
    rw [ptsTo_encodeLE_w32_eq_ptsToU32, hmodel]
    exact Entails.trans (sep_intro_pure_left (show [Val.v128 v0] = [Val.v128 v0] from rfl))
      (by sep_perm)
  · -- Non-NaN branch
    rename_i hnotNan
    prog_steps
    rw [ptsTo_encodeLE_w128_split (ab 0 + 32#64) .full v0]
    prog_steps
    split
    · -- Branch 2: `exp == 0x7fff` (`±∞`)
      rename_i hinf
      have hexp7fff : (f128Exp v0).toNat = 0x7fff := by
        have h1 : BitVec.truncate 32 (v0.extractLsb' 64 64 >>> 48 &&& 32767#64) = 32767#32 := by
          simpa [beq_iff_eq] using hinf
        have h2 := congrArg BitVec.toNat h1
        rw [f128_exp_trunc32] at h2
        exact h2
      have hmodel : frexplModel v0 = (v0, 0#32) := by
        simp only [frexplModel, hexp7fff, beq_self_eq_true, ↓reduceIte]
      prog_steps
      refine Entails.trans (ptsTo_merge_w64_at16 (ab 0) _ _ _) ?_
      prog_steps
      rw [← ptsTo_encodeLE_w128_split (ab 0 + 32#64) .full v0]
      prog_reclaim
      dsimp only [frexplV4Spec]
      rw [ptsTo_encodeLE_w32_eq_ptsToU32, hmodel, ← v128_eq_hi_append_lo v0]
      exact Entails.trans (sep_intro_pure_left (show [Val.v128 v0] = [Val.v128 v0] from rfl))
        (by sep_perm)
    · -- `exp ≠ 0x7fff`
      rename_i hne7fff
      have hexp_ne7fff : (f128Exp v0).toNat ≠ 0x7fff := by
        intro h
        apply hne7fff
        simp only [beq_iff_eq]
        apply BitVec.eq_of_toNat_eq
        rw [f128_exp_trunc32, h]; rfl
      prog_steps
      split
      · -- Branch 3: normal (`exp ≠ 0`, `exp ≠ 0x7fff`)
        rename_i hnz
        have hexp_ne0 : (f128Exp v0).toNat ≠ 0 := by
          simp only [bne_iff_ne, ne_eq] at hnz
          intro h
          apply hnz
          apply BitVec.eq_of_toNat_eq
          rw [f128_exp_trunc32, h]; rfl
        have hbeq7fff : ((f128Exp v0).toNat == 0x7fff) = false := beq_eq_false_iff_ne.mpr hexp_ne7fff
        have hbeq0 : ((f128Exp v0).toNat == 0) = false := beq_eq_false_iff_ne.mpr hexp_ne0
        have hval1 : ((v0.extractLsb' 64 64 &&& 9223653511831486463#64) ||| 4611123068473966592#64) ++
            v0.extractLsb' 0 64 = (frexplModel v0).1 := by
          simp only [frexplModel, hbeq7fff, hbeq0, Bool.false_eq_true, ↓reduceIte, f128SetExp3ffe]
        have hval2 : BitVec.truncate 32 (v0.extractLsb' 64 64 >>> 48 &&& 32767#64) + 4294950914#32 =
            (frexplModel v0).2 := by
          simp only [frexplModel, hbeq7fff, hbeq0, Bool.false_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_sub, f128_exp_trunc32,
            show (4294950914#32).toNat = 2 ^ 32 - 16382 by decide,
            show (16382#32).toNat = 16382 by rfl, BitVec.toNat_ofNat]
          have := (f128Exp v0).isLt
          omega
        prog_steps
        refine Entails.trans (ptsTo_merge_w64_at16 (ab 0) _ _ _) ?_
        rw [hval1]
        prog_steps
        rw [← ptsTo_encodeLE_w128_split (ab 0 + 32#64) .full v0, hval2]
        prog_reclaim
        dsimp only [frexplV4Spec]
        rw [ptsTo_encodeLE_w32_eq_ptsToU32]
        exact Entails.trans (sep_intro_pure_left (show [Val.v128 (frexplModel v0).1] = [Val.v128 (frexplModel v0).1] from rfl))
          (by sep_perm)
      · -- `exp == 0`
        rename_i hzeroExp
        have hexp0 : (f128Exp v0).toNat = 0 := by
          have h1 : BitVec.truncate 32 (v0.extractLsb' 64 64 >>> 48 &&& 32767#64) = 0#32 := by
            simpa [bne_iff_ne] using hzeroExp
          have h2 := congrArg BitVec.toNat h1
          rw [f128_exp_trunc32] at h2
          exact h2
        prog_steps
        split
        · -- Branch 4: `±0`
          rename_i hzeroMant
          have hor0 : v0.extractLsb' 0 64 ||| (v0.extractLsb' 64 64 &&& 281474976710655#64) = 0#64 := by
            simpa [beq_iff_eq] using hzeroMant
          have hmant0 : (f128Mant v0).toNat = 0 := by
            have ⟨hlo0, hhi0⟩ := (bv64_or_eq_zero_iff _ _).mp hor0
            simp [f128_hi_mant_decomp, hlo0, hhi0]
          have h0ne7fff : (0 == 32767) = false := rfl
          have hmodel : frexplModel v0 = (v0, 0#32) := by
            simp only [frexplModel, hexp0, h0ne7fff, hmant0, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte]
          prog_steps
          refine Entails.trans (ptsTo_merge_w64_at16 (ab 0) _ _ _) ?_
          prog_steps
          rw [← ptsTo_encodeLE_w128_split (ab 0 + 32#64) .full v0]
          prog_reclaim
          dsimp only [frexplV4Spec]
          rw [ptsTo_encodeLE_w32_eq_ptsToU32, hor0, hmodel, ← v128_eq_hi_append_lo v0]
          exact Entails.trans (sep_intro_pure_left (show [Val.v128 v0] = [Val.v128 v0] from rfl))
            (by sep_perm)
        · -- Branch 5: subnormal (`exp == 0`, `mant ≠ 0`)
          rename_i hnzMant
          have hmant_ne : (f128Mant v0).toNat ≠ 0 := by
            intro h0
            apply hnzMant
            simp only [beq_iff_eq]
            have hdecomp := f128_hi_mant_decomp v0
            rw [h0] at hdecomp
            have hhi0 : (v0.extractLsb' 64 64 &&& 281474976710655#64).toNat = 0 := by omega
            have hlo0 : (v0.extractLsb' 0 64).toNat = 0 := by omega
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_or, hlo0, hhi0]; rfl
          have ⟨hval1, hval2⟩ := frexpl_subnormal_eq v0 hexp0 hmant_ne
          prog_enter
          prog_pure_n 20
          prog_steps
          refine Entails.trans (ptsTo_merge_w64_at16 (ab 0) _ _ _) ?_
          rw [hval1]
          prog_steps
          rw [← ptsTo_encodeLE_w128_split (ab 0 + 32#64) .full v0, hval2]
          prog_reclaim
          dsimp only [frexplV4Spec]
          rw [ptsTo_encodeLE_w32_eq_ptsToU32]
          exact Entails.trans (sep_intro_pure_left (show [Val.v128 (frexplModel v0).1] = [Val.v128 (frexplModel v0).1] from rfl))
            (by sep_perm)

private theorem matchesCodeAtomTemplate_frexplCanon :
    matchesCodeAtomTemplate (fun _ => frexplCanonId) frexplCanonAtom frexplCanonAtom = true := by
  decide +kernel

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `frexpl`, parameterized by a caller-supplied
    `__unordtf2` contract `frexplUnordCalleeSpec unordStack`. -/
theorem frexpl_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x1c = none)
    (unordStack : Nat)
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (frexplUnordCalleeSpec unordStack))
    (ePtr : BitVec 64) (oldE : BitVec 32)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) frexplCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (frexplSpec ePtr oldE unordStack) := by
  let idMap : AtomId → AtomId := fun _ => atom.id
  let pl' := remapAtomPlacement idMap pl
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "__unordtf2" else pl.atomAddr atom.id
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then unordStack else 80 + unordStack
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr frexpl_ccTable).withCall 0 1 frexplUnordV4Spec
  have hUnordFn : ∀ (sig' : CallSig) (c : CallConv Arm64Loc),
      frexpl_ccTable.lookup 1 = some c →
      callConvToCallSig? c unordStack .sysv = some sig' →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__unordtf2") (V4CallSpec.toCallSpec sig' frexplUnordV4Spec) := by
    intro sig' c hc hsig
    have hcc : c = aapcs64CallConv 0 1 2 0 false := by
      have : frexpl_ccTable.lookup 1 = some (aapcs64CallConv 0 1 2 0 false) := rfl
      rw [this] at hc; exact (Option.some.inj hc).symm
    subst hcc
    refine abiCallOk_seam_fnSpecAt hsig (Nat.le_refl unordStack) ?_ ?_ hUnord
    · intro rb
      exact pure_elim fun _ => Entails.refl emp
    · intro rb rb'
      refine pure_elim fun h => ?_
      exact pure_intro (by
        change [Val.int W.w64 rb'.x0] = [Val.int W.w64 (f128Unord rb.simd.v0 rb.simd.v1)]
        rw [h])
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig' sp hcalls hc hsig
    rcases hcalls with ⟨rfl, rfl, rfl⟩ | hfalse
    · exact hUnordFn sig' c hc hsig
    · exact False.elim hfalse
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.empty.add 1 frexplMidFn) ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx _ _ _ hEnvCalls
    have hVenPl : ctx ⊢ AtomVeneersLoaded frexplCanonAtom pl' := by
      refine Entails.trans (show ctx ⊢ emp by sep_cancel) ?_
      refine atomVeneersLoaded_of_relocs ?_
      intro r hr _
      match r, hr with
      | _, List.Mem.head _ => exact hven
    have hCodePl : ctx ⊢ CodeAtomLoaded frexplCanonAtom pl' :=
      Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
    refine frexpl_lowerSoundWith onExit pl' ctx envCtx unordStack (fun _ => unordStack)
      hCodePl hVenPl (fun _ _ => Nat.le_refl unordStack) ?_
    intro desc calleeCc sig' sp hmem hc hsig hcalls
    match desc, hmem with
    | _, List.Mem.head _ =>
      have hres : pl'.resolveTarget (.sym "__unordtf2" false) 0 = ext.symAddr 0 :=
        BitVec.add_zero (pl.symAddr "__unordtf2")
      refine ⟨rfl, ?_⟩
      rw [hres]
      exact hEnvCalls 0 1 calleeCc sig' sp hc hsig hcalls
  have hOk : AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (V4CallSpec.toAbiSpec frexpl_cc (80 + unordStack) (frexplV4Spec ePtr oldE)) .sysv :=
    abiCallOk_of_wpProgCall hLinked (sym := 1) (ccId := 0) (cc := frexpl_cc)
      (sig := CallSig.mixed 1 1 0 1 (80 + unordStack) .sysv) (spec := frexplV4Spec ePtr oldE)
      rfl rfl (frexpl_wp onExit symAddr ePtr oldE)
  refine hOk.conseq (Nat.le_refl (80 + unordStack)) ?_ ?_
  · intro rb
    dsimp only [frexplSpec, V4CallSpec.toAbiSpec, frexplV4Spec]
    refine pure_sepConj_elim_left fun hx0 => ?_
    exact sep_intro_pure_left ⟨rb.simd.v0, by
      change [Val.int W.w64 rb.x0, Val.v128 rb.simd.v0] = [Val.int W.w64 ePtr, Val.v128 rb.simd.v0]
      rw [hx0]⟩
  · intro rb rb'
    dsimp only [frexplSpec, V4CallSpec.toAbiSpec, frexplV4Spec]
    refine sepConj_mono (Entails.refl _) (pure_elim fun h => ?_)
    injection h with h0
    injection h0 with hval
    exact pure_intro hval

/-- Canonical-atom ProofLib V5 proof for `frexpl` over `frexplCanonAtom`. -/
theorem frexpl_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frexplCanonAtom pl)
    (hven : pl.veneerAt frexplCanonId 0x1c = none)
    (unordStack : Nat)
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (frexplUnordCalleeSpec unordStack))
    (ePtr : BitVec 64) (oldE : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr frexplCanonId) ctx (frexplSpec ePtr oldE unordStack) :=
  frexpl_codeAtom_ok frexplCanonAtom hcode hven unordStack hUnord ePtr oldE
    matchesCodeAtomTemplate_frexplCanon

/-- Symbol-address ProofLib V5 proof for `frexpl` over any matching `CodeAtom`. -/
theorem frexpl_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "frexpl" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x1c = none)
    (unordStack : Nat)
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (frexplUnordCalleeSpec unordStack))
    (ePtr : BitVec 64) (oldE : BitVec 32)
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) frexplCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "frexpl") ctx (frexplSpec ePtr oldE unordStack) := by
  rw [hsym]
  exact frexpl_codeAtom_ok atom hcode hven unordStack hUnord ePtr oldE hMatch

/-- Symbol-address ProofLib V5 proof for `frexpl` over `frexplCanonAtom`. -/
theorem frexpl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "frexpl" = pl.atomAddr frexplCanonId)
    (hcode : ctx ⊢ CodeAtomLoaded frexplCanonAtom pl)
    (hven : pl.veneerAt frexplCanonId 0x1c = none)
    (unordStack : Nat)
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (frexplUnordCalleeSpec unordStack))
    (ePtr : BitVec 64) (oldE : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "frexpl") ctx (frexplSpec ePtr oldE unordStack) :=
  frexpl_codeAtom_sym_ok hsym hcode hven unordStack hUnord ePtr oldE
    matchesCodeAtomTemplate_frexplCanon

end

end VerifiedLibraries.Musl.F128
