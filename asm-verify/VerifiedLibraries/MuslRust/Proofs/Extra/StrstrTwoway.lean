/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Proofs.Extra.StrExtraAtoms
public import VerifiedLibraries.MuslRust.Proofs.Pure.StrExtra

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.ExtraTwowayStrstrDecomp

/-!
# Verified `twoway_strstr` (`VerifiedLibraries.MuslRust.Proofs.Extra.StrstrTwoway`)

ProofLib V5 (`MidProg`) verification of stock Rust 1.98.1 musl `twoway_strstr`
(Crochemore-Perrin two-way substring search with 256-bit `byteset` and `shift[256]`
bad-character table).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.Generated.ExtraTwowayStrstrDecomp

/-! ## Public Specification & Atom Template Helpers -/

public section

/-- Canonical `AtomId` remapping for standalone `twoway_strstr` + `.rodata` zero table. -/
@[expose] def twowayStrstrIdMap (twowayId rodataId : AtomId) (id : AtomId) : AtomId :=
  if id == twowayStrstrCanonAtomId then twowayId
  else if id == strstrRodataCanonAtomId then rodataId
  else id

/-- `AbiSpec` for `twoway_strstr(hayPtr, needlePtr)` on non-empty NUL-terminated `needle` and
    NUL-terminated `hay` with sufficient trailing padding for musl's `memchr(z, 0, l | 63)`
    probes (`(needle.length ||| 63) ≤ 1 + hayTail.length`). -/
@[expose] def twowayStrstrSpec (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayTail needle needleTail : List (BitVec 8)) : AbiSpec where
  stackNeed := 2192
  pre := fun rb =>
    ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr ∧
      hayPtr ≠ 0#64 ∧
      0#8 ∉ hay ∧ 0#8 ∉ needle ∧
      1 ≤ needle.length ∧
      (needle.length ||| 63) ≤ 1 + hayTail.length ∧
      hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
      needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗
    ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
    ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)

#derive_abi_frames twowayStrstrSpec

end

/-! ## Pure Crochemore-Perrin Two-Way String Matching Lemmas -/

section PureTwoWay

/-- Shorthand byte lookup (avoids dependent index proofs inside pure invariants). -/
private abbrev byteAt (bs : List (BitVec 8)) (i : Nat) : BitVec 8 := bs.getD i 0#8

private theorem byteAt_eq_getElem {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    byteAt bs i = bs[i]'hi := by
  simp [byteAt, List.getD_eq_getElem?_getD, hi]

/-- Strict lexicographic order on suffixes of `n` parameterized by a byte order `lt`. -/
private def SuffixLt (lt : BitVec 8 → BitVec 8 → Prop) (n : List (BitVec 8)) (a b : Nat) : Prop :=
  (∃ m, a + m < n.length ∧ b + m < n.length ∧
      (∀ t, t < m → byteAt n (a + t) = byteAt n (b + t)) ∧
      lt (byteAt n (a + m)) (byteAt n (b + m))) ∨
  (b < a ∧ ∀ t, a + t < n.length → byteAt n (a + t) = byteAt n (b + t))

private def StrictOrder8 (lt : BitVec 8 → BitVec 8 → Prop) : Prop :=
  (∀ x, ¬ lt x x) ∧
  (∀ x y z, lt x y → lt y z → lt x z) ∧
  (∀ x y, x ≠ y → lt x y ∨ lt y x)

private theorem strictOrder8_lt : StrictOrder8 (fun a b : BitVec 8 => a.toNat < b.toNat) :=
  ⟨fun _ h => Nat.lt_irrefl _ h,
   fun _ _ _ h1 h2 => Nat.lt_trans h1 h2,
   fun x y hne => by
     rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
     · exact Or.inl h
     · exact absurd (BitVec.eq_of_toNat_eq h) hne
     · exact Or.inr h⟩

private theorem strictOrder8_gt : StrictOrder8 (fun a b : BitVec 8 => b.toNat < a.toNat) :=
  ⟨fun _ h => Nat.lt_irrefl _ h,
   fun _ _ _ h1 h2 => Nat.lt_trans h2 h1,
   fun x y hne => by
     rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
     · exact Or.inr h
     · exact absurd (BitVec.eq_of_toNat_eq h) hne
     · exact Or.inl h⟩

private theorem suffixLt_irrefl {lt : BitVec 8 → BitVec 8 → Prop} (hOrd : StrictOrder8 lt)
    (n : List (BitVec 8)) (a : Nat) : ¬ SuffixLt lt n a a := by
  rintro (⟨_, _, _, _, hlt⟩ | ⟨hlt, _⟩)
  · exact hOrd.1 _ hlt
  · omega

private theorem suffixLt_trans {lt : BitVec 8 → BitVec 8 → Prop} (hOrd : StrictOrder8 lt)
    (n : List (BitVec 8)) {a b c : Nat}
    (hab : SuffixLt lt n a b) (hbc : SuffixLt lt n b c) : SuffixLt lt n a c := by
  rcases hab with ⟨m1, ha1, hb1, heq1, hlt1⟩ | ⟨hba, hpref1⟩
  · rcases hbc with ⟨m2, hb2, hc2, heq2, hlt2⟩ | ⟨hcb, hpref2⟩
    · rcases Nat.lt_trichotomy m1 m2 with hm | rfl | hm
      · left; refine ⟨m1, ha1, by omega, fun t ht => ?_, ?_⟩
        · rw [heq1 t ht, heq2 t (by omega)]
        · rw [← heq2 m1 hm]; exact hlt1
      · left; refine ⟨m1, ha1, hc2, fun t ht => ?_, ?_⟩
        · rw [heq1 t ht, heq2 t ht]
        · exact hOrd.2.1 _ _ _ hlt1 hlt2
      · left; refine ⟨m2, by omega, hc2, fun t ht => ?_, ?_⟩
        · rw [heq1 t (by omega), heq2 t ht]
        · rw [heq1 m2 hm]; exact hlt2
    · left; refine ⟨m1, ha1, by omega, fun t ht => ?_, ?_⟩
      · rw [heq1 t ht, hpref2 t (by omega)]
      · rw [← hpref2 m1 hb1]; exact hlt1
  · rcases hbc with ⟨m2, hb2, hc2, heq2, hlt2⟩ | ⟨hcb, hpref2⟩
    · by_cases ha2 : a + m2 < n.length
      · left; refine ⟨m2, ha2, hc2, fun t ht => ?_, ?_⟩
        · rw [hpref1 t (by omega), heq2 t ht]
        · rw [hpref1 m2 ha2]; exact hlt2
      · right; refine ⟨by omega, fun t ht => ?_⟩
        rw [hpref1 t ht, heq2 t (by omega)]
    · right; refine ⟨by omega, fun t ht => ?_⟩
      rw [hpref1 t ht, hpref2 t (by omega)]

/-- Loop invariant of Duval / Crochemore-Perrin `max_suffix` parameterized by `lt`.
    Here `s = ip + 1`, `j = jp + 1`, `p = period`, `k = offset` (`1 ≤ k ≤ p`). -/
private structure MaxSuffixInv (lt : BitVec 8 → BitVec 8 → Prop)
    (n : List (BitVec 8)) (s j k p : Nat) : Prop where
  hs_lt_j : s < j
  hj_le : j ≤ n.length
  hp_pos : 1 ≤ p
  hk_pos : 1 ≤ k
  hk_le_p : k ≤ p
  hjk_le : j + k - 1 ≤ n.length
  hdvd : p ∣ (j - s)
  hper : ∀ t, s ≤ t → t + p < j + k - 1 → byteAt n t = byteAt n (t + p)
  hlt_left : ∀ r, r < s → SuffixLt lt n r s
  hlt_mid : ∀ r, s < r → r < s + p →
    ∃ m, r + m < s + p ∧
      (∀ t, t < m → byteAt n (r + t) = byteAt n (s + t)) ∧
      lt (byteAt n (r + m)) (byteAt n (s + m))

private theorem maxSuffixInv_init {lt : BitVec 8 → BitVec 8 → Prop}
    {n : List (BitVec 8)} (hne : 1 ≤ n.length) :
    MaxSuffixInv lt n 0 1 1 1 where
  hs_lt_j := by omega
  hj_le := hne
  hp_pos := by omega
  hk_pos := by omega
  hk_le_p := by omega
  hjk_le := by omega
  hdvd := ⟨1, by omega⟩
  hper := fun _ _ _ => by omega
  hlt_left := fun _ _ => by omega
  hlt_mid := fun _ _ _ => by omega

private theorem maxSuffixInv_sp_le_j {lt : BitVec 8 → BitVec 8 → Prop}
    {n : List (BitVec 8)} {s j k p : Nat} (inv : MaxSuffixInv lt n s j k p) :
    s + p ≤ j := by
  obtain ⟨q, hq⟩ := inv.hdvd
  have h1 := inv.hs_lt_j
  have h2 := inv.hp_pos
  rcases q with _ | q
  · simp at hq; omega
  · simp [Nat.mul_succ] at hq; omega

/-- Helper: periodicity by `p` shifts by any multiple `q * p`. -/
private theorem period_add_mul {n : List (BitVec 8)} {lo hi p : Nat}
    (hper : ∀ t, lo ≤ t → t + p < hi → byteAt n t = byteAt n (t + p)) (q : Nat) :
    ∀ t, lo ≤ t → t + q * p < hi → byteAt n t = byteAt n (t + q * p) := by
  induction q with
  | zero => intro t _ _; simp
  | succ q ih =>
    intro t ht hlt
    have h1 : t + q * p < hi := by rw [Nat.succ_mul] at hlt; omega
    have h2 := ih t ht h1
    have h3 := hper (t + q * p) (by omega) (by rw [Nat.succ_mul] at hlt; omega)
    rw [h2, h3]
    congr 1; rw [Nat.succ_mul]; omega

/-- Step 1 (`a == b`, `k < p`): `k' = k + 1`. -/
private theorem maxSuffixInv_eq_inc {lt : BitVec 8 → BitVec 8 → Prop}
    {n : List (BitVec 8)} {s j k p : Nat}
    (inv : MaxSuffixInv lt n s j k p)
    (hlt : j + k - 1 < n.length) (hklt : k < p)
    (heq : byteAt n (s + k - 1) = byteAt n (j + k - 1)) :
    MaxSuffixInv lt n s j (k + 1) p := by
  have hs_lt_j := inv.hs_lt_j
  have hj_le := inv.hj_le
  have hp_pos := inv.hp_pos
  have hk_pos := inv.hk_pos
  have hk_le_p := inv.hk_le_p
  obtain ⟨q, hq⟩ := inv.hdvd
  have hq_pos : 1 ≤ q := by rcases q with _ | q <;> simp_all <;> omega
  refine { inv with
    hk_pos := by omega
    hk_le_p := by omega
    hjk_le := by omega
    hper := fun t ht htp => ?_
  }
  by_cases hlt' : t + p < j + k - 1
  · exact inv.hper t ht hlt'
  · have ht_eq : t + p = j + k - 1 := by omega
    have hmul : (q - 1) * p + p = j - s := by
      have : p * q = q * p := Nat.mul_comm _ _
      cases q with | zero => omega | succ q' => simp [Nat.succ_mul] at *; omega
    have hstep := period_add_mul inv.hper (q - 1) (s + k - 1) (by omega) (by omega)
    have hidx : s + k - 1 + (q - 1) * p = t := by omega
    rw [ht_eq, ← heq, hstep, hidx]

/-- Step 2 (`a == b`, `k == p`): `j' = j + p`, `k' = 1`. -/
private theorem maxSuffixInv_eq_full {lt : BitVec 8 → BitVec 8 → Prop}
    {n : List (BitVec 8)} {s j k p : Nat}
    (inv : MaxSuffixInv lt n s j k p)
    (hlt : j + k - 1 < n.length) (hkp : k = p)
    (heq : byteAt n (s + k - 1) = byteAt n (j + k - 1)) :
    MaxSuffixInv lt n s (j + p) 1 p := by
  have hs_lt_j := inv.hs_lt_j
  have hj_le := inv.hj_le
  have hp_pos := inv.hp_pos
  have hk_pos := inv.hk_pos
  obtain ⟨q, hq⟩ := inv.hdvd
  have hq_pos : 1 ≤ q := by rcases q with _ | q <;> simp_all <;> omega
  refine { inv with
    hs_lt_j := by omega
    hj_le := by omega
    hk_pos := by omega
    hk_le_p := hp_pos
    hjk_le := by omega
    hdvd := ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
    hper := fun t ht htp => ?_
  }
  by_cases hlt' : t + p < j + k - 1
  · exact inv.hper t ht hlt'
  · have ht_eq : t + p = j + k - 1 := by omega
    have hmul : (q - 1) * p + p = j - s := by
      have : p * q = q * p := Nat.mul_comm _ _
      cases q with | zero => omega | succ q' => simp [Nat.succ_mul] at *; omega
    have hstep := period_add_mul inv.hper (q - 1) (s + k - 1) (by omega) (by omega)
    have hidx : s + k - 1 + (q - 1) * p = t := by omega
    rw [ht_eq, ← heq, hstep, hidx]

/-- Step 3 (`lt n[j+k-1] n[s+k-1]`): grow period `p' = j + k - s`, `j' = j + k`, `k' = 1`. -/
private theorem maxSuffixInv_grow_period {lt : BitVec 8 → BitVec 8 → Prop}
    (hOrd : StrictOrder8 lt) {n : List (BitVec 8)} {s j k p : Nat}
    (inv : MaxSuffixInv lt n s j k p)
    (hlt : j + k - 1 < n.length)
    (hcmp : lt (byteAt n (j + k - 1)) (byteAt n (s + k - 1))) :
    MaxSuffixInv lt n s (j + k) 1 (j + k - s) := by
  have hs_lt_j := inv.hs_lt_j
  have hj_le := inv.hj_le
  have hp_pos := inv.hp_pos
  have hk_pos := inv.hk_pos
  have hk_le_p := inv.hk_le_p
  have hsp : s + p ≤ j := maxSuffixInv_sp_le_j inv
  obtain ⟨q, hq⟩ := inv.hdvd
  have hq_comm : q * p = j - s := by rw [Nat.mul_comm]; exact hq.symm
  refine {
    hs_lt_j := by omega
    hj_le := by omega
    hp_pos := by omega
    hk_pos := by omega
    hk_le_p := by omega
    hjk_le := by omega
    hdvd := ⟨1, by omega⟩
    hper := fun _ _ _ => by omega
    hlt_left := inv.hlt_left
    hlt_mid := fun r hr1 hr2 => ?_
  }
  have hr_lt_jk : r < j + k := by omega
  by_cases hrj : r < j
  · let q' := (r - s) / p
    let r0 := (r - s) % p
    have hdiv : q' * p + r0 = r - s := by
      have := Nat.div_add_mod (r - s) p; rw [Nat.mul_comm] at this; omega
    have hr0_lt : r0 < p := Nat.mod_lt _ (by omega)
    have hq'_lt_q : q' < q := Nat.lt_of_not_le fun hge => by
      have h1 : q * p ≤ q' * p := Nat.mul_le_mul_right p hge
      omega
    by_cases hr0 : r0 = 0
    · have hq'_pos : 1 ≤ q' := by rcases q' with _ | q' <;> simp_all <;> omega
      refine ⟨j + k - 1 - r, by omega, fun t ht => ?_, ?_⟩
      · have hstep := period_add_mul inv.hper q' (s + t) (by omega) (by omega)
        have hidx : s + t + q' * p = r + t := by omega
        rw [← hidx]; exact hstep.symm
      · have hmul : (q - q') * p + q' * p = q * p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hstep := period_add_mul inv.hper (q - q') (s + k - 1) (by omega) (by omega)
        have hidx1 : r + (j + k - 1 - r) = j + k - 1 := by omega
        have hidx2 : s + k - 1 + (q - q') * p = s + (j + k - 1 - r) := by omega
        rw [hidx1, ← hidx2, ← hstep]; exact hcmp
    · obtain ⟨m, hm1, hm2, hm3⟩ := inv.hlt_mid (s + r0) (by omega) (by omega)
      have hrm_lt_j : r + m < j := by
        have h1 : (q' + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.succ_mul] at h1; omega
      refine ⟨m, by omega, fun t ht => ?_, ?_⟩
      · have hstep := period_add_mul inv.hper q' (s + r0 + t) (by omega) (by omega)
        have hidx : s + r0 + t + q' * p = r + t := by omega
        rw [← hidx, ← hstep]; exact hm2 t ht
      · have hstep := period_add_mul inv.hper q' (s + r0 + m) (by omega) (by omega)
        have hidx : s + r0 + m + q' * p = r + m := by omega
        rw [← hidx, ← hstep]; exact hm3
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hrj) with rfl | hj_lt_r
    · refine ⟨k - 1, by omega, fun t ht => ?_, ?_⟩
      · have hstep := period_add_mul inv.hper q (s + t) (by omega) (by omega)
        have hidx : s + t + q * p = j + t := by omega
        rw [← hidx]; exact hstep.symm
      · have h1 : j + (k - 1) = j + k - 1 := by omega
        have h2 : s + (k - 1) = s + k - 1 := by omega
        rw [h1, h2]; exact hcmp
    · let r' := s + (r - j)
      have hr'_lo : s < r' := by omega
      have hr'_hi : r' < s + p := by omega
      obtain ⟨m, hm1, hm2, hm3⟩ := inv.hlt_mid r' hr'_lo hr'_hi
      have hcopy : ∀ t, r + t < j + k - 1 → byteAt n (r + t) = byteAt n (r' + t) := by
        intro t ht
        have hstep := period_add_mul inv.hper q (r' + t) (by omega) (by omega)
        have hidx : r' + t + q * p = r + t := by omega
        rw [← hidx]; exact hstep.symm
      rcases Nat.lt_trichotomy (r' + m) (s + k - 1) with hlt' | heq' | hgt'
      · refine ⟨m, by omega, fun t ht => ?_, ?_⟩
        · rw [hcopy t (by omega)]; exact hm2 t ht
        · rw [hcopy m (by omega)]; exact hm3
      · refine ⟨m, by omega, fun t ht => ?_, ?_⟩
        · rw [hcopy t (by omega)]; exact hm2 t ht
        · have hidx1 : r + m = j + k - 1 := by omega
          rw [hidx1]
          have hm3' : lt (byteAt n (s + k - 1)) (byteAt n (s + m)) := by rw [← heq']; exact hm3
          exact hOrd.2.1 _ _ _ hcmp hm3'
      · let m' := s + k - 1 - r'
        refine ⟨m', by omega, fun t ht => ?_, ?_⟩
        · rw [hcopy t (by omega)]; exact hm2 t (by omega)
        · have hidx1 : r + m' = j + k - 1 := by omega
          have hidx2 : r' + m' = s + k - 1 := by omega
          have heq_m' := hm2 m' (by omega)
          rw [hidx1, ← heq_m', hidx2]; exact hcmp

/-- Step 4 (`lt n[s+k-1] n[j+k-1]`): advance `s' = j`, `j' = j + 1`, `k' = 1`, `p' = 1`. -/
private theorem maxSuffixInv_advance_s {lt : BitVec 8 → BitVec 8 → Prop}
    (hOrd : StrictOrder8 lt) {n : List (BitVec 8)} {s j k p : Nat}
    (inv : MaxSuffixInv lt n s j k p)
    (hlt : j + k - 1 < n.length)
    (hcmp : lt (byteAt n (s + k - 1)) (byteAt n (j + k - 1))) :
    MaxSuffixInv lt n j (j + 1) 1 1 := by
  have hs_lt_j := inv.hs_lt_j
  have hj_le := inv.hj_le
  have hp_pos := inv.hp_pos
  have hk_pos := inv.hk_pos
  have hk_le_p := inv.hk_le_p
  obtain ⟨q, hq⟩ := inv.hdvd
  have hq_comm : q * p = j - s := by rw [Nat.mul_comm]; exact hq.symm
  have hs_lt_j_sfx : SuffixLt lt n s j := by
    left; refine ⟨k - 1, by omega, by omega, fun t ht => ?_, ?_⟩
    · have hstep := period_add_mul inv.hper q (s + t) (by omega) (by omega)
      have hidx : s + t + q * p = j + t := by omega
      rw [← hidx]; exact hstep
    · have h1 : s + (k - 1) = s + k - 1 := by omega
      have h2 : j + (k - 1) = j + k - 1 := by omega
      rw [h1, h2]; exact hcmp
  refine {
    hs_lt_j := by omega
    hj_le := by omega
    hp_pos := by omega
    hk_pos := by omega
    hk_le_p := by omega
    hjk_le := by omega
    hdvd := ⟨1, by omega⟩
    hper := fun _ _ _ => by omega
    hlt_left := fun r hr => ?_
    hlt_mid := fun _ _ _ => by omega
  }
  rcases Nat.lt_trichotomy r s with hrs | rfl | hrs
  · exact suffixLt_trans hOrd n (inv.hlt_left r hrs) hs_lt_j_sfx
  · exact hs_lt_j_sfx
  · let q' := (r - s) / p
    let r0 := (r - s) % p
    have hdiv : q' * p + r0 = r - s := by
      have := Nat.div_add_mod (r - s) p; rw [Nat.mul_comm] at this; omega
    have hr0_lt : r0 < p := Nat.mod_lt _ (by omega)
    have hq'_lt_q : q' < q := Nat.lt_of_not_le fun hge => by
      have h1 : q * p ≤ q' * p := Nat.mul_le_mul_right p hge
      omega
    by_cases hr0 : r0 = 0
    · left; refine ⟨k - 1, by omega, by omega, fun t ht => ?_, ?_⟩
      · have h1 := period_add_mul inv.hper q' (s + t) (by omega) (by omega)
        have h2 := period_add_mul inv.hper q (s + t) (by omega) (by omega)
        have hi1 : s + t + q' * p = r + t := by omega
        have hi2 : s + t + q * p = j + t := by omega
        rw [← hi1, ← hi2, ← h1, ← h2]
      · have hmul : (q' + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.succ_mul] at hmul
        have h1 := period_add_mul inv.hper q' (s + k - 1) (by omega) (by omega)
        have hi1 : s + k - 1 + q' * p = r + (k - 1) := by omega
        have hi2 : j + (k - 1) = j + k - 1 := by omega
        rw [← hi1, hi2, ← h1]; exact hcmp
    · obtain ⟨m, hm1, hm2, hm3⟩ := inv.hlt_mid (s + r0) (by omega) (by omega)
      have hrm_lt_j : r + m < j := by
        have h1 : (q' + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.succ_mul] at h1; omega
      have hr_lt_s : SuffixLt lt n r s := by
        left; refine ⟨m, by omega, by omega, fun t ht => ?_, ?_⟩
        · have hstep := period_add_mul inv.hper q' (s + r0 + t) (by omega) (by omega)
          have hidx : s + r0 + t + q' * p = r + t := by omega
          rw [← hidx, ← hstep]; exact hm2 t ht
        · have hstep := period_add_mul inv.hper q' (s + r0 + m) (by omega) (by omega)
          have hidx : s + r0 + m + q' * p = r + m := by omega
          rw [← hidx, ← hstep]; exact hm3
      exact suffixLt_trans hOrd n hr_lt_s hs_lt_j_sfx

/-- Postcondition extracted when `max_suffix` terminates (`j + k - 1 = n.length`). -/
private structure MaxSuffixPost (lt : BitVec 8 → BitVec 8 → Prop)
    (n : List (BitVec 8)) (s p : Nat) : Prop where
  hs_lt : s < n.length
  hp_pos : 1 ≤ p
  hsp_le : s + p ≤ n.length
  hper : ∀ t, s ≤ t → t + p < n.length → byteAt n t = byteAt n (t + p)
  hmin_per : ∀ d, 1 ≤ d → d < p →
    ∃ t, s ≤ t ∧ t + d < n.length ∧ byteAt n t ≠ byteAt n (t + d)
  hmax : ∀ r, r < n.length → r ≠ s → SuffixLt lt n r s

private theorem maxSuffixPost_of_inv {lt : BitVec 8 → BitVec 8 → Prop}
    (hOrd : StrictOrder8 lt) {n : List (BitVec 8)} {s j k p : Nat}
    (inv : MaxSuffixInv lt n s j k p) (hdone : n.length ≤ j + k - 1) :
    MaxSuffixPost lt n s p := by
  have hs_lt_j := inv.hs_lt_j
  have hj_le := inv.hj_le
  have hp_pos := inv.hp_pos
  have hk_pos := inv.hk_pos
  have hsp : s + p ≤ j := maxSuffixInv_sp_le_j inv
  have hjk_eq : j + k - 1 = n.length := by have := inv.hjk_le; omega
  have hper_full : ∀ t, s ≤ t → t + p < n.length → byteAt n t = byteAt n (t + p) :=
    fun t ht htp => inv.hper t ht (by omega)
  refine {
    hs_lt := by omega
    hp_pos := hp_pos
    hsp_le := by omega
    hper := hper_full
    hmin_per := fun d hd1 hd2 => ?_
    hmax := fun r hr hne => ?_
  }
  · obtain ⟨m, hm1, _, hm3⟩ := inv.hlt_mid (s + d) (by omega) (by omega)
    refine ⟨s + m, by omega, by omega, fun heq => ?_⟩
    have hidx : s + m + d = s + d + m := by omega
    rw [hidx] at heq
    rw [← heq] at hm3
    exact hOrd.1 _ hm3
  · rcases Nat.lt_trichotomy r s with hrs | rfl | hrs
    · exact inv.hlt_left r hrs
    · exact absurd rfl hne
    · let q' := (r - s) / p
      let r0 := (r - s) % p
      have hdiv : q' * p + r0 = r - s := by
        have := Nat.div_add_mod (r - s) p; rw [Nat.mul_comm] at this; omega
      have hr0_lt : r0 < p := Nat.mod_lt _ (by omega)
      by_cases hr0 : r0 = 0
      · right; refine ⟨hrs, fun t ht => ?_⟩
        have hstep := period_add_mul hper_full q' (s + t) (by omega) (by omega)
        have hidx : s + t + q' * p = r + t := by omega
        rw [← hidx]; exact hstep.symm
      · obtain ⟨m, hm1, hm2, hm3⟩ := inv.hlt_mid (s + r0) (by omega) (by omega)
        by_cases hrm : r + m < n.length
        · left; refine ⟨m, hrm, by omega, fun t ht => ?_, ?_⟩
          · have hstep := period_add_mul hper_full q' (s + r0 + t) (by omega) (by omega)
            have hidx : s + r0 + t + q' * p = r + t := by omega
            rw [← hidx, ← hstep]; exact hm2 t ht
          · have hstep := period_add_mul hper_full q' (s + r0 + m) (by omega) (by omega)
            have hidx : s + r0 + m + q' * p = r + m := by omega
            rw [← hidx, ← hstep]; exact hm3
        · right; refine ⟨hrs, fun t ht => ?_⟩
          have hstep := period_add_mul hper_full q' (s + r0 + t) (by omega) (by omega)
          have hidx : s + r0 + t + q' * p = r + t := by omega
          rw [← hidx, ← hstep]; exact hm2 t (by omega)

/-- **Theorem 1 (Right-Half Mismatch Soundness)**:
    Given maximal suffixes `s₁` under `<` and `s₂` under `>` with `s = max s₁ s₂`,
    for any `s ≤ k < n.length` and `1 ≤ d ≤ k - s`, if `n[t - d] = n[t]` for all
    `max s d ≤ t < k`, then `n[k - d] = n[k]`. -/
private theorem crit_right_step {n : List (BitVec 8)} {s1 p1 s2 p2 s k d : Nat}
    (h1 : MaxSuffixPost (fun a b : BitVec 8 => a.toNat < b.toNat) n s1 p1)
    (h2 : MaxSuffixPost (fun a b : BitVec 8 => b.toNat < a.toNat) n s2 p2)
    (hs : s = max s1 s2)
    (hks : s ≤ k) (hk : k < n.length) (hd1 : 1 ≤ d) (hd2 : d ≤ k - s)
    (hmatch : ∀ t, s ≤ t → d ≤ t → t < k → byteAt n (t - d) = byteAt n t) :
    byteAt n (k - d) = byteAt n k := by
  apply Classical.byContradiction
  intro hne
  have aux : ∀ (lt gt : BitVec 8 → BitVec 8 → Prop) (hOrdLt : StrictOrder8 lt)
      (hOrdGt : StrictOrder8 gt) (slt sgt plt pgt : Nat),
      MaxSuffixPost lt n slt plt → MaxSuffixPost gt n sgt pgt →
      s = max slt sgt →
      lt (byteAt n (k - d)) (byteAt n k) →
      gt (byteAt n k) (byteAt n (k - d)) → False := by
    intro lt gt hOrdLt hOrdGt slt sgt plt pgt hLt hGt hs' hlt_k hgt_k
    by_cases hcase : s ≤ slt + d
    · have hbeat : SuffixLt lt n slt (slt + d) := by
        left; refine ⟨k - (slt + d), by omega, by omega, fun i hi => ?_, ?_⟩
        · have hm := hmatch (slt + d + i) (by omega) (by omega) (by omega)
          have hi1 : slt + d + i - d = slt + i := by omega
          rw [← hi1]; exact hm
        · have hi1 : slt + (k - (slt + d)) = k - d := by omega
          have hi2 : slt + d + (k - (slt + d)) = k := by omega
          rw [hi1, hi2]; exact hlt_k
      have hmax := hLt.hmax (slt + d) (by omega) (by omega)
      exact suffixLt_irrefl hOrdLt n slt (suffixLt_trans hOrdLt n hbeat hmax)
    · have hs_eq : s = sgt := by omega
      have hbeat : SuffixLt gt n sgt (s - d) := by
        left; refine ⟨k - s, by omega, by omega, fun i hi => ?_, ?_⟩
        · have hm := hmatch (s + i) (by omega) (by omega) (by omega)
          have hi1 : s + i - d = s - d + i := by omega
          have hi2 : sgt + i = s + i := by omega
          rw [hi2, ← hi1]; exact hm.symm
        · have hi1 : sgt + (k - s) = k := by omega
          have hi2 : s - d + (k - s) = k - d := by omega
          rw [hi1, hi2]; exact hgt_k
      have hmax := hGt.hmax (s - d) (by omega) (by omega)
      exact suffixLt_irrefl hOrdGt n sgt (suffixLt_trans hOrdGt n hbeat hmax)
  rcases strictOrder8_lt.2.2 _ _ hne with hlt | hgt
  · exact aux _ _ strictOrder8_lt strictOrder8_gt s1 s2 p1 p2 h1 h2 hs hlt hlt
  · exact aux _ _ strictOrder8_gt strictOrder8_lt s2 s1 p2 p1 h2 h1 (by omega) hgt hgt

/-- Local repetition at position `s` of length `d`: `n[i] = n[i + d]` across the split `s`. -/
private def IsLocalRep (n : List (BitVec 8)) (s d : Nat) : Prop :=
  ∀ i, s ≤ i + d → i < s → i + d < n.length → byteAt n i = byteAt n (i + d)

/-- Global period `d` of `n`. -/
private def IsGlobalPeriod (n : List (BitVec 8)) (d : Nat) : Prop :=
  ∀ i, i + d < n.length → byteAt n i = byteAt n (i + d)

/-- **Theorem 2 (Critical Factorization Theorem)**:
    Every local repetition `1 ≤ d < n.length` at `s = max s₁ s₂` satisfies `s < d`
    and is a global period of `n`. -/
private theorem crit_localRep_implies_global {n : List (BitVec 8)} {s1 p1 s2 p2 s d : Nat}
    (h1 : MaxSuffixPost (fun a b : BitVec 8 => a.toNat < b.toNat) n s1 p1)
    (h2 : MaxSuffixPost (fun a b : BitVec 8 => b.toNat < a.toNat) n s2 p2)
    (hs : s = max s1 s2)
    (hd1 : 1 ≤ d)
    (hrep : IsLocalRep n s d) :
    s < d ∧ IsGlobalPeriod n d := by
  have hs1_lt := h1.hs_lt
  have hs2_lt := h2.hs_lt
  have hright : ∀ t, t < n.length → s ≤ t → d ≤ t → byteAt n (t - d) = byteAt n t := by
    intro t
    refine Nat.strongRecOn t fun k ih hk hks hkd => ?_
    by_cases hlt : k - d < s
    · have h := hrep (k - d) (by omega) hlt (by omega)
      have hidx : k - d + d = k := by omega
      rw [hidx] at h; exact h
    · exact crit_right_step h1 h2 hs hks hk hd1 (by omega) (fun t ht1 ht2 ht3 =>
        ih t ht3 (by omega) ht1 ht2)
  have hno_pref : ∀ r, r < s → ¬ (∀ t, s + t < n.length → byteAt n (r + t) = byteAt n (s + t)) := by
    intro r hr hpref
    by_cases hs1 : s = s1
    · have hmax := h1.hmax r (by omega) (by omega)
      have hbeat : SuffixLt (fun a b : BitVec 8 => a.toNat < b.toNat) n s1 r :=
        Or.inr ⟨by omega, fun t ht => by
          have h := hpref t (by omega)
          have h1' : s1 + t = s + t := by omega
          rw [h1']; exact h.symm⟩
      exact suffixLt_irrefl strictOrder8_lt n s1 (suffixLt_trans strictOrder8_lt n hbeat hmax)
    · have hs2 : s = s2 := by omega
      have hmax := h2.hmax r (by omega) (by omega)
      have hbeat : SuffixLt (fun a b : BitVec 8 => b.toNat < a.toNat) n s2 r :=
        Or.inr ⟨by omega, fun t ht => by
          have h := hpref t (by omega)
          have h2' : s2 + t = s + t := by omega
          rw [h2']; exact h.symm⟩
      exact suffixLt_irrefl strictOrder8_gt n s2 (suffixLt_trans strictOrder8_gt n hbeat hmax)
  have hs_lt_d : s < d := Nat.lt_of_not_le fun hd_le_s => by
    exact hno_pref (s - d) (by omega) (fun t ht => by
      have h := hright (s + t) ht (by omega) (by omega)
      have hidx : s + t - d = s - d + t := by omega
      rw [← hidx]; exact h)
  refine ⟨hs_lt_d, fun i hi => ?_⟩
  have h := hright (i + d) hi (by omega) (by omega)
  have hidx : i + d - d = i := by omega
  rw [hidx] at h; exact h

/-- **Theorem 3 (Global Period `≤ l - s` forces `p` to be a global period)**:
    If `n` has any global period `1 ≤ d ≤ n.length - s`, then `s < p` and `p` itself is a
    global period of `n` (so `n[0..s) = n[p..p+s)`). -/
private theorem crit_globalPeriod_le_right_implies_p_global {n : List (BitVec 8)}
    {s1 p1 s2 p2 s p d : Nat}
    (h1 : MaxSuffixPost (fun a b : BitVec 8 => a.toNat < b.toNat) n s1 p1)
    (h2 : MaxSuffixPost (fun a b : BitVec 8 => b.toNat < a.toNat) n s2 p2)
    (hs : s = max s1 s2)
    (hwin : (s = s1 ∧ p = p1) ∨ (s = s2 ∧ p = p2))
    (hd1 : 1 ≤ d) (hd2 : d ≤ n.length - s) (hgd : IsGlobalPeriod n d) :
    s < p ∧ IsGlobalPeriod n p := by
  have hs1_lt := h1.hs_lt
  have hs2_lt := h2.hs_lt
  have hp_per : ∀ t, s ≤ t → t + p < n.length → byteAt n t = byteAt n (t + p) := by
    rcases hwin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.hper
    · exact h2.hper
  have hp_min : ∀ r, 1 ≤ r → r < p →
      ∃ t, s ≤ t ∧ t + r < n.length ∧ byteAt n t ≠ byteAt n (t + r) := by
    rcases hwin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.hmin_per
    · exact h2.hmin_per
  have hp_pos : 1 ≤ p := by
    rcases hwin with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact h1.hp_pos
    · exact h2.hp_pos
  revert hd1 hd2 hgd
  refine Nat.strongRecOn d fun d ih hd1 hd2 hgd => ?_
  have hsd : s < d :=
    (crit_localRep_implies_global h1 h2 hs hd1 (fun i _ _ hi => hgd i hi)).1
  have hp_le_d : p ≤ d := Nat.le_of_not_lt fun hlt => by
    obtain ⟨t, ht1, ht2, hne⟩ := hp_min d hd1 hlt
    exact hne (hgd t ht2)
  rcases Nat.eq_or_lt_of_le hp_le_d with rfl | hp_lt_d
  · exact ⟨hsd, hgd⟩
  · let r := d - p
    have hr_rep : IsLocalRep n s r := by
      intro i hi1 hi2 hi3
      have h_id := hgd i (by omega)
      have h_rp := hp_per (i + r) (by omega) (by omega)
      have hidx : i + r + p = i + d := by omega
      rw [h_id, ← hidx]; exact h_rp.symm
    have ⟨_, hgr⟩ := crit_localRep_implies_global h1 h2 hs (by omega) hr_rep
    exact ih r (by omega) (by omega) (by omega) hgr

/-- **Corollary 1 (Right-half mismatch shift)**:
    If `h[pos + j] = n[j]` for all `s ≤ j < k` and `h[pos + k] ≠ n[k]`, then no match of `n`
    in `h` can start at `pos + d` for any `0 ≤ d ≤ k - s`. -/
private theorem twoway_right_mismatch_no_match {n h : List (BitVec 8)}
    {s1 p1 s2 p2 s pos k : Nat}
    (h1 : MaxSuffixPost (fun a b : BitVec 8 => a.toNat < b.toNat) n s1 p1)
    (h2 : MaxSuffixPost (fun a b : BitVec 8 => b.toNat < a.toNat) n s2 p2)
    (hs : s = max s1 s2)
    (hks : s ≤ k) (hk : k < n.length)
    (hRight : ∀ j, s ≤ j → j < k → byteAt h (pos + j) = byteAt n j)
    (hNe : byteAt h (pos + k) ≠ byteAt n k) :
    ∀ d, d ≤ k - s → hasSubsliceAt n h (pos + d) = false := by
  intro d hd
  cases hsub : hasSubsliceAt n h (pos + d)
  · rfl
  · exfalso
    rw [hasSubsliceAt_iff] at hsub
    obtain ⟨hLe, hEq⟩ := hsub
    have hEqB : ∀ j, j < n.length → byteAt h (pos + d + j) = byteAt n j := fun j hj => by
      rw [byteAt_eq_getElem (by omega), byteAt_eq_getElem hj]; exact hEq j hj
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact hNe (by simpa using hEqB k hk)
    · have hmatch : ∀ t, s ≤ t → d ≤ t → t < k → byteAt n (t - d) = byteAt n t := by
        intro t ht1 ht2 ht3
        have hA := hEqB (t - d) (by omega)
        have hB := hRight t ht1 ht3
        have hidx : pos + d + (t - d) = pos + t := by omega
        rw [hidx] at hA
        rw [← hA, hB]
      have hkeq := crit_right_step h1 h2 hs hks hk hd_pos hd hmatch
      have hA := hEqB (k - d) (by omega)
      have hidx : pos + d + (k - d) = pos + k := by omega
      rw [hidx] at hA
      exact hNe (hA.trans hkeq)

/-- **Corollary 2 (Periodic left-half mismatch shift)**:
    If `h[pos + j] = n[j]` for all `s ≤ j < l`, and `hasSubsliceAt n h pos = false`,
    then no match of `n` in `h` can start at `pos + d` for any `0 ≤ d < p`. -/
private theorem twoway_periodic_left_mismatch_no_match {n h : List (BitVec 8)}
    {s1 p1 s2 p2 s p pos : Nat}
    (h1 : MaxSuffixPost (fun a b : BitVec 8 => a.toNat < b.toNat) n s1 p1)
    (h2 : MaxSuffixPost (fun a b : BitVec 8 => b.toNat < a.toNat) n s2 p2)
    (hwin : (s = s1 ∧ p = p1) ∨ (s = s2 ∧ p = p2))
    (hRight : ∀ j, s ≤ j → j < n.length → byteAt h (pos + j) = byteAt n j)
    (hNoZero : hasSubsliceAt n h pos = false) :
    ∀ d, d < p → hasSubsliceAt n h (pos + d) = false := by
  have hp_min : ∀ r, 1 ≤ r → r < p →
      ∃ t, s ≤ t ∧ t + r < n.length ∧ byteAt n t ≠ byteAt n (t + r) := by
    rcases hwin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.hmin_per
    · exact h2.hmin_per
  intro d hd
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using hNoZero
  · cases hsub : hasSubsliceAt n h (pos + d)
    · rfl
    · exfalso
      rw [hasSubsliceAt_iff] at hsub
      obtain ⟨hLe, hEq⟩ := hsub
      have hEqB : ∀ j, j < n.length → byteAt h (pos + d + j) = byteAt n j := fun j hj => by
        rw [byteAt_eq_getElem (by omega), byteAt_eq_getElem hj]; exact hEq j hj
      obtain ⟨t, ht1, ht2, hne⟩ := hp_min d hd_pos hd
      have hA := hEqB t (by omega)
      have hB := hRight (t + d) (by omega) ht2
      have hidx : pos + d + t = pos + (t + d) := by omega
      rw [hidx] at hA
      exact hne (hA.symm.trans hB)

/-- **Corollary 3 (Non-periodic left-half mismatch shift)**:
    If `n[0..s) ≠ n[p..p+s)` (so `s ≥ 1`), `h[pos + j] = n[j]` for all `s ≤ j < l`, and
    `hasSubsliceAt n h pos = false`, then no match can start in `[pos, pos + max(l - s, s - 1) + 1)`. -/
private theorem twoway_nonperiodic_left_mismatch_no_match {n h : List (BitVec 8)}
    {s1 p1 s2 p2 s p pos : Nat}
    (h1 : MaxSuffixPost (fun a b : BitVec 8 => a.toNat < b.toNat) n s1 p1)
    (h2 : MaxSuffixPost (fun a b : BitVec 8 => b.toNat < a.toNat) n s2 p2)
    (hs : s = max s1 s2)
    (hwin : (s = s1 ∧ p = p1) ∨ (s = s2 ∧ p = p2))
    (hNotPer : ¬ ∀ j, j < s → byteAt n j = byteAt n (p + j))
    (hRight : ∀ j, s ≤ j → j < n.length → byteAt h (pos + j) = byteAt n j)
    (hNoZero : hasSubsliceAt n h pos = false) :
    ∀ d, d < max (n.length - s) (s - 1) + 1 → hasSubsliceAt n h (pos + d) = false := by
  have hs1_lt := h1.hs_lt
  have hs2_lt := h2.hs_lt
  have hsp_le : s + p ≤ n.length := by
    rcases hwin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.hsp_le
    · exact h2.hsp_le
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => hNotPer (fun j hj => by omega)
  intro d hd
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using hNoZero
  · cases hsub : hasSubsliceAt n h (pos + d)
    · rfl
    · exfalso
      rw [hasSubsliceAt_iff] at hsub
      obtain ⟨hLe, hEq⟩ := hsub
      have hEqB : ∀ j, j < n.length → byteAt h (pos + d + j) = byteAt n j := fun j hj => by
        rw [byteAt_eq_getElem (by omega), byteAt_eq_getElem hj]; exact hEq j hj
      have hdl : d < n.length := by omega
      have hrep : IsLocalRep n s d := by
        intro i hi1 hi2 hi3
        have hA := hEqB i (by omega)
        have hB := hRight (i + d) hi1 hi3
        have hidx : pos + d + i = pos + (i + d) := by omega
        rw [hidx] at hA
        exact hA.symm.trans hB
      have ⟨hsd, hgd⟩ := crit_localRep_implies_global h1 h2 hs hd_pos hrep
      have hd_le_right : d ≤ n.length - s := by omega
      have ⟨_, hgp⟩ := crit_globalPeriod_le_right_implies_p_global h1 h2 hs hwin hd_pos hd_le_right hgd
      exact hNotPer (fun j hj => by
        have h := hgp j (by omega)
        have hidx : j + p = p + j := by omega
        rw [← hidx]; exact h)

/-- **Corollary 4 (Bad-character `mem` shift soundness)**:
    When `n` has global period `p` (`1 ≤ p ≤ n.length`), `h[pos + j] = n[j]` for all
    `j < n.length - p`, and `h[pos + n.length - 1] ≠ n[n.length - 1]`, no match of `n` in `h`
    can start at `pos + d` for any `0 ≤ d < n.length - p`. -/
private theorem twoway_mem_shift_no_match {n h : List (BitVec 8)} {p pos : Nat}
    (hl : 1 ≤ n.length) (hp : 1 ≤ p)
    (hgp : IsGlobalPeriod n p)
    (hMem : ∀ j, j < n.length - p → byteAt h (pos + j) = byteAt n j)
    (hLastNe : byteAt h (pos + n.length - 1) ≠ byteAt n (n.length - 1)) :
    ∀ d, d < n.length - p → hasSubsliceAt n h (pos + d) = false := by
  intro d hd
  cases hsub : hasSubsliceAt n h (pos + d)
  · rfl
  · exfalso
    rw [hasSubsliceAt_iff] at hsub
    obtain ⟨hLe, hEq⟩ := hsub
    have hEqB : ∀ j, j < n.length → byteAt h (pos + d + j) = byteAt n j := fun j hj => by
      rw [byteAt_eq_getElem (by omega), byteAt_eq_getElem hj]; exact hEq j hj
    let j := n.length - 1 - p - d
    have h1 : byteAt h (pos + n.length - 1) = byteAt n (n.length - 1 - d) := by
      have h := hEqB (n.length - 1 - d) (by omega)
      have hidx : pos + d + (n.length - 1 - d) = pos + n.length - 1 := by omega
      rw [hidx] at h; exact h
    have h2 : byteAt n j = byteAt n (n.length - 1 - d) := by
      have h := hgp j (by omega)
      have hidx : j + p = n.length - 1 - d := by omega
      rw [hidx] at h; exact h
    have h3 : byteAt h (pos + (d + j)) = byteAt n j := by
      have h := hEqB j (by omega)
      have hidx : pos + d + j = pos + (d + j) := by omega
      rw [hidx] at h; exact h
    have h4 := hMem (d + j) (by omega)
    have h5 : byteAt n (d + j) = byteAt n (n.length - 1) := by
      have h := hgp (d + j) (by omega)
      have hidx : d + j + p = n.length - 1 := by omega
      rw [hidx] at h; exact h
    exact hLastNe (by rw [h1, ← h2, ← h3, h4, h5])

end PureTwoWay

/-! ## Separation-Logic Helpers (`Dfrac` Halving, `byteset[4]`, `shift[256]`) -/

section SlHelpers

private def dfracHalf : Dfrac → Dfrac
  | .own q => .own q.div2
  | .discarded => .discarded

private theorem ptsTo_halve_dfrac (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs = (ptsTo addr (dfracHalf dq) bs ∗ ptsTo addr (dfracHalf dq) bs) := by
  cases dq with
  | own q => exact ptsTo_halve addr q bs
  | discarded =>
    have h := pers_dup_left (ptsTo addr .discarded bs) emp
    simpa [dfracHalf, sepConj_emp] using h

private def bytesetPtsTo (base : BitVec 64) (bs : Fin 4 → BitVec 64) : SepProp :=
  ptsToU64 base .full (bs 0) ∗
  ptsToU64 (base + 8#64) .full (bs 1) ∗
  ptsToU64 (base + 16#64) .full (bs 2) ∗
  ptsToU64 (base + 24#64) .full (bs 3)

private def bytesetHole (base : BitVec 64) (bs : Fin 4 → BitVec 64) (idx : Fin 4) : SepProp :=
  match idx with
  | ⟨0, _⟩ => ptsToU64 (base + 8#64) .full (bs 1) ∗ ptsToU64 (base + 16#64) .full (bs 2) ∗
      ptsToU64 (base + 24#64) .full (bs 3)
  | ⟨1, _⟩ => ptsToU64 base .full (bs 0) ∗ ptsToU64 (base + 16#64) .full (bs 2) ∗
      ptsToU64 (base + 24#64) .full (bs 3)
  | ⟨2, _⟩ => ptsToU64 base .full (bs 0) ∗ ptsToU64 (base + 8#64) .full (bs 1) ∗
      ptsToU64 (base + 24#64) .full (bs 3)
  | ⟨3, _⟩ => ptsToU64 base .full (bs 0) ∗ ptsToU64 (base + 8#64) .full (bs 1) ∗
      ptsToU64 (base + 16#64) .full (bs 2)

private theorem bytesetPtsTo_focus (base : BitVec 64) (bs : Fin 4 → BitVec 64) (idx : Fin 4) :
    bytesetPtsTo base bs =
      (ptsToU64 (base + BitVec.ofNat 64 (8 * idx.val)) .full (bs idx) ∗
        bytesetHole base bs idx) := by
  match idx with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    unfold bytesetPtsTo bytesetHole
    simp only [Nat.mul_zero, BitVec.add_zero]
    exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem bytesetPtsTo_unfocus (base : BitVec 64) (bs : Fin 4 → BitVec 64)
    (idx : Fin 4) (v : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 (8 * idx.val)) .full v ∗ bytesetHole base bs idx) =
      bytesetPtsTo base (fun k => if k = idx then v else bs k) := by
  match idx with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    unfold bytesetPtsTo bytesetHole
    simp only [Nat.mul_zero, BitVec.add_zero]
    exact Entails.antisymm (by sep_perm) (by sep_perm)

private def bytesetBit (bs : Fin 4 → BitVec 64) (b : BitVec 8) : Bool :=
  (bs ⟨b.toNat / 64, by omega⟩).getLsbD (b.toNat % 64)

private def shiftSlot (base : BitVec 64) (i : Nat) : Option (BitVec 64) → SepProp
  | some v => ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full v
  | none => ptsToUninit (base + BitVec.ofNat 64 (8 * i)) 8

private def shiftTableAt (base : BitVec 64) : Nat → List (Option (BitVec 64)) → SepProp
  | _, [] => emp
  | i, o :: rest => shiftSlot base i o ∗ shiftTableAt base (i + 1) rest

private def shiftTableHole (base : BitVec 64) (tbl : List (Option (BitVec 64))) (idx : Nat) : SepProp :=
  shiftTableAt base 0 (tbl.take idx) ∗ shiftTableAt base (idx + 1) (tbl.drop (idx + 1))

private theorem shiftTableAt_append (base : BitVec 64) (start : Nat)
    (xs ys : List (Option (BitVec 64))) :
    shiftTableAt base start (xs ++ ys) =
      (shiftTableAt base start xs ∗ shiftTableAt base (start + xs.length) ys) := by
  induction xs generalizing start with
  | nil => simp [shiftTableAt]
  | cons o xs ih =>
    simp only [List.cons_append, shiftTableAt, List.length_cons, ih (start + 1)]
    have hidx : start + 1 + xs.length = start + (xs.length + 1) := by omega
    rw [hidx, sepConj_assoc]

private theorem shiftTableAt_focus (base : BitVec 64) (tbl : List (Option (BitVec 64)))
    {idx : Nat} (hidx : idx < tbl.length) :
    shiftTableAt base 0 tbl =
      (shiftSlot base idx (tbl[idx]'hidx) ∗ shiftTableHole base tbl idx) := by
  have hsplit : tbl = tbl.take idx ++ [tbl[idx]'hidx] ++ tbl.drop (idx + 1) := by
    simp [List.take_append_getElem, List.take_append_drop]
  have h0 : shiftTableAt base 0 tbl =
      shiftTableAt base 0 (tbl.take idx ++ [tbl[idx]'hidx] ++ tbl.drop (idx + 1)) :=
    congrArg (shiftTableAt base 0) hsplit
  rw [h0, shiftTableAt_append, shiftTableAt_append]
  have hlen1 : (tbl.take idx).length = idx := List.length_take_of_le (by omega)
  have hlen2 : (tbl.take idx ++ [tbl[idx]'hidx]).length = idx + 1 := by
    simp only [List.length_append, List.length_singleton, hlen1]
  simp only [hlen1, hlen2, Nat.zero_add, shiftTableAt, sepConj_emp, shiftTableHole]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem shiftTableAt_unfocus (base : BitVec 64) (tbl : List (Option (BitVec 64)))
    {idx : Nat} (hidx : idx < tbl.length) (v : Option (BitVec 64)) :
    (shiftSlot base idx v ∗ shiftTableHole base tbl idx) =
      shiftTableAt base 0 (tbl.set idx v) := by
  have hlen : (tbl.set idx v).length = tbl.length := List.length_set
  have hget : (tbl.set idx v)[idx]'(by omega) = v := List.getElem_set_self (by omega)
  have htake : (tbl.set idx v).take idx = tbl.take idx := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_take]
    have hi_lt : i < idx := by simp at hi2; omega
    exact List.getElem_set_ne (by omega : idx ≠ i) _
  have hdrop : (tbl.set idx v).drop (idx + 1) = tbl.drop (idx + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_drop]
    exact List.getElem_set_ne (by omega : idx ≠ idx + 1 + i) _
  have h := shiftTableAt_focus base (tbl.set idx v) (idx := idx) (by omega)
  rw [hget] at h
  unfold shiftTableHole at h ⊢
  rw [htake, hdrop] at h
  exact h.symm

private theorem shiftTableAt_of_uninit (base : BitVec 64) (start n : Nat)
    (h64 : 8 * n ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 (8 * start)) (8 * n) =
      shiftTableAt base start (List.replicate n none) := by
  induction n generalizing start with
  | zero => simp [shiftTableAt, ptsToUninit_zero]
  | succ k ih =>
    have h8 : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [h8, ptsToUninit_split _ 8 (8 * k) (by omega)]
    have haddr : base + BitVec.ofNat 64 (8 * start) + 8#64 =
        base + BitVec.ofNat 64 (8 * (start + 1)) := by
      have : BitVec.ofNat 64 (8 * start) + 8#64 = BitVec.ofNat 64 (8 * (start + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [BitVec.add_assoc, this]
    rw [haddr, ih (start + 1) (by omega)]
    rfl

private theorem shiftTableAt_to_uninit (base : BitVec 64) (start : Nat)
    (tbl : List (Option (BitVec 64))) (h64 : 8 * tbl.length ≤ 2 ^ 64) :
    shiftTableAt base start tbl ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (8 * start)) (8 * tbl.length) := by
  induction tbl generalizing start with
  | nil => simp [shiftTableAt, ptsToUninit_zero]; exact bupd_intro _
  | cons o rest ih =>
    have hlen_cons : (o :: rest).length = rest.length + 1 := rfl
    simp only [shiftTableAt, List.length_cons]
    have hslot : shiftSlot base start o ⊢
        |==> ptsToUninit (base + BitVec.ofNat 64 (8 * start)) 8 := by
      cases o with
      | none => exact bupd_intro _
      | some v => exact AtomSep.ptsToU64_to_uninit _ _
    have hrest := ih (start + 1) (by omega)
    have hboth := bupd_sep_pair hslot hrest
    refine Entails.trans hboth (bupd_mono ?_)
    have haddr : base + BitVec.ofNat 64 (8 * start) + 8#64 =
        base + BitVec.ofNat 64 (8 * (start + 1)) := by
      have : BitVec.ofNat 64 (8 * start) + 8#64 = BitVec.ofNat 64 (8 * (start + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [BitVec.add_assoc, this]
    have h8 : 8 * (rest.length + 1) = 8 + 8 * rest.length := by omega
    rw [h8, ptsToUninit_split _ 8 (8 * rest.length) (by omega), haddr]
    exact Entails.refl _

end SlHelpers

section MachineProof

private def memcmpV4Spec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args =>
      ⌜args = [.int .w64 p1, .int .w64 p2, .int .w64 (BitVec.ofNat 64 bs1.length)] ∧
        bs1.length = bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧
        p2.toNat + bs2.length ≤ 2 ^ 64 ∧
        bs1.length < 2 ^ 64⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
    post := fun _ rets =>
      ∃ₛ r0 : BitVec 64,
        ⌜rets = [.int .w64 r0] ∧
          r0.truncate 32 = VerifiedLibraries.Musl.Pure.pureMemcmpVal bs1 bs2⌝ ∗
        ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 }

private def memchrV4Spec (ptr : BitVec 64) (c : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args =>
      ⌜args = [.int .w64 ptr, .int .w64 c, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
        ptr.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length < 2 ^ 64⌝ ∗
      ptsTo ptr dq bs
    post := fun _ rets =>
      ⌜rets = [.int .w64 (match bytesFindIdx bs (BitVec.truncate 8 c) with
        | some idx => ptr + BitVec.ofNat 64 idx
        | none => 0#64)]⌝ ∗
      ptsTo ptr dq bs }

private def twowaySymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr strstrRodataCanonAtomId
  | 1 => pl.symAddr "memcmp"
  | 2 => pl.symAddr "memchr"
  | 3 => pl.atomAddr twowayStrstrCanonAtomId
  | _ => 0#64

private def twowayBaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := twowaySymAddr pl
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := extraTwowayStrstr_ccTable }

private def twowayExt (pl : LinkPlacement) : Arm64EnvCtx :=
  ((twowayBaseEnv pl).withCallFam 1 1 (fun x : BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) =>
      memcmpV4Spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))
    |>.withCallFam 2 1 (fun x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) =>
      memchrV4Spec x.1 x.2.1 x.2.2.1 x.2.2.2)

private def twowayProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := extraTwowayStrstr_l2, cc := 0 }

private def twowayPost (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8)) (ab : AllocaId → BitVec 64)
    (rets : List Val) : SepProp :=
  ⌜rets = [.int .w64 (strstrPtr hayPtr needle hay)]⌝ ∗
  ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
  ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
  |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab

private def twowayCtx (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8)) : MidBlockCtx arm64V4Arch .erased where
  prog := twowayProg
  ext := twowayExt pl
  cfg := cfg
  onExit := onExit
  fn := extraTwowayStrstr_l2
  ab := ab
  post := twowayPost hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail ab

private theorem bytesetPtsTo_to_uninit (base : BitVec 64) (bs : Fin 4 → BitVec 64) :
    bytesetPtsTo base bs ⊢ |==> ptsToUninit base 32 := by
  unfold bytesetPtsTo
  have h01 := bupd_sep_pair (AtomSep.ptsToU64_to_uninit base (bs 0))
    (AtomSep.ptsToU64_to_uninit (base + 8#64) (bs 1))
  have h23 := bupd_sep_pair (AtomSep.ptsToU64_to_uninit (base + 16#64) (bs 2))
    (AtomSep.ptsToU64_to_uninit (base + 24#64) (bs 3))
  have hall := bupd_sep_pair h01 h23
  refine Entails.trans (by sep_perm) (Entails.trans hall (bupd_mono ?_))
  have h1 : ptsToUninit base 16 = (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8) :=
    ptsToUninit_split base 8 8 (by decide)
  have h2 : ptsToUninit (base + 16#64) 16 =
      (ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 16#64 + 8#64) 8) :=
    ptsToUninit_split (base + 16#64) 8 8 (by decide)
  have h3 : ptsToUninit base 32 = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16) :=
    ptsToUninit_split base 16 16 (by decide)
  have h24 : base + 16#64 + 8#64 = base + 24#64 := by bv_omega
  rw [h24] at h2
  rw [h3, h1, h2]
  sep_perm

private theorem twoway_reclaim_stack_uninit16 (ab : AllocaId → BitVec 64)
    (hab : AllocaBounds extraTwowayStrstr_l2.allocas ab)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64))) (htbl : tbl.length = 256) :
    (ptsToUninit (ab 0) 16 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl) ⊢
      |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab := by
  have hA := bupd_intro (ptsToUninit (ab 0) 16)
  have hB := bytesetPtsTo_to_uninit (ab 0 + 16#64) bs
  have hC := shiftTableAt_to_uninit (ab 0 + 48#64) 0 tbl (by omega)
  have hBC := bupd_sep_pair hB hC
  have hABC := bupd_sep_pair hA hBC
  refine Entails.trans (by sep_perm) (Entails.trans hABC (bupd_mono ?_))
  have hmid : midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab =
      (⌜(ab 0).toNat + 2096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 2096) := by
    have hall : extraTwowayStrstr_l2.allocas = [{ size := 2096, align := 16 }] := by decide
    rw [hall]
    simp [midAllocaRes, midAllocaResAux]
  have hbd : (ab 0).toNat + 2096 ≤ 2 ^ 64 := by
    have hall : extraTwowayStrstr_l2.allocas = [{ size := 2096, align := 16 }] := by decide
    exact hab 0 { size := 2096, align := 16 } (by rw [hall]; rfl)
  rw [hmid]
  have hsp1 : ptsToUninit (ab 0) 2096 = (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 2080) :=
    ptsToUninit_split (ab 0) 16 2080 (by decide)
  have hsp2 : ptsToUninit (ab 0 + 16#64) 2080 =
      (ptsToUninit (ab 0 + 16#64) 32 ∗ ptsToUninit (ab 0 + 16#64 + 32#64) 2048) :=
    ptsToUninit_split (ab 0 + 16#64) 32 2048 (by decide)
  have h48 : ab 0 + 16#64 + 32#64 = ab 0 + 48#64 := by bv_omega
  have h048 : ab 0 + 48#64 + BitVec.ofNat 64 (8 * 0) = ab 0 + 48#64 := by bv_omega
  rw [h048, htbl] at *
  rw [hsp1, hsp2, h48]
  exact pure_sepConj_intro_left hbd (by sep_perm)

private theorem twoway_reclaim_stack_init16 (ab : AllocaId → BitVec 64)
    (hab : AllocaBounds extraTwowayStrstr_l2.allocas ab)
    (ms mem0 : BitVec 64) (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64)))
    (htbl : tbl.length = 256) :
    (ptsToU64 (ab 0) .full ms ∗ ptsToU64 (ab 0 + 8#64) .full mem0 ∗
      bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl) ⊢
      |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab := by
  have h01 := bupd_sep_pair (AtomSep.ptsToU64_to_uninit (ab 0) ms)
    (AtomSep.ptsToU64_to_uninit (ab 0 + 8#64) mem0)
  have h16 : (ptsToU64 (ab 0) .full ms ∗ ptsToU64 (ab 0 + 8#64) .full mem0) ⊢
      |==> ptsToUninit (ab 0) 16 := by
    refine Entails.trans h01 (bupd_mono ?_)
    rw [ptsToUninit_split (ab 0) 8 8 (by decide)]
    exact Entails.refl _
  have hrest := twoway_reclaim_stack_uninit16 ab hab bs tbl htbl
  refine Entails.trans (by sep_perm) (Entails.trans
    (bupd_sep_pair h16 (bupd_intro (bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl))) ?_)
  exact bupd_bind (Entails.trans (by sep_perm) hrest)

private theorem twoway_blk46_ret (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr retVal : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hRet : retVal = strstrPtr hayPtr needle hay) :
    (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
      |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        46 [.int .w64 retVal] := by
  prog_steps_block
  subst hRet
  exact pure_sepConj_intro_left rfl (by sep_perm)

private theorem twoway_blk43_ret0 (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hNone : strstrPtr hayPtr needle hay = 0#64) :
    (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
      |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        43 [] := by
  prog_steps_block
  exact twoway_blk46_ret pl cfg onExit ab hayPtr needlePtr 0#64 dqHay dqNeedle
    hay hayTail needle needleTail hNone.symm

private theorem twoway_blk42_ret0 (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hNone : strstrPtr hayPtr needle hay = 0#64) :
    (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
      |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        42 [] := by
  prog_steps_block
  exact twoway_blk43_ret0 pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle
    hay hayTail needle needleTail hNone

private theorem twoway_blk45_ret (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr retVal : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hRet : retVal = strstrPtr hayPtr needle hay) :
    (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
      |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        45 [.int .w64 retVal] := by
  prog_steps_block
  exact twoway_blk46_ret pl cfg onExit ab hayPtr needlePtr retVal dqHay dqNeedle
    hay hayTail needle needleTail hRet

private structure Phase1TableInv (needle : List (BitVec 8)) (i : Nat)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64))) : Prop where
  htbl_len : tbl.length = 256
  hbit_iff : ∀ b : BitVec 8, bytesetBit bs b = true ↔
    ∃ j, j < i ∧ j < needle.length ∧ byteAt needle j = b
  hshift : ∀ b : BitVec 8, bytesetBit bs b = true →
    ∃ s : Nat, 1 ≤ s ∧ s ≤ i ∧
      tbl[b.toNat]'(by omega) = some (BitVec.ofNat 64 s) ∧
      ∀ j, s ≤ j → j < i → j < needle.length → byteAt needle j ≠ b

private theorem phase1TableInv_init (needle : List (BitVec 8)) :
    Phase1TableInv needle 0 (fun _ => 0#64) (List.replicate 256 none) where
  htbl_len := List.length_replicate
  hbit_iff := fun b => by simp [bytesetBit]
  hshift := fun b hb => by simp [bytesetBit] at hb

private theorem phase1TableInv_step {needle : List (BitVec 8)} {i : Nat}
    {bs : Fin 4 → BitVec 64} {tbl : List (Option (BitVec 64))}
    (inv : Phase1TableInv needle i bs tbl)
    (hi : i < needle.length) :
    let b := byteAt needle i
    let idx : Fin 4 := ⟨b.toNat / 64, by omega⟩
    let mask : BitVec 64 := 1#64 <<< (b.toNat % 64)
    let bs' : Fin 4 → BitVec 64 := fun k => if k = idx then bs idx ||| mask else bs k
    Phase1TableInv needle (i + 1) bs'
      (tbl.set b.toNat (some (BitVec.ofNat 64 (i + 1)))) := by
  intro b idx mask bs'
  have hbit_new : ∀ c : BitVec 8,
      bytesetBit bs' c = (bytesetBit bs c || decide (c = b)) := by
    intro c
    unfold bytesetBit
    dsimp only [bs']
    by_cases hdiv : (⟨c.toNat / 64, by omega⟩ : Fin 4) = idx
    · simp only [hdiv, ↓reduceIte, BitVec.getLsbD_or, mask, BitVec.getLsbD_shiftLeft,
        Nat.mod_lt _ (by decide : 0 < 64), decide_true, Bool.true_and]
      have hdiv_val : c.toNat / 64 = b.toNat / 64 := congrArg Fin.val hdiv
      have hlsb : (1#64).getLsbD (c.toNat % 64 - b.toNat % 64) =
          decide (c.toNat % 64 - b.toNat % 64 = 0) := by
        cases h : c.toNat % 64 - b.toNat % 64 <;> simp
      have hcb : (!decide (c.toNat % 64 < b.toNat % 64) &&
          (1#64).getLsbD (c.toNat % 64 - b.toNat % 64)) = decide (c = b) := by
        rw [hlsb]
        by_cases hcb' : c = b
        · subst hcb'; simp
        · have hmod_ne : c.toNat % 64 ≠ b.toNat % 64 := fun hmod =>
            hcb' (BitVec.eq_of_toNat_eq (by omega))
          cases hlt : decide (c.toNat % 64 < b.toNat % 64)
          · simp only [decide_eq_false_iff_not] at hlt
            have hne0 : c.toNat % 64 - b.toNat % 64 ≠ 0 := by omega
            simp [hne0, hcb']
          · simp [hcb']
      rw [hcb]
    · simp only [hdiv, ↓reduceIte]
      have hcb : c ≠ b := fun h => hdiv (by ext; simp [h, idx])
      simp [hcb]
  refine {
    htbl_len := by simp [inv.htbl_len]
    hbit_iff := fun c => by
      rw [hbit_new c]
      simp only [Bool.or_eq_true, decide_eq_true_eq, inv.hbit_iff c]
      constructor
      · rintro (⟨j, hj1, hj2, hjeq⟩ | rfl)
        · exact ⟨j, by omega, hj2, hjeq⟩
        · exact ⟨i, by omega, hi, rfl⟩
      · rintro ⟨j, hj1, hj2, hjeq⟩
        by_cases hji : j < i
        · exact Or.inl ⟨j, hji, hj2, hjeq⟩
        · have rfl_j : j = i := by omega
          subst rfl_j; exact Or.inr hjeq.symm
    hshift := fun c hc => by
      rw [hbit_new c] at hc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      by_cases hcb : c = b
      · subst hcb
        refine ⟨i + 1, by omega, by omega, ?_, fun j hj1 hj2 _ => by omega⟩
        simp [List.getElem_set_self]
      · have hc_old : bytesetBit bs c = true := by
          rcases hc with h | h
          · exact h
          · exact absurd h hcb
        obtain ⟨s, hs1, hs2, hget, hno⟩ := inv.hshift c hc_old
        have hne_nat : b.toNat ≠ c.toNat := fun h => hcb (BitVec.eq_of_toNat_eq h.symm)
        refine ⟨s, hs1, by omega, ?_, fun j hj1 hj2 hjl => ?_⟩
        · rw [List.getElem_set_ne hne_nat]; exact hget
        · by_cases hji : j < i
          · exact hno j hj1 hji hjl
          · have rfl_j : j = i := by omega
            subst rfl_j; exact fun heq => hcb heq.symm
  }

private theorem bv8_shift_off (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * b.toNat) := by
  revert b; decide

private theorem bv8_byteset_off (b : BitVec 8) :
    ((b.zeroExtend 64 >>> 6) &&& 3#64) <<< 3 = BitVec.ofNat 64 (8 * (b.toNat / 64)) := by
  revert b; decide

private theorem bv8_test_bit0 (w : BitVec 64) (b : BitVec 8) :
    ((w >>> (b.toNat % 64)) &&& 1#64 == 0#64) = !(w.getLsbD (b.toNat % 64)) := by
  cases h : w.getLsbD (b.toNat % 64) with
  | false =>
    simp only [Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    cases i with
    | zero => simp [h]
    | succ k => simp
  | true =>
    simp only [Bool.not_true, beq_eq_false_iff_ne]
    intro heq
    have h0 := congrArg (fun x => x.getLsbD 0) heq
    simp [h] at h0

private theorem load_u8_at {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hPull : P = (ptsTo base dq bs ∗ F))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLt : off < bs.length)
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit rest (.int .w8 (bs[off]'hLt) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.load .w8 addrVar :: rest) env k :=
  wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    hPull hAddr hLt hCont

private theorem load_u64_at {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a v : BitVec 64} {dq : Dfrac} {F : SepProp}
    (hPull : P = (ptsToU64 a dq v ∗ F))
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit rest (.int .w64 v :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  have hdec : Val.decodeLE .w64 (AsmCore.leBytes64 v) = .int .w64 v :=
    ProofLib.V4.Tactics.val_decodeLE_w64 v
  refine wpOps_load_ptsTo_pulled_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    hPull hAddr (leBytes64_len v) ?_
  rw [hdec]; exact hCont

private theorem store_u64_at {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a oldV newV : BitVec 64} {F : SepProp}
    (hPull : P = (ptsToU64 a .full oldV ∗ F))
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 newV)
    (hCont : (ptsToU64 a .full newV ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit rest env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_full_pulled_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    hPull hAddr hVal (leBytes64_len oldV) hCont

private theorem store_u64_uninit_at {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a newV : BitVec 64} {F : SepProp}
    (hPull : P = (ptsToUninit a 8 ∗ F))
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 newV)
    (hCont : (ptsToU64 a .full newV ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit rest env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_uninit_exact_pulled_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    hPull hAddr hVal hCont

/-- Phase 1 loop (`blk 1`): fills `byteset[4]` and `shift[256]`, computing `l = needle.length`
    (or returns `0` via `blk 43` if `hay` terminates before `needle`). -/
private theorem twoway_phase1_loop (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hab : AllocaBounds extraTwowayStrstr_l2.allocas ab)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (h0h : 0#8 ∉ hay) (h0n : 0#8 ∉ needle)
    (hCont7 : ∀ (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64))),
      Phase1TableInv needle needle.length bs tbl →
      needle.length ≤ hay.length →
      (ptsToUninit (ab 0) 16 ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        7 [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
           .int .w64 hayPtr, .int .w64 (ab 0 + 16#64), .int .w64 0#64,
           .int .w64 (-1#64), .int .w64 1#64]) :
    ∀ (rem : Nat) (i : Nat) (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64))),
      rem = needle.length - i →
      i ≤ needle.length →
      i ≤ hay.length →
      Phase1TableInv needle i bs tbl →
      (ptsToUninit (ab 0) 16 ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        1 [.int .w64 1#64, .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 i),
           .int .w64 needlePtr, .int .w64 hayPtr, .int .w64 (ab 0 + 16#64)] := by
  intro rem
  induction rem with
  | zero =>
    intro i bs tbl hrem hi hh hInv
    have hi_eq : i = needle.length := by omega
    subst hi_eq
    have hnb : (needle ++ 0#8 :: needleTail)[needle.length]'(by simp) = 0#8 := by simp
    prog_enter
    prog_pure
    refine load_u8_at (base := needlePtr) (dq := dqNeedle)
      (bs := needle ++ 0#8 :: needleTail) (off := needle.length)
      (F := ptsToUninit (ab 0) 16 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
      (Entails.antisymm (by sep_perm) (by sep_perm))
      rfl (by simp) ?_
    simp only [hnb]
    prog_steps_block
    prog_steps_block
    exact hCont7 bs tbl hInv hh
  | succ rem' ih =>
    intro i bs tbl hrem hi hh hInv
    have hi_lt : i < needle.length := by omega
    have hnb_eq : (needle ++ 0#8 :: needleTail)[i]'(by simp; omega) = byteAt needle i := by
      rw [List.getElem_append_left hi_lt, byteAt_eq_getElem hi_lt]
    have hnb_nz : byteAt needle i ≠ 0#8 := by
      intro h0
      have hmem : needle[i]'hi_lt ∈ needle := List.getElem_mem hi_lt
      rw [← byteAt_eq_getElem hi_lt, h0] at hmem
      exact h0n hmem
    have hcond0 : ((byteAt needle i).zeroExtend 32 == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0; apply hnb_nz; bv_omega
    prog_enter
    prog_pure
    refine load_u8_at (base := needlePtr) (dq := dqNeedle)
      (bs := needle ++ 0#8 :: needleTail) (off := i)
      (F := ptsToUninit (ab 0) 16 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
      (Entails.antisymm (by sep_perm) (by sep_perm))
      rfl (by simp; omega) ?_
    simp only [hnb_eq]
    prog_steps_block
    simp only [hcond0, Bool.false_eq_true, ↓reduceIte]
    -- Now in `blk 2`: load `hay[i]`, check if 0!
    prog_enter
    prog_pure
    refine load_u8_at (base := hayPtr) (dq := dqHay)
      (bs := hay ++ 0#8 :: hayTail) (off := i)
      (F := ptsToUninit (ab 0) 16 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
      (Entails.antisymm (by sep_perm) (by sep_perm))
      rfl (by simp; omega) ?_
    by_cases hhi_lt : i < hay.length
    · have hhb_nz : (hay ++ 0#8 :: hayTail)[i]'(by simp; omega) ≠ 0#8 := by
        rw [List.getElem_append_left hhi_lt]
        intro h0
        have hmem : hay[i]'hhi_lt ∈ hay := List.getElem_mem hhi_lt
        rw [h0] at hmem
        exact h0h hmem
      have hcond1 : (((hay ++ 0#8 :: hayTail)[i]'(by simp; omega)).zeroExtend 32 == 0#32) = false := by
        rw [beq_eq_false_iff_ne]
        intro h0; apply hhb_nz; bv_omega
      prog_steps_block
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte]
      -- Now in `blk 3`: store `i + 1` into `shift[b]` and OR bit into `byteset[b >> 6]`!
      have hi1_bv : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by bv_omega
      obtain ⟨b, hb_eq⟩ : ∃ b : BitVec 8, byteAt needle i = b := ⟨byteAt needle i, rfl⟩
      rw [hb_eq]
      have hstep0 : Phase1TableInv needle (i + 1)
          (fun k => if k = ⟨b.toNat / 64, by omega⟩ then
            bs ⟨b.toNat / 64, by omega⟩ ||| 1#64 <<< (b.toNat % 64) else bs k)
          (tbl.set b.toNat (some (BitVec.ofNat 64 (i + 1)))) := by
        subst hb_eq; exact phase1TableInv_step hInv hi_lt
      have hmod_zext : (BitVec.zeroExtend 64 b).toNat % 64 = b.toNat % 64 := by simp
      rw [hmod_zext, hi1_bv]
      let idx : Fin 4 := ⟨b.toNat / 64, by omega⟩
      have htbl_len := hInv.htbl_len
      have hb_lt256 : b.toNat < tbl.length := by omega
      have hshift_addr : (ab 0 + 48#64) + (((b.zeroExtend 64).truncate 32).signExtend 64 <<< 3) =
          (ab 0 + 48#64) + BitVec.ofNat 64 (8 * b.toNat) := by
        rw [bv8_shift_off b]
      have hbs_addr : (ab 0 + 16#64) + (((b.zeroExtend 64 >>> 6) &&& 3#64) <<< 3) =
          (ab 0 + 16#64) + BitVec.ofNat 64 (8 * idx.val) := by
        dsimp only [idx]; rw [bv8_byteset_off b]
      rw [shiftTableAt_focus (ab 0 + 48#64) tbl hb_lt256,
          bytesetPtsTo_focus (ab 0 + 16#64) bs idx]
      cases hslot : tbl[b.toNat]'hb_lt256 with
      | none =>
        simp only [shiftSlot]
        prog_enter; repeat prog_pure
        refine store_u64_uninit_at (a := ab 0 + 48#64 + BitVec.ofNat 64 (8 * b.toNat))
          (newV := BitVec.ofNat 64 (i + 1))
          (F := ptsToUninit (ab 0) 16 ∗
            (ptsToU64 (ab 0 + 16#64 + BitVec.ofNat 64 (8 * idx.val)) .full (bs idx) ∗
              bytesetHole (ab 0 + 16#64) bs idx) ∗
            shiftTableHole (ab 0 + 48#64) tbl b.toNat ∗
            ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
          (Entails.antisymm (by sep_perm) (by sep_perm))
          hshift_addr rfl ?_
        repeat prog_pure
        refine load_u64_at (a := ab 0 + 16#64 + BitVec.ofNat 64 (8 * idx.val))
          (dq := .full) (v := bs idx)
          (F := ptsToU64 (ab 0 + 48#64 + BitVec.ofNat 64 (8 * b.toNat)) .full (BitVec.ofNat 64 (i + 1)) ∗
            ptsToUninit (ab 0) 16 ∗
            bytesetHole (ab 0 + 16#64) bs idx ∗
            shiftTableHole (ab 0 + 48#64) tbl b.toNat ∗
            ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
          (Entails.antisymm (by sep_perm) (by sep_perm))
          hbs_addr ?_
        repeat prog_pure
        refine store_u64_at (a := ab 0 + 16#64 + BitVec.ofNat 64 (8 * idx.val))
          (oldV := bs idx) (newV := (1#64 <<< (b.toNat % 64)) ||| bs idx)
          (F := ptsToU64 (ab 0 + 48#64 + BitVec.ofNat 64 (8 * b.toNat)) .full (BitVec.ofNat 64 (i + 1)) ∗
            ptsToUninit (ab 0) 16 ∗
            bytesetHole (ab 0 + 16#64) bs idx ∗
            shiftTableHole (ab 0 + 48#64) tbl b.toNat ∗
            ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
          (Entails.antisymm (by sep_perm) (by sep_perm))
          hbs_addr rfl ?_
        repeat prog_pure
        prog_term
        have hor_comm : (1#64 <<< (b.toNat % 64)) ||| bs idx = bs idx ||| (1#64 <<< (b.toNat % 64)) :=
          BitVec.or_comm _ _
        rw [hor_comm]
        have hunf_s := shiftTableAt_unfocus (ab 0 + 48#64) tbl hb_lt256 (some (BitVec.ofNat 64 (i + 1)))
        have hunf_b := bytesetPtsTo_unfocus (ab 0 + 16#64) bs idx (bs idx ||| 1#64 <<< (b.toNat % 64))
        refine Entails.trans ?_ (ih (i + 1) _ _ (by omega) (by omega) (by omega) hstep0)
        rw [← hunf_s, ← hunf_b]
        simp only [shiftSlot]
        sep_perm
      | some oldV =>
        simp only [shiftSlot]
        prog_enter; repeat prog_pure
        refine store_u64_at (a := ab 0 + 48#64 + BitVec.ofNat 64 (8 * b.toNat))
          (oldV := oldV) (newV := BitVec.ofNat 64 (i + 1))
          (F := ptsToUninit (ab 0) 16 ∗
            (ptsToU64 (ab 0 + 16#64 + BitVec.ofNat 64 (8 * idx.val)) .full (bs idx) ∗
              bytesetHole (ab 0 + 16#64) bs idx) ∗
            shiftTableHole (ab 0 + 48#64) tbl b.toNat ∗
            ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
          (Entails.antisymm (by sep_perm) (by sep_perm))
          hshift_addr rfl ?_
        repeat prog_pure
        refine load_u64_at (a := ab 0 + 16#64 + BitVec.ofNat 64 (8 * idx.val))
          (dq := .full) (v := bs idx)
          (F := ptsToU64 (ab 0 + 48#64 + BitVec.ofNat 64 (8 * b.toNat)) .full (BitVec.ofNat 64 (i + 1)) ∗
            ptsToUninit (ab 0) 16 ∗
            bytesetHole (ab 0 + 16#64) bs idx ∗
            shiftTableHole (ab 0 + 48#64) tbl b.toNat ∗
            ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
          (Entails.antisymm (by sep_perm) (by sep_perm))
          hbs_addr ?_
        repeat prog_pure
        refine store_u64_at (a := ab 0 + 16#64 + BitVec.ofNat 64 (8 * idx.val))
          (oldV := bs idx) (newV := (1#64 <<< (b.toNat % 64)) ||| bs idx)
          (F := ptsToU64 (ab 0 + 48#64 + BitVec.ofNat 64 (8 * b.toNat)) .full (BitVec.ofNat 64 (i + 1)) ∗
            ptsToUninit (ab 0) 16 ∗
            bytesetHole (ab 0 + 16#64) bs idx ∗
            shiftTableHole (ab 0 + 48#64) tbl b.toNat ∗
            ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
          (Entails.antisymm (by sep_perm) (by sep_perm))
          hbs_addr rfl ?_
        repeat prog_pure
        prog_term
        have hor_comm : (1#64 <<< (b.toNat % 64)) ||| bs idx = bs idx ||| (1#64 <<< (b.toNat % 64)) :=
          BitVec.or_comm _ _
        rw [hor_comm]
        have hunf_s := shiftTableAt_unfocus (ab 0 + 48#64) tbl hb_lt256 (some (BitVec.ofNat 64 (i + 1)))
        have hunf_b := bytesetPtsTo_unfocus (ab 0 + 16#64) bs idx (bs idx ||| 1#64 <<< (b.toNat % 64))
        refine Entails.trans ?_ (ih (i + 1) _ _ (by omega) (by omega) (by omega) hstep0)
        rw [← hunf_s, ← hunf_b]
        simp only [shiftSlot]
        sep_perm
    · -- `i = hay.length < needle.length`: `hay[i] = 0`, return 0 via `blk 46`!
      have hi_eq_h : i = hay.length := by omega
      have hhb0 : (hay ++ 0#8 :: hayTail)[i]'(by simp; omega) = 0#8 := by
        subst hi_eq_h; simp
      simp only [hhb0]
      prog_steps_block
      prog_steps_block
      have hNone : strstrPtr hayPtr needle hay = 0#64 := by
        have hfn : findSubsliceIdx? needle hay = none := by
          rw [findSubsliceIdx?_eq_none_iff]
          intro j
          simp only [hasSubsliceAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left; omega
        simp [strstrPtr, hfn]
      refine Entails.trans ?_ (twoway_blk46_ret pl cfg onExit ab hayPtr needlePtr 0#64 dqHay dqNeedle
        hay hayTail needle needleTail hNone.symm)
      have hrec := twoway_reclaim_stack_uninit16 ab hab bs tbl hInv.htbl_len
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono
          (Entails.refl (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)))
          hrec) (by sep_perm))

/-- Helper: `BitVec.ofNat 64 s - 1#64 + BitVec.ofNat 64 k = BitVec.ofNat 64 (s + k - 1)` when `1 ≤ k`. -/
private theorem bv64_sub1_add (s k : Nat) (hk : 1 ≤ k) :
    (BitVec.ofNat 64 s - 1#64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (s + k - 1) := by
  bv_omega

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  bv_omega

private theorem bv64_ofNat_sub1 (a : Nat) (ha : 1 ≤ a) :
    BitVec.ofNat 64 (a - 1) = BitVec.ofNat 64 a - 1#64 := by
  bv_omega

private theorem bv64_ofNat_sub_sub1 (a b : Nat) (h : b ≤ a) :
    BitVec.ofNat 64 a - (BitVec.ofNat 64 b - 1#64) = BitVec.ofNat 64 (a + 1 - b) := by
  bv_omega

private theorem bv64_ule_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_beq_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn
    exact h htn

private theorem bv8_zext32_beq (a b : BitVec 8) :
    (a.zeroExtend 32 == b.zeroExtend 32) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    intro heq; apply h; bv_omega

private theorem bv8_zext32_ule (a b : BitVec 8) :
    (a.zeroExtend 32).ule (b.zeroExtend 32) = decide (a.toNat ≤ b.toNat) := by
  simp only [BitVec.ule]
  have h1 : (a.zeroExtend 32).toNat = a.toNat := by bv_omega
  have h2 : (b.zeroExtend 32).toNat = b.toNat := by bv_omega
  rw [h1, h2]

private theorem bv64_ule_iff (a b : BitVec 64) : a.ule b = decide (a.toNat ≤ b.toNat) := by
  simp [BitVec.ule]

private theorem wpBlk_congr (ctx : MidBlockCtx arm64V4Arch .erased) {P : SepProp}
    {bid : BlockId} {args1 args2 : List Val} (h : args1 = args2)
    (hwp : P ⊢ ctx.wpBlk bid args2) : P ⊢ ctx.wpBlk bid args1 :=
  h ▸ hwp

private theorem step_trunc_after_call {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {st : List L2.Fact} {f : VarId → VarId} {sym : SymId} {cc : CallConvId} {cargs : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.pure (.trunc .w64 .w32) [0] :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit
        (.pure (.trunc .w64 .w32)
          [L2.Fact.resolveAlias (L2.Fact.stepOp st (L2.opMapVars f (.call sym cc cargs))) 0] :: rest)
        env k := by
  have h0 : L2.Fact.resolveAlias (L2.Fact.stepOp st (L2.opMapVars f (.call sym cc cargs))) 0 = 0 := rfl
  rw [h0]; exact hCont

private theorem step_cmp_invert_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {pred pred' : CmpPred} {w : W} {args : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (hPred : L2.cmpPredInvert pred = pred')
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.pure (.cmp pred' w) args :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.pure (.cmp (L2.cmpPredInvert pred) w) args :: rest) env k := by
  rw [hPred]; exact hCont

local macro "clean_ops" : tactic =>
  `(tactic| conv =>
    arg 2; arg 7
    try simp only [L2.Fact.resolveAlias_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, Nat.reduceAdd])

local macro "clean_term" : tactic =>
  `(tactic| conv =>
    arg 2; arg 8
    try simp only [L2.Fact.resolveAlias_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Nat.reduceAdd])

local macro "clean_blk_args" : tactic =>
  `(tactic| conv =>
    arg 2; arg 11
    try simp only [envGetList, envGet, List.map_cons, List.map_nil,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some])

private theorem step_nil_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {env : List Val} {k : List Val → SepProp}
    (h : P ⊢ k env) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit [] env k :=
  ProofLib.V4.Tactics.wpOps_nil_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) h

private theorem step_br_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid tgt : BlockId} {argVs : List VarId} {env vals : List Val}
    (hVals : envGetList env argVs = vals)
    (hCont : P ⊢ wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit tgt vals) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.br tgt argVs) env := by
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) ?_
  rw [hVals]; exact hCont

private theorem step_condBr_true_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid tBlk fBlk : BlockId} {condVar : VarId} {tArgs fArgs : List VarId} {env vals : List Val}
    (hCond : (envGet env condVar).asBool = true)
    (hVals : envGetList env tArgs = vals)
    (hCont : P ⊢ wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit tBlk vals) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.condBr condVar tBlk tArgs fBlk fArgs) env := by
  refine ProofLib.V4.Tactics.wpTerm_condBr_true_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) hCond ?_
  rw [hVals]; exact hCont

private theorem step_condBr_false_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid tBlk fBlk : BlockId} {condVar : VarId} {tArgs fArgs : List VarId} {env vals : List Val}
    (hCond : (envGet env condVar).asBool = false)
    (hVals : envGetList env fArgs = vals)
    (hCont : P ⊢ wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit fBlk vals) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.condBr condVar tBlk tArgs fBlk fArgs) env := by
  refine ProofLib.V4.Tactics.wpTerm_condBr_false_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) hCond ?_
  rw [hVals]; exact hCont

private theorem step_ret_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid : BlockId} {retVs : List VarId} {env vals : List Val}
    (hVals : envGetList env retVs = vals)
    (hCont : P ⊢ post vals) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.ret retVs) env := by
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) ?_
  rw [hVals]; exact hCont

/-- Phase 2 (`blk 7`): maximal suffix under `<` order, exiting into `blk 18` (Phase 3 entry). -/
private theorem twoway_phase2_loop (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hnee_lt : needle.length + 2 < 2 ^ 64)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64)))
    (hCont18 : ∀ (s1 p1 : Nat),
      MaxSuffixPost (fun a b => a.toNat < b.toNat) needle s1 p1 →
      (ptsToUninit (ab 0) 16 ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        18 [.int .w64 1#64, .int .w64 (-1#64), .int .w64 (BitVec.ofNat 64 needle.length),
            .int .w64 needlePtr, .int .w64 hayPtr, .int .w64 (ab 0 + 16#64),
            .int .w64 0#64, .int .w64 (BitVec.ofNat 64 s1 - 1#64),
            .int .w64 (BitVec.ofNat 64 p1), .int .w64 1#64]) :
    ∀ (rem : Nat) (s j k p : Nat),
      rem = 2 * needle.length + 2 - (s + j + k) →
      MaxSuffixInv (fun a b => a.toNat < b.toNat) needle s j k p →
      (ptsToUninit (ab 0) 16 ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        7 [.int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 needle.length),
           .int .w64 needlePtr, .int .w64 hayPtr, .int .w64 (ab 0 + 16#64),
           .int .w64 (BitVec.ofNat 64 (j - 1)), .int .w64 (BitVec.ofNat 64 s - 1#64),
           .int .w64 (BitVec.ofNat 64 p)] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro s j k p hrem inv
    have hs_lt_j := inv.hs_lt_j
    have hj_le := inv.hj_le
    have hp_pos := inv.hp_pos
    have hk_pos := inv.hk_pos
    have hk_le_p := inv.hk_le_p
    have hjk_le := inv.hjk_le
    have hsp := maxSuffixInv_sp_le_j inv
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    by_cases hlt : j + k - 1 < needle.length
    · refine step_condBr_false_erased
        (by change (BitVec.ofNat 64 needle.length).ule (BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k) = false
            rw [bv64_add_ofNat, bv64_ule_ofNat _ _ (by omega) (by omega), decide_eq_false_iff_not]; omega)
        rfl ?_
      clean_blk_args
      prog_enter; clean_ops; prog_pure_n 1
      have haddr_ip : (needlePtr + (BitVec.ofNat 64 s - 1#64)) + BitVec.ofNat 64 k =
          needlePtr + BitVec.ofNat 64 (s + k - 1) := by
        rw [BitVec.add_assoc, bv64_sub1_add s k hk_pos]
      have haddr_jp : needlePtr + (BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k) =
          needlePtr + BitVec.ofNat 64 (j + k - 1) := by
        rw [bv64_add_ofNat]; congr 2; omega
      have hsk_lt : s + k - 1 < needle.length := by omega
      have hnsk : (needle ++ 0#8 :: needleTail)[s + k - 1]'(by simp; omega) = byteAt needle (s + k - 1) := by
        rw [List.getElem_append_left hsk_lt, byteAt_eq_getElem hsk_lt]
      have hnjk : (needle ++ 0#8 :: needleTail)[j + k - 1]'(by simp; omega) = byteAt needle (j + k - 1) := by
        rw [List.getElem_append_left hlt, byteAt_eq_getElem hlt]
      refine load_u8_at (base := needlePtr) (dq := dqNeedle)
        (bs := needle ++ 0#8 :: needleTail) (off := s + k - 1)
        (F := ptsToUninit (ab 0) 16 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
          shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by exact haddr_ip) (by simp; omega) ?_
      conv => arg 2; arg 8; rw [hnsk]
      prog_pure_n 1
      refine load_u8_at (base := needlePtr) (dq := dqNeedle)
        (bs := needle ++ 0#8 :: needleTail) (off := j + k - 1)
        (F := ptsToUninit (ab 0) 16 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
          shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by exact haddr_jp) (by simp; omega) ?_
      conv => arg 2; arg 8; rw [hnjk]
      try prog_pure_n 64
      refine step_nil_erased ?_; clean_term
      by_cases heq : byteAt needle (s + k - 1) = byteAt needle (j + k - 1)
      · refine step_condBr_true_erased
          (by change ((byteAt needle (s + k - 1)).zeroExtend 32 == (byteAt needle (j + k - 1)).zeroExtend 32) = true
              rw [heq]; simp)
          rfl ?_
        clean_blk_args
        prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
        by_cases hkp : k = p
        · refine step_condBr_true_erased
            (by change (BitVec.ofNat 64 k == BitVec.ofNat 64 p) = true; rw [hkp]; simp)
            rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          have hinv' := maxSuffixInv_eq_full inv hlt hkp heq
          have hj' : BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k = BitVec.ofNat 64 (j + p - 1) := by
            rw [bv64_add_ofNat]; congr 1; omega
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            ?_ (ih (2 * needle.length + 2 - (s + (j + p) + 1)) (by omega) s (j + p) 1 p rfl hinv')
          simp [hj']
        · refine step_condBr_false_erased
            (by change (BitVec.ofNat 64 k == BitVec.ofNat 64 p) = false
                rw [bv64_beq_ofNat _ _ (by omega) (by omega), decide_eq_false hkp])
            rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          have hinv' := maxSuffixInv_eq_inc inv hlt (by omega) heq
          have hk' : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
            change BitVec.ofNat 64 k + BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1)
            rw [bv64_add_ofNat]
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            ?_ (ih (2 * needle.length + 2 - (s + j + (k + 1))) (by omega) s j (k + 1) p rfl hinv')
          simp [hk']
      · refine step_condBr_false_erased
          (by change ((byteAt needle (s + k - 1)).zeroExtend 32 == (byteAt needle (j + k - 1)).zeroExtend 32) = false
              rw [bv8_zext32_beq, beq_eq_false_iff_ne]; exact heq)
          rfl ?_
        clean_blk_args
        prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
        by_cases hgt : (byteAt needle (j + k - 1)).toNat < (byteAt needle (s + k - 1)).toNat
        · refine step_condBr_true_erased
            (by change (((byteAt needle (j + k - 1)).zeroExtend 32).ule ((byteAt needle (s + k - 1)).zeroExtend 32) &&
                  !((byteAt needle (s + k - 1)).zeroExtend 32 == (byteAt needle (j + k - 1)).zeroExtend 32)) = true
                rw [bv8_zext32_ule, bv8_zext32_beq, beq_eq_false_iff_ne.mpr heq,
                  decide_eq_true (by omega)]; rfl)
            rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          have hinv' := maxSuffixInv_grow_period strictOrder8_lt inv hlt hgt
          have hj' : BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k = BitVec.ofNat 64 (j + k - 1) := by
            rw [bv64_add_ofNat]; congr 1; omega
          have hp' : BitVec.ofNat 64 (j + k - 1) - (BitVec.ofNat 64 s - 1#64) =
              BitVec.ofNat 64 (j + k - s) := by
            rw [bv64_ofNat_sub_sub1 _ _ (by omega)]; congr 1; omega
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            ?_ (ih (2 * needle.length + 2 - (s + (j + k) + 1)) (by omega) s (j + k) 1 (j + k - s) rfl hinv')
          simp only [hj', hp']
        · have hlt_ab : (byteAt needle (s + k - 1)).toNat < (byteAt needle (j + k - 1)).toNat := by
            have hne_nat : (byteAt needle (s + k - 1)).toNat ≠ (byteAt needle (j + k - 1)).toNat := by
              intro h; exact heq (BitVec.eq_of_toNat_eq h)
            omega
          refine step_condBr_false_erased
            (by change (((byteAt needle (j + k - 1)).zeroExtend 32).ule ((byteAt needle (s + k - 1)).zeroExtend 32) &&
                  !((byteAt needle (s + k - 1)).zeroExtend 32 == (byteAt needle (j + k - 1)).zeroExtend 32)) = false
                rw [bv8_zext32_ule, decide_eq_false (by omega)]; rfl)
            rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          have hinv' := maxSuffixInv_advance_s strictOrder8_lt inv hlt hlt_ab
          have hs' : BitVec.ofNat 64 (j - 1) = BitVec.ofNat 64 j - 1#64 := bv64_ofNat_sub1 j (by omega)
          have hj' : BitVec.ofNat 64 (j - 1) + 1#64 = BitVec.ofNat 64 j := by
            change BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 1 = BitVec.ofNat 64 j
            rw [bv64_add_ofNat]; congr 1; omega
          have hor1 : evalBinOp BinOp.or W.w64 0#64 1#64 = 1#64 := rfl
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            ?_ (ih (2 * needle.length + 2 - (j + (j + 1) + 1)) (by omega) j (j + 1) 1 1 rfl hinv')
          rw [hj', hs', hor1]; simp only [Nat.add_sub_cancel]
    · refine step_condBr_true_erased
        (by change (BitVec.ofNat 64 needle.length).ule (BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k) = true
            rw [bv64_add_ofNat, bv64_ule_ofNat _ _ (by omega) (by omega), decide_eq_true_eq]; omega)
        rfl ?_
      clean_blk_args
      prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_
      clean_blk_args
      exact hCont18 s p (maxSuffixPost_of_inv strictOrder8_lt inv (by omega))

/-- Phase 3 (`blk 18`): maximal suffix under `>` order, exiting into `blk 22`. -/
private theorem twoway_phase3_loop (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hnee_lt : needle.length + 2 < 2 ^ 64)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64)))
    (s1 p1 : Nat)
    (hCont22 : ∀ (s2 p2 : Nat),
      MaxSuffixPost (fun a b => b.toNat < a.toNat) needle s2 p2 →
      (ptsToUninit (ab 0) 16 ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        22 [.int .w64 (BitVec.ofNat 64 s2 - 1#64), .int .w64 (BitVec.ofNat 64 needle.length),
            .int .w64 needlePtr, .int .w64 hayPtr, .int .w64 (ab 0 + 16#64),
            .int .w64 (BitVec.ofNat 64 s1 - 1#64), .int .w64 (BitVec.ofNat 64 p1),
            .int .w64 (BitVec.ofNat 64 p2)]) :
    ∀ (rem : Nat) (s j k p : Nat),
      rem = 2 * needle.length + 2 - (s + j + k) →
      MaxSuffixInv (fun a b => b.toNat < a.toNat) needle s j k p →
      (ptsToUninit (ab 0) 16 ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        18 [.int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 s - 1#64),
            .int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr, .int .w64 hayPtr,
            .int .w64 (ab 0 + 16#64), .int .w64 (BitVec.ofNat 64 (j - 1)),
            .int .w64 (BitVec.ofNat 64 s1 - 1#64), .int .w64 (BitVec.ofNat 64 p1),
            .int .w64 (BitVec.ofNat 64 p)] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro s j k p hrem inv
    have hs_lt_j := inv.hs_lt_j
    have hj_le := inv.hj_le
    have hp_pos := inv.hp_pos
    have hk_pos := inv.hk_pos
    have hk_le_p := inv.hk_le_p
    have hjk_le := inv.hjk_le
    have hsp := maxSuffixInv_sp_le_j inv
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    by_cases hlt : j + k - 1 < needle.length
    · refine step_condBr_false_erased
        (by change (BitVec.ofNat 64 needle.length).ule (BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k) = false
            rw [bv64_add_ofNat, bv64_ule_ofNat _ _ (by omega) (by omega), decide_eq_false_iff_not]; omega)
        rfl ?_
      clean_blk_args
      prog_enter; clean_ops; prog_pure_n 1
      have haddr_ip : (needlePtr + BitVec.ofNat 64 k) + (BitVec.ofNat 64 s - 1#64) =
          needlePtr + BitVec.ofNat 64 (s + k - 1) := by
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k), bv64_sub1_add s k hk_pos]
      have haddr_jp : needlePtr + (BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k) =
          needlePtr + BitVec.ofNat 64 (j + k - 1) := by
        rw [bv64_add_ofNat]; congr 2; omega
      have hsk_lt : s + k - 1 < needle.length := by omega
      have hnsk : (needle ++ 0#8 :: needleTail)[s + k - 1]'(by simp; omega) = byteAt needle (s + k - 1) := by
        rw [List.getElem_append_left hsk_lt, byteAt_eq_getElem hsk_lt]
      have hnjk : (needle ++ 0#8 :: needleTail)[j + k - 1]'(by simp; omega) = byteAt needle (j + k - 1) := by
        rw [List.getElem_append_left hlt, byteAt_eq_getElem hlt]
      refine load_u8_at (base := needlePtr) (dq := dqNeedle)
        (bs := needle ++ 0#8 :: needleTail) (off := s + k - 1)
        (F := ptsToUninit (ab 0) 16 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
          shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by exact haddr_ip) (by simp; omega) ?_
      conv => arg 2; arg 8; rw [hnsk]
      prog_pure_n 1
      refine load_u8_at (base := needlePtr) (dq := dqNeedle)
        (bs := needle ++ 0#8 :: needleTail) (off := j + k - 1)
        (F := ptsToUninit (ab 0) 16 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
          shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by exact haddr_jp) (by simp; omega) ?_
      conv => arg 2; arg 8; rw [hnjk]
      try prog_pure_n 64
      refine step_nil_erased ?_; clean_term
      by_cases heq : byteAt needle (s + k - 1) = byteAt needle (j + k - 1)
      · refine step_condBr_true_erased
          (by change ((byteAt needle (s + k - 1)).zeroExtend 32 == (byteAt needle (j + k - 1)).zeroExtend 32) = true
              rw [heq]; simp)
          rfl ?_
        clean_blk_args
        prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
        by_cases hkp : k = p
        · refine step_condBr_true_erased
            (by change (BitVec.ofNat 64 k == BitVec.ofNat 64 p) = true; rw [hkp]; simp)
            rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          have hinv' := maxSuffixInv_eq_full inv hlt hkp heq
          have hj' : BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k = BitVec.ofNat 64 (j + p - 1) := by
            rw [bv64_add_ofNat]; congr 1; omega
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            ?_ (ih (2 * needle.length + 2 - (s + (j + p) + 1)) (by omega) s (j + p) 1 p rfl hinv')
          simp [hj']
        · refine step_condBr_false_erased
            (by change (BitVec.ofNat 64 k == BitVec.ofNat 64 p) = false
                rw [bv64_beq_ofNat _ _ (by omega) (by omega), decide_eq_false hkp])
            rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          have hinv' := maxSuffixInv_eq_inc inv hlt (by omega) heq
          have hk' : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
            change BitVec.ofNat 64 k + BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1)
            rw [bv64_add_ofNat]
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            ?_ (ih (2 * needle.length + 2 - (s + j + (k + 1))) (by omega) s j (k + 1) p rfl hinv')
          simp [hk']
      · refine step_condBr_false_erased
          (by change ((byteAt needle (s + k - 1)).zeroExtend 32 == (byteAt needle (j + k - 1)).zeroExtend 32) = false
              rw [bv8_zext32_beq, beq_eq_false_iff_ne]; exact heq)
          rfl ?_
        clean_blk_args
        prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
        by_cases hgt : (byteAt needle (j + k - 1)).toNat < (byteAt needle (s + k - 1)).toNat
        · refine step_condBr_true_erased
            (by change ((byteAt needle (j + k - 1)).zeroExtend 32).ule ((byteAt needle (s + k - 1)).zeroExtend 32) = true
                rw [bv8_zext32_ule, decide_eq_true (by omega)])
            rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          have hinv' := maxSuffixInv_advance_s strictOrder8_gt inv hlt hgt
          have hs' : BitVec.ofNat 64 (j - 1) = BitVec.ofNat 64 j - 1#64 := bv64_ofNat_sub1 j (by omega)
          have hj' : BitVec.ofNat 64 (j - 1) + 1#64 = BitVec.ofNat 64 j := by
            change BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 1 = BitVec.ofNat 64 j
            rw [bv64_add_ofNat]; congr 1; omega
          have hor1 : evalBinOp BinOp.or W.w64 0#64 1#64 = 1#64 := rfl
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            ?_ (ih (2 * needle.length + 2 - (j + (j + 1) + 1)) (by omega) j (j + 1) 1 1 rfl hinv')
          rw [hj', hs', hor1]; simp only [Nat.add_sub_cancel]
        · have hlt_ab : (byteAt needle (s + k - 1)).toNat < (byteAt needle (j + k - 1)).toNat := by
            have hne_nat : (byteAt needle (s + k - 1)).toNat ≠ (byteAt needle (j + k - 1)).toNat := by
              intro h; exact heq (BitVec.eq_of_toNat_eq h)
            omega
          refine step_condBr_false_erased
            (by change ((byteAt needle (j + k - 1)).zeroExtend 32).ule ((byteAt needle (s + k - 1)).zeroExtend 32) = false
                rw [bv8_zext32_ule, decide_eq_false (by omega)])
            rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_
          clean_blk_args
          have hinv' := maxSuffixInv_grow_period strictOrder8_gt inv hlt hlt_ab
          have hj' : BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k = BitVec.ofNat 64 (j + k - 1) := by
            rw [bv64_add_ofNat]; congr 1; omega
          have hp' : BitVec.ofNat 64 (j + k - 1) - (BitVec.ofNat 64 s - 1#64) =
              BitVec.ofNat 64 (j + k - s) := by
            rw [bv64_ofNat_sub_sub1 _ _ (by omega)]; congr 1; omega
          have hor1 : evalBinOp BinOp.or W.w64 0#64 1#64 = 1#64 := rfl
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            ?_ (ih (2 * needle.length + 2 - (s + (j + k) + 1)) (by omega) s (j + k) 1 (j + k - s) rfl hinv')
          simp only [hj', hp', hor1]
    · refine step_condBr_true_erased
        (by change (BitVec.ofNat 64 needle.length).ule (BitVec.ofNat 64 (j - 1) + BitVec.ofNat 64 k) = true
            rw [bv64_add_ofNat, bv64_ule_ofNat _ _ (by omega) (by omega), decide_eq_true_eq]; omega)
        rfl ?_
      clean_blk_args
      exact hCont22 s p (maxSuffixPost_of_inv strictOrder8_gt inv (by omega))

private theorem call_ext_erased {P F : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env argVals : List Val} {k : List Val → SepProp}
    {spec : V4CallSpec SepProp}
    (hNone : prog.fns sym = none)
    (hExt : arm64V4Arch.hasCall ext sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (hPre : P ⊢ spec.pre argVals ∗ F)
    (hCont : ∀ rets : List Val,
      (spec.post argVals rets ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_midCall (A := arm64V4Arch) ?_
  rw [hArgs]
  exact wpProgCall_ext (A := arm64V4Arch) hNone hExt hPre hCont

private theorem twoway_has_memcmp (pl : LinkPlacement)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    arm64V4Arch.hasCall (twowayExt pl) 1 1 (memcmpV4Spec p1 p2 dq1 dq2 bs1 bs2) := by
  change (twowayExt pl).calls 1 1 (memcmpV4Spec p1 p2 dq1 dq2 bs1 bs2)
  simp only [twowayExt, Arm64EnvCtx.withCallFam]
  right; left
  exact ⟨trivial, trivial, (p1, p2, dq1, dq2, bs1, bs2), rfl⟩

private theorem twoway_has_memchr (pl : LinkPlacement)
    (ptr c : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    arm64V4Arch.hasCall (twowayExt pl) 2 1 (memchrV4Spec ptr c dq bs) := by
  change (twowayExt pl).calls 2 1 (memchrV4Spec ptr c dq bs)
  simp only [twowayExt, Arm64EnvCtx.withCallFam]
  left
  exact ⟨trivial, trivial, (ptr, c, dq, bs), rfl⟩

private theorem take_eq_drop_take_iff {n : List (BitVec 8)} {s p : Nat} (hsp : s + p ≤ n.length) :
    n.take s = (n.drop p).take s ↔ ∀ j, j < s → byteAt n j = byteAt n (p + j) := by
  constructor
  · intro heq j hj
    have h1 : j < (n.take s).length := by simp; omega
    have h2 : j < ((n.drop p).take s).length := by simp; omega
    have hget : (n.take s)[j]'h1 = ((n.drop p).take s)[j]'h2 := by simp [heq]
    simp only [List.getElem_take, List.getElem_drop] at hget
    rw [byteAt_eq_getElem (by omega), byteAt_eq_getElem (by omega)]
    exact hget
  · intro hall
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      have hj : j < s := by simp at h1; omega
      simp only [List.getElem_take, List.getElem_drop]
      have h := hall j hj
      rw [byteAt_eq_getElem (by omega), byteAt_eq_getElem (by omega)] at h
      exact h

private theorem ptsTo_focus_subslice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (hbnd : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  have h1 := AtomSep.ptsTo_split_at (addr := base) (dq := dq) (bs := bs) (n := off) (by omega) h64
  have hdrop_len : (bs.drop off).length = bs.length - off := List.length_drop
  have h2 := AtomSep.ptsTo_split_at (addr := base + BitVec.ofNat 64 off) (dq := dq)
    (bs := bs.drop off) (n := len) (by omega) (by omega)
  have haddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, bv64_add_ofNat]
  rw [haddr, List.drop_drop] at h2
  have hcomm : off + len = len + off := Nat.add_comm off len
  rw [h1, h2, hcomm]

private theorem sepExists_sepConj_elim_left {α : Sort _} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]
  exact AtomSep.sepExists_elim h

private theorem bv64_sub_ofNat (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have h1 : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Critical factorization bridge (`blk 22` -> `memcmp` -> `blk 23`/`24` -> `blk 30`). -/
private theorem twoway_crit_bridge (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hnee64 : needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64)
    (hnee_lt : needle.length + 2 < 2 ^ 64)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64)))
    (s1 p1 s2 p2 : Nat)
    (hPost1 : MaxSuffixPost (fun a b => a.toNat < b.toNat) needle s1 p1)
    (hPost2 : MaxSuffixPost (fun a b => b.toNat < a.toNat) needle s2 p2)
    (hCont30 : ∀ (s pBase pStep mem0 : Nat),
      s = max s1 s2 →
      ((s = s1 ∧ pBase = p1) ∨ (s = s2 ∧ pBase = p2)) →
      ((mem0 = needle.length - pBase ∧ pStep = pBase ∧ s < pBase ∧ IsGlobalPeriod needle pBase) ∨
       (mem0 = 0 ∧ pStep = max (needle.length - s) (s - 1) + 1 ∧
         ¬ ∀ j, j < s → byteAt needle j = byteAt needle (pBase + j))) →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        30 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr, .int .w64 hayPtr,
            .int .w64 (ab 0 + 16#64), .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 hayPtr, .int .w64 (BitVec.ofNat 64 s),
            .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 0#64]) :
    (ptsToUninit (ab 0) 16 ∗
      bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
    (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
      22 [.int .w64 (BitVec.ofNat 64 s2 - 1#64), .int .w64 (BitVec.ofNat 64 needle.length),
          .int .w64 needlePtr, .int .w64 hayPtr, .int .w64 (ab 0 + 16#64),
          .int .w64 (BitVec.ofNat 64 s1 - 1#64), .int .w64 (BitVec.ofNat 64 p1),
          .int .w64 (BitVec.ofNat 64 p2)] := by
  have hs1_lt := hPost1.hs_lt
  have hp1_pos := hPost1.hp_pos
  have hsp1 := hPost1.hsp_le
  have hs2_lt := hPost2.hs_lt
  have hp2_pos := hPost2.hp_pos
  have hsp2 := hPost2.hsp_le
  let s : Nat := if s2 ≤ s1 then s1 else s2
  let p : Nat := if s2 ≤ s1 then p1 else p2
  have hs_eq_max : s = max s1 s2 := by dsimp only [s]; by_cases h : s2 ≤ s1 <;> simp [h] <;> omega
  have hwin : (s = s1 ∧ p = p1) ∨ (s = s2 ∧ p = p2) := by
    dsimp only [s, p]; by_cases h : s2 ≤ s1 <;> simp [h]
  have hs_lt : s < needle.length := by dsimp only [s]; split <;> omega
  have hp_pos : 1 ≤ p := by dsimp only [p]; split <;> omega
  have hsp : s + p ≤ needle.length := by dsimp only [s, p]; split <;> omega
  have hper_right : ∀ t, s ≤ t → t + p < needle.length → byteAt needle t = byteAt needle (t + p) := by
    rcases hwin with ⟨hs_eq, hp_eq⟩ | ⟨hs_eq, hp_eq⟩
    · rw [hs_eq, hp_eq]; exact hPost1.hper
    · rw [hs_eq, hp_eq]; exact hPost2.hper
  prog_enter; clean_ops
  prog_pure_n 12
  refine step_cmp_invert_erased rfl ?_; prog_pure_n 2
  refine step_cmp_invert_erased rfl ?_; prog_pure_n 2
  refine step_cmp_invert_erased rfl ?_; prog_pure_n 2
  refine step_cmp_invert_erased rfl ?_; prog_pure_n 3
  refine step_cmp_invert_erased rfl ?_; prog_pure_n 2
  refine step_cmp_invert_erased rfl ?_; prog_pure_n 6
  have hs1_add1 : BitVec.ofNat 64 s1 - 1#64 + 1#64 = BitVec.ofNat 64 s1 := BitVec.sub_add_cancel _ _
  have hs2_add1 : BitVec.ofNat 64 s2 - 1#64 + 1#64 = BitVec.ofNat 64 s2 := BitVec.sub_add_cancel _ _
  have hule_s : (BitVec.ofNat 64 s2).ule (BitVec.ofNat 64 s1) = decide (s2 ≤ s1) :=
    bv64_ule_ofNat s2 s1 (by omega) (by omega)
  have hsel_s : (if (BitVec.ofNat 64 s2).ule (BitVec.ofNat 64 s1) = true
      then BitVec.ofNat 64 s1 else BitVec.ofNat 64 s2) = BitVec.ofNat 64 s := by
    rw [hule_s]; dsimp only [s]; by_cases h : s2 ≤ s1 <;> simp [h]
  have hsel_p : (if (BitVec.ofNat 64 s2).ule (BitVec.ofNat 64 s1) = true
      then BitVec.ofNat 64 p1 else BitVec.ofNat 64 p2) = BitVec.ofNat 64 p := by
    rw [hule_s]; dsimp only [p]; by_cases h : s2 ≤ s1 <;> simp [h]
  have hsel_ms : (if (BitVec.ofNat 64 s2).ule (BitVec.ofNat 64 s1) = true
      then BitVec.ofNat 64 s1 - 1#64 else BitVec.ofNat 64 s2 - 1#64) = BitVec.ofNat 64 s - 1#64 := by
    rw [hule_s]; dsimp only [s]; by_cases h : s2 ≤ s1 <;> simp [h]
  have hcmp_ugt : evalCmpPred (L2.cmpPredInvert CmpPred.ugt) W.w64 (BitVec.ofNat 64 s2) (BitVec.ofNat 64 s1) =
      (BitVec.ofNat 64 s2).ule (BitVec.ofNat 64 s1) := rfl
  have hlp_sub : BitVec.ofNat 64 needle.length - BitVec.ofNat 64 p = BitVec.ofNat 64 (needle.length - p) :=
    bv64_sub_ofNat needle.length p (by omega) (by omega)
  have hun16 : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) :=
    ptsToUninit_split (ab 0) 8 8 (by decide)
  refine Entails.trans (by rw [hun16]; exact Entails.refl _) ?_
  refine store_u64_uninit_at (a := ab 0) (newV := BitVec.ofNat 64 s - 1#64)
    (F := ptsToUninit (ab 0 + 8#64) 8 ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
    (Entails.antisymm (by sep_perm) (by sep_perm))
    rfl
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        simp only [hcmp_ugt, hsel_ms]) ?_
  prog_pure_n 2
  refine store_u64_uninit_at (a := ab 0 + 8#64) (newV := BitVec.ofNat 64 (needle.length - p))
    (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗ bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
    (Entails.antisymm (by sep_perm) (by sep_perm))
    rfl
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        simp only [hcmp_ugt, hsel_p, hlp_sub]) ?_
  let allN := needle ++ 0#8 :: needleTail
  have hallN_len : allN.length = needle.length + 1 + needleTail.length := by simp [allN]; omega
  have hallN_64 : allN.length ≤ 2 ^ 64 := by omega
  let hq := dfracHalf dqNeedle
  have htake1 : allN.take s = needle.take s := by
    dsimp only [allN]
    exact List.take_append_of_le_length (by omega)
  have htake2 : (allN.drop p).take s = (needle.drop p).take s := by
    dsimp only [allN]
    rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
  have hhalf := ptsTo_halve_dfrac needlePtr dqNeedle allN
  have hsp1_eq := AtomSep.ptsTo_split_at (addr := needlePtr) (dq := hq) (bs := allN) (n := s) (by omega) hallN_64
  have hsp2_eq := ptsTo_focus_subslice needlePtr hq allN p s (by omega) hallN_64
  have hnp_addr : (needlePtr + BitVec.ofNat 64 p).toNat + ((needle.drop p).take s).length ≤ 2 ^ 64 := by
    have h1 : (needlePtr + BitVec.ofNat 64 p).toNat = needlePtr.toNat + p := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    rw [h1]; simp; omega
  refine call_ext_erased (sym := 1) (cc := 1)
    (spec := memcmpV4Spec needlePtr (needlePtr + BitVec.ofNat 64 p) hq hq
      (needle.take s) ((needle.drop p).take s))
    (argVals := [.int .w64 needlePtr, .int .w64 (needlePtr + BitVec.ofNat 64 p), .int .w64 (BitVec.ofNat 64 s)])
    (F := ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 (needle.length - p)) ∗
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
      bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo (needlePtr + BitVec.ofNat 64 s) hq (allN.drop s) ∗
      ptsTo needlePtr hq (allN.take p) ∗
      ptsTo (needlePtr + BitVec.ofNat 64 (p + s)) hq (allN.drop (p + s)))
    rfl (twoway_has_memcmp pl _ _ _ _ _ _)
    (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        simp only [hcmp_ugt, hsel_s, hsel_p]) ?_ ?_
  · have hpre_pure :
        ([Val.int W.w64 needlePtr, Val.int W.w64 (needlePtr + BitVec.ofNat 64 p), Val.int W.w64 (BitVec.ofNat 64 s)] =
          [.int .w64 needlePtr, .int .w64 (needlePtr + BitVec.ofNat 64 p),
            .int .w64 (BitVec.ofNat 64 (needle.take s).length)] ∧
          (needle.take s).length = ((needle.drop p).take s).length ∧
          needlePtr.toNat + (needle.take s).length ≤ 2 ^ 64 ∧
          (needlePtr + BitVec.ofNat 64 p).toNat + ((needle.drop p).take s).length ≤ 2 ^ 64 ∧
          (needle.take s).length < 2 ^ 64) := by
      refine ⟨?_, ?_, ?_, hnp_addr, ?_⟩
      · simp [Nat.min_eq_left (by omega : s ≤ needle.length)]
      · simp; omega
      · simp; omega
      · simp; omega
    unfold memcmpV4Spec
    dsimp only
    refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left hpre_pure (Entails.refl _)) (Entails.refl _))
    have hsplit_all : ptsTo needlePtr dqNeedle allN ⊢
        ((ptsTo needlePtr hq (needle.take s) ∗ ptsTo (needlePtr + BitVec.ofNat 64 p) hq ((needle.drop p).take s)) ∗
          (ptsTo (needlePtr + BitVec.ofNat 64 s) hq (allN.drop s) ∗
           ptsTo needlePtr hq (allN.take p) ∗
           ptsTo (needlePtr + BitVec.ofNat 64 (p + s)) hq (allN.drop (p + s)))) := by
      rw [hhalf]
      refine Entails.trans
        (sepConj_mono (by rw [hsp1_eq, htake1]; exact Entails.refl _)
          (by rw [hsp2_eq, htake2]; exact Entails.refl _))
        (by sep_perm)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hsplit_all (Entails.refl _)) (by sep_perm))
  · intro rets
    conv => arg 1; unfold memcmpV4Spec; dsimp only
    refine sepExists_sepConj_elim_left fun r0 => ?_
    conv => arg 1; rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hrets, hr0⟩ => ?_
    subst hrets
    have hrejoin : ((ptsTo needlePtr hq (needle.take s) ∗ ptsTo (needlePtr + BitVec.ofNat 64 p) hq ((needle.drop p).take s)) ∗
        (ptsTo (needlePtr + BitVec.ofNat 64 s) hq (allN.drop s) ∗
         ptsTo needlePtr hq (allN.take p) ∗
         ptsTo (needlePtr + BitVec.ofNat 64 (p + s)) hq (allN.drop (p + s)))) ⊢
        ptsTo needlePtr dqNeedle allN := by
      have h1 : (ptsTo needlePtr hq (needle.take s) ∗ ptsTo (needlePtr + BitVec.ofNat 64 s) hq (allN.drop s)) ⊢
          ptsTo needlePtr hq allN := by rw [hsp1_eq, htake1]; exact Entails.refl _
      have h2 : (ptsTo needlePtr hq (allN.take p) ∗ ptsTo (needlePtr + BitVec.ofNat 64 p) hq ((needle.drop p).take s) ∗
          ptsTo (needlePtr + BitVec.ofNat 64 (p + s)) hq (allN.drop (p + s))) ⊢
          ptsTo needlePtr hq allN := by rw [hsp2_eq, htake2]; exact Entails.refl _
      rw [hhalf]
      exact Entails.trans (by sep_perm) (sepConj_mono h1 h2)
    refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono hrejoin (Entails.refl _))) ?_
    conv => arg 2; arg 8; dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine step_trunc_after_call ?_
    prog_pure_n 3
    refine step_nil_erased ?_; clean_term
    by_cases hper_eq : VerifiedLibraries.Musl.Pure.pureMemcmpVal (needle.take s) ((needle.drop p).take s) = 0#32
    · have hcond : (r0.truncate 32 == 0#32) = true := by rw [hr0, hper_eq]; simp
      refine step_condBr_true_erased (by exact hcond) rfl ?_
      clean_blk_args
      prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_
      clean_blk_args
      have hpref : ∀ j, j < s → byteAt needle j = byteAt needle (p + j) :=
        (take_eq_drop_take_iff hsp).mp
          ((VerifiedLibraries.Musl.Pure.pureMemcmpVal_eq_zero_iff (by simp; omega)).mp hper_eq)
      have hglob : IsGlobalPeriod needle p := by
        intro t ht
        by_cases hts : t < s
        · have h := hpref t hts
          have hidx : p + t = t + p := by omega
          rw [hidx] at h; exact h
        · exact hper_right t (by omega) ht
      have ⟨hs_lt_p, _⟩ := crit_globalPeriod_le_right_implies_p_global hPost1 hPost2 hs_eq_max hwin hp_pos (by omega) hglob
      refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
        (by simp only [hcmp_ugt, hsel_s, hsel_p]; rfl) ?_
      refine Entails.trans (by sep_perm)
        (hCont30 s p p (needle.length - p) hs_eq_max hwin (Or.inl ⟨rfl, rfl, hs_lt_p, hglob⟩))
    · have hcond : (r0.truncate 32 == 0#32) = false := by
        rw [hr0, beq_eq_false_iff_ne]; exact hper_eq
      refine step_condBr_false_erased (by exact hcond) rfl ?_
      clean_blk_args
      prog_enter; clean_ops
      prog_pure_n 4
      refine store_u64_at (a := ab 0 + 8#64) (oldV := BitVec.ofNat 64 (needle.length - p)) (newV := 0#64)
        (F := ptsTo needlePtr dqNeedle allN ∗ ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
          bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
          ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
        (Entails.antisymm (by sep_perm) (by sep_perm)) rfl rfl ?_
      prog_pure_n 5
      refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      have hNotPer : ¬ ∀ j, j < s → byteAt needle j = byteAt needle (p + j) := by
        intro h
        exact hper_eq ((VerifiedLibraries.Musl.Pure.pureMemcmpVal_eq_zero_iff (by simp; omega)).mpr
          ((take_eq_drop_take_iff hsp).mpr h))
      have hs_pos : 1 ≤ s :=
        Nat.pos_of_ne_zero fun h0 => hNotPer (fun j hj => by omega)
      have hms_eq : BitVec.ofNat 64 s - 1#64 = BitVec.ofNat 64 (s - 1) :=
        bv64_sub_ofNat s 1 hs_pos (by omega)
      have hls_eq : BitVec.ofNat 64 needle.length - 1#64 - BitVec.ofNat 64 (s - 1) =
          BitVec.ofNat 64 (needle.length - s) := by
        rw [bv64_sub_ofNat needle.length 1 (by omega) (by omega),
            bv64_sub_ofNat (needle.length - 1) (s - 1) (by omega) (by omega)]
        congr 1; omega
      have huge_max : (if (BitVec.ofNat 64 (s - 1)).ule (BitVec.ofNat 64 (needle.length - s)) = true
            then BitVec.ofNat 64 (needle.length - s) else BitVec.ofNat 64 (s - 1)) + 1#64 =
          BitVec.ofNat 64 (max (needle.length - s) (s - 1) + 1) := by
        rw [bv64_ule_ofNat (s - 1) (needle.length - s) (by omega) (by omega)]
        by_cases hle : s - 1 ≤ needle.length - s
        · simp only [hle, decide_true, ↓reduceIte]
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
          congr 1; omega
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
          congr 1; omega
      refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
        (by simp only [hcmp_ugt, hsel_s, hsel_ms, hms_eq, hls_eq, huge_max]; rfl) ?_
      refine Entails.trans (by sep_perm)
        (hCont30 s p (max (needle.length - s) (s - 1) + 1) 0 hs_eq_max hwin (Or.inr ⟨rfl, rfl, hNotPer⟩))

private theorem bytesFindIdx_go_none_of_not_mem (i : Nat) (bs : List (BitVec 8)) (c : BitVec 8)
    (h : c ∉ bs) : bytesFindIdx.go c i bs = none := by
  induction bs generalizing i with
  | nil => rfl
  | cons b rest ih =>
    have hne : b ≠ c := fun heq => h (heq ▸ List.mem_cons_self)
    have hmem : c ∉ rest := fun hm => h (List.mem_cons_of_mem b hm)
    simp only [bytesFindIdx.go, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (i + 1) hmem

private theorem bytesFindIdx_go_append_zero (i : Nat) (pre suf : List (BitVec 8))
    (h0 : 0#8 ∉ pre) :
    bytesFindIdx.go 0#8 i (pre ++ 0#8 :: suf) = some (i + pre.length) := by
  induction pre generalizing i with
  | nil => simp [bytesFindIdx.go]
  | cons b rest ih =>
    have hne : b ≠ 0#8 := fun heq => h0 (heq ▸ List.mem_cons_self)
    have hmem : 0#8 ∉ rest := fun hm => h0 (List.mem_cons_of_mem b hm)
    simp only [List.cons_append, bytesFindIdx.go, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [ih (i + 1) hmem]
    congr 1; omega

private theorem bytesFindIdx_hay_slice {hay hayTail : List (BitVec 8)} {zPos grow : Nat}
    (h0 : 0#8 ∉ hay) (hz : zPos ≤ hay.length) :
    bytesFindIdx (((hay ++ 0#8 :: hayTail).drop zPos).take grow) 0#8 =
      if hay.length - zPos < grow then some (hay.length - zPos) else none := by
  have hdrop : (hay ++ 0#8 :: hayTail).drop zPos = hay.drop zPos ++ 0#8 :: hayTail :=
    List.drop_append_of_le_length hz
  have h0drop : 0#8 ∉ hay.drop zPos := fun hm => h0 (List.mem_of_mem_drop hm)
  rw [hdrop]
  by_cases hlt : hay.length - zPos < grow
  · simp only [hlt, ↓reduceIte]
    have htake : (hay.drop zPos ++ 0#8 :: hayTail).take grow =
        hay.drop zPos ++ 0#8 :: hayTail.take (grow - (hay.length - zPos) - 1) := by
      rw [List.take_append]
      have h1 : (hay.drop zPos).take grow = hay.drop zPos :=
        List.take_of_length_le (by simp; omega)
      have hlen : (hay.drop zPos).length = hay.length - zPos := List.length_drop
      have hsub : grow - (hay.drop zPos).length = (grow - (hay.length - zPos) - 1) + 1 := by omega
      rw [h1, hsub, List.take_succ_cons]
    rw [htake]
    unfold bytesFindIdx
    rw [bytesFindIdx_go_append_zero 0 _ _ h0drop]
    simp
  · simp only [hlt, ↓reduceIte]
    have htake : (hay.drop zPos ++ 0#8 :: hayTail).take grow = (hay.drop zPos).take grow :=
      List.take_append_of_le_length (by simp; omega)
    rw [htake]
    unfold bytesFindIdx
    exact bytesFindIdx_go_none_of_not_mem 0 _ _ (fun hm => h0drop (List.mem_of_mem_take hm))

private theorem hasSubsliceAt_false_of_last_not_mem {needle hay : List (BitVec 8)} {pos : Nat}
    (hnot : byteAt hay (pos + needle.length - 1) ∉ needle) :
    ∀ j, pos ≤ j → j < pos + needle.length → hasSubsliceAt needle hay j = false := by
  intro j hjp hjlt
  cases h : hasSubsliceAt needle hay j with
  | false => rfl
  | true =>
    exfalso
    have ⟨_, hall⟩ := (hasSubsliceAt_iff needle hay j).mp h
    let i := pos + needle.length - 1 - j
    have hi : i < needle.length := by omega
    have hEq := hall i hi
    have hji : j + i = pos + needle.length - 1 := by omega
    have hmem : needle[i] ∈ needle := List.getElem_mem hi
    have hbyte : byteAt hay (pos + needle.length - 1) = needle[i] := by
      rw [← hji]
      simp only [byteAt, List.getD, List.getElem?_eq_getElem (by omega : j + i < hay.length),
        Option.getD_some]
      exact hEq
    rw [hbyte] at hnot
    exact hnot hmem

private theorem hasSubsliceAt_false_of_shift {needle hay : List (BitVec 8)} {pos v : Nat}
    (hv_pos : 1 ≤ v) (hv_le : v ≤ needle.length)
    (hlast : ∀ t, v ≤ t → t < needle.length → byteAt needle t ≠ byteAt hay (pos + needle.length - 1)) :
    ∀ j, pos ≤ j → j < pos + (needle.length - v) → hasSubsliceAt needle hay j = false := by
  intro j hjp hjlt
  cases h : hasSubsliceAt needle hay j with
  | false => rfl
  | true =>
    exfalso
    have ⟨_, hall⟩ := (hasSubsliceAt_iff needle hay j).mp h
    let i := pos + needle.length - 1 - j
    have hi_ge : v ≤ i := by omega
    have hi_lt : i < needle.length := by omega
    have hEq := hall i hi_lt
    have hji : j + i = pos + needle.length - 1 := by omega
    have hbn : byteAt needle i = needle[i] := by
      simp only [byteAt, List.getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
    have hbh : byteAt hay (pos + needle.length - 1) = needle[i] := by
      rw [← hji]
      simp only [byteAt, List.getD, List.getElem?_eq_getElem (by omega : j + i < hay.length),
        Option.getD_some]
      exact hEq
    exact hlast i hi_ge hi_lt (by rw [hbn, hbh])

private theorem bv64_add_neg1 (a : BitVec 64) : a + 18446744073709551615#64 = a - 1#64 := by
  bv_omega

private theorem bv64_ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_sub_ptr (base : BitVec 64) (z pos : Nat) (hpz : pos ≤ z) (hz : z < 2 ^ 64) :
    (base + BitVec.ofNat 64 z) - (base + BitVec.ofNat 64 pos) = BitVec.ofNat 64 (z - pos) := by
  have h1 : (base + BitVec.ofNat 64 z) - (base + BitVec.ofNat 64 pos) =
      BitVec.ofNat 64 z - BitVec.ofNat 64 pos := by bv_omega
  rw [h1]
  exact bv64_sub_ofNat z pos hpz hz

private theorem bv64_or_63_eq (n : Nat) (hn : (n ||| 63) < 2 ^ 64) :
    (BitVec.ofNat 64 n ||| 63#64) = BitVec.ofNat 64 (n ||| 63) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hn_lt : n < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.left_le_or hn
  rw [Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt (by decide : 63 < 2 ^ 64), Nat.mod_eq_of_lt hn]

/-- Phase 4 lazy `memchr` advance (`blk 30` -> `blk 25`/`26`/`27`/`28`/`42` -> `blk 31`). -/
private theorem twoway_memchr_step (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hab : AllocaBounds extraTwowayStrstr_l2.allocas ab)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hhay_nz : hayPtr ≠ 0#64)
    (hhay0 : 0#8 ∉ hay)
    (hhay64 : hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64)
    (hgrow_tail : (needle.length ||| 63) ≤ 1 + hayTail.length)
    (hnee_pos : 1 ≤ needle.length)
    (hnee_lt : needle.length + 2 < 2 ^ 64)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64))) (htbl : tbl.length = 256)
    (s pStep mem0 pos zPos mem : Nat)
    (hpos_le_z : pos ≤ zPos) (hz_le : zPos ≤ hay.length)
    (hno_before : ∀ j, j < pos → hasSubsliceAt needle hay j = false)
    (hCont31 : ∀ zPos', pos + needle.length ≤ zPos' → zPos' ≤ hay.length →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        31 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos'), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (hayPtr + BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 s),
            .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 (BitVec.ofNat 64 mem)]) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
      bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
    (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
      30 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
          .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
          .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
          .int .w64 (hayPtr + BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 s),
          .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 (BitVec.ofNat 64 mem)] := by
  have hzh_eq : (hayPtr + BitVec.ofNat 64 zPos) - (hayPtr + BitVec.ofNat 64 pos) =
      BitVec.ofNat 64 (zPos - pos) :=
    bv64_sub_ptr hayPtr zPos pos hpos_le_z (by omega)
  have hcmp_ult : ((hayPtr + BitVec.ofNat 64 zPos) - (hayPtr + BitVec.ofNat 64 pos)).ult
      (BitVec.ofNat 64 needle.length) = decide (zPos - pos < needle.length) := by
    rw [hzh_eq, bv64_ult_ofNat (zPos - pos) needle.length (by omega) (by omega)]
  prog_enter; clean_ops
  prog_pure_n 1
  refine step_cmp_invert_erased rfl ?_
  prog_pure_n 1
  refine step_nil_erased ?_; clean_term
  by_cases hneed : zPos - pos < needle.length
  · have hcond : ((hayPtr + BitVec.ofNat 64 zPos) - (hayPtr + BitVec.ofNat 64 pos)).ult
        (BitVec.ofNat 64 needle.length) = true := by rw [hcmp_ult, decide_eq_true hneed]
    refine step_condBr_true_erased (by exact hcond) rfl ?_
    clean_blk_args
    prog_enter; clean_ops
    prog_pure_n 6
    let grow := needle.length ||| 63
    have hhp_pos : 0 < hayPtr.toNat := by
      cases Nat.eq_zero_or_pos hayPtr.toNat with
      | inl h => exact absurd (BitVec.eq_of_toNat_eq h) hhay_nz
      | inr h => exact h
    have hgrow_lt : grow < 2 ^ 64 := by dsimp only [grow]; omega
    have hgrow_bv : (BitVec.ofNat 64 needle.length ||| 63#64) = BitVec.ofNat 64 grow :=
      bv64_or_63_eq needle.length hgrow_lt
    let allH := hay ++ 0#8 :: hayTail
    have hallH_len : allH.length = hay.length + 1 + hayTail.length := by simp [allH]; omega
    have hallH_64 : allH.length ≤ 2 ^ 64 := by omega
    have hslice_len : ((allH.drop zPos).take grow).length = grow := by
      simp only [List.length_take, List.length_drop, hallH_len]
      omega
    have hspH := ptsTo_focus_subslice hayPtr dqHay allH zPos grow (by omega) hallH_64
    have hz_addr64 : (hayPtr + BitVec.ofNat 64 zPos).toNat + grow ≤ 2 ^ 64 := by
      have hz_nat : (hayPtr + BitVec.ofNat 64 zPos).toNat = hayPtr.toNat + zPos := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
      rw [hz_nat]; omega
    refine call_ext_erased (sym := 2) (cc := 1)
      (spec := memchrV4Spec (hayPtr + BitVec.ofNat 64 zPos) 0#64 dqHay ((allH.drop zPos).take grow))
      (argVals := [.int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 0#64, .int .w64 (BitVec.ofNat 64 grow)])
      (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
        ptsTo hayPtr dqHay (allH.take zPos) ∗
        ptsTo (hayPtr + BitVec.ofNat 64 (zPos + grow)) dqHay (allH.drop (zPos + grow)))
      rfl (twoway_has_memchr pl _ _ _ _)
      (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hgrow_bv]; rfl) ?_ ?_
    · have hpre : ([Val.int W.w64 (hayPtr + BitVec.ofNat 64 zPos), Val.int W.w64 0#64,
            Val.int W.w64 (BitVec.ofNat 64 grow)] =
            [.int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 0#64,
              .int .w64 (BitVec.ofNat 64 ((allH.drop zPos).take grow).length)] ∧
            (hayPtr + BitVec.ofNat 64 zPos).toNat + ((allH.drop zPos).take grow).length ≤ 2 ^ 64 ∧
            ((allH.drop zPos).take grow).length < 2 ^ 64) := by
        rw [hslice_len]; exact ⟨rfl, hz_addr64, hgrow_lt⟩
      unfold memchrV4Spec; dsimp only
      refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left hpre (Entails.refl _)) (Entails.refl _))
      have hsplit : ptsTo hayPtr dqHay allH ⊢
          (ptsTo (hayPtr + BitVec.ofNat 64 zPos) dqHay ((allH.drop zPos).take grow) ∗
            ptsTo hayPtr dqHay (allH.take zPos) ∗
            ptsTo (hayPtr + BitVec.ofNat 64 (zPos + grow)) dqHay (allH.drop (zPos + grow))) := by
        rw [hspH]; sep_perm
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hsplit (Entails.refl _)) (by sep_perm))
    · intro rets
      conv => arg 1; unfold memchrV4Spec; dsimp only
      conv => arg 1; rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun hrets => ?_
      subst hrets
      have hrejoin : (ptsTo (hayPtr + BitVec.ofNat 64 zPos) dqHay ((allH.drop zPos).take grow) ∗
          ptsTo hayPtr dqHay (allH.take zPos) ∗
          ptsTo (hayPtr + BitVec.ofNat 64 (zPos + grow)) dqHay (allH.drop (zPos + grow))) ⊢
          ptsTo hayPtr dqHay allH := by
        rw [hspH]; sep_perm
      refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono hrejoin (Entails.refl _))) ?_
      conv => arg 2; arg 8; dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      prog_pure_n 2
      refine step_nil_erased ?_; clean_term
      have hfind := bytesFindIdx_hay_slice (hay := hay) (hayTail := hayTail) (zPos := zPos) (grow := grow) hhay0 hz_le
      have htr0 : BitVec.truncate 8 0#64 = 0#8 := rfl
      by_cases hfound : hay.length - zPos < grow
      · have hres_eq : (match bytesFindIdx ((allH.drop zPos).take grow) (BitVec.truncate 8 0#64) with
            | some idx => hayPtr + BitVec.ofNat 64 zPos + BitVec.ofNat 64 idx
            | none => 0#64) = hayPtr + BitVec.ofNat 64 hay.length := by
          rw [htr0]; dsimp only [allH]
          rw [hfind]; simp only [hfound, ↓reduceIte]
          rw [BitVec.add_assoc, bv64_add_ofNat]
          congr 2; omega
        have hnz_end : hayPtr + BitVec.ofNat 64 hay.length ≠ 0#64 := by
          intro h0
          have htoNat : (hayPtr + BitVec.ofNat 64 hay.length).toNat = 0 := by rw [h0]; rfl
          have hsum : (hayPtr + BitVec.ofNat 64 hay.length).toNat = hayPtr.toNat + hay.length := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
          omega
        have hcond0 : ((match bytesFindIdx ((allH.drop zPos).take grow) (BitVec.truncate 8 0#64) with
            | some idx => hayPtr + BitVec.ofNat 64 zPos + BitVec.ofNat 64 idx
            | none => 0#64) == 0#64) = false := by
          rw [hres_eq, beq_eq_false_iff_ne]; exact hnz_end
        refine step_condBr_false_erased (by exact hcond0) rfl ?_
        clean_blk_args
        prog_enter; clean_ops
        prog_pure_n 1
        refine step_cmp_invert_erased (pred' := .ult) rfl ?_
        prog_pure_n 1
        refine step_nil_erased ?_; clean_term
        have hrem_sub : (match bytesFindIdx ((allH.drop zPos).take grow) (BitVec.truncate 8 0#64) with
            | some idx => hayPtr + BitVec.ofNat 64 zPos + BitVec.ofNat 64 idx
            | none => 0#64) - (hayPtr + BitVec.ofNat 64 pos) = BitVec.ofNat 64 (hay.length - pos) := by
          rw [hres_eq]
          exact bv64_sub_ptr hayPtr hay.length pos (by omega) (by omega)
        by_cases hshort : hay.length - pos < needle.length
        · have hcond_s : ((match bytesFindIdx ((allH.drop zPos).take grow) (BitVec.truncate 8 0#64) with
              | some idx => hayPtr + BitVec.ofNat 64 zPos + BitVec.ofNat 64 idx
              | none => 0#64) - (hayPtr + BitVec.ofNat 64 pos)).ult (BitVec.ofNat 64 needle.length) = true := by
            rw [hrem_sub, bv64_ult_ofNat (hay.length - pos) needle.length (by omega) (by omega),
                decide_eq_true hshort]
          refine step_condBr_true_erased (by exact hcond_s) rfl ?_
          clean_blk_args
          have hnone_all : ∀ j, hasSubsliceAt needle hay j = false := by
            intro j
            by_cases hj : j < pos
            · exact hno_before j hj
            · cases h : hasSubsliceAt needle hay j with
              | false => rfl
              | true => exfalso; have ⟨hle, _⟩ := (hasSubsliceAt_iff needle hay j).mp h; omega
          have hfind_none : findSubsliceIdx? needle hay = none :=
            (findSubsliceIdx?_eq_none_iff needle hay).mpr hnone_all
          have hstr_none : strstrPtr hayPtr needle hay = 0#64 := by
            simp [strstrPtr, hfind_none]
          have hrec := twoway_reclaim_stack_init16 ab hab (BitVec.ofNat 64 s - 1#64) (BitVec.ofNat 64 mem0) bs tbl htbl
          refine Entails.trans ?_ (twoway_blk42_ret0 pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle
            hay hayTail needle needleTail hstr_none)
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono (Entails.refl (ptsTo hayPtr dqHay allH ∗
              ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))) hrec) (by sep_perm))
        · have hcond_s : ((match bytesFindIdx ((allH.drop zPos).take grow) (BitVec.truncate 8 0#64) with
              | some idx => hayPtr + BitVec.ofNat 64 zPos + BitVec.ofNat 64 idx
              | none => 0#64) - (hayPtr + BitVec.ofNat 64 pos)).ult (BitVec.ofNat 64 needle.length) = false := by
            rw [hrem_sub, bv64_ult_ofNat (hay.length - pos) needle.length (by omega) (by omega),
                decide_eq_false hshort]
          refine step_condBr_false_erased (by exact hcond_s) rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_; clean_blk_args
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            (by rw [hres_eq]) ?_
          refine Entails.trans (by sep_perm) (hCont31 hay.length (by omega) (Nat.le_refl _))
      · have hres_eq : (match bytesFindIdx ((allH.drop zPos).take grow) (BitVec.truncate 8 0#64) with
            | some idx => hayPtr + BitVec.ofNat 64 zPos + BitVec.ofNat 64 idx
            | none => 0#64) = 0#64 := by
          rw [htr0]; dsimp only [allH]
          rw [hfind]; simp only [hfound, ↓reduceIte]
        have hcond0 : ((match bytesFindIdx ((allH.drop zPos).take grow) (BitVec.truncate 8 0#64) with
            | some idx => hayPtr + BitVec.ofNat 64 zPos + BitVec.ofNat 64 idx
            | none => 0#64) == 0#64) = true := by
          rw [hres_eq]; rfl
        refine step_condBr_true_erased (by exact hcond0) rfl ?_
        clean_blk_args
        prog_enter; clean_ops; prog_pure_n 1; refine step_nil_erased ?_; clean_term
        refine step_br_erased rfl ?_; clean_blk_args
        have hzg : hayPtr + BitVec.ofNat 64 zPos + (BitVec.ofNat 64 needle.length ||| 63#64) =
            hayPtr + BitVec.ofNat 64 (zPos + grow) := by
          rw [hgrow_bv, BitVec.add_assoc, bv64_add_ofNat]
        have hle_grow : needle.length ≤ grow := Nat.left_le_or
        refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
          (by rw [hzg]) ?_
        refine Entails.trans (by sep_perm) (hCont31 (zPos + grow) (by omega) (by omega))
  · have hcond : ((hayPtr + BitVec.ofNat 64 zPos) - (hayPtr + BitVec.ofNat 64 pos)).ult
        (BitVec.ofNat 64 needle.length) = false := by rw [hcmp_ult, decide_eq_false hneed]
    refine step_condBr_false_erased (by exact hcond) rfl ?_
    clean_blk_args
    exact hCont31 zPos (by omega) hz_le

private theorem bv64_add_add_neg1 (p : BitVec 64) (a b : Nat) (hb : 1 ≤ b) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + 18446744073709551615#64 =
      p + BitVec.ofNat 64 (a + b - 1) := by
  have h1 : BitVec.ofNat 64 a + BitVec.ofNat 64 b + 18446744073709551615#64 =
      BitVec.ofNat 64 (a + b - 1) := by
    have h2 : a + b - 1 + 1 = a + b := by omega
    bv_omega
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 a), h1]

private theorem bv8_zext64_toNat (b : BitVec 8) : (b.zeroExtend 64).toNat = b.toNat := by
  bv_omega

private theorem bv8_shift_off_sext (b : BitVec 8) :
    ((b.zeroExtend 64).truncate 32).signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * b.toNat) := by
  revert b; decide

/-- Phase 4 bad-character byteset + shift check (`blk 31` -> `blk 37`/`32`/`29`/`33` -> `blk 30`/`34`). -/
private theorem twoway_blk31_step (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hnee_pos : 1 ≤ needle.length)
    (hnee_lt : needle.length + 2 < 2 ^ 64)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64)))
    (hTbl : Phase1TableInv needle needle.length bs tbl)
    (s pBase pStep mem0 pos zPos mem : Nat)
    (hpos_z : pos + needle.length ≤ zPos) (hz_le : zPos ≤ hay.length)
    (hs_lt : s < needle.length)
    (hno_before : ∀ j, j < pos → hasSubsliceAt needle hay j = false)
    (hmem_inv : mem = 0 ∨ (mem = needle.length - pBase ∧ s < pBase ∧ pBase ≤ needle.length ∧
      IsGlobalPeriod needle pBase ∧ ∀ j, j < mem → byteAt hay (pos + j) = byteAt needle j))
    (hCont30 : ∀ pos' mem', pos < pos' → pos' ≤ zPos →
      (∀ j, j < pos' → hasSubsliceAt needle hay j = false) →
      mem' = 0 →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        30 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (hayPtr + BitVec.ofNat 64 pos'), .int .w64 (BitVec.ofNat 64 s),
            .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 (BitVec.ofNat 64 mem')])
    (hCont34 :
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        34 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (BitVec.ofNat 64 (max s mem)), .int .w64 (hayPtr + BitVec.ofNat 64 pos),
            .int .w64 (BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64),
            .int .w64 (BitVec.ofNat 64 mem)]) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
      bytesetPtsTo (ab 0 + 16#64) bs ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
    (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
      31 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
          .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
          .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
          .int .w64 (hayPtr + BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 s),
          .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 (BitVec.ofNat 64 mem)] := by
  let b := byteAt hay (pos + needle.length - 1)
  have hb_lt : pos + needle.length - 1 < hay.length := by omega
  have hb_eq : (hay ++ 0#8 :: hayTail)[pos + needle.length - 1]'(by simp; omega) = b := by
    rw [List.getElem_append_left hb_lt]; exact (byteAt_eq_getElem hb_lt).symm
  have haddr_b : hayPtr + BitVec.ofNat 64 pos + BitVec.ofNat 64 needle.length + 18446744073709551615#64 =
      hayPtr + BitVec.ofNat 64 (pos + needle.length - 1) :=
    bv64_add_add_neg1 hayPtr pos needle.length hnee_pos
  prog_enter; clean_ops
  prog_pure_n 3
  refine load_u8_at (base := hayPtr) (dq := dqHay) (bs := hay ++ 0#8 :: hayTail)
    (off := pos + needle.length - 1)
    (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
      bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
    (Entails.antisymm (by sep_perm) (by sep_perm))
    (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
        exact haddr_b)
    (by simp; omega) ?_
  prog_pure_n 8
  let bidx : Fin 4 := ⟨b.toNat / 64, by omega⟩
  have hbfoc := bytesetPtsTo_focus (ab 0 + 16#64) bs bidx
  have hboff : (((hay ++ 0#8 :: hayTail)[pos + needle.length - 1]'(by simp; omega)).zeroExtend 64 >>> 6 &&& 3#64) <<< 3 =
      BitVec.ofNat 64 (8 * bidx.val) := by
    rw [hb_eq]
    exact bv8_byteset_off b
  refine load_u64_at (a := ab 0 + 16#64 + BitVec.ofNat 64 (8 * bidx.val)) (dq := .full) (v := bs bidx)
    (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
      bytesetHole (ab 0 + 16#64) bs bidx ∗
      shiftTableAt (ab 0 + 48#64) 0 tbl ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
    (by rw [hbfoc]; exact Entails.antisymm (by sep_perm) (by sep_perm))
    (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [hboff]) ?_
  prog_pure_n 5
  refine step_nil_erased ?_; clean_term
  have hbit_eq : ((bs bidx >>> ((((hay ++ 0#8 :: hayTail)[pos + needle.length - 1]'(by simp; omega)).zeroExtend 64).toNat % 64)) &&& 1#64 == 0#64) =
      !(bytesetBit bs b) := by
    rw [hb_eq, bv8_zext64_toNat]
    exact bv8_test_bit0 (bs bidx) b
  by_cases hbit : bytesetBit bs b = false
  · refine step_condBr_true_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hbit_eq, hbit]; rfl) rfl ?_
    clean_blk_args
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    refine step_br_erased rfl ?_; clean_blk_args
    have hb_not_mem : b ∉ needle := by
      intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
      have hbt : bytesetBit bs b = true :=
        (hTbl.hbit_iff b).mpr ⟨j, hj, hj, by rw [byteAt_eq_getElem hj, hjeq]⟩
      rw [hbit] at hbt; cases hbt
    have hno_next : ∀ j, j < pos + needle.length → hasSubsliceAt needle hay j = false := by
      intro j hj
      by_cases hjp : j < pos
      · exact hno_before j hjp
      · exact hasSubsliceAt_false_of_last_not_mem hb_not_mem j (by omega) hj
    refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
      (by simp only [BitVec.add_assoc, bv64_add_ofNat]; rfl) ?_
    exact hCont30 (pos + needle.length) 0 (by omega) hpos_z hno_next rfl
  · have hbit_t : bytesetBit bs b = true := by cases h : bytesetBit bs b <;> simp_all
    refine step_condBr_false_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hbit_eq, hbit_t]; rfl) rfl ?_
    clean_blk_args
    obtain ⟨v, hv_pos, hv_le, htbl_v, hlast_ne⟩ := hTbl.hshift b hbit_t
    have hsfoc := shiftTableAt_focus (ab 0 + 48#64) tbl (idx := b.toNat) (by rw [hTbl.htbl_len]; omega)
    rw [htbl_v] at hsfoc
    dsimp only [shiftSlot] at hsfoc
    prog_enter; clean_ops
    prog_pure_n 5
    refine load_u64_at (a := ab 0 + 48#64 + BitVec.ofNat 64 (8 * b.toNat)) (dq := .full)
      (v := BitVec.ofNat 64 v)
      (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableHole (ab 0 + 48#64) tbl b.toNat ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
      (by rw [hsfoc]; exact Entails.antisymm (by sep_perm) (by sep_perm))
      (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hb_eq, bv8_shift_off_sext]) ?_
    prog_pure_n 1
    refine step_cmp_invert_erased (pred' := .ne) rfl ?_
    prog_pure_n 1
    refine step_nil_erased ?_; clean_term
    by_cases hv_lt : v < needle.length
    · have hcond_ne : (BitVec.ofNat 64 needle.length != BitVec.ofNat 64 v) = true := by
        rw [bne_iff_ne]
        intro heq
        have h1 := bv64_beq_ofNat needle.length v (by omega) (by omega)
        rw [heq, beq_self_eq_true, eq_comm, decide_eq_true_eq] at h1
        omega
      refine step_condBr_true_erased (by exact hcond_ne) rfl ?_
      clean_blk_args
      prog_enter; clean_ops; prog_pure_n 4; refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      have hmem_lt : mem < needle.length := by
        rcases hmem_inv with rfl | ⟨rfl, _, _, _, _⟩ <;> omega
      have hsub_lv : BitVec.ofNat 64 needle.length - BitVec.ofNat 64 v =
          BitVec.ofNat 64 (needle.length - v) :=
        bv64_sub_ofNat needle.length v hv_le (by omega)
      have hmax_step : (if (BitVec.ofNat 64 needle.length - BitVec.ofNat 64 v).ule (BitVec.ofNat 64 mem) = true
          then BitVec.ofNat 64 mem else BitVec.ofNat 64 needle.length - BitVec.ofNat 64 v) =
          BitVec.ofNat 64 (max mem (needle.length - v)) := by
        rw [hsub_lv, bv64_ule_ofNat (needle.length - v) mem (by omega) (by omega)]
        by_cases hle : needle.length - v ≤ mem
        · simp only [hle, decide_true, ↓reduceIte]; congr 1; omega
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      have hno_next : ∀ j, j < pos + max mem (needle.length - v) → hasSubsliceAt needle hay j = false := by
        intro j hj
        by_cases hjp : j < pos
        · exact hno_before j hjp
        · by_cases hjk : j < pos + (needle.length - v)
          · exact hasSubsliceAt_false_of_shift hv_pos hv_le (fun t ht1 ht2 => hlast_ne t ht1 ht2 ht2) j (by omega) hjk
          · rcases hmem_inv with h0 | ⟨hmem_eq, hs_p, hp_le, hgp, hmem_match⟩
            · omega
            · have hlast_neq : byteAt hay (pos + needle.length - 1) ≠ byteAt needle (needle.length - 1) :=
                (hlast_ne (needle.length - 1) (by omega) (by omega) (by omega)).symm
              have hres := twoway_mem_shift_no_match hnee_pos (by omega) hgp
                (by rw [← hmem_eq]; exact hmem_match) hlast_neq (j - pos) (by omega)
              have hidx : pos + (j - pos) = j := by omega
              rw [hidx] at hres; exact hres
      refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
        (by simp only [hmax_step, BitVec.add_assoc, bv64_add_ofNat]; rfl) ?_
      exact hCont30 (pos + max mem (needle.length - v)) 0 (by omega) (by omega) hno_next rfl
    · have hv_eq : v = needle.length := by omega
      have hcond_ne : (BitVec.ofNat 64 needle.length != BitVec.ofNat 64 v) = false := by
        rw [hv_eq]; simp
      refine step_condBr_false_erased (by exact hcond_ne) rfl ?_
      clean_blk_args
      prog_enter; clean_ops; prog_pure_n 2; refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      have hmem_lt : mem < needle.length := by
        rcases hmem_inv with rfl | ⟨rfl, _, _, _, _⟩ <;> omega
      have hmax_sm : (if (BitVec.ofNat 64 s).ule (BitVec.ofNat 64 mem) = true
          then BitVec.ofNat 64 mem else BitVec.ofNat 64 s) = BitVec.ofNat 64 (max s mem) := by
        rw [bv64_ule_ofNat s mem (by omega) (by omega)]
        by_cases hle : s ≤ mem
        · simp only [hle, decide_true, ↓reduceIte]; congr 1; omega
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
        (by rw [hmax_sm]) hCont34

private theorem bv8_trunc32_zext64 (b : BitVec 8) :
    BitVec.truncate 32 (b.zeroExtend 64) = b.zeroExtend 32 := by
  bv_omega

/-- Phase 4 right-half scan loop (`blk 34` -> `blk 35`/`36`/`44`/`38` -> `blk 30`/`39`). -/
private theorem twoway_right_scan (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (h0n : 0#8 ∉ needle)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64)))
    (s1 p1 s2 p2 s pStep mem0 pos zPos mem : Nat)
    (hPost1 : MaxSuffixPost (fun a b => a.toNat < b.toNat) needle s1 p1)
    (hPost2 : MaxSuffixPost (fun a b => b.toNat < a.toNat) needle s2 p2)
    (hs_eq_max : s = max s1 s2)
    (hpos_z : pos + needle.length ≤ zPos) (hz_le : zPos ≤ hay.length)
    (hno_before : ∀ j, j < pos → hasSubsliceAt needle hay j = false)
    (hCont30 : ∀ pos' mem', pos < pos' → pos' ≤ zPos →
      (∀ j, j < pos' → hasSubsliceAt needle hay j = false) →
      mem' = 0 →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        30 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (hayPtr + BitVec.ofNat 64 pos'), .int .w64 (BitVec.ofNat 64 s),
            .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 (BitVec.ofNat 64 mem')])
    (hCont39 :
      (∀ j, s ≤ j → j < needle.length → byteAt hay (pos + j) = byteAt needle j) →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        39 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (BitVec.ofNat 64 s), .int .w64 (hayPtr + BitVec.ofNat 64 pos),
            .int .w64 (BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64),
            .int .w64 (BitVec.ofNat 64 mem)]) :
    ∀ (rem k : Nat),
      rem = needle.length - k →
      s ≤ k → k ≤ needle.length →
      (∀ j, s ≤ j → j < k → byteAt hay (pos + j) = byteAt needle j) →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        34 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (BitVec.ofNat 64 k), .int .w64 (hayPtr + BitVec.ofNat 64 pos),
            .int .w64 (BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64),
            .int .w64 (BitVec.ofNat 64 mem)] := by
  intro rem
  induction rem with
  | zero =>
    intro k hrem hsk hkl hRight
    have hk_eq : k = needle.length := by omega
    subst hk_eq
    have hnb : (needle ++ 0#8 :: needleTail)[needle.length]'(by simp) = 0#8 := by simp
    prog_enter; clean_ops
    prog_pure_n 1
    refine load_u8_at (base := needlePtr) (dq := dqNeedle)
      (bs := needle ++ 0#8 :: needleTail) (off := needle.length)
      (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp) ?_
    prog_pure_n 4
    refine step_nil_erased ?_; clean_term
    refine step_condBr_true_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hnb]; rfl) rfl ?_
    clean_blk_args
    prog_enter; clean_ops; prog_pure_n 2; refine step_nil_erased ?_; clean_term
    refine step_br_erased rfl ?_; clean_blk_args
    exact hCont39 hRight
  | succ rem' ih =>
    intro k hrem hsk hkl hRight
    have hk_lt : k < needle.length := by omega
    have hnb_eq : (needle ++ 0#8 :: needleTail)[k]'(by simp; omega) = byteAt needle k := by
      rw [List.getElem_append_left hk_lt]; exact (byteAt_eq_getElem hk_lt).symm
    have hnb_nz : byteAt needle k ≠ 0#8 := by
      intro h0
      have hmem : needle[k]'hk_lt ∈ needle := List.getElem_mem hk_lt
      rw [← byteAt_eq_getElem hk_lt, h0] at hmem
      exact h0n hmem
    have hcond0 : ((byteAt needle k).zeroExtend 32 == 0#32) = false := by
      rw [show (0#32 : BitVec 32) = (0#8 : BitVec 8).zeroExtend 32 from rfl,
          bv8_zext32_beq, beq_eq_false_iff_ne]
      exact hnb_nz
    prog_enter; clean_ops
    prog_pure_n 1
    refine load_u8_at (base := needlePtr) (dq := dqNeedle)
      (bs := needle ++ 0#8 :: needleTail) (off := k)
      (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
    prog_pure_n 4
    refine step_nil_erased ?_; clean_term
    refine step_condBr_false_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hnb_eq]; exact hcond0) rfl ?_
    clean_blk_args
    -- Now in `blk 35`: load `hay[pos + k]`, compare with `needle[k]`!
    have hpk_lt : pos + k < hay.length := by omega
    have hhb_eq : (hay ++ 0#8 :: hayTail)[pos + k]'(by simp; omega) = byteAt hay (pos + k) := by
      rw [List.getElem_append_left hpk_lt]; exact (byteAt_eq_getElem hpk_lt).symm
    prog_enter; clean_ops
    prog_pure_n 1
    refine load_u8_at (base := hayPtr) (dq := dqHay)
      (bs := hay ++ 0#8 :: hayTail) (off := pos + k)
      (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
      (Entails.antisymm (by sep_perm) (by sep_perm))
      (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [BitVec.add_assoc, bv64_add_ofNat])
      (by simp; omega) ?_
    prog_pure_n 2
    refine step_cmp_invert_erased (pred' := .ne) rfl ?_
    prog_pure_n 1
    refine step_nil_erased ?_; clean_term
    by_cases hmatch : byteAt hay (pos + k) = byteAt needle k
    · refine step_condBr_false_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [hnb_eq, hhb_eq, bv8_trunc32_zext64, bne_eq_false_iff_eq, hmatch]) rfl ?_
      clean_blk_args
      prog_enter; clean_ops; prog_pure_n 2; refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      have hRight' : ∀ j, s ≤ j → j < k + 1 → byteAt hay (pos + j) = byteAt needle j := by
        intro j hj1 hj2
        by_cases hjk : j < k
        · exact hRight j hj1 hjk
        · have rfl_j : j = k := by omega
          subst rfl_j; exact hmatch
      refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
        (by rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat])
        (ih (k + 1) (by omega) (by omega) (by omega) hRight')
    · refine step_condBr_true_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [hnb_eq, hhb_eq, bv8_trunc32_zext64, bne_iff_ne]
            intro heq
            have h1 := bv8_zext32_beq (byteAt hay (pos + k)) (byteAt needle k)
            rw [heq, beq_self_eq_true, eq_comm, beq_iff_eq] at h1
            exact hmatch h1) rfl ?_
      clean_blk_args
      prog_enter; clean_ops
      prog_pure_n 1
      refine load_u64_at (a := ab 0) (dq := .full) (v := BitVec.ofNat 64 s - 1#64)
        (F := ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
          bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
          ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
        (Entails.antisymm (by sep_perm) (by sep_perm)) rfl ?_
      prog_pure_n 3
      refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      have hno_next : ∀ j, j < pos + (k + 1 - s) → hasSubsliceAt needle hay j = false := by
        intro j hj
        by_cases hjp : j < pos
        · exact hno_before j hjp
        · have hres := twoway_right_mismatch_no_match hPost1 hPost2 hs_eq_max hsk hk_lt hRight hmatch (j - pos) (by omega)
          have hidx : pos + (j - pos) = j := by omega
          rw [hidx] at hres; exact hres
      refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
        (by rw [bv64_ofNat_sub_sub1 k s hsk, BitVec.add_assoc, bv64_add_ofNat]) ?_
      exact hCont30 (pos + (k + 1 - s)) 0 (by omega) (by omega) hno_next rfl

/-- Phase 4 left-half scan loop (`blk 39` -> `blk 45`/`40`/`41` -> `blk 46`/`30`). -/
private theorem twoway_left_scan (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hab : AllocaBounds extraTwowayStrstr_l2.allocas ab)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hnee_lt : needle.length + 2 < 2 ^ 64)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64))) (htbl : tbl.length = 256)
    (s1 p1 s2 p2 s pBase pStep mem0 pos zPos mem : Nat)
    (hPost1 : MaxSuffixPost (fun a b => a.toNat < b.toNat) needle s1 p1)
    (hPost2 : MaxSuffixPost (fun a b => b.toNat < a.toNat) needle s2 p2)
    (hs_eq_max : s = max s1 s2)
    (hwin : (s = s1 ∧ pBase = p1) ∨ (s = s2 ∧ pBase = p2))
    (hCrit : (mem0 = needle.length - pBase ∧ pStep = pBase ∧ s < pBase ∧ IsGlobalPeriod needle pBase) ∨
      (mem0 = 0 ∧ pStep = max (needle.length - s) (s - 1) + 1 ∧
        ¬ ∀ j, j < s → byteAt needle j = byteAt needle (pBase + j)))
    (hpos_z : pos + needle.length ≤ zPos) (hz_le : zPos ≤ hay.length)
    (hno_before : ∀ j, j < pos → hasSubsliceAt needle hay j = false)
    (hmem_lt : mem < needle.length)
    (hmem_match : ∀ j, j < mem → byteAt hay (pos + j) = byteAt needle j)
    (hRightAll : ∀ j, s ≤ j → j < needle.length → byteAt hay (pos + j) = byteAt needle j)
    (hCont30 : ∀ pos' mem', pos < pos' → pos' ≤ zPos →
      (∀ j, j < pos' → hasSubsliceAt needle hay j = false) →
      (mem' = 0 ∨ (mem' = needle.length - pBase ∧ s < pBase ∧ pBase ≤ needle.length ∧
        IsGlobalPeriod needle pBase ∧ ∀ j, j < mem' → byteAt hay (pos' + j) = byteAt needle j)) →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        30 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (hayPtr + BitVec.ofNat 64 pos'), .int .w64 (BitVec.ofNat 64 s),
            .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 (BitVec.ofNat 64 mem')]) :
    ∀ (k : Nat),
      k ≤ s →
      (∀ j, k ≤ j → j < needle.length → byteAt hay (pos + j) = byteAt needle j) →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        39 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (BitVec.ofNat 64 k), .int .w64 (hayPtr + BitVec.ofNat 64 pos),
            .int .w64 (BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64),
            .int .w64 (BitVec.ofNat 64 mem)] := by
  have hs_lt : s < needle.length := by
    have := hPost1.hs_lt; have := hPost2.hs_lt; omega
  have hpBase_pos : 1 ≤ pBase := by
    rcases hwin with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hPost1.hp_pos
    · exact hPost2.hp_pos
  have hspBase : s + pBase ≤ needle.length := by
    rcases hwin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hPost1.hsp_le
    · exact hPost2.hsp_le
  intro k
  induction k with
  | zero =>
    intro hks hSuffix
    prog_enter; clean_ops
    prog_pure_n 2
    refine step_cmp_invert_erased (pred' := .ule) rfl ?_
    prog_pure_n 1
    refine step_nil_erased ?_; clean_term
    refine step_condBr_true_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
              bv64_ule_ofNat 0 mem (by omega) (by omega), decide_eq_true_eq]; omega) rfl ?_
    clean_blk_args
    have hmatch_pos : hasSubsliceAt needle hay pos = true := by
      rw [hasSubsliceAt_iff]
      refine ⟨by omega, fun j hj => ?_⟩
      have h := hSuffix j (Nat.zero_le j) hj
      rw [byteAt_eq_getElem (by omega), byteAt_eq_getElem hj] at h
      exact h
    have hfind : findSubsliceIdx? needle hay = some pos :=
      (findSubsliceIdx?_eq_some_iff needle hay pos).mpr ⟨hmatch_pos, hno_before⟩
    have hret : hayPtr + BitVec.ofNat 64 pos = strstrPtr hayPtr needle hay := by
      simp [strstrPtr, hfind]
    have hrec := twoway_reclaim_stack_init16 ab hab (BitVec.ofNat 64 s - 1#64) (BitVec.ofNat 64 mem0) bs tbl htbl
    refine Entails.trans ?_ (twoway_blk45_ret pl cfg onExit ab hayPtr needlePtr
      (hayPtr + BitVec.ofNat 64 pos) dqHay dqNeedle hay hayTail needle needleTail hret)
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.refl (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))) hrec) (by sep_perm))
  | succ k' ih =>
    intro hks hSuffix
    prog_enter; clean_ops
    prog_pure_n 2
    refine step_cmp_invert_erased (pred' := .ule) rfl ?_
    prog_pure_n 1
    refine step_nil_erased ?_; clean_term
    by_cases hle : k' + 1 ≤ mem
    · refine step_condBr_true_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [bv64_ule_ofNat (k' + 1) mem (by omega) (by omega), decide_eq_true_eq]; exact hle) rfl ?_
      clean_blk_args
      have hmatch_pos : hasSubsliceAt needle hay pos = true := by
        rw [hasSubsliceAt_iff]
        refine ⟨by omega, fun j hj => ?_⟩
        have h : byteAt hay (pos + j) = byteAt needle j := by
          by_cases hjk : j < k' + 1
          · exact hmem_match j (by omega)
          · exact hSuffix j (by omega) hj
        rw [byteAt_eq_getElem (by omega), byteAt_eq_getElem hj] at h
        exact h
      have hfind : findSubsliceIdx? needle hay = some pos :=
        (findSubsliceIdx?_eq_some_iff needle hay pos).mpr ⟨hmatch_pos, hno_before⟩
      have hret : hayPtr + BitVec.ofNat 64 pos = strstrPtr hayPtr needle hay := by
        simp [strstrPtr, hfind]
      have hrec := twoway_reclaim_stack_init16 ab hab (BitVec.ofNat 64 s - 1#64) (BitVec.ofNat 64 mem0) bs tbl htbl
      refine Entails.trans ?_ (twoway_blk45_ret pl cfg onExit ab hayPtr needlePtr
        (hayPtr + BitVec.ofNat 64 pos) dqHay dqNeedle hay hayTail needle needleTail hret)
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono (Entails.refl (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))) hrec) (by sep_perm))
    · refine step_condBr_false_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [bv64_ule_ofNat (k' + 1) mem (by omega) (by omega), decide_eq_false hle]) rfl ?_
      clean_blk_args
      have hk_sub1 : BitVec.ofNat 64 (k' + 1) - 1#64 = BitVec.ofNat 64 k' := by
        rw [bv64_sub_ofNat (k' + 1) 1 (by omega) (by omega)]; rfl
      have hnb_eq : (needle ++ 0#8 :: needleTail)[k']'(by simp; omega) = byteAt needle k' := by
        rw [List.getElem_append_left (by omega)]; exact (byteAt_eq_getElem (by omega)).symm
      have hhb_eq : (hay ++ 0#8 :: hayTail)[pos + k']'(by simp; omega) = byteAt hay (pos + k') := by
        rw [List.getElem_append_left (by omega)]; exact (byteAt_eq_getElem (by omega)).symm
      prog_enter; clean_ops
      prog_pure_n 1
      refine load_u8_at (base := needlePtr) (dq := dqNeedle)
        (bs := needle ++ 0#8 :: needleTail) (off := k')
        (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
          bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
          ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [hk_sub1])
        (by simp; omega) ?_
      prog_pure_n 1
      refine load_u8_at (base := hayPtr) (dq := dqHay)
        (bs := hay ++ 0#8 :: hayTail) (off := pos + k')
        (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
          bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [hk_sub1, BitVec.add_assoc, bv64_add_ofNat])
        (by simp; omega) ?_
      prog_pure_n 3
      refine step_nil_erased ?_; clean_term
      by_cases hmatch : byteAt hay (pos + k') = byteAt needle k'
      · refine step_condBr_true_erased
          (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
              rw [hnb_eq, hhb_eq, bv8_zext32_beq, hmatch, beq_self_eq_true]) rfl ?_
        clean_blk_args
        have hSuffix' : ∀ j, k' ≤ j → j < needle.length → byteAt hay (pos + j) = byteAt needle j := by
          intro j hj1 hj2
          by_cases hjk : j = k'
          · subst hjk; exact hmatch
          · exact hSuffix j (by omega) hj2
        refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
          (by rw [hk_sub1]) (ih (by omega) hSuffix')
      · refine step_condBr_false_erased
          (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
              rw [hnb_eq, hhb_eq, bv8_zext32_beq, beq_eq_false_iff_ne]
              intro heq; exact hmatch heq.symm) rfl ?_
        clean_blk_args
        prog_enter; clean_ops
        prog_pure_n 2
        refine load_u64_at (a := ab 0 + 8#64) (dq := .full) (v := BitVec.ofNat 64 mem0)
          (F := ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
            bytesetPtsTo (ab 0 + 16#64) bs ∗ shiftTableAt (ab 0 + 48#64) 0 tbl ∗
            ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
          (Entails.antisymm (by sep_perm) (by sep_perm)) rfl ?_
        refine step_nil_erased ?_; clean_term
        refine step_br_erased rfl ?_; clean_blk_args
        have hNoZero : hasSubsliceAt needle hay pos = false := by
          cases h : hasSubsliceAt needle hay pos with
          | false => rfl
          | true =>
            exfalso
            have ⟨_, hall⟩ := (hasSubsliceAt_iff needle hay pos).mp h
            have heq := hall k' (by omega)
            rw [← byteAt_eq_getElem (by omega), ← byteAt_eq_getElem (by omega)] at heq
            exact hmatch heq
        rcases hCrit with ⟨hmem0_eq, hpStep_eq, hs_lt_p, hgp⟩ | ⟨hmem0_eq, hpStep_eq, hNotPer⟩
        · have hno_next : ∀ j, j < pos + pStep → hasSubsliceAt needle hay j = false := by
            intro j hj
            by_cases hjp : j < pos
            · exact hno_before j hjp
            · have hres := twoway_periodic_left_mismatch_no_match hPost1 hPost2 hwin hRightAll hNoZero
                (j - pos) (by omega)
              have hidx : pos + (j - pos) = j := by omega
              rw [hidx] at hres; exact hres
          have hmem_next : ∀ j, j < mem0 → byteAt hay (pos + pStep + j) = byteAt needle j := by
            intro j hj
            have hidx : pos + pStep + j = pos + (pBase + j) := by omega
            rw [hidx, hRightAll (pBase + j) (by omega) (by omega)]
            have hgp' := hgp j (by omega)
            have hcomm : j + pBase = pBase + j := by omega
            rw [hcomm] at hgp'
            exact hgp'.symm
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            (by rw [BitVec.add_assoc, bv64_add_ofNat]) ?_
          exact hCont30 (pos + pStep) mem0 (by omega) (by omega) hno_next
            (Or.inr ⟨hmem0_eq, hs_lt_p, by omega, hgp, hmem_next⟩)
        · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => hNotPer (fun j hj => by omega)
          have hno_next : ∀ j, j < pos + pStep → hasSubsliceAt needle hay j = false := by
            intro j hj
            by_cases hjp : j < pos
            · exact hno_before j hjp
            · have hres := twoway_nonperiodic_left_mismatch_no_match hPost1 hPost2 hs_eq_max hwin hNotPer
                hRightAll hNoZero (j - pos) (by omega)
              have hidx : pos + (j - pos) = j := by omega
              rw [hidx] at hres; exact hres
          refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
            (by rw [BitVec.add_assoc, bv64_add_ofNat]) ?_
          exact hCont30 (pos + pStep) mem0 (by omega) (by omega) hno_next (Or.inl hmem0_eq)

/-- Full Phase 4 main search loop (`blk 30`) by strong induction on `hay.length - pos`. -/
private theorem twoway_phase4_loop (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hab : AllocaBounds extraTwowayStrstr_l2.allocas ab)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hhay_nz : hayPtr ≠ 0#64)
    (hhay0 : 0#8 ∉ hay) (h0n : 0#8 ∉ needle)
    (hhay64 : hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64)
    (hgrow_tail : (needle.length ||| 63) ≤ 1 + hayTail.length)
    (hnee_pos : 1 ≤ needle.length)
    (hnee_lt : needle.length + 2 < 2 ^ 64)
    (bs : Fin 4 → BitVec 64) (tbl : List (Option (BitVec 64)))
    (hTbl : Phase1TableInv needle needle.length bs tbl)
    (s1 p1 s2 p2 s pBase pStep mem0 : Nat)
    (hPost1 : MaxSuffixPost (fun a b => a.toNat < b.toNat) needle s1 p1)
    (hPost2 : MaxSuffixPost (fun a b => b.toNat < a.toNat) needle s2 p2)
    (hs_eq_max : s = max s1 s2)
    (hwin : (s = s1 ∧ pBase = p1) ∨ (s = s2 ∧ pBase = p2))
    (hCrit : (mem0 = needle.length - pBase ∧ pStep = pBase ∧ s < pBase ∧ IsGlobalPeriod needle pBase) ∨
      (mem0 = 0 ∧ pStep = max (needle.length - s) (s - 1) + 1 ∧
        ¬ ∀ j, j < s → byteAt needle j = byteAt needle (pBase + j))) :
    ∀ (bound pos zPos mem : Nat),
      hay.length - pos ≤ bound →
      pos ≤ zPos → zPos ≤ hay.length →
      (∀ j, j < pos → hasSubsliceAt needle hay j = false) →
      (mem = 0 ∨ (mem = needle.length - pBase ∧ s < pBase ∧ pBase ≤ needle.length ∧
        IsGlobalPeriod needle pBase ∧ ∀ j, j < mem → byteAt hay (pos + j) = byteAt needle j)) →
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
        bytesetPtsTo (ab 0 + 16#64) bs ∗
        shiftTableAt (ab 0 + 48#64) 0 tbl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
        30 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
            .int .w64 (hayPtr + BitVec.ofNat 64 zPos), .int .w64 (ab 0 + 16#64),
            .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
            .int .w64 (hayPtr + BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 s),
            .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 (BitVec.ofNat 64 mem)] := by
  have hs_lt : s < needle.length := by
    have := hPost1.hs_lt; have := hPost2.hs_lt; omega
  intro bound
  induction bound with
  | zero =>
    intro pos zPos mem hbd hpos_z hz_le hno_before hmem_inv
    refine twoway_memchr_step pl cfg onExit ab hab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail
      hhay_nz hhay0 hhay64 hgrow_tail hnee_pos hnee_lt bs tbl hTbl.htbl_len s pStep mem0 pos zPos mem
      hpos_z hz_le hno_before (fun zPos' h1 h2 => by omega)
  | succ bound' ih =>
    intro pos zPos mem hbd hpos_z hz_le hno_before hmem_inv
    refine twoway_memchr_step pl cfg onExit ab hab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail
      hhay_nz hhay0 hhay64 hgrow_tail hnee_pos hnee_lt bs tbl hTbl.htbl_len s pStep mem0 pos zPos mem
      hpos_z hz_le hno_before fun zPos' hpos_z' hz_le' => ?_
    have hmem_lt : mem < needle.length := by
      rcases hmem_inv with rfl | ⟨rfl, _, _, _, _⟩ <;> omega
    have hmem_match : ∀ j, j < mem → byteAt hay (pos + j) = byteAt needle j := by
      rcases hmem_inv with rfl | ⟨_, _, _, _, hm⟩
      · intro j hj; omega
      · exact hm
    have hNext30 : ∀ pos' mem', pos < pos' → pos' ≤ zPos' →
        (∀ j, j < pos' → hasSubsliceAt needle hay j = false) →
        (mem' = 0 ∨ (mem' = needle.length - pBase ∧ s < pBase ∧ pBase ≤ needle.length ∧
          IsGlobalPeriod needle pBase ∧ ∀ j, j < mem' → byteAt hay (pos' + j) = byteAt needle j)) →
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 s - 1#64) ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 mem0) ∗
          bytesetPtsTo (ab 0 + 16#64) bs ∗
          shiftTableAt (ab 0 + 48#64) 0 tbl ∗
          ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
        (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
          30 [.int .w64 (BitVec.ofNat 64 needle.length), .int .w64 needlePtr,
              .int .w64 (hayPtr + BitVec.ofNat 64 zPos'), .int .w64 (ab 0 + 16#64),
              .int .w64 (ab 0 + 48#64), .int .w64 (BitVec.ofNat 64 pStep),
              .int .w64 (hayPtr + BitVec.ofNat 64 pos'), .int .w64 (BitVec.ofNat 64 s),
              .int .w64 (BitVec.ofNat 64 needle.length ||| 63#64), .int .w64 (BitVec.ofNat 64 mem')] :=
      fun pos' mem' hgt hle hno' hm' =>
        ih pos' zPos' mem' (by omega) hle hz_le' hno' hm'
    refine twoway_blk31_step pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail
      hnee_pos hnee_lt bs tbl hTbl s pBase pStep mem0 pos zPos' mem hpos_z' hz_le' hs_lt hno_before hmem_inv
      (fun pos' mem' hgt hle hno' hm0 => hNext30 pos' mem' hgt hle hno' (Or.inl hm0)) ?_
    refine twoway_right_scan pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail
      h0n bs tbl s1 p1 s2 p2 s pStep mem0 pos zPos' mem hPost1 hPost2 hs_eq_max hpos_z' hz_le' hno_before
      (fun pos' mem' hgt hle hno' hm0 => hNext30 pos' mem' hgt hle hno' (Or.inl hm0))
      (fun hRightAll =>
        twoway_left_scan pl cfg onExit ab hab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail
          hnee_lt bs tbl hTbl.htbl_len s1 p1 s2 p2 s pBase pStep mem0 pos zPos' mem hPost1 hPost2
          hs_eq_max hwin hCrit hpos_z' hz_le' hno_before hmem_lt hmem_match hRightAll hNext30
          s (Nat.le_refl s) hRightAll)
      (needle.length - max s mem) (max s mem) rfl (Nat.le_max_left s mem) (by omega)
      (fun j hj1 hj2 => hmem_match j (by omega))

private theorem ptsTo_extract_va_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R Q : SepProp} (hne : bs ≠ [])
    (h : addr.toNat + bs.length ≤ Arm64.USER_VA_LIMIT → (ptsTo addr dq bs ∗ R) ⊢ Q) :
    (ptsTo addr dq bs ∗ R) ⊢ Q := by
  have h1 : ptsTo addr dq bs ⊢ (⌜addr.toNat + bs.length ≤ Arm64.USER_VA_LIMIT⌝ ∗ ptsTo addr dq bs) := by
    rw [← AtomSep.pers_and_eq_sepConj]
    exact AtomSep.sepAnd_intro (AtomSep.ptsTo_va_bound hne) (Entails.refl _)
  refine Entails.trans (sepConj_mono h1 (Entails.refl R)) ?_
  rw [AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left h

private theorem load_w128_slice_at {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hPull : P = (ptsTo base dq bs ∗ F))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + (MemW.w128).bytes ≤ bs.length)
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit rest (Val.decodeLE .w128 ((bs.drop off).take (MemW.w128).bytes) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.load .w128 addrVar :: rest) env k :=
  wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    hPull hAddr hBound hCont

private theorem store_w128_uninit_at {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {v : Val} {F : SepProp}
    (hPull : P = (ptsToUninit a 16 ∗ F))
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = v)
    (hCont : (ptsTo a .full (Val.encodeLE .w128 v) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit rest env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.store .w128 addrVar valVar :: rest) env k :=
  wpOps_store_uninit_exact_pulled_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    hPull hAddr hVal hCont

private theorem ptsTo_replicate16_zero_eq_u64 (a : BitVec 64) :
    ptsTo a .full (List.replicate 16 0#8) =
      (ptsToU64 a .full 0#64 ∗ ptsToU64 (a + 8#64) .full 0#64) := by
  have hsp := AtomSep.ptsTo_split_at (addr := a) (dq := .full) (bs := List.replicate 16 0#8) (n := 8)
    (by decide) (by decide)
  have htake : (List.replicate 16 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by decide
  have hdrop : (List.replicate 16 (0#8 : BitVec 8)).drop 8 = List.replicate 8 0#8 := by decide
  have hle8 : leBytes64 0#64 = List.replicate 8 0#8 := by decide
  rw [htake, hdrop] at hsp
  rw [hsp]
  simp only [ptsToU64, hle8]

/-- Complete `blk 0` -> `blk 46` machine proof of `twoway_strstr`. -/
private theorem twoway_blk0_wp (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8))
    (hhay_nz : hayPtr ≠ 0#64)
    (hhay0 : 0#8 ∉ hay) (h0n : 0#8 ∉ needle)
    (hnee_pos : 1 ≤ needle.length)
    (hgrow_tail : (needle.length ||| 63) ≤ 1 + hayTail.length)
    (hhay64 : hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64)
    (hnee64 : needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64) :
    (RODataAtomLoaded strstrRodataCanonAtom pl ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
      midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢
    (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail).wpBlk
      0 [.int .w64 hayPtr, .int .w64 needlePtr] := by
  refine Entails.trans (by sep_perm) (ptsTo_extract_va_bound (addr := needlePtr) (dq := dqNeedle)
    (bs := needle ++ 0#8 :: needleTail) (by simp) fun hnee_va => ?_)
  have hnee_lt : needle.length + 2 < 2 ^ 64 := by
    simp only [List.length_append, List.length_cons, Arm64.USER_VA_LIMIT] at hnee_va
    omega
  have hro_norel : strstrRodataCanonAtom.relocs = [] := by decide
  have hro_bytes : strstrRodataCanonAtom.bytes = List.replicate 32 0#8 := by decide
  have hro_len : strstrRodataCanonAtom.bytes.length = strstrRodataCanonAtom.size := by decide
  have hro_pts : RODataAtomLoaded strstrRodataCanonAtom pl ⊢
      ptsTo (pl.atomAddr strstrRodataCanonAtomId) .discarded (List.replicate 32 0#8) := by
    have h := AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := strstrRodataCanonAtom) (pl := pl)
      hro_norel hro_len
    rw [hro_bytes] at h
    exact h
  have hmid : midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab =
      (⌜(ab 0).toNat + 2096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 2096) := by
    have hall : extraTwowayStrstr_l2.allocas = [{ size := 2096, align := 16 }] := by decide
    rw [hall]; simp [midAllocaRes, midAllocaResAux]
  refine Entails.trans (by sep_perm :
      (ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
        RODataAtomLoaded strstrRodataCanonAtom pl ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢
      (RODataAtomLoaded strstrRodataCanonAtom pl ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab))
    (Entails.trans (sepConj_mono hro_pts (Entails.refl _)) ?_)
  conv => arg 1; rw [hmid]
  refine Entails.trans (by sep_perm :
      (ptsTo (pl.atomAddr strstrRodataCanonAtomId) .discarded (List.replicate 32 0#8) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        (⌜(ab 0).toNat + 2096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 2096)) ⊢
      (⌜(ab 0).toNat + 2096 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr strstrRodataCanonAtomId) .discarded (List.replicate 32 0#8) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsToUninit (ab 0) 2096))
    (pure_sepConj_elim_left fun hab0 => ?_)
  have hab : AllocaBounds extraTwowayStrstr_l2.allocas ab := by
    intro id a hget
    have hall : extraTwowayStrstr_l2.allocas = [{ size := 2096, align := 16 }] := by decide
    rw [hall] at hget
    cases id with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; exact hab0
    | succ k => simp at hget
  have hsp1 : ptsToUninit (ab 0) 2096 = (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 2080) :=
    ptsToUninit_split (ab 0) 16 2080 (by decide)
  have hsp2 : ptsToUninit (ab 0 + 16#64) 2080 =
      (ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 16#64 + 16#64) 2064) :=
    ptsToUninit_split (ab 0 + 16#64) 16 2064 (by decide)
  have hsp3 : ptsToUninit (ab 0 + 16#64 + 16#64) 2064 =
      (ptsToUninit (ab 0 + 16#64 + 16#64) 16 ∗ ptsToUninit (ab 0 + 16#64 + 16#64 + 16#64) 2048) :=
    ptsToUninit_split (ab 0 + 16#64 + 16#64) 16 2048 (by decide)
  have h32 : ab 0 + 16#64 + 16#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h48 : ab 0 + 16#64 + 16#64 + 16#64 = ab 0 + 48#64 := by rw [h32, BitVec.add_assoc]; rfl
  have hsh_init : ptsToUninit (ab 0 + 48#64) 2048 =
      shiftTableAt (ab 0 + 48#64) 0 (List.replicate 256 none) := by
    have h := shiftTableAt_of_uninit (ab 0 + 48#64) 0 256 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at h
    exact h
  conv => arg 1; rw [hsp1, hsp2, hsp3, h48, h32, hsh_init]
  prog_enter; clean_ops
  prog_pure_n 3
  refine load_w128_slice_at
    (base := pl.atomAddr strstrRodataCanonAtomId) (dq := .discarded) (bs := List.replicate 32 0#8) (off := 0)
    (F := ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      shiftTableAt (ab 0 + 48#64) 0 (List.replicate 256 none))
    rfl
    (by change pl.atomAddr strstrRodataCanonAtomId = pl.atomAddr strstrRodataCanonAtomId + 0#64
        exact (BitVec.add_zero _).symm)
    (by decide) ?_
  prog_pure_n 2
  refine load_w128_slice_at
    (base := pl.atomAddr strstrRodataCanonAtomId) (dq := .discarded) (bs := List.replicate 32 0#8) (off := 16)
    (F := ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      shiftTableAt (ab 0 + 48#64) 0 (List.replicate 256 none))
    rfl rfl (by decide) ?_
  prog_pure_n 6
  have hdec0 : Val.decodeLE .w128 ((List.replicate 32 (0#8 : BitVec 8)).drop 0 |>.take (MemW.w128).bytes) = .v128 0#128 := by
    decide
  have hdec16 : Val.decodeLE .w128 ((List.replicate 32 (0#8 : BitVec 8)).drop 16 |>.take (MemW.w128).bytes) = .v128 0#128 := by
    decide
  have henc0 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide
  refine store_w128_uninit_at
    (a := ab 0 + 16#64) (v := .v128 0#128)
    (F := ptsTo (pl.atomAddr strstrRodataCanonAtomId) .discarded (List.replicate 32 0#8) ∗
      ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      shiftTableAt (ab 0 + 48#64) 0 (List.replicate 256 none) ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
    (Entails.antisymm (by sep_perm) (by sep_perm))
    rfl
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact hdec0) ?_
  prog_pure_n 2
  refine store_w128_uninit_at
    (a := ab 0 + 32#64) (v := .v128 0#128)
    (F := ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (pl.atomAddr strstrRodataCanonAtomId) .discarded (List.replicate 32 0#8) ∗
      ptsToUninit (ab 0) 16 ∗
      shiftTableAt (ab 0 + 48#64) 0 (List.replicate 256 none) ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
    (Entails.antisymm (by sep_perm) (by sep_perm))
    rfl
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact hdec16) ?_
  refine step_nil_erased ?_; clean_term
  refine step_br_erased rfl ?_; clean_blk_args
  have hbs0 : (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128))) =
      bytesetPtsTo (ab 0 + 16#64) (fun _ => 0#64) := by
    rw [henc0, ptsTo_replicate16_zero_eq_u64, ptsTo_replicate16_zero_eq_u64]
    have ha1 : ab 0 + 32#64 = ab 0 + 16#64 + 16#64 := h32.symm
    have ha2 : ab 0 + 32#64 + 8#64 = ab 0 + 16#64 + 24#64 := by rw [← h32, BitVec.add_assoc]; rfl
    rw [ha2, ha1]; unfold bytesetPtsTo
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  have hpack : (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (pl.atomAddr strstrRodataCanonAtomId) .discarded (List.replicate 32 0#8) ∗
      ptsToUninit (ab 0) 16 ∗
      shiftTableAt (ab 0 + 48#64) 0 (List.replicate 256 none) ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (ptsToUninit (ab 0) 16 ∗
        bytesetPtsTo (ab 0 + 16#64) (fun _ => 0#64) ∗
        shiftTableAt (ab 0 + 48#64) 0 (List.replicate 256 none) ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) := by
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (pl.atomAddr strstrRodataCanonAtomId) .discarded (List.replicate 32 0#8) ∗
          (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
           ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128))) ∗
          ptsToUninit (ab 0) 16 ∗ shiftTableAt (ab 0 + 48#64) 0 (List.replicate 256 none) ∗
          ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))) ?_
    refine Entails.trans (sepConj_mono
      (AtomSep.affine_elim (ptsTo (pl.atomAddr strstrRodataCanonAtomId) .discarded (List.replicate 32 0#8)))
      (Entails.refl _)) ?_
    rw [AtomSep.emp_sepConj, hbs0]
    sep_perm
  refine Entails.trans hpack ?_
  -- Chain Phase 1 -> Phase 2 -> Phase 3 -> Critical Bridge -> Phase 4!
  refine twoway_phase1_loop pl cfg onExit ab hab hayPtr needlePtr dqHay dqNeedle
    hay hayTail needle needleTail hhay0 h0n
    (fun bs tbl hTbl hlen_le => ?_)
    needle.length 0 (fun _ => 0#64) (List.replicate 256 none)
    rfl (Nat.zero_le _) (Nat.zero_le _) (phase1TableInv_init needle)
  refine twoway_phase2_loop pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle
    hay hayTail needle needleTail hnee_lt bs tbl
    (fun s1 p1 hPost1 => ?_)
    (2 * needle.length) 0 1 1 1 (by omega)
    (maxSuffixInv_init hnee_pos)
  refine twoway_phase3_loop pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle
    hay hayTail needle needleTail hnee_lt bs tbl s1 p1
    (fun s2 p2 hPost2 => ?_)
    (2 * needle.length) 0 1 1 1 (by omega)
    (maxSuffixInv_init hnee_pos)
  refine twoway_crit_bridge pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle
    hay hayTail needle needleTail hnee64 hnee_lt bs tbl s1 p1 s2 p2 hPost1 hPost2
    fun s pBase pStep mem0 hs_eq_max hwin hCrit => ?_
  refine wpBlk_congr (twowayCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
    ?_ (twoway_phase4_loop pl cfg onExit ab hab hayPtr needlePtr dqHay dqNeedle
      hay hayTail needle needleTail hhay_nz hhay0 h0n hhay64 hgrow_tail hnee_pos hnee_lt
      bs tbl hTbl s1 p1 s2 p2 s pBase pStep mem0 hPost1 hPost2 hs_eq_max hwin hCrit
      hay.length 0 0 0 (Nat.le_refl _) (Nat.le_refl _) (Nat.zero_le _)
      (fun j hj => by omega) (Or.inl rfl))
  simp only [BitVec.add_zero]

private def twowayStackOf : SymId → Nat
  | 1 => 0
  | 2 => 0
  | 3 => 2192
  | _ => 0

private theorem twoway_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hMemcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs)) :
    Arm64ExtSound onExit ctx (twowayExt pl) twowayStackOf .sysv := by
  have hcc1 : extraTwowayStrstr_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hsig1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) 0 .sysv =
      some (CallSig.c 3 1 0 .sysv) := rfl
  have h0 : Arm64ExtSound onExit ctx (twowayBaseEnv pl) twowayStackOf .sysv := by
    intro s cId c sig sp hcalls; cases hcalls
  have h1 : Arm64ExtSound onExit ctx
      ((twowayBaseEnv pl).withCallFam 1 1 (fun x : BitVec 64 × BitVec 64 × Dfrac × Dfrac × List (BitVec 8) × List (BitVec 8) =>
        memcmpV4Spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2))
      twowayStackOf .sysv := by
    refine arm64ExtSound_withCallFam h0 hcc1 hsig1 fun ⟨p1, p2, dq1, dq2, bs1, bs2⟩ => ?_
    refine fnSpecAt_of_abiCallOk_conseq (abi := memcmpSpec p1 p2 dq1 dq2 bs1 bs2)
      (Nat.le_refl 0) ?_ ?_ (hMemcmp p1 p2 dq1 dq2 bs1 bs2)
    · intro rb
      have hargs : List.map abiValToValExact ((CallSig.c 3 1 0 .sysv).readArgs rb) =
          [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
      dsimp only [V4CallSpec.toCallSpec, memcmpV4Spec, memcmpSpec]
      rw [hargs]
      refine pure_sepConj_elim_left fun ⟨heq, hlen, hp1, hp2, hlt⟩ => ?_
      have ⟨hx0, hx1, hx2⟩ : rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2 = BitVec.ofNat 64 bs1.length := by
        simpa using heq
      refine pure_sepConj_intro_left ⟨hx0, hx1, ?_, hlen, hp1, hp2⟩ (Entails.refl _)
      rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · intro rb rb' _
      have hrets : List.map abiValToValExact ((CallSig.c 3 1 0 .sysv).readRets rb') =
          [.int .w64 rb'.x0] := rfl
      dsimp only [V4CallSpec.toCallSpec, memcmpV4Spec, memcmpSpec]
      rw [hrets]
      refine pure_sepConj_elim_left fun hret => ?_
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb'.x0)
      exact pure_sepConj_intro_left ⟨rfl, hret⟩ (Entails.refl _)
  have hMemchrC : ∀ (ptr c : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memchr") ctx
        { stackNeed := 0
          pre := fun rb => ⌜rb.x1 = c⌝ ∗ (memchrSpec ptr dq bs).pre rb
          post := fun rb rb' => ⌜rb.x1 = c⌝ ∗ (memchrSpec ptr dq bs).post rb rb' } .sysv := by
    intro ptr c dq bs
    rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    refine Reaches.conseq (by sep_perm :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜rb.x1 = c⌝ ∗ (memchrSpec ptr dq bs).pre rb) ⊢
        (⌜rb.x1 = c⌝ ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (memchrSpec ptr dq bs).pre rb))
      (fun _ => Entails.refl _)
      (AtomSep.Reaches.pure_left fun hxc => ?_)
    have h := (AbiCallOk.def_iff.mp (hMemchr ptr dq bs)) rb cap hsp hcap
    refine Reaches.conseq (Entails.refl _) (fun pc' => sepConj_mono_right _ (AtomSep.sepExists_elim fun rb' => ?_)) h
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hxc (Entails.refl _))))
  refine arm64ExtSound_withCallFam h1 hcc1 hsig1 fun ⟨ptr, c, dq, bs⟩ => ?_
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl 0) ?_ ?_ (hMemchrC ptr c dq bs)
  · intro rb
    have hargs : List.map abiValToValExact ((CallSig.c 3 1 0 .sysv).readArgs rb) =
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
    dsimp only [V4CallSpec.toCallSpec, memchrV4Spec, memchrSpec]
    rw [hargs]
    refine pure_sepConj_elim_left fun ⟨heq, hptr, hlt⟩ => ?_
    have ⟨hx0, hx1, hx2⟩ : rb.x0 = ptr ∧ rb.x1 = c ∧ rb.x2 = BitVec.ofNat 64 bs.length := by
      simpa using heq
    refine pure_sepConj_intro_left hx1 (pure_sepConj_intro_left ⟨hx0, ?_, hptr⟩ (Entails.refl _))
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · intro rb rb' _
    have hrets : List.map abiValToValExact ((CallSig.c 3 1 0 .sysv).readRets rb') =
        [.int .w64 rb'.x0] := rfl
    dsimp only [V4CallSpec.toCallSpec, memchrV4Spec, memchrSpec]
    rw [hrets]
    refine pure_sepConj_elim_left fun hxc => pure_sepConj_elim_left fun hret => ?_
    rw [hxc] at hret
    exact pure_sepConj_intro_left (congrArg (fun x => [Val.int .w64 x]) hret) (Entails.refl _)

private theorem twoway_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded twowayStrstrCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded twowayStrstrCanonAtom pl)
    (hMemcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs)) :
    Arm64ProgLinked onExit ctx twowayProg (twowayExt pl) twowayStackOf .sysv := by
  have hExt := twoway_ext_sound hMemcmp hMemchr
  have hcc0 : (twowayExt pl).callConvs.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by
    show extraTwowayStrstr_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false); decide
  refine arm64ProgLinked_single hExt hcc0 fun envCtx hSym hInd hCc hCalls => ?_
  have hLower := extraTwowayStrstr_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
    hCode hVen (fun _ _ => Nat.le_refl 0)
    (fun desc calleeCc sig spec hmem hlk hsig hcall => by
      simp only [extraTwowayStrstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hres := hCalls 1 1 calleeCc sig spec hlk hsig hcall
        simpa [twowayExt, twowayBaseEnv, twowaySymAddr, Arm64EnvCtx.withCallFam,
          LinkPlacement.resolveTarget] using hres
      · refine ⟨rfl, ?_⟩
        have hres := hCalls 2 1 calleeCc sig spec hlk hsig hcall
        simpa [twowayExt, twowayBaseEnv, twowaySymAddr, Arm64EnvCtx.withCallFam,
          LinkPlacement.resolveTarget] using hres)
    (by
      intro d hd
      simp only [extraTwowayStrstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      simp [hSym, twowayExt, twowayBaseEnv, twowaySymAddr, Arm64EnvCtx.withCallFam,
        LinkPlacement.resolveTarget])
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hR⟩ := hLower tp rb cap post tailPost hsp (by
    have hf : extraTwowayStrstr_hints.frameSize + 0 = 2192 := by decide
    rw [hf]; exact hcap)
  exact ⟨ab, hR⟩

/-- Canonical `CodeAtomLoaded` verification of `twoway_strstr` (`stackNeed := 2192`). -/
private theorem twowayStrstr_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded twowayStrstrCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded twowayStrstrCanonAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded strstrRodataCanonAtom pl)
    (hMemcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs))
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr twowayStrstrCanonAtomId) ctx
      (twowayStrstrSpec hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  have hLinked := twoway_prog_linked hCode hVen hMemcmp hMemchr
  have hcc0 : (twowayExt pl).callConvs.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by
    show extraTwowayStrstr_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false); decide
  change AbiCallOk onExit ((twowayExt pl).symAddr 3) ctx _ .sysv
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) hLinked hcc0 (Nat.le_refl 2192)
    (fun xs =>
      ⌜xs = [hayPtr, needlePtr] ∧
        hayPtr ≠ 0#64 ∧
        0#8 ∉ hay ∧ 0#8 ∉ needle ∧
        1 ≤ needle.length ∧
        (needle.length ||| 63) ≤ 1 + hayTail.length ∧
        hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
        needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
    (fun _ rs =>
      ⌜rs = [strstrPtr hayPtr needle hay]⌝ ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))
    (fun rb => by
      simp only [twowayStrstrSpec, aapcs64GprVals, List.cons.injEq, and_true]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hrest⟩ => ?_
      exact pure_sepConj_intro_left ⟨⟨hx0, hx1⟩, hrest⟩ (Entails.refl _))
    (fun rb rb' => by
      simp only [twowayStrstrSpec, aapcs64GprVals, List.cons.injEq, and_true]
      exact Entails.refl _)
    (fun xs hlen => ?_)
  refine Entails.trans (by sep_perm :
      (ctx ∗
        ⌜xs = [hayPtr, needlePtr] ∧
          hayPtr ≠ 0#64 ∧
          0#8 ∉ hay ∧ 0#8 ∉ needle ∧
          1 ≤ needle.length ∧
          (needle.length ||| 63) ≤ 1 + hayTail.length ∧
          hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
          needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ⊢
      (⌜xs = [hayPtr, needlePtr] ∧
          hayPtr ≠ 0#64 ∧
          0#8 ∉ hay ∧ 0#8 ∉ needle ∧
          1 ≤ needle.length ∧
          (needle.length ||| 63) ≤ 1 + hayTail.length ∧
          hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
          needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
        ctx ∗
        ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
        ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)))
    (pure_sepConj_elim_left
      fun ⟨hxs, hhay_nz, hhay0, h0n, hnee_pos, hgrow_tail, hhay64, hnee64⟩ => ?_)
  subst hxs
  refine wpProgCall_enter (A := arm64V4Arch) (sym := 3) (cc := 0)
    (mf := { fn := extraTwowayStrstr_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  have hwp := twoway_blk0_wp pl { tlsBase := 0#64 } (fun o _ => onExit o) ab
    hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail
    hhay_nz hhay0 h0n hnee_pos hgrow_tail hhay64 hnee64
  change ((ctx ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)) ∗
      midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢ _
  refine Entails.trans (by
      refine Entails.trans (by sep_perm :
          _ ⊢ (ctx ∗ ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
            ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
            midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab))
        (sepConj_mono hRodata (Entails.refl _))) ?_
  refine Entails.trans hwp ?_
  change wpFnTerm (progArch arm64V4Arch .erased twowayProg (twowayExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (twowayExt pl) { tlsBase := 0#64 } extraTwowayStrstr_l2 ab _ _ (fun o _ => onExit o) _ ⊢ _
  refine wpFnTerm_of_call_imp arm64V4Arch .erased (fun _ _ _ _ => Entails.refl _)
    (twowayExt pl) { tlsBase := 0#64 } extraTwowayStrstr_l2 ab (fun o _ => onExit o)
    (fun rets => ?_) (fun rets => ?_) _
  · dsimp only [twowayCtx, twowayPost]
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    refine Entails.trans (by sep_perm :
        (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
          |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢
        (|==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab ∗
          (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
           ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))))
      (Entails.trans (bupd_sep_pair (Entails.refl _)
        (bupd_intro (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)))) (bupd_mono ?_))
    simp only [Bridges.matchGprList]
    refine sepConj_mono (Entails.refl _) (pure_sepConj_intro_left trivial (Entails.refl _))
  · dsimp only [twowayCtx, twowayPost]
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    refine Entails.trans (by sep_perm :
        (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) ∗
          |==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab) ⊢
        (|==> midAllocaRes arm64V4Arch.logic extraTwowayStrstr_l2.allocas ab ∗
          (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
           ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail))))
      (Entails.trans (bupd_sep_pair (Entails.refl _)
        (bupd_intro (ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
          ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)))) (bupd_mono ?_))
    simp only [Bridges.matchGprList]
    refine sepConj_mono (Entails.refl _) (pure_sepConj_intro_left trivial (Entails.refl _))

end MachineProof

public section

/-- Template-remapped `CodeAtomLoaded` verification of `twoway_strstr` (`stackNeed := 2192`)
    for any `twowayAtom`/`rodataAtom` matching `twowayStrstrCanonAtom`/`strstrRodataCanonAtom`
    under `idMap`. -/
public theorem twowayStrstr_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {idMap : AtomId → AtomId} {twowayAtom : CodeAtom} {rodataAtom : ObjDataAtom}
    (hMatchTwoway : matchesCodeAtomTemplate idMap twowayStrstrCanonAtom twowayAtom = true)
    (hMatchRodata : matchesRODataAtomTemplate idMap strstrRodataCanonAtom rodataAtom = true)
    (hCode : ctx ⊢ CodeAtomLoaded twowayAtom pl)
    (hNoVen : ∀ off, pl.veneerAt twowayAtom.id off = none)
    (hRodata : ctx ⊢ RODataAtomLoaded rodataAtom pl)
    (hMemcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs))
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr twowayAtom.id) ctx
      (twowayStrstrSpec hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  let pl' := remapAtomPlacement idMap pl
  have hAddr : pl'.atomAddr twowayStrstrCanonAtomId = pl.atomAddr twowayAtom.id :=
    remapAtomPlacement_atomAddr hMatchTwoway
  have hCode' : ctx ⊢ CodeAtomLoaded twowayStrstrCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatchTwoway)
  have hRodata' : ctx ⊢ RODataAtomLoaded strstrRodataCanonAtom pl' :=
    Entails.trans hRodata (roDataAtomLoaded_of_matchesRODataAtomTemplate hMatchRodata)
  have hVen' : ctx ⊢ AtomVeneersLoaded twowayStrstrCanonAtom pl' :=
    Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers fun off => by
        rw [remapAtomPlacement_veneerAt hMatchTwoway off]; exact hNoVen off)
  rw [← hAddr]
  exact twowayStrstr_canon_ok hCode' hVen' hRodata' hMemcmp hMemchr
    hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail

end

end VerifiedLibraries.MuslRust.Extra
