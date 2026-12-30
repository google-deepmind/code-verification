/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9

/-!
# Base-`10^9` Right-Shift Scaling & Truncation Relative-Error Bounds (`VerifiedLibraries.Musl.Pure.FmtFp`)

Exact value invariant for `shrInner` and tight relative-error / non-overestimation bounds for
`shrLoop false`:
- `shrInner_spec`: `(limbVal ls' * 10^9 + cOut) * 2^sh = carry * (10^9)^n * 2^sh + limbVal ls * 10^9`.
- `shrLoop_nonF_spec`: truncation at `dCap ≥ 2` limbs never overestimates the exact dyadic value,
  and has total relative error strictly bounded by `steps / (10^9)^(dCap - 1)` where
  `steps = (negE2 + 8) / 9`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-- Single inner left-to-right pass of `fmt_fp`'s right-shift loop. -/
@[expose] def shrInner (sh : Nat) (carry : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) × BitVec 32
  | [] => ([], carry)
  | l :: ls =>
    let mask : Nat := 2 ^ sh - 1
    let k : Nat := BASE / 2 ^ sh
    let rem : Nat := l.toNat &&& mask
    let newL : BitVec 32 := BitVec.ofNat 32 (l.toNat / 2 ^ sh + carry.toNat)
    let carry' : BitVec 32 := BitVec.ofNat 32 (rem * k)
    let (ls', cOut) := shrInner sh carry' ls
    (newL :: ls', cOut)

theorem shrInner_length (sh : Nat) (c : BitVec 32) (ls : List (BitVec 32)) :
    (shrInner sh c ls).1.length = ls.length := by
  induction ls generalizing c with
  | nil => rfl
  | cons _ _ ih => simp [shrInner, ih]

private theorem base_div_pow2_mul (sh : Nat) (hsh : sh ≤ 9) :
    (BASE / 2 ^ sh) * 2 ^ sh = BASE := by
  have h : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 3 ∨ sh = 4 ∨
      sh = 5 ∨ sh = 6 ∨ sh = 7 ∨ sh = 8 ∨ sh = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem base_div_pow2_pos (sh : Nat) (hsh : sh ≤ 9) :
    0 < BASE / 2 ^ sh := by
  have h : sh = 0 ∨ sh = 1 ∨ sh = 2 ∨ sh = 3 ∨ sh = 4 ∨
      sh = 5 ∨ sh = 6 ∨ sh = 7 ∨ sh = 8 ∨ sh = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem and_pow2_sub_one (n sh : Nat) : n &&& (2 ^ sh - 1) = n % 2 ^ sh :=
  Nat.and_two_pow_sub_one_eq_mod n sh

theorem shrInner_spec (sh : Nat) (hsh : sh ≤ 9) (carry : BitVec 32) (ls : List (BitVec 32))
    (hc_mul : carry.toNat + BASE / 2 ^ sh ≤ BASE)
    (hc_dvd : carry.toNat % (BASE / 2 ^ sh) = 0)
    (hlt : LimbsLtBase ls) :
    LimbsLtBase (shrInner sh carry ls).1 ∧
    (shrInner sh carry ls).2.toNat < BASE ∧
    (shrInner sh carry ls).2.toNat % (BASE / 2 ^ sh) = 0 ∧
    (limbVal (shrInner sh carry ls).1 * BASE + (shrInner sh carry ls).2.toNat) * 2 ^ sh =
      carry.toNat * BASE ^ ls.length * 2 ^ sh + limbVal ls * BASE := by
  induction ls generalizing carry with
  | nil =>
    have hk_pos : 0 < BASE / 2 ^ sh := base_div_pow2_pos sh hsh
    refine ⟨fun _ hx => by simp [shrInner] at hx, ?_, hc_dvd, by simp [shrInner, limbVal]⟩
    simp only [shrInner]; omega
  | cons l ls ih =>
    have hl : l.toNat < BASE := hlt l (by simp)
    have hls : LimbsLtBase ls := fun x hx => hlt x (by simp [hx])
    have hk_mul : (BASE / 2 ^ sh) * 2 ^ sh = BASE := base_div_pow2_mul sh hsh
    have hk_pos : 0 < BASE / 2 ^ sh := base_div_pow2_pos sh hsh
    have h2p : 0 < 2 ^ sh := Nat.pow_pos (by omega)
    have hrem_eq : l.toNat &&& (2 ^ sh - 1) = l.toNat % 2 ^ sh := and_pow2_sub_one l.toNat sh
    have hrem_lt : l.toNat % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ h2p
    have hdiv_lt : l.toNat / 2 ^ sh < BASE / 2 ^ sh := by
      rw [Nat.div_lt_iff_lt_mul h2p, hk_mul]; exact hl
    have hnewL_lt : l.toNat / 2 ^ sh + carry.toNat < BASE := by omega
    have hnewL_lt32 : l.toNat / 2 ^ sh + carry.toNat < 2 ^ 32 :=
      Nat.lt_trans hnewL_lt (by decide : BASE < 2 ^ 32)
    have hcarry'_le : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) + (BASE / 2 ^ sh) ≤ BASE := by
      have h1 : (l.toNat % 2 ^ sh + 1) * (BASE / 2 ^ sh) ≤ 2 ^ sh * (BASE / 2 ^ sh) :=
        Nat.mul_le_mul_right _ hrem_lt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ sh), hk_mul] at h1
      exact h1
    have hcarry'_lt32 : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) < 2 ^ 32 :=
      Nat.lt_trans (by omega : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) < BASE)
        (by decide : BASE < 2 ^ 32)
    have hcarry'_toNat :
        (BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))).toNat =
        (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) := by
      rw [hrem_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcarry'_lt32]
    have hrec := ih (BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh)))
      (by rw [hcarry'_toNat]; exact hcarry'_le)
      (by rw [hcarry'_toNat]; exact Nat.mul_mod_left _ _)
      hls
    rcases hrec with ⟨hlt', hcOut_lt, hcOut_dvd, hval'⟩
    have hnewL_toNat : (BitVec.ofNat 32 (l.toNat / 2 ^ sh + carry.toNat)).toNat =
        l.toNat / 2 ^ sh + carry.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewL_lt32]
    simp only [shrInner]
    refine ⟨?_, hcOut_lt, hcOut_dvd, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hnewL_toNat]; exact hnewL_lt
      · exact hlt' x hx
    · simp only [limbVal, shrInner_length, List.length_cons]
      rw [hnewL_toNat]
      have hcarry'_2sh :
          (BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))).toNat * 2 ^ sh =
          (l.toNat % 2 ^ sh) * BASE := by
        rw [hcarry'_toNat, Nat.mul_assoc, hk_mul]
      have hdivmod : l.toNat / 2 ^ sh * 2 ^ sh + l.toNat % 2 ^ sh = l.toNat := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod l.toNat (2 ^ sh)
      have hpow_succ : BASE ^ (ls.length + 1) = BASE ^ ls.length * BASE := Nat.pow_succ _ _
      let c' := BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))
      change (((l.toNat / 2 ^ sh + carry.toNat) * BASE ^ ls.length + limbVal (shrInner sh c' ls).1) * BASE +
              (shrInner sh c' ls).2.toNat) * 2 ^ sh =
             carry.toNat * BASE ^ (ls.length + 1) * 2 ^ sh + (l.toNat * BASE ^ ls.length + limbVal ls) * BASE
      calc
        (((l.toNat / 2 ^ sh + carry.toNat) * BASE ^ ls.length + limbVal (shrInner sh c' ls).1) * BASE +
          (shrInner sh c' ls).2.toNat) * 2 ^ sh
        _ = (l.toNat / 2 ^ sh + carry.toNat) * BASE ^ ls.length * BASE * 2 ^ sh +
            (limbVal (shrInner sh c' ls).1 * BASE + (shrInner sh c' ls).2.toNat) * 2 ^ sh := by
            rw [Nat.add_mul ((_ + _) * BASE), Nat.add_mul (_ * BASE ^ ls.length),
                Nat.add_mul (_ * BASE), Nat.add_mul (limbVal _ * BASE), Nat.add_assoc]
        _ = (l.toNat / 2 ^ sh + carry.toNat) * BASE ^ ls.length * BASE * 2 ^ sh +
            (c'.toNat * BASE ^ ls.length * 2 ^ sh + limbVal ls * BASE) := by
            rw [hval']
        _ = (l.toNat / 2 ^ sh * 2 ^ sh + carry.toNat * 2 ^ sh) * BASE ^ ls.length * BASE +
            (l.toNat % 2 ^ sh) * BASE ^ ls.length * BASE + limbVal ls * BASE := by
            have h1 : c'.toNat * BASE ^ ls.length * 2 ^ sh =
                (l.toNat % 2 ^ sh) * BASE ^ ls.length * BASE := by
              calc c'.toNat * BASE ^ ls.length * 2 ^ sh
                _ = (c'.toNat * 2 ^ sh) * BASE ^ ls.length := by ac_rfl
                _ = (l.toNat % 2 ^ sh) * BASE * BASE ^ ls.length := by rw [hcarry'_2sh]
                _ = (l.toNat % 2 ^ sh) * BASE ^ ls.length * BASE := by ac_rfl
            have h2 : (l.toNat / 2 ^ sh + carry.toNat) * BASE ^ ls.length * BASE * 2 ^ sh =
                (l.toNat / 2 ^ sh * 2 ^ sh + carry.toNat * 2 ^ sh) * BASE ^ ls.length * BASE := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
              have ha : l.toNat / 2 ^ sh * BASE ^ ls.length * BASE * 2 ^ sh =
                  l.toNat / 2 ^ sh * 2 ^ sh * BASE ^ ls.length * BASE := by ac_rfl
              have hb : carry.toNat * BASE ^ ls.length * BASE * 2 ^ sh =
                  carry.toNat * 2 ^ sh * BASE ^ ls.length * BASE := by ac_rfl
              rw [ha, hb]
            rw [h1, h2, Nat.add_assoc]
        _ = carry.toNat * BASE ^ (ls.length + 1) * 2 ^ sh +
            (l.toNat * BASE ^ ls.length + limbVal ls) * BASE := by
            rw [hpow_succ]
            have h4 : (l.toNat / 2 ^ sh * 2 ^ sh + carry.toNat * 2 ^ sh) * BASE ^ ls.length * BASE +
                (l.toNat % 2 ^ sh) * BASE ^ ls.length * BASE =
                ((l.toNat / 2 ^ sh * 2 ^ sh + l.toNat % 2 ^ sh) + carry.toNat * 2 ^ sh) *
                  BASE ^ ls.length * BASE := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
              omega
            rw [h4, hdivmod, Nat.add_mul, Nat.add_mul, Nat.add_mul]
            have h5 : carry.toNat * 2 ^ sh * BASE ^ ls.length * BASE =
                carry.toNat * (BASE ^ ls.length * BASE) * 2 ^ sh := by ac_rfl
            rw [h5]; omega

/-- Outer right-shift loop for `negE2 ≥ 0`. -/
@[expose] def shrLoop (isF : Bool) (rIdx dCap : Nat) :
    Nat → Nat → List (BitVec 32) → Nat × List (BitVec 32)
  | 0, aIdx, ls => (aIdx, ls)
  | negE2 + 1, aIdx, ls =>
    let nVal := negE2 + 1
    let sh := min 9 nVal
    let (ls1, carry) := shrInner sh 0#32 ls
    let (aIdx1, ls2) :=
      match ls1 with
      | h :: tl => if h == 0#32 then (aIdx + 1, tl) else (aIdx, h :: tl)
      | [] => (aIdx, [])
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let sIdx := if isF then rIdx else aIdx1
    let zIdx := aIdx1 + ls3.length
    let ls4 := if zIdx > sIdx + dCap then ls3.take (sIdx + dCap - aIdx1) else ls3
    shrLoop isF rIdx dCap (nVal - sh) aIdx1 ls4
termination_by negE2 => negE2
decreasing_by omega

/-- Single step of `shrLoop` with `isF = false`, `dCap ≥ 2`, `1 ≤ sh ≤ 9`, nonzero head. -/
theorem shrStep_nonF_spec (dCap sh aIdx : Nat) (ls : List (BitVec 32))
    (hdCap : 2 ≤ dCap) (_hsh1 : 1 ≤ sh) (hsh9 : sh ≤ 9)
    (hlt : LimbsLtBase ls) (hne : ls ≠ []) (hhead : 0 < (ls.head hne).toNat) :
    let ls1 := (shrInner sh 0#32 ls).1
    let carry := (shrInner sh 0#32 ls).2
    let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
    let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let ls4 := if ls3.length > dCap then ls3.take dCap else ls3
    let dropLen := ls3.length - ls4.length
    let extra1 := if carry != 0#32 then 0 else 1
    aIdx ≤ aIdx1 ∧ aIdx1 ≤ aIdx + 1 ∧
    LimbsLtBase ls4 ∧
    (∃ hne4 : ls4 ≠ [], 0 < (ls4.head hne4).toNat) ∧
    limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh ≤ limbVal ls * BASE ∧
    limbVal ls * BASE <
      limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh +
        (if ls3.length > dCap then BASE ^ (dropLen + extra1) * 2 ^ sh else 1) ∧
    aIdx1 + ls4.length + dropLen + extra1 = aIdx + ls.length + 1 := by
  have hspec := shrInner_spec sh hsh9 0#32 ls (by
    have : BASE / 2 ^ sh ≤ BASE := Nat.div_le_self _ _
    simpa using this) (by simp) hlt
  rcases hspec with ⟨hlt1, hc_lt, _, hval1⟩
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add] at hval1
  cases hls_eq : ls with
  | nil => exact absurd hls_eq hne
  | cons l0 tl =>
    have hl0_pos : 0 < l0.toNat := by simpa [hls_eq] using hhead
    have hl0_lt : l0.toNat < BASE := hlt l0 (by rw [hls_eq]; simp)
    have h2p : 0 < 2 ^ sh := Nat.pow_pos (by omega)
    have hk_mul : (BASE / 2 ^ sh) * 2 ^ sh = BASE := base_div_pow2_mul sh hsh9
    have hk_pos : 0 < BASE / 2 ^ sh := base_div_pow2_pos sh hsh9
    have hrem0 : l0.toNat &&& (2 ^ sh - 1) = l0.toNat % 2 ^ sh := and_pow2_sub_one l0.toNat sh
    have hnew0_lt32 : l0.toNat / 2 ^ sh + 0 < 2 ^ 32 := by
      have : l0.toNat / 2 ^ sh ≤ l0.toNat := Nat.div_le_self _ _
      have : BASE < 2 ^ 32 := by decide
      omega
    let new0 : BitVec 32 := BitVec.ofNat 32 (l0.toNat / 2 ^ sh + 0)
    let c0 : BitVec 32 := BitVec.ofNat 32 ((l0.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))
    have hls1_eq : (shrInner sh 0#32 (l0 :: tl)).1 = new0 :: (shrInner sh c0 tl).1 := by
      simp [shrInner, new0, c0]
    have hcarry_eq : (shrInner sh 0#32 (l0 :: tl)).2 = (shrInner sh c0 tl).2 := by
      simp [shrInner, c0]
    have hnew0_toNat : new0.toNat = l0.toNat / 2 ^ sh := by
      simp only [new0, Nat.add_zero, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    dsimp only
    let ls1 := (shrInner sh 0#32 (l0 :: tl)).1
    let carry := (shrInner sh 0#32 (l0 :: tl)).2
    let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
    let ls2 := match ls1 with | h :: tl' => if h == 0#32 then tl' else h :: tl' | [] => []
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let ls4 := if ls3.length > dCap then ls3.take dCap else ls3
    let dropLen := ls3.length - ls4.length
    let extra1 := if carry != 0#32 then 0 else 1
    have hls2_val : limbVal ls2 = limbVal ls1 := by
      dsimp only [ls2, ls1]; rw [hls1_eq]; dsimp only
      split
      · rename_i h0
        have h0' : new0 = 0#32 := by simpa using h0
        simp [limbVal, h0']
      · rfl
    have ha1_bounds : aIdx ≤ aIdx1 ∧ aIdx1 ≤ aIdx + 1 ∧ aIdx1 + ls2.length = aIdx + (l0 :: tl).length := by
      dsimp only [aIdx1, ls2, ls1]; rw [hls1_eq]; dsimp only
      split
      · simp only [shrInner_length, List.length_cons]; omega
      · exact ⟨Nat.le_refl _, Nat.le_succ _, by simp [shrInner_length]⟩
    have hlt2 : LimbsLtBase ls2 := by
      dsimp only [ls2, ls1]; rw [hls1_eq]; dsimp only
      split
      · intro x hx; exact hlt1 x (by rw [hls_eq, hls1_eq]; exact List.mem_cons_of_mem _ hx)
      · intro x hx; exact hlt1 x (by rw [hls_eq, hls1_eq]; exact hx)
    have hlt3 : LimbsLtBase ls3 := by
      dsimp only [ls3]; split
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hlt2 x hx
        · rw [hls_eq] at hc_lt; exact hc_lt
      · exact hlt2
    have hlt4 : LimbsLtBase ls4 := by
      dsimp only [ls4]; split
      · intro x hx; exact hlt3 x (List.mem_of_mem_take hx)
      · exact hlt3
    have hls3_head : ∃ hne3 : ls3 ≠ [], 0 < (ls3.head hne3).toNat := by
      by_cases hnew0_z : new0 == 0#32
      · have h0' : new0.toNat = 0 := by
          have : new0 = 0#32 := by simpa using hnew0_z
          simp [this]
        have hl0_lt_sh : l0.toNat < 2 ^ sh := by
          by_cases hge : l0.toNat < 2 ^ sh
          · exact hge
          · have : 1 ≤ l0.toNat / 2 ^ sh := Nat.div_pos (by omega) h2p
            omega
        have hc0_toNat : c0.toNat = l0.toNat * (BASE / 2 ^ sh) := by
          have hlt32 : l0.toNat * (BASE / 2 ^ sh) < 2 ^ 32 := by
            have h1 : l0.toNat * (BASE / 2 ^ sh) < 2 ^ sh * (BASE / 2 ^ sh) :=
              Nat.mul_lt_mul_of_pos_right hl0_lt_sh hk_pos
            rw [Nat.mul_comm (2 ^ sh), hk_mul] at h1
            exact Nat.lt_trans h1 (by decide : BASE < 2 ^ 32)
          simp only [c0, hrem0, Nat.mod_eq_of_lt hl0_lt_sh, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt32]
        have hc0_pos : 0 < c0.toNat := by rw [hc0_toNat]; exact Nat.mul_pos hl0_pos hk_pos
        cases htl_eq : tl with
        | nil =>
          have hls2_nil : ls2 = [] := by
            dsimp only [ls2, ls1]; rw [hls1_eq, htl_eq]; simp [hnew0_z, shrInner]
          have hc_eq : carry = c0 := by dsimp only [carry]; rw [hcarry_eq, htl_eq]; rfl
          have hc_nz : (carry != 0#32) = true := by
            rw [hc_eq]; simp only [bne_iff_ne]
            intro hz; rw [hz] at hc0_pos; simp at hc0_pos
          have hls3_eq : ls3 = [c0] := by
            dsimp only [ls3]; rw [hc_nz, hls2_nil, hc_eq]; rfl
          exact ⟨by rw [hls3_eq]; simp, by simp [hls3_eq, hc0_pos]⟩
        | cons l1 tl' =>
          have hls2_cons : ls2 = BitVec.ofNat 32 (l1.toNat / 2 ^ sh + c0.toNat) ::
              (shrInner sh (BitVec.ofNat 32 ((l1.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))) tl').1 := by
            dsimp only [ls2, ls1]; rw [hls1_eq, htl_eq]; simp [hnew0_z, shrInner]
          have h1_lt : l1.toNat / 2 ^ sh + c0.toNat < BASE := by
            have hl1_lt : l1.toNat < BASE := hlt l1 (by rw [hls_eq, htl_eq]; simp)
            have hd_lt : l1.toNat / 2 ^ sh < BASE / 2 ^ sh := by
              rw [Nat.div_lt_iff_lt_mul h2p, hk_mul]; exact hl1_lt
            have hc0_le : c0.toNat + BASE / 2 ^ sh ≤ BASE := by
              rw [hc0_toNat]
              have h1 : (l0.toNat + 1) * (BASE / 2 ^ sh) ≤ 2 ^ sh * (BASE / 2 ^ sh) :=
                Nat.mul_le_mul_right _ hl0_lt_sh
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ sh), hk_mul] at h1
              exact h1
            omega
          have h1_lt32 : l1.toNat / 2 ^ sh + c0.toNat < 2 ^ 32 :=
            Nat.lt_trans h1_lt (by decide : BASE < 2 ^ 32)
          have hhead2_pos : 0 < (BitVec.ofNat 32 (l1.toNat / 2 ^ sh + c0.toNat)).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt32]
            exact Nat.lt_of_lt_of_le hc0_pos (Nat.le_add_left _ _)
          dsimp only [ls3]; split
          · rw [hls2_cons]; exact ⟨by simp, by simpa using hhead2_pos⟩
          · rw [hls2_cons]; exact ⟨by simp, by simpa using hhead2_pos⟩
      · have hls2_cons : ls2 = new0 :: (shrInner sh c0 tl).1 := by
          dsimp only [ls2, ls1]; rw [hls1_eq]; simp [hnew0_z]
        have hnew0_pos : 0 < new0.toNat := by
          have hne0 : new0 ≠ 0#32 := by simpa using hnew0_z
          have : new0.toNat ≠ 0 := fun hz => hne0 (BitVec.eq_of_toNat_eq (by simpa using hz))
          omega
        dsimp only [ls3]; split
        · rw [hls2_cons]; exact ⟨by simp, by simpa using hnew0_pos⟩
        · rw [hls2_cons]; exact ⟨by simp, by simpa using hnew0_pos⟩
    have hls4_head : ∃ hne4 : ls4 ≠ [], 0 < (ls4.head hne4).toNat := by
      rcases hls3_head with ⟨hne3, hhd3⟩
      dsimp only [ls4]; split
      · obtain ⟨x, xs, h3⟩ : ∃ x xs, ls3 = x :: xs := by
          cases h : ls3 with | nil => exact absurd h hne3 | cons a b => exact ⟨a, b, rfl⟩
        have hxpos : 0 < x.toNat := by
          have : ls3.head hne3 = x := by simp [h3]
          rwa [this] at hhd3
        have htake : ls3.take dCap = x :: xs.take (dCap - 1) := by
          rw [h3]
          cases dCap with
          | zero => omega
          | succ d' => rfl
        rw [htake]
        exact ⟨by simp, by simpa using hxpos⟩
      · exact ⟨hne3, hhd3⟩
    have hls3_val : limbVal ls3 * BASE ^ extra1 * 2 ^ sh = limbVal (l0 :: tl) * BASE := by
      rw [hls_eq] at hval1
      dsimp only [ls3, extra1]; split
      · simp only [Nat.pow_zero, Nat.mul_one, limbVal_snoc, hls2_val]; exact hval1
      · rename_i hc0
        have hc0' : carry = 0#32 := by simpa using hc0
        simp only [Nat.pow_one, hls2_val]
        simpa [carry, hc0'] using hval1
    have hls3_len : aIdx1 + ls3.length + extra1 = aIdx + (l0 :: tl).length + 1 := by
      dsimp only [ls3, extra1]; split
      · simp only [List.length_append, List.length_singleton]; omega
      · omega
    have h4_le : ls4.length ≤ ls3.length := by
      dsimp only [ls4]; split
      · simp [List.length_take]; exact Nat.min_le_right _ _
      · exact Nat.le_refl _
    change aIdx ≤ aIdx1 ∧ aIdx1 ≤ aIdx + 1 ∧ LimbsLtBase ls4 ∧
      (∃ hne4 : ls4 ≠ [], 0 < (ls4.head hne4).toNat) ∧
      limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh ≤ limbVal (l0 :: tl) * BASE ∧
      limbVal (l0 :: tl) * BASE <
        limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh +
          (if ls3.length > dCap then BASE ^ (dropLen + extra1) * 2 ^ sh else 1) ∧
      aIdx1 + ls4.length + dropLen + extra1 = aIdx + (l0 :: tl).length + 1
    refine ⟨ha1_bounds.1, ha1_bounds.2.1, hlt4, hls4_head, ?_, ?_, by dsimp only [dropLen]; omega⟩
    · rw [← hls3_val]
      by_cases hgt : ls3.length > dCap
      · have hls4_eq : ls4 = ls3.take dCap := by simp [ls4, hgt]
        have hdl_eq : dropLen = ls3.length - (ls3.take dCap).length := by dsimp only [dropLen]; rw [hls4_eq]
        rw [hls4_eq, hdl_eq]
        have hdrop_len : (ls3.drop dCap).length = ls3.length - (ls3.take dCap).length := by
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hgt)]
        have htd := limbVal_take_drop ls3 dCap
        rw [hdrop_len] at htd
        have hle : limbVal (ls3.take dCap) * BASE ^ (ls3.length - (ls3.take dCap).length) ≤ limbVal ls3 := by omega
        rw [Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (2 ^ sh) (Nat.mul_le_mul_right (BASE ^ extra1) hle)
      · have hls4_eq : ls4 = ls3 := by simp [ls4, hgt]
        have hdl_eq : dropLen = 0 := by dsimp only [dropLen]; rw [hls4_eq, Nat.sub_self]
        rw [hls4_eq, hdl_eq, Nat.zero_add]
        exact Nat.le_refl _
    · rw [← hls3_val]
      by_cases hgt : ls3.length > dCap
      · have hls4_eq : ls4 = ls3.take dCap := by simp [ls4, hgt]
        have hdl_eq : dropLen = ls3.length - (ls3.take dCap).length := by dsimp only [dropLen]; rw [hls4_eq]
        rw [hls4_eq, hdl_eq]
        simp only [hgt, ↓reduceIte]
        have hdrop_len : (ls3.drop dCap).length = ls3.length - (ls3.take dCap).length := by
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hgt)]
        have htd := limbVal_take_drop ls3 dCap
        rw [hdrop_len] at htd
        have hdrop_lt : limbVal (ls3.drop dCap) < BASE ^ (ls3.length - (ls3.take dCap).length) := by
          rw [← hdrop_len]
          exact limbVal_lt_pow _ (fun x hx => hlt3 x (List.mem_of_mem_drop hx))
        have hlt_ls3 : limbVal ls3 <
            (limbVal (ls3.take dCap) + 1) * BASE ^ (ls3.length - (ls3.take dCap).length) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hpos : 0 < BASE ^ extra1 * 2 ^ sh := Nat.mul_pos (base_pow_pos extra1) h2p
        have hmul := Nat.mul_lt_mul_of_pos_right hlt_ls3 hpos
        have hrewL : limbVal ls3 * (BASE ^ extra1 * 2 ^ sh) = limbVal ls3 * BASE ^ extra1 * 2 ^ sh := by
          rw [Nat.mul_assoc]
        have hrewR :
            (limbVal (ls3.take dCap) + 1) * BASE ^ (ls3.length - (ls3.take dCap).length) * (BASE ^ extra1 * 2 ^ sh) =
            limbVal (ls3.take dCap) * BASE ^ (ls3.length - (ls3.take dCap).length + extra1) * 2 ^ sh +
              BASE ^ (ls3.length - (ls3.take dCap).length + extra1) * 2 ^ sh := by
          rw [Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.add_mul]
          have ha : limbVal (ls3.take dCap) * (BASE ^ (ls3.length - (ls3.take dCap).length) * BASE ^ extra1) * 2 ^ sh =
              limbVal (ls3.take dCap) * BASE ^ (ls3.length - (ls3.take dCap).length) * (BASE ^ extra1 * 2 ^ sh) := by ac_rfl
          have hb : BASE ^ (ls3.length - (ls3.take dCap).length) * BASE ^ extra1 * 2 ^ sh =
              BASE ^ (ls3.length - (ls3.take dCap).length) * (BASE ^ extra1 * 2 ^ sh) := by ac_rfl
          rw [ha, hb]
        rw [hrewL, hrewR] at hmul
        exact hmul
      · have hls4_eq : ls4 = ls3 := by simp [ls4, hgt]
        have hdl_eq : dropLen = 0 := by dsimp only [dropLen]; rw [hls4_eq, Nat.sub_self]
        rw [hls4_eq, hdl_eq, Nat.zero_add]
        simp only [hgt, ↓reduceIte]
        omega

private theorem shrLoop_false_step (rIdx dCap n' aIdx : Nat) (ls : List (BitVec 32)) :
    let sh := min 9 (n' + 1)
    let ls1 := (shrInner sh 0#32 ls).1
    let carry := (shrInner sh 0#32 ls).2
    let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
    let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let ls4 := if ls3.length > dCap then ls3.take dCap else ls3
    shrLoop false rIdx dCap (n' + 1) aIdx ls =
      shrLoop false rIdx dCap (n' + 1 - sh) aIdx1 ls4 := by
  dsimp only
  rw [shrLoop]
  dsimp only
  cases h1 : (shrInner (min 9 (n' + 1)) 0#32 ls).1 with
  | nil =>
    simp only []
    by_cases hgt : (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
        then [] ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else []).length > dCap
    · have hgt' : aIdx + (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
          then [] ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else []).length > aIdx + dCap := by omega
      simp []
    · have hgt' : ¬ (aIdx + (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
          then [] ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else []).length > aIdx + dCap) := by omega
      simp []
  | cons h tl =>
    by_cases hz : (h == 0#32) = true
    · simp only [hz, ↓reduceIte]
      by_cases hgt : (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
          then tl ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else tl).length > dCap
      · have hgt' : aIdx + 1 + (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
            then tl ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else tl).length > aIdx + 1 + dCap := by omega
        simp []
      · have hgt' : ¬ (aIdx + 1 + (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
            then tl ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else tl).length > aIdx + 1 + dCap) := by omega
        simp []
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
      by_cases hgt : (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
          then (h :: tl) ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else h :: tl).length > dCap
      · have hgt' : aIdx + (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
            then (h :: tl) ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else h :: tl).length > aIdx + dCap := by omega
        simp []
      · have hgt' : ¬ (aIdx + (if ((shrInner (min 9 (n' + 1)) 0#32 ls).2 != 0#32) = true
            then (h :: tl) ++ [(shrInner (min 9 (n' + 1)) 0#32 ls).2] else h :: tl).length > aIdx + dCap) := by omega
        simp []

/-- Relative-error and non-overestimation invariant for `shrLoop false rIdx dCap`. -/
theorem shrLoop_nonF_spec (rIdx dCap : Nat) (hdCap : 2 ≤ dCap) :
    ∀ (negE2 aIdx : Nat) (ls : List (BitVec 32)),
      LimbsLtBase ls →
      (hne : ls ≠ []) →
      0 < (ls.head hne).toNat →
      let res := shrLoop false rIdx dCap negE2 aIdx ls
      let steps := (negE2 + 8) / 9
      let zTot := aIdx + ls.length + steps
      aIdx ≤ res.1 ∧
      res.1 + res.2.length ≤ zTot ∧
      LimbsLtBase res.2 ∧
      (∃ hne' : res.2 ≠ [], 0 < (res.2.head hne').toNat) ∧
      limbVal res.2 * BASE ^ (zTot - (res.1 + res.2.length)) * 2 ^ negE2 ≤
        limbVal ls * BASE ^ steps ∧
      limbVal ls * BASE ^ steps * BASE ^ (dCap - 1) ≤
        limbVal res.2 * BASE ^ (zTot - (res.1 + res.2.length)) * 2 ^ negE2 * BASE ^ (dCap - 1) +
        steps * (limbVal ls * BASE ^ steps) := by
  intro negE2
  induction negE2 using Nat.strongRecOn with
  | ind negE2 ih =>
    intro aIdx ls hlt hne hhead
    cases negE2 with
    | zero =>
      simp only [shrLoop, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      have h0 : 8 / 9 = 0 := by decide
      simp only [h0, Nat.add_zero, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.zero_mul]
      exact ⟨Nat.le_refl _, Nat.le_refl _, hlt, ⟨hne, hhead⟩, Nat.le_refl _, Nat.le_refl _⟩
    | succ n' =>
      let nVal := n' + 1
      let sh := min 9 nVal
      have hsh1 : 1 ≤ sh := by omega
      have hsh9 : sh ≤ 9 := Nat.min_le_left 9 nVal
      have hstep := shrStep_nonF_spec dCap sh aIdx ls hdCap hsh1 hsh9 hlt hne hhead
      let ls1 := (shrInner sh 0#32 ls).1
      let carry := (shrInner sh 0#32 ls).2
      let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
      let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
      let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
      let ls4 := if ls3.length > dCap then ls3.take dCap else ls3
      let dropLen := ls3.length - ls4.length
      let extra1 := if carry != 0#32 then 0 else 1
      rcases hstep with ⟨ha_le1, _, hlt4, ⟨hne4, hhead4⟩, hlo1, hhi1, hlen1⟩
      let rem := nVal - sh
      let stepsRem := (rem + 8) / 9
      have hsteps_eq : (nVal + 8) / 9 = stepsRem + 1 := by dsimp only [stepsRem, rem, nVal, sh]; omega
      have hrec := ih rem (by omega) aIdx1 ls4 hlt4 hne4 hhead4
      have hstep_eq : shrLoop false rIdx dCap nVal aIdx ls = shrLoop false rIdx dCap rem aIdx1 ls4 :=
        shrLoop_false_step rIdx dCap n' aIdx ls
      change let res := shrLoop false rIdx dCap nVal aIdx ls; _
      rw [hstep_eq]
      rcases hrec with ⟨ha1_le', hz_le', hlt', hne', hlo', hhi'⟩
      have hz_le'' : (shrLoop false rIdx dCap rem aIdx1 ls4).1 + (shrLoop false rIdx dCap rem aIdx1 ls4).2.length ≤
          aIdx1 + ls4.length + stepsRem := hz_le'
      have hlen1' : aIdx1 + ls4.length + dropLen + extra1 = aIdx + ls.length + 1 := hlen1
      have hpad_eq :
          (aIdx + ls.length + (stepsRem + 1)) -
            ((shrLoop false rIdx dCap rem aIdx1 ls4).1 + (shrLoop false rIdx dCap rem aIdx1 ls4).2.length) =
          (aIdx1 + ls4.length + stepsRem -
            ((shrLoop false rIdx dCap rem aIdx1 ls4).1 + (shrLoop false rIdx dCap rem aIdx1 ls4).2.length)) +
          (dropLen + extra1) := by
        omega
      have h2pow : 2 ^ nVal = 2 ^ rem * 2 ^ sh := by
        rw [← Nat.pow_add]; congr 1; dsimp only [rem, sh, nVal]; omega
      refine ⟨Nat.le_trans ha_le1 ha1_le', ?_, hlt', hne', ?_, ?_⟩
      · rw [hsteps_eq]; omega
      · change limbVal (shrLoop false rIdx dCap rem aIdx1 ls4).2 *
              BASE ^ (aIdx + ls.length + (nVal + 8) / 9 -
                ((shrLoop false rIdx dCap rem aIdx1 ls4).1 + (shrLoop false rIdx dCap rem aIdx1 ls4).2.length)) *
              2 ^ nVal ≤
            limbVal ls * BASE ^ ((nVal + 8) / 9)
        rw [hsteps_eq, hpad_eq, h2pow]
        have hps :
            BASE ^ (aIdx1 + ls4.length + stepsRem -
              ((shrLoop false rIdx dCap rem aIdx1 ls4).1 + (shrLoop false rIdx dCap rem aIdx1 ls4).2.length) +
              (dropLen + extra1)) =
            BASE ^ (aIdx1 + ls4.length + stepsRem -
              ((shrLoop false rIdx dCap rem aIdx1 ls4).1 + (shrLoop false rIdx dCap rem aIdx1 ls4).2.length)) *
            BASE ^ (dropLen + extra1) := Nat.pow_add _ _ _
        rw [hps]
        calc
          limbVal (shrLoop false rIdx dCap rem aIdx1 ls4).2 *
              (BASE ^ (aIdx1 + ls4.length + stepsRem -
                ((shrLoop false rIdx dCap rem aIdx1 ls4).1 + (shrLoop false rIdx dCap rem aIdx1 ls4).2.length)) *
               BASE ^ (dropLen + extra1)) * (2 ^ rem * 2 ^ sh)
          _ = (limbVal (shrLoop false rIdx dCap rem aIdx1 ls4).2 *
                BASE ^ (aIdx1 + ls4.length + stepsRem -
                  ((shrLoop false rIdx dCap rem aIdx1 ls4).1 + (shrLoop false rIdx dCap rem aIdx1 ls4).2.length)) *
                2 ^ rem) * (BASE ^ (dropLen + extra1) * 2 ^ sh) := by ac_rfl
          _ ≤ (limbVal ls4 * BASE ^ stepsRem) * (BASE ^ (dropLen + extra1) * 2 ^ sh) :=
              Nat.mul_le_mul_right _ hlo'
          _ = (limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh) * BASE ^ stepsRem := by ac_rfl
          _ ≤ (limbVal ls * BASE) * BASE ^ stepsRem := Nat.mul_le_mul_right _ hlo1
          _ = limbVal ls * BASE ^ (stepsRem + 1) := by rw [Nat.pow_succ]; ac_rfl
      · have hstep_rel :
            limbVal ls * BASE * BASE ^ (dCap - 1) ≤
            limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh * BASE ^ (dCap - 1) +
              limbVal ls * BASE := by
          by_cases htrunc : ls3.length > dCap
          · have h4len : ls4.length = dCap := by
              simp [ls4, htrunc, List.length_take, Nat.min_eq_left (Nat.le_of_lt htrunc)]
            have h4ge : BASE ^ (dCap - 1) ≤ limbVal ls4 := by
              obtain ⟨x, xs, h4eq⟩ : ∃ x xs, ls4 = x :: xs := by
                cases h : ls4 with | nil => exact absurd h hne4 | cons a b => exact ⟨a, b, rfl⟩
              have hxpos : 1 ≤ x.toNat := by
                have : ls4.head hne4 = x := by simp [h4eq]
                rw [this] at hhead4; omega
              have hxslen : xs.length = dCap - 1 := by
                rw [h4eq, List.length_cons] at h4len; omega
              rw [h4eq]
              calc BASE ^ (dCap - 1) = 1 * BASE ^ xs.length := by rw [hxslen, Nat.one_mul]
                _ ≤ x.toNat * BASE ^ xs.length := Nat.mul_le_mul_right _ hxpos
                _ ≤ limbVal (x :: xs) := limbVal_ge_head x xs
            have herr_le : BASE ^ (dropLen + extra1) * 2 ^ sh * BASE ^ (dCap - 1) ≤ limbVal ls * BASE := by
              calc BASE ^ (dropLen + extra1) * 2 ^ sh * BASE ^ (dCap - 1)
                _ = BASE ^ (dCap - 1) * (BASE ^ (dropLen + extra1) * 2 ^ sh) := by ac_rfl
                _ ≤ limbVal ls4 * (BASE ^ (dropLen + extra1) * 2 ^ sh) := Nat.mul_le_mul_right _ h4ge
                _ = limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh := by ac_rfl
                _ ≤ limbVal ls * BASE := hlo1
            have hhi1' : limbVal ls * BASE ≤
                limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh + BASE ^ (dropLen + extra1) * 2 ^ sh := by
              have hhi1'' : limbVal ls * BASE <
                  limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh +
                    (if ls3.length > dCap then BASE ^ (dropLen + extra1) * 2 ^ sh else 1) := hhi1
              simp only [htrunc, ↓reduceIte] at hhi1''; omega
            have hmul := Nat.mul_le_mul_right (BASE ^ (dCap - 1)) hhi1'
            rw [Nat.add_mul] at hmul
            omega
          · have hlo1' : limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh ≤ limbVal ls * BASE := hlo1
            have hhi1'' : limbVal ls * BASE <
                limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh +
                  (if ls3.length > dCap then BASE ^ (dropLen + extra1) * 2 ^ sh else 1) := hhi1
            simp only [htrunc, ↓reduceIte] at hhi1''
            have heq : limbVal ls * BASE = limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh := by omega
            rw [heq]; exact Nat.le_add_right _ _
        let res := shrLoop false rIdx dCap rem aIdx1 ls4
        change limbVal ls * BASE ^ ((nVal + 8) / 9) * BASE ^ (dCap - 1) ≤
            limbVal res.2 * BASE ^ (aIdx + ls.length + (nVal + 8) / 9 - (res.1 + res.2.length)) *
              2 ^ nVal * BASE ^ (dCap - 1) +
            ((nVal + 8) / 9) * (limbVal ls * BASE ^ ((nVal + 8) / 9))
        rw [hsteps_eq, hpad_eq, h2pow]
        have hpow_split :
            BASE ^ (aIdx1 + ls4.length + stepsRem - (res.1 + res.2.length) + (dropLen + extra1)) =
            BASE ^ (aIdx1 + ls4.length + stepsRem - (res.1 + res.2.length)) * BASE ^ (dropLen + extra1) :=
          Nat.pow_add _ _ _
        rw [hpow_split]
        let B1 := BASE ^ (dCap - 1)
        let C := BASE ^ (dropLen + extra1) * 2 ^ sh
        have hmul_hi' := Nat.mul_le_mul_right C hhi'
        have h1 :
            limbVal ls4 * BASE ^ stepsRem * B1 * C ≤
            limbVal res.2 * BASE ^ (aIdx1 + ls4.length + stepsRem - (res.1 + res.2.length)) * 2 ^ rem * B1 * C +
            stepsRem * (limbVal ls4 * BASE ^ stepsRem) * C := by
          simpa [Nat.add_mul] using hmul_hi'
        have h2 : stepsRem * (limbVal ls4 * BASE ^ stepsRem) * C ≤
            stepsRem * (limbVal ls * BASE ^ (stepsRem + 1)) := by
          calc stepsRem * (limbVal ls4 * BASE ^ stepsRem) * C
            _ = stepsRem * ((limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh) * BASE ^ stepsRem) := by
                dsimp only [C]; ac_rfl
            _ ≤ stepsRem * ((limbVal ls * BASE) * BASE ^ stepsRem) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlo1)
            _ = stepsRem * (limbVal ls * BASE ^ (stepsRem + 1)) := by
                rw [Nat.pow_succ]; ac_rfl
        have h3 := Nat.mul_le_mul_right (BASE ^ stepsRem) hstep_rel
        rw [Nat.add_mul] at h3
        have hlhs : limbVal ls * BASE ^ (stepsRem + 1) * B1 =
            limbVal ls * BASE * B1 * BASE ^ stepsRem := by rw [Nat.pow_succ]; ac_rfl
        have hmid : limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh * B1 * BASE ^ stepsRem =
            limbVal ls4 * BASE ^ stepsRem * B1 * C := by dsimp only [C]; ac_rfl
        have hmain :
            limbVal res.2 * (BASE ^ (aIdx1 + ls4.length + stepsRem - (res.1 + res.2.length)) * BASE ^ (dropLen + extra1)) * (2 ^ rem * 2 ^ sh) * B1 =
            limbVal res.2 * BASE ^ (aIdx1 + ls4.length + stepsRem - (res.1 + res.2.length)) * 2 ^ rem * B1 * C := by
          dsimp only [C]; ac_rfl
        have htail : limbVal ls * BASE * BASE ^ stepsRem = limbVal ls * BASE ^ (stepsRem + 1) := by
          rw [Nat.pow_succ]; ac_rfl
        have hcomb : (stepsRem + 1) * (limbVal ls * BASE ^ (stepsRem + 1)) =
            stepsRem * (limbVal ls * BASE ^ (stepsRem + 1)) + limbVal ls * BASE ^ (stepsRem + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        change limbVal ls * BASE ^ (stepsRem + 1) * B1 ≤
          limbVal res.2 * (BASE ^ (aIdx1 + ls4.length + stepsRem - (res.1 + res.2.length)) * BASE ^ (dropLen + extra1)) *
            (2 ^ rem * 2 ^ sh) * B1 +
          (stepsRem + 1) * (limbVal ls * BASE ^ (stepsRem + 1))
        rw [hlhs, hmain, hcomb]
        rw [hmid, htail] at h3
        have h12 : limbVal ls4 * BASE ^ stepsRem * B1 * C ≤
            limbVal res.2 * BASE ^ (aIdx1 + ls4.length + stepsRem - (res.1 + res.2.length)) * 2 ^ rem * B1 * C +
            stepsRem * (limbVal ls * BASE ^ (stepsRem + 1)) :=
          Nat.le_trans h1 (Nat.add_le_add_left h2 _)
        have h123 := Nat.le_trans h3 (Nat.add_le_add_right h12 _)
        rwa [Nat.add_assoc] at h123

end

end VerifiedLibraries.Musl.Pure.FmtFp
