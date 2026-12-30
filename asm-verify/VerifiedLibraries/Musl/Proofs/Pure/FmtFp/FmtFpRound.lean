/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9Shr
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpBody
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat

/-!
# Base-$10^9$ Rounding Phase & Shift-Loop Tail Invariants (`VerifiedLibraries.Musl.Pure.FmtFp`)

Proves:
1. `shlLoop_last_ne_zero`: `shlLoop` preserves a nonzero final limb.
2. `shrLoop_nonF_exact_tail`: whenever `shrLoop` incurs no truncation error
   (`V_trunc = V_exact`), its final limb is nonzero; and for `negE2 ≥ 1`,
   `aIdx' = 0 → limbs'[0] < 2^28 < 500000000`.
3. `fmtFpRoundPhase_g_spec`: for `%g` (`tLower = 0x67`, `pNz = true`, `1 ≤ p0`),
   `fmtFpRoundPhase` produces a normalized limb list whose trimmed decimal digits
   and exponent equal `roundLimbVal (limbVal limbs) K p0 e0 tieForceUp` (with
   `tieForceUp = false` whenever `limbs.getLastD 0#32 ≠ 0#32`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

private theorem getLastD_cons_of_ne_nil {α : Type _} (x : α) (xs : List α) (d : α) (hne : xs ≠ []) :
    (x :: xs).getLastD d = xs.getLastD d := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons y ys => rfl

private theorem getLastD_append_singleton {α : Type _} (xs : List α) (x d : α) :
    (xs ++ [x]).getLastD d = x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hne : ys ++ [x] ≠ [] := by simp
    rw [List.cons_append, getLastD_cons_of_ne_nil y (ys ++ [x]) d hne, ih]

private theorem limbVal_pos_of_last_ne_zero (ls : List (BitVec 32))
    (hne : ls ≠ []) (hlast : ls.getLastD 0#32 ≠ 0#32) :
    0 < limbVal ls := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hx : x ≠ 0#32 := hlast
      have hxn : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
      simp only [limbVal_cons, limbVal_nil, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      omega
    | cons y ys =>
      have h1 := ih (by simp) hlast
      rw [limbVal_cons]; omega

private theorem getLastD_eq_getLast {α : Type _} :
    ∀ (l : List α) (hne : l ≠ []) (d : α), l.getLastD d = l.getLast hne
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | _ :: y :: ys, _, d => getLastD_eq_getLast (y :: ys) (by simp) d

theorem stripTrailingZeroLimbs_last_ne_zero (ls : List (BitVec 32))
    (hne : stripTrailingZeroLimbs ls ≠ []) :
    (stripTrailingZeroLimbs ls).getLastD 0#32 ≠ 0#32 := by
  rw [getLastD_eq_getLast _ hne]
  exact stripTrailingZeroLimbs_getLast_ne_zero ls hne

/-- `shlLoop` always produces a limb list with nonzero final limb (assuming the input had one). -/
theorem shlLoop_last_ne_zero :
    ∀ (e2 aIdx : Nat) (ls : List (BitVec 32)),
      LimbsLtBase ls →
      (e2 + 28) / 29 ≤ aIdx →
      (hne : ls ≠ []) →
      0 < (ls.head hne).toNat →
      ls.getLastD 0#32 ≠ 0#32 →
      (shlLoop e2 aIdx ls).2.getLastD 0#32 ≠ 0#32 := by
  intro e2
  induction e2 using Nat.strongRecOn with
  | ind e2 ih =>
    intro aIdx ls hlt ha hne hhead hlast
    cases e2 with
    | zero => simpa [shlLoop] using hlast
    | succ e2' =>
      let e2Val := e2' + 1
      let sh := min 29 e2Val
      have hsh_le : sh ≤ 29 := Nat.min_le_left 29 e2Val
      let carry := (shlInner sh ls).1
      let ls1 := (shlInner sh ls).2
      let aIdx1 := if carry != 0#32 then aIdx - 1 else aIdx
      let ls2 := if carry != 0#32 then carry :: ls1 else ls1
      let ls3 := stripTrailingZeroLimbs ls2
      have hsp_step := shlInner_spec sh hsh_le ls hlt
      have hlt2 : LimbsLtBase ls2 := by
        dsimp only [ls2]; split
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · have h1 : carry.toNat < 2 ^ sh := hsp_step.1
            have h2 : 2 ^ sh ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) hsh_le
            have h3 : 2 ^ 29 < BASE := by decide
            omega
          · exact hsp_step.2.1 x hx
        · exact hsp_step.2.1
      have hne2 : ls2 ≠ [] := by
        dsimp only [ls2]; split
        · simp
        · intro h; exact hne (List.eq_nil_of_length_eq_zero (by have := shlInner_length sh ls; rw [← this]; exact congrArg List.length h))
      have hhead2 : 0 < (ls2.head hne2).toNat := by
        obtain ⟨x, xs, h2⟩ : ∃ x xs, ls2 = x :: xs := by
          cases h : ls2 with | nil => exact absurd h hne2 | cons a b => exact ⟨a, b, rfl⟩
        have hhd_x : ls2.head hne2 = x := by simp [h2]
        rw [hhd_x]
        have h2' : ls2 = x :: xs := h2
        dsimp only [ls2] at h2'
        split at h2'
        · rename_i hcnz
          have hcx : carry = x := by injection h2'
          subst hcx
          have hne0 : carry ≠ 0#32 := by simpa using hcnz
          have : carry.toNat ≠ 0 := fun hz => hne0 (BitVec.eq_of_toNat_eq (by simpa using hz))
          omega
        · rename_i hc0
          have hc0' : carry = 0#32 := by simpa using hc0
          have h1 : limbVal (x :: xs) = limbVal ls * 2 ^ sh := by
            have hv := hsp_step.2.2
            have hls1_eq : (shlInner sh ls).2 = x :: xs := h2'
            have hc_z : (shlInner sh ls).1.toNat = 0 := by
              have : (shlInner sh ls).1 = 0#32 := hc0'; simp [this]
            rw [hls1_eq, hc_z, Nat.zero_mul, Nat.zero_add] at hv; exact hv
          have hlt_xs : limbVal xs < BASE ^ xs.length :=
            limbVal_lt_pow xs (fun y hy => hlt2 y (by rw [h2]; simp [hy]))
          cases hls : ls with
          | nil => exact absurd hls hne
          | cons l tl =>
            have hlen_eq : xs.length = tl.length := by
              have hlen1 := shlInner_length sh ls
              dsimp only [ls1] at h2'
              rw [h2', hls] at hlen1; simpa using hlen1
            have hl_pos : 0 < l.toNat := by simpa [hls] using hhead
            have hge : l.toNat * BASE ^ tl.length * 2 ^ sh ≤ x.toNat * BASE ^ xs.length + limbVal xs := by
              have h0 : l.toNat * BASE ^ tl.length ≤ limbVal ls := by rw [hls]; exact limbVal_ge_head l tl
              have h2'' := Nat.mul_le_mul_right (2 ^ sh) h0
              rw [← h1, limbVal] at h2''; exact h2''
            rw [hlen_eq] at hge hlt_xs
            by_cases hx0 : x.toNat = 0
            · rw [hx0, Nat.zero_mul, Nat.zero_add] at hge
              have h1p : 1 * BASE ^ tl.length * 1 ≤ l.toNat * BASE ^ tl.length * 2 ^ sh :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hl_pos) (Nat.pow_pos (by omega))
              omega
            · omega
      have hne3 : ls3 ≠ [] := stripTrailingZeroLimbs_ne_nil_of_head_pos hne2 hhead2
      have hhead3 : 0 < (ls3.head hne3).toNat := by
        have hhd_eq := stripTrailingZeroLimbs_head_eq ls2 hne3
        obtain ⟨u, us, h3⟩ : ∃ u us, ls3 = u :: us := by
          cases h : ls3 with | nil => exact absurd h hne3 | cons a b => exact ⟨a, b, rfl⟩
        obtain ⟨v, vs, h2⟩ : ∃ v vs, ls2 = v :: vs := by
          cases h : ls2 with | nil => exact absurd h hne2 | cons a b => exact ⟨a, b, rfl⟩
        have hu : ls3.head hne3 = u := by simp [h3]
        have hv : ls2.head hne2 = v := by simp [h2]
        have huv : u = v := by
          have hhd_eq' : ls3.headD 0#32 = ls2.headD 0#32 := hhd_eq
          rw [h3, h2] at hhd_eq'
          simpa [List.headD] using hhd_eq'
        rw [hu, huv, ← hv]; exact hhead2
      have hlast3 : ls3.getLastD 0#32 ≠ 0#32 := stripTrailingZeroLimbs_last_ne_zero ls2 hne3
      have hlt3 : LimbsLtBase ls3 := stripTrailingZeroLimbs_lt_base hlt2
      have ha1 : (e2Val - sh + 28) / 29 ≤ aIdx1 := by
        dsimp only [aIdx1, e2Val, sh]; split <;> omega
      have hrec := ih (e2Val - sh) (by omega) aIdx1 ls3 hlt3 ha1 hne3 hhead3 hlast3
      unfold shlLoop
      dsimp only [e2Val, sh, carry, ls1, aIdx1, ls2, ls3] at hrec ⊢
      by_cases hc : ((shlInner (min 29 (e2' + 1)) ls).1 != 0#32) = true
      · simpa [hc] using hrec
      · simpa [hc] using hrec

private theorem shrInner_last_ne_zero (sh : Nat) (hsh1 : 1 ≤ sh) (hsh9 : sh ≤ 9) :
    ∀ (c0 : BitVec 32) (ls : List (BitVec 32)),
      c0.toNat + BASE / 2 ^ sh ≤ BASE →
      LimbsLtBase ls → ls ≠ [] → ls.getLastD 0#32 ≠ 0#32 →
      (shrInner sh c0 ls).2 = 0#32 →
      (shrInner sh c0 ls).1.getLastD 0#32 ≠ 0#32 := by
  intro c0 ls
  induction ls generalizing c0 with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons l tl ih =>
    intro hc0 hlt _ hlast hcarry
    have hl : l.toNat < BASE := hlt l (by simp)
    have h2p : 0 < 2 ^ sh := Nat.pow_pos (by omega)
    have hdvd : 2 ^ sh ∣ BASE := by
      have h1 : BASE = 5 ^ 9 * 2 ^ 9 := by decide
      rw [h1]
      have h2 : 2 ^ 9 = 2 ^ sh * 2 ^ (9 - sh) := by rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
      rw [h2]; exact ⟨5 ^ 9 * 2 ^ (9 - sh), by ac_rfl⟩
    have hk_mul : (BASE / 2 ^ sh) * 2 ^ sh = BASE := Nat.div_mul_cancel hdvd
    have hk_pos : 0 < BASE / 2 ^ sh := by
      by_cases h : BASE / 2 ^ sh = 0
      · rw [h, Nat.zero_mul] at hk_mul; dsimp [BASE] at hk_mul; omega
      · exact Nat.pos_of_ne_zero h
    have hrem : l.toNat &&& (2 ^ sh - 1) = l.toNat % 2 ^ sh := Nat.and_two_pow_sub_one_eq_mod _ _
    have hrem_lt : l.toNat % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ h2p
    let c1 := BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))
    have hc1_toNat : c1.toNat = (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) := by
      have hlt_b : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) < BASE := by
        have h1 := Nat.mul_lt_mul_of_pos_right hrem_lt hk_pos
        rwa [Nat.mul_comm (2 ^ sh), hk_mul] at h1
      have hlt32 : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) < 2 ^ 32 := Nat.lt_trans hlt_b (by decide)
      simp only [c1, hrem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
    have hc1_bound : c1.toNat + BASE / 2 ^ sh ≤ BASE := by
      rw [hc1_toNat]
      have h1 : (l.toNat % 2 ^ sh + 1) * (BASE / 2 ^ sh) ≤ 2 ^ sh * (BASE / 2 ^ sh) :=
        Nat.mul_le_mul_right _ hrem_lt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ sh), hk_mul] at h1
      exact h1
    cases tl with
    | nil =>
      simp only [shrInner] at hcarry ⊢
      have hl_nz : l.toNat ≠ 0 := fun h => hlast (BitVec.eq_of_toNat_eq (by simpa using h))
      have hc1_z : c1.toNat = 0 := by
        have hEq : c1 = 0#32 := hcarry
        simp [hEq]
      rw [hc1_toNat] at hc1_z
      have hmod0 : l.toNat % 2 ^ sh = 0 := by
        rcases Nat.mul_eq_zero.mp hc1_z with h | h
        · exact h
        · omega
      have hdiv_pos : 0 < l.toNat / 2 ^ sh := by
        have hdm := Nat.div_add_mod l.toNat (2 ^ sh)
        rw [hmod0, Nat.add_zero] at hdm
        by_cases h : l.toNat / 2 ^ sh = 0
        · rw [h, Nat.mul_zero] at hdm; omega
        · exact Nat.pos_of_ne_zero h
      have hsum_lt : l.toNat / 2 ^ sh + c0.toNat < BASE := by
        have hdiv_lt : l.toNat / 2 ^ sh < BASE / 2 ^ sh := by
          rw [Nat.div_lt_iff_lt_mul h2p, hk_mul]; exact hl
        omega
      have hsum_lt32 : l.toNat / 2 ^ sh + c0.toNat < 2 ^ 32 := Nat.lt_trans hsum_lt (by decide)
      intro h0
      have h0' : BitVec.ofNat 32 (l.toNat / 2 ^ sh + c0.toNat) = 0#32 := h0
      have := congrArg BitVec.toNat h0'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt32] at this
      have hz : l.toNat / 2 ^ sh + c0.toNat = 0 := by simpa using this
      omega
    | cons l2 tl' =>
      have htl_lt : LimbsLtBase (l2 :: tl') := fun x hx => hlt x (by simp [hx])
      have htl_last : (l2 :: tl').getLastD 0#32 ≠ 0#32 := hlast
      have hrec := ih c1 hc1_bound htl_lt (by simp) htl_last hcarry
      have hne_rec : (shrInner sh c1 (l2 :: tl')).1 ≠ [] := by
        intro hnil
        have hlen := shrInner_length sh c1 (l2 :: tl')
        rw [hnil] at hlen; simp at hlen
      simp only [shrInner]
      change (BitVec.ofNat 32 (l.toNat / 2 ^ sh + c0.toNat) :: (shrInner sh c1 (l2 :: tl')).1).getLastD 0#32 ≠ 0#32
      rw [getLastD_cons_of_ne_nil _ _ _ hne_rec]
      exact hrec

private theorem shrLoop_false_unfold (rIdx dCap n' aIdx : Nat) (ls : List (BitVec 32)) :
    let nVal := n' + 1
    let sh := min 9 nVal
    let inner := shrInner sh 0#32 ls
    let ls1 := inner.1
    let carry := inner.2
    let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
    let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let ls4 := if ls3.length > dCap then ls3.take dCap else ls3
    shrLoop false rIdx dCap nVal aIdx ls = shrLoop false rIdx dCap (nVal - sh) aIdx1 ls4 := by
  intro nVal sh inner ls1 carry aIdx1 ls2 ls3 ls4
  conv => lhs; unfold shrLoop
  dsimp only [nVal, sh, inner, ls1, carry, aIdx1, ls2, ls3, ls4]
  have haux : ∀ (xs : List (BitVec 32)) (c : BitVec 32),
      shrLoop false rIdx dCap (n' + 1 - min 9 (n' + 1))
        (match xs with | h :: tl => if h == 0#32 then (aIdx + 1, tl) else (aIdx, h :: tl) | [] => (aIdx, [])).1
        (let p := match xs with | h :: tl => if h == 0#32 then (aIdx + 1, tl) else (aIdx, h :: tl) | [] => (aIdx, [])
         let ls3 := if c != 0#32 then p.2 ++ [c] else p.2
         let sIdx := if false = true then rIdx else p.1
         let zIdx := p.1 + ls3.length
         if zIdx > sIdx + dCap then ls3.take (sIdx + dCap - p.1) else ls3) =
      shrLoop false rIdx dCap (n' + 1 - min 9 (n' + 1))
        (match xs with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx)
        (let ls2 := match xs with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
         let ls3 := if c != 0#32 then ls2 ++ [c] else ls2
         if ls3.length > dCap then ls3.take dCap else ls3) := by
    intro xs c
    cases xs with
    | nil =>
      simp only [Bool.false_eq_true, ↓reduceIte, gt_iff_lt, Nat.add_lt_add_iff_left, Nat.add_sub_cancel_left]
    | cons u us =>
      by_cases hu : (u == 0#32) = true <;>
        simp only [hu, Bool.false_eq_true, ↓reduceIte, gt_iff_lt, Nat.add_lt_add_iff_left, Nat.add_sub_cancel_left]
  exact haux (shrInner (min 9 (n' + 1)) 0#32 ls).1 (shrInner (min 9 (n' + 1)) 0#32 ls).2

/-- Exactness-tail and head-bound invariants for `shrLoop false`. -/
theorem shrLoop_nonF_exact_tail :
    ∀ (negE2 rIdx dCap aIdx : Nat) (ls : List (BitVec 32)),
      2 ≤ dCap →
      LimbsLtBase ls →
      (hne : ls ≠ []) →
      0 < (ls.head hne).toNat →
      ls.getLastD 0#32 ≠ 0#32 →
      let res := shrLoop false rIdx dCap negE2 aIdx ls
      let steps := (negE2 + 8) / 9
      let E := aIdx + ls.length + steps - (res.1 + res.2.length)
      (limbVal res.2 * BASE ^ E * 2 ^ negE2 = limbVal ls * BASE ^ steps →
        res.2.getLastD 0#32 ≠ 0#32) ∧
      (aIdx = 0 → 1 ≤ negE2 → (ls.head hne).toNat < 2 ^ 29 →
        res.1 = 0 → (res.2.getD 0 0#32).toNat < 2 ^ 28) := by
  intro negE2
  induction negE2 using Nat.strongRecOn with
  | ind negE2 ih =>
    intro rIdx dCap aIdx ls hdCap hlt hne hhead hlast
    cases negE2 with
    | zero =>
      simp only [shrLoop]
      exact ⟨fun _ => hlast, fun _ h1 => by omega⟩
    | succ negE2' =>
      let nVal := negE2' + 1
      let sh := min 9 nVal
      have hsh1 : 1 ≤ sh := by omega
      have hsh9 : sh ≤ 9 := Nat.min_le_left 9 nVal
      have h2p : 0 < 2 ^ sh := Nat.pow_pos (by omega)
      cases ls with
      | nil => exact absurd rfl hne
      | cons l0 tl =>
        have hl0_pos : 0 < l0.toNat := by simpa using hhead
        have hl0_lt : l0.toNat < BASE := hlt l0 (by simp)
        let inner := shrInner sh 0#32 (l0 :: tl)
        let ls1 := inner.1
        let carry := inner.2
        have hstep := shrStep_nonF_spec dCap sh aIdx (l0 :: tl) hdCap hsh1 hsh9 hlt (by simp) hl0_pos
        let aIdx1 := match ls1 with | l :: _ => if l == 0#32 then aIdx + 1 else aIdx | [] => aIdx
        let ls2 := match ls1 with | l :: rest => if l == 0#32 then rest else l :: rest | [] => []
        let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
        let ls4 := if ls3.length > dCap then ls3.take dCap else ls3
        let dropLen := ls3.length - ls4.length
        let extra1 := if carry != 0#32 then 0 else 1
        have hstep' : aIdx ≤ aIdx1 ∧ aIdx1 ≤ aIdx + 1 ∧ LimbsLtBase ls4 ∧
            (∃ hne4 : ls4 ≠ [], 0 < (ls4.head hne4).toNat) ∧
            limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh ≤ limbVal (l0 :: tl) * BASE ∧
            limbVal (l0 :: tl) * BASE <
              limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh +
                (if ls3.length > dCap then BASE ^ (dropLen + extra1) * 2 ^ sh else 1) ∧
            aIdx1 + ls4.length + dropLen + extra1 = aIdx + (l0 :: tl).length + 1 := hstep
        rcases hstep' with ⟨ha_le1, ha1_le, hlt4, ⟨hne4, hhd4⟩, hle_step, hlt_step, hlen_step⟩
        have hls3_last : ls3.getLastD 0#32 ≠ 0#32 := by
          dsimp only [ls3]; split
          · rename_i hcnz
            rw [getLastD_append_singleton]; simpa using hcnz
          · rename_i hc0
            have hc0' : carry = 0#32 := by simpa using hc0
            have h1_last : ls1.getLastD 0#32 ≠ 0#32 :=
              shrInner_last_ne_zero sh hsh1 hsh9 0#32 (l0 :: tl)
                (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; exact Nat.div_le_self _ _)
                hlt (by simp) hlast hc0'
            dsimp only [ls2]
            cases hls1 : ls1 with
            | nil => rw [hls1] at h1_last; exact absurd rfl h1_last
            | cons x xs =>
              rw [hls1] at h1_last
              by_cases hx0 : x == 0#32
              · simp only [hx0, ↓reduceIte]
                have hxs_ne : xs ≠ [] := by
                  intro hnil; subst hnil; exact h1_last (by simpa using hx0)
                rwa [getLastD_cons_of_ne_nil x xs 0#32 hxs_ne] at h1_last
              · simp only [hx0, Bool.false_eq_true, ↓reduceIte]; exact h1_last
        have hstep_pair : (match ls1 with
            | h :: tl => if h == 0#32 then (aIdx + 1, tl) else (aIdx, h :: tl)
            | [] => (aIdx, [])) = (aIdx1, ls2) := by
          dsimp only [aIdx1, ls2]
          cases ls1 with
          | nil => rfl
          | cons u us => by_cases hu : (u == 0#32) = true <;> simp [hu]
        have hloop_eq : shrLoop false rIdx dCap nVal aIdx (l0 :: tl) =
            shrLoop false rIdx dCap (nVal - sh) aIdx1 ls4 :=
          shrLoop_false_unfold rIdx dCap negE2' aIdx (l0 :: tl)
        have hrem_spec := shrLoop_nonF_spec rIdx dCap hdCap (nVal - sh) aIdx1 ls4 hlt4 hne4 hhd4
        let res := shrLoop false rIdx dCap (nVal - sh) aIdx1 ls4
        let steps := (nVal + 8) / 9
        let steps_rem := (nVal - sh + 8) / 9
        have hsteps_eq : steps = steps_rem + 1 := by
          dsimp only [steps, steps_rem, nVal, sh]; omega
        have hE_rem_le : res.1 + res.2.length ≤ aIdx1 + ls4.length + steps_rem := hrem_spec.2.1
        let E_rem := aIdx1 + ls4.length + steps_rem - (res.1 + res.2.length)
        have hE_eq : aIdx + (l0 :: tl).length + steps - (res.1 + res.2.length) =
            E_rem + (dropLen + extra1) := by
          dsimp only [E_rem]; omega
        have hrem_le : limbVal res.2 * BASE ^ E_rem * 2 ^ (nVal - sh) ≤
            limbVal ls4 * BASE ^ steps_rem := hrem_spec.2.2.2.2.1
        constructor
        · intro hexact
          rw [hloop_eq] at hexact ⊢
          have hnotTrunc : ¬ (ls3.length > dCap) := by
            intro hgt
            have hdrop_ne : ls3.drop dCap ≠ [] := by
              intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
            have hdrop_last : (ls3.drop dCap).getLastD 0#32 ≠ 0#32 := by
              have hsp : ls3 = ls3.take dCap ++ ls3.drop dCap := (List.take_append_drop dCap ls3).symm
              have hgl : (ls3.take dCap ++ ls3.drop dCap).getLastD 0#32 = (ls3.drop dCap).getLastD 0#32 := by
                clear hsp
                induction (ls3.take dCap) with
                | nil => rfl
                | cons y ys ihy =>
                  rw [List.cons_append, getLastD_cons_of_ne_nil y _ 0#32
                    (fun h => hdrop_ne (List.append_eq_nil_iff.mp h).2), ihy]
              rw [hsp, hgl] at hls3_last; exact hls3_last
            have hdrop_pos : 0 < limbVal (ls3.drop dCap) :=
              limbVal_pos_of_last_ne_zero _ hdrop_ne hdrop_last
            have htd := limbVal_take_drop ls3 dCap
            have hls4_eq : ls4 = ls3.take dCap := by simp [ls4, hgt]
            have hdl_eq : (ls3.drop dCap).length = dropLen := by
              dsimp only [dropLen]; rw [hls4_eq, List.length_drop, List.length_take, Nat.min_eq_left (by omega)]
            rw [hdl_eq, ← hls4_eq] at htd
            have hls3_val : limbVal ls3 * BASE ^ extra1 * 2 ^ sh = limbVal (l0 :: tl) * BASE := by
              have hin := shrInner_spec sh hsh9 0#32 (l0 :: tl)
                (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; exact Nat.div_le_self _ _)
                (by simp) hlt
              have hin_v : (limbVal ls1 * BASE + carry.toNat) * 2 ^ sh = limbVal (l0 :: tl) * BASE := by
                have := hin.2.2.2
                simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add] at this
                exact this
              have h2_val : limbVal ls2 = limbVal ls1 := by
                dsimp only [ls2]
                cases h1 : ls1 with
                | nil => rfl
                | cons x xs =>
                  by_cases hx0 : x == 0#32
                  · have hx0' : x = 0#32 := by simpa using hx0
                    simp [hx0', limbVal]
                  · simp [hx0]
              dsimp only [ls3, extra1]; split
              · simp only [Nat.pow_zero, Nat.mul_one, limbVal_snoc, h2_val]; exact hin_v
              · rename_i hc0
                have hc0' : carry = 0#32 := by simpa using hc0
                simp only [Nat.pow_one, h2_val]
                simpa [carry, hc0'] using hin_v
            have hstrict_step : limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh < limbVal (l0 :: tl) * BASE := by
              rw [← hls3_val, Nat.pow_add, ← Nat.mul_assoc (limbVal ls4)]
              have h1 : limbVal ls4 * BASE ^ dropLen < limbVal ls3 := by omega
              exact Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos base_pos)) h2p
            have hpow2_eq : 2 ^ nVal = 2 ^ (nVal - sh) * 2 ^ sh := by
              rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
            have hpowB_eq : BASE ^ steps = BASE ^ steps_rem * BASE := by
              rw [hsteps_eq, Nat.pow_succ]
            have hchain : limbVal res.2 * BASE ^ (E_rem + (dropLen + extra1)) * 2 ^ nVal <
                limbVal (l0 :: tl) * BASE ^ steps := by
              calc limbVal res.2 * BASE ^ (E_rem + (dropLen + extra1)) * 2 ^ nVal
                  = (limbVal res.2 * BASE ^ E_rem * 2 ^ (nVal - sh)) * (BASE ^ (dropLen + extra1) * 2 ^ sh) := by
                    rw [Nat.pow_add, hpow2_eq]; ac_rfl
                _ ≤ (limbVal ls4 * BASE ^ steps_rem) * (BASE ^ (dropLen + extra1) * 2 ^ sh) :=
                    Nat.mul_le_mul_right _ hrem_le
                _ = (limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh) * BASE ^ steps_rem := by ac_rfl
                _ < (limbVal (l0 :: tl) * BASE) * BASE ^ steps_rem :=
                    Nat.mul_lt_mul_of_pos_right hstrict_step (Nat.pow_pos base_pos)
                _ = limbVal (l0 :: tl) * BASE ^ steps := by rw [hpowB_eq]; ac_rfl
            change limbVal res.2 * BASE ^ (aIdx + (l0 :: tl).length + steps - (res.1 + res.2.length)) * 2 ^ nVal =
                limbVal (l0 :: tl) * BASE ^ steps at hexact
            rw [hE_eq] at hexact
            omega
          have hls4_eq : ls4 = ls3 := by simp [ls4, hnotTrunc]
          have hls4_last : ls4.getLastD 0#32 ≠ 0#32 := by rw [hls4_eq]; exact hls3_last
          have hstep_eq : limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh = limbVal (l0 :: tl) * BASE := by
            simp only [hnotTrunc, ↓reduceIte] at hlt_step; omega
          have hrem_exact : limbVal res.2 * BASE ^ E_rem * 2 ^ (nVal - sh) = limbVal ls4 * BASE ^ steps_rem := by
            have hpow2_eq : 2 ^ nVal = 2 ^ (nVal - sh) * 2 ^ sh := by
              rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
            have hpowB_eq : BASE ^ steps = BASE ^ steps_rem * BASE := by
              rw [hsteps_eq, Nat.pow_succ]
            have hmul_eq : (limbVal res.2 * BASE ^ E_rem * 2 ^ (nVal - sh)) * (BASE ^ (dropLen + extra1) * 2 ^ sh) =
                (limbVal ls4 * BASE ^ steps_rem) * (BASE ^ (dropLen + extra1) * 2 ^ sh) := by
              calc (limbVal res.2 * BASE ^ E_rem * 2 ^ (nVal - sh)) * (BASE ^ (dropLen + extra1) * 2 ^ sh)
                  = limbVal res.2 * BASE ^ (E_rem + (dropLen + extra1)) * 2 ^ nVal := by
                    rw [Nat.pow_add BASE E_rem, Nat.pow_add BASE dropLen, hpow2_eq]; ac_rfl
                _ = limbVal (l0 :: tl) * BASE ^ steps := by rw [← hE_eq]; exact hexact
                _ = (limbVal (l0 :: tl) * BASE) * BASE ^ steps_rem := by rw [hpowB_eq]; ac_rfl
                _ = (limbVal ls4 * BASE ^ (dropLen + extra1) * 2 ^ sh) * BASE ^ steps_rem := by rw [← hstep_eq]
                _ = (limbVal ls4 * BASE ^ steps_rem) * (BASE ^ (dropLen + extra1) * 2 ^ sh) := by ac_rfl
            exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos base_pos) h2p) hmul_eq
          exact (ih (nVal - sh) (by omega) rIdx dCap aIdx1 ls4 hdCap hlt4 hne4 hhd4 hls4_last).1 hrem_exact
        · intro ha0 _ hl0_lt29 hres_a0
          rw [hloop_eq] at hres_a0 ⊢
          have ha1_le_res : aIdx1 ≤ res.1 := hrem_spec.1
          have ha1_z : aIdx1 = 0 := by omega
          have hls4_hd_lt : (ls4.head hne4).toNat < 2 ^ 28 := by
            have hls1_ne : ls1 ≠ [] := by
              intro h; have hlen := shrInner_length sh 0#32 (l0 :: tl)
              change ls1.length = (l0 :: tl).length at hlen; rw [h] at hlen; simp at hlen
            have hnew0 : ls1.head hls1_ne = BitVec.ofNat 32 (l0.toNat / 2 ^ sh) := by
              simp [ls1, inner, shrInner]
            have hl0_div_lt : l0.toNat / 2 ^ sh < 2 ^ 28 := by
              have h2ge : 2 ≤ 2 ^ sh := by
                have := Nat.pow_le_pow_right (n := 2) (by omega) hsh1; simpa using this
              have hmul : l0.toNat < 2 ^ sh * 2 ^ 28 := by
                have hl0_lt29' : l0.toNat < 2 ^ 29 := by simpa using hl0_lt29
                have h29 : 2 ^ 29 = 2 * 2 ^ 28 := by decide
                have hle : 2 * 2 ^ 28 ≤ 2 ^ sh * 2 ^ 28 := Nat.mul_le_mul_right _ h2ge
                omega
              exact Nat.div_lt_of_lt_mul hmul
            have hl0_div_lt32 : l0.toNat / 2 ^ sh < 2 ^ 32 := Nat.lt_trans hl0_div_lt (by decide)
            have hls1_eq : ∃ t1, ls1 = BitVec.ofNat 32 (l0.toNat / 2 ^ sh) :: t1 := by
              cases h1 : ls1 with
              | nil => exact absurd h1 hls1_ne
              | cons x xs =>
                have : x = BitVec.ofNat 32 (l0.toNat / 2 ^ sh) := by simpa [h1] using hnew0
                exact ⟨xs, by rw [this]⟩
            rcases hls1_eq with ⟨t1, ht1⟩
            have hnz : (BitVec.ofNat 32 (l0.toNat / 2 ^ sh) == 0#32) = false := by
              by_cases h : (BitVec.ofNat 32 (l0.toNat / 2 ^ sh) == 0#32) = true
              · have ha1_1 : aIdx1 = aIdx + 1 := by simp [aIdx1, ht1, h]
                omega
              · simp only [beq_iff_eq] at h; exact beq_false_of_ne h
            have hls2_eq : ls2 = BitVec.ofNat 32 (l0.toNat / 2 ^ sh) :: t1 := by
              simp [ls2, ht1, hnz]
            have hls3_hd : ∃ t3, ls3 = BitVec.ofNat 32 (l0.toNat / 2 ^ sh) :: t3 := by
              dsimp only [ls3]; rw [hls2_eq]; split
              · exact ⟨t1 ++ [carry], rfl⟩
              · exact ⟨t1, rfl⟩
            rcases hls3_hd with ⟨t3, ht3⟩
            have hls4_hd : ∃ t4, ls4 = BitVec.ofNat 32 (l0.toNat / 2 ^ sh) :: t4 := by
              dsimp only [ls4]; rw [ht3]; split
              · cases dCap with
                | zero => omega
                | succ d' => exact ⟨t3.take d', rfl⟩
              · exact ⟨t3, rfl⟩
            rcases hls4_hd with ⟨t4, ht4⟩
            have : ls4.head hne4 = BitVec.ofNat 32 (l0.toNat / 2 ^ sh) := by simp [ht4]
            rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl0_div_lt32]
            exact hl0_div_lt
          by_cases hrem0 : nVal - sh = 0
          · have hres_eq : shrLoop false rIdx dCap (nVal - sh) aIdx1 ls4 = (aIdx1, ls4) := by
              rw [hrem0, shrLoop]
            rw [hres_eq]
            obtain ⟨x, xs, h4⟩ : ∃ x xs, ls4 = x :: xs := by
              cases h : ls4 with | nil => exact absurd h hne4 | cons a b => exact ⟨a, b, rfl⟩
            have : (ls4.head hne4) = x := by simp [h4]
            rw [this] at hls4_hd_lt
            simpa [h4, List.getD_cons_zero] using hls4_hd_lt
          · have hmono : ∀ (m a : Nat) (xs : List (BitVec 32)) (hne_x : xs ≠ []),
                2 ≤ dCap → LimbsLtBase xs → 0 < (xs.head hne_x).toNat →
                (shrLoop false rIdx dCap m a xs).1 = a →
                ((shrLoop false rIdx dCap m a xs).2.getD 0 0#32).toNat ≤ (xs.head hne_x).toNat := by
              intro m
              induction m using Nat.strongRecOn with
              | ind m ihm =>
                intro a xs hne_x hdC hlt_x hhd_x ha_eq
                cases m with
                | zero =>
                  cases xs with
                  | nil => exact absurd rfl hne_x
                  | cons y ys => simp [shrLoop]
                | succ m' =>
                  let mV := m' + 1
                  let sh' := min 9 mV
                  cases xs with
                  | nil => exact absurd rfl hne_x
                  | cons y0 ytl =>
                    have hsp := shrStep_nonF_spec dCap sh' a (y0 :: ytl) hdC (by omega) (Nat.min_le_left 9 mV) hlt_x (by simp) (by simpa using hhd_x)
                    let in' := shrInner sh' 0#32 (y0 :: ytl)
                    let y1 := in'.1
                    let cy := in'.2
                    let a1 := match y1 with | l :: _ => if l == 0#32 then a + 1 else a | [] => a
                    let y2 := match y1 with | l :: r => if l == 0#32 then r else l :: r | [] => []
                    let y3 := if cy != 0#32 then y2 ++ [cy] else y2
                    let y4 := if y3.length > dCap then y3.take dCap else y3
                    have hstep_pair' : (match y1 with
                        | h :: tl => if h == 0#32 then (a + 1, tl) else (a, h :: tl)
                        | [] => (a, [])) = (a1, y2) := by
                      dsimp only [a1, y2]
                      cases y1 with
                      | nil => rfl
                      | cons u us => by_cases hu : (u == 0#32) = true <;> simp [hu]
                    have hloop' : shrLoop false rIdx dCap mV a (y0 :: ytl) =
                        shrLoop false rIdx dCap (mV - sh') a1 y4 :=
                      shrLoop_false_unfold rIdx dCap m' a (y0 :: ytl)
                    rw [hloop'] at ha_eq ⊢
                    rcases hsp with ⟨ha_le, _, hlt_y4, ⟨hne_y4, hhd_y4⟩, _, _, _⟩
                    have hsp_rem := shrLoop_nonF_spec rIdx dCap hdC (mV - sh') a1 y4 hlt_y4 hne_y4 hhd_y4
                    have ha_le' : a ≤ a1 := ha_le
                    have ha_le_res : a1 ≤ (shrLoop false rIdx dCap (mV - sh') a1 y4).1 := hsp_rem.1
                    have ha1_eq : a1 = a := by omega
                    have hy4_hd : (y4.head hne_y4).toNat ≤ y0.toNat := by
                      have hy1_ne : y1 ≠ [] := by
                        intro h; have hlen := shrInner_length sh' 0#32 (y0 :: ytl)
                        change y1.length = (y0 :: ytl).length at hlen; rw [h] at hlen; simp at hlen
                      have hy1_eq : ∃ t, y1 = BitVec.ofNat 32 (y0.toNat / 2 ^ sh') :: t := by
                        cases h1 : y1 with
                        | nil => exact absurd h1 hy1_ne
                        | cons u us =>
                          have : u = BitVec.ofNat 32 (y0.toNat / 2 ^ sh') := by
                            have := congrArg (fun l => l.headD 0#32) h1; simpa [y1, in', shrInner] using this.symm
                          exact ⟨us, by rw [this]⟩
                      rcases hy1_eq with ⟨t, ht⟩
                      have hnz' : (BitVec.ofNat 32 (y0.toNat / 2 ^ sh') == 0#32) = false := by
                        by_cases h : (BitVec.ofNat 32 (y0.toNat / 2 ^ sh') == 0#32) = true
                        · have : a1 = a + 1 := by simp [a1, ht, h]
                          omega
                        · simp only [beq_iff_eq] at h; exact beq_false_of_ne h
                      have hy2_eq : y2 = BitVec.ofNat 32 (y0.toNat / 2 ^ sh') :: t := by simp [y2, ht, hnz']
                      have hy3_hd : ∃ t3, y3 = BitVec.ofNat 32 (y0.toNat / 2 ^ sh') :: t3 := by
                        dsimp only [y3]; rw [hy2_eq]; split
                        · exact ⟨t ++ [cy], rfl⟩
                        · exact ⟨t, rfl⟩
                      rcases hy3_hd with ⟨t3, ht3⟩
                      have hy4_eq : ∃ t4, y4 = BitVec.ofNat 32 (y0.toNat / 2 ^ sh') :: t4 := by
                        dsimp only [y4]; rw [ht3]; split
                        · cases dCap with | zero => omega | succ d' => exact ⟨t3.take d', rfl⟩
                        · exact ⟨t3, rfl⟩
                      rcases hy4_eq with ⟨t4, ht4⟩
                      have : y4.head hne_y4 = BitVec.ofNat 32 (y0.toNat / 2 ^ sh') := by simp [ht4]
                      have hy0_lt : y0.toNat < BASE := hlt_x y0 (by simp)
                      have hdiv_lt32 : y0.toNat / 2 ^ sh' < 2 ^ 32 :=
                        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans hy0_lt (by decide))
                      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt32]
                      exact Nat.div_le_self _ _
                    have hrec' := ihm (mV - sh') (by omega) a1 y4 hne_y4 hdC hlt_y4 hhd_y4 (by omega)
                    simpa using Nat.le_trans hrec' hy4_hd
            exact Nat.lt_of_le_of_lt (hmono (nVal - sh) aIdx1 ls4 hne4 hdCap hlt4 hhd4 (by omega)) hls4_hd_lt

/-- Pure decimal rounding of `(V, K, e0)` where `10^K ≤ V < 10^(K+1)` to `p0` significant digits,
    with optional `tieForceUp` (representing musl's `dIdx + 1 < zIdx` sticky check on zero-padded tails). -/
@[expose] def roundLimbVal (V K p0 : Nat) (e0 : Int) (tieForceUp : Bool) : List Nat × Int :=
  if K < p0 then
    (natToDecDigitsFixed (K + 1) V ++ List.replicate (p0 - (K + 1)) 0, e0)
  else
    let s := K + 1 - p0
    let q := V / 10 ^ s
    let r := V % 10 ^ s
    let half := 10 ^ s / 2
    let up :=
      if r > half then true
      else if r < half then false
      else if tieForceUp then true
      else (q % 2 == 1)
    let q' := if up then q + 1 else q
    if q' == 10 ^ p0 then (1 :: List.replicate (p0 - 1) 0, e0 + 1)
    else (natToDecDigitsFixed p0 q', e0)

private theorem carryProp_shift_aIdx (k a b : Nat) (ls : List (BitVec 32))
    (hk : k < ls.length) (hlt : LimbsLtBase ls) (hhead_lt : (ls.getD 0 0#32).toNat < BASE - 1) :
    (carryProp.go k (a + b) ls).2 = (carryProp.go k a ls).2 ∧
    (carryProp.go k (a + b) ls).1 = (carryProp.go k a ls).1 + b := by
  induction k generalizing ls with
  | zero =>
    unfold carryProp.go
    have hle : (ls.getD 0 0#32).toNat + 1 ≤ 999999999 := by dsimp [BASE] at hhead_lt; omega
    simp only [hle, ↓reduceIte, and_self]
  | succ k' ih =>
    unfold carryProp.go
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · have hlt' : LimbsLtBase (ls.set (k' + 1) 0#32) := by
        intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        rw [List.length_set] at hi
        by_cases h : i = k' + 1
        · subst h; simp [BASE]
        · rw [List.getElem_set_ne (by omega)]; exact hlt _ (List.getElem_mem hi)
      have h0' : ((ls.set (k' + 1) 0#32).getD 0 0#32).toNat < BASE - 1 := by
        cases ls with
        | nil => simp at hk
        | cons x xs => simpa [List.set_cons_succ] using hhead_lt
      exact ih (ls.set (k' + 1) 0#32) (by rw [List.length_set]; omega) hlt' h0'

private theorem carryProp_spec_general (aIdx : Nat) (limbs : List (BitVec 32)) (idx : Nat)
    (hidx : idx < limbs.length)
    (ha : 1 ≤ aIdx ∨ (limbs.getD 0 0#32).toNat < BASE - 1)
    (hlt : LimbsLtBase limbs) (hne : limbs ≠ []) (hhead : 0 < (limbs.head hne).toNat) :
    let res := carryProp aIdx limbs idx
    res.1 + res.2.length = aIdx + limbs.length ∧
    LimbsLtBase res.2 ∧
    (∃ hne' : res.2 ≠ [], 0 < (res.2.head hne').toNat) ∧
    limbVal res.2 = limbVal limbs + BASE ^ (limbs.length - 1 - idx) := by
  rcases ha with ha1 | hhd_lt
  · have h := carryProp_spec aIdx limbs idx hidx ha1 hlt hne hhead
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · have h1 := carryProp_spec (aIdx + 1) limbs idx hidx (by omega) hlt hne hhead
    have hsh := carryProp_shift_aIdx idx aIdx 1 limbs hidx hlt hhd_lt
    dsimp only [carryProp] at h1 ⊢
    rw [hsh.1, hsh.2] at h1
    exact ⟨by omega, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩

private theorem limbsToDecDigits_eq_natToDecDigitsFixed (l0 : BitVec 32) (rest : List (BitVec 32))
    (hlt : LimbsLtBase (l0 :: rest)) (hpos : 0 < l0.toNat) :
    limbsToDecDigits (l0 :: rest) =
      natToDecDigitsFixed (9 * rest.length + floorLog10Limb l0.toNat + 1) (limbVal (l0 :: rest)) := by
  have hu := natToDecDigitsFixed_unique (limbsToDecDigits (l0 :: rest)) (limbsToDecDigits_lt10 _)
  rw [limbsToDecDigits_length, limbsToDecDigits_val l0 rest hlt hpos] at hu
  have hlen : floorLog10Limb l0.toNat + 1 + 9 * rest.length = 9 * rest.length + floorLog10Limb l0.toNat + 1 := by omega
  rw [hlen] at hu
  exact hu.symm

private theorem trimTrailingZeros_natToDecDigitsFixed_mul_pow10 (k m t : Nat)
    (hm_pos : 0 < m) (hlt : m < 10 ^ k) :
    trimTrailingZeros (natToDecDigitsFixed (k + t) (m * 10 ^ t)) =
      trimTrailingZeros (natToDecDigitsFixed k m) := by
  have hsp : natToDecDigitsFixed (k + t) (m * 10 ^ t) =
      natToDecDigitsFixed k m ++ List.replicate t 0 := by
    have hlt_all : ∀ d ∈ natToDecDigitsFixed k m ++ List.replicate t 0, d < 10 := by
      intro d hd; simp only [List.mem_append, List.mem_replicate] at hd
      rcases hd with hd | ⟨_, rfl⟩
      · exact natToDecDigitsFixed_lt10 k m d hd
      · omega
    have hlen : (natToDecDigitsFixed k m ++ List.replicate t 0).length = k + t := by
      simp [natToDecDigitsFixed_length]
    have hval : decDigitsVal (natToDecDigitsFixed k m ++ List.replicate t 0) = m * 10 ^ t := by
      rw [decDigitsVal_append, List.length_replicate, decDigitsVal_natToDecDigitsFixed k m hlt]
      have hz : ∀ n, decDigitsVal (List.replicate n 0) = 0 := by
        intro n; induction n with | zero => rfl | succ n ihn => rw [List.replicate_succ, decDigitsVal_cons, ihn]; simp
      rw [hz, Nat.add_zero]
    have hu := natToDecDigitsFixed_unique (natToDecDigitsFixed k m ++ List.replicate t 0) hlt_all
    rw [hlen, hval] at hu; exact hu
  rw [hsp]
  have hdrop_rep : ∀ (t' : Nat) (ys : List Nat), ys ≠ [] →
      trimTrailingZeros.dropZero (List.replicate t' 0 ++ ys) = trimTrailingZeros.dropZero ys := by
    intro t'
    induction t' with
    | zero => intro ys _; simp
    | succ t' iht =>
      intro ys hys
      rw [List.replicate_succ, List.cons_append]
      have hne : List.replicate t' 0 ++ ys ≠ [] := by
        intro h; exact hys (List.append_eq_nil_iff.mp h).2
      cases h : List.replicate t' 0 ++ ys with
      | nil => exact absurd h hne
      | cons a b =>
        change trimTrailingZeros.dropZero (a :: b) = _
        rw [← h]; exact iht ys hys
  unfold trimTrailingZeros
  rw [List.reverse_append, List.reverse_replicate]
  have hne_rev : (natToDecDigitsFixed k m).reverse ≠ [] := by
    intro h
    have hnil : natToDecDigitsFixed k m = [] := by
      have := congrArg List.reverse h; simpa using this
    have hk0 : k = 0 := by have := natToDecDigitsFixed_length k m; rw [hnil] at this; simpa using this.symm
    subst hk0; simp at hlt; omega
  rw [hdrop_rep t _ hne_rev]

private theorem trimTrailingZeros_length_le (xs : List Nat) :
    (trimTrailingZeros xs).length ≤ xs.length := by
  have hgo : ∀ ys : List Nat, (trimTrailingZeros.dropZero ys).length ≤ ys.length := by
    intro ys
    induction ys with
    | nil => simp [trimTrailingZeros.dropZero]
    | cons y ys ih =>
      cases ys with
      | nil => simp [trimTrailingZeros.dropZero]
      | cons y2 ys' =>
        cases y with
        | zero =>
          change (trimTrailingZeros.dropZero (y2 :: ys')).length ≤ (0 :: y2 :: ys').length
          have := ih; simp at this ⊢; omega
        | succ n => simp [trimTrailingZeros.dropZero]
  unfold trimTrailingZeros
  simpa [List.length_reverse] using hgo xs.reverse

/-- Helper: stripping trailing zero limbs preserves `fmtFpCalcE` and `trimTrailingZeros (limbsToDecDigits _)`. -/
private theorem strip_preserves_round_view (rIdx aIdx : Nat) (ls : List (BitVec 32))
    (hlt : LimbsLtBase ls) (hne : ls ≠ []) (hhead : 0 < (ls.head hne).toNat) :
    let ls' := stripTrailingZeroLimbs ls
    ∃ l' rest', ls' = l' :: rest' ∧
      LimbsLtBase (l' :: rest') ∧
      0 < l'.toNat ∧
      (l' :: rest').getLastD 0#32 ≠ 0#32 ∧
      fmtFpCalcE aIdx rIdx (l' :: rest') = fmtFpCalcE aIdx rIdx ls ∧
      trimTrailingZeros (limbsToDecDigits (l' :: rest')) = trimTrailingZeros (limbsToDecDigits ls) := by
  intro ls'
  have hne' : ls' ≠ [] := stripTrailingZeroLimbs_ne_nil_of_head_pos hne hhead
  obtain ⟨l', rest', hls'⟩ : ∃ l' rest', ls' = l' :: rest' := by
    cases h : ls' with | nil => exact absurd h hne' | cons a b => exact ⟨a, b, rfl⟩
  have hhd_eq : l' = ls.head hne := by
    have h1 := stripTrailingZeroLimbs_head_eq ls hne'
    obtain ⟨x, xs, hls⟩ : ∃ x xs, ls = x :: xs := by
      cases h : ls with | nil => exact absurd h hne | cons a b => exact ⟨a, b, rfl⟩
    have hx : ls.head hne = x := by simp [hls]
    have hlx : l' = x := by
      have h1' : ls'.headD 0#32 = ls.headD 0#32 := h1
      rw [hls', hls] at h1'
      simpa [List.headD] using h1'
    rw [hlx, hx]
  have hlt' : LimbsLtBase (l' :: rest') := by
    rw [← hls']; exact stripTrailingZeroLimbs_lt_base hlt
  have hl'_pos : 0 < l'.toNat := by rw [hhd_eq]; exact hhead
  have hlast' : (l' :: rest').getLastD 0#32 ≠ 0#32 := by
    rw [← hls']; exact stripTrailingZeroLimbs_last_ne_zero ls hne'
  cases ls with
  | nil => exact absurd rfl hne
  | cons l0 rest0 =>
    have hl'_eq : l' = l0 := by simpa using hhd_eq
    have he_eq : fmtFpCalcE aIdx rIdx (l' :: rest') = fmtFpCalcE aIdx rIdx (l0 :: rest0) := by
      simp [fmtFpCalcE, hl'_eq]
    have hlen_le : rest'.length ≤ rest0.length := by
      have := stripTrailingZeroLimbs_length_le (l0 :: rest0)
      change ls'.length ≤ (l0 :: rest0).length at this
      rw [hls'] at this; simp at this; exact this
    have hval_eq : limbVal (l' :: rest') * 10 ^ (9 * (rest0.length - rest'.length)) =
        limbVal (l0 :: rest0) := by
      have hv := (limbVal_stripTrailingZeroLimbs (l0 :: rest0)).symm
      change limbVal ls' * BASE ^ ((l0 :: rest0).length - ls'.length) = limbVal (l0 :: rest0) at hv
      rw [hls'] at hv
      have hsub : (l0 :: rest0).length - (l' :: rest').length = rest0.length - rest'.length := by simp
      rw [hsub] at hv
      have hpow : BASE ^ (rest0.length - rest'.length) = 10 ^ (9 * (rest0.length - rest'.length)) := by
        rw [Nat.pow_mul]; rfl
      rwa [hpow] at hv
    have htrim_eq : trimTrailingZeros (limbsToDecDigits (l' :: rest')) =
        trimTrailingZeros (limbsToDecDigits (l0 :: rest0)) := by
      rw [limbsToDecDigits_eq_natToDecDigitsFixed l' rest' hlt' hl'_pos,
          limbsToDecDigits_eq_natToDecDigitsFixed l0 rest0 hlt (by rw [← hl'_eq]; exact hl'_pos)]
      have hbd := limbsToDecDigits_bounds l' rest' hlt' hl'_pos
      have hk_sum : 9 * rest0.length + floorLog10Limb l0.toNat + 1 =
          (9 * rest'.length + floorLog10Limb l'.toNat + 1) + 9 * (rest0.length - rest'.length) := by
        rw [hl'_eq]; omega
      rw [hk_sum, ← hval_eq]
      exact (trimTrailingZeros_natToDecDigitsFixed_mul_pow10
        (9 * rest'.length + floorLog10Limb l'.toNat + 1) (limbVal (l' :: rest'))
        (9 * (rest0.length - rest'.length))
        (by have := Nat.pow_pos (a := 10) (n := 9 * rest'.length + floorLog10Limb l'.toNat) (by omega); omega)
        hbd.2).symm
    exact ⟨l', rest', hls', hlt', hl'_pos, hlast', he_eq, htrim_eq⟩

/-- Complete specification of `fmtFpRoundPhase` for `%g` (`tLower = 0x67`, `pNz = true`, `1 ≤ p0`). -/
theorem fmtFpRoundPhase_g_spec (rIdx aIdx p0 : Nat)
    (l0 : BitVec 32) (rest : List (BitVec 32))
    (hp0 : 1 ≤ p0)
    (hlt : LimbsLtBase (l0 :: rest))
    (hpos : 0 < l0.toNat)
    (ha_safe : 1 ≤ aIdx ∨ l0.toNat < 500000000) :
    let limbs := l0 :: rest
    let K := 9 * rest.length + floorLog10Limb l0.toNat
    let e0 := fmtFpCalcE aIdx rIdx limbs
    let res := fmtFpRoundPhase rIdx aIdx p0 true 0x67#32 limbs
    ∃ (l3 : BitVec 32) (rest3 : List (BitVec 32)) (tieForceUp : Bool),
      res.2.1 = l3 :: rest3 ∧
      LimbsLtBase (l3 :: rest3) ∧
      0 < l3.toNat ∧
      (l3 :: rest3).getLastD 0#32 ≠ 0#32 ∧
      res.2.2 = fmtFpCalcE res.1 rIdx (l3 :: rest3) ∧
      (limbs.getLastD 0#32 ≠ 0#32 → tieForceUp = false) ∧
      trimTrailingZeros (limbsToDecDigits (l3 :: rest3)) =
        trimTrailingZeros (roundLimbVal (limbVal limbs) K p0 e0 tieForceUp).1 ∧
      res.2.2 = (roundLimbVal (limbVal limbs) K p0 e0 tieForceUp).2 ∧
      (trimTrailingZeros (limbsToDecDigits (l3 :: rest3))).length ≤ p0 := by
  intro limbs K e0
  have hl0_lt : l0.toNat < BASE := hlt l0 (by simp)
  have hfl := floorLog10Limb_bounds l0.toNat hpos hl0_lt
  have hbd := limbsToDecDigits_bounds l0 rest hlt hpos
  have hK_eq : 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) + e0 = Int.ofNat K :=
    fmtFpCalcE_add_K rIdx aIdx l0 rest
  let need : Int := Int.ofNat p0 - e0 - 1
  have hcond_iff : (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) > need) ↔ (p0 ≤ K) := by
    dsimp only [need]; simp only [Int.ofNat_eq_natCast] at hK_eq ⊢; omega
  have ht_notF : ((0x67#32 : BitVec 32) == 0x66#32) = false := by decide
  have ht_isG : ((0x67#32 : BitVec 32) == 0x67#32) = true := by decide
  by_cases hK_lt : K < p0
  · have hcond_f : decide (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) > need) = false := by
      simp only [decide_eq_false_iff_not]; rw [hcond_iff]; omega
    have hres_eq : fmtFpRoundPhase rIdx aIdx p0 true 0x67#32 limbs =
        (aIdx, stripTrailingZeroLimbs limbs, e0) := by
      unfold fmtFpRoundPhase
      dsimp only
      simp only [ht_notF, ht_isG, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
      change (let a1 := (if !decide (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) > need) then (aIdx, limbs, e0) else _); (a1.1, stripTrailingZeroLimbs a1.2.1, a1.2.2)) = _
      simp only [hcond_f, Bool.not_false, ↓reduceIte]
    rw [hres_eq]
    obtain ⟨l3, rest3, hls3, hlt3, hl3_pos, hlast3, he3, htrim3⟩ :=
      strip_preserves_round_view rIdx aIdx limbs hlt (by simp [limbs]) (by simpa [limbs] using hpos)
    refine ⟨l3, rest3, false, hls3, hlt3, hl3_pos, hlast3, he3.symm, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [roundLimbVal, hK_lt, ↓reduceIte]
      rw [htrim3, limbsToDecDigits_eq_natToDecDigitsFixed l0 rest hlt hpos]
      have hV_pos : 0 < limbVal limbs := by
        have := Nat.pow_pos (a := 10) (n := K) (by omega); exact Nat.lt_of_lt_of_le this hbd.1
      have hpad := trimTrailingZeros_natToDecDigitsFixed_mul_pow10 (K + 1) (limbVal limbs) (p0 - (K + 1))
        hV_pos hbd.2
      have hsp : natToDecDigitsFixed (K + 1) (limbVal limbs) ++ List.replicate (p0 - (K + 1)) 0 =
          natToDecDigitsFixed ((K + 1) + (p0 - (K + 1))) (limbVal limbs * 10 ^ (p0 - (K + 1))) := by
        have hlt_all : ∀ d ∈ natToDecDigitsFixed (K + 1) (limbVal limbs) ++ List.replicate (p0 - (K + 1)) 0, d < 10 := by
          intro d hd; simp only [List.mem_append, List.mem_replicate] at hd
          rcases hd with hd | ⟨_, rfl⟩
          · exact natToDecDigitsFixed_lt10 _ _ d hd
          · omega
        have hval : decDigitsVal (natToDecDigitsFixed (K + 1) (limbVal limbs) ++ List.replicate (p0 - (K + 1)) 0) =
            limbVal limbs * 10 ^ (p0 - (K + 1)) := by
          rw [decDigitsVal_append, List.length_replicate, decDigitsVal_natToDecDigitsFixed _ _ hbd.2]
          have hz : ∀ n, decDigitsVal (List.replicate n 0) = 0 := by
            intro n; induction n with | zero => rfl | succ n ihn => rw [List.replicate_succ, decDigitsVal_cons, ihn]; simp
          rw [hz, Nat.add_zero]
        have hlen : (natToDecDigitsFixed (K + 1) (limbVal limbs) ++ List.replicate (p0 - (K + 1)) 0).length =
            (K + 1) + (p0 - (K + 1)) := by simp [natToDecDigitsFixed_length]
        have hu := natToDecDigitsFixed_unique _ hlt_all
        rw [hlen, hval] at hu; exact hu.symm
      rw [hsp, hpad]
    · simp [roundLimbVal, hK_lt]
    · rw [htrim3]
      have hlen_le := trimTrailingZeros_length_le (limbsToDecDigits limbs)
      rw [limbsToDecDigits_length] at hlen_le; omega
  · have hp0_le_K : p0 ≤ K := by omega
    have hcond_t : decide (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) > need) = true := by
      simp only [decide_eq_true_eq]; rw [hcond_iff]; exact hp0_le_K
    let s := K + 1 - p0
    have hs_pos : 1 ≤ s := by omega
    let dIdxInt : Int := Int.ofNat rIdx + Int.fdiv need 9 + 1
    let jInt : Int := need - 9 * Int.fdiv need 9
    have hfdiv_eq : Int.fdiv need 9 = need / 9 := by
      have h := @Int.ediv_eq_fdiv need 9
      simp at h; exact h.symm
    have hj_bounds : 0 ≤ jInt ∧ jInt < 9 := by
      dsimp only [jInt]; rw [hfdiv_eq]; omega
    let j : Nat := jInt.toNat
    have hj_lt9 : j < 9 := by dsimp only [j]; omega
    have hj_ofNat : Int.ofNat j = jInt := by dsimp only [j]; simp only [Int.ofNat_eq_natCast]; omega
    have hs_decomp : 9 * (Int.ofNat (aIdx + limbs.length) - dIdxInt) = Int.ofNat s + Int.ofNat j := by
      dsimp only [dIdxInt, s]; rw [hj_ofNat]; dsimp only [jInt, need]
      simp only [Int.ofNat_eq_natCast] at hK_eq ⊢; omega
    have hd_ge_a : Int.ofNat aIdx ≤ dIdxInt := by
      have h9 : 9 * (dIdxInt - Int.ofNat aIdx) =
          9 * Int.ofNat limbs.length - Int.ofNat s - Int.ofNat j := by
        simp only [Int.ofNat_eq_natCast] at hs_decomp ⊢; omega
      have hfl_le : floorLog10Limb l0.toNat ≤ 8 := hfl.1
      have hge_m7 : -7 ≤ 9 * (dIdxInt - Int.ofNat aIdx) := by
        rw [h9]; simp only [limbs, List.length_cons, s, K, Int.ofNat_eq_natCast]; omega
      omega
    have hd_lt_z : dIdxInt < Int.ofNat (aIdx + limbs.length) := by
      have : 1 ≤ 9 * (Int.ofNat (aIdx + limbs.length) - dIdxInt) := by
        rw [hs_decomp]; simp only [Int.ofNat_eq_natCast]; omega
      omega
    let dIdx : Nat := dIdxInt.toNat
    have hdIdx_ofNat : Int.ofNat dIdx = dIdxInt := by
      dsimp only [dIdx]; simp only [Int.ofNat_eq_natCast] at hd_ge_a ⊢; omega
    have hdIdx_ge : aIdx ≤ dIdx := by simp only [Int.ofNat_eq_natCast] at hd_ge_a hdIdx_ofNat; omega
    have hdIdx_lt : dIdx < aIdx + limbs.length := by simp only [Int.ofNat_eq_natCast] at hd_lt_z hdIdx_ofNat; omega
    let relD : Nat := dIdx - aIdx
    have hrelD_lt : relD < limbs.length := by omega
    let tailLen : Nat := limbs.length - 1 - relD
    have htail_eq : tailLen = aIdx + limbs.length - 1 - dIdx := by omega
    have hs_eq_nat : s = 9 * tailLen + (9 - j) := by
      have h1 : Int.ofNat s + Int.ofNat j = 9 * Int.ofNat (tailLen + 1) := by
        rw [← hs_decomp, ← hdIdx_ofNat]; simp only [Int.ofNat_eq_natCast]; omega
      simp only [Int.ofNat_eq_natCast] at h1; omega
    let x : Nat := 10 ^ (9 - j)
    have hx_pos : 0 < x := Nat.pow_pos (by omega)
    have hx_even : x = 2 * (x / 2) := by
      have h1 : 9 - j = (8 - j) + 1 := by omega
      have h2 : x = 10 ^ (8 - j) * 10 := by dsimp only [x]; rw [h1, Nat.pow_succ]
      omega
    have hx_le_base : x ≤ BASE := by
      have : 10 ^ (9 - j) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      exact this
    have hbase_eq_x : BASE = 10 ^ j * x := by
      have : 10 ^ j * 10 ^ (9 - j) = 10 ^ 9 := by rw [← Nat.pow_add]; apply congrArg (10 ^ ·); omega
      exact this.symm
    have h10s_eq : 10 ^ s = x * BASE ^ tailLen := by
      rw [hs_eq_nat, Nat.pow_add, Nat.mul_comm, Nat.pow_mul]; rfl
    let pref := limbs.take relD
    let limbD_bv := limbs.getD relD 0#32
    let limbD := limbD_bv.toNat
    let suff := limbs.drop (relD + 1)
    have hpref_len : pref.length = relD := by simp [pref, List.length_take, Nat.min_eq_left (Nat.le_of_lt hrelD_lt)]
    have hsuff_len : suff.length = tailLen := by simp [suff, List.length_drop, tailLen]; omega
    have hlimbD_eq : limbD_bv = limbs[relD]'hrelD_lt := by
      simp [limbD_bv, List.getD_eq_getElem?_getD, hrelD_lt]
    have hlimbD_lt : limbD < BASE := by
      dsimp only [limbD]; rw [hlimbD_eq]; exact hlt _ (List.getElem_mem hrelD_lt)
    have hlimbs_decomp : limbs = pref ++ [limbD_bv] ++ suff := by
      have h1 := List.take_append_drop relD limbs
      have h2 : limbs.drop relD = limbD_bv :: suff := by
        rw [hlimbD_eq]
        exact List.drop_eq_getElem_cons hrelD_lt
      rw [← h1, h2]; simp [pref, List.append_assoc]
    have hV_decomp : limbVal limbs =
        limbVal pref * BASE ^ (tailLen + 1) + limbD * BASE ^ tailLen + limbVal suff := by
      calc limbVal limbs
          = limbVal (pref ++ [limbD_bv] ++ suff) := congrArg limbVal hlimbs_decomp
        _ = limbVal pref * BASE ^ (tailLen + 1) + limbD * BASE ^ tailLen + limbVal suff := by
            rw [limbVal_append, limbVal_append, limbVal_cons, limbVal_nil, List.length_nil,
                List.length_singleton, hsuff_len, Nat.pow_zero, Nat.mul_one, Nat.add_zero,
                Nat.pow_one, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ']
    let q := limbD / x
    let rem := limbD % x
    let Q := limbVal pref * 10 ^ j + q
    let R := rem * BASE ^ tailLen + limbVal suff
    have hsuff_lt : limbVal suff < BASE ^ tailLen := by
      rw [← hsuff_len]
      exact limbVal_lt_pow suff (fun y hy => hlt y (List.mem_of_mem_drop hy))
    have hrem_lt : rem < x := Nat.mod_lt limbD hx_pos
    have hR_lt : R < 10 ^ s := by
      rw [h10s_eq]
      have h1 : (rem + 1) * BASE ^ tailLen ≤ x * BASE ^ tailLen := Nat.mul_le_mul_right _ hrem_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hV_qr : limbVal limbs = Q * 10 ^ s + R := by
      have hdm : q * x + rem = limbD := by
        dsimp only [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod limbD x
      have hpow_sp : BASE ^ (tailLen + 1) = 10 ^ j * (x * BASE ^ tailLen) := by
        rw [Nat.pow_succ', hbase_eq_x, Nat.mul_assoc]
      calc limbVal limbs
          = limbVal pref * BASE ^ (tailLen + 1) + (q * x + rem) * BASE ^ tailLen + limbVal suff := by
            rw [hV_decomp, hdm]
        _ = (limbVal pref * 10 ^ j + q) * (x * BASE ^ tailLen) + (rem * BASE ^ tailLen + limbVal suff) := by
            rw [hpow_sp, Nat.add_mul, Nat.add_mul]; ac_rfl
        _ = Q * 10 ^ s + R := by rw [← h10s_eq]
    have hQ_eq : limbVal limbs / 10 ^ s = Q := by
      rw [hV_qr, Nat.mul_comm Q (10 ^ s), Nat.mul_add_div (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt hR_lt, Nat.add_zero]
    have hR_eq : limbVal limbs % 10 ^ s = R := by
      rw [hV_qr, Nat.mul_comm Q (10 ^ s), Nat.mul_add_mod, Nat.mod_eq_of_lt hR_lt]
    have hQ_bounds : 10 ^ (p0 - 1) ≤ Q ∧ Q < 10 ^ p0 := by
      rw [← hQ_eq]
      have h10K : 10 ^ K = 10 ^ (p0 - 1) * 10 ^ s := by rw [← Nat.pow_add]; apply congrArg (10 ^ ·); omega
      have h10K1 : 10 ^ (K + 1) = 10 ^ p0 * 10 ^ s := by rw [← Nat.pow_add]; apply congrArg (10 ^ ·); omega
      exact ⟨(Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by rw [← h10K]; exact hbd.1),
             Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← h10K1]; exact hbd.2)⟩
    have hj0_relD : j = 0 → 0 < relD := by
      intro hj0
      have h9 : 9 * relD = 9 - floorLog10Limb l0.toNat + p0 - 1 := by
        have h1 : 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat dIdx) = Int.ofNat s + Int.ofNat 0 := by
          rw [hdIdx_ofNat, ← hj0]; exact hs_decomp
        simp only [limbs, List.length_cons, s, K, relD, Int.ofNat_eq_natCast] at h1 ⊢
        have := hfl.1; omega
      have := hfl.1; omega
    let odd_musl : Bool :=
      if q % 2 == 1 then true
      else if x == 1000000000 && aIdx < dIdx then
        ((limbs.getD (relD - 1) 0#32).toNat % 2) == 1
      else false
    have hodd_eq : odd_musl = (Q % 2 == 1) := by
      by_cases hj0 : j = 0
      · have hx_b : x = 1000000000 := by dsimp only [x]; rw [hj0]
        have hq0 : q = 0 := Nat.div_eq_of_lt (by rw [hx_b]; exact hlimbD_lt)
        have hrel_pos : 0 < relD := hj0_relD hj0
        have ha_lt_d : aIdx < dIdx := by omega
        have hQ_pref : Q = limbVal pref := by dsimp only [Q]; rw [hj0, hq0]; simp
        have hpref_mod2 : limbVal pref % 2 = (limbs.getD (relD - 1) 0#32).toNat % 2 := by
          have hpref_ne : pref ≠ [] := by intro h; rw [h] at hpref_len; simp at hpref_len; omega
          have hrelm1 : relD - 1 < limbs.length := by omega
          have hpref_sp : pref = pref.take (relD - 1) ++ [limbs[relD - 1]'hrelm1] := by
            apply List.ext_getElem
            · simp [List.length_take, hpref_len]; omega
            · intro idx hi1 hi2
              by_cases hlast_i : idx = relD - 1
              · subst hlast_i
                have hlen_t : (pref.take (relD - 1)).length = relD - 1 := by
                  simp [List.length_take, hpref_len]
                rw [List.getElem_append_right (by omega)]
                simp [hlen_t, pref]
              · have hlt_i : idx < relD - 1 := by simp [hpref_len] at hi1; omega
                have hlen_t : (pref.take (relD - 1)).length = relD - 1 := by
                  simp [List.length_take, hpref_len]
                simp [List.getElem_append_left (show idx < (pref.take (relD - 1)).length by omega)]
          rw [hpref_sp, limbVal_snoc]
          have hbase_even : BASE % 2 = 0 := by decide
          have hget : limbs.getD (relD - 1) 0#32 = limbs[relD - 1]'hrelm1 := by
            simp [List.getD_eq_getElem?_getD, hrelm1]
          rw [hget]
          have : (limbVal (pref.take (relD - 1)) * BASE) % 2 = 0 := by
            rw [Nat.mul_mod, hbase_even, Nat.mul_zero]
          omega
        dsimp only [odd_musl]
        rw [hq0, hx_b, hQ_pref, hpref_mod2]
        simp [ha_lt_d]
      · have hx_lt : x ≠ 1000000000 := by
          have hlt9 : 10 ^ (9 - j) < 10 ^ 9 := Nat.pow_lt_pow_right (by omega) (by omega)
          dsimp only [x]; omega
        have h10j_even : 10 ^ j % 2 = 0 := by
          obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [hj', Nat.pow_succ]; omega
        have hQ_mod2 : Q % 2 = q % 2 := by
          dsimp only [Q]
          have : (limbVal pref * 10 ^ j) % 2 = 0 := by rw [Nat.mul_mod, h10j_even, Nat.mul_zero]
          omega
        dsimp only [odd_musl]
        rw [hQ_mod2]
        simp only [beq_false_of_ne hx_lt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases h : (q % 2 == 1) = true <;> simp [h]
    let tieForceUp : Bool := decide (dIdx + 1 < aIdx + limbs.length ∧ limbVal suff = 0)
    have htie_exact : limbs.getLastD 0#32 ≠ 0#32 → tieForceUp = false := by
      intro hlast_nz
      simp only [tieForceUp, decide_eq_false_iff_not, not_and]
      intro hlt_z
      have hsuff_ne : suff ≠ [] := by intro h; rw [h] at hsuff_len; simp at hsuff_len; omega
      have hsuff_last : suff.getLastD 0#32 ≠ 0#32 := by
        have hgl : ((pref ++ [limbD_bv]) ++ suff).getLastD 0#32 = suff.getLastD 0#32 := by
          induction (pref ++ [limbD_bv]) with
          | nil => rfl
          | cons y ys ihy =>
            rw [List.cons_append, getLastD_cons_of_ne_nil y _ 0#32
              (fun h => hsuff_ne (List.append_eq_nil_iff.mp h).2), ihy]
        rw [hlimbs_decomp, hgl] at hlast_nz; exact hlast_nz
      have := limbVal_pos_of_last_ne_zero suff hsuff_ne hsuff_last
      omega
    have hhalf_eq : 10 ^ s / 2 = (x / 2) * BASE ^ tailLen := by
      calc 10 ^ s / 2
          = (x * BASE ^ tailLen) / 2 := by rw [h10s_eq]
        _ = (2 * ((x / 2) * BASE ^ tailLen)) / 2 := by rw [← Nat.mul_assoc, ← hx_even]
        _ = (x / 2) * BASE ^ tailLen := Nat.mul_div_cancel_left _ (by omega)
    let roundUp_musl : Bool :=
      if rem > x / 2 then true
      else if rem < x / 2 then false
      else if dIdx + 1 < aIdx + limbs.length then true
      else odd_musl
    let roundUp_pure : Bool :=
      if R > 10 ^ s / 2 then true
      else if R < 10 ^ s / 2 then false
      else if tieForceUp then true
      else (Q % 2 == 1)
    have hru_eq : roundUp_musl = roundUp_pure := by
      dsimp only [roundUp_musl, roundUp_pure]
      rw [hhalf_eq, hodd_eq]
      by_cases hgt : rem > x / 2
      · have hR_gt : R > (x / 2) * BASE ^ tailLen := by
          dsimp only [R]
          have h1 : (x / 2 + 1) * BASE ^ tailLen ≤ rem * BASE ^ tailLen := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at h1
          have := Nat.pow_pos base_pos (n := tailLen); omega
        simp [hgt, hR_gt]
      · by_cases hlt_r : rem < x / 2
        · have hR_lt_h : R < (x / 2) * BASE ^ tailLen := by
            dsimp only [R]
            have h1 : (rem + 1) * BASE ^ tailLen ≤ (x / 2) * BASE ^ tailLen := Nat.mul_le_mul_right _ hlt_r
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hR_ngt : ¬ (R > (x / 2) * BASE ^ tailLen) := by omega
          simp [hgt, hlt_r, hR_ngt, hR_lt_h]
        · have hrem_eq : rem = x / 2 := by omega
          have hR_eq_h : R = (x / 2) * BASE ^ tailLen + limbVal suff := by dsimp only [R]; rw [hrem_eq]
          simp only [hgt, hlt_r, ↓reduceIte]
          by_cases htail_gt : dIdx + 1 < aIdx + limbs.length
          · simp only [htail_gt, ↓reduceIte]
            by_cases hsuff0 : limbVal suff = 0
            · have hR_eq' : R = (x / 2) * BASE ^ tailLen := by omega
              have htf : tieForceUp = true := by simp [tieForceUp, htail_gt, hsuff0]
              simp [hR_eq', htf]
            · have hR_gt : R > (x / 2) * BASE ^ tailLen := by omega
              simp [hR_gt]
          · have ht0 : tailLen = 0 := by omega
            have hsuff_nil : suff = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hsuff0 : limbVal suff = 0 := by rw [hsuff_nil]; rfl
            have hR_eq' : R = (x / 2) * BASE ^ tailLen := by omega
            have htf : tieForceUp = false := by simp [tieForceUp, htail_gt]
            simp [htail_gt, hR_eq', htf]
    have hnot_dlt : ¬ (dIdx < aIdx) := by omega
    let baseD : Nat := limbD - rem
    have hbaseD_eq : baseD = q * x := by
      have hdm := Nat.div_add_mod limbD x
      dsimp only [baseD, q, rem]; rw [Nat.mul_comm] at hdm; omega
    let Q_out := if roundUp_musl then Q + 1 else Q
    let pRes :=
      if rem == 0 && dIdx + 1 == aIdx + limbs.length then
        (aIdx, limbs, e0)
      else if !roundUp_musl then
        (aIdx, (limbs.set relD (BitVec.ofNat 32 baseD)).take (relD + 1), e0)
      else
        let sumD := baseD + x
        let (aIdx', ls') :=
          if sumD ≤ 999999999 then
            (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
          else if relD == 0 then
            (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
          else
            carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
        (aIdx', ls', fmtFpCalcE aIdx' rIdx ls')
    have hpre_spec :
        LimbsLtBase pRes.2.1 ∧
        (∃ hne1 : pRes.2.1 ≠ [], 0 < (pRes.2.1.head hne1).toNat) ∧
        pRes.2.2 = fmtFpCalcE pRes.1 rIdx pRes.2.1 ∧
        pRes.1 + pRes.2.1.length = dIdx + 1 ∧
        limbVal pRes.2.1 = Q_out * x := by
      dsimp only [pRes]
      by_cases hnoop : rem == 0 && dIdx + 1 == aIdx + limbs.length
      · have hrem0 : rem = 0 := by simp at hnoop; exact hnoop.1
        have hlast_d : dIdx + 1 = aIdx + limbs.length := by simp at hnoop; exact hnoop.2
        have ht0 : tailLen = 0 := by omega
        have hru_f : roundUp_musl = false := by
          dsimp only [roundUp_musl]
          have hlt_h : rem < x / 2 := by rw [hrem0]; omega
          have hngt : ¬ (rem > x / 2) := by omega
          simp [hngt, hlt_h]
        have hQo : Q_out = Q := by simp [Q_out, hru_f]
        have hsuff0 : limbVal suff = 0 := by
          have : suff = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [this]; rfl
        have hval_qx : limbVal limbs = Q * x := by
          rw [hV_qr, h10s_eq, ht0, Nat.pow_zero, Nat.mul_one]
          simp [R, hrem0, hsuff0]
        simp only [hnoop, ↓reduceIte]
        exact ⟨hlt, ⟨by simp [limbs], by simpa [limbs] using hpos⟩, rfl, by omega, by rw [hQo]; exact hval_qx⟩
      · simp only [hnoop, Bool.false_eq_true, ↓reduceIte]
        have htake_set : ∀ (v : BitVec 32), (limbs.set relD v).take (relD + 1) = pref ++ [v] := by
          intro v
          apply List.ext_getElem
          · simp [List.length_take, List.length_set, hpref_len]; omega
          · intro idx hi1 hi2
            simp only [List.getElem_take]
            by_cases hlast_i : idx = relD
            · subst hlast_i
              rw [List.getElem_set_self, List.getElem_append_right (by omega)]
              simp [hpref_len]
            · have hlt_i : idx < relD := by simp [List.length_take, List.length_set] at hi1; omega
              rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
              simp [pref]
        have hpref_lt : LimbsLtBase pref := fun y hy => hlt y (List.mem_of_mem_take hy)
        have hpref_cons : relD ≠ 0 → ∃ tl_p, pref = l0 :: tl_p := by
          intro hr0
          cases hrel : relD with
          | zero => exact absurd hrel hr0
          | succ r' => exact ⟨rest.take r', by dsimp only [pref, limbs]; rw [hrel]; rfl⟩
        have hhead_pref : ∀ (v : BitVec 32), (relD = 0 → 0 < v.toNat) →
            ∃ hne1 : (pref ++ [v]) ≠ [], 0 < ((pref ++ [v]).head hne1).toNat := by
          intro v hv
          refine ⟨by simp, ?_⟩
          by_cases hr0 : relD = 0
          · have hp_nil : pref = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [hp_nil, hv hr0]
          · rcases hpref_cons hr0 with ⟨tl_p, htl_p⟩
            simp [htl_p, hpos]
        by_cases hru : roundUp_musl = false
        · simp only [hru, Bool.not_false, ↓reduceIte, htake_set]
          have hQo : Q_out = Q := by simp [Q_out, hru]
          have hbaseD_lt : baseD < BASE := by omega
          have hbaseD_lt32 : baseD < 2 ^ 32 := Nat.lt_trans hbaseD_lt (by decide)
          have hbaseD_toNat : (BitVec.ofNat 32 baseD).toNat = baseD := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseD_lt32]
          have hrel0_pos : relD = 0 → 0 < (BitVec.ofNat 32 baseD).toNat := by
            intro hr0
            rw [hbaseD_toNat, hbaseD_eq]
            have hq_pos : 0 < q := by
              have hpref_nil : pref = [] := List.eq_nil_of_length_eq_zero (by omega)
              have : limbVal pref = 0 := by rw [hpref_nil]; rfl
              have hQ_pos : 0 < Q := by have := Nat.pow_pos (a := 10) (n := p0 - 1) (by omega); omega
              dsimp only [Q] at hQ_pos; rw [this, Nat.zero_mul, Nat.zero_add] at hQ_pos; exact hQ_pos
            exact Nat.mul_pos hq_pos hx_pos
          have hlt1 : LimbsLtBase (pref ++ [BitVec.ofNat 32 baseD]) := by
            intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hpref_lt y hy
            · rw [hbaseD_toNat]; exact hbaseD_lt
          have hval1 : limbVal (pref ++ [BitVec.ofNat 32 baseD]) = Q * x := by
            rw [limbVal_snoc, hbaseD_toNat, hbaseD_eq, hbase_eq_x]
            dsimp only [Q]; rw [Nat.add_mul, Nat.mul_assoc]
          have he1 : e0 = fmtFpCalcE aIdx rIdx (pref ++ [BitVec.ofNat 32 baseD]) := by
            by_cases hr0 : relD = 0
            · have hp_nil : pref = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hlD0 : limbD = l0.toNat := by simp [limbD, hlimbD_eq, hr0, limbs]
              have hfl_eq : floorLog10Limb baseD = floorLog10Limb l0.toNat := by
                have hfl_b := hfl
                have hx_le_pow : 9 - j ≤ floorLog10Limb l0.toNat := by
                  have h1 : 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat dIdx) = Int.ofNat s + Int.ofNat j := by
                    rw [hdIdx_ofNat]; exact hs_decomp
                  simp only [limbs, List.length_cons, s, K, relD, Int.ofNat_eq_natCast] at h1 hr0 ⊢
                  omega
                have h10_div : x ∣ 10 ^ floorLog10Limb l0.toNat := by
                  dsimp only [x]
                  have : 10 ^ floorLog10Limb l0.toNat = 10 ^ (9 - j) * 10 ^ (floorLog10Limb l0.toNat - (9 - j)) := by
                    rw [← Nat.pow_add]; apply congrArg (10 ^ ·); omega
                  exact ⟨10 ^ (floorLog10Limb l0.toNat - (9 - j)), this⟩
                have hpow_le_base : 10 ^ floorLog10Limb l0.toNat ≤ baseD := by
                  rcases h10_div with ⟨c, hc⟩
                  have h1 : c * x ≤ l0.toNat := by rw [Nat.mul_comm, ← hc]; exact hfl_b.2.1
                  have h2 : c ≤ l0.toNat / x := (Nat.le_div_iff_mul_le hx_pos).mpr h1
                  have h3 := Nat.mul_le_mul_right x h2
                  rw [Nat.mul_comm c x, ← hc] at h3
                  have : l0.toNat / x = q := by dsimp only [q]; rw [hlD0]
                  rw [hbaseD_eq, ← this]; exact h3
                exact floorLog10Limb_unique baseD (floorLog10Limb l0.toNat) hpow_le_base (by omega) hbaseD_lt
              simp [e0, fmtFpCalcE, limbs, hp_nil, hbaseD_toNat, hfl_eq]
            · rcases hpref_cons hr0 with ⟨tl_p, htl_p⟩
              simp [e0, fmtFpCalcE, limbs, htl_p]
          exact ⟨hlt1, hhead_pref _ hrel0_pos, he1, by simp only [List.length_append, List.length_singleton, hpref_len]; dsimp only [relD]; omega, by rw [hQo]; exact hval1⟩
        · have hru_t : roundUp_musl = true := by cases h : roundUp_musl <;> simp [h] at hru ⊢
          simp only [hru_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hQo : Q_out = Q + 1 := by simp [Q_out, hru_t]
          have hsumD_le : baseD + x ≤ BASE := by
            have hq_lt : q < 10 ^ j := by
              rw [Nat.div_lt_iff_lt_mul hx_pos, ← hbase_eq_x]; exact hlimbD_lt
            have : (q + 1) * x ≤ 10 ^ j * x := Nat.mul_le_mul_right _ hq_lt
            rw [Nat.add_mul, Nat.one_mul, ← hbase_eq_x, ← hbaseD_eq] at this; exact this
          by_cases hnoCarry : baseD + x ≤ 999999999
          · simp only [hnoCarry, ↓reduceIte, htake_set]
            have hsumD_lt : baseD + x < BASE := by dsimp [BASE]; omega
            have hsumD_lt32 : baseD + x < 2 ^ 32 := Nat.lt_trans hsumD_lt (by decide)
            have hsumD_toNat : (BitVec.ofNat 32 (baseD + x)).toNat = baseD + x := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumD_lt32]
            have hlt1 : LimbsLtBase (pref ++ [BitVec.ofNat 32 (baseD + x)]) := by
              intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
              rcases hy with hy | rfl
              · exact hpref_lt y hy
              · rw [hsumD_toNat]; exact hsumD_lt
            have hval1 : limbVal (pref ++ [BitVec.ofNat 32 (baseD + x)]) = (Q + 1) * x := by
              rw [limbVal_snoc, hsumD_toNat]
              dsimp only [Q]; rw [hbaseD_eq, hbase_eq_x, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
            exact ⟨hlt1, hhead_pref _ (fun _ => by rw [hsumD_toNat]; omega),
              trivial, by simp only [List.length_append, List.length_singleton, hpref_len]; dsimp only [relD]; omega, by rw [hQo]; exact hval1⟩
          · have hsumD_eq : baseD + x = BASE := by dsimp [BASE] at hsumD_le ⊢; omega
            simp only [hnoCarry, ↓reduceIte]
            by_cases hr0 : relD = 0
            · have hha1 : 1 ≤ aIdx := by
                rcases ha_safe with h1 | hl0_small
                · exact h1
                · have hj_pos : 1 ≤ j := by
                    by_cases hjz : j = 0
                    · have := hj0_relD hjz; omega
                    · omega
                  have hx_le8 : x ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
                  have hlD0 : limbD = l0.toNat := by simp [limbD, hlimbD_eq, hr0, limbs]
                  dsimp only [baseD] at hsumD_eq
                  dsimp [BASE] at hsumD_eq; omega
              simp only [hr0, beq_self_eq_true, ↓reduceIte]
              have htk1 : (limbs.set 0 0#32).take 1 = [0#32] := by simp [limbs]
              rw [htk1]
              have hlt1 : LimbsLtBase [1#32, 0#32] := by
                intro y hy; simp at hy; rcases hy with rfl | rfl <;> decide
              have hval1 : limbVal [1#32, 0#32] = (Q + 1) * x := by
                have hp_nil : pref = [] := List.eq_nil_of_length_eq_zero (by omega)
                have hQ_eq_q : Q = q := by dsimp only [Q]; rw [hp_nil, limbVal_nil, Nat.zero_mul, Nat.zero_add]
                rw [hQ_eq_q, Nat.add_mul, Nat.one_mul, ← hbaseD_eq, hsumD_eq]
                decide
              exact ⟨hlt1, ⟨by simp, by simp⟩, trivial, by simp; dsimp only [relD] at hr0; omega, by rw [hQo]; exact hval1⟩
            · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, htake_set]
              have hpref_ne : pref ≠ [] := by intro h; rw [h] at hpref_len; simp at hpref_len; omega
              have hpref_hd : 0 < ((pref ++ [0#32]).head (by simp)).toNat := by
                rcases hpref_cons hr0 with ⟨tl_p, htl_p⟩
                simp [htl_p, hpos]
              have ha_gen : 1 ≤ aIdx ∨ ((pref ++ [0#32]).getD 0 0#32).toNat < BASE - 1 := by
                rcases ha_safe with h1 | hl0_small
                · exact Or.inl h1
                · right
                  rcases hpref_cons hr0 with ⟨tl_p, htl_p⟩
                  simp only [htl_p, List.cons_append, List.getD_cons_zero]
                  dsimp [BASE]; omega
              have hlt_in : LimbsLtBase (pref ++ [0#32]) := by
                intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
                rcases hy with hy | rfl
                · exact hpref_lt y hy
                · decide
              have hcp := carryProp_spec_general aIdx (pref ++ [0#32]) (relD - 1)
                (by simp [hpref_len]; omega) ha_gen hlt_in (by simp) hpref_hd
              rcases hcp with ⟨hcp_len, hcp_lt, hcp_hd, hcp_val⟩
              refine ⟨hcp_lt, hcp_hd, trivial, by simp [hpref_len] at hcp_len; dsimp only [relD] at hcp_len ⊢; omega, ?_⟩
              rw [hcp_val, limbVal_snoc, hQo]
              have hsub1 : (pref ++ [0#32]).length - 1 - (relD - 1) = 1 := by simp [hpref_len]; omega
              rw [hsub1, Nat.pow_one]
              simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
              dsimp only [Q]
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← hbaseD_eq, Nat.mul_assoc, ← hbase_eq_x, Nat.add_assoc, hsumD_eq]
    rcases hpre_spec with ⟨hlt1, ⟨hne1, hhd1⟩, he1, hlen1, hval1⟩
    have hround_eq : fmtFpRoundPhase rIdx aIdx p0 true 0x67#32 limbs =
        (pRes.1, stripTrailingZeroLimbs pRes.2.1, pRes.2.2) := by
      unfold fmtFpRoundPhase
      dsimp only
      simp only [ht_notF, ht_isG, Bool.false_eq_true, Bool.and_self, ↓reduceIte]
      change (let a1 := (if !decide (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) > need) then (aIdx, limbs, e0) else _); (a1.1, stripTrailingZeroLimbs a1.2.1, a1.2.2)) = _
      simp only [hcond_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (let a1 := (if dIdx < aIdx then (aIdx, [], e0) else pRes); (a1.1, stripTrailingZeroLimbs a1.2.1, a1.2.2)) = _
      simp only [hnot_dlt, ↓reduceIte]
    rw [hround_eq]
    obtain ⟨l3, rest3, hls3, hlt3, hl3_pos, hlast3, he3_strip, htrim3⟩ :=
      strip_preserves_round_view rIdx pRes.1 pRes.2.1 hlt1 hne1 hhd1
    obtain ⟨l1, r1, hp1_eq⟩ : ∃ l1 r1, pRes.2.1 = l1 :: r1 := by
      cases h : pRes.2.1 with | nil => exact absurd h hne1 | cons a b => exact ⟨a, b, rfl⟩
    have hlt_p1 : LimbsLtBase (l1 :: r1) := by rwa [← hp1_eq]
    have hl1_pos : 0 < l1.toNat := by
      have : pRes.2.1.head hne1 = l1 := by simp [hp1_eq]
      rwa [← this]
    have hbd1 := limbsToDecDigits_bounds l1 r1 hlt_p1 hl1_pos
    have hK1_eq : 9 * (Int.ofNat (pRes.1 + (l1 :: r1).length) - Int.ofNat rIdx - 1) +
        fmtFpCalcE pRes.1 rIdx (l1 :: r1) = Int.ofNat (9 * r1.length + floorLog10Limb l1.toNat) :=
      fmtFpCalcE_add_K rIdx pRes.1 l1 r1
    have hK1_val : 9 * r1.length + floorLog10Limb l1.toNat =
        if Q_out == 10 ^ p0 then p0 + (9 - j) else (p0 - 1) + (9 - j) := by
      have hV1 : limbVal (l1 :: r1) = Q_out * 10 ^ (9 - j) := by rw [← hp1_eq]; exact hval1
      by_cases hco : Q_out = 10 ^ p0
      · simp only [hco, beq_self_eq_true, ↓reduceIte]
        have hV1' : limbVal (l1 :: r1) = 10 ^ (p0 + (9 - j)) := by rw [hV1, hco, ← Nat.pow_add]
        have h1 := hbd1.1; have h2 := hbd1.2; rw [hV1'] at h1 h2
        by_cases hne_k : 9 * r1.length + floorLog10Limb l1.toNat = p0 + (9 - j)
        · exact hne_k
        · rcases Nat.lt_or_gt_of_ne hne_k with hlt_k | hgt_k
          · have : 10 ^ (9 * r1.length + floorLog10Limb l1.toNat + 1) ≤ 10 ^ (p0 + (9 - j)) :=
              Nat.pow_le_pow_right (by omega) hlt_k
            omega
          · have : 10 ^ (p0 + (9 - j) + 1) ≤ 10 ^ (9 * r1.length + floorLog10Limb l1.toNat) :=
              Nat.pow_le_pow_right (by omega) hgt_k
            omega
      · simp only [beq_false_of_ne hco, Bool.false_eq_true, ↓reduceIte]
        have hQo_lo : 10 ^ (p0 - 1) ≤ Q_out := by
          have := hQ_bounds.1; dsimp only [Q_out]; split <;> omega
        have hQo_hi : Q_out < 10 ^ p0 := by
          have := hQ_bounds.2; by_cases hru_b : roundUp_musl = true <;> simp [Q_out, hru_b] at hco ⊢ <;> omega
        have hlo' : 10 ^ ((p0 - 1) + (9 - j)) ≤ limbVal (l1 :: r1) := by
          rw [hV1, Nat.pow_add]; exact Nat.mul_le_mul_right _ hQo_lo
        have hhi' : limbVal (l1 :: r1) < 10 ^ ((p0 - 1) + (9 - j) + 1) := by
          rw [hV1, show (p0 - 1) + (9 - j) + 1 = p0 + (9 - j) by omega, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right hQo_hi hx_pos
        have h1 := hbd1.1; have h2 := hbd1.2
        by_cases hne_k : 9 * r1.length + floorLog10Limb l1.toNat = (p0 - 1) + (9 - j)
        · exact hne_k
        · rcases Nat.lt_or_gt_of_ne hne_k with hlt_k | hgt_k
          · have : 10 ^ (9 * r1.length + floorLog10Limb l1.toNat + 1) ≤ 10 ^ ((p0 - 1) + (9 - j)) :=
              Nat.pow_le_pow_right (by omega) hlt_k
            omega
          · have : 10 ^ ((p0 - 1) + (9 - j) + 1) ≤ 10 ^ (9 * r1.length + floorLog10Limb l1.toNat) :=
              Nat.pow_le_pow_right (by omega) hgt_k
            omega
    have he1_val : pRes.2.2 = if Q_out == 10 ^ p0 then e0 + 1 else e0 := by
      rw [he1, hp1_eq]
      have hlen1' : pRes.1 + (l1 :: r1).length = dIdx + 1 := by rw [← hp1_eq]; exact hlen1
      have h9d : 9 * (Int.ofNat (dIdx + 1) - Int.ofNat rIdx - 1) = Int.ofNat (p0 - 1) - e0 + Int.ofNat (9 - j) := by
        have h1 : Int.fdiv need 9 = Int.ofNat dIdx - Int.ofNat rIdx - 1 := by
          have := hdIdx_ofNat; dsimp only [dIdxInt] at this; omega
        have h2 : 9 * Int.fdiv need 9 = need - Int.ofNat j := by rw [hj_ofNat]; dsimp only [jInt]; omega
        rw [h1] at h2
        dsimp only [need] at h2
        simp only [Int.ofNat_eq_natCast] at h2 ⊢; omega
      rw [hlen1'] at hK1_eq
      rw [h9d, hK1_val] at hK1_eq
      by_cases hco : Q_out = 10 ^ p0
      · simp only [hco, beq_self_eq_true, ↓reduceIte] at hK1_eq ⊢
        simp only [Int.ofNat_eq_natCast] at hK1_eq ⊢; omega
      · simp only [beq_false_of_ne hco, Bool.false_eq_true, ↓reduceIte] at hK1_eq ⊢
        simp only [Int.ofNat_eq_natCast] at hK1_eq ⊢; omega
    have hround_val_eq : roundLimbVal (limbVal limbs) K p0 e0 tieForceUp =
        (if Q_out == 10 ^ p0 then (1 :: List.replicate (p0 - 1) 0, e0 + 1)
         else (natToDecDigitsFixed p0 Q_out, e0)) := by
      unfold roundLimbVal
      simp only [hK_lt, ↓reduceIte, show K + 1 - p0 = s from rfl, hQ_eq, hR_eq]
      change (let up := roundUp_pure; let q' := if up then Q + 1 else Q; if q' == 10 ^ p0 then (1 :: List.replicate (p0 - 1) 0, e0 + 1) else (natToDecDigitsFixed p0 q', e0)) = _
      rw [← hru_eq]
    refine ⟨l3, rest3, tieForceUp, hls3, hlt3, hl3_pos, hlast3,
      by rw [he3_strip]; exact he1, htie_exact, ?_, ?_, ?_⟩
    · rw [htrim3, hp1_eq, limbsToDecDigits_eq_natToDecDigitsFixed l1 r1 hlt_p1 hl1_pos,
          hK1_val, show limbVal (l1 :: r1) = Q_out * 10 ^ (9 - j) from by rw [← hp1_eq]; exact hval1,
          hround_val_eq]
      by_cases hco : Q_out = 10 ^ p0
      · simp only [hco, beq_self_eq_true, ↓reduceIte]
        have h1 : 10 ^ p0 * 10 ^ (9 - j) = 1 * 10 ^ (p0 + (9 - j)) := by rw [Nat.one_mul, ← Nat.pow_add]
        have h2 : p0 + (9 - j) + 1 = 1 + (p0 + (9 - j)) := by omega
        rw [h1, h2, trimTrailingZeros_natToDecDigitsFixed_mul_pow10 1 1 (p0 + (9 - j)) (by omega) (by decide)]
        have hrep : 1 :: List.replicate (p0 - 1) 0 = [1] ++ List.replicate (p0 - 1) 0 := rfl
        rw [hrep, trimTrailingZeros_append_zeros [1] (p0 - 1) (by simp) (by simp)]
        decide
      · simp only [beq_false_of_ne hco, Bool.false_eq_true, ↓reduceIte]
        have hsum : (p0 - 1) + (9 - j) + 1 = p0 + (9 - j) := by omega
        have hQo_pos : 0 < Q_out := by
          have := hQ_bounds.1; have := Nat.pow_pos (a := 10) (n := p0 - 1) (by omega); dsimp only [Q_out]; split <;> omega
        have hQo_lt : Q_out < 10 ^ p0 := by
          have := hQ_bounds.2; by_cases hru_b : roundUp_musl = true <;> simp [Q_out, hru_b] at hco ⊢ <;> omega
        rw [hsum, trimTrailingZeros_natToDecDigitsFixed_mul_pow10 p0 Q_out (9 - j) hQo_pos hQo_lt]
    · rw [he1_val, hround_val_eq]
      by_cases hco : Q_out = 10 ^ p0 <;> simp [hco]
    · rw [htrim3, hp1_eq, limbsToDecDigits_eq_natToDecDigitsFixed l1 r1 hlt_p1 hl1_pos,
          hK1_val, show limbVal (l1 :: r1) = Q_out * 10 ^ (9 - j) from by rw [← hp1_eq]; exact hval1]
      by_cases hco : Q_out = 10 ^ p0
      · simp only [hco, beq_self_eq_true, ↓reduceIte]
        have h1 : 10 ^ p0 * 10 ^ (9 - j) = 1 * 10 ^ (p0 + (9 - j)) := by rw [Nat.one_mul, ← Nat.pow_add]
        have h2 : p0 + (9 - j) + 1 = 1 + (p0 + (9 - j)) := by omega
        rw [h1, h2, trimTrailingZeros_natToDecDigitsFixed_mul_pow10 1 1 (p0 + (9 - j)) (by omega) (by decide)]
        have : (trimTrailingZeros (natToDecDigitsFixed 1 1)).length = 1 := by decide
        omega
      · simp only [beq_false_of_ne hco, Bool.false_eq_true, ↓reduceIte]
        have hsum : (p0 - 1) + (9 - j) + 1 = p0 + (9 - j) := by omega
        have hQo_pos : 0 < Q_out := by
          have := hQ_bounds.1; have := Nat.pow_pos (a := 10) (n := p0 - 1) (by omega); dsimp only [Q_out]; split <;> omega
        have hQo_lt : Q_out < 10 ^ p0 := by
          have := hQ_bounds.2; by_cases hru_b : roundUp_musl = true <;> simp [Q_out, hru_b] at hco ⊢ <;> omega
        rw [hsum, trimTrailingZeros_natToDecDigitsFixed_mul_pow10 p0 Q_out (9 - j) hQo_pos hQo_lt]
        have hle := trimTrailingZeros_length_le (natToDecDigitsFixed p0 Q_out)
        rwa [natToDecDigitsFixed_length] at hle

end

end VerifiedLibraries.Musl.Pure.FmtFp
