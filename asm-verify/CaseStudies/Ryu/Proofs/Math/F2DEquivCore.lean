/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.F2DEquivStep4

/-!
# Step 3 of `f2d`: generic assembly of the Step 4 entry facts (`CaseStudies.Ryu.Proofs.F2DEquivCore`)

- **Role**: `Role::Proof` (untrusted). Pure arithmetic shared by the `e2 ≥ 0` and `e2 < 0`
  branches of `f2dStep3`. Both branches compute (exactly, by `F2DTable`) the floors at level `q`
  of the spec's scaled interval `[(4m - 1 - sh) S, (4m + 2) S]` with centre `4 m S`, where
  `S = 2^e2` (resp. `5^-e2`) and `10^q ≤ S < 10^(q+1)`.
- **Key exports**: `F2DEq.Hyp` (what a branch must establish), `F2DEq.step4_of`
  (`f2dStep4` equals the spec's tail), `F2DEq.sane_of`, `F2DEq.side_of`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace F2DEq

/-! ## 1. The scaled interval -/

/-- `(4m - 1 - sh) · S`. -/
@[expose] def fL (m sh S : Nat) : Nat := (4 * m - 1 - sh) * S
/-- `4m · S`. -/
@[expose] def fC (m S : Nat) : Nat := 4 * m * S
/-- `(4m + 2) · S`. -/
@[expose] def fH (m S : Nat) : Nat := (4 * m + 2) * S
/-- The spec's lower end after the parity adjustment. -/
@[expose] def fWl (m sh S : Nat) : Nat := if m % 2 = 0 then fL m sh S else fL m sh S + 1
/-- The spec's upper end after the parity adjustment. -/
@[expose] def fWh (m S : Nat) : Nat := if m % 2 = 0 then fH m S else fH m S - 1

theorem fL_eq (m sh S : Nat) (hm : 1 ≤ m) (hsh : sh ≤ 1) :
    fL m sh S + S + sh * S = 4 * (m * S) := by
  unfold fL
  rw [show (4 * m - 1 - sh) * S + S + sh * S = ((4 * m - 1 - sh) + 1 + sh) * S by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul], ← Nat.mul_assoc]
  congr 1; omega

theorem fC_eq (m S : Nat) : fC m S = 4 * (m * S) := by unfold fC; rw [Nat.mul_assoc]

theorem fH_eq (m S : Nat) : fH m S = 4 * (m * S) + 2 * S := by
  unfold fH; rw [Nat.add_mul, Nat.mul_assoc]

theorem fW_bounds (m sh S : Nat) :
    fL m sh S ≤ fWl m sh S ∧ fWl m sh S ≤ fL m sh S + 1 ∧ fH m S - 1 ≤ fWh m S ∧
      fWh m S ≤ fH m S := by
  unfold fWl fWh; split <;> omega

/-! ## 2. Level arithmetic -/

theorem pred_div_of_dvd (H n : Nat) (h : 10 ^ n ∣ H) (hH : 1 ≤ H) :
    (H - 1) / 10 ^ n = H / 10 ^ n - 1 := by
  obtain ⟨t, rfl⟩ := h
  have hX : 0 < 10 ^ n := Nat.pow_pos (by decide)
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; omega
    · exact h0
  rw [Nat.mul_div_cancel_left _ hX]
  have hsplit : 10 ^ n * t - 1 = (10 ^ n - 1) + 10 ^ n * (t - 1) := by
    have : 10 ^ n * t = 10 ^ n * (t - 1) + 10 ^ n := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  rw [hsplit, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem pred_div_of_not_dvd (H n : Nat) (h : ¬ 10 ^ n ∣ H) : (H - 1) / 10 ^ n = H / 10 ^ n := by
  have hX : 0 < 10 ^ n := Nat.pow_pos (by decide)
  have hr : H % 10 ^ n ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have hdm := Nat.div_add_mod H (10 ^ n)
  have hlt := Nat.mod_lt H hX
  have hsplit : H - 1 = (H % 10 ^ n - 1) + 10 ^ n * (H / 10 ^ n) := by omega
  rw [hsplit, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem mul_lvc_lt (x s : Nat) : 10 ^ s * lvc x s < x + 10 ^ s := by
  have hP : 0 < 10 ^ s := Nat.pow_pos (by decide)
  have := Nat.mul_div_le (x + 10 ^ s - 1) (10 ^ s)
  unfold lvc; omega

theorem lv_pred (C q : Nat) (hq : q ≠ 0) : lv C q = C / 10 ^ (q - 1) / 10 := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [lv_succ]; rfl

theorem ldAt_pos (C q : Nat) (hq : q ≠ 0) : ldAt C q = C / 10 ^ (q - 1) % 10 := by
  unfold ldAt; simp [hq]

/-- `tzAt` above the entry level splits into the entry level, the entry digit and the rest. -/
theorem tzAt_split (C q n : Nat) :
    tzAt C (q + n + 1) = (tzAt C q && ldAt C q == 0 && tzAt (lv C q) (n + 1)) := by
  rw [← tzAt_succ]
  simp only [tzAt_succ_eq]
  have h := @Nat.mod_mul (10 ^ q) (10 ^ n) C
  rw [← Nat.pow_add] at h
  have hp : 0 < 10 ^ q := Nat.pow_pos (by decide)
  unfold lv
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  rw [h, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · omega
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩

/-- A `5` at digit `q + n` above a run of zeros forces digit `q - 1` to be `0` when
    `25 · 10^(q-1) ∣ C`. -/
theorem ld_zero_of_25 (C q n : Nat) (hq : q ≠ 0) (h25 : 25 * 10 ^ (q - 1) ∣ C)
    (h5 : ldAt C (q + n + 1) = 5) (htz : tzAt (lv C q) (n + 1) = true) : ldAt C q = 0 := by
  rw [ldAt_pos C q hq]
  rw [ldAt_succ, show q + n = (q - 1) + (n + 1) by omega, lv_add] at h5
  rw [lv_pred C q hq, tzAt_succ_eq] at htz
  generalize hX : C / 10 ^ (q - 1) = X at h5 htz
  have h25X : 25 ∣ X := by
    obtain ⟨t, rfl⟩ := h25
    have hP : 0 < 10 ^ (q - 1) := Nat.pow_pos (by decide)
    rw [← hX, Nat.mul_comm 25, Nat.mul_assoc, Nat.mul_div_cancel_left _ hP]
    exact Nat.dvd_mul_right _ _
  obtain ⟨t, rfl⟩ := h25X
  simp only [beq_iff_eq] at htz
  unfold lv at h5
  rcases n with _ | n
  · simp at h5; omega
  · have h10 : (10 : Nat) ∣ 10 ^ (n + 1) := Nat.dvd_of_mod_eq_zero (by simp [Nat.pow_succ])
    have := Nat.mod_mod_of_dvd (25 * t / 10) h10
    rw [htz] at this
    omega

/-! ## 3. Step 3 contexts and the branch obligations -/

/-- The Step 4 context of a branch with significand `m`, `mmShift = sh`, scale `S` and entry
    level `q`; `lrd` / `vrTz` are Step 3's `last_removed_digit` / `vr_is_trailing_zeros`. -/
@[expose] def ctx (m sh S q lrd : Nat) (vrTz : Bool) : S4Ctx :=
  { wl := fWl m sh S, C := fC m S, wh := fWh m S, lo := fL m sh S, q := q, lrdE := lrd,
    vrTzE := vrTz, ab := m % 2 == 0 }

/-- Step 3's `last_removed_digit` in terms of the exact floors. -/
@[expose] def lrdOf (m sh S q : Nat) : Nat :=
  if q ≠ 0 ∧ wsub32 (fH m S / 10 ^ q) 1 / 10 ≤ fL m sh S / 10 ^ q / 10 then
    fC m S / 10 ^ (q - 1) % 2 ^ 32 % 10
  else 0

/-- The admissible forms of Step 3's `vp`. -/
@[expose] def VpOk (vp m S q : Nat) : Prop :=
  (m % 2 = 0 ∧ vp = fH m S / 10 ^ q) ∨
  (m % 2 ≠ 0 ∧ 10 ^ q ∣ fH m S ∧ vp = fH m S / 10 ^ q - 1) ∨
  (m % 2 ≠ 0 ∧ ¬ 10 ^ (q + 1) ∣ fH m S ∧ vp = fH m S / 10 ^ q)

/-- Step 3's `vm_is_trailing_zeros` against the lower end. -/
@[expose] def LoOk (m sh S q : Nat) (vmTz : Bool) : Prop :=
  (m % 2 = 0 → (vmTz = true → fL m sh S % 10 ^ q = 0) ∧
      (vmTz = false → fL m sh S % 10 ^ (q + 1) ≠ 0)) ∧
  (m % 2 ≠ 0 → vmTz = false)

/-- Step 3's `vr_is_trailing_zeros` against the centre `C`. -/
@[expose] def TzOk (C q : Nat) (vrTz : Bool) : Prop :=
  (vrTz = true → tzAt C q = true ∧ (ldAt C q = 0 ∨ (q ≠ 0 ∧ 25 * 10 ^ (q - 1) ∣ C))) ∧
  (vrTz = false → ∀ f, q ≤ f → ldAt C f = 5 → tzAt C f = false)

/-- What a branch of Step 3 must establish. -/
structure Hyp (s : F2DStep3) (m sh S q : Nat) (k0 : Int) : Prop where
  m_pos : 1 ≤ m
  m_lt : m < 2 ^ 24
  sh_le : sh ≤ 1
  S_lo : 10 ^ q ≤ S
  S_hi : S < 10 ^ (q + 1)
  q_lt : q < 200
  vr : s.vr = fC m S / 10 ^ q
  vm : s.vm = fL m sh S / 10 ^ q
  vp : VpOk s.vp m S q
  lrd : s.lrd = lrdOf m sh S q
  e10 : s.e10 = k0 + q
  lo : LoOk m sh S q s.vmTz
  tz : TzOk (fC m S) q s.vrTz

/-! ## 4. Generic facts -/

section Generic

variable {m sh S q : Nat}

theorem fH_lt (hm : m < 2 ^ 24) (hS : S < 10 ^ (q + 1)) : fH m S < 2 ^ 26 * 10 ^ (q + 1) := by
  unfold fH
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.le_of_lt hS) (Nat.pow_pos (by decide))

theorem fH_div_lt (hm : m < 2 ^ 24) (hS : S < 10 ^ (q + 1)) : fH m S / 10 ^ q < 2 ^ 26 * 10 := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_assoc, ← Nat.pow_succ']
  exact fH_lt hm hS

theorem S_le_fH (S m : Nat) : S ≤ fH m S := by
  unfold fH; exact Nat.le_mul_of_pos_left _ (by omega)

theorem lo_ne (hm : 1 ≤ m) (hsh : sh ≤ 1) (hS : 10 ^ q ≤ S) :
    lv (fL m sh S) q = lv (fC m S) q → fL m sh S % 10 ^ q ≠ 0 := by
  intro heq h0
  have h1 := lt_mul_lv_succ (fC m S) q
  have hdm := Nat.div_add_mod (fL m sh S) (10 ^ q)
  rw [← heq, Nat.mul_add, Nat.mul_one] at h1
  have hL := fL_eq m sh S hm hsh
  have hC := fC_eq m S
  unfold lv at h1
  omega

/-- `wsub32 (H / 10^q) 1 / 10` is the level `q + 1` floor of `H - 10^q`. -/
theorem wsub_eq (hm : m < 2 ^ 24) (hS : S < 10 ^ (q + 1)) (hSl : 10 ^ q ≤ S) :
    wsub32 (fH m S / 10 ^ q) 1 / 10 = lv (fH m S - 10 ^ q) (q + 1) := by
  have hP : 0 < 10 ^ q := Nat.pow_pos (by decide)
  have h1 : 1 ≤ fH m S / 10 ^ q := Nat.div_pos (Nat.le_trans hSl (S_le_fH S m)) hP
  have h2 := fH_div_lt hm hS
  have hw : wsub32 (fH m S / 10 ^ q) 1 = fH m S / 10 ^ q - 1 := by
    unfold wsub32
    have : (2 : Nat) ^ 26 * 10 < 2 ^ 32 := by decide
    rw [show (2 : Nat) ^ 32 - 1 + fH m S / 10 ^ q = (fH m S / 10 ^ q - 1) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hw, lv_succ]
  unfold lv
  have := Nat.sub_mul_div (fH m S) (10 ^ q) 1
  rw [Nat.mul_one] at this
  rw [this]

/-- The key size bound behind `last_removed_digit`: if the level-`(q+1)` floors of `H - 10^q`
    and `L` agree, the centre at level `q - 1` fits in 32 bits. -/
theorem ovf (hm1 : 1 ≤ m) (hm : m < 2 ^ 24) (hsh : sh ≤ 1) (hq : q ≠ 0)
    (h : lv (fH m S - 10 ^ q) (q + 1) ≤ lv (fL m sh S) (q + 1)) :
    fC m S / 10 ^ (q - 1) < 2 ^ 32 := by
  have hP : 0 < 10 ^ (q - 1) := Nat.pow_pos (by decide)
  have hq1 : 10 ^ (q + 1) = 100 * 10 ^ (q - 1) := by
    rw [show q + 1 = (q - 1) + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have hq0 : 10 ^ q = 10 * 10 ^ (q - 1) := by
    rw [show q = (q - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]; simp
  have hT : fH m S - 10 ^ q < fL m sh S + 10 ^ (q + 1) := by
    have h1 := lt_mul_lv_succ (fH m S - 10 ^ q) (q + 1)
    have h2 := Nat.mul_le_mul_left (10 ^ (q + 1)) (Nat.succ_le_succ h)
    have h3 := Nat.mul_div_le (fL m sh S) (10 ^ (q + 1))
    unfold lv at h1 h2
    simp only [Nat.mul_succ] at h1 h2
    omega
  have hL := fL_eq m sh S hm1 hsh
  have hH := fH_eq m S
  have hC := fC_eq m S
  have hshS : sh * S ≤ S := by
    rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl <;> simp
  have hX : 3 * S ≤ 110 * 10 ^ (q - 1) := by omega
  have h4 := Nat.mul_le_mul_left m hX
  rw [Nat.mul_left_comm, Nat.mul_left_comm m 110] at h4
  have h5 := Nat.mul_le_mul_right (10 ^ (q - 1)) (show m ≤ 16777215 by omega)
  rw [Nat.div_lt_iff_lt_mul hP, hC]
  have : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [this]
  omega

theorem div10_eq (x q : Nat) : x / 10 ^ q / 10 = lv x (q + 1) := by rw [lv_succ]; rfl

theorem lrdOf_cases (hm1 : 1 ≤ m) (hm : m < 2 ^ 24) (hsh : sh ≤ 1) (hS : S < 10 ^ (q + 1))
    (hSl : 10 ^ q ≤ S) : lrdOf m sh S q = 0 ∨ lrdOf m sh S q = ldAt (fC m S) q := by
  unfold lrdOf
  split
  · rename_i h
    right
    rw [wsub_eq hm hS hSl, div10_eq] at h
    rw [Nat.mod_eq_of_lt (ovf hm1 hm hsh h.1 h.2), ldAt_pos _ _ h.1]
  · left; rfl

theorem lrdOf_stop (hm1 : 1 ≤ m) (hm : m < 2 ^ 24) (hsh : sh ≤ 1) (hS : S < 10 ^ (q + 1))
    (hSl : 10 ^ q ≤ S)
    (h : lv (fWh m S) (q + 1) ≤ lv (fL m sh S) (q + 1)) :
    lrdOf m sh S q = ldAt (fC m S) q := by
  by_cases hq : q = 0
  · subst hq; unfold lrdOf; simp [ldAt_zero]
  have hP : 1 ≤ 10 ^ q := Nat.one_le_pow _ _ (by decide)
  have hW := (fW_bounds m sh S).2.2.1
  have h' : lv (fH m S - 10 ^ q) (q + 1) ≤ lv (fL m sh S) (q + 1) :=
    Nat.le_trans (lv_le_of_le _ (by omega)) h
  unfold lrdOf
  rw [wsub_eq hm hS hSl, div10_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨hq, h'⟩),
    Nat.mod_eq_of_lt (ovf hm1 hm hsh hq h'), ldAt_pos _ _ hq]

theorem tie_of {c : S4Ctx} (hlrd : c.lrdE = 0 ∨ c.lrdE = ldAt c.C c.q)
    (htz : TzOk c.C c.q c.vrTzE) (f : Nat) (hf : c.q ≤ f) (h5 : ldAt c.C f = 5) :
    vrTzAt c f = tzAt c.C f := by
  cases hv : c.vrTzE with
  | false =>
    have := htz.2 hv f hf h5
    unfold vrTzAt; rw [this, hv]; simp
  | true =>
    obtain ⟨htq, hd⟩ := htz.1 hv
    by_cases hfq : f = c.q
    · subst hfq; unfold vrTzAt; simp [hv, htq]
    obtain ⟨n, rfl⟩ : ∃ n, f = c.q + n + 1 := ⟨f - c.q - 1, by omega⟩
    rw [tzAt_split]
    unfold vrTzAt
    rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (c.q + n + 1 ≤ c.q) by omega)), hv, htq,
      show c.q + n + 1 - c.q = n + 1 by omega]
    cases ht : tzAt (lv c.C c.q) (n + 1) with
    | false => simp
    | true =>
      have hz : ldAt c.C c.q = 0 := by
        rcases hd with hd | ⟨hq, h25⟩
        · exact hd
        · exact ld_zero_of_25 c.C c.q n hq h25 h5 ht
      have hl : c.lrdE = 0 := by rcases hlrd with h | h <;> omega
      simp [hz, hl]

end Generic

/-! ## 5. Assembly -/

theorem entry_of {s : F2DStep3} {m sh S q : Nat} {k0 : Int} (h : Hyp s m sh S q k0) :
    Entry (ctx m sh S q s.lrd s.vrTz) s k0 := by
  have hm1 := h.m_pos
  have hm := h.m_lt
  have hsh := h.sh_le
  have hSl := h.S_lo
  have hSh := h.S_hi
  have hP : 1 ≤ 10 ^ q := Nat.one_le_pow _ _ (by decide)
  have hL := fL_eq m sh S hm1 hsh
  have hH := fH_eq m S
  have hC := fC_eq m S
  have hW := fW_bounds m sh S
  have hXS : S ≤ m * S := Nat.le_mul_of_pos_left _ hm1
  have hshS : sh * S ≤ S := by
    rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl <;> simp
  have hHlt := fH_lt hm hSh
  have hlrdc : s.lrd = 0 ∨ s.lrd = ldAt (fC m S) q := by
    rw [h.lrd]; exact lrdOf_cases hm1 hm hsh hSh hSl
  refine
    { g := ?_, lo_lt := ?_, lo_pos := ?_, lo := ?_, vr_eq := h.vr, vm_eq := h.vm, vp_eq := ?_,
      lrd_eq := rfl, vrTz_eq := rfl, lrd_stop := ?_, cont_below := ?_, tie := ?_,
      wh_lt := ?_, ov := ?_, e10_eq := h.e10 }
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show 1 ≤ fWl m sh S; omega
    · show fWl m sh S ≤ fC m S; omega
    · show fC m S ≤ fWh m S; omega
    · show fC m S - fWl m sh S ≤ fWh m S - fC m S
      unfold fWl fWh; split <;> omega
  · show fL m sh S < fC m S; omega
  · show 1 ≤ fL m sh S; omega
  · obtain ⟨hlo1, hlo2⟩ := h.lo
    unfold LoInv
    by_cases hm2 : m % 2 = 0
    · left
      refine ⟨by simp [ctx, hm2], by simp [ctx, fWl, hm2], (hlo1 hm2).1, fun hv => ⟨(hlo1 hm2).2 hv, ?_⟩⟩
      exact lo_ne hm1 hsh hSl
    · right
      exact ⟨by simp [ctx, hm2], by simp [ctx, fWl, hm2], hlo2 hm2⟩
  · show s.vp / 10 = lv (fWh m S) (q + 1)
    rcases h.vp with ⟨hm2, hv⟩ | ⟨hm2, hd, hv⟩ | ⟨hm2, hd, hv⟩
    · rw [hv, show fWh m S = fH m S by simp [fWh, hm2], lv_succ]; rfl
    · rw [hv, show fWh m S = fH m S - 1 by simp [fWh, hm2], lv_succ]
      unfold lv; rw [pred_div_of_dvd _ _ hd (by omega)]
    · rw [hv, show fWh m S = fH m S - 1 by simp [fWh, hm2]]
      unfold lv; rw [pred_div_of_not_dvd _ _ hd, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  · intro hst
    show s.lrd = ldAt (fC m S) q
    rw [h.lrd]; exact lrdOf_stop hm1 hm hsh hSh hSl hst
  · intro t ht
    change t < q at ht
    show Cont (fWl m sh S) (fWh m S) t
    have hq : q ≠ 0 := by omega
    refine cont_mono (t := q - 1) ?_ (by omega)
    refine (cont_iff _ _ _).2 ⟨lvc (fWl m sh S) q, ?_, ?_⟩ <;>
      rw [show q - 1 + 1 = q by omega]
    · exact le_mul_lvc _ _
    · have := mul_lvc_lt (fWl m sh S) q
      omega
  · intro f hf _ _ h5
    exact tie_of hlrdc h.tz f hf h5
  · show fWh m S < 10 ^ 1000
    have hq := h.q_lt
    have h1 : (2 : Nat) ^ 26 * 10 ^ (q + 1) ≤ 10 ^ 8 * 10 ^ (q + 1) :=
      Nat.mul_le_mul_right _ (by decide)
    have key : ∀ N : Nat, q + 9 ≤ N → fWh m S < 10 ^ N := fun N hN =>
      Nat.lt_of_le_of_lt hW.2.2.2 (Nat.lt_of_lt_of_le hHlt (Nat.le_trans h1
        (Nat.le_trans (Nat.le_of_eq (Nat.pow_add 10 8 (q + 1)).symm)
          (Nat.pow_le_pow_right (by decide) (by omega)))))
    exact key 1000 (by omega)
  · show lv (fWh m S) q + 1 < 2 ^ 32
    have h1 := fH_div_lt hm hSh
    have h2 : lv (fWh m S) q ≤ lv (fH m S) q := lv_le_of_le _ hW.2.2.2
    unfold lv at h2
    have : (2 : Nat) ^ 26 * 10 < 2 ^ 32 := by decide
    unfold lv; omega

/-- **Step 4 agrees with the spec's tail** for a Step 3 state satisfying `Hyp`. -/
theorem step4_of {s : F2DStep3} {m sh S q : Nat} {k0 : Int} (h : Hyp s m sh S q k0) :
    f2dStep4 s (m % 2 == 0) =
      specFinal (shrinkInterval10 1200 (fWl m sh S) (fC m S) (fWh m S) k0 0 true) :=
  f2dStep4_eq_spec _ s k0 (entry_of h)

theorem vm_pos {s : F2DStep3} {m sh S q : Nat} {k0 : Int} (h : Hyp s m sh S q k0) : 1 ≤ s.vm := by
  rw [h.vm]
  have hL := fL_eq m sh S h.m_pos h.sh_le
  have hXS : S ≤ m * S := Nat.le_mul_of_pos_left _ h.m_pos
  have hsh := h.sh_le
  have hshS : sh * S ≤ S := by
    rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl <;> simp
  exact Nat.div_pos (by have := h.S_lo; omega) (Nat.pow_pos (by decide))

theorem sane_of {s : F2DStep3} {m sh S q : Nat} {k0 : Int} (h : Hyp s m sh S q k0) : s.Sane :=
  fun _ => vm_pos h

/-- The 32-bit side conditions on the Step 3 state. -/
theorem side_of {s : F2DStep3} {m sh S q : Nat} {k0 : Int} (h : Hyp s m sh S q k0) :
    s.vr < 2 ^ 32 ∧ s.vp < 2 ^ 32 ∧ s.vm < 2 ^ 32 ∧ s.lrd < 10 := by
  have h1 := fH_div_lt h.m_lt h.S_hi
  have hL := fL_eq m sh S h.m_pos h.sh_le
  have hH := fH_eq m S
  have hC := fC_eq m S
  have hP : 0 < 10 ^ q := Nat.pow_pos (by decide)
  have hCH : fC m S / 10 ^ q ≤ fH m S / 10 ^ q := Nat.div_le_div_right (by omega)
  have hLH : fL m sh S / 10 ^ q ≤ fH m S / 10 ^ q := Nat.div_le_div_right (by omega)
  have h32 : (2 : Nat) ^ 26 * 10 < 2 ^ 32 := by decide
  refine ⟨by rw [h.vr]; omega, ?_, by rw [h.vm]; omega, ?_⟩
  · rcases h.vp with ⟨_, hv⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩ <;> rw [hv] <;> omega
  · rw [h.lrd]; unfold lrdOf; split
    · exact Nat.mod_lt _ (by decide)
    · decide

end F2DEq
end CaseStudies.Ryu
