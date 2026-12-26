/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.F2DModel

/-!
# Step 4 of `f2d` against the spec's interval shrinking (`CaseStudies.Ryu.Proofs.F2DEquivStep4`)

- **Role**: `Role::Proof` (untrusted). Pure arithmetic, independent of the float format.
- **Idea**: fix the exact integer interval `[wl, wh]` with centre `C` (the spec's scaled values).
  At level `s` the spec's `shrinkInterval10` state is
  `(⌈wl / 10^s⌉, ⌊C / 10^s⌋, ⌊wh / 10^s⌋, k0 + s, ldAt C s, tzAt C s)`. The Ryu loops keep a
  state `(vr, vp, vm, lrd, vmTz, vrTz)` related to it by `LvlS` / `LvlD`; each loop iteration is
  one shrink step, and the Ryu rounding rule agrees with the spec's at the stopping level.
- **Key exports**: `lv`, `lvc`, `ldAt`, `tzAt`, `Tie`, `finalizeSpec`, `specTail`,
  `specTail_fastForward`, `ryuGen`, `f2dStep4_eq_ryuGen`, `ryuGen_eq_specTail`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## 1. Levels -/

/-- `⌊x / 10^s⌋`. -/
@[expose] def lv (x s : Nat) : Nat := x / 10 ^ s

/-- `⌈x / 10^s⌉`. -/
@[expose] def lvc (x s : Nat) : Nat := (x + 10 ^ s - 1) / 10 ^ s

/-- Digit `s - 1` of `C` (the last digit removed when shrinking to level `s`), `0` at level 0. -/
@[expose] def ldAt (C s : Nat) : Nat := if s = 0 then 0 else C / 10 ^ (s - 1) % 10

/-- All digits of `C` below digit `s - 1` are zero. -/
@[expose] def tzAt (C s : Nat) : Bool := C % 10 ^ (s - 1) == 0

/-- `C` ends in `5 0…0` with the `5` at digit `t - 1`. -/
@[expose] def Tie (C t : Nat) : Prop := ldAt C t = 5 ∧ C % 10 ^ (t - 1) = 0

theorem lv_succ (x s : Nat) : lv x (s + 1) = lv x s / 10 := by
  unfold lv; rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem lvc_succ (x s : Nat) : lvc x (s + 1) = (lvc x s + 9) / 10 := by
  unfold lvc
  have hP : 0 < 10 ^ s := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  generalize 10 ^ s = P at hP ⊢
  have : (x + P - 1) / P + 9 = (x + P - 1 + P * 9) / P := by rw [Nat.add_mul_div_left _ _ hP]
  rw [this, Nat.div_div_eq_div_mul]
  congr 1; omega

theorem lv_zero (x : Nat) : lv x 0 = x := by simp [lv]
theorem lvc_zero (x : Nat) : lvc x 0 = x := by simp [lvc]
theorem ldAt_zero (C : Nat) : ldAt C 0 = 0 := by simp [ldAt]
theorem tzAt_zero (C : Nat) : tzAt C 0 = true := by simp [tzAt, Nat.mod_one]

theorem ldAt_succ (C s : Nat) : ldAt C (s + 1) = lv C s % 10 := by simp [ldAt, lv]

theorem mod_pow_succ (C s : Nat) :
    C % 10 ^ (s + 1) = C % 10 ^ s + 10 ^ s * (C / 10 ^ s % 10) := by
  rw [Nat.pow_succ, Nat.mod_mul]

theorem tzAt_succ (C s : Nat) : tzAt C (s + 1) = (tzAt C s && ldAt C s == 0) := by
  cases s with
  | zero => simp [tzAt, ldAt]
  | succ k =>
    have hP : 0 < 10 ^ k := Nat.pow_pos (by decide)
    simp only [tzAt, ldAt, Nat.add_sub_cancel, Nat.succ_ne_zero, reduceIte]
    rw [mod_pow_succ]
    generalize C % 10 ^ k = a
    generalize C / 10 ^ k % 10 = b
    cases ha : (a == 0) <;> cases hb : (b == 0) <;> simp_all <;>
      first | omega | exact Nat.mul_ne_zero (by omega) hb

theorem lvc_pos {wl : Nat} (h : 1 ≤ wl) (s : Nat) : 1 ≤ lvc wl s := by
  unfold lvc
  have hP : 0 < 10 ^ s := Nat.pow_pos (by decide)
  exact (Nat.le_div_iff_mul_le hP).2 (by omega)

theorem le_mul_lvc (wl s : Nat) : wl ≤ 10 ^ s * lvc wl s := by
  unfold lvc
  have hP : 0 < 10 ^ s := Nat.pow_pos (by decide)
  generalize 10 ^ s = P at hP ⊢
  have h1 := Nat.div_add_mod (wl + P - 1) P
  have h2 := Nat.mod_lt (wl + P - 1) hP
  omega

theorem lt_mul_lv_succ (x s : Nat) : x < 10 ^ s * (lv x s + 1) := by
  unfold lv
  have hP : 0 < 10 ^ s := Nat.pow_pos (by decide)
  generalize 10 ^ s = P at hP ⊢
  have h1 := Nat.div_add_mod x P
  have h2 := Nat.mod_lt x hP
  rw [Nat.mul_add]; omega

theorem mod_pow_zero_mono {C a b : Nat} (h : C % 10 ^ a = 0) (hb : b ≤ a) : C % 10 ^ b = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 10 hb) (Nat.dvd_of_mod_eq_zero h))

theorem ldAt_eq_zero_of_tie {C t s : Nat} (h : Tie C t) (hst : s < t) : ldAt C s = 0 := by
  cases s with
  | zero => rfl
  | succ k =>
    have h0 : C % 10 ^ (k + 1) = 0 := mod_pow_zero_mono h.2 (by omega)
    rw [mod_pow_succ] at h0
    have hP : 0 < 10 ^ k := Nat.pow_pos (by decide)
    simp only [ldAt, Nat.succ_ne_zero, reduceIte, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos (C / 10 ^ k % 10) with h1 | h1
    · exact h1
    · have := Nat.mul_pos hP h1; omega

structure Glob (wl C wh : Nat) : Prop where
  wl_pos : 1 ≤ wl
  wl_le : wl ≤ C
  le_wh : C ≤ wh
  half : C - wl ≤ wh - C

/-- At a non-empty level whose centre is at the upper end, the removed digit is `< 5`. -/
theorem ldAt_lt_five {wl C wh s : Nat} (g : Glob wl C wh) (hne : lvc wl s ≤ lv wh s)
    (hc : lv wh s ≤ lv C s) : ldAt C s < 5 := by
  cases s with
  | zero => simp [ldAt]
  | succ k =>
    simp only [ldAt, Nat.succ_ne_zero, reduceIte, Nat.add_sub_cancel]
    apply Classical.byContradiction
    intro hd
    have hQ : 0 < 10 ^ k := Nat.pow_pos (by decide)
    have e4 := le_mul_lvc wl (k + 1)
    have e5 := lt_mul_lv_succ wh (k + 1)
    have hCw : lv C (k + 1) ≤ lv wh (k + 1) := Nat.div_le_div_right g.le_wh
    have ha : lv C (k + 1) = C / 10 ^ k / 10 := by rw [lv_succ]; rfl
    have e1 := Nat.div_add_mod C (10 ^ k)
    have e2 := Nat.div_add_mod (C / 10 ^ k) 10
    rw [Nat.pow_succ] at e4 e5
    generalize hA : lv C (k + 1) = a at *
    have haw : lv wh (k + 1) = a := by omega
    rw [haw] at e5
    have e4' : wl ≤ 10 ^ k * 10 * a :=
      Nat.le_trans e4 (Nat.mul_le_mul_left _ (by omega))
    generalize C / 10 ^ k % 10 = d at *
    rw [← ha] at e2
    have e3 : 10 ^ k * 5 ≤ 10 ^ k * d := Nat.mul_le_mul_left _ (by omega)
    have eC : C ≥ 10 * (10 ^ k * a) + 10 ^ k * d := by
      have : 10 ^ k * (C / 10 ^ k) = 10 * (10 ^ k * a) + 10 ^ k * d := by
        rw [← e2, Nat.mul_add, Nat.mul_left_comm]
      omega
    have e4'' : wl ≤ 10 * (10 ^ k * a) := by
      rw [Nat.mul_comm (10 ^ k) 10, Nat.mul_assoc] at e4'; exact e4'
    have e5' : wh < 10 * (10 ^ k * a) + 10 * 10 ^ k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (10 ^ k) 10, Nat.mul_assoc] at e5; exact e5
    have := g.half
    omega

/-! ## 2. More level arithmetic -/

theorem le_lv_iff (x y t : Nat) : y ≤ lv x t ↔ 10 ^ t * y ≤ x := by
  unfold lv
  have hP : 0 < 10 ^ t := Nat.pow_pos (by decide)
  rw [Nat.le_div_iff_mul_le hP, Nat.mul_comm]

theorem lvc_le_iff (x y t : Nat) : lvc x t ≤ y ↔ x ≤ 10 ^ t * y := by
  unfold lvc
  have hP : 0 < 10 ^ t := Nat.pow_pos (by decide)
  rw [← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul hP]
  have : (y + 1) * 10 ^ t = 10 ^ t * y + 10 ^ t := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  rw [this]
  generalize 10 ^ t * y = A
  omega

theorem lvc_eq (x t : Nat) : lvc x t = lv x t + (if x % 10 ^ t = 0 then 0 else 1) := by
  unfold lvc lv
  have hP : 0 < 10 ^ t := Nat.pow_pos (by decide)
  have h1 := Nat.div_add_mod x (10 ^ t)
  have h2 := Nat.mod_lt x hP
  generalize x / 10 ^ t = a at h1 ⊢
  generalize x % 10 ^ t = r at h1 h2 ⊢
  generalize 10 ^ t = P at hP h1 h2 ⊢
  subst h1
  have e : P * a + r + P - 1 = (r + P - 1) + P * a := by omega
  rw [e, Nat.add_mul_div_left _ _ hP, Nat.add_comm]
  congr 1
  split
  · subst r; exact Nat.div_eq_of_lt (by omega)
  · apply Nat.div_eq_of_lt_le <;> omega

theorem lv_add (x a b : Nat) : lv x (a + b) = lv (lv x a) b := by
  unfold lv; rw [Nat.div_div_eq_div_mul, Nat.pow_add]

theorem lv_anti (x : Nat) {a b : Nat} (h : a ≤ b) : lv x b ≤ lv x a := by
  rw [show b = a + (b - a) by omega, lv_add]; exact Nat.div_le_self _ _

theorem lv_le_of_le {x y : Nat} (s : Nat) (h : x ≤ y) : lv x s ≤ lv y s := Nat.div_le_div_right h

theorem mod_succ_iff (x s : Nat) :
    x % 10 ^ (s + 1) = 0 ↔ (x % 10 ^ s = 0 ∧ lv x s % 10 = 0) := by
  rw [mod_pow_succ]; unfold lv
  have hP : 0 < 10 ^ s := Nat.pow_pos (by decide)
  constructor
  · intro h
    have : 10 ^ s * (x / 10 ^ s % 10) = 0 := by omega
    rcases Nat.mul_eq_zero.1 this with h' | h'
    · omega
    · exact ⟨by omega, h'⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; rfl

theorem tzAt_succ_eq (C s : Nat) : tzAt C (s + 1) = (C % 10 ^ s == 0) := by
  simp [tzAt]

theorem ldAt_lv (C q n : Nat) : ldAt (lv C q) (n + 1) = ldAt C (q + n + 1) := by
  rw [ldAt_succ, ldAt_succ, lv_add]

theorem lvc_le_lv_succ {wl C : Nat} (h : wl ≤ C) (f : Nat) : lvc wl f ≤ lv C f + 1 := by
  rw [lvc_le_iff]
  have := lt_mul_lv_succ C f
  omega

/-! ## 3. The spec side -/

/-- The spec's continuation test at level `s`: `⌈wl / 10^(s+1)⌉ ≤ ⌊wh / 10^(s+1)⌋`. -/
@[expose] def Cont (wl wh s : Nat) : Prop := lvc wl (s + 1) ≤ lv wh (s + 1)

/-- The spec's state after shrinking to level `s`. -/
@[expose] def lvlState (wl C wh : Nat) (k0 : Int) (s : Nat) : Nat × Nat × Nat × Int × Nat × Bool :=
  (lvc wl s, lv C s, lv wh s, k0 + s, ldAt C s, tzAt C s)

/-- The spec's rounding decision (verbatim from `chooseDecimal`). -/
@[expose] def roundUpSpec (dLow qc dHigh lastDigit : Nat) (tz : Bool) : Bool :=
  if qc < dLow then true
  else if qc ≥ dHigh then false
  else if lastDigit > 5 then true
  else if lastDigit < 5 then false
  else if !tz then true
  else qc % 2 == 1

/-- The spec's tail after `shrinkInterval10`. -/
@[expose] def specFinal (st : Nat × Nat × Nat × Int × Nat × Bool) : Nat × Int :=
  let (dLow, qc, dHigh, k1, lastDigit, tz) := st
  let d0 := if roundUpSpec dLow qc dHigh lastDigit tz then qc + 1 else qc
  stripTrailingZeros10 32 d0 k1

theorem specFinal_mk (a b c : Nat) (k : Int) (l : Nat) (t : Bool) :
    specFinal (a, b, c, k, l, t) =
      stripTrailingZeros10 32 (if roundUpSpec a b c l t then b + 1 else b) k := rfl

theorem shrink_step (wl C wh : Nat) (k0 : Int) (s F : Nat) (h : Cont wl wh s) :
    shrinkInterval10 (F + 1) (lvc wl s) (lv C s) (lv wh s) (k0 + s) (ldAt C s) (tzAt C s) =
      shrinkInterval10 F (lvc wl (s + 1)) (lv C (s + 1)) (lv wh (s + 1)) (k0 + (s + 1 : Nat))
        (ldAt C (s + 1)) (tzAt C (s + 1)) := by
  unfold Cont at h
  simp only [shrinkInterval10, ← lvc_succ, ← lv_succ, h, ↓reduceIte, ← ldAt_succ, ← tzAt_succ]
  rw [Int.natCast_add, Int.natCast_one, Int.add_assoc]

theorem shrink_stop (wl C wh : Nat) (k0 : Int) (s F : Nat) (h : ¬ Cont wl wh s) :
    shrinkInterval10 F (lvc wl s) (lv C s) (lv wh s) (k0 + s) (ldAt C s) (tzAt C s) =
      lvlState wl C wh k0 s := by
  unfold Cont at h
  cases F with
  | zero => rfl
  | succ F => simp only [shrinkInterval10, ← lvc_succ, ← lv_succ, h, ↓reduceIte]; rfl

theorem shrink_run (wl C wh : Nat) (k0 : Int) (n : Nat) :
    ∀ (s F : Nat), n ≤ F → (∀ t, s ≤ t → t < s + n → Cont wl wh t) → ¬ Cont wl wh (s + n) →
      shrinkInterval10 F (lvc wl s) (lv C s) (lv wh s) (k0 + s) (ldAt C s) (tzAt C s) =
        lvlState wl C wh k0 (s + n) := by
  induction n with
  | zero => intro s F _ _ hs; exact shrink_stop wl C wh k0 s F hs
  | succ n ih =>
    intro s F hF hc hs
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [shrink_step wl C wh k0 s F (hc s (Nat.le_refl _) (by omega))]
    rw [show s + (n + 1) = (s + 1) + n by omega] at hs ⊢
    exact ih (s + 1) F (by omega) (fun t h1 h2 => hc t (by omega) (by omega)) hs

theorem shrink_from_zero (wl C wh : Nat) (k0 : Int) (f F : Nat) (hF : f ≤ F)
    (hc : ∀ t, t < f → Cont wl wh t) (hs : ¬ Cont wl wh f) :
    shrinkInterval10 F wl C wh k0 0 true = lvlState wl C wh k0 f := by
  have := shrink_run wl C wh k0 f 0 F hF (fun t _ h2 => hc t (by omega)) (by simpa using hs)
  simpa [lvc_zero, lv_zero, ldAt_zero, tzAt_zero] using this

theorem cont_iff (wl wh s : Nat) :
    Cont wl wh s ↔ ∃ y, wl ≤ 10 ^ (s + 1) * y ∧ 10 ^ (s + 1) * y ≤ wh := by
  unfold Cont
  constructor
  · intro h
    exact ⟨lvc wl (s + 1), le_mul_lvc wl (s + 1), (le_lv_iff _ _ _).1 h⟩
  · rintro ⟨y, h1, h2⟩
    exact Nat.le_trans ((lvc_le_iff _ _ _).2 h1) ((le_lv_iff _ _ _).2 h2)

theorem cont_mono {wl wh s t : Nat} (h : Cont wl wh t) (hst : s ≤ t) : Cont wl wh s := by
  obtain ⟨y, h1, h2⟩ := (cont_iff _ _ _).1 h
  refine (cont_iff _ _ _).2 ⟨10 ^ (t - s) * y, ?_, ?_⟩ <;>
  · rw [← Nat.mul_assoc, ← Nat.pow_add, show s + 1 + (t - s) = t + 1 by omega]; assumption

theorem cont_bound {wl wh t N : Nat} (h : Cont wl wh t) (hwl : 1 ≤ wl) (hwh : wh < 10 ^ N) :
    t + 1 < N := by
  obtain ⟨y, h1, h2⟩ := (cont_iff _ _ _).1 h
  have hy : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with rfl | h
    · simp at h1; omega
    · exact h
  have h3 : 10 ^ (t + 1) ≤ 10 ^ (t + 1) * y := by
    have := Nat.mul_le_mul_left (10 ^ (t + 1)) hy; simpa using this
  apply Classical.byContradiction
  intro hN
  have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show N ≤ t + 1 by omega)
  omega

theorem lvc_add_one (x t : Nat) : lvc (x + 1) t = lv x t + 1 := by
  unfold lvc lv
  have hP : 0 < 10 ^ t := Nat.pow_pos (by decide)
  rw [show x + 1 + 10 ^ t - 1 = x + 10 ^ t * 1 by omega, Nat.add_mul_div_left _ _ hP]

/-! ## 4. The Ryu side: invariants of the two general loops -/

/-- Fixed data of one Step 4 run: the spec's interval `[wl, wh]` and centre `C`, the unshrunk
    lower end `lo` (`wl = lo` when bounds are accepted, else `lo + 1`), the entry level `q`, the
    entry values of `last_removed_digit` / `vr_is_trailing_zeros`, and `acceptBounds`. -/
structure S4Ctx where
  wl : Nat
  C : Nat
  wh : Nat
  lo : Nat
  q : Nat
  lrdE : Nat
  vrTzE : Bool
  ab : Bool

/-- Closed form of Ryu's `vr_is_trailing_zeros` at level `s ≥ q`. -/
@[expose] def vrTzAt (c : S4Ctx) (s : Nat) : Bool :=
  if s ≤ c.q then c.vrTzE else c.vrTzE && c.lrdE == 0 && tzAt (lv c.C c.q) (s - c.q)

theorem vrTzAt_succ (c : S4Ctx) (s lrd : Nat) (hs : c.q ≤ s) (h1 : s = c.q → lrd = c.lrdE)
    (h2 : s ≠ c.q → lrd = ldAt c.C s) : vrTzAt c (s + 1) = (vrTzAt c s && lrd == 0) := by
  unfold vrTzAt
  by_cases he : s = c.q
  · subst he
    have hn : ¬ (c.q + 1 ≤ c.q) := by omega
    simp [h1 rfl, hn, tzAt, Nat.mod_one]
  · have hn1 : ¬ (s + 1 ≤ c.q) := by omega
    have hn2 : ¬ (s ≤ c.q) := by omega
    obtain ⟨n, hn⟩ : ∃ n, s - c.q = n + 1 := ⟨s - c.q - 1, by omega⟩
    rw [h2 he, show s + 1 - c.q = (s - c.q) + 1 by omega, tzAt_succ, hn, ldAt_lv,
      show c.q + n + 1 = s by omega]
    simp only [hn1, hn2, ↓reduceIte, Bool.and_assoc]

/-- Ryu's `vm_is_trailing_zeros` against the spec's lower end at level `s`. -/
@[expose] def LoInv (c : S4Ctx) (s : Nat) (vmTz : Bool) : Prop :=
  (c.ab = true ∧ c.wl = c.lo ∧ (vmTz = true → c.lo % 10 ^ s = 0) ∧
      (vmTz = false → c.lo % 10 ^ (s + 1) ≠ 0 ∧ (lv c.lo s = lv c.C s → c.lo % 10 ^ s ≠ 0))) ∨
  (c.ab = false ∧ c.wl = c.lo + 1 ∧ vmTz = false)

theorem loKey {c : S4Ctx} {s vm : Nat} {vmTz : Bool} (h : LoInv c s vmTz) (hab : c.ab = true)
    (hvm : vm = lv c.lo s) : c.lo % 10 ^ (s + 1) = 0 ↔ (vmTz && vm % 10 == 0) = true := by
  rcases h with ⟨_, _, h1, h2⟩ | ⟨hab', _, _⟩
  · rw [mod_succ_iff, ← hvm]
    cases vmTz with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, iff_false]
      intro ⟨ha, hb⟩
      exact (h2 rfl).1 ((mod_succ_iff _ _).2 ⟨ha, by rw [← hvm]; exact hb⟩)
    | true =>
      simp only [Bool.true_and, beq_iff_eq]
      exact ⟨fun h => h.2, fun hb => ⟨h1 rfl, hb⟩⟩
  · rw [hab] at hab'; exact absurd hab' (by decide)

theorem loInv_step {c : S4Ctx} {s vm : Nat} {vmTz : Bool} (h : LoInv c s vmTz)
    (hvm : vm = lv c.lo s) : LoInv c (s + 1) (vmTz && vm % 10 == 0) := by
  rcases h with ⟨hab, hwl, h1, h2⟩ | ⟨hab, hwl, h1⟩
  · have key := loKey (Or.inl ⟨hab, hwl, h1, h2⟩) hab hvm
    left
    refine ⟨hab, hwl, key.2, fun hf => ?_⟩
    have hn : c.lo % 10 ^ (s + 1) ≠ 0 := fun h0 => by
      rw [key.1 h0] at hf; exact absurd hf (by decide)
    exact ⟨fun h0 => hn (mod_pow_zero_mono h0 (by omega)), fun _ => hn⟩
  · right; exact ⟨hab, hwl, by simp [h1]⟩

theorem lvc_step {c : S4Ctx} {s vm : Nat} {vmTz : Bool} (h : LoInv c s vmTz)
    (hvm : vm = lv c.lo s) :
    lvc c.wl (s + 1) = vm / 10 + (if (vmTz && vm % 10 == 0) = true then 0 else 1) := by
  rcases h with ⟨hab, hwl, h1, h2⟩ | ⟨hab, hwl, h1⟩
  · have key := loKey (Or.inl ⟨hab, hwl, h1, h2⟩) hab hvm
    rw [hwl, lvc_eq, lv_succ, ← hvm]
    congr 1
    by_cases hk : c.lo % 10 ^ (s + 1) = 0
    · simp [hk, key.1 hk]
    · have hk' : ¬ (vmTz && vm % 10 == 0) = true := fun h => hk (key.2 h)
      simp [hk, hk']
  · rw [hwl, lvc_add_one, lv_succ, ← hvm, h1]
    simp

/-- Invariant of `d2dGeneralLoop1` at level `s`. -/
structure Rel1 (c : S4Ctx) (s : Nat) (vr vp vm rem lrd : Nat) (vmTz vrTz : Bool) : Prop where
  q_le : c.q ≤ s
  rem_eq : rem = s - c.q
  vr_eq : vr = lv c.C s
  vm_eq : vm = lv c.lo s
  vp_eq : vp / 10 = lv c.wh (s + 1)
  lrd_q : s = c.q → lrd = c.lrdE
  lrd_eq : s ≠ c.q → lrd = ldAt c.C s
  vrTz_eq : vrTz = vrTzAt c s
  lo : LoInv c s vmTz

theorem cont_of_rel1 {c : S4Ctx} {s vr vp vm rem lrd : Nat} {vmTz vrTz : Bool}
    (h : Rel1 c s vr vp vm rem lrd vmTz vrTz) (hlt : vm / 10 < vp / 10) : Cont c.wl c.wh s := by
  unfold Cont
  rw [lvc_step h.lo h.vm_eq, ← h.vp_eq]
  split <;> omega

theorem rel1_step {c : S4Ctx} {s vr vp vm rem lrd : Nat} {vmTz vrTz : Bool}
    (h : Rel1 c s vr vp vm rem lrd vmTz vrTz) :
    Rel1 c (s + 1) (vr / 10) (vp / 10) (vm / 10) (rem + 1) (vr % 10) (vmTz && vm % 10 == 0)
      (vrTz && lrd == 0) := by
  have hq := h.q_le
  refine ⟨by omega, by rw [h.rem_eq]; omega, by rw [h.vr_eq, (lv_succ _ _).symm],
    by rw [h.vm_eq, (lv_succ _ _).symm], by rw [h.vp_eq, (lv_succ _ _).symm],
    fun _ => by omega, fun _ => by rw [h.vr_eq, ldAt_succ], ?_, loInv_step h.lo h.vm_eq⟩
  rw [h.vrTz_eq]
  exact (vrTzAt_succ c s lrd hq h.lrd_q h.lrd_eq).symm

/-- Postcondition of `d2dGeneralLoop1` from level `s`. -/
@[expose] def Post1 (c : S4Ctx) (s : Nat) (r : Nat × Nat × Nat × Nat × Nat × Bool × Bool) : Prop :=
  ∃ f, s ≤ f ∧ (∀ t, s ≤ t → t < f → Cont c.wl c.wh t) ∧
    Rel1 c f r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2 ∧
    r.2.1 / 10 ≤ r.2.2.1 / 10

theorem loop1_spec (c : S4Ctx) : ∀ (vp vr vm rem lrd s : Nat) (vmTz vrTz : Bool),
    Rel1 c s vr vp vm rem lrd vmTz vrTz →
      Post1 c s (d2dGeneralLoop1 vr vp vm rem lrd vmTz vrTz) := by
  intro vp
  induction vp using Nat.strongRecOn with
  | _ vp ih =>
    intro vr vm rem lrd s vmTz vrTz h
    rw [d2dGeneralLoop1]
    by_cases hc : vp / 10 ≤ vm / 10
    · simp only [hc, ↓reduceDIte]
      exact ⟨s, Nat.le_refl _, fun t h1 h2 => absurd h2 (by omega), h, hc⟩
    · simp only [hc, ↓reduceDIte]
      have hlt' : vm / 10 < vp / 10 := by omega
      obtain ⟨f, hf, hcs, hr, hs⟩ := ih (vp / 10) (by omega) _ _ _ _ _ _ _ (rel1_step h)
      refine ⟨f, by omega, fun t h1 h2 => ?_, hr, hs⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact cont_of_rel1 h hlt'
      · exact hcs t (by omega) h2

/-- Invariant of `d2dGeneralLoop2` at level `s`. -/
structure Rel2 (c : S4Ctx) (s : Nat) (vr vm rem lrd : Nat) (vrTz : Bool) : Prop where
  q_le : c.q ≤ s
  rem_eq : rem = s - c.q
  vr_eq : vr = lv c.C s
  vm_eq : vm = lv c.lo s
  lrd_eq : lrd = ldAt c.C s
  lrdE_eq : s = c.q → c.lrdE = ldAt c.C s
  vrTz_eq : vrTz = vrTzAt c s
  ab : c.ab = true
  wl_eq : c.wl = c.lo
  lo_dvd : c.lo % 10 ^ s = 0
  top : lv c.wh (s + 1) ≤ vm / 10

theorem rel2_step {c : S4Ctx} {s vr vm rem lrd : Nat} {vrTz : Bool}
    (h : Rel2 c s vr vm rem lrd vrTz) (h0 : vm % 10 = 0) :
    Rel2 c (s + 1) (vr / 10) (vm / 10) (rem + 1) (vr % 10) (vrTz && lrd == 0) := by
  have hq := h.q_le
  refine ⟨by omega, by rw [h.rem_eq]; omega, by rw [h.vr_eq, (lv_succ _ _).symm],
    by rw [h.vm_eq, (lv_succ _ _).symm], by rw [h.vr_eq, ldAt_succ], fun _ => by omega, ?_,
    h.ab, h.wl_eq, (mod_succ_iff _ _).2 ⟨h.lo_dvd, by rw [← h.vm_eq]; exact h0⟩,
    by rw [lv_succ c.wh (s + 1)]; exact Nat.div_le_div_right h.top⟩
  rw [h.vrTz_eq]
  exact (vrTzAt_succ c s lrd hq (fun he => by rw [h.lrd_eq, h.lrdE_eq he])
    (fun _ => h.lrd_eq)).symm

/-- Postcondition of `d2dGeneralLoop2` from level `s`. -/
@[expose] def Post2 (c : S4Ctx) (s : Nat) (r : Nat × Nat × Nat × Nat × Nat × Bool) : Prop :=
  ∃ f, s ≤ f ∧ (∀ t, s ≤ t → t < f → Cont c.wl c.wh t) ∧ ¬ Cont c.wl c.wh f ∧
    Rel2 c f r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2

theorem loop2_spec (c : S4Ctx) (hlo : 1 ≤ c.lo) (hlw : c.lo ≤ c.wh) :
    ∀ (vm vr vp rem lrd s : Nat) (vrTz : Bool),
      Rel2 c s vr vm rem lrd vrTz → Post2 c s (d2dGeneralLoop2 vr vp vm rem lrd vrTz) := by
  intro vm
  induction vm using Nat.strongRecOn with
  | _ vm ih =>
    intro vr vp rem lrd s vrTz h
    rw [d2dGeneralLoop2]
    have hvm0 : vm ≠ 0 := by
      intro h0
      rw [h.vm_eq] at h0; unfold lv at h0
      have := Nat.div_add_mod c.lo (10 ^ s)
      rw [h0, h.lo_dvd] at this
      omega
    by_cases hc : vm % 10 ≠ 0 ∨ vm = 0
    · simp only [hc, ↓reduceDIte]
      refine ⟨s, Nat.le_refl _, fun t h1 h2 => absurd h2 (by omega), ?_, h⟩
      unfold Cont
      have hd : vm % 10 ≠ 0 := by omega
      have hn : c.lo % 10 ^ (s + 1) ≠ 0 := fun h0 =>
        hd (by rw [h.vm_eq]; exact ((mod_succ_iff _ _).1 h0).2)
      have e := lvc_eq c.lo (s + 1)
      simp only [hn, ↓reduceIte] at e
      have := h.top
      rw [h.vm_eq, ← lv_succ] at this
      rw [h.wl_eq, e]; omega
    · simp only [hc, ↓reduceDIte]
      have h0 : vm % 10 = 0 := by omega
      have hcs : Cont c.wl c.wh s := by
        unfold Cont
        have hd : c.lo % 10 ^ (s + 1) = 0 :=
          (mod_succ_iff _ _).2 ⟨h.lo_dvd, by rw [← h.vm_eq]; exact h0⟩
        have e := lvc_eq c.lo (s + 1)
        simp only [hd, ↓reduceIte, Nat.add_zero] at e
        rw [h.wl_eq, e]
        exact lv_le_of_le _ hlw
      obtain ⟨f, hf, hc2, hs2, hr⟩ := ih (vm / 10) (by omega) _ _ _ _ _ _ (rel2_step h h0)
      refine ⟨f, by omega, fun t h1 h2 => ?_, hs2, hr⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hcs
      · exact hc2 t (by omega) h2

/-! ## 5. The common branch is the general branch with both flags `false` -/

theorem loop1_false : ∀ (vp vr vm rem lrd : Nat),
    (d2dGeneralLoop1 vr vp vm rem lrd false false).2.2.2.2.2 = (false, false) := by
  intro vp
  induction vp using Nat.strongRecOn with
  | _ vp ih =>
    intro vr vm rem lrd
    rw [d2dGeneralLoop1]
    by_cases hc : vp / 10 ≤ vm / 10
    · simp only [hc, ↓reduceDIte]
    · simp only [hc, ↓reduceDIte, Bool.false_and]
      exact ih (vp / 10) (by omega) _ _ _ _

theorem commonLoop_eq : ∀ (vp vr vm rem lrd : Nat),
    d2dCommonLoop vr vp vm rem (decide (5 ≤ lrd)) =
      (let r := d2dGeneralLoop1 vr vp vm rem lrd false false
       (r.1, r.2.1, r.2.2.1, r.2.2.2.1, decide (5 ≤ r.2.2.2.2.1))) := by
  intro vp
  induction vp using Nat.strongRecOn with
  | _ vp ih =>
    intro vr vm rem lrd
    rw [d2dCommonLoop, d2dGeneralLoop1]
    by_cases hc : vp / 10 ≤ vm / 10
    · simp only [hc, ↓reduceDIte]
    · simp only [hc, ↓reduceDIte, Bool.false_and]
      exact ih (vp / 10) (by omega) _ _ _ _

/-- Ryu's general branch (verbatim from `f2dStep4`), run unconditionally. -/
@[expose] def f2dGen (s : F2DStep3) (acceptBounds : Bool) : Nat × Int :=
  let (vr1, vp1, vm1, rem1, lrd1, vmTz1, vrTz1) :=
    d2dGeneralLoop1 s.vr s.vp s.vm 0 s.lrd s.vmTz s.vrTz
  let (vr2, _, vm2, rem2, lrd2, vrTz2) :=
    if vmTz1 then d2dGeneralLoop2 vr1 vp1 vm1 rem1 lrd1 vrTz1
    else (vr1, vp1, vm1, rem1, lrd1, vrTz1)
  let lrd3 := if vrTz2 && lrd2 == 5 && vr2 % 2 == 0 then 4 else lrd2
  let up := (vr2 == vm2 && (!acceptBounds || !vmTz1)) || decide (5 ≤ lrd3)
  ((vr2 + if up then 1 else 0) % 2 ^ 32, s.e10 + rem2)

theorem f2dStep4_eq_gen (s : F2DStep3) (ab : Bool) : f2dStep4 s ab = f2dGen s ab := by
  unfold f2dStep4
  by_cases h : (s.vmTz || s.vrTz) = true
  · simp only [h, ↓reduceIte]; rfl
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [commonLoop_eq]
    unfold f2dGen
    rw [h1, h2]
    have hf := loop1_false s.vp s.vr s.vm 0 s.lrd
    generalize d2dGeneralLoop1 s.vr s.vp s.vm 0 s.lrd false false = r at hf ⊢
    obtain ⟨vr1, vp1, vm1, rem1, lrd1, vmTz1, vrTz1⟩ := r
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp

/-! ## 6. The final decision -/

/-- Ryu's rounding decision in the general branch. -/
@[expose] def ryuUp (ab vmTz1 : Bool) (vr2 vm2 lrd2 : Nat) (vrTz2 : Bool) : Bool :=
  (vr2 == vm2 && (!ab || !vmTz1)) ||
    decide (5 ≤ if vrTz2 && lrd2 == 5 && vr2 % 2 == 0 then 4 else lrd2)

theorem roundUpSpec_range (dLow qc dHigh ld : Nat) (tz : Bool) (hne : dLow ≤ dHigh)
    (hle : dLow ≤ qc + 1) (hqh : qc ≤ dHigh) :
    dLow ≤ (if roundUpSpec dLow qc dHigh ld tz then qc + 1 else qc) ∧
      (if roundUpSpec dLow qc dHigh ld tz then qc + 1 else qc) ≤ dHigh := by
  by_cases h1 : qc < dLow
  · have : roundUpSpec dLow qc dHigh ld tz = true := by unfold roundUpSpec; simp [h1]
    rw [this]; simp only [↓reduceIte]; omega
  · by_cases h2 : qc ≥ dHigh
    · have : roundUpSpec dLow qc dHigh ld tz = false := by unfold roundUpSpec; simp [h1, h2]
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · cases roundUpSpec dLow qc dHigh ld tz <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem d0_mod_ne {wl wh f d0 : Nat} (hs : ¬ Cont wl wh f) (h1 : lvc wl f ≤ d0)
    (h2 : d0 ≤ lv wh f) : d0 % 10 ≠ 0 := by
  intro h0
  apply hs
  refine (cont_iff _ _ _).2 ⟨d0 / 10, ?_, ?_⟩
  · have e : 10 ^ (f + 1) * (d0 / 10) = 10 ^ f * d0 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)]
    rw [e]; exact (lvc_le_iff _ _ _).1 h1
  · have e : 10 ^ (f + 1) * (d0 / 10) = 10 ^ f * d0 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)]
    rw [e]; exact (le_lv_iff _ _ _).1 h2

theorem strip_id (d : Nat) (k : Int) (h : d % 10 ≠ 0) : stripTrailingZeros10 32 d k = (d, k) := by
  simp [stripTrailingZeros10, h]

theorem up_eq {wl C wh : Nat} (g : Glob wl C wh) (f : Nat) (hc : ∀ t, t < f → Cont wl wh t)
    (ab vmTz1 : Bool) (vm2 : Nat) (vrTz2 : Bool)
    (hD : lv C f < lvc wl f ↔ (lv C f = vm2 ∧ (ab = false ∨ vmTz1 = false)))
    (htie : ldAt C f = 5 → vrTz2 = tzAt C f) :
    ryuUp ab vmTz1 (lv C f) vm2 (ldAt C f) vrTz2 =
      roundUpSpec (lvc wl f) (lv C f) (lv wh f) (ldAt C f) (tzAt C f) := by
  unfold ryuUp roundUpSpec
  by_cases h1 : lv C f < lvc wl f
  · have h1' := hD.1 h1
    have : (lv C f == vm2 && (!ab || !vmTz1)) = true := by
      rcases h1' with ⟨e, h | h⟩ <;> simp [e, h]
    simp [h1, this]
  · have h1' : (lv C f == vm2 && (!ab || !vmTz1)) = false := by
      cases hb : (lv C f == vm2 && (!ab || !vmTz1)) with
      | false => rfl
      | true =>
        exfalso; apply h1; apply hD.2
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hb
        exact hb
    simp only [h1, h1', Bool.false_or, ↓reduceIte]
    by_cases h2 : lv C f ≥ lv wh f
    · have hne : lvc wl f ≤ lv wh f := by
        cases f with
        | zero => rw [lvc_zero, lv_zero]; exact Nat.le_trans g.wl_le g.le_wh
        | succ k => exact hc k (by omega)
      have h5 := ldAt_lt_five g hne h2
      simp only [h2, ↓reduceIte, decide_eq_false_iff_not]
      split <;> omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : ldAt C f > 5
      · have hb : (ldAt C f == 5) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [h3, hb, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq]
        omega
      · by_cases h4 : ldAt C f < 5
        · have hb : (ldAt C f == 5) = false := by rw [beq_eq_false_iff_ne]; omega
          simp only [h3, h4, hb, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not]
          omega
        · have h5 : ldAt C f = 5 := by omega
          rw [htie h5, h5]
          cases tzAt C f <;> rcases Nat.mod_two_eq_zero_or_one (lv C f) with h | h <;> simp [h]

theorem final_eq {wl C wh : Nat} (g : Glob wl C wh) (k0 : Int) (f : Nat) (hc : ∀ t, t < f → Cont wl wh t)
    (hs : ¬ Cont wl wh f) (ab vmTz1 : Bool) (vm2 : Nat) (vrTz2 : Bool)
    (hD : lv C f < lvc wl f ↔ (lv C f = vm2 ∧ (ab = false ∨ vmTz1 = false)))
    (htie : ldAt C f = 5 → vrTz2 = tzAt C f) (hov : lv C f + 1 < 2 ^ 32) (e : Int)
    (he : e = k0 + f) :
    ((lv C f + if ryuUp ab vmTz1 (lv C f) vm2 (ldAt C f) vrTz2 then 1 else 0) % 2 ^ 32, e) =
      specFinal (lvlState wl C wh k0 f) := by
  have hne : lvc wl f ≤ lv wh f := by
    cases f with
    | zero => rw [lvc_zero, lv_zero]; exact Nat.le_trans g.wl_le g.le_wh
    | succ k => exact hc k (by omega)
  rw [lvlState, specFinal_mk, up_eq g f hc ab vmTz1 vm2 vrTz2 hD htie]
  obtain ⟨r1, r2⟩ := roundUpSpec_range (lvc wl f) (lv C f) (lv wh f) (ldAt C f) (tzAt C f) hne
    (lvc_le_lv_succ g.wl_le f) (lv_le_of_le f g.le_wh)
  rw [strip_id _ _ (d0_mod_ne hs r1 r2), he]
  cases roundUpSpec (lvc wl f) (lv C f) (lv wh f) (ldAt C f) (tzAt C f) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
  | true =>
    simp only [↓reduceIte]
    rw [Nat.mod_eq_of_lt hov]

/-! ## 7. Main theorem -/

theorem hD_of_loInv {c : S4Ctx} {f vm : Nat} {vmTz : Bool} (h : LoInv c f vmTz)
    (hvm : vm = lv c.lo f) (hC : c.lo < c.C) :
    lv c.C f < lvc c.wl f ↔ (lv c.C f = vm ∧ (c.ab = false ∨ vmTz = false)) := by
  have hle : vm ≤ lv c.C f := by rw [hvm]; exact lv_le_of_le f (Nat.le_of_lt hC)
  rcases h with ⟨hab, hwl, h1, h2⟩ | ⟨hab, hwl, h1⟩
  · rw [hwl, hab, lvc_eq, ← hvm]
    cases vmTz with
    | true =>
      have hm := h1 rfl
      simp only [hm, ↓reduceIte, Nat.add_zero]
      constructor
      · intro h; omega
      · rintro ⟨_, h | h⟩ <;> exact absurd h (by decide)
    | false =>
      obtain ⟨_, h3⟩ := h2 rfl
      by_cases hm : c.lo % 10 ^ f = 0
      · have hne : vm ≠ lv c.C f := fun e => h3 (by rw [← hvm]; exact e) hm
        simp only [hm, ↓reduceIte, Nat.add_zero]
        constructor
        · intro h; omega
        · rintro ⟨e, _⟩; omega
      · simp only [hm, ↓reduceIte]
        constructor
        · intro h; exact ⟨by omega, Or.inr trivial⟩
        · rintro ⟨e, _⟩; omega
  · rw [hwl, lvc_add_one, ← hvm]
    constructor
    · intro h; exact ⟨by omega, Or.inl hab⟩
    · rintro ⟨e, _⟩; omega

/-- What Step 3 must establish for Step 4 to agree with the spec (`q` is the entry level). -/
structure Entry (c : S4Ctx) (s : F2DStep3) (k0 : Int) : Prop where
  g : Glob c.wl c.C c.wh
  lo_lt : c.lo < c.C
  lo_pos : 1 ≤ c.lo
  lo : LoInv c c.q s.vmTz
  vr_eq : s.vr = lv c.C c.q
  vm_eq : s.vm = lv c.lo c.q
  vp_eq : s.vp / 10 = lv c.wh (c.q + 1)
  lrd_eq : s.lrd = c.lrdE
  vrTz_eq : s.vrTz = c.vrTzE
  lrd_stop : lv c.wh (c.q + 1) ≤ lv c.lo (c.q + 1) → c.lrdE = ldAt c.C c.q
  cont_below : ∀ t, t < c.q → Cont c.wl c.wh t
  tie : ∀ f, c.q ≤ f → ¬ Cont c.wl c.wh f → (f = c.q → c.lrdE = ldAt c.C c.q) →
    ldAt c.C f = 5 → vrTzAt c f = tzAt c.C f
  wh_lt : c.wh < 10 ^ 1000
  ov : lv c.wh c.q + 1 < 2 ^ 32
  e10_eq : s.e10 = k0 + c.q

theorem f2dGen_eq (c : S4Ctx) (s : F2DStep3) (k0 : Int) (E : Entry c s k0) :
    f2dGen s c.ab = specFinal (shrinkInterval10 1200 c.wl c.C c.wh k0 0 true) := by
  have hC : c.lo ≤ c.C := Nat.le_of_lt E.lo_lt
  have h0 : Rel1 c c.q s.vr s.vp s.vm 0 s.lrd s.vmTz s.vrTz :=
    ⟨Nat.le_refl _, by simp, E.vr_eq, E.vm_eq, E.vp_eq, fun _ => E.lrd_eq,
      fun h => absurd rfl h, by rw [E.vrTz_eq]; simp [vrTzAt], E.lo⟩
  have P1 := loop1_spec c s.vp s.vr s.vm 0 s.lrd c.q s.vmTz s.vrTz h0
  have hfuel : ∀ f, (∀ t, t < f → Cont c.wl c.wh t) → f ≤ 1200 := fun f hc => by
    rcases Nat.eq_zero_or_pos f with h | h
    · omega
    · have := cont_bound (hc (f - 1) (by omega)) E.g.wl_pos E.wh_lt; omega
  have hov : ∀ f, c.q ≤ f → lv c.C f + 1 < 2 ^ 32 := fun f hf => by
    have := lv_anti c.wh hf; have := lv_le_of_le f E.g.le_wh; have := E.ov; omega
  unfold f2dGen
  generalize d2dGeneralLoop1 s.vr s.vp s.vm 0 s.lrd s.vmTz s.vrTz = r1 at P1 ⊢
  obtain ⟨vr1, vp1, vm1, rem1, lrd1, vmTz1, vrTz1⟩ := r1
  obtain ⟨f1, hf1, hc1, hr1, hs1⟩ := P1
  simp only at hr1 hs1 ⊢
  have hl1 : lrd1 = ldAt c.C f1 := by
    by_cases he : f1 = c.q
    · have hst : lv c.wh (c.q + 1) ≤ lv c.lo (c.q + 1) := by
        rw [← he, ← hr1.vp_eq, lv_succ, ← hr1.vm_eq]; exact hs1
      rw [hr1.lrd_q he, E.lrd_stop hst, he]
    · exact hr1.lrd_eq he
  have hcall : ∀ t, t < f1 → Cont c.wl c.wh t := fun t ht => by
    by_cases htq : t < c.q
    · exact E.cont_below t htq
    · exact hc1 t (by omega) ht
  cases vmTz1 with
  | false =>
    have hs : ¬ Cont c.wl c.wh f1 := by
      unfold Cont
      rw [lvc_step hr1.lo hr1.vm_eq, ← hr1.vp_eq]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      omega
    rw [shrink_from_zero c.wl c.C c.wh k0 f1 1200 (hfuel f1 hcall) hcall hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr1.vr_eq, hl1]
    exact final_eq E.g k0 f1 hcall hs c.ab false vm1 vrTz1
      (hD_of_loInv hr1.lo hr1.vm_eq E.lo_lt)
      (fun h5 => by
        rw [hr1.vrTz_eq]
        exact E.tie f1 hr1.q_le hs (fun he => by rw [← hr1.lrd_q he, hl1, he]) h5)
      (hov f1 hr1.q_le) _ (by rw [E.e10_eq, hr1.rem_eq]; have := hr1.q_le; omega)
  | true =>
    obtain ⟨hab, hwl, hdvd⟩ : c.ab = true ∧ c.wl = c.lo ∧ c.lo % 10 ^ f1 = 0 := by
      rcases hr1.lo with ⟨hab, hwl, h1, _⟩ | ⟨_, _, h1⟩
      · exact ⟨hab, hwl, h1 rfl⟩
      · exact absurd h1 (by decide)
    have h2 : Rel2 c f1 vr1 vm1 rem1 lrd1 vrTz1 :=
      ⟨hr1.q_le, hr1.rem_eq, hr1.vr_eq, hr1.vm_eq, hl1,
       fun he => by rw [← hr1.lrd_q he, hl1], hr1.vrTz_eq, hab, hwl, hdvd,
       by rw [← hr1.vp_eq]; exact hs1⟩
    have P2 := loop2_spec c E.lo_pos (Nat.le_trans hC E.g.le_wh) vm1 vr1 vp1 rem1 lrd1 f1
      vrTz1 h2
    simp only [↓reduceIte]
    generalize d2dGeneralLoop2 vr1 vp1 vm1 rem1 lrd1 vrTz1 = r2 at P2 ⊢
    obtain ⟨vr2, vp2, vm2, rem2, lrd2, vrTz2⟩ := r2
    obtain ⟨f, hf, hc2, hs, hr2⟩ := P2
    simp only at hr2 ⊢
    have hcall2 : ∀ t, t < f → Cont c.wl c.wh t := fun t ht => by
      by_cases h : t < f1
      · exact hcall t h
      · exact hc2 t (by omega) ht
    rw [shrink_from_zero c.wl c.C c.wh k0 f 1200 (hfuel f hcall2) hcall2 hs]
    rw [hr2.vr_eq, hr2.lrd_eq]
    exact final_eq E.g k0 f hcall2 hs c.ab true vm2 vrTz2
      (hD_of_loInv (Or.inl ⟨hab, hwl, fun _ => hr2.lo_dvd, fun h => absurd h (by decide)⟩)
        hr2.vm_eq E.lo_lt)
      (fun h5 => by
        rw [hr2.vrTz_eq]
        exact E.tie f hr2.q_le hs (fun he => by rw [hr2.lrdE_eq he, he]) h5)
      (hov f hr2.q_le) _ (by rw [E.e10_eq, hr2.rem_eq]; have := hr2.q_le; omega)

/-- **Step 4 agrees with the spec's tail**, given the Step 3 entry facts. -/
theorem f2dStep4_eq_spec (c : S4Ctx) (s : F2DStep3) (k0 : Int) (E : Entry c s k0) :
    f2dStep4 s c.ab = specFinal (shrinkInterval10 1200 c.wl c.C c.wh k0 0 true) := by
  rw [f2dStep4_eq_gen]; exact f2dGen_eq c s k0 E

end CaseStudies.Ryu
