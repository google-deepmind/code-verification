/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DEquivStep4A

/-!
# Step 4 of `d2d` against the tail of `chooseDecimal` (`CaseStudies.Ryu.Proofs.D2DEquivStep4B`)

- **Role**: `Role::Proof` (untrusted). Pure arithmetic: given a Step-3 state `s` that describes
  the scaled interval `[wl, wh]` with center `C` at decimal offset `q` (`D2DStep4.Hyp`),
  `d2dStep4 s a` computes the same digits and exponent as the tail of `chooseDecimal`.
- **Key exports** (namespace `CaseStudies.Ryu.D2DStep4`):
  - `Hyp`: the Step-3 facts the proof needs.
  - `step4_eq`: `d2dStep4 s a = specTail wl C wh k0 = (d0, k0 + N)` with bounds on `d0` and `N`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace D2DStep4

/-- The Step-3 facts used by Step 4. `L < C ≤ wh` are the scaled spec values (`wl = L` or
    `L + 1`), `q` is the number of decimal digits already removed by Step 3. -/
structure Hyp (s : D2DStep3) (a : Bool) (L C wl wh q : Nat) (k0 : Int) : Prop where
  hwl : wl = if a then L else L + 1
  hL1 : 1 ≤ L
  hLC : L < C
  hCwh : C ≤ wh
  hsym : C - wl ≤ wh - C
  hvr : s.vr = C / 10 ^ q
  hvm : s.vm = L / 10 ^ q
  hvp : s.vp / 10 = wh / 10 ^ (q + 1)
  he10 : s.e10 = k0 + q
  hvmS : s.vmTz = true → a = true ∧ L % 10 ^ q = 0
  hvmC : a = true → L % 10 ^ (q + 1) = 0 → s.vmTz = true
  hvrS : s.vrTz = true → C % 10 ^ q = 0
  hvrC : ∀ n, q ≤ n → C % 10 ^ n = 0 → C / 10 ^ n % 10 = 5 → s.vrTz = true
  hwidth : q = 0 ∨ 10 ^ (q + 1) + wl ≤ wh + 1
  hwh64 : wh / 10 ^ q < 2 ^ 64
  hwhB : wh < 10 ^ 1200

/-- `N` is the number of digits removed by `shrinkInterval10`. -/
@[expose] def NFacts (wl wh q N : Nat) : Prop :=
  N ≤ 1200 ∧ q ≤ N ∧ (q < N ∨ q = 0) ∧ (∀ n < N, lo wl (n + 1) ≤ hi wh (n + 1)) ∧
    ¬ lo wl (N + 1) ≤ hi wh (N + 1)

variable {s : D2DStep3} {a : Bool} {L C wl wh q : Nat} {k0 : Int}

theorem Hyp.wlC (h : Hyp s a L C wl wh q k0) : wl ≤ C := by
  have := h.hLC; rw [h.hwl]; split <;> omega

theorem Hyp.wl1 (h : Hyp s a L C wl wh q k0) : 1 ≤ wl := by
  have := h.hL1; rw [h.hwl]; split <;> omega

theorem Hyp.pdiv (h : Hyp s a L C wl wh q k0) (j : Nat) :
    s.vp / 10 ^ (j + 1) = wh / 10 ^ (q + j + 1) := by
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, h.hvp, div_shift, Nat.add_right_comm]

theorem Hyp.mdiv (h : Hyp s a L C wl wh q k0) (j : Nat) : s.vm / 10 ^ j = L / 10 ^ (q + j) := by
  rw [h.hvm, div_shift]

theorem Hyp.rdiv (h : Hyp s a L C wl wh q k0) (j : Nat) : s.vr / 10 ^ j = C / 10 ^ (q + j) := by
  rw [h.hvr, div_shift]

theorem Hyp.first (h : Hyp s a L C wl wh q k0) : ∃ N, NFacts wl wh q N := by
  obtain ⟨N, hNB, hcont, hstop⟩ := exists_first (fun n => lo wl (n + 1) ≤ hi wh (n + 1)) 1200
    (not_sc_of_lt wl wh 1200 h.wl1 h.hwhB)
  have hscq : 0 < q → lo wl (q + 1) ≤ hi wh (q + 1) := by
    intro hq
    rcases h.hwidth with h0 | hw
    · omega
    · exact sc_of_width wl wh q hw
  have hqN : q ≤ N := by
    refine Nat.le_of_not_lt fun hNq => hstop (sc_anti wl wh (Nat.le_of_lt hNq) (hscq (by omega)))
  refine ⟨N, hNB, hqN, ?_, hcont, hstop⟩
  by_cases hq : q = 0
  · exact Or.inr hq
  · left
    refine Nat.lt_of_le_of_ne hqN fun hqN' => ?_
    subst hqN'
    exact hstop (hscq (by omega))

/-- A zero digit block: `10^(n+1) ∣ L` with `L ≥ 1`. -/
theorem digit_zero_of_mod (L n : Nat) (hL : 1 ≤ L) (h : L % 10 ^ (n + 1) = 0) :
    L / 10 ^ n % 10 = 0 ∧ L / 10 ^ n ≠ 0 := by
  have hm := mod_ten_pow_succ L n
  rw [h] at hm
  have hX := ten_pow_pos n
  have hX1 := ten_pow_pos (n + 1)
  have hp : 0 < L / 10 ^ (n + 1) :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h)) hX1
  rw [← div_ten_pow_succ] at hp
  refine ⟨?_, by omega⟩
  have h0 : 10 ^ n * (L / 10 ^ n % 10) = 0 := by omega
  rcases Nat.mul_eq_zero.mp h0 with h1 | h1
  · omega
  · exact h1

/-- The first index `J` where the Ryu loop condition fails, and the gap facts after it. -/
theorem Hyp.firstJ (h : Hyp s a L C wl wh q k0) {N : Nat} (hN : NFacts wl wh q N) :
    ∃ J, q + J ≤ N ∧ (∀ j < J, s.vm / 10 ^ (j + 1) < s.vp / 10 ^ (j + 1)) ∧
      s.vp / 10 ^ (J + 1) ≤ s.vm / 10 ^ (J + 1) ∧
      (∀ n, q + J ≤ n → n < N → a = true ∧ L % 10 ^ (n + 1) = 0) := by
  have hwl := h.hwl
  obtain ⟨_, hqN, _, hcont, hstop⟩ := hN
  obtain ⟨J, hJN, hrc, hnrc⟩ :=
    exists_first (fun j => L / 10 ^ (q + j + 1) < wh / 10 ^ (q + j + 1)) (N - q) (by
      intro hr; apply hstop; rw [hwl]
      exact sc_of_rc a L wh N (by rwa [show q + (N - q) + 1 = N + 1 by omega] at hr))
  refine ⟨J, by omega, fun j hj => ?_, ?_, fun n h1 h2 => ?_⟩
  · rw [h.mdiv, h.pdiv, ← Nat.add_assoc]; exact hrc j hj
  · rw [h.mdiv, h.pdiv, ← Nat.add_assoc]; exact Nat.le_of_not_lt hnrc
  · have hsc := hcont n h2
    rw [hwl] at hsc
    exact div_of_sc a L wh n hsc fun hr => hnrc (rc_anti L wh h1 hr)

/-- The common tail of both branches: the Ryu rounding equals `specRound`. -/
theorem Hyp.finish (h : Hyp s a L C wl wh q k0) {N : Nat} (hN : NFacts wl wh q N) (v T : Bool)
    (hV1 : v = true → a = true ∧ L % 10 ^ N = 0)
    (hV2 : v = false → a = true → L % 10 ^ N = 0 → N = 0)
    (hT : T = true → tz C N = true)
    (hTie : tz C N = true → ld C N = 5 → C / 10 ^ N < hi wh N → T = true) :
    ((s.vr / 10 ^ (N - q) + if ((s.vr / 10 ^ (N - q) == s.vm / 10 ^ (N - q) && (!a || !v)) ||
        decide (5 ≤ if (T && ld s.vr (N - q) == 5 && s.vr / 10 ^ (N - q) % 2 == 0) then 4
          else ld s.vr (N - q))) then 1 else 0) % 2 ^ 64,
      s.e10 + ((N - q : Nat) : Int)) =
    ((C / 10 ^ N + if specRound (C / 10 ^ N) (lo wl N) (hi wh N) (ld C N) (tz C N) then 1
        else 0) % 2 ^ 64, k0 + N) := by
  have hwl := h.hwl
  obtain ⟨_, hqN, hqN', hcont, _⟩ := hN
  have hR : s.vr / 10 ^ (N - q) = C / 10 ^ N := by rw [h.rdiv, Nat.add_sub_cancel' hqN]
  have hM : s.vm / 10 ^ (N - q) = L / 10 ^ N := by rw [h.mdiv, Nat.add_sub_cancel' hqN]
  have hld : ld s.vr (N - q) = ld C N := by rw [h.hvr]; exact ld_shift C q N hqN' hqN
  have he : s.e10 + ((N - q : Nat) : Int) = k0 + N := by rw [h.he10]; omega
  have hE : decide (C / 10 ^ N < lo wl N) = (C / 10 ^ N == L / 10 ^ N && (!a || !v)) := by
    rw [hwl]; exact round_E a L C N v h.hLC hV1 hV2
  have hround := round_eq (C / 10 ^ N) (lo wl N) (hi wh N) (ld C N) (tz C N) _ T hE
    (digit_lt_five wl C wh N h.hsym h.wlC h.hCwh hcont) hT hTie
  rw [hR, hM, hld, he, hround]

/-- `vmTz` after `j + 1` loop steps is set when `10^(q+j) ∣ L`. -/
theorem Hyp.vtrue (h : Hyp s a L C wl wh q k0) (j : Nat) (ha : a = true)
    (h1 : L % 10 ^ (q + 1) = 0) (h2 : L % 10 ^ (q + j) = 0) :
    (s.vmTz && tz s.vm (j + 1)) = true := by
  simp only [Bool.and_eq_true]
  refine ⟨h.hvmC ha h1, ?_⟩
  rw [tz_iff, h.hvm, ← mod_shift_iff L q j (mod_of_mod_le (Nat.le_succ q) h1)]
  exact h2

/-- At an exact tie, Ryu's `vrTz` flag is set. -/
theorem Hyp.tie (h : Hyp s a L C wl wh q k0) {N : Nat} (hN : NFacts wl wh q N)
    (ht : tz C N = true) (hd : ld C N = 5) : s.vrTz = true ∧ tz s.vr (N - q) = true := by
  obtain ⟨_, hqN, hqN', _, _⟩ := hN
  cases N with
  | zero => simp [ld] at hd
  | succ n =>
    have ht' := ht
    rw [tz_iff] at ht'
    refine ⟨h.hvrC n (by omega) ht' hd, ?_⟩
    rw [h.hvr]; exact tz_shift_rev C q (n + 1) hqN' hqN ht

theorem Hyp.hT (h : Hyp s a L C wl wh q k0) {N : Nat} (hN : NFacts wl wh q N)
    (hT : (s.vrTz && tz s.vr (N - q)) = true) : tz C N = true := by
  obtain ⟨_, hqN, hqN', _, _⟩ := hN
  simp only [Bool.and_eq_true] at hT
  have ht := hT.2
  rw [h.hvr] at ht
  exact tz_shift C q N (h.hvrS hT.1) hqN' hqN ht

/-- The general branch (`vmTz || vrTz`). -/
theorem Hyp.general (h : Hyp s a L C wl wh q k0) {N : Nat} (hN : NFacts wl wh q N)
    (hb : (s.vmTz || s.vrTz) = true) :
    d2dStep4 s a = ((C / 10 ^ N + if specRound (C / 10 ^ N) (lo wl N) (hi wh N) (ld C N)
        (tz C N) then 1 else 0) % 2 ^ 64, k0 + N) := by
  have hN0 := hN
  obtain ⟨_, hqN, hqN', _, hstop⟩ := hN0
  obtain ⟨J1, hJN, hrc, hstopJ, hgap⟩ := h.firstJ hN
  have hl1 := loop1_start s.vr s.vp s.vm s.vmTz s.vrTz J1 hrc hstopJ
  unfold d2dStep4
  simp only [hb, ↓reduceIte, hl1]
  by_cases hv : (s.vmTz && tz s.vm (J1 + 1)) = true
  · have hLN : a = true ∧ L % 10 ^ N = 0 := by
      have hv' := hv
      simp only [Bool.and_eq_true] at hv'
      obtain ⟨ha, hq⟩ := h.hvmS hv'.1
      have hJ := hv'.2
      rw [tz_iff, h.hvm, ← mod_shift_iff L q J1 hq] at hJ
      refine ⟨ha, ?_⟩
      by_cases hlt : q + J1 < N
      · have := (hgap (N - 1) (by omega) (by omega)).2
        rwa [Nat.sub_add_cancel (by omega)] at this
      · rwa [show N = q + J1 by omega]
    have hz : ∀ j, J1 ≤ j → j < N - q → s.vm / 10 ^ j % 10 = 0 ∧ s.vm / 10 ^ j ≠ 0 := by
      intro j hj1 hj2
      rw [h.mdiv]
      exact digit_zero_of_mod L (q + j) h.hL1 (hgap (q + j) (by omega) (by omega)).2
    have hs2 : s.vm / 10 ^ (N - q) % 10 ≠ 0 ∨ s.vm / 10 ^ (N - q) = 0 := by
      rw [h.mdiv, Nat.add_sub_cancel' hqN]
      refine Classical.or_iff_not_imp_right.mpr fun hne hd => hstop ?_
      have hm := mod_ten_pow_succ L N
      rw [hLN.2, hd, Nat.mul_zero] at hm
      rw [h.hwl, hLN.1]
      exact sc_of_div L wh N (by have := h.hLC; have := h.hCwh; omega) hm
    have hl2 := loop2_run s.vr s.vp s.vm s.vrTz J1 (N - q) hz hs2 (N - q - J1) J1 (Nat.le_refl _)
      (by omega)
    simp only [hv, ↓reduceIte, hl2]
    exact h.finish hN true (s.vrTz && tz s.vr (N - q)) (fun _ => hLN) (fun hf => by cases hf)
      (h.hT hN) (fun ht hd _ => by
        obtain ⟨h1, h2⟩ := h.tie hN ht hd
        simp only [h1, h2, Bool.and_self])
  · have hJ : J1 = N - q := by
      refine Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun hlt => hv ?_)
      have hg := hgap (q + J1) (Nat.le_refl _) (by omega)
      exact h.vtrue J1 hg.1 (mod_of_mod_le (by omega) hg.2) (mod_of_mod_le (by omega) hg.2)
    subst hJ
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    refine h.finish hN _ (s.vrTz && tz s.vr (N - q)) (fun hvt => by cases hvt)
      (fun _ ha hL => Nat.eq_zero_of_not_pos fun hpos => hv ?_) (h.hT hN) (fun ht hd _ => by
        obtain ⟨h1, h2⟩ := h.tie hN ht hd
        simp only [h1, h2, Bool.and_self])
    exact h.vtrue (N - q) ha (mod_of_mod_le (by omega) hL)
      (by rwa [Nat.add_sub_cancel' hqN])

/-- The common branch (`!vmTz && !vrTz`). -/
theorem Hyp.common (h : Hyp s a L C wl wh q k0) {N : Nat} (hN : NFacts wl wh q N)
    (hb : (s.vmTz || s.vrTz) = false) :
    d2dStep4 s a = ((C / 10 ^ N + if specRound (C / 10 ^ N) (lo wl N) (hi wh N) (ld C N)
        (tz C N) then 1 else 0) % 2 ^ 64, k0 + N) := by
  obtain ⟨hmF, hrF⟩ := Bool.or_eq_false_iff.mp hb
  have hN0 := hN
  obtain ⟨_, hqN, hqN', _, _⟩ := hN0
  obtain ⟨J, hJN, hrc, hstopJ, hgap⟩ := h.firstJ hN
  have hJ : q + J = N := by
    refine Nat.le_antisymm hJN (Nat.le_of_not_lt fun hlt => ?_)
    have hg := hgap (q + J) (Nat.le_refl _) hlt
    have := h.hvmC hg.1 (mod_of_mod_le (by omega) hg.2)
    rw [hmF] at this; cases this
  have hcr : ∀ j0, j0 ≤ J → d2dCommonLoop (s.vr / 10 ^ j0) (s.vp / 10 ^ j0) (s.vm / 10 ^ j0) j0
      (decide (5 ≤ ld s.vr j0)) =
      (s.vr / 10 ^ J, s.vp / 10 ^ J, s.vm / 10 ^ J, J, decide (5 ≤ ld s.vr J)) :=
    fun j0 hj0 => common_run s.vr s.vp s.vm j0 J (fun j _ hj => hrc j hj) hstopJ (J - j0) j0 (Nat.le_refl _)
      (by omega)
  have hfin := h.finish hN false false (fun hf => by cases hf)
    (fun _ ha hL => Nat.eq_zero_of_not_pos fun hpos => by
      have := (Bool.and_eq_true _ _).mp
        (h.vtrue (N - q) ha (mod_of_mod_le (by omega) hL) (by rwa [Nat.add_sub_cancel' hqN]))
      rw [hmF] at this; exact Bool.false_ne_true this.1)
    (fun hf => by cases hf) (fun ht hd _ => by
      have := (h.tie hN ht hd).1
      rw [hrF] at this; cases this)
  subst hJ
  rw [Nat.add_sub_cancel_left] at hfin
  simp only [Bool.not_false, Bool.or_true, Bool.and_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at hfin
  unfold d2dStep4
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hfast
    have hJ2 : 2 ≤ J := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have := rc_anti s.vm s.vp (show J ≤ 1 by omega) hfast
      omega
    have h2 := hcr 2 hJ2
    rw [← fast_digit] at h2
    simp only [show s.vr / 10 ^ 2 = s.vr / 100 from rfl, show s.vp / 10 ^ 2 = s.vp / 100 from rfl,
      show s.vm / 10 ^ 2 = s.vm / 100 from rfl] at h2
    simp only [h2]
    exact hfin
  · have h0 : d2dCommonLoop s.vr s.vp s.vm 0 false =
        (s.vr / 10 ^ J, s.vp / 10 ^ J, s.vm / 10 ^ J, J, decide (5 ≤ ld s.vr J)) := by
      simpa [ld] using hcr 0 (Nat.zero_le _)
    simp only [h0]
    exact hfin

/-- **Step 4.** `d2dStep4` computes the tail of `chooseDecimal` on `[wl, wh]` around `C`. -/
theorem step4_eq (h : Hyp s a L C wl wh q k0) :
    ∃ N d0 : Nat, d2dStep4 s a = (d0, k0 + N) ∧ specTail wl C wh k0 = (d0, k0 + N) ∧
      1 ≤ d0 ∧ d0 ≤ wh / 10 ^ N ∧ d0 % 10 ≠ 0 ∧ N ≤ 1200 ∧
      (∀ n, 10 ^ n + wl ≤ wh + 1 → n ≤ N) := by
  obtain ⟨N, hN⟩ := h.first
  have hN0 := hN
  obtain ⟨hNB, hqN, hqN', hcont, hstop⟩ := hN0
  have hsc : lo wl N ≤ hi wh N := by
    cases N with
    | zero => rw [lo_zero, hi_zero]; have := h.wlC; have := h.hCwh; omega
    | succ n => exact hcont n (by omega)
  have hrng := d0_range wl C wh N (ld C N) (tz C N) h.wlC h.hCwh hsc
  have hmod := d0_mod wl wh N _ hrng.1 hrng.2 hstop
  have hlo := lo_pos wl N h.wl1
  have hhi64 : hi wh N < 2 ^ 64 := by
    have := h.hwh64
    unfold hi
    calc wh / 10 ^ N ≤ wh / 10 ^ q := Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hqN)
          (ten_pow_pos q)
      _ < 2 ^ 64 := this
  have hstep : d2dStep4 s a = ((if specRound (C / 10 ^ N) (lo wl N) (hi wh N) (ld C N) (tz C N)
      then C / 10 ^ N + 1 else C / 10 ^ N), k0 + N) := by
    have hgen : d2dStep4 s a = ((C / 10 ^ N + if specRound (C / 10 ^ N) (lo wl N) (hi wh N)
        (ld C N) (tz C N) then 1 else 0) % 2 ^ 64, k0 + N) := by
      cases hb : (s.vmTz || s.vrTz)
      · exact h.common hN hb
      · exact h.general hN hb
    rw [hgen]
    congr 1
    split
    · rename_i hr; simp only [hr, ↓reduceIte] at hrng; exact Nat.mod_eq_of_lt (by omega)
    · rename_i hr; simp only [hr, Bool.false_eq_true, ↓reduceIte] at hrng
      exact Nat.mod_eq_of_lt (by omega)
  have hsh := shrink_run wl C wh k0 N hcont hstop N 0 1200 (Nat.zero_add N) hNB
  simp only [lo_zero, hi_zero, Nat.pow_zero, Nat.div_one, Int.natCast_zero, Int.add_zero] at hsh
  refine ⟨N, _, hstep, ?_, by omega, hrng.2, hmod, hNB, fun n hn => ?_⟩
  · rw [specTail_eq wl C wh k0 _ _ _ _ _ _ hsh]
    exact strip_of_mod _ _ hmod
  · refine Nat.le_of_not_lt fun hlt => hstop ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact sc_anti wl wh (show N ≤ m by omega) (sc_of_width wl wh m hn)

end D2DStep4
end CaseStudies.Ryu
