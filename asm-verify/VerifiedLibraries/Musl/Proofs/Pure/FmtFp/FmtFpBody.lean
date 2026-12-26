/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat

/-!
# `%g` Formatting Body Equivalence (`FmtFpModel` ↔ `formatG`)

Connects a normalized non-empty base-$10^9$ limb list `(rIdx, aIdx, limbs)` with
nonzero head and tail limbs to its decimal digit sequence `limbsToDecDigits limbs`,
and proves that `fmtFpAdjustG` + `fmtFpBodyF`/`fmtFpBodyE` (with `fl = 0`, `t = 'g'`)
produces byte-for-byte identical output to `formatG`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

private theorem list_replicate_add {α : Type _} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem list_flatMap_congr {α β : Type _} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x (by simp), ih (fun a ha => h a (by simp [ha]))]

private theorem list_getLastD_eq_getLast {α : Type _} :
    ∀ (l : List α) (hne : l ≠ []) (d : α), l.getLastD d = l.getLast hne
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | _ :: y :: ys, _, d => list_getLastD_eq_getLast (y :: ys) (by simp) d

private theorem list_getD_eq_getElem {α : Type _} :
    ∀ (l : List α) (i : Nat) (d : α) (hi : i < l.length), l.getD i d = l[i]
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, d, hi => list_getD_eq_getElem xs i d (by simp at hi; omega)

private theorem list_ne_nil_split_last {α : Type _} :
    ∀ (l : List α), l ≠ [] → ∃ init last, l = init ++ [last]
  | [], hne => absurd rfl hne
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: ys, _ => by
    obtain ⟨init, last, h⟩ := list_ne_nil_split_last (y :: ys) (by simp)
    exact ⟨x :: init, last, by rw [h]; rfl⟩

private theorem list_length_pos_of_ne_nil {α : Type _} {l : List α} (hne : l ≠ []) :
    0 < l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

/-- Expand a base-$10^9$ limb list (with nonzero head) into its exact big-endian decimal digits. -/
@[expose] def limbsToDecDigits : List (BitVec 32) → List Nat
  | [] => []
  | l0 :: rest =>
    natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat ++
      rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)

private theorem flatMap_pad9_length (ls : List (BitVec 32)) :
    (ls.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).length = 9 * ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [List.flatMap_cons, natToDecDigitsFixed_length, ih]; omega

private theorem flatMap_pad9_val (ls : List (BitVec 32)) (hlt : LimbsLtBase ls) :
    decDigitsVal (ls.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)) = limbVal ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : l.toNat < BASE := hlt l (by simp)
    have hls : LimbsLtBase ls := fun x hx => hlt x (by simp [hx])
    simp only [List.flatMap_cons, decDigitsVal_append, flatMap_pad9_length, ih hls, limbVal_cons]
    have h1 : decDigitsVal (natToDecDigitsFixed 9 l.toNat) = l.toNat :=
      decDigitsVal_natToDecDigitsFixed 9 l.toNat (by simpa [BASE] using hl)
    have hpow : 10 ^ (9 * ls.length) = BASE ^ ls.length := by
      rw [Nat.pow_mul]; rfl
    rw [h1, hpow]

theorem limbsToDecDigits_length (l0 : BitVec 32) (rest : List (BitVec 32)) :
    (limbsToDecDigits (l0 :: rest)).length = floorLog10Limb l0.toNat + 1 + 9 * rest.length := by
  simp only [limbsToDecDigits, List.length_append, natToDecDigitsFixed_length, flatMap_pad9_length]

theorem limbsToDecDigits_lt10 (limbs : List (BitVec 32)) :
    ∀ d ∈ limbsToDecDigits limbs, d < 10 := by
  cases limbs with
  | nil => simp [limbsToDecDigits]
  | cons l0 rest =>
    intro d hd
    simp only [limbsToDecDigits, List.mem_append, List.mem_flatMap] at hd
    rcases hd with hd | ⟨l, _, hd⟩
    · exact natToDecDigitsFixed_lt10 _ _ d hd
    · exact natToDecDigitsFixed_lt10 _ _ d hd

theorem limbsToDecDigits_val (l0 : BitVec 32) (rest : List (BitVec 32))
    (hlt : LimbsLtBase (l0 :: rest)) (hpos : 0 < l0.toNat) :
    decDigitsVal (limbsToDecDigits (l0 :: rest)) = limbVal (l0 :: rest) := by
  have hl0 : l0.toNat < BASE := hlt l0 (by simp)
  have hrest : LimbsLtBase rest := fun x hx => hlt x (by simp [hx])
  have hfl := floorLog10Limb_bounds l0.toNat hpos hl0
  simp only [limbsToDecDigits, decDigitsVal_append, flatMap_pad9_length,
    flatMap_pad9_val rest hrest, limbVal_cons]
  rw [decDigitsVal_natToDecDigitsFixed _ _ hfl.2.2]
  have hpow : 10 ^ (9 * rest.length) = BASE ^ rest.length := by
    rw [Nat.pow_mul]; rfl
  rw [hpow]

theorem limbsToDecDigits_bounds (l0 : BitVec 32) (rest : List (BitVec 32))
    (hlt : LimbsLtBase (l0 :: rest)) (hpos : 0 < l0.toNat) :
    let K := 9 * rest.length + floorLog10Limb l0.toNat
    10 ^ K ≤ limbVal (l0 :: rest) ∧ limbVal (l0 :: rest) < 10 ^ (K + 1) := by
  have hl0 : l0.toNat < BASE := hlt l0 (by simp)
  have hrest : LimbsLtBase rest := fun x hx => hlt x (by simp [hx])
  have hfl := floorLog10Limb_bounds l0.toNat hpos hl0
  have hrlt : limbVal rest < BASE ^ rest.length := limbVal_lt_pow rest hrest
  have hpow : BASE ^ rest.length = 10 ^ (9 * rest.length) := by rw [Nat.pow_mul]; rfl
  simp only [limbVal_cons]
  constructor
  · have h1 := Nat.mul_le_mul_right (BASE ^ rest.length) hfl.2.1
    rw [hpow, ← Nat.pow_add, Nat.add_comm (floorLog10Limb l0.toNat)] at h1
    rw [hpow]; omega
  · have h1 : (l0.toNat + 1) * BASE ^ rest.length ≤ 10 ^ (floorLog10Limb l0.toNat + 1) * BASE ^ rest.length :=
      Nat.mul_le_mul_right _ hfl.2.2
    rw [Nat.add_mul, Nat.one_mul, hpow, ← Nat.pow_add] at h1
    have hsum : floorLog10Limb l0.toNat + 1 + 9 * rest.length = 9 * rest.length + floorLog10Limb l0.toNat + 1 := by omega
    rw [hsum] at h1
    rw [hpow] at hrlt ⊢; omega

theorem fmtFpCalcE_add_K (rIdx aIdx : Nat) (l0 : BitVec 32) (rest : List (BitVec 32)) :
    let zIdx := aIdx + (l0 :: rest).length
    let e0 := fmtFpCalcE aIdx rIdx (l0 :: rest)
    9 * (Int.ofNat zIdx - Int.ofNat rIdx - 1) + e0 =
      Int.ofNat (9 * rest.length + floorLog10Limb l0.toNat) := by
  simp only [fmtFpCalcE, List.length_cons, Int.ofNat_eq_natCast]
  omega

/-- `trimTrailingZeros` strips exactly a maximal trailing block of zeros when the prefix ends in a nonzero digit. -/
theorem trimTrailingZeros_append_zeros (xs : List Nat) (k : Nat)
    (hne : xs ≠ []) (hlast : xs.getLast hne ≠ 0) :
    trimTrailingZeros (xs ++ List.replicate k 0) = xs := by
  have hdrop_rep : ∀ (m : Nat) (ys : List Nat), ys ≠ [] → ys.head! ≠ 0 →
      trimTrailingZeros.dropZero (List.replicate m 0 ++ ys) = ys := by
    intro m
    induction m with
    | zero =>
      intro ys hys hhd
      cases ys with
      | nil => exact absurd rfl hys
      | cons y ys' =>
        simp only [List.replicate_zero, List.nil_append]
        cases ys' with
        | nil => rfl
        | cons y2 ys'' =>
          have hy0 : y ≠ 0 := by simpa [List.head!] using hhd
          cases y with
          | zero => exact absurd rfl hy0
          | succ n => rfl
    | succ m ih =>
      intro ys hys hhd
      rw [List.replicate_succ, List.cons_append]
      have hne_tail : List.replicate m 0 ++ ys ≠ [] := by
        intro h; exact hys (List.append_eq_nil_iff.mp h).2
      cases h : List.replicate m 0 ++ ys with
      | nil => exact absurd h hne_tail
      | cons a b =>
        change trimTrailingZeros.dropZero (a :: b) = ys
        rw [← h]
        exact ih ys hys hhd
  unfold trimTrailingZeros
  rw [List.reverse_append, List.reverse_replicate]
  have hrev_ne : xs.reverse ≠ [] := by simp [hne]
  have hrev_hd : xs.reverse.head! ≠ 0 := by
    cases h : xs.reverse with
    | nil => exact absurd h hrev_ne
    | cons a b =>
      have hxs : xs = b.reverse ++ [a] := by
        have := congrArg List.reverse h; simpa using this
      have hl : xs.getLast hne = a := by simp [hxs]
      rw [hl] at hlast
      simpa [List.head!] using hlast
  rw [hdrop_rep k xs.reverse hrev_ne hrev_hd, List.reverse_reverse]

private theorem natToDecDigitsFixed_split_zeros (k n i : Nat)
    (hlt : n < 10 ^ k) (hi : i ≤ k) (hdvd : 10 ^ i ∣ n) :
    natToDecDigitsFixed k n = natToDecDigitsFixed (k - i) (n / 10 ^ i) ++ List.replicate i 0 := by
  induction i generalizing k n with
  | zero => simp
  | succ i ih =>
    have hk : 1 ≤ k := by omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h10dvd : 10 ∣ n := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 10 _) hdvd
    have hmod0 : n % 10 = 0 := Nat.mod_eq_zero_of_dvd h10dvd
    have hdvd' : 10 ^ i ∣ n / 10 := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ] at hq
      have : n = (10 ^ i * q) * 10 := by rw [hq]; ac_rfl
      rw [this, Nat.mul_div_cancel _ (by omega)]
    have hdiv_lt : n / 10 < 10 ^ k' := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [Nat.pow_succ] using hlt
    have hrec := ih k' (n / 10) hdiv_lt (by omega) hdvd'
    simp only [natToDecDigitsFixed, hmod0, Nat.add_sub_add_right]
    rw [hrec, List.append_assoc, ← List.replicate_succ', Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- `limbsToDecDigits` decomposes into its trimmed digits plus `trailingZerosLimb lastVal` trailing zeros. -/
theorem limbsToDecDigits_trim (l0 : BitVec 32) (rest : List (BitVec 32))
    (hlt : LimbsLtBase (l0 :: rest)) (hpos : 0 < l0.toNat)
    (hlast_nz : (l0 :: rest).getLastD 0#32 ≠ 0#32) :
    let D := limbsToDecDigits (l0 :: rest)
    let i := trailingZerosLimb ((l0 :: rest).getLastD 0#32).toNat
    i < D.length ∧
    D = trimTrailingZeros D ++ List.replicate i 0 ∧
    (trimTrailingZeros D).length = D.length - i := by
  intro D i
  have hlast_pos : 1 ≤ ((l0 :: rest).getLastD 0#32).toNat := by
    have hne : ((l0 :: rest).getLastD 0#32).toNat ≠ 0 := fun hz =>
      hlast_nz (BitVec.eq_of_toNat_eq (by simpa using hz))
    omega
  have hlast_lt : ((l0 :: rest).getLastD 0#32).toNat < BASE := by
    have hmem : (l0 :: rest).getLastD 0#32 ∈ l0 :: rest := by
      rw [list_getLastD_eq_getLast (l0 :: rest) (by simp)]
      exact List.getLast_mem _
    exact hlt _ hmem
  have htz := trailingZerosLimb_spec ((l0 :: rest).getLastD 0#32).toNat hlast_pos hlast_lt
  have hi_le8 : i ≤ 8 := htz.1
  have hdvd : 10 ^ i ∣ ((l0 :: rest).getLastD 0#32).toNat := htz.2.1
  have hndvd : (((l0 :: rest).getLastD 0#32).toNat / 10 ^ i) % 10 ≠ 0 := htz.2.2
  have hsplit : ∃ (pref : List Nat) (hne : pref ≠ []), pref.getLast hne ≠ 0 ∧
      D = pref ++ List.replicate i 0 := by
    cases hrest : rest with
    | nil =>
      have hlast_eq : (l0 :: []).getLastD 0#32 = l0 := rfl
      rw [hrest, hlast_eq] at hdvd hndvd hlast_pos hlast_lt
      have hfl := floorLog10Limb_bounds l0.toNat hpos hlast_lt
      have hi_le_fl : i ≤ floorLog10Limb l0.toNat := by
        by_cases h : i ≤ floorLog10Limb l0.toNat
        · exact h
        · have hge : 10 ^ (floorLog10Limb l0.toNat + 1) ≤ 10 ^ i :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hle : 10 ^ i ≤ l0.toNat := Nat.le_of_dvd hpos hdvd
          omega
      have hsp := natToDecDigitsFixed_split_zeros (floorLog10Limb l0.toNat + 1) l0.toNat i hfl.2.2
        (by omega) hdvd
      let pref := natToDecDigitsFixed (floorLog10Limb l0.toNat + 1 - i) (l0.toNat / 10 ^ i)
      have hpref_len : pref.length = floorLog10Limb l0.toNat + 1 - i := natToDecDigitsFixed_length _ _
      have hpref_ne : pref ≠ [] := by intro h; rw [h] at hpref_len; simp at hpref_len; omega
      have hpref_last : pref.getLast hpref_ne ≠ 0 := by
        have hk1 : floorLog10Limb l0.toNat + 1 - i = (floorLog10Limb l0.toNat - i) + 1 := by omega
        have hpeq : pref = natToDecDigitsFixed (floorLog10Limb l0.toNat - i) ((l0.toNat / 10 ^ i) / 10) ++
            [(l0.toNat / 10 ^ i) % 10] := by
          dsimp only [pref]; rw [hk1]; rfl
        have hgl : pref.getLast hpref_ne = (l0.toNat / 10 ^ i) % 10 := by
          simp [hpeq]
        rw [hgl]; exact hndvd
      refine ⟨pref, hpref_ne, hpref_last, ?_⟩
      simp only [D, hrest, limbsToDecDigits, List.flatMap_nil, List.append_nil]
      exact hsp
    | cons r1 rtail =>
      have hrne : (r1 :: rtail) ≠ [] := by simp
      obtain ⟨init, lastL, hinit⟩ := list_ne_nil_split_last (r1 :: rtail) hrne
      have hlast_eq : (l0 :: rest).getLastD 0#32 = lastL := by
        rw [hrest, list_getLastD_eq_getLast (l0 :: r1 :: rtail) (by simp)]
        have hcons : l0 :: r1 :: rtail = (l0 :: init) ++ [lastL] := by rw [hinit]; rfl
        have hgl : ∀ (xs : List (BitVec 32)), (xs ++ [lastL]).getLast (by simp) = lastL := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ t ih => simp [List.getLast_cons, ih]
        simpa [hcons] using hgl (l0 :: init)
      rw [hlast_eq] at hdvd hndvd hlast_pos hlast_lt
      have hsp := natToDecDigitsFixed_split_zeros 9 lastL.toNat i (by simpa [BASE] using hlast_lt)
        (by omega) hdvd
      let tailPref := natToDecDigitsFixed (9 - i) (lastL.toNat / 10 ^ i)
      let pref := natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat ++
        init.flatMap (fun l => natToDecDigitsFixed 9 l.toNat) ++ tailPref
      have htp_len : tailPref.length = 9 - i := natToDecDigitsFixed_length _ _
      have htp_ne : tailPref ≠ [] := by intro h; rw [h] at htp_len; simp at htp_len; omega
      have hpref_ne : pref ≠ [] := by
        intro h; exact htp_ne (List.append_eq_nil_iff.mp h).2
      have htp_last : tailPref.getLast htp_ne = (lastL.toNat / 10 ^ i) % 10 := by
        have hk1 : 9 - i = (8 - i) + 1 := by omega
        have hteq : tailPref = natToDecDigitsFixed (8 - i) ((lastL.toNat / 10 ^ i) / 10) ++
            [(lastL.toNat / 10 ^ i) % 10] := by dsimp only [tailPref]; rw [hk1]; rfl
        simp [hteq]
      have hpref_last : pref.getLast hpref_ne ≠ 0 := by
        have hgl : pref.getLast hpref_ne = tailPref.getLast htp_ne := by
          dsimp only [pref]; rw [List.getLast_append_of_ne_nil _ htp_ne]
        rw [hgl, htp_last]; exact hndvd
      refine ⟨pref, hpref_ne, hpref_last, ?_⟩
      simp only [D, hrest, hinit, limbsToDecDigits, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, hsp, pref, tailPref, List.append_assoc]
  rcases hsplit with ⟨pref, hpref_ne, hpref_last, hD⟩
  have htrim : trimTrailingZeros D = pref := by
    rw [hD]; exact trimTrailingZeros_append_zeros pref i hpref_ne hpref_last
  have hlen : D.length = pref.length + i := by rw [hD, List.length_append, List.length_replicate]
  have hp_pos : 0 < pref.length := list_length_pos_of_ne_nil hpref_ne
  exact ⟨by omega, by rw [htrim]; exact hD, by rw [htrim]; omega⟩

private def digByte (x : Nat) : BitVec 8 := BitVec.ofNat 8 (0x30 + x)

private theorem emitFrac_eq (rem : Nat) (ls : List (BitVec 32)) (hlt : LimbsLtBase ls) :
    fmtFpBodyF.emitFrac rem ls =
      ((ls.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).take rem).map digByte ++
        List.replicate (rem - 9 * ls.length) 0x30#8 := by
  induction ls generalizing rem with
  | nil => simp [fmtFpBodyF.emitFrac]
  | cons l ls ih =>
    have hl : l.toNat < BASE := hlt l (by simp)
    have hls : LimbsLtBase ls := fun x hx => hlt x (by simp [hx])
    unfold fmtFpBodyF.emitFrac
    by_cases hr0 : rem = 0
    · subst hr0; simp
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte,
        fmtU32Pad9Digits_eq l.toNat hl, List.flatMap_cons, List.length_cons]
      by_cases hle9 : rem ≤ 9
      · simp only [hle9, ↓reduceIte]
        have hlen9 : (natToDecDigitsFixed 9 l.toNat).length = 9 := natToDecDigitsFixed_length 9 l.toNat
        have hsub0 : rem - 9 * (ls.length + 1) = 0 := by omega
        rw [List.take_append_of_le_length (by omega), List.map_take, hsub0, List.replicate_zero, List.append_nil]
        rfl
      · simp only [hle9, ↓reduceIte, ih (rem - 9) hls]
        have hlen9 : (natToDecDigitsFixed 9 l.toNat).length = 9 := natToDecDigitsFixed_length 9 l.toNat
        have ht1 : (natToDecDigitsFixed 9 l.toNat).take rem = natToDecDigitsFixed 9 l.toNat :=
          List.take_of_length_le (by rw [hlen9]; omega)
        rw [List.take_append, ht1, hlen9, List.map_append, List.append_assoc]
        have hsub : rem - 9 - 9 * ls.length = rem - 9 * (ls.length + 1) := by omega
        rw [hsub]
        rfl

private theorem emitRest_eq (rem : Nat) (ls : List (BitVec 32)) (hlt : LimbsLtBase ls) :
    fmtFpBodyE.emitRest rem ls =
      ((ls.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).take rem).map digByte ++
        List.replicate (rem - 9 * ls.length) 0x30#8 := by
  induction ls generalizing rem with
  | nil => simp [fmtFpBodyE.emitRest]
  | cons l ls ih =>
    have hl : l.toNat < BASE := hlt l (by simp)
    have hls : LimbsLtBase ls := fun x hx => hlt x (by simp [hx])
    unfold fmtFpBodyE.emitRest
    by_cases hr0 : rem = 0
    · subst hr0; simp
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte,
        fmtU32Pad9Digits_eq l.toNat hl, List.flatMap_cons, List.length_cons]
      by_cases hle9 : rem ≤ 9
      · simp only [hle9, ↓reduceIte]
        have hlen9 : (natToDecDigitsFixed 9 l.toNat).length = 9 := natToDecDigitsFixed_length 9 l.toNat
        have hsub0 : rem - 9 * (ls.length + 1) = 0 := by omega
        rw [List.take_append_of_le_length (by omega), List.map_take, hsub0, List.replicate_zero, List.append_nil]
        rfl
      · simp only [hle9, ↓reduceIte, ih (rem - 9) hls]
        have hlen9 : (natToDecDigitsFixed 9 l.toNat).length = 9 := natToDecDigitsFixed_length 9 l.toNat
        have ht1 : (natToDecDigitsFixed 9 l.toNat).take rem = natToDecDigitsFixed 9 l.toNat :=
          List.take_of_length_le (by rw [hlen9]; omega)
        rw [List.take_append, ht1, hlen9, List.map_append, List.append_assoc]
        have hsub : rem - 9 - 9 * ls.length = rem - 9 * (ls.length + 1) := by omega
        rw [hsub]
        rfl

private theorem flatMap_range_pad9 (ls : List (BitVec 32)) (hlt : LimbsLtBase ls) :
    (List.range ls.length).flatMap (fun off => fmtU32Pad9Digits (ls.getD off 0#32).toNat) =
      (ls.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).map digByte := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have hl : l.toNat < BASE := hlt l (by simp)
    have hls : LimbsLtBase ls := fun x hx => hlt x (by simp [hx])
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ,
      fmtU32Pad9Digits_eq l.toNat hl, List.flatMap_cons, List.map_append]
    rw [ih hls]
    rfl

private theorem flatMap_range_zero_pad9 (n : Nat) :
    (List.range n).flatMap (fun _ => fmtU32Pad9Digits 0) = List.replicate (9 * n) 0x30#8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    have h0 : fmtU32Pad9Digits 0 = List.replicate 9 0x30#8 := by decide
    rw [h0, ← list_replicate_add]
    exact congrArg (fun k => List.replicate k 0x30#8) (by omega)

private theorem natToDecDigitsFixed_pad_zero_left (k n : Nat) (hlt : n < 10 ^ k) (h9 : k ≤ 9) :
    natToDecDigitsFixed 9 n = List.replicate (9 - k) 0 ++ natToDecDigitsFixed k n := by
  have hlt10 : ∀ d ∈ natToDecDigitsFixed k n, d < 10 := natToDecDigitsFixed_lt10 k n
  have hval : decDigitsVal (List.replicate (9 - k) 0 ++ natToDecDigitsFixed k n) = n := by
    rw [decDigitsVal_append, decDigitsVal_natToDecDigitsFixed k n hlt]
    have hrep0 : ∀ m, decDigitsVal (List.replicate m 0) = 0 := by
      intro m; induction m with | zero => rfl | succ m ihm =>
        rw [List.replicate_succ, decDigitsVal_cons, ihm]; simp
    rw [hrep0, Nat.zero_mul, Nat.zero_add]
  have hlen : (List.replicate (9 - k) 0 ++ natToDecDigitsFixed k n).length = 9 := by
    simp [natToDecDigitsFixed_length]; omega
  have hlt_all : ∀ d ∈ List.replicate (9 - k) 0 ++ natToDecDigitsFixed k n, d < 10 := by
    intro d hd; simp only [List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | hd
    · omega
    · exact hlt10 d hd
  have hu := natToDecDigitsFixed_unique (List.replicate (9 - k) 0 ++ natToDecDigitsFixed k n) hlt_all
  rw [hlen, hval] at hu
  exact hu

/-- Master `%g` body equivalence: for any normalized base-$10^9$ limb list `(rIdx, aIdx, limbs)`
    whose trimmed decimal digits `d` have length `≤ p0`, musl's `fmtFpAdjustG` + `fmtFpBodyF`/`fmtFpBodyE`
    produces the exact same byte sequence as `formatG`. -/
theorem fmtFp_g_body_eq_formatG (sign : Bool) (rIdx aIdx p0 : Nat)
    (l0 : BitVec 32) (rest : List (BitVec 32))
    (hp0 : 1 ≤ p0)
    (hlt : LimbsLtBase (l0 :: rest))
    (hpos : 0 < l0.toNat)
    (hlast_nz : (l0 :: rest).getLastD 0#32 ≠ 0#32)
    (hd_le : (trimTrailingZeros (limbsToDecDigits (l0 :: rest))).length ≤ p0) :
    let limbs := l0 :: rest
    let e := fmtFpCalcE aIdx rIdx limbs
    let (t', p') := fmtFpAdjustG rIdx aIdx p0 0#32 0x67#32 limbs e
    let body :=
      if (t' ||| 0x20#32) == 0x66#32 then fmtFpBodyF rIdx aIdx p' 0#32 limbs
      else fmtFpBodyE p' 0#32 t' e limbs
    let pref := if sign then [0x2d#8] else []
    pref ++ body = formatG sign (limbsToDecDigits limbs) e p0 := by
  intro limbs e
  let D := limbsToDecDigits limbs
  let d := trimTrailingZeros D
  let i := trailingZerosLimb (limbs.getLastD 0#32).toNat
  have htrim := limbsToDecDigits_trim l0 rest hlt hpos hlast_nz
  have hi_lt : i < D.length := htrim.1
  have hD_eq : D = d ++ List.replicate i 0 := htrim.2.1
  have hd_len : d.length = D.length - i := htrim.2.2
  have hd_le' : d.length ≤ p0 := hd_le
  have hd_pos : 1 ≤ d.length := by omega
  have hD_len : D.length = floorLog10Limb l0.toNat + 1 + 9 * rest.length :=
    limbsToDecDigits_length l0 rest
  have hK_eq : 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) + e =
      Int.ofNat (D.length - 1) := by
    have h1 := fmtFpCalcE_add_K rIdx aIdx l0 rest
    dsimp only [limbs, e] at h1 ⊢
    rw [h1, hD_len]; simp only [Int.ofNat_eq_natCast]; omega
  have hlast_pos : 1 ≤ (limbs.getLastD 0#32).toNat := by
    have hne : (limbs.getLastD 0#32).toNat ≠ 0 := fun hz =>
      hlast_nz (BitVec.eq_of_toNat_eq (by simpa using hz))
    omega
  have hl0_lt : l0.toNat < BASE := hlt l0 (by simp)
  have hrest_lt : LimbsLtBase rest := fun x hx => hlt x (by simp [hx])
  have hfl := floorLog10Limb_bounds l0.toNat hpos hl0_lt
  have hfl_le : floorLog10Limb l0.toNat ≤ 8 := hfl.1
  have hSign_cancel : ∀ (b1 b2 : List (BitVec 8)), b1 = b2 →
      (if sign then [0x2d#8] else []) ++ b1 = (if sign then [0x2d#8] else []) ++ b2 := by
    intro b1 b2 h; rw [h]
  unfold formatG
  dsimp only
  apply hSign_cancel
  -- Analyze `fmtFpAdjustG`
  have hp1_eq : (if p0 == 0 then 1 else p0) = p0 := by
    simp [beq_false_of_ne (by omega : p0 ≠ 0)]
  have hi_cond : limbs.length > 0 ∧ (limbs.getLastD 0#32).toNat ≠ 0 := by
    exact ⟨by simp [limbs], by omega⟩
  by_cases hFixed : Int.ofNat p0 > e ∧ e ≥ -4
  · -- Fixed `%f` branch: `-4 ≤ e < p0`
    have hnotSci : (e < -4 || e ≥ Int.ofNat p0) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hFixed_b : (decide (Int.ofNat p0 > e) && decide (e ≥ -4)) = true := by
      rw [decide_eq_true hFixed.1, decide_eq_true hFixed.2]; rfl
    have ht1 : (0x67#32 - 1#32 : BitVec 32) = 0x66#32 := by decide
    have hk0_eq : 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) + 0 - Int.ofNat i =
        Int.ofNat d.length - 1 - e := by
      simp only [Int.add_zero]
      have h1 : 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) = Int.ofNat (D.length - 1) - e := by omega
      rw [h1, hd_len]; simp only [Int.ofNat_eq_natCast]; omega
    have hp'_eq : fmtFpAdjustG rIdx aIdx p0 0#32 0x67#32 limbs e =
        (0x66#32, (if Int.ofNat d.length - 1 - e ≥ 0 then (Int.ofNat d.length - 1 - e).toNat else 0)) := by
      unfold fmtFpAdjustG
      simp only [show ((0x67#32 ||| 0x20#32) != 0x67#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hp1_eq, hFixed_b, ht1,
        show ((0#32 &&& flAltForm) != 0#32) = false by decide,
        show ((0x66#32 ||| 0x20#32) == 0x66#32) = true by decide,
        decide_eq_true hi_cond.1, decide_eq_true hi_cond.2, Bool.and_self]
      change (0x66#32, min (Int.ofNat p0 - 1 - e).toNat
        (if 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) + 0 - Int.ofNat i ≥ 0
         then (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) + 0 - Int.ofNat i).toNat else 0)) = _
      rw [hk0_eq]
      congr 1
      split
      · exact Nat.min_eq_right (by simp only [Int.ofNat_eq_natCast]; omega)
      · exact Nat.min_eq_right (Nat.zero_le _)
    rw [hp'_eq]
    dsimp only
    simp only [show ((0x66#32 ||| 0x20#32) == 0x66#32) = true by decide, ↓reduceIte, hnotSci,
      Bool.false_eq_true]
    by_cases he_neg : e < 0
    · -- Subbranch `-4 ≤ e < 0`: `aIdx > rIdx`
      simp only [he_neg, ↓reduceIte]
      have ha_gt_r : rIdx < aIdx := by
        dsimp only [e, limbs, fmtFpCalcE] at he_neg; simp only [Int.ofNat_eq_natCast] at he_neg; omega
      have hge0 : Int.ofNat d.length - 1 - e ≥ 0 := by simp only [Int.ofNat_eq_natCast]; omega
      simp only [hge0, ↓reduceIte]
      have hne_p' : ((Int.ofNat d.length - 1 - e).toNat == 0) = false := by
        rw [beq_eq_false_iff_ne]; simp only [Int.ofNat_eq_natCast]; omega
      unfold fmtFpBodyF
      simp only [Nat.min_eq_right (Nat.le_of_lt ha_gt_r), Nat.add_sub_cancel_left,
        hne_p', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hint0 : (List.range 1).flatMap (fun off =>
          let idx := rIdx + off
          let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
          if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v) = [0x30#8] := by
        have hnotge : ¬ (rIdx ≥ aIdx) := by omega
        simp [hnotge, fmtU32MinDigits]
      rw [hint0]
      have hfrac_lt : rIdx + 1 < aIdx + limbs.length := by simp [limbs]; omega
      simp only [hfrac_lt, ↓reduceIte]
      -- Split fracLimbs into (aIdx - (rIdx + 1)) zeros followed by limbs
      let zPad := aIdx - (rIdx + 1)
      have hfrac_eq : (List.range (aIdx + limbs.length - (rIdx + 1))).map (fun off =>
          if rIdx + 1 + off ≥ aIdx then limbs.getD (rIdx + 1 + off - aIdx) 0#32 else 0#32) =
          List.replicate zPad 0#32 ++ limbs := by
        have hlen_eq : aIdx + limbs.length - (rIdx + 1) = zPad + limbs.length := by omega
        rw [hlen_eq, List.range_add, List.map_append]
        congr 1
        · apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
            have : ¬ (rIdx + 1 + j ≥ aIdx) := by simp at hj1; omega
            simp [this]
        · rw [List.map_map]
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_range, Function.comp_def]
            have hge : rIdx + 1 + (zPad + j) ≥ aIdx := by omega
            have hidx : rIdx + 1 + (zPad + j) - aIdx = j := by omega
            simp only [hge, ↓reduceIte, hidx]
            exact list_getD_eq_getElem limbs j 0#32 hj2
      rw [hfrac_eq]
      have hfl_lt : LimbsLtBase (List.replicate zPad 0#32 ++ limbs) := by
        intro x hx; simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | hx
        · simp [BASE]
        · exact hlt x hx
      rw [emitFrac_eq _ _ hfl_lt]
      have hp'_le : (Int.ofNat d.length - 1 - e).toNat ≤ 9 * (List.replicate zPad 0#32 ++ limbs).length := by
        simp only [List.length_append, List.length_replicate, limbs, List.length_cons]
        dsimp only [zPad, e, limbs, fmtFpCalcE]
        simp only [Int.ofNat_eq_natCast] at hd_len ⊢; omega
      have hrep0_nil : (Int.ofNat d.length - 1 - e).toNat - 9 * (List.replicate zPad 0#32 ++ limbs).length = 0 := by omega
      rw [hrep0_nil, List.replicate_zero, List.append_nil]
      -- Expand flatMap of (replicate zPad 0#32 ++ l0 :: rest)
      have hfm : (List.replicate zPad 0#32 ++ limbs).flatMap (fun l => natToDecDigitsFixed 9 l.toNat) =
          List.replicate (-e - 1).toNat 0 ++ D := by
        rw [List.flatMap_append]
        have hfm0 : (List.replicate zPad 0#32).flatMap (fun l => natToDecDigitsFixed 9 l.toNat) =
            List.replicate (9 * zPad) 0 := by
          clear hfrac_eq hfl_lt hp'_le hrep0_nil
          induction zPad with
          | zero => simp
          | succ m ihm =>
            rw [List.replicate_succ, List.flatMap_cons, ihm]
            have h0 : natToDecDigitsFixed 9 (0#32).toNat = List.replicate 9 0 := by decide
            rw [h0, ← list_replicate_add]; congr 1; omega
        rw [hfm0]
        simp only [limbs, List.flatMap_cons, D, limbsToDecDigits]
        rw [natToDecDigitsFixed_pad_zero_left (floorLog10Limb l0.toNat + 1) l0.toNat hfl.2.2 (by omega)]
        have hrep_eq : 9 * zPad + (9 - (floorLog10Limb l0.toNat + 1)) = (-e - 1).toNat := by
          dsimp only [zPad, e, limbs, fmtFpCalcE]
          simp only [Int.ofNat_eq_natCast]; omega
        rw [← List.append_assoc, ← List.append_assoc, ← list_replicate_add, hrep_eq, List.append_assoc]
      rw [hfm, hD_eq, ← List.append_assoc]
      have htake_eq : (List.replicate (-e - 1).toNat 0 ++ d ++ List.replicate i 0).take
          (Int.ofNat d.length - 1 - e).toNat = List.replicate (-e - 1).toNat 0 ++ d := by
        have hlen_l : (List.replicate (-e - 1).toNat 0 ++ d).length = (Int.ofNat d.length - 1 - e).toNat := by
          simp only [List.length_append, List.length_replicate, Int.ofNat_eq_natCast]; omega
        rw [← hlen_l, List.take_left]
      rw [htake_eq, List.map_append]
      have hrep_map : (List.replicate (-e - 1).toNat 0).map digByte = List.replicate (-e - 1).toNat 0x30#8 := by
        rw [List.map_replicate]; rfl
      rw [hrep_map]
      have h0dot : bytesOfAscii "0." = [0x30#8, 0x2e#8] := by decide
      rw [h0dot]
      change [0x30#8] ++ [0x2e#8] ++ (List.replicate (-e - 1).toNat 0x30#8 ++ d.map digByte) =
        [0x30#8, 0x2e#8] ++ List.replicate (-e - 1).toNat 0x30#8 ++ d.map digByte
      simp only [List.append_assoc]; rfl
    · -- Subbranch `0 ≤ e < p0`: `aIdx ≤ rIdx`
      simp only [he_neg, ↓reduceIte]
      have ha_le_r : aIdx ≤ rIdx := by
        dsimp only [e, limbs, fmtFpCalcE] at he_neg; simp only [Int.ofNat_eq_natCast] at he_neg; omega
      let intCount := rIdx + 1 - aIdx
      let intDigits := (e + 1).toNat
      have hintDigits_eq : intDigits = floorLog10Limb l0.toNat + 1 + 9 * (rIdx - aIdx) := by
        dsimp only [intDigits, e, limbs, fmtFpCalcE]; simp only [Int.ofNat_eq_natCast]; omega
      have hmin_ar : min aIdx rIdx = aIdx := Nat.min_eq_left ha_le_r
      -- Compute `intBytes` in both cases `limbs.length ≤ intCount` and `intCount < limbs.length`
      have hintBytes_eq : (List.range intCount).flatMap (fun off =>
            let idx := aIdx + off
            let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
            if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v) =
          (D.take intDigits).map digByte ++ List.replicate (intDigits - D.length) 0x30#8 := by
        have hintCount_pos : 1 ≤ intCount := by omega
        obtain ⟨ic', hic'⟩ : ∃ ic', intCount = ic' + 1 := ⟨intCount - 1, by omega⟩
        rw [hic', List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        have h0_part : (let idx := aIdx + 0
            let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
            if (0 == 0) = true then fmtU32MinDigits v else fmtU32Pad9Digits v) =
            (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).map digByte := by
          simp only [Nat.add_zero, Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self,
            limbs, List.length_cons, show aIdx < aIdx + (rest.length + 1) by omega, ↓reduceIte,
            List.getD_cons_zero, beq_self_eq_true]
          exact fmtU32MinDigits_eq l0.toNat hpos hl0_lt
        dsimp only
        rw [show (if (0 == 0) = true then
              fmtU32MinDigits (if aIdx + 0 ≥ aIdx && aIdx + 0 < aIdx + limbs.length then (limbs.getD (aIdx + 0 - aIdx) 0#32).toNat else 0)
            else fmtU32Pad9Digits _) = (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).map digByte from h0_part]
        have hrest_part : (List.range ic').flatMap (fun x =>
            let off := x + 1
            let idx := aIdx + off
            let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
            if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v) =
            ((rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).take (9 * ic')).map digByte ++
              List.replicate (9 * ic' - 9 * rest.length) 0x30#8 := by
          have hstep : ∀ x,
              (let off := x + 1
               let idx := aIdx + off
               let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
               if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v) =
              fmtU32Pad9Digits (if x < rest.length then (rest.getD x 0#32).toNat else 0) := by
            intro x
            have hge : aIdx + (x + 1) ≥ aIdx := by omega
            have hsub : aIdx + (x + 1) - aIdx = x + 1 := by omega
            have hlt_iff : (aIdx + (x + 1) < aIdx + limbs.length) ↔ (x < rest.length) := by
              simp [limbs]
            simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, hge, decide_true, Bool.true_and,
              hsub, limbs, List.getD_cons_succ]
            by_cases hx : x < rest.length
            · simp [hx]
            · simp [hx]
          simp only [hstep]
          by_cases hic_le : ic' ≤ rest.length
          · have htake_eq : (List.range ic').flatMap (fun x =>
                fmtU32Pad9Digits (if x < rest.length then (rest.getD x 0#32).toNat else 0)) =
                (List.range (rest.take ic').length).flatMap (fun x =>
                  fmtU32Pad9Digits ((rest.take ic').getD x 0#32).toNat) := by
              have hlen_t : (rest.take ic').length = ic' := by simp [List.length_take, Nat.min_eq_left hic_le]
              rw [hlen_t]
              apply list_flatMap_congr
              intro x hx
              have hx_lt : x < ic' := List.mem_range.mp hx
              have hx_r : x < rest.length := by omega
              simp only [hx_r, ↓reduceIte, list_getD_eq_getElem _ _ _ hx_r,
                list_getD_eq_getElem _ _ _ (by rw [hlen_t]; exact hx_lt), List.getElem_take]
            rw [htake_eq, flatMap_range_pad9 (rest.take ic') (fun x hx => hrest_lt x (List.mem_of_mem_take hx))]
            have hsub0 : 9 * ic' - 9 * rest.length = 0 := by omega
            rw [hsub0, List.replicate_zero, List.append_nil]
            congr 1
            have hsp : rest = rest.take ic' ++ rest.drop ic' := (List.take_append_drop ic' rest).symm
            have hlen_fm : ((rest.take ic').flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).length = 9 * ic' := by
              rw [flatMap_pad9_length, List.length_take, Nat.min_eq_left hic_le]
            have htake_fm : (rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).take (9 * ic') =
                (rest.take ic').flatMap (fun l => natToDecDigitsFixed 9 l.toNat) := by
              have h1 : rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat) =
                  (rest.take ic').flatMap (fun l => natToDecDigitsFixed 9 l.toNat) ++
                  (rest.drop ic').flatMap (fun l => natToDecDigitsFixed 9 l.toNat) := by
                rw [← List.flatMap_append, List.take_append_drop]
              rw [h1, ← hlen_fm, List.take_left]
            exact htake_fm.symm
          · have hsp_r : ic' = rest.length + (ic' - rest.length) := by omega
            rw [hsp_r, List.range_add, List.flatMap_append, List.flatMap_map]
            have hp1 : (List.range rest.length).flatMap (fun x =>
                fmtU32Pad9Digits (if x < rest.length then (rest.getD x 0#32).toNat else 0)) =
                (rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).map digByte := by
              rw [← flatMap_range_pad9 rest hrest_lt]
              apply list_flatMap_congr; intro x hx
              simp [List.mem_range.mp hx]
            have hp2 : (List.range (ic' - rest.length)).flatMap (fun x =>
                fmtU32Pad9Digits (if rest.length + x < rest.length then (rest.getD (rest.length + x) 0#32).toNat else 0)) =
                List.replicate (9 * (ic' - rest.length)) 0x30#8 := by
              rw [← flatMap_range_zero_pad9 (ic' - rest.length)]
              apply list_flatMap_congr; intro x _
              simp [show ¬ (rest.length + x < rest.length) by omega]
            rw [hp1, hp2]
            have htake_all : (rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).take (9 * (rest.length + (ic' - rest.length))) =
                rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat) := by
              rw [List.take_of_length_le]; rw [flatMap_pad9_length]; omega
            rw [htake_all]
            congr 2; omega
        rw [hrest_part]
        -- Combine head digits + rest digits
        have hic'_eq : ic' = rIdx - aIdx := by omega
        have hfl_len : (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).length =
            floorLog10Limb l0.toNat + 1 := natToDecDigitsFixed_length _ _
        have ht1 : (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).take intDigits =
            natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat :=
          List.take_of_length_le (by rw [hfl_len, hintDigits_eq]; omega)
        simp only [D, limbs, limbsToDecDigits]
        rw [List.take_append, ht1,
            hfl_len, show intDigits - (floorLog10Limb l0.toNat + 1) = 9 * ic' by omega,
            List.map_append, List.append_assoc]
        congr 2
        rw [List.length_append, hfl_len, flatMap_pad9_length, hintDigits_eq, hic'_eq]
        congr 1; omega
      change _ = if d.length ≤ intDigits then
          d.map digByte ++ List.replicate (intDigits - d.length) 0x30#8
        else (d.take intDigits).map digByte ++ [0x2e#8] ++ (d.drop intDigits).map digByte
      by_cases hd_le_int : d.length ≤ intDigits
      · -- No decimal point: `k0 ≤ 0`, `p' = 0`
        simp only [hd_le_int, ↓reduceIte]
        have hp'_zero : (if Int.ofNat d.length - 1 - e ≥ 0 then (Int.ofNat d.length - 1 - e).toNat else 0) = 0 := by
          by_cases h : Int.ofNat d.length - 1 - e ≥ 0
          · simp only [h, ↓reduceIte]; dsimp only [intDigits] at hd_le_int
            simp only [Int.ofNat_eq_natCast] at hd_le_int h ⊢; omega
          · simp only [h, ↓reduceIte]
        rw [hp'_zero]
        unfold fmtFpBodyF
        simp only [hmin_ar, beq_self_eq_true, show ((0#32 &&& flAltForm) == 0#32) = true by decide,
          Bool.and_self, ↓reduceIte]
        change (List.range intCount).flatMap _ = _
        rw [hintBytes_eq, hD_eq, List.take_append]
        have hlen_d : d.length ≤ intDigits := hd_le_int
        rw [List.take_of_length_le hlen_d, List.take_replicate, List.map_append, List.append_assoc]
        have hrep_m : (List.replicate (min (intDigits - d.length) i) 0).map digByte =
            List.replicate (min (intDigits - d.length) i) 0x30#8 := by
          rw [List.map_replicate]; rfl
        rw [hrep_m, ← list_replicate_add]
        apply congrArg (d.map digByte ++ ·)
        apply congrArg (fun k => List.replicate k 0x30#8)
        simp only [List.length_append, List.length_replicate]; omega
      · -- Decimal point present: `d.length > intDigits`, `k0 = d.length - intDigits > 0`
        simp only [hd_le_int, ↓reduceIte]
        have hk_ge : Int.ofNat d.length - 1 - e ≥ 0 := by
          dsimp only [intDigits] at hd_le_int; simp only [Int.ofNat_eq_natCast] at hd_le_int ⊢; omega
        have hp'_val : (Int.ofNat d.length - 1 - e).toNat = d.length - intDigits := by
          dsimp only [intDigits]; simp only [Int.ofNat_eq_natCast]; omega
        simp only [hk_ge, ↓reduceIte, hp'_val]
        have hne_p' : (d.length - intDigits == 0) = false := beq_false_of_ne (by omega)
        unfold fmtFpBodyF
        simp only [hmin_ar, hne_p', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        change ((List.range intCount).flatMap _) ++ [0x2e#8] ++ _ = _
        rw [hintBytes_eq]
        have hD_gt_int : intDigits < D.length := by omega
        have hsub_zero : intDigits - D.length = 0 := by omega
        rw [hsub_zero, List.replicate_zero, List.append_nil]
        have htake_d : D.take intDigits = d.take intDigits := by
          rw [hD_eq, List.take_append_of_le_length (by omega)]
        rw [htake_d]
        have hfrac_lt : rIdx + 1 < aIdx + limbs.length := by
          simp only [limbs, List.length_cons]
          have : intDigits < floorLog10Limb l0.toNat + 1 + 9 * rest.length := by omega
          omega
        simp only [hfrac_lt, ↓reduceIte]
        have hfracLimbs_eq : (List.range (aIdx + limbs.length - (rIdx + 1))).map (fun off =>
            if rIdx + 1 + off ≥ aIdx then limbs.getD (rIdx + 1 + off - aIdx) 0#32 else 0#32) =
            rest.drop (rIdx - aIdx) := by
          apply List.ext_getElem
          · simp [limbs]; omega
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
            have hge : rIdx + 1 + j ≥ aIdx := by omega
            have hidx : rIdx + 1 + j - aIdx = (rIdx - aIdx + j) + 1 := by omega
            have hlt_r : rIdx - aIdx + j < rest.length := by simp [List.length_drop] at hj2; omega
            simp only [hge, ↓reduceIte, hidx, limbs, List.getD_cons_succ]
            exact list_getD_eq_getElem rest (rIdx - aIdx + j) 0#32 hlt_r
        rw [hfracLimbs_eq]
        have hdrop_lt : LimbsLtBase (rest.drop (rIdx - aIdx)) :=
          fun x hx => hrest_lt x (List.mem_of_mem_drop hx)
        rw [emitFrac_eq _ _ hdrop_lt]
        have hfm_drop : (rest.drop (rIdx - aIdx)).flatMap (fun l => natToDecDigitsFixed 9 l.toNat) =
            D.drop intDigits := by
          have hlen_p : (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat ++
              (rest.take (rIdx - aIdx)).flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).length = intDigits := by
            rw [List.length_append, natToDecDigitsFixed_length, flatMap_pad9_length,
                List.length_take, Nat.min_eq_left (by simp [limbs] at hfrac_lt; omega), hintDigits_eq]
          have hD_sp : D = (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat ++
              (rest.take (rIdx - aIdx)).flatMap (fun l => natToDecDigitsFixed 9 l.toNat)) ++
              (rest.drop (rIdx - aIdx)).flatMap (fun l => natToDecDigitsFixed 9 l.toNat) := by
            simp only [D, limbs, limbsToDecDigits, List.append_assoc, ← List.flatMap_append, List.take_append_drop]
          rw [hD_sp, ← hlen_p, List.drop_left]
        rw [hfm_drop]
        have hlen_drop : 9 * (rest.drop (rIdx - aIdx)).length = D.length - intDigits := by
          rw [← flatMap_pad9_length, hfm_drop, List.length_drop]
        have hsub0 : d.length - intDigits - 9 * (rest.drop (rIdx - aIdx)).length = 0 := by omega
        rw [hsub0, List.replicate_zero, List.append_nil]
        have hdrop_take : (D.drop intDigits).take (d.length - intDigits) = d.drop intDigits := by
          rw [hD_eq, List.drop_append_of_le_length (by omega)]
          have hlen_dd : (d.drop intDigits).length = d.length - intDigits := List.length_drop
          rw [← hlen_dd, List.take_left]
        rw [hdrop_take]
  · -- Scientific `%e` branch: `e < -4 ∨ e ≥ p0`
    have hSci : (e < -4 || e ≥ Int.ofNat p0) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hFixed_b : (decide (Int.ofNat p0 > e) && decide (e ≥ -4)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have ht1 : (0x67#32 - 2#32 : BitVec 32) = 0x65#32 := by decide
    have hk0_eq : 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) + e - Int.ofNat i =
        Int.ofNat (d.length - 1) := by
      rw [hK_eq, hd_len]; simp only [Int.ofNat_eq_natCast]; omega
    have hp'_eq : fmtFpAdjustG rIdx aIdx p0 0#32 0x67#32 limbs e = (0x65#32, d.length - 1) := by
      unfold fmtFpAdjustG
      simp only [show ((0x67#32 ||| 0x20#32) != 0x67#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hp1_eq, hFixed_b, ht1,
        show ((0#32 &&& flAltForm) != 0#32) = false by decide,
        show ((0x65#32 ||| 0x20#32) == 0x66#32) = false by decide,
        decide_eq_true hi_cond.1, decide_eq_true hi_cond.2, Bool.and_self]
      change (0x65#32, min (p0 - 1)
        (if 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) + e - Int.ofNat i ≥ 0
         then (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) + e - Int.ofNat i).toNat else 0)) = _
      rw [hk0_eq]
      simp only [show Int.ofNat (d.length - 1) ≥ 0 by simp only [Int.ofNat_eq_natCast]; omega,
        ↓reduceIte, show (Int.ofNat (d.length - 1)).toNat = d.length - 1 from rfl]
      congr 1; exact Nat.min_eq_right (by omega)
    rw [hp'_eq]
    dsimp only
    simp only [show ((0x65#32 ||| 0x20#32) == 0x66#32) = false by decide, Bool.false_eq_true,
      ↓reduceIte, hSci]
    -- Match `fmtFpBodyE` with `formatG` scientific branch
    unfold fmtFpBodyE
    simp only [limbs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.drop_succ_cons, List.drop_zero, fmtU32MinDigits_eq l0.toNat hpos hl0_lt]
    -- Exponent suffix matches identically
    have hexp_eq : fmtFpExpStr 0x65#32 e =
        [0x65#8, (if e ≥ 0 then 0x2b#8 else 0x2d#8)] ++
          natToBaseBytes (if e ≥ 0 then e.toNat else (-e).toNat) 10 2 := by
      unfold fmtFpExpStr
      have htrunc : (0x65#32).truncate 8 = 0x65#8 := by decide
      rw [htrunc]
      by_cases he : e < 0
      · have hnotge : ¬ (e ≥ 0) := by omega
        simp [he, hnotge]
      · have hge : e ≥ 0 := by omega
        simp [he, hge]
    rw [hexp_eq]
    have hD_cons : ∃ d0 dRest, d = d0 :: dRest := by
      cases hd : d with
      | nil => rw [hd] at hd_pos; simp at hd_pos
      | cons a b => exact ⟨a, b, rfl⟩
    rcases hD_cons with ⟨d0, dRest, hd_cons⟩
    have hfirst_eq : (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).map digByte =
        (D.take (floorLog10Limb l0.toNat + 1)).map digByte := by
      simp only [D, limbs, limbsToDecDigits]
      have hlen1 := natToDecDigitsFixed_length (floorLog10Limb l0.toNat + 1) l0.toNat
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hD0_eq : D.headD 0 = d0 := by
      rw [hD_eq, hd_cons]; rfl
    have hleadDig : ((natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).map digByte).headD 0x30#8 =
        digByte d0 := by
      have hlen1 := natToDecDigitsFixed_length (floorLog10Limb l0.toNat + 1) l0.toNat
      have hne1 : natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat ≠ [] := by
        intro h; rw [h] at hlen1; simp at hlen1
      cases h1 : natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat with
      | nil => exact absurd h1 hne1
      | cons a b =>
        have hDa : D.headD 0 = a := by simp [D, limbs, limbsToDecDigits, h1]
        rw [hDa] at hD0_eq; subst hD0_eq; rfl
    have hleadRest : ((natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).map digByte).drop 1 =
        ((natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).drop 1).map digByte := by
      rw [List.map_drop]
    have hfun_eq : (fun d => BitVec.ofNat 8 (0x30 + d)) = digByte := rfl
    rw [hfun_eq]
    rw [hleadDig, hleadRest]
    have hd_cons' : trimTrailingZeros (limbsToDecDigits (l0 :: rest)) = d0 :: dRest := hd_cons
    rw [hd_cons']
    cases dRest with
    | nil =>
      -- Single significant digit: `d = [d0]`, `d.length - 1 = 0`
      simp only [hd_cons, List.length_singleton, Nat.sub_self, beq_self_eq_true,
        show ((0#32 &&& flAltForm) == 0#32) = true by decide, Bool.and_self, ↓reduceIte,
        List.append_nil]
      by_cases he : e ≥ 0 <;> simp [he, digByte]
    | cons d1 dRest' =>
      -- Multiple significant digits: `d = d0 :: d1 :: dRest'`
      have hp_pos : (d.length - 1 == 0) = false := by
        rw [hd_cons]; simp
      rw [hp_pos]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hd_cons]
      have htail_eq :
          (let leadRest := ((natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).drop 1).map digByte
           if (d0 :: d1 :: dRest').length - 1 ≤ leadRest.length then
             leadRest.take ((d0 :: d1 :: dRest').length - 1)
           else
             leadRest ++ fmtFpBodyE.emitRest ((d0 :: d1 :: dRest').length - 1 - leadRest.length) rest) =
          (d1 :: dRest').map digByte := by
        dsimp only
        rw [List.length_map, List.length_drop, natToDecDigitsFixed_length,
            show (d0 :: d1 :: dRest').length - 1 = (d1 :: dRest').length by simp]
        have hD_drop1 : D.drop 1 = (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).drop 1 ++
            rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat) := by
          simp only [D, limbs, limbsToDecDigits]
          rw [List.drop_append_of_le_length (by rw [natToDecDigitsFixed_length]; omega)]
        have hD_drop1_eq : (D.drop 1).take (d1 :: dRest').length = d1 :: dRest' := by
          rw [hD_eq, hd_cons, List.cons_append, List.drop_succ_cons, List.drop_zero,
              List.take_left]
        by_cases hle : (d1 :: dRest').length ≤ floorLog10Limb l0.toNat + 1 - 1
        · simp only [hle, ↓reduceIte, ← List.map_take]
          congr 1
          calc ((natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).drop 1).take (d1 :: dRest').length
              = (D.drop 1).take (d1 :: dRest').length := by
                rw [hD_drop1, List.take_append_of_le_length (by rw [List.length_drop, natToDecDigitsFixed_length]; omega)]
            _ = d1 :: dRest' := hD_drop1_eq
        · simp only [hle, ↓reduceIte, emitRest_eq _ rest hrest_lt]
          have hsub0 : (d1 :: dRest').length - (floorLog10Limb l0.toNat + 1 - 1) - 9 * rest.length = 0 := by
            have hd1_len : (d1 :: dRest').length + 1 = d.length := by rw [hd_cons]; simp
            omega
          rw [hsub0, List.replicate_zero, List.append_nil, ← List.map_append]
          congr 1
          have hlen_d1 : ((natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).drop 1).length =
              floorLog10Limb l0.toNat + 1 - 1 := by rw [List.length_drop, natToDecDigitsFixed_length]
          have ht1 : ((natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).drop 1).take (d1 :: dRest').length =
              (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).drop 1 :=
            List.take_of_length_le (by rw [hlen_d1]; omega)
          calc (natToDecDigitsFixed (floorLog10Limb l0.toNat + 1) l0.toNat).drop 1 ++
                (rest.flatMap (fun l => natToDecDigitsFixed 9 l.toNat)).take
                  ((d1 :: dRest').length - (floorLog10Limb l0.toNat + 1 - 1))
              = (D.drop 1).take (d1 :: dRest').length := by
                rw [hD_drop1, List.take_append, ht1, hlen_d1]
            _ = d1 :: dRest' := hD_drop1_eq
      rw [htail_eq]
      by_cases he : e ≥ 0 <;> simp [he, digByte, List.append_assoc]

end

end VerifiedLibraries.Musl.Pure.FmtFp
