/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat

/-!
# Base-`10^9` Big-Integer Arithmetic for musl `fmt_fp` and `decfloat`

Shared pure Lean 4 library of base-`10^9` limb representations and exact value invariants for
musl's `fmt_fp` (binary-to-decimal) and `decfloat` (decimal-to-binary) algorithms:

1. `limbVal ls`: exact big-endian base-`10^9` integer value of a `List (BitVec 32)`.
2. `stripTrailingZeroLimbs`: exact value preservation and nonzero last-limb invariant.
3. `shlInner` / `shlLoop`: exact multiplication by `2^e2`.
4. `carryProp`: exact `+1` carry propagation at index `idx`.
5. `floorLog10Limb`, `trailingZerosLimb`, `fmtU32MinDigits`, `fmtU32Pad9Digits`: decimal digit
   extraction lemmas linking base-`10^9` limbs to `natToBaseBytes`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-! ## 1. Base-`10^9` Limb Value & Basic Properties -/

/-- Radix `10^9` used by musl `fmt_fp` and `decfloat`. -/
@[expose] def BASE : Nat := 1000000000

/-- Big-endian base-`10^9` integer value of a list of 32-bit limbs (most-significant limb first). -/
@[expose] def limbVal : List (BitVec 32) → Nat
  | [] => 0
  | l :: ls => l.toNat * BASE ^ ls.length + limbVal ls

/-- Every limb in `ls` is strictly below `10^9`. -/
@[expose] def LimbsLtBase (ls : List (BitVec 32)) : Prop :=
  ∀ l ∈ ls, l.toNat < BASE

theorem base_pos : 0 < BASE := by decide

theorem base_pow_pos (n : Nat) : 0 < BASE ^ n := Nat.pow_pos base_pos

theorem limbVal_nil : limbVal [] = 0 := rfl

theorem limbVal_cons (l : BitVec 32) (ls : List (BitVec 32)) :
    limbVal (l :: ls) = l.toNat * BASE ^ ls.length + limbVal ls := rfl

theorem limbVal_singleton (l : BitVec 32) : limbVal [l] = l.toNat := by
  simp [limbVal]

theorem limbVal_append (xs ys : List (BitVec 32)) :
    limbVal (xs ++ ys) = limbVal xs * BASE ^ ys.length + limbVal ys := by
  induction xs with
  | nil => simp [limbVal]
  | cons x xs ih =>
    simp only [List.cons_append, limbVal, List.length_append, ih, Nat.pow_add]
    have hmul : (x.toNat * BASE ^ xs.length + limbVal xs) * BASE ^ ys.length =
        x.toNat * (BASE ^ xs.length * BASE ^ ys.length) + limbVal xs * BASE ^ ys.length := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega

theorem limbVal_snoc (xs : List (BitVec 32)) (x : BitVec 32) :
    limbVal (xs ++ [x]) = limbVal xs * BASE + x.toNat := by
  rw [limbVal_append]
  simp [limbVal]

theorem limbVal_lt_pow (ls : List (BitVec 32)) (hlt : LimbsLtBase ls) :
    limbVal ls < BASE ^ ls.length := by
  induction ls with
  | nil => simp [limbVal]
  | cons l ls ih =>
    have hl : l.toNat < BASE := hlt l (by simp)
    have hls : LimbsLtBase ls := fun x hx => hlt x (by simp [hx])
    have ih' := ih hls
    simp only [limbVal, List.length_cons, Nat.pow_succ]
    have h1 : (l.toNat + 1) * BASE ^ ls.length ≤ BASE * BASE ^ ls.length :=
      Nat.mul_le_mul_right _ hl
    have h2 : l.toNat * BASE ^ ls.length + BASE ^ ls.length ≤ BASE ^ ls.length * BASE := by
      rw [Nat.mul_comm BASE (BASE ^ ls.length)] at h1
      simpa [Nat.add_mul] using h1
    omega

theorem limbVal_ge_head (l : BitVec 32) (ls : List (BitVec 32)) :
    l.toNat * BASE ^ ls.length ≤ limbVal (l :: ls) := by
  simp [limbVal]

theorem limbVal_replicate_zero (n : Nat) : limbVal (List.replicate n 0#32) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, limbVal, ih]

theorem limbVal_take_drop (ls : List (BitVec 32)) (k : Nat) :
    limbVal ls = limbVal (ls.take k) * BASE ^ (ls.drop k).length + limbVal (ls.drop k) := by
  have h := limbVal_append (ls.take k) (ls.drop k)
  rwa [List.take_append_drop] at h

theorem limbVal_set (ls : List (BitVec 32)) (i : Nat) (hi : i < ls.length) (v : BitVec 32) :
    limbVal (ls.set i v) + (ls[i]'hi).toNat * BASE ^ (ls.length - 1 - i) =
    limbVal ls + v.toNat * BASE ^ (ls.length - 1 - i) := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons l ls ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, limbVal, List.length_cons, List.getElem_cons_zero,
        Nat.add_sub_cancel, Nat.sub_zero]
      omega
    | succ i' =>
      simp only [List.set_cons_succ, limbVal, List.length_cons, List.length_set,
        List.getElem_cons_succ]
      have hi' : i' < ls.length := Nat.lt_of_succ_lt_succ hi
      have hsub : ls.length + 1 - 1 - (i' + 1) = ls.length - 1 - i' := by omega
      rw [hsub]
      have := ih i' hi'
      omega

theorem limbVal_eq_zero_iff (ls : List (BitVec 32)) :
    limbVal ls = 0 ↔ ∀ l ∈ ls, l = 0#32 := by
  induction ls with
  | nil => simp [limbVal]
  | cons l ls ih =>
    simp only [limbVal, List.mem_cons, forall_eq_or_imp]
    have hpow : 0 < BASE ^ ls.length := base_pow_pos ls.length
    constructor
    · intro h
      have h1 : l.toNat * BASE ^ ls.length = 0 := by omega
      have h2 : limbVal ls = 0 := by omega
      have hl0 : l.toNat = 0 := (Nat.mul_eq_zero.mp h1).resolve_right (by omega)
      exact ⟨BitVec.eq_of_toNat_eq (by simpa using hl0), ih.mp h2⟩
    · rintro ⟨rfl, hls⟩
      simp [ih.mpr hls]

/-! ## 2. Stripping Trailing Zero Limbs -/

/-- Strip trailing zero limbs from a list. -/
@[expose] def stripTrailingZeroLimbs (ls : List (BitVec 32)) : List (BitVec 32) :=
  let rec go : List (BitVec 32) → List (BitVec 32)
    | [] => []
    | x :: xs => if x == 0#32 then go xs else x :: xs
  (go ls.reverse).reverse

private theorem stripGo_length_le (xs : List (BitVec 32)) :
    (stripTrailingZeroLimbs.go xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [stripTrailingZeroLimbs.go]
  | cons x xs ih =>
    unfold stripTrailingZeroLimbs.go
    split <;> simp <;> omega

theorem stripTrailingZeroLimbs_length_le (ls : List (BitVec 32)) :
    (stripTrailingZeroLimbs ls).length ≤ ls.length := by
  simpa [stripTrailingZeroLimbs, List.length_reverse] using stripGo_length_le ls.reverse

private theorem stripGo_append_zeros (xs : List (BitVec 32)) :
    ∃ k, xs = List.replicate k 0#32 ++ stripTrailingZeroLimbs.go xs := by
  induction xs with
  | nil => exact ⟨0, by simp [stripTrailingZeroLimbs.go]⟩
  | cons x xs ih =>
    unfold stripTrailingZeroLimbs.go
    split
    · rename_i hx
      have hx0 : x = 0#32 := by simpa using hx
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [hx0, List.replicate_succ, List.cons_append, ← hk]
    · exact ⟨0, by simp⟩

theorem stripTrailingZeroLimbs_decompose (ls : List (BitVec 32)) :
    ls = stripTrailingZeroLimbs ls ++
         List.replicate (ls.length - (stripTrailingZeroLimbs ls).length) 0#32 := by
  obtain ⟨k, hk⟩ := stripGo_append_zeros ls.reverse
  have hrev : ls = (stripTrailingZeroLimbs.go ls.reverse).reverse ++ List.replicate k 0#32 := by
    have h := congrArg List.reverse hk
    simpa [List.reverse_append, List.reverse_replicate] using h
  have hlen : ls.length = (stripTrailingZeroLimbs ls).length + k := by
    have := congrArg List.length hrev
    simpa [stripTrailingZeroLimbs] using this
  have hk_eq : k = ls.length - (stripTrailingZeroLimbs ls).length := by omega
  simpa [stripTrailingZeroLimbs, hk_eq] using hrev

theorem limbVal_stripTrailingZeroLimbs (ls : List (BitVec 32)) :
    limbVal ls =
      limbVal (stripTrailingZeroLimbs ls) *
        BASE ^ (ls.length - (stripTrailingZeroLimbs ls).length) := by
  have h := congrArg limbVal (stripTrailingZeroLimbs_decompose ls)
  rw [limbVal_append, limbVal_replicate_zero] at h
  simpa using h

theorem stripTrailingZeroLimbs_lt_base {ls : List (BitVec 32)} (hlt : LimbsLtBase ls) :
    LimbsLtBase (stripTrailingZeroLimbs ls) := by
  intro x hx
  apply hlt x
  rw [stripTrailingZeroLimbs_decompose ls]
  exact List.mem_append_left _ hx

theorem stripTrailingZeroLimbs_getLast_ne_zero (ls : List (BitVec 32))
    (hne : stripTrailingZeroLimbs ls ≠ []) :
    (stripTrailingZeroLimbs ls).getLast hne ≠ 0#32 := by
  have hgo : ∀ xs : List (BitVec 32),
      ∀ h : stripTrailingZeroLimbs.go xs ≠ [], (stripTrailingZeroLimbs.go xs).head h ≠ 0#32 := by
    intro xs
    induction xs with
    | nil => intro h; simp [stripTrailingZeroLimbs.go] at h
    | cons x xs ih =>
      unfold stripTrailingZeroLimbs.go
      split
      · exact ih
      · rename_i hx
        intro _
        simpa using hx
  have hne' : stripTrailingZeroLimbs.go ls.reverse ≠ [] := by
    intro h
    apply hne
    simp [stripTrailingZeroLimbs, h]
  have hhead := hgo ls.reverse hne'
  have hlast : (stripTrailingZeroLimbs ls).getLast hne =
      (stripTrailingZeroLimbs.go ls.reverse).head hne' := by
    simp [stripTrailingZeroLimbs, List.getLast_reverse]
  rw [hlast]
  exact hhead

theorem stripTrailingZeroLimbs_head_eq (ls : List (BitVec 32))
    (hne : stripTrailingZeroLimbs ls ≠ []) :
    (stripTrailingZeroLimbs ls).headD 0#32 = ls.headD 0#32 := by
  have hdec := stripTrailingZeroLimbs_decompose ls
  cases h : stripTrailingZeroLimbs ls with
  | nil => exact absurd h hne
  | cons x xs =>
    rw [h] at hdec
    rw [hdec]
    simp

theorem stripTrailingZeroLimbs_ne_nil_of_head_pos {ls : List (BitVec 32)}
    (hne : ls ≠ []) (hpos : 0 < (ls.head hne).toNat) :
    stripTrailingZeroLimbs ls ≠ [] := by
  intro hnil
  have hdec := stripTrailingZeroLimbs_decompose ls
  rw [hnil] at hdec
  simp at hdec
  cases ls with
  | nil => exact hne rfl
  | cons l tl =>
    cases hlen : (l :: tl).length with
    | zero => simp at hlen
    | succ n =>
      rw [hlen, List.replicate_succ] at hdec
      have hl : l = 0#32 := (List.cons.inj hdec).1
      subst hl
      simp at hpos

/-! ## 3. Exact Left-Shift Scaling (`shlInner` / `shlLoop`) -/

/-- Single inner right-to-left pass of `fmt_fp`'s left-shift loop. -/
@[expose] def shlInner (sh : Nat) : List (BitVec 32) → BitVec 32 × List (BitVec 32)
  | [] => (0#32, [])
  | l :: ls =>
    let (carry, ls') := shlInner sh ls
    let x : Nat := l.toNat * 2 ^ sh + carry.toNat
    let q : BitVec 32 := BitVec.ofNat 32 (x / BASE)
    let r : BitVec 32 := BitVec.ofNat 32 (x % BASE)
    (q, r :: ls')

theorem shlInner_length (sh : Nat) (ls : List (BitVec 32)) :
    (shlInner sh ls).2.length = ls.length := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [shlInner, ih]

theorem shlInner_spec (sh : Nat) (hsh : sh ≤ 29) (ls : List (BitVec 32))
    (hlt : LimbsLtBase ls) :
    (shlInner sh ls).1.toNat < 2 ^ sh ∧
    LimbsLtBase (shlInner sh ls).2 ∧
    (shlInner sh ls).1.toNat * BASE ^ ls.length + limbVal (shlInner sh ls).2 =
      limbVal ls * 2 ^ sh := by
  induction ls with
  | nil =>
    refine ⟨Nat.pow_pos (by omega), fun _ hx => by simp [shlInner] at hx, by simp [shlInner, limbVal]⟩
  | cons l ls ih =>
    have hl : l.toNat < BASE := hlt l (by simp)
    have hls : LimbsLtBase ls := fun x hx => hlt x (by simp [hx])
    have ⟨hc_lt, hls'_lt, hval⟩ := ih hls
    have hpow2 : 2 ^ sh ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) hsh
    have hx_lt : l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat < BASE * 2 ^ sh := by
      have h1 : (l.toNat + 1) * 2 ^ sh ≤ BASE * 2 ^ sh := Nat.mul_le_mul_right _ hl
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hq_lt : (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) / BASE < 2 ^ sh := by
      rw [Nat.div_lt_iff_lt_mul base_pos, Nat.mul_comm (2 ^ sh) BASE]
      exact hx_lt
    have hq_lt32 : (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) / BASE < 2 ^ 32 := by
      have : 2 ^ 29 < 2 ^ 32 := by decide
      omega
    have hr_lt : (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) % BASE < BASE := Nat.mod_lt _ base_pos
    have hr_lt32 : (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) % BASE < 2 ^ 32 := by
      have : BASE < 2 ^ 32 := by decide
      omega
    have hq_toNat : (BitVec.ofNat 32 ((l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) / BASE)).toNat =
        (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) / BASE := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]
    have hr_toNat : (BitVec.ofNat 32 ((l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) % BASE)).toNat =
        (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) % BASE := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt32]
    simp only [shlInner]
    refine ⟨?_, ?_, ?_⟩
    · rw [hq_toNat]; exact hq_lt
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hr_toNat]; exact hr_lt
      · exact hls'_lt x hx
    · simp only [limbVal, List.length_cons, shlInner_length]
      rw [hq_toNat, hr_toNat]
      have hdivmod :
          BASE * ((l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) / BASE) +
          (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) % BASE =
          l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat := Nat.div_add_mod _ BASE
      have hpow_succ : BASE ^ (ls.length + 1) = BASE * BASE ^ ls.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow_succ]
      calc
        ((l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) / BASE) * (BASE * BASE ^ ls.length) +
          (((l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) % BASE) * BASE ^ ls.length + limbVal (shlInner sh ls).2)
        _ = (BASE * ((l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) / BASE) +
              (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) % BASE) * BASE ^ ls.length + limbVal (shlInner sh ls).2 := by
            rw [Nat.add_mul, Nat.add_assoc]; congr 1; ac_rfl
        _ = (l.toNat * 2 ^ sh + (shlInner sh ls).1.toNat) * BASE ^ ls.length + limbVal (shlInner sh ls).2 := by rw [hdivmod]
        _ = l.toNat * 2 ^ sh * BASE ^ ls.length + ((shlInner sh ls).1.toNat * BASE ^ ls.length + limbVal (shlInner sh ls).2) := by
            rw [Nat.add_mul]; omega
        _ = l.toNat * 2 ^ sh * BASE ^ ls.length + limbVal ls * 2 ^ sh := by rw [hval]
        _ = (l.toNat * BASE ^ ls.length + limbVal ls) * 2 ^ sh := by
            rw [Nat.add_mul, Nat.mul_right_comm]

/-- Outer left-shift loop for `e2 ≥ 0`. -/
@[expose] def shlLoop : Nat → Nat → List (BitVec 32) → Nat × List (BitVec 32)
  | 0, aIdx, ls => (aIdx, ls)
  | e2 + 1, aIdx, ls =>
    let e2Val := e2 + 1
    let sh := min 29 e2Val
    let (carry, ls1) := shlInner sh ls
    let (aIdx1, ls2) := if carry != 0#32 then (aIdx - 1, carry :: ls1) else (aIdx, ls1)
    let ls3 := stripTrailingZeroLimbs ls2
    shlLoop (e2Val - sh) aIdx1 ls3
termination_by e2 => e2
decreasing_by omega

/-- Exact value-preservation invariant of `shlLoop`. -/
theorem shlLoop_spec :
    ∀ (e2 aIdx : Nat) (ls : List (BitVec 32)),
      LimbsLtBase ls →
      (e2 + 28) / 29 ≤ aIdx →
      (hne : ls ≠ []) →
      0 < (ls.head hne).toNat →
      let res := shlLoop e2 aIdx ls
      res.1 ≤ aIdx ∧
      res.1 + res.2.length ≤ aIdx + ls.length ∧
      LimbsLtBase res.2 ∧
      (∃ hne' : res.2 ≠ [], 0 < (res.2.head hne').toNat) ∧
      limbVal res.2 * BASE ^ (aIdx + ls.length - (res.1 + res.2.length)) =
        limbVal ls * 2 ^ e2 := by
  intro e2
  induction e2 using Nat.strongRecOn with
  | ind e2 ih =>
    intro aIdx ls hlt ha hne hhead
    cases e2 with
    | zero =>
      simp only [shlLoop, Nat.pow_zero, Nat.mul_one, Nat.sub_self]
      exact ⟨Nat.le_refl _, Nat.le_refl _, hlt, ⟨hne, hhead⟩, trivial⟩
    | succ e2' =>
      let e2Val := e2' + 1
      let sh := min 29 e2Val
      have hsh_le : sh ≤ 29 := Nat.min_le_left 29 e2Val
      have hsh_pos : 0 < sh := by omega
      have hspec := shlInner_spec sh hsh_le ls hlt
      let carry := (shlInner sh ls).1
      let ls1 := (shlInner sh ls).2
      have hlen1 : ls1.length = ls.length := shlInner_length sh ls
      have hc_lt : carry.toNat < 2 ^ sh := hspec.1
      have hlt1 : LimbsLtBase ls1 := hspec.2.1
      have hval1 : carry.toNat * BASE ^ ls.length + limbVal ls1 = limbVal ls * 2 ^ sh := hspec.2.2
      have hc_lt_base : carry.toNat < BASE := by
        have : 2 ^ sh ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) hsh_le
        have : 2 ^ 29 < BASE := by decide
        omega
      let aIdx1 := if carry != 0#32 then aIdx - 1 else aIdx
      let ls2 := if carry != 0#32 then carry :: ls1 else ls1
      have ha1_le : aIdx1 ≤ aIdx := by dsimp only [aIdx1]; split <;> omega
      have ha1_sum : aIdx1 + ls2.length = aIdx + ls.length := by
        dsimp only [aIdx1, ls2]; split
        · simp only [List.length_cons, hlen1]; omega
        · simp [hlen1]
      have hlt2 : LimbsLtBase ls2 := by
        dsimp only [ls2]; split
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hc_lt_base
          · exact hlt1 x hx
        · exact hlt1
      have hval2 : limbVal ls2 = limbVal ls * 2 ^ sh := by
        dsimp only [ls2]; split
        · simp only [limbVal, hlen1]; exact hval1
        · rename_i hc0
          have hc0' : carry = 0#32 := by simpa using hc0
          simpa [hc0'] using hval1
      have hne2_pf : ls2 ≠ [] := by
        dsimp only [ls2]; split
        · simp
        · intro h; exact hne (List.eq_nil_of_length_eq_zero (by rw [← hlen1, h]; rfl))
      have hhead2 : 0 < (ls2.head hne2_pf).toNat := by
        dsimp only [ls2]; split
        · rename_i hcnz
          have hne0 : carry ≠ 0#32 := by simpa using hcnz
          have : carry.toNat ≠ 0 := fun hz => hne0 (BitVec.eq_of_toNat_eq (by simpa using hz))
          simpa using Nat.pos_of_ne_zero this
        · rename_i hc0
          have hc0' : carry = 0#32 := by simpa using hc0
          cases hls_eq : ls with
          | nil => exact absurd hls_eq hne
          | cons l tl =>
            have hne1 : ls1 ≠ [] := fun h => by
              have := hlen1; rw [hls_eq, h] at this; simp at this
            obtain ⟨l1, tl1, hls1_eq⟩ : ∃ l1 tl1, ls1 = l1 :: tl1 := by
              cases h : ls1 with | nil => exact absurd h hne1 | cons a b => exact ⟨a, b, rfl⟩
            have hhead_ls1 : (ls1.head hne1) = l1 := by simp [hls1_eq]
            change 0 < (ls1.head hne1).toNat
            rw [hhead_ls1]
            have h1 : limbVal (l1 :: tl1) = limbVal ls * 2 ^ sh := by
              rw [← hls1_eq]; simpa [hc0'] using hval1
            have htl1_lt : limbVal tl1 < BASE ^ tl1.length :=
              limbVal_lt_pow tl1 (fun x hx => hlt1 x (by rw [hls1_eq]; simp [hx]))
            have hlen_tl : tl1.length = tl.length := by
              have := hlen1; rw [hls_eq, hls1_eq] at this; simpa using this
            have hge : l.toNat * BASE ^ tl.length * 2 ^ sh ≤
                l1.toNat * BASE ^ tl1.length + limbVal tl1 := by
              have hge0 : l.toNat * BASE ^ tl.length ≤ limbVal ls := by
                rw [hls_eq]; exact limbVal_ge_head l tl
              have hge1 := Nat.mul_le_mul_right (2 ^ sh) hge0
              rw [← h1, limbVal] at hge1; exact hge1
            rw [hlen_tl] at hge htl1_lt
            have hl_pos : 0 < l.toNat := by simpa [hls_eq] using hhead
            have h2s : 2 ≤ 2 ^ sh :=
              Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hsh_pos)
            have hmin : 2 * BASE ^ tl.length ≤ l.toNat * BASE ^ tl.length * 2 ^ sh := by
              calc 2 * BASE ^ tl.length = 1 * BASE ^ tl.length * 2 := by omega
                _ ≤ l.toNat * BASE ^ tl.length * 2 :=
                    Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ hl_pos)
                _ ≤ l.toNat * BASE ^ tl.length * 2 ^ sh := Nat.mul_le_mul_left _ h2s
            by_cases h0 : l1.toNat = 0
            · rw [h0, Nat.zero_mul, Nat.zero_add] at hge; omega
            · omega
      let ls3 := stripTrailingZeroLimbs ls2
      have hne3 : ls3 ≠ [] := stripTrailingZeroLimbs_ne_nil_of_head_pos hne2_pf hhead2
      have hhead3 : 0 < (ls3.head hne3).toNat := by
        have hhd := stripTrailingZeroLimbs_head_eq ls2 hne3
        have head_eq_headD : ∀ (xs : List (BitVec 32)) (h : xs ≠ []), xs.head h = xs.headD 0#32 := by
          intro xs h; cases xs with | nil => exact absurd rfl h | cons _ _ => rfl
        rw [head_eq_headD ls3 hne3, hhd, ← head_eq_headD ls2 hne2_pf]; exact hhead2
      have hlt3 : LimbsLtBase ls3 := stripTrailingZeroLimbs_lt_base hlt2
      have hlen3_le : ls3.length ≤ ls2.length := stripTrailingZeroLimbs_length_le ls2
      have hval3 : limbVal ls3 * BASE ^ (ls2.length - ls3.length) = limbVal ls * 2 ^ sh := by
        rw [← limbVal_stripTrailingZeroLimbs ls2, hval2]
      have ha1_rem : (e2Val - sh + 28) / 29 ≤ aIdx1 := by
        dsimp only [aIdx1]; split <;> omega
      have hrec := ih (e2Val - sh) (by omega) aIdx1 ls3 hlt3 ha1_rem hne3 hhead3
      have hstep_eq : shlLoop e2Val aIdx ls = shlLoop (e2Val - sh) aIdx1 ls3 := by
        show shlLoop (e2' + 1) aIdx ls = shlLoop (e2Val - sh) aIdx1 ls3
        rw [shlLoop]
        dsimp only [e2Val, sh, carry, ls1, ls3, aIdx1, ls2]
        split <;> rfl
      change let res := shlLoop e2Val aIdx ls; _
      rw [hstep_eq]
      rcases hrec with ⟨ha'_le, hsum_le, hlt', hne', hval'⟩
      refine ⟨Nat.le_trans ha'_le ha1_le, ?_, hlt', hne', ?_⟩
      · omega
      · have hdiff_split :
            aIdx + ls.length - ((shlLoop (e2Val - sh) aIdx1 ls3).1 + (shlLoop (e2Val - sh) aIdx1 ls3).2.length) =
            (aIdx1 + ls3.length - ((shlLoop (e2Val - sh) aIdx1 ls3).1 + (shlLoop (e2Val - sh) aIdx1 ls3).2.length)) +
              (ls2.length - ls3.length) := by omega
        change limbVal (shlLoop (e2Val - sh) aIdx1 ls3).2 *
            BASE ^ (aIdx + ls.length - ((shlLoop (e2Val - sh) aIdx1 ls3).1 + (shlLoop (e2Val - sh) aIdx1 ls3).2.length)) =
            limbVal ls * 2 ^ e2Val
        rw [hdiff_split, Nat.pow_add, ← Nat.mul_assoc, hval', Nat.mul_right_comm, hval3,
            Nat.mul_assoc, ← Nat.pow_add]
        have he_add : sh + (e2Val - sh) = e2Val := by omega
        rw [he_add]

/-! ## 4. Exact Carry Propagation (`carryProp`) -/

/-- Propagate carry `+1` leftward from index `idx` in `limbs`. -/
@[expose] def carryProp (aIdx : Nat) (limbs : List (BitVec 32)) (idx : Nat) :
    Nat × List (BitVec 32) :=
  let rec go : Nat → Nat → List (BitVec 32) → Nat × List (BitVec 32)
    | 0, a, ls =>
      if (ls.getD 0 0#32).toNat + 1 ≤ 999999999 then
        (a, ls.set 0 (BitVec.ofNat 32 ((ls.getD 0 0#32).toNat + 1)))
      else
        (a - 1, 1#32 :: ls.set 0 0#32)
    | k + 1, a, ls =>
      let v := (ls.getD (k + 1) 0#32).toNat + 1
      if v ≤ 999999999 then
        (a, ls.set (k + 1) (BitVec.ofNat 32 v))
      else
        go k a (ls.set (k + 1) 0#32)
  go idx aIdx limbs

theorem carryProp_spec (aIdx : Nat) (limbs : List (BitVec 32)) (idx : Nat)
    (hidx : idx < limbs.length) (ha : 1 ≤ aIdx) (hlt : LimbsLtBase limbs)
    (hne : limbs ≠ []) (hhead : 0 < (limbs.head hne).toNat) :
    let res := carryProp aIdx limbs idx
    (res.1 = aIdx ∧ res.2.length = limbs.length ∨
     res.1 = aIdx - 1 ∧ res.2.length = limbs.length + 1) ∧
    res.1 + res.2.length = aIdx + limbs.length ∧
    LimbsLtBase res.2 ∧
    (∃ hne' : res.2 ≠ [], 0 < (res.2.head hne').toNat) ∧
    limbVal res.2 = limbVal limbs + BASE ^ (limbs.length - 1 - idx) := by
  have hgo : ∀ (k : Nat) (ls : List (BitVec 32)),
      k < ls.length → LimbsLtBase ls →
      (∀ (h : ls ≠ []), 0 < (ls.head h).toNat) →
      let res := carryProp.go k aIdx ls
      (res.1 = aIdx ∧ res.2.length = ls.length ∨ res.1 = aIdx - 1 ∧ res.2.length = ls.length + 1) ∧
      res.1 + res.2.length = aIdx + ls.length ∧
      LimbsLtBase res.2 ∧
      (∃ hne' : res.2 ≠ [], 0 < (res.2.head hne').toNat) ∧
      limbVal res.2 = limbVal ls + BASE ^ (ls.length - 1 - k) := by
    intro k
    induction k with
    | zero =>
      intro ls hk hlt_ls _
      unfold carryProp.go
      have hget : ls.getD 0 0#32 = ls[0]'hk := by simp [List.getD_eq_getElem?_getD, hk]
      have h0_lt : (ls[0]'hk).toNat < BASE := hlt_ls (ls[0]'hk) (List.getElem_mem hk)
      rw [hget]
      split
      · rename_i hle
        have hv_lt : (ls[0]'hk).toNat + 1 < BASE := by dsimp [BASE]; omega
        have hv_lt32 : (ls[0]'hk).toNat + 1 < 2 ^ 32 :=
          Nat.lt_trans hv_lt (by decide : BASE < 2 ^ 32)
        have htoNat : (BitVec.ofNat 32 ((ls[0]'hk).toNat + 1)).toNat = (ls[0]'hk).toNat + 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt32]
        refine ⟨Or.inl ⟨rfl, List.length_set⟩, by simp, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          rw [List.length_set] at hi
          by_cases hi0 : i = 0
          · subst hi0; simp [htoNat, hv_lt]
          · rw [List.getElem_set_ne (by omega)]
            exact hlt_ls _ (List.getElem_mem hi)
        · cases ls with
          | nil => simp at hk
          | cons l tl =>
            refine ⟨by simp, ?_⟩
            simp only [List.set_cons_zero, List.head_cons]
            rw [htoNat]; omega
        · have hset := limbVal_set ls 0 hk (BitVec.ofNat 32 ((ls[0]'hk).toNat + 1))
          rw [htoNat, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hset
          have hset' : limbVal (ls.set 0 (BitVec.ofNat 32 ((ls[0]'hk).toNat + 1))) +
              (ls[0]'hk).toNat * BASE ^ (ls.length - 1 - 0) =
              (limbVal ls + BASE ^ (ls.length - 1 - 0)) +
              (ls[0]'hk).toNat * BASE ^ (ls.length - 1 - 0) := by
            rw [hset]; ac_rfl
          exact Nat.add_right_cancel hset'
      · rename_i hgt
        have h0_eq : (ls[0]'hk).toNat = BASE - 1 := by dsimp [BASE] at h0_lt ⊢; omega
        refine ⟨Or.inr ⟨rfl, by simp⟩, by simp; omega, ?_, ⟨by simp, by show 0 < (1#32 : BitVec 32).toNat; decide⟩, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · decide
          · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            rw [List.length_set] at hi
            by_cases hi0 : i = 0
            · subst hi0; simp; decide
            · rw [List.getElem_set_ne (by omega)]
              exact hlt_ls _ (List.getElem_mem hi)
        · simp only [limbVal, List.length_set]
          have hset := limbVal_set ls 0 hk 0#32
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hset
          have hsub : ls.length - 1 - 0 = ls.length - 1 := Nat.sub_zero _
          rw [hsub, h0_eq] at hset
          have hpow : BASE ^ ls.length = BASE * BASE ^ (ls.length - 1) := by
            cases hlen : ls.length with
            | zero => omega
            | succ n => simp [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, hsub]
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
          rw [h1, Nat.one_mul]
          have h2 : (BASE - 1) * BASE ^ (ls.length - 1) + BASE ^ (ls.length - 1) =
              BASE * BASE ^ (ls.length - 1) := by
            have : BASE - 1 + 1 = BASE := by decide
            calc (BASE - 1) * BASE ^ (ls.length - 1) + BASE ^ (ls.length - 1)
              _ = (BASE - 1 + 1) * BASE ^ (ls.length - 1) := by rw [Nat.add_mul, Nat.one_mul]
              _ = BASE * BASE ^ (ls.length - 1) := by rw [this]
          omega
    | succ k' ih =>
      intro ls hk hlt_ls hhd_ls
      unfold carryProp.go
      have hget : ls.getD (k' + 1) 0#32 = ls[k' + 1]'hk := by
        simp [List.getD_eq_getElem?_getD, hk]
      have hk_lt : (ls[k' + 1]'hk).toNat < BASE := hlt_ls (ls[k' + 1]'hk) (List.getElem_mem hk)
      dsimp only
      rw [hget]
      split
      · rename_i hle
        have hv_lt : (ls[k' + 1]'hk).toNat + 1 < BASE := by dsimp [BASE]; omega
        have hv_lt32 : (ls[k' + 1]'hk).toNat + 1 < 2 ^ 32 :=
          Nat.lt_trans hv_lt (by decide : BASE < 2 ^ 32)
        have htoNat : (BitVec.ofNat 32 ((ls[k' + 1]'hk).toNat + 1)).toNat = (ls[k' + 1]'hk).toNat + 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt32]
        refine ⟨Or.inl ⟨rfl, List.length_set⟩, by simp, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          rw [List.length_set] at hi
          by_cases hik : i = k' + 1
          · subst hik; simp [htoNat, hv_lt]
          · rw [List.getElem_set_ne (by omega)]
            exact hlt_ls _ (List.getElem_mem hi)
        · cases ls with
          | nil => simp at hk
          | cons l tl => exact ⟨by simp, by simpa using hhd_ls (by simp)⟩
        · have hset := limbVal_set ls (k' + 1) hk (BitVec.ofNat 32 ((ls[k' + 1]'hk).toNat + 1))
          rw [htoNat, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hset
          have hset' : limbVal (ls.set (k' + 1) (BitVec.ofNat 32 ((ls[k' + 1]'hk).toNat + 1))) +
              (ls[k' + 1]'hk).toNat * BASE ^ (ls.length - 1 - (k' + 1)) =
              (limbVal ls + BASE ^ (ls.length - 1 - (k' + 1))) +
              (ls[k' + 1]'hk).toNat * BASE ^ (ls.length - 1 - (k' + 1)) := by
            rw [hset]; ac_rfl
          exact Nat.add_right_cancel hset'
      · rename_i hgt
        have hk_eq : (ls[k' + 1]'hk).toNat = BASE - 1 := by dsimp [BASE] at hk_lt ⊢; omega
        have hlt_set : LimbsLtBase (ls.set (k' + 1) 0#32) := by
          intro x hx
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          rw [List.length_set] at hi
          by_cases hik : i = k' + 1
          · subst hik; simp; decide
          · rw [List.getElem_set_ne (by omega)]
            exact hlt_ls _ (List.getElem_mem hi)
        have hhd_set : ∀ h : ls.set (k' + 1) 0#32 ≠ [], 0 < ((ls.set (k' + 1) 0#32).head h).toNat := by
          intro h
          cases ls with
          | nil => simp at hk
          | cons l tl => simpa using hhd_ls (by simp)
        have hrec := ih (ls.set (k' + 1) 0#32) (by rw [List.length_set]; omega) hlt_set hhd_set
        rcases hrec with ⟨hshape, hsum, hlt', hhd', hval'⟩
        refine ⟨by simpa [List.length_set] using hshape, by simpa [List.length_set] using hsum,
                hlt', hhd', ?_⟩
        rw [hval', List.length_set]
        have hset := limbVal_set ls (k' + 1) hk 0#32
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hset
        rw [hk_eq] at hset
        have hpow : BASE ^ (ls.length - 1 - k') = BASE * BASE ^ (ls.length - 1 - (k' + 1)) := by
          have heq : ls.length - 1 - k' = (ls.length - 1 - (k' + 1)) + 1 := by omega
          rw [heq, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have h2 : (BASE - 1) * BASE ^ (ls.length - 1 - (k' + 1)) + BASE ^ (ls.length - 1 - (k' + 1)) =
            BASE * BASE ^ (ls.length - 1 - (k' + 1)) := by
          have : BASE - 1 + 1 = BASE := by decide
          calc (BASE - 1) * BASE ^ (ls.length - 1 - (k' + 1)) + BASE ^ (ls.length - 1 - (k' + 1))
            _ = (BASE - 1 + 1) * BASE ^ (ls.length - 1 - (k' + 1)) := by rw [Nat.add_mul, Nat.one_mul]
            _ = BASE * BASE ^ (ls.length - 1 - (k' + 1)) := by rw [this]
        omega
  exact hgo idx limbs hidx hlt (fun _ => hhead)

/-! ## 5. Decimal Digit Helpers (`floorLog10Limb`, `trailingZerosLimb`, `natToBaseBytes`) -/

/-- `floor(log10(n))` for `0 ≤ n < 10^9`. -/
@[expose] def floorLog10Limb (n : Nat) : Nat :=
  if n < 10 then 0
  else if n < 100 then 1
  else if n < 1000 then 2
  else if n < 10000 then 3
  else if n < 100000 then 4
  else if n < 1000000 then 5
  else if n < 10000000 then 6
  else if n < 100000000 then 7
  else 8

theorem floorLog10Limb_bounds (n : Nat) (hpos : 1 ≤ n) (hlt : n < BASE) :
    floorLog10Limb n ≤ 8 ∧
    10 ^ floorLog10Limb n ≤ n ∧
    n < 10 ^ (floorLog10Limb n + 1) := by
  unfold floorLog10Limb
  dsimp [BASE] at hlt
  repeat (first | split | omega)

theorem floorLog10Limb_unique (n k : Nat) (hlo : 10 ^ k ≤ n) (hhi : n < 10 ^ (k + 1))
    (hlt : n < BASE) : floorLog10Limb n = k := by
  have ⟨_, hlo', hhi'⟩ := floorLog10Limb_bounds n (by
    have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega); omega) hlt
  by_cases hne : floorLog10Limb n = k
  · exact hne
  · rcases Nat.lt_or_gt_of_ne hne with hlt_k | hgt_k
    · have : 10 ^ (floorLog10Limb n + 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) hlt_k
      omega
    · have : 10 ^ (k + 1) ≤ 10 ^ floorLog10Limb n := Nat.pow_le_pow_right (by omega) hgt_k
      omega

/-- Number of trailing decimal zero digits of `1 ≤ n < 10^9`. -/
@[expose] def trailingZerosLimb (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, _ => 0
    | k + 1, m => if m % 10 == 0 then 1 + go k (m / 10) else 0
  go 8 n

theorem trailingZerosLimb_spec (n : Nat) (hpos : 1 ≤ n) (hlt : n < BASE) :
    trailingZerosLimb n ≤ 8 ∧
    10 ^ trailingZerosLimb n ∣ n ∧
    (n / 10 ^ trailingZerosLimb n) % 10 ≠ 0 := by
  have hgo : ∀ k m, 1 ≤ m → m < 10 ^ (k + 1) →
      trailingZerosLimb.go k m ≤ k ∧
      10 ^ trailingZerosLimb.go k m ∣ m ∧
      (m / 10 ^ trailingZerosLimb.go k m) % 10 ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro m h1 hlt'
      simp only [trailingZerosLimb.go, Nat.pow_zero, Nat.div_one]
      exact ⟨Nat.le_refl 0, Nat.one_dvd m, by omega⟩
    | succ k' ih =>
      intro m h1 hlt'
      unfold trailingZerosLimb.go
      split
      · rename_i hmod
        have hm0 : m % 10 = 0 := by simpa using hmod
        have hd_pos : 1 ≤ m / 10 := by omega
        have hd_lt : m / 10 < 10 ^ (k' + 1) := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          simpa [Nat.pow_succ] using hlt'
        have ⟨hle, hdvd, hnz⟩ := ih (m / 10) hd_pos hd_lt
        refine ⟨by omega, ?_, ?_⟩
        · rcases hdvd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hpow1 : 10 ^ (1 + trailingZerosLimb.go k' (m / 10)) =
              10 * 10 ^ trailingZerosLimb.go k' (m / 10) := by
            rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
          rw [hpow1, Nat.mul_assoc, ← hq]; omega
        · have hpow1 : 10 ^ (1 + trailingZerosLimb.go k' (m / 10)) =
              10 * 10 ^ trailingZerosLimb.go k' (m / 10) := by
            rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
          rw [hpow1, ← Nat.div_div_eq_div_mul]; exact hnz
      · rename_i hmod
        have hm0 : m % 10 ≠ 0 := by simpa using hmod
        simp only [Nat.pow_zero, Nat.div_one]
        exact ⟨Nat.zero_le _, Nat.one_dvd m, hm0⟩
  exact hgo 8 n hpos (by dsimp [BASE] at hlt; omega)

/-- Format a natural `n < 10^9` as minimal decimal ASCII bytes (`0 ↦ "0"`). -/
@[expose] def fmtU32MinDigits (n : Nat) : List (BitVec 8) :=
  if n == 0 then [0x30#8]
  else natToBaseBytes n 10 1

/-- Format a natural `n < 10^9` as exactly 9 zero-padded decimal ASCII bytes. -/
@[expose] def fmtU32Pad9Digits (n : Nat) : List (BitVec 8) :=
  natToBaseBytes n 10 9

/-- Extract exactly `k` big-endian decimal digits of `n` (for `n < 10^k`). -/
@[expose] def natToDecDigitsFixed : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => natToDecDigitsFixed k (n / 10) ++ [n % 10]

theorem natToDecDigitsFixed_length (k n : Nat) :
    (natToDecDigitsFixed k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToDecDigitsFixed, ih]

theorem natToDecDigitsFixed_lt10 (k n : Nat) :
    ∀ d ∈ natToDecDigitsFixed k n, d < 10 := by
  induction k generalizing n with
  | zero => simp [natToDecDigitsFixed]
  | succ k ih =>
    intro d hd
    simp only [natToDecDigitsFixed, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact ih _ d hd
    · exact Nat.mod_lt _ (by omega)

/-- Fold decimal digits (big-endian) into a `Nat`. -/
@[expose] def decDigitsVal (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 10 + d) 0

theorem decDigitsVal_nil : decDigitsVal [] = 0 := rfl

theorem decDigitsVal_append (xs ys : List Nat) :
    decDigitsVal (xs ++ ys) = decDigitsVal xs * 10 ^ ys.length + decDigitsVal ys := by
  have hgen : ∀ (init : Nat) (zs : List Nat),
      zs.foldl (fun acc d => acc * 10 + d) init = init * 10 ^ zs.length + decDigitsVal zs := by
    intro init zs
    induction zs generalizing init with
    | nil => simp [decDigitsVal]
    | cons z zs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (init * 10 + z)
      have h2 := ih (0 * 10 + z)
      change (zs.foldl (fun acc d => acc * 10 + d) (init * 10 + z)) =
        init * 10 ^ (zs.length + 1) + (zs.foldl (fun acc d => acc * 10 + d) (0 * 10 + z))
      rw [h1, h2]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_succ']
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  unfold decDigitsVal
  rw [List.foldl_append]
  exact hgen (xs.foldl (fun acc d => acc * 10 + d) 0) ys

theorem decDigitsVal_snoc (xs : List Nat) (d : Nat) :
    decDigitsVal (xs ++ [d]) = decDigitsVal xs * 10 + d := by
  rw [decDigitsVal_append]; simp [decDigitsVal]

theorem decDigitsVal_cons (d : Nat) (xs : List Nat) :
    decDigitsVal (d :: xs) = d * 10 ^ xs.length + decDigitsVal xs := by
  have := decDigitsVal_append [d] xs
  simpa [decDigitsVal] using this

theorem decDigitsVal_natToDecDigitsFixed (k n : Nat) (hlt : n < 10 ^ k) :
    decDigitsVal (natToDecDigitsFixed k n) = n := by
  induction k generalizing n with
  | zero => simp at hlt; simp [natToDecDigitsFixed, decDigitsVal, hlt]
  | succ k ih =>
    simp only [natToDecDigitsFixed, decDigitsVal_snoc]
    have hd_lt : n / 10 < 10 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [Nat.pow_succ] using hlt
    rw [ih (n / 10) hd_lt]; omega

theorem natToDecDigitsFixed_unique (ds : List Nat) (hlt : ∀ d ∈ ds, d < 10) :
    natToDecDigitsFixed ds.length (decDigitsVal ds) = ds := by
  have hrev : ∀ (rs : List Nat), (∀ d ∈ rs, d < 10) →
      natToDecDigitsFixed rs.length (decDigitsVal rs.reverse) = rs.reverse := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons last rinit ih =>
      intro hrs
      have hlast_lt : last < 10 := hrs last (by simp)
      have hrinit_lt : ∀ d ∈ rinit, d < 10 := fun d hd => hrs d (by simp [hd])
      simp only [List.length_cons, List.reverse_cons, decDigitsVal_snoc, natToDecDigitsFixed]
      have hdiv : (decDigitsVal rinit.reverse * 10 + last) / 10 = decDigitsVal rinit.reverse := by omega
      have hmod : (decDigitsVal rinit.reverse * 10 + last) % 10 = last := by omega
      rw [hdiv, hmod, ih hrinit_lt]
  have h := hrev ds.reverse (fun d hd => hlt d (List.mem_reverse.mp hd))
  simpa [List.length_reverse, List.reverse_reverse] using h

private theorem natToBaseBytes_go_eq (fuel cur : Nat) (acc : List (BitVec 8))
    (hfuel : cur < 10 ^ fuel) (hcur : 1 ≤ cur) :
    ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ cur < 10 ^ k ∧ (k = 1 ∨ 10 ^ (k - 1) ≤ cur) ∧
    natToBaseBytes.go 10 fuel cur acc =
      (natToDecDigitsFixed k cur).map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ acc := by
  induction fuel generalizing cur acc with
  | zero => simp at hfuel; omega
  | succ fuel' ih =>
    unfold natToBaseBytes.go
    have hd_lt : cur % 10 < 10 := Nat.mod_lt _ (by omega)
    simp only [hd_lt, ↓reduceIte]
    by_cases hnext : cur / 10 = 0
    · simp only [hnext, beq_self_eq_true, ↓reduceIte]
      exact ⟨1, Nat.le_refl 1, by omega, by omega, Or.inl rfl, by simp [natToDecDigitsFixed]⟩
    · have hnext_beq : ((cur / 10) == 0) = false := beq_false_of_ne hnext
      simp only [hnext_beq, Bool.false_eq_true, ↓reduceIte]
      have hnext_pos : 1 ≤ cur / 10 := by omega
      have hnext_lt : cur / 10 < 10 ^ fuel' := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [Nat.pow_succ] using hfuel
      obtain ⟨k', hk'1, hk'le, hk'lt, hk'lo, heq⟩ :=
        ih (cur / 10) (BitVec.ofNat 8 (0x30 + cur % 10) :: acc) hnext_lt hnext_pos
      refine ⟨k' + 1, by omega, by omega, ?_, Or.inr ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rcases hk'lo with rfl | hlo
        · simp; omega
        · have : k' + 1 - 1 = k' := by omega
          rw [this]
          have hpow : 10 ^ k' = 10 ^ (k' - 1) * 10 := by
            cases k' with | zero => omega | succ m => simp [Nat.pow_succ]
          rw [hpow]; omega
      · rw [heq]; simp [natToDecDigitsFixed, List.append_assoc]

private theorem lt_ten_pow_log2_add_two (n : Nat) : n < 10 ^ (Nat.log2 n + 2) := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := by
    by_cases hn : n = 0
    · subst hn; simp
    · exact Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 n + 1) ≤ 10 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_left (by omega) _
  have h3 : 10 ^ (Nat.log2 n + 1) < 10 ^ (Nat.log2 n + 2) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem fmtU32MinDigits_eq (n : Nat) (hpos : 1 ≤ n) (hlt : n < BASE) :
    fmtU32MinDigits n =
      (natToDecDigitsFixed (floorLog10Limb n + 1) n).map (fun d => BitVec.ofNat 8 (0x30 + d)) := by
  have hnz : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [fmtU32MinDigits, hnz, Bool.false_eq_true, ↓reduceIte, natToBaseBytes]
  have h10 : ¬ (10 < 2) := by omega
  simp only [h10, ↓reduceIte]
  obtain ⟨k, hk1, _, hklt, hklo, hgo⟩ :=
    natToBaseBytes_go_eq (Nat.log2 n + 2) n [] (lt_ten_pow_log2_add_two n) hpos
  rw [hgo, List.append_nil]
  have hlen : ((natToDecDigitsFixed k n).map (fun d => BitVec.ofNat 8 (0x30 + d))).length = k := by
    simp [natToDecDigitsFixed_length]
  have hnotlt : ¬ (k < 1) := by omega
  simp only [hlen, hnotlt, ↓reduceIte, List.nil_append]
  have hk_eq : k = floorLog10Limb n + 1 := by
    have hlo' : 10 ^ (k - 1) ≤ n := by
      rcases hklo with rfl | hlo
      · simp; omega
      · exact hlo
    have hhi' : n < 10 ^ (k - 1 + 1) := by
      have : k - 1 + 1 = k := by omega
      rw [this]; exact hklt
    have hfl := floorLog10Limb_unique n (k - 1) hlo' hhi' hlt
    omega
  rw [hk_eq]

theorem fmtU32Pad9Digits_eq (n : Nat) (hlt : n < BASE) :
    fmtU32Pad9Digits n =
      (natToDecDigitsFixed 9 n).map (fun d => BitVec.ofNat 8 (0x30 + d)) := by
  by_cases hn : n = 0
  · subst hn; decide
  · have hpos : 1 ≤ n := by omega
    simp only [fmtU32Pad9Digits, natToBaseBytes]
    have h10 : ¬ (10 < 2) := by omega
    simp only [h10, ↓reduceIte]
    obtain ⟨k, hk1, _, hklt, hklo, hgo⟩ :=
      natToBaseBytes_go_eq (Nat.log2 n + 2) n [] (lt_ten_pow_log2_add_two n) hpos
    rw [hgo, List.append_nil]
    have hlo' : 10 ^ (k - 1) ≤ n := by
      rcases hklo with rfl | hlo
      · simp; omega
      · exact hlo
    have hk_le9 : k ≤ 9 := by
      by_cases hgt : k ≤ 9
      · exact hgt
      · have : 10 ^ 9 ≤ 10 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp [BASE] at hlt; omega
    have hlen : ((natToDecDigitsFixed k n).map (fun d => BitVec.ofNat 8 (0x30 + d))).length = k := by
      simp [natToDecDigitsFixed_length]
    rw [hlen]
    have hpad_digs : ∀ (p m : Nat), m < 10 ^ k →
        List.replicate p 0 ++ natToDecDigitsFixed k m = natToDecDigitsFixed (p + k) m := by
      intro p
      induction p with
      | zero => intro m _; simp
      | succ p' ih =>
        intro m hm
        have hgo2 : ∀ a b, b < 10 ^ a →
            natToDecDigitsFixed (p' + 1 + a) b = 0 :: natToDecDigitsFixed (p' + a) b := by
          intro a
          induction a with
          | zero =>
            intro b hb
            have hb0 : b = 0 := by simp at hb; omega
            subst hb0
            have hz : ∀ t, natToDecDigitsFixed t 0 = List.replicate t 0 := by
              intro t
              induction t with
              | zero => rfl
              | succ t iht => simp [natToDecDigitsFixed, iht, List.replicate_succ']
            simp [hz, List.replicate_succ]
          | succ a' iha =>
            intro b hb
            have hadd1 : p' + 1 + (a' + 1) = (p' + 1 + a') + 1 := by omega
            have hadd2 : p' + (a' + 1) = (p' + a') + 1 := by omega
            rw [hadd1, hadd2]
            simp only [natToDecDigitsFixed]
            have hdiv_lt : b / 10 < 10 ^ a' := by
              rw [Nat.div_lt_iff_lt_mul (by omega)]
              simpa [Nat.pow_succ] using hb
            rw [iha (b / 10) hdiv_lt, List.cons_append]
        rw [hgo2 k m hm, List.replicate_succ, List.cons_append, ih m hm]
    by_cases hlt9 : k < 9
    · simp only [hlt9, ↓reduceIte]
      have hrep : List.replicate (9 - k) (0x30#8) =
          (List.replicate (9 - k) 0).map (fun d => BitVec.ofNat 8 (0x30 + d)) := by
        simp [List.map_replicate]
      rw [hrep, ← List.map_append, hpad_digs (9 - k) n hklt]
      have h9 : 9 - k + k = 9 := by omega
      rw [h9]
    · have hk9 : k = 9 := by omega
      simp [hk9]

end

end VerifiedLibraries.Musl.Pure.FmtFp
