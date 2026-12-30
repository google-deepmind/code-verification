/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpRoundTail
import VerifiedLibraries.Musl.Proofs.Pure.SnprintfDecimal

/-!
# Shared Foundation for Decimal-Float Emission (`Snprintf.ZigFmtFpEmitBase`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AsmCore Arm64.Process AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Pure.FmtFp

/-! ## 1. Public Boundary Definitions (`bFloatEmitEntry`, `coreFpEmitArgs`, `fmtFpPadWrap`) -/

/-- Entry block of Phase 5 (`b302`, `off=0x15e0`: post-`%g` length & emission phase). -/
@[expose] public def bFloatEmitEntry : BlockId := 302

/-- Exact 14-value argument list for `b302` (`[x0, x21, x23, x25, x27, x29, v8, x19, x28, x20, x22, x11, x26, x24]`). -/
@[expose] public def coreFpEmitArgs (tVal : BitVec 64) (cnt : Nat) (fAddr sPtr x27Init fp : BitVec 64)
    (v8 : BitVec 128) (zPtr rPtr aPtr pVal altVal wVal eVal : BitVec 64) : List Val :=
  [Val.int .w64 tVal, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 x27Init, Val.int .w64 fp, Val.v128 v8,
   Val.int .w64 zPtr, Val.int .w64 rPtr, Val.int .w64 aPtr,
   Val.int .w64 pVal, Val.int .w64 altVal, Val.int .w64 wVal, Val.int .w64 eVal]

/-- Width/flag padding wrapper matching `fmtFpDecBytes` lines 315–320. -/
@[expose] public def fmtFpPadWrap (w fl : BitVec 32) (pref body : List (BitVec 8)) : List (BitVec 8) :=
  let totalLen : Int := Int.ofNat (pref.length + body.length)
  let padN : Nat := if totalLen < w.toInt then (w.toInt - totalLen).toNat else 0
  let leftSpace := if flPadMask fl == 0#32 then List.replicate padN 0x20#8 else []
  let zeroPad := if flPadMask fl == flZeroPad then List.replicate padN 0x30#8 else []
  let rightSpace := if flPadMask fl == flLeftAdj then List.replicate padN 0x20#8 else []
  leftSpace ++ pref ++ zeroPad ++ body ++ rightSpace

/-! ## 2. Pure Decimal Formatting, Length, & Padding Helpers -/

private theorem natToBaseBytes_go_eq :
    ∀ (fuel v : Nat) (acc : List (BitVec 8)),
      0 < v → v < 2 ^ fuel → v < 10 ^ 20 →
      natToBaseBytes.go 10 fuel v acc = fmtDecDigitsRaw v ++ acc
  | 0, v, _, hv, hlt, _ => by simp at hlt; omega
  | fuel + 1, v, acc, hv, hlt, hv20 => by
    unfold natToBaseBytes.go
    have hlt10 : v % 10 < 10 := Nat.mod_lt _ (by omega)
    simp only [hlt10, ↓reduceIte]
    by_cases hdiv : v / 10 = 0
    · have hv10 : v < 10 := by omega
      have hraw : fmtDecDigitsRaw v = [BitVec.ofNat 8 (48 + v)] := by
        rw [fmtDecDigitsRaw_pos_step hv hv20, hdiv, fmtDecDigitsRaw_zero, List.nil_append,
          Nat.mod_eq_of_lt hv10]
      simp [hdiv, hraw, Nat.mod_eq_of_lt hv10]
    · have hdivPos : 0 < v / 10 := by omega
      have hdivPow : v / 10 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hdiv20 : v / 10 < 10 ^ 20 := by omega
      have hbeq : (v / 10 == 0) = false := by simp [hdiv]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [natToBaseBytes_go_eq fuel (v / 10) _ hdivPos hdivPow hdiv20,
        fmtDecDigitsRaw_pos_step hv hv20, List.append_assoc, List.singleton_append]

private theorem pow2_log2_add2_gt (v : Nat) : v < 2 ^ (Nat.log2 v + 2) := by
  by_cases hv : v = 0
  · subst hv; decide
  · have hlt := Nat.lt_log2_self (n := v)
    have h1 : v < 2 ^ (Nat.log2 v + 1) := by
      exact (Nat.log2_lt hv).mp (Nat.lt_succ_self _)
    have h2 : 2 ^ (Nat.log2 v + 1) ≤ 2 ^ (Nat.log2 v + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem natToBaseBytes_10_pos (v padLen : Nat) (hv : 0 < v) (hv20 : v < 10 ^ 20) :
    natToBaseBytes v 10 padLen =
      (if (fmtDecDigitsRaw v).length < padLen then
        List.replicate (padLen - (fmtDecDigitsRaw v).length) 0x30#8
       else []) ++ fmtDecDigitsRaw v := by
  unfold natToBaseBytes
  simp only [show ¬(10 < 2) by omega, ↓reduceIte]
  rw [natToBaseBytes_go_eq (Nat.log2 v + 2) v [] hv (pow2_log2_add2_gt v) hv20, List.append_nil]

theorem natToBaseBytes_10_zero (padLen : Nat) :
    natToBaseBytes 0 10 padLen =
      (if 1 < padLen then List.replicate (padLen - 1) 0x30#8 else []) ++ [0x30#8] := by
  unfold natToBaseBytes
  simp [natToBaseBytes.go]

theorem fmtDecDigitsRaw_pos_len_ge1 {v : Nat} (hv : 0 < v) (hv20 : v < 10 ^ 20) :
    1 ≤ (fmtDecDigitsRaw v).length := by
  rw [fmtDecDigitsRaw_pos_step hv hv20]; simp

theorem fmtDecDigitsRaw_len_le_of_lt_pow10 :
    ∀ (k v : Nat), v < 10 ^ k → (fmtDecDigitsRaw v).length ≤ k
  | 0, v, hv => by
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0; simp [fmtDecDigitsRaw_zero]
  | k + 1, v, hv => by
    by_cases hv0 : v = 0
    · subst hv0; simp [fmtDecDigitsRaw_zero]
    · have h20 : v < 10 ^ 20 ∨ 20 ≤ k + 1 := by
        by_cases hk : k + 1 ≤ 20
        · left; exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hk)
        · right; omega
      rcases h20 with hv20 | hk20
      · rw [fmtDecDigitsRaw_pos_step (by omega) hv20, List.length_append, List.length_singleton]
        have hdiv : v / 10 < 10 ^ k := by
          rw [Nat.pow_succ] at hv; omega
        have ih := fmtDecDigitsRaw_len_le_of_lt_pow10 k (v / 10) hdiv
        omega
      · have hle := fmtDecDigitsRaw_length_le v
        omega

theorem fmtU32MinDigits_pos {v : Nat} (hv : 0 < v) (hlt : v < BASE) :
    fmtU32MinDigits v = fmtDecDigitsRaw v := by
  unfold fmtU32MinDigits
  have hne : (v == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hv20 : v < 10 ^ 20 := by dsimp [BASE] at hlt; omega
  rw [natToBaseBytes_10_pos v 1 hv hv20]
  have hge := fmtDecDigitsRaw_pos_len_ge1 hv hv20
  simp [show ¬((fmtDecDigitsRaw v).length < 1) by omega]

theorem fmtU32MinDigits_zero : fmtU32MinDigits 0 = [0x30#8] := rfl

theorem fmtU32Pad9Digits_zero : fmtU32Pad9Digits 0 = List.replicate 9 0x30#8 := by
  unfold fmtU32Pad9Digits
  rw [natToBaseBytes_10_zero]
  decide

theorem fmtU32Pad9Digits_pos {v : Nat} (hv : 0 < v) (hlt : v < BASE) :
    fmtU32Pad9Digits v =
      List.replicate (9 - (fmtDecDigitsRaw v).length) 0x30#8 ++ fmtDecDigitsRaw v := by
  unfold fmtU32Pad9Digits
  have hv20 : v < 10 ^ 20 := by dsimp [BASE] at hlt; omega
  rw [natToBaseBytes_10_pos v 9 hv hv20]
  have hle : (fmtDecDigitsRaw v).length ≤ 9 :=
    fmtDecDigitsRaw_len_le_of_lt_pow10 9 v (by dsimp [BASE] at hlt; omega)
  by_cases hlt9 : (fmtDecDigitsRaw v).length < 9
  · simp [hlt9]
  · have heq9 : (fmtDecDigitsRaw v).length = 9 := by omega
    simp [heq9]

theorem fmtU32Pad9Digits_length {v : Nat} (hlt : v < BASE) :
    (fmtU32Pad9Digits v).length = 9 := by
  rw [fmtU32Pad9Digits_eq v hlt, List.length_map, natToDecDigitsFixed_length]

private theorem fmtU32MinDigits_length_pos {v : Nat} (hv : 0 < v) (hlt : v < BASE) :
    (fmtU32MinDigits v).length = floorLog10Limb v + 1 := by
  rw [fmtU32MinDigits_eq v hv hlt, List.length_map, natToDecDigitsFixed_length]

theorem fmtU32MinDigits_length_bounds {v : Nat} (hlt : v < BASE) :
    1 ≤ (fmtU32MinDigits v).length ∧ (fmtU32MinDigits v).length ≤ 9 := by
  by_cases hv : v = 0
  · subst hv; simp [fmtU32MinDigits_zero]
  · rw [fmtU32MinDigits_pos (by omega) hlt]
    exact ⟨fmtDecDigitsRaw_pos_len_ge1 (by omega) (by dsimp [BASE] at hlt; omega),
      fmtDecDigitsRaw_len_le_of_lt_pow10 9 v (by dsimp [BASE] at hlt; omega)⟩

theorem fmtFpExpStr_length_bounds (t' : BitVec 32) (e : Int) (he : e.natAbs < 2 ^ 31) :
    4 ≤ (fmtFpExpStr t' e).length ∧ (fmtFpExpStr t' e).length ≤ 12 := by
  unfold fmtFpExpStr
  simp only [List.length_append, List.length_cons, List.length_nil]
  have habs : (if e < 0 then (-e).toNat else e.toNat) = e.natAbs := by split <;> omega
  rw [habs]
  by_cases h0 : e.natAbs = 0
  · rw [h0, natToBaseBytes_10_zero]; simp
  · have hv20 : e.natAbs < 10 ^ 20 := by omega
    rw [natToBaseBytes_10_pos e.natAbs 2 (by omega) hv20]
    have hge := fmtDecDigitsRaw_pos_len_ge1 (by omega) hv20
    have hle := fmtDecDigitsRaw_len_le_of_lt_pow10 10 e.natAbs (by omega)
    split <;> simp <;> omega

private theorem emitFrac_length (rem : Nat) (ls : List (BitVec 32))
    (hlt : ∀ l ∈ ls, l.toNat < BASE) :
    (fmtFpBodyF.emitFrac rem ls).length = rem := by
  induction ls generalizing rem with
  | nil => simp [fmtFpBodyF.emitFrac]
  | cons l ls ih =>
    unfold fmtFpBodyF.emitFrac
    by_cases h0 : rem = 0
    · subst h0; simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hl : l.toNat < BASE := hlt l (by simp)
      have hds : (fmtU32Pad9Digits l.toNat).length = 9 := fmtU32Pad9Digits_length hl
      by_cases hle : rem ≤ 9
      · simp [hle, hds]
      · simp only [hle, ↓reduceIte, List.length_append, hds]
        rw [ih (rem - 9) (fun x hx => hlt x (by simp [hx]))]; omega

private theorem emitRest_length (rem : Nat) (ls : List (BitVec 32))
    (hlt : ∀ l ∈ ls, l.toNat < BASE) :
    (fmtFpBodyE.emitRest rem ls).length = rem := by
  induction ls generalizing rem with
  | nil => simp [fmtFpBodyE.emitRest]
  | cons l ls ih =>
    unfold fmtFpBodyE.emitRest
    by_cases h0 : rem = 0
    · subst h0; simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hl : l.toNat < BASE := hlt l (by simp)
      have hds : (fmtU32Pad9Digits l.toNat).length = 9 := fmtU32Pad9Digits_length hl
      by_cases hle : rem ≤ 9
      · simp [hle, hds]
      · simp only [hle, ↓reduceIte, List.length_append, hds]
        rw [ih (rem - 9) (fun x hx => hlt x (by simp [hx]))]; omega

theorem fmtFpBodyE_length (p : Nat) (fl t' : BitVec 32) (e : Int)
    (limbs : List (BitVec 32)) (hlt : LimbsLtBase limbs) :
    (fmtFpBodyE p fl t' e limbs).length =
      1 + (if p = 0 ∧ (fl &&& flAltForm) = 0#32 then 0 else 1 + p) +
        (fmtFpExpStr t' e).length := by
  unfold fmtFpBodyE
  have hEffLt : ∀ l ∈ (if limbs.isEmpty then [0#32] else limbs), l.toNat < BASE := by
    intro l hl
    split at hl
    · simp only [List.mem_singleton] at hl; subst hl; dsimp [BASE]; omega
    · exact hlt l hl
  have hDropLt : ∀ l ∈ (if limbs.isEmpty then [0#32] else limbs).drop 1, l.toNat < BASE :=
    fun l hl => hEffLt l (List.mem_of_mem_drop hl)
  simp only [List.length_append, List.length_singleton]
  by_cases hno : p = 0 ∧ (fl &&& flAltForm) = 0#32
  · simp [hno]
  · have hcond : (p == 0 && (fl &&& flAltForm) == 0#32) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hp : p = 0
      · right; intro hfl; exact hno ⟨hp, hfl⟩
      · left; exact hp
    simp only [hno, ↓reduceIte, hcond, Bool.false_eq_true, List.length_append, List.length_singleton]
    generalize hEff : (if limbs.isEmpty then [0#32] else limbs) = effLimbs at hDropLt ⊢
    split
    · rename_i hle; rw [List.length_take, Nat.min_eq_left hle]
    · rename_i hgt
      simp only [List.length_append]
      rw [emitRest_length _ _ hDropLt]; omega

private theorem list_flatMap_length_eq {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem list_sum_replicate (n k : Nat) : (List.replicate n k).sum = n * k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem emitFrac_replicate_zero : ∀ (rem k : Nat),
    fmtFpBodyF.emitFrac rem (List.replicate k 0#32) = List.replicate rem 0x30#8
  | rem, 0 => by
    unfold fmtFpBodyF.emitFrac
    rfl
  | rem, k + 1 => by
    rw [List.replicate_succ]
    unfold fmtFpBodyF.emitFrac
    by_cases h0 : rem = 0
    · subst h0; rfl
    · simp only [show (rem == 0) = false by simp [h0], Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.zero_mod, fmtU32Pad9Digits_zero]
      by_cases hle : rem ≤ 9
      · simp only [hle, ↓reduceIte]
        rw [List.take_replicate, Nat.min_eq_left hle]
      · simp only [hle, ↓reduceIte, emitFrac_replicate_zero (rem - 9) k]
        apply List.ext_getElem (by simp; omega)
        intro i hi1 _
        simp only [List.getElem_append, List.length_replicate, List.getElem_replicate]
        split <;> rfl

theorem fmtFpBodyF_length (rIdx aIdx p : Nat) (fl : BitVec 32) (e : Int)
    (limbs : List (BitVec 32)) (hlt : LimbsLtBase limbs)
    (hE : (limbs = [] → rIdx ≤ aIdx ∧ e ≤ 0) ∧
          (∀ l0 rest, limbs = l0 :: rest → 0 < l0.toNat ∧ e = fmtFpCalcE aIdx rIdx limbs)) :
    (fmtFpBodyF rIdx aIdx p fl limbs).length =
      1 + (if e < 0 then 0 else e.toNat) +
        (if p = 0 ∧ (fl &&& flAltForm) = 0#32 then 0 else 1 + p) := by
  unfold fmtFpBodyF
  have hFracLt : ∀ l ∈ (if rIdx + 1 < aIdx + limbs.length then
      (List.range (aIdx + limbs.length - (rIdx + 1))).map fun off =>
        let idx := rIdx + 1 + off
        if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
      else []), l.toNat < BASE := by
    intro l hl
    split at hl
    · simp only [List.mem_map, List.mem_range] at hl
      rcases hl with ⟨off, hoff, rfl⟩
      split
      · rename_i hge
        have hidx : rIdx + 1 + off - aIdx < limbs.length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact hlt _ (List.getElem_mem hidx)
      · dsimp [BASE]; omega
    · simp at hl
  have hIntLen :
      ((List.range (rIdx + 1 - min aIdx rIdx)).flatMap fun off =>
        let idx := min aIdx rIdx + off
        let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
        if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v).length =
      1 + (if e < 0 then 0 else e.toNat) := by
    cases limbs with
    | nil =>
      obtain ⟨hle, heLe⟩ := hE.1 rfl
      have hmin : min aIdx rIdx = rIdx := Nat.min_eq_right hle
      have hite : (if e < 0 then 0 else e.toNat) = 0 := by split <;> omega
      simp [hmin, hite, fmtU32MinDigits_zero]
    | cons l0 rest =>
      obtain ⟨hl0Pos, rfl⟩ := hE.2 l0 rest rfl
      have hl0Lt : l0.toNat < BASE := hlt l0 (by simp)
      by_cases hAR : aIdx ≤ rIdx
      · have hmin : min aIdx rIdx = aIdx := Nat.min_eq_left hAR
        have hcnt : rIdx + 1 - min aIdx rIdx = 1 + (rIdx - aIdx) := by omega
        rw [hcnt, List.range_add, List.flatMap_append, List.length_append]
        have h0 : ((List.range 1).flatMap fun off =>
            let idx := min aIdx rIdx + off
            let v := if idx ≥ aIdx && idx < aIdx + (l0 :: rest).length then ((l0 :: rest).getD (idx - aIdx) 0#32).toNat else 0
            if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v).length =
            floorLog10Limb l0.toNat + 1 := by
          simp only [List.range_one, List.flatMap_singleton, Nat.add_zero, hmin, ge_iff_le,
            Nat.le_refl, decide_true, List.length_cons, Bool.true_and, Nat.sub_self,
            List.getD_cons_zero, beq_self_eq_true, ↓reduceIte]
          have hlt1 : aIdx < aIdx + (rest.length + 1) := by omega
          simp only [hlt1, decide_true, ↓reduceIte]
          exact fmtU32MinDigits_length_pos hl0Pos hl0Lt
        have hrest : (((List.range (rIdx - aIdx)).map (1 + ·)).flatMap fun off =>
            let idx := min aIdx rIdx + off
            let v := if idx ≥ aIdx && idx < aIdx + (l0 :: rest).length then ((l0 :: rest).getD (idx - aIdx) 0#32).toNat else 0
            if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v).length =
            9 * (rIdx - aIdx) := by
          rw [list_flatMap_length_eq, List.map_map]
          have hmap : List.map ((fun off =>
              (let idx := min aIdx rIdx + off
               let v := if idx ≥ aIdx && idx < aIdx + (l0 :: rest).length then ((l0 :: rest).getD (idx - aIdx) 0#32).toNat else 0
               if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v).length) ∘ (1 + ·))
              (List.range (rIdx - aIdx)) = List.replicate (rIdx - aIdx) 9 := by
            apply List.ext_getElem (by simp)
            intro i hi _
            simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
              List.getElem_replicate, show (1 + i == 0) = false by simp, Bool.false_eq_true, ↓reduceIte]
            apply fmtU32Pad9Digits_length
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              have hidx : min aIdx rIdx + (1 + i) - aIdx < (l0 :: rest).length := by omega
              simp only [List.getD, List.getElem?_eq_getElem hidx, Option.getD_some]
              exact hlt _ (List.getElem_mem hidx)
            · dsimp [BASE]; omega
          rw [hmap, list_sum_replicate, Nat.mul_comm]
        rw [h0, hrest]
        unfold fmtFpCalcE
        simp only [Int.ofNat_eq_natCast]
        have heNonneg : ¬ (9 * ((rIdx : Int) - (aIdx : Int)) + (floorLog10Limb l0.toNat : Int) < 0) := by omega
        simp only [heNonneg, ↓reduceIte]
        omega
      · have hmin : min aIdx rIdx = rIdx := Nat.min_eq_right (by omega)
        have hcnt : rIdx + 1 - min aIdx rIdx = 1 := by omega
        rw [hcnt]
        have hlog : floorLog10Limb l0.toNat ≤ 8 := by
          unfold floorLog10Limb
          repeat (first | split | omega)
        have heNeg : fmtFpCalcE aIdx rIdx (l0 :: rest) < 0 := by
          dsimp [fmtFpCalcE]; omega
        simp only [heNeg, ↓reduceIte, List.range_one, List.flatMap_singleton, hmin, Nat.add_zero,
          ge_iff_le, show ¬(aIdx ≤ rIdx) by omega, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, fmtU32MinDigits_zero, List.length_singleton]
  by_cases hno : p = 0 ∧ (fl &&& flAltForm) = 0#32
  · obtain ⟨rfl, hfl⟩ := hno
    simp only [hfl, beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.add_zero]
    exact hIntLen
  · have hcond : (p == 0 && (fl &&& flAltForm) == 0#32) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hp : p = 0
      · right; intro hfl; exact hno ⟨hp, hfl⟩
      · left; exact hp
    simp only [hno, ↓reduceIte, hcond, Bool.false_eq_true, List.length_append, List.length_singleton,
      hIntLen, emitFrac_length _ _ hFracLt]
    omega

private theorem flPadMask_eq_and (fl : BitVec 32) :
    flPadMask fl = fl &&& 0x12000#32 := by
  dsimp [flPadMask]
  rw [BitVec.and_assoc]
  rfl

private theorem bv32_xor_eq_zero_iff (a b : BitVec 32) : a ^^^ b = 0#32 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· ^^^ b) h
    simpa [BitVec.xor_assoc] using h1
  · rintro rfl; simp

private theorem bv32_and_xor (a b c : BitVec 32) :
    (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem flPadMask_xor_zeroPad (fl : BitVec 32) :
    ((fl ^^^ 0x10000#32) &&& 0x12000#32 = 0#32) ↔ (flPadMask fl = flZeroPad) := by
  rw [flPadMask_eq_and, bv32_and_xor]
  change (fl &&& 0x12000#32) ^^^ 0x10000#32 = 0#32 ↔ fl &&& 0x12000#32 = 0x10000#32
  exact bv32_xor_eq_zero_iff _ _

private theorem flPadMask_xor_leftAdj (fl : BitVec 32) :
    ((fl ^^^ 0x2000#32) &&& 0x12000#32 = 0#32) ↔ (flPadMask fl = flLeftAdj) := by
  rw [flPadMask_eq_and, bv32_and_xor]
  change (fl &&& 0x12000#32) ^^^ 0x2000#32 = 0#32 ↔ fl &&& 0x12000#32 = 0x2000#32
  exact bv32_xor_eq_zero_iff _ _

private theorem flPadMask_eq_zero (fl : BitVec 32) :
    (fl &&& 0x12000#32 = 0#32) ↔ (flPadMask fl = 0#32) := by
  rw [flPadMask_eq_and]

theorem bv32_toInt_of_lt {w : BitVec 32} (hw : w.toNat < 2 ^ 31) :
    w.toInt = Int.ofNat w.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * w.toNat < 2 ^ 32 := by omega
  simp [hlt]

theorem fmtFpPadWrap_eq_zigPad (w fl : BitVec 32) (pref body : List (BitVec 8))
    (hw : w.toNat < 2 ^ 31) (hl : pref.length + body.length < 2 ^ 31) :
    let l32 := BitVec.ofNat 32 (pref.length + body.length)
    fmtFpPadWrap w fl pref body =
      List.replicate (zigPadLen w l32 fl) 0x20#8 ++ pref ++
      List.replicate (zigPadLen w l32 (fl ^^^ 0x10000#32)) 0x30#8 ++ body ++
      List.replicate (zigPadLen w l32 (fl ^^^ 0x2000#32)) 0x20#8 := by
  intro l32
  have hwInt : w.toInt = Int.ofNat w.toNat := bv32_toInt_of_lt hw
  have hlNat : l32.toNat = pref.length + body.length := by
    simp only [l32, BitVec.toNat_ofNat]; omega
  unfold fmtFpPadWrap zigPadLen
  simp only [hwInt, hlNat]
  have hpad : (if Int.ofNat (pref.length + body.length) < Int.ofNat w.toNat then
      (Int.ofNat w.toNat - Int.ofNat (pref.length + body.length)).toNat else 0) =
      if w.toNat ≤ pref.length + body.length then 0 else w.toNat - (pref.length + body.length) := by
    simp only [Int.ofNat_eq_natCast]; split <;> split <;> omega
  rw [hpad]
  have h1 : (flPadMask fl == 0#32) = decide (fl &&& 0x12000#32 = 0#32) := by
    apply Bool.eq_iff_iff.mpr; simp [flPadMask_eq_zero]
  have h2 : (flPadMask fl == flZeroPad) = decide ((fl ^^^ 0x10000#32) &&& 0x12000#32 = 0#32) := by
    apply Bool.eq_iff_iff.mpr; simp [flPadMask_xor_zeroPad]
  have h3 : (flPadMask fl == flLeftAdj) = decide ((fl ^^^ 0x2000#32) &&& 0x12000#32 = 0#32) := by
    apply Bool.eq_iff_iff.mpr; simp [flPadMask_xor_leftAdj]
  rw [h1, h2, h3]
  by_cases hc1 : fl &&& 0x12000#32 = 0#32 <;>
  by_cases hc2 : (fl ^^^ 0x10000#32) &&& 0x12000#32 = 0#32 <;>
  by_cases hc3 : (fl ^^^ 0x2000#32) &&& 0x12000#32 = 0#32 <;>
  by_cases hle : w.toNat ≤ pref.length + body.length <;>
  simp [hc1, hc2, hc3, hle]

theorem fmtFpPadWrap_length (w fl : BitVec 32) (pref body : List (BitVec 8))
    (hFl : flPadMask fl ≠ 0x12000#32) (hw : w.toNat < 2 ^ 31) :
    (fmtFpPadWrap w fl pref body).length = max w.toNat (pref.length + body.length) := by
  have hwInt : w.toInt = Int.ofNat w.toNat := bv32_toInt_of_lt hw
  have hCases : flPadMask fl = 0#32 ∨ flPadMask fl = flZeroPad ∨ flPadMask fl = flLeftAdj := by
    rw [flPadMask_eq_and] at hFl ⊢
    dsimp [flZeroPad, flLeftAdj]
    have hb : (fl &&& 0x12000#32) = 0#32 ∨ (fl &&& 0x12000#32) = 0x10000#32 ∨
              (fl &&& 0x12000#32) = 0x2000#32 ∨ (fl &&& 0x12000#32) = 0x12000#32 := by
      have h13 : (fl.getLsbD 13 = false ∨ fl.getLsbD 13 = true) := by cases fl.getLsbD 13 <;> simp
      have h16 : (fl.getLsbD 16 = false ∨ fl.getLsbD 16 = true) := by cases fl.getLsbD 16 <;> simp
      have hOther : ∀ i : Nat, i < 32 → i ≠ 13 → i ≠ 16 →
          (0x12000#32 : BitVec 32).getLsbD i = false ∧
          (0x10000#32 : BitVec 32).getLsbD i = false ∧
          (0x2000#32 : BitVec 32).getLsbD i = false := by
        intro i hlt h1 h2
        have hf : ∀ j : Fin 32, j.val ≠ 13 → j.val ≠ 16 →
            (0x12000#32 : BitVec 32).getLsbD j.val = false ∧
            (0x10000#32 : BitVec 32).getLsbD j.val = false ∧
            (0x2000#32 : BitVec 32).getLsbD j.val = false := by decide
        exact hf ⟨i, hlt⟩ h1 h2
      rcases h13 with h13 | h13 <;> rcases h16 with h16 | h16
      · left; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
        by_cases h1 : i = 13
        · subst h1; rw [h13]; decide
        · by_cases h2 : i = 16
          · subst h2; rw [h16]; decide
          · simp [(hOther i hi h1 h2).1]
      · right; left; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
        by_cases h1 : i = 13
        · subst h1; rw [h13]; decide
        · by_cases h2 : i = 16
          · subst h2; rw [h16]; decide
          · simp [(hOther i hi h1 h2).1, (hOther i hi h1 h2).2.1]
      · right; right; left; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
        by_cases h1 : i = 13
        · subst h1; rw [h13]; decide
        · by_cases h2 : i = 16
          · subst h2; rw [h16]; decide
          · simp [(hOther i hi h1 h2).1, (hOther i hi h1 h2).2.2]
      · right; right; right; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
        by_cases h1 : i = 13
        · subst h1; rw [h13]; decide
        · by_cases h2 : i = 16
          · subst h2; rw [h16]; decide
          · simp [(hOther i hi h1 h2).1]
    rcases hb with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h hFl
  unfold fmtFpPadWrap
  simp only [hwInt, List.length_append]
  rcases hCases with h | h | h
  · rw [h]; simp only [beq_self_eq_true, ↓reduceIte,
      show (0#32 == flZeroPad) = false by decide,
      show (0#32 == flLeftAdj) = false by decide,
      Bool.false_eq_true, List.length_nil, List.length_replicate, Int.ofNat_eq_natCast]; split <;> omega
  · rw [h]; simp only [beq_self_eq_true, ↓reduceIte,
      show (flZeroPad == 0#32) = false by decide,
      show (flZeroPad == flLeftAdj) = false by decide,
      Bool.false_eq_true, List.length_nil, List.length_replicate, Int.ofNat_eq_natCast]; split <;> omega
  · rw [h]; simp only [beq_self_eq_true, ↓reduceIte,
      show (flLeftAdj == 0#32) = false by decide,
      show (flLeftAdj == flZeroPad) = false by decide,
      Bool.false_eq_true, List.length_nil, List.length_replicate, Int.ofNat_eq_natCast]; split <;> omega

/-! ## 3. Spatial Buffer & `BigBufOwn` Read Helpers -/

theorem bv64_add_ofNat_eq (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem uninit_carve_last_byte (base : BitVec 64) (n : Nat) :
    ptsToUninit base (n + 1) ⊢
      ptsToUninit base n ∗ ptsToUninit (base + BitVec.ofNat 64 n) 1 :=
  spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)

theorem ptsTo_prepend_byte (addr : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (ptsTo addr .full [b] ∗ ptsTo (addr + 1#64) .full bs) ⊢ ptsTo addr .full (b :: bs) :=
  AtomSep.ptsTo_coalesce_entails (bs1 := [b]) (bs2 := bs) rfl

theorem ptsTo_reclaim_suffix_buf (base : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) :
    (ptsToUninit base (cap - bs.length) ∗
     ptsTo (base + BitVec.ofNat 64 (cap - bs.length)) .full bs) ⊢
      |==> ptsToUninit base cap := by
  have hDown : ptsTo (base + BitVec.ofNat 64 (cap - bs.length)) .full bs ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (cap - bs.length)) bs.length :=
    AtomSep.stackFrame_ptsTo_to_uninit_len rfl
  refine Entails.trans (sepConj_mono (Entails.refl _) hDown)
    (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  have hm := AtomSep.ptsToUninit_coalesce_entails
    (addr1 := base) (addr2 := base + BitVec.ofNat 64 (cap - bs.length))
    (m := cap - bs.length) (n := bs.length) rfl
  rwa [Nat.sub_add_cancel hle] at hm

/-- Unified read-only focus into `BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs`, covering both
    the active/trailing-zero case (`memLimbs = limbs ++ replicate (zMemIdx - zIdx) 0#32`) and the
    `%f` underflow case (`i < aIdx`, reading the zeroed prefix `[min aIdx rIdx .. aIdx)`). -/
theorem bigBufOwn_read_u32_gen (bigBase : BitVec 64) (rIdx aIdx zIdx zMemIdx i : Nat)
    (limbs memLimbs : List (BitVec 32))
    (hLo : min aIdx rIdx ≤ i)
    (hCase :
      i < aIdx ∨
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
       memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32 ∧
       (i < zMemIdx ∨ (i = aIdx ∧ zMemIdx = aIdx ∧ aIdx < 1844)))) :
    let v : BitVec 32 :=
      if aIdx ≤ i ∧ i < aIdx + limbs.length then limbs.getD (i - aIdx) 0#32 else 0#32
    BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full v ∗
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full v -∗
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) := by
  intro v
  by_cases hiLtA : i < aIdx
  · have hv : v = 0#32 := by simp [v, show ¬(aIdx ≤ i) by omega]
    rw [hv]
    exact bigBufOwn_focus_zero_prefix bigBase rIdx aIdx zMemIdx memLimbs i hLo hiLtA
  · rcases hCase with hFalse | ⟨hzEq, hzLeMem, hMemEq, hiLtZ | ⟨rfl, hzMemEq, haLt⟩⟩
    · exact absurd hFalse hiLtA
    · subst hMemEq
      have hk : i - aIdx < (limbs ++ List.replicate (zMemIdx - zIdx) 0#32).length := by
        simp; omega
      have hElem : (limbs ++ List.replicate (zMemIdx - zIdx) 0#32)[i - aIdx]'hk = v := by
        by_cases hiz : i < aIdx + limbs.length
        · have hk1 : i - aIdx < limbs.length := by omega
          rw [List.getElem_append_left hk1]
          simp [v, show aIdx ≤ i by omega, hiz, List.getD, List.getElem?_eq_getElem hk1]
        · have hk2 : limbs.length ≤ i - aIdx := by omega
          rw [List.getElem_append_right hk2, List.getElem_replicate]
          simp [v, hiz]
      have hF := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx
        (limbs ++ List.replicate (zMemIdx - zIdx) 0#32) (i - aIdx) hk
      rw [show aIdx + (i - aIdx) = i by omega, hElem] at hF
      refine Entails.trans hF (sepConj_mono (Entails.refl _) (sepImp_intro ?_))
      have hSet : (limbs ++ List.replicate (zMemIdx - zIdx) 0#32).set (i - aIdx) v =
          limbs ++ List.replicate (zMemIdx - zIdx) 0#32 := by
        rw [← hElem, List.set_getElem_self]
      refine Entails.trans (sepConj_mono (sepForall_elim _ v) (Entails.refl _)) ?_
      rw [hSet]
      exact sepImp_mp _ _
    · have hzA : zIdx = i := by omega
      have hNil : limbs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil; subst hzA; subst hMemEq
      rw [hzMemEq]
      have hv : v = 0#32 := by simp [v]
      simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
      rw [hv]
      exact bigBufOwn_read_zero_at_empty bigBase rIdx _ haLt

/-- Specialized wrapper for `BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ replicate zPad 0)`. -/
theorem bigBufOwn_read_u32 (bigBase : BitVec 64) (rIdx aIdx zIdx zPad i : Nat)
    (limbs : List (BitVec 32))
    (hLen : limbs.length = zIdx - aIdx) (hAZ : aIdx ≤ zIdx)
    (hLo : min aIdx rIdx ≤ i)
    (hHi : i < zIdx + zPad ∨ (i = aIdx ∧ zIdx = aIdx ∧ zPad = 0 ∧ aIdx < 1844)) :
    let v : BitVec 32 :=
      if aIdx ≤ i ∧ i < zIdx then limbs.getD (i - aIdx) 0#32 else 0#32
    BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full v ∗
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full v -∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) := by
  have hzEq : zIdx = aIdx + limbs.length := by omega
  have hSub : zIdx + zPad - zIdx = zPad := by omega
  have hCase : i < aIdx ∨
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zIdx + zPad ∧
       limbs ++ List.replicate zPad 0#32 = limbs ++ List.replicate (zIdx + zPad - zIdx) 0#32 ∧
       (i < zIdx + zPad ∨ (i = aIdx ∧ zIdx + zPad = aIdx ∧ aIdx < 1844))) := by
    right; refine ⟨hzEq, by omega, by rw [hSub], ?_⟩
    rcases hHi with h1 | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega, h4⟩
  simpa only [← hzEq] using
    bigBufOwn_read_u32_gen bigBase rIdx aIdx zIdx (zIdx + zPad) i limbs
      (limbs ++ List.replicate zPad 0#32) hLo hCase

/-! ## 4. Part 4 (`bFloatEmitEnd = 374` → `bLoop = 1`): Trailing Pad, Reclaim, & Handoff -/

theorem core_fp_emit_end_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt lNat : Nat} {sPtr fp wVal : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {w fl : BitVec 32} {F F' : SepProp}
    (hWVal : wVal.truncate 32 = w)
    (hWLt : w.toNat < 2 ^ 31) (hLLt : lNat < 2 ^ 31)
    (hReclaim : (ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 4 ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn (td || decide (0 < zigPadLen w (BitVec.ofNat 32 lNat) (fl ^^^ 0x2000#32)))
        (acc ++ List.replicate (zigPadLen w (BitVec.ofNat 32 lNat) (fl ^^^ 0x2000#32)) 0x20#8) ∗
       F') ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr (max w.toNat lNat) fp v8')) :
    (sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 lNat) ∗
     F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 fp, Val.v128 v8, Val.int .w64 wVal] := by
  unfold CoreFpWpBlk
  prog_steps_block
  -- Before `Op.call 24 9` (`pad`), reclaim `[ab 0 + 104]` and `[ab 0 + 108]` and apply `hReclaim`.
  have hDown' : (sc.fileOwn td acc ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 lNat) ∗ F) ⊢
      |==> (sc.fileOwn td acc ∗ F') := by
    refine Entails.trans (sepConj_mono (Entails.refl _)
      (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU32_to_uninit _ _)
        (ProofLib.Arm64.V5.bupd_pair (AtomSep.ptsToU32_to_uninit _ _) (bupd_intro _)))) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    refine Entails.trans (bupd_mono (Entails.trans (sepConj_mono (Entails.refl _) hReclaim) (bupd_frame_l _ _))) ?_
    rw [bupd_trans]; exact Entails.refl _
  refine Entails.trans hDown' ?_
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc td acc 0x20#8 w (BitVec.ofNat 32 lNat) (fl ^^^ 0x2000#32)) => _
  · refine ⟨rfl, rfl, ?_, ?_, ?_, hWLt, ?_⟩
    · simp [hWVal]
    · simp
    · simp
    · simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  have hMax :
      BitVec.zeroExtend 64 (if (BitVec.ofNat 32 lNat).slt w = true then w else BitVec.ofNat 32 lNat) =
      BitVec.ofNat 64 (max w.toNat lNat) := by
    simp only [BitVec.slt, bv32_toInt_of_lt hWLt,
      bv32_toInt_of_lt (by simp only [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 lNat).toNat < 2 ^ 31)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lNat < 2 ^ 32), Int.ofNat_eq_natCast]
    by_cases hlt : lNat < w.toNat
    · simp only [show ((lNat : Int) < (w.toNat : Int)) by omega, decide_true, ↓reduceIte,
        Nat.max_eq_left (Nat.le_of_lt hlt)]
      apply BitVec.eq_of_toNat_eq; simp
    · simp only [show ¬((lNat : Int) < (w.toNat : Int)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.max_eq_right (Nat.le_of_not_lt hlt)]
      apply BitVec.eq_of_toNat_eq; simp; omega
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  rw [hWVal, hMax, hMagic]
  exact hLoop _ (by assumption)


theorem bv64_add_sub1 (base : BitVec 64) (a : Nat) (ha : 1 ≤ a) :
    (base + BitVec.ofNat 64 a) + 18446744073709551615#64 = base + BitVec.ofNat 64 (a - 1) := by
  have h : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - 1) + 1#64 := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel ha]
  rw [h, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : (1#64 : BitVec 64) + 18446744073709551615#64 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

theorem umulh_coreMagic10_shr3 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat W.w64.bits ((BitVec.ofNat 64 n).toNat * coreMagic10.toNat / 2 ^ W.w64.bits) >>> 3) =
      BitVec.ofNat 64 (n / 10) := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have h2 : coreMagic10.toNat = 0xcccccccccccccccd := rfl
  change BitVec.ofNat 64 ((BitVec.ofNat 64 n).toNat * coreMagic10.toNat / 2 ^ 64) >>> 3 =
      BitVec.ofNat 64 (n / 10)
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h4 := umulh_div10_64 hn
  have h5 : (n * 0xcccccccccccccccd) / 2 ^ 64 < 2 ^ 64 := by
    have : n * 0xcccccccccccccccd < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hn (by decide)
    exact Nat.div_lt_of_lt_mul this
  rw [Nat.mod_eq_of_lt h5, Nat.mod_eq_of_lt (by omega)]
  simpa using h4

theorem bv32_rem10_or48_trunc8 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.truncate 8 ((BitVec.truncate 32 (BitVec.ofNat 64 n) -
      BitVec.truncate 32 (BitVec.ofNat 64 (n / 10)) * 10#32) ||| 48#32) =
    BitVec.ofNat 8 (48 + n % 10) := by
  have hSub : BitVec.truncate 32 (BitVec.ofNat 64 n) -
      BitVec.truncate 32 (BitVec.ofNat 64 (n / 10)) * 10#32 = BitVec.ofNat 32 (n % 10) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hm1 : n % 2 ^ 64 % 2 ^ 32 = n := by omega
    have hm2 : n / 10 % 2 ^ 64 % 2 ^ 32 = n / 10 := by omega
    have hm3 : n / 10 * 10 < 2 ^ 32 := by omega
    rw [hm1, hm2, Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 32), Nat.mod_eq_of_lt hm3]
    omega
  rw [hSub]
  have hlt10 : n % 10 < 10 := Nat.mod_lt n (by omega)
  generalize n % 10 = d at hlt10
  match d with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | 5 => decide | 6 => decide | 7 => decide | 8 => decide | 9 => decide
  | d + 10 => omega

theorem bv64_ult_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bv64_add_ult_iff (base : BitVec 64) {a b : Nat}
    (ha : base.toNat + a < 2 ^ 64) (hb : base.toNat + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a).ult (base + BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b <;> simp [h] <;> omega

theorem bv64_add_ule_iff (base : BitVec 64) {a b : Nat}
    (ha : base.toNat + a < 2 ^ 64) (hb : base.toNat + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a).ule (base + BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem bv64_add_sub_add (base : BitVec 64) (a b : Nat) (hba : b ≤ a) :
    (base + BitVec.ofNat 64 a) - (base + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  have h : base + BitVec.ofNat 64 a = (base + BitVec.ofNat 64 b) + BitVec.ofNat 64 (a - b) := by
    rw [bv64_add_ofNat_eq, Nat.add_sub_cancel' hba]
  rw [h]; bv_omega

theorem bv64_flag0_check :
    (BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] &&& 32#64 != 0#64) = false := by decide

theorem rodata_dot_byte (symAddr : SymId → BitVec 64) :
    printfCoreFpRodataMem symAddr ⊢ ptsTo (symAddr symDotStr) .discarded [0x2e#8] := by
  unfold printfCoreFpRodataMem
  have hSplit : ptsTo (symAddr symDotStr) .discarded zigDotStrAtom.bytes ⊢
      ptsTo (symAddr symDotStr) .discarded [0x2e#8] ∗
      ptsTo (symAddr symDotStr + 1#64) .discarded [0x00#8] :=
    spatial_ptsTo_carve_prefix rfl rfl rfl (by decide) (by decide)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (symAddr symDotStr) .discarded zigDotStrAtom.bytes ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit (Entails.refl _)) ?_
  exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)


end VerifiedLibraries.Musl.Snprintf.Zig
