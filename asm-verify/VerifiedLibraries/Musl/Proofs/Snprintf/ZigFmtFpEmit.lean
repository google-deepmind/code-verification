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
# Phase 5: Decimal-Float Emission (`b302..b374` → `bLoop`) for Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEmit`)

Verifies the complete emission phase of inlined musl `fmt_fp` inside `zigPrintfCore`
(`b302`, `0x15e0` through `bFloatEmitEnd = 374`, `0x1a88`, returning to `bLoop = 1`, `0x00cc`)
on ProofLib V5 (`MidProg` / `CoreFpWpBlk`):
- Part 1 (`b302..b318`): length/overflow guards, exponent formatting into `ebuf` (`[ab 0 + 415..427)`),
  leading space pad, prefix `__fwritex`, and zero pad.
- Part 2 (`bFloatEmitF = 319 .. b348, b372..b373`): `%f`/`%F` integer limbs, optional `'.'`,
  fractional limbs, and trailing zero pad (`fmtFpBodyF`).
- Part 3 (`bFloatEmitE = 349 .. b371`): `%e`/`%E` leading digit, optional `'.'`, mantissa digits,
  trailing zero pad, and exponent string (`fmtFpBodyE`).
- Part 4 (`bFloatEmitEnd = 374`): trailing space pad, `max(w, l)` return count, `coreMagic10`
  reload, `BigBufOwn` + `FloatFrameActive` reclamation back to `CoreFrameLoop`, and handoff to
  `bLoop`.
-/

set_option autoImplicit false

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

private theorem natToBaseBytes_10_pos (v padLen : Nat) (hv : 0 < v) (hv20 : v < 10 ^ 20) :
    natToBaseBytes v 10 padLen =
      (if (fmtDecDigitsRaw v).length < padLen then
        List.replicate (padLen - (fmtDecDigitsRaw v).length) 0x30#8
       else []) ++ fmtDecDigitsRaw v := by
  unfold natToBaseBytes
  simp only [show ¬(10 < 2) by omega, ↓reduceIte]
  rw [natToBaseBytes_go_eq (Nat.log2 v + 2) v [] hv (pow2_log2_add2_gt v) hv20, List.append_nil]

private theorem natToBaseBytes_10_zero (padLen : Nat) :
    natToBaseBytes 0 10 padLen =
      (if 1 < padLen then List.replicate (padLen - 1) 0x30#8 else []) ++ [0x30#8] := by
  unfold natToBaseBytes
  simp [natToBaseBytes.go]

private theorem fmtDecDigitsRaw_pos_len_ge1 {v : Nat} (hv : 0 < v) (hv20 : v < 10 ^ 20) :
    1 ≤ (fmtDecDigitsRaw v).length := by
  rw [fmtDecDigitsRaw_pos_step hv hv20]; simp

private theorem fmtDecDigitsRaw_len_le_of_lt_pow10 :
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

private theorem fmtU32MinDigits_pos {v : Nat} (hv : 0 < v) (hlt : v < BASE) :
    fmtU32MinDigits v = fmtDecDigitsRaw v := by
  unfold fmtU32MinDigits
  have hne : (v == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hv20 : v < 10 ^ 20 := by dsimp [BASE] at hlt; omega
  rw [natToBaseBytes_10_pos v 1 hv hv20]
  have hge := fmtDecDigitsRaw_pos_len_ge1 hv hv20
  simp [show ¬((fmtDecDigitsRaw v).length < 1) by omega]

private theorem fmtU32MinDigits_zero : fmtU32MinDigits 0 = [0x30#8] := rfl

private theorem fmtU32Pad9Digits_zero : fmtU32Pad9Digits 0 = List.replicate 9 0x30#8 := by
  unfold fmtU32Pad9Digits
  rw [natToBaseBytes_10_zero]
  decide

private theorem fmtU32Pad9Digits_pos {v : Nat} (hv : 0 < v) (hlt : v < BASE) :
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

private theorem fmtU32Pad9Digits_length {v : Nat} (hlt : v < BASE) :
    (fmtU32Pad9Digits v).length = 9 := by
  rw [fmtU32Pad9Digits_eq v hlt, List.length_map, natToDecDigitsFixed_length]

private theorem fmtU32MinDigits_length_pos {v : Nat} (hv : 0 < v) (hlt : v < BASE) :
    (fmtU32MinDigits v).length = floorLog10Limb v + 1 := by
  rw [fmtU32MinDigits_eq v hv hlt, List.length_map, natToDecDigitsFixed_length]

private theorem fmtU32MinDigits_length_bounds {v : Nat} (hlt : v < BASE) :
    1 ≤ (fmtU32MinDigits v).length ∧ (fmtU32MinDigits v).length ≤ 9 := by
  by_cases hv : v = 0
  · subst hv; simp [fmtU32MinDigits_zero]
  · rw [fmtU32MinDigits_pos (by omega) hlt]
    exact ⟨fmtDecDigitsRaw_pos_len_ge1 (by omega) (by dsimp [BASE] at hlt; omega),
      fmtDecDigitsRaw_len_le_of_lt_pow10 9 v (by dsimp [BASE] at hlt; omega)⟩

private theorem fmtFpExpStr_length_bounds (t' : BitVec 32) (e : Int) (he : e.natAbs < 2 ^ 31) :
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

private theorem fmtFpBodyE_length (p : Nat) (fl t' : BitVec 32) (e : Int)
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

private theorem emitFrac_replicate_zero : ∀ (rem k : Nat),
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

private theorem fmtFpBodyF_length (rIdx aIdx p : Nat) (fl : BitVec 32) (e : Int)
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

private theorem bv32_toInt_of_lt {w : BitVec 32} (hw : w.toNat < 2 ^ 31) :
    w.toInt = Int.ofNat w.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * w.toNat < 2 ^ 32 := by omega
  simp [hlt]

private theorem fmtFpPadWrap_eq_zigPad (w fl : BitVec 32) (pref body : List (BitVec 8))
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

private theorem fmtFpPadWrap_length (w fl : BitVec 32) (pref body : List (BitVec 8))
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

private theorem bv64_add_ofNat_eq (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem uninit_carve_last_byte (base : BitVec 64) (n : Nat) :
    ptsToUninit base (n + 1) ⊢
      ptsToUninit base n ∗ ptsToUninit (base + BitVec.ofNat 64 n) 1 :=
  spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)

private theorem ptsTo_prepend_byte (addr : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (ptsTo addr .full [b] ∗ ptsTo (addr + 1#64) .full bs) ⊢ ptsTo addr .full (b :: bs) :=
  AtomSep.ptsTo_coalesce_entails (bs1 := [b]) (bs2 := bs) rfl

private theorem ptsTo_reclaim_suffix_buf (base : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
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
private theorem bigBufOwn_read_u32_gen (bigBase : BitVec 64) (rIdx aIdx zIdx zMemIdx i : Nat)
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
private theorem bigBufOwn_read_u32 (bigBase : BitVec 64) (rIdx aIdx zIdx zPad i : Nat)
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

private theorem core_fp_emit_end_ok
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

/-! ## 5. Part 2 (`bFloatEmitF = 319 .. b348, b372..b373` → `bFloatEmitEnd = 374`): `%f`/`%F` Emit -/

private theorem bv64_add_sub1 (base : BitVec 64) (a : Nat) (ha : 1 ≤ a) :
    (base + BitVec.ofNat 64 a) + 18446744073709551615#64 = base + BitVec.ofNat 64 (a - 1) := by
  have h : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - 1) + 1#64 := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel ha]
  rw [h, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : (1#64 : BitVec 64) + 18446744073709551615#64 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

private theorem umulh_coreMagic10_shr3 {n : Nat} (hn : n < 2 ^ 64) :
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

private theorem bv32_rem10_or48_trunc8 {n : Nat} (hn : n < 2 ^ 32) :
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

private theorem bv64_ult_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_add_ult_iff (base : BitVec 64) {a b : Nat}
    (ha : base.toNat + a < 2 ^ 64) (hb : base.toNat + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a).ult (base + BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b <;> simp [h] <;> omega

private theorem bv64_add_ule_iff (base : BitVec 64) {a b : Nat}
    (ha : base.toNat + a < 2 ^ 64) (hb : base.toNat + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a).ule (base + BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a ≤ b <;> simp [h] <;> omega

private theorem bv64_add_sub_add (base : BitVec 64) (a b : Nat) (hba : b ≤ a) :
    (base + BitVec.ofNat 64 a) - (base + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  have h : base + BitVec.ofNat 64 a = (base + BitVec.ofNat 64 b) + BitVec.ofNat 64 (a - b) := by
    rw [bv64_add_ofNat_eq, Nat.add_sub_cancel' hba]
  rw [h]; bv_omega

private theorem bv64_flag0_check :
    (BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] &&& 32#64 != 0#64) = false := by decide

private theorem rodata_dot_byte (symAddr : SymId → BitVec 64) :
    printfCoreFpRodataMem symAddr ⊢ ptsTo (symAddr symDotStr) .discarded [0x2e#8] := by
  unfold printfCoreFpRodataMem
  have hSplit : ptsTo (symAddr symDotStr) .discarded zigDotStrAtom.bytes ⊢
      ptsTo (symAddr symDotStr) .discarded [0x2e#8] ∗
      ptsTo (symAddr symDotStr + 1#64) .discarded [0x00#8] :=
    spatial_ptsTo_carve_prefix rfl rfl rfl (by decide) (by decide)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (symAddr symDotStr) .discarded zigDotStrAtom.bytes ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit (Entails.refl _)) ?_
  exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)

private theorem b322_fmt_u_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x29 x19 x28 x20 x22 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} :
    ∀ (n : Nat) (accBs : List (BitVec 8)),
      0 < n → n < BASE → (fmtDecDigitsRaw n).length + accBs.length ≤ 9 →
      (hAfter :
        let ds := fmtDecDigitsRaw n ++ accBs
        (ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 323
          [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ds.length)),
           Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 x19, Val.int .w64 (BitVec.ofInt 64 (Int.ofNat ds.length - 10)),
           Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
           Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 x24]) →
      (ptsToUninit (ab 0 + 427#64) (9 - accBs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 322
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - accBs.length)),
         Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 x19, Val.int .w64 (BitVec.ofInt 64 (Int.ofNat accBs.length - 10)),
         Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
         Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 coreMagic10,
         Val.int .w64 x26, Val.int .w64 x24] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro accBs hnPos hnLt hLenLe hAfter
    have hn20 : n < 10 ^ 20 := by dsimp [BASE] at hnLt; omega
    have hPosLen : 1 ≤ (fmtDecDigitsRaw n).length := fmtDecDigitsRaw_pos_len_ge1 hnPos hn20
    have hAccLt9 : accBs.length < 9 := by omega
    have hCarve : ptsToUninit (ab 0 + 427#64) (9 - accBs.length) ⊢
        ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) (9 - (accBs.length + 1))
      rw [show 9 - (accBs.length + 1) + 1 = 9 - accBs.length by omega,
          bv64_add_ofNat_eq, show 427 + (9 - (accBs.length + 1)) = 436 - (accBs.length + 1) by omega] at h1
      exact h1
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) 1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗
        ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ?_
    unfold CoreFpWpBlk
    have hSub1 : (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1)) := by
      rw [bv64_add_sub1 _ _ (by omega), show 436 - accBs.length - 1 = 436 - (accBs.length + 1) by omega]
    have hDiv := umulh_coreMagic10_shr3 (n := n) (by dsimp [BASE] at hnLt; omega)
    have hRem := bv32_rem10_or48_trunc8 (n := n) (by dsimp [BASE] at hnLt; omega)
    have hX8 : BitVec.ofInt 64 (Int.ofNat accBs.length - 10) + 1#64 =
        BitVec.ofInt 64 (Int.ofNat (accBs.length + 1) - 10) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofInt 64 1 from rfl, ← BitVec.ofInt_add]
      congr 1; simp only [Int.ofNat_eq_natCast]; omega
    prog_enter
    prog_pure_n 18
    prog_steps_block
    rw [hDiv, hRem, hSub1, hX8]
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗
         ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ⊢
        (ptsToUninit (ab 0 + 427#64) (9 - (BitVec.ofNat 8 (48 + n % 10) :: accBs).length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - (BitVec.ofNat 8 (48 + n % 10) :: accBs).length)) .full
           (BitVec.ofNat 8 (48 + n % 10) :: accBs) ∗ F) := by
      have hAdj : (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) + 1#64 =
          ab 0 + BitVec.ofNat 64 (436 - accBs.length) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq,
            show 436 - (accBs.length + 1) + 1 = 436 - accBs.length by omega]
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full) (bs1 := [BitVec.ofNat 8 (48 + n % 10)]) (bs2 := accBs) hAdj
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs) ∗
          ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ?_
      refine Entails.trans (sepConj_mono hC (Entails.refl _)) ?_
      simp only [List.length_cons, List.singleton_append]
      sep_perm
    refine Entails.trans hMerge ?_
    have hUlt : (9#64 : BitVec 64).ult (BitVec.ofNat 64 n) = decide (9 < n) :=
      bv64_ult_of_lt (by decide) (by dsimp [BASE] at hnLt; omega)
    rw [hUlt]
    by_cases hgt9 : 9 < n
    · simp only [hgt9, decide_true, ↓reduceIte]
      have hStep : fmtDecDigitsRaw n ++ accBs =
          fmtDecDigitsRaw (n / 10) ++ (BitVec.ofNat 8 (48 + n % 10) :: accBs) := by
        rw [fmtDecDigitsRaw_pos_step hnPos hn20, List.append_assoc, List.singleton_append]
      have hLenStep : (fmtDecDigitsRaw (n / 10)).length + (BitVec.ofNat 8 (48 + n % 10) :: accBs).length ≤ 9 := by
        have hEq := congrArg List.length hStep
        simp only [List.length_append] at hEq; omega
      have hRec := ih (n / 10) (by omega) (BitVec.ofNat 8 (48 + n % 10) :: accBs)
        (by omega) (by dsimp [BASE] at hnLt ⊢; omega) hLenStep (by simpa [hStep] using hAfter)
      simpa [List.length_cons] using hRec
    · simp only [hgt9, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hStep : fmtDecDigitsRaw n ++ accBs = BitVec.ofNat 8 (48 + n % 10) :: accBs := by
        rw [fmtDecDigitsRaw_pos_step hnPos hn20, show n / 10 = 0 by omega,
          fmtDecDigitsRaw_zero, List.nil_append, List.singleton_append]
      simpa [hStep, List.length_cons] using hAfter

private theorem b327_zero_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x27 x29 x19 x28 x20 x22 x12 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64) :
    ∀ (k : Nat) (accBs : List (BitVec 8)),
      accBs.length + k = 9 → 1 ≤ k →
      (hAfter :
        (ptsTo (ab 0 + 427#64) .full (List.replicate k 0x30#8 ++ accBs) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 331
          [Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
           Val.int .w64 x27, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 x19, Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
           Val.int .w64 (ab 0 + 427#64), Val.int .w64 x12, Val.int .w64 x26, Val.int .w64 x24]) →
      (ptsToUninit (ab 0 + 427#64) k ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full accBs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 327
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 + k)),
         Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
         Val.int .w64 x27, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 x19, Val.int .w64 48#64,
         Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
         Val.int .w64 (ab 0 + 427#64), Val.int .w64 x12, Val.int .w64 x26, Val.int .w64 x24] := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro accBs hSum _ hAfter
    have hCarve : ptsToUninit (ab 0 + 427#64) (k + 1) ⊢
        ptsToUninit (ab 0 + 427#64) k ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (427 + k)) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) k
      rwa [bv64_add_ofNat_eq] at h1
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (427 + k)) 1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs ∗
        ptsToUninit (ab 0 + 427#64) k ∗ F) ?_
    unfold CoreFpWpBlk
    have hSub1 : (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (427 + k) := by
      rw [bv64_add_sub1 _ _ (by omega), show 427 + (k + 1) - 1 = 427 + k by omega]
    prog_enter
    prog_pure_n 4
    rw [hSub1]
    prog_steps_block
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full [0x30#8] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs ∗
         ptsToUninit (ab 0 + 427#64) k ∗ F) ⊢
        (ptsToUninit (ab 0 + 427#64) k ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full (0x30#8 :: accBs) ∗ F) := by
      have hAdj : (ab 0 + BitVec.ofNat 64 (427 + k)) + 1#64 =
          ab 0 + BitVec.ofNat 64 (427 + (k + 1)) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq, Nat.add_assoc]
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full) (bs1 := [0x30#8]) (bs2 := accBs) hAdj
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full [0x30#8] ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs) ∗
          ptsToUninit (ab 0 + 427#64) k ∗ F) ?_
      refine Entails.trans (sepConj_mono hC (Entails.refl _)) ?_
      simp only [List.singleton_append]
      sep_perm
    refine Entails.trans hMerge ?_
    have hUlt : (ab 0 + 427#64).ult (ab 0 + BitVec.ofNat 64 (427 + k)) = decide (0 < k) := by
      have h := bv64_add_ult_iff (ab 0) (a := 427) (b := 427 + k) (by omega) (by omega)
      rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl, h]
      by_cases hk : 0 < k <;> simp [hk] <;> omega
    rw [hUlt]
    cases k with
    | zero =>
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + 427#64) .full (0x30#8 :: accBs) ∗ F) ∗ ptsToUninit (ab 0 + 427#64) 0) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      simpa [List.replicate_one] using hAfter
    | succ k' =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]
      have hRep : List.replicate (k' + 1) 0x30#8 ++ (0x30#8 :: accBs) =
          List.replicate (k' + 1 + 1) 0x30#8 ++ accBs := by
        rw [List.replicate_succ' (n := k' + 1), List.append_assoc, List.singleton_append]
      exact ih (0x30#8 :: accBs) (by simp; omega) (by omega) (by simpa [hRep] using hAfter)

private theorem coreFpWpBlk_bupd_373
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    (|==> CoreFpWpBlk onExit symAddr sc vc ab post 373 args) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 373 args := by
  haveI : BlockAbsorbsBupd zigPrintfCore_l2 373 false := ⟨by decide⟩
  exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _
    (instElimBupdWpBlockTermProg arm64V4Arch printfCoreProg (printfCoreFpEnvCtx symAddr sc vc) {}
      zigPrintfCore_l2 ab post post (fun o _ => onExit o) 373 args)

/-- Helper: step `b331 → b332 → b333` emitting `[ab 0 + (436 - ds.length) .. ab 0 + 436)` via
    `__fwritex`, reclaiming `buf` `[427..436)` into `|==> ptsToUninit (ab 0 + 427#64) 9`,
    and advancing `dIdx → dIdx + 1`. -/
private theorem b331_f_int_emit_step_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x19 x22 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc ds : List (BitVec 8)} {rIdx dIdx : Nat} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hrLt : rIdx < 1844) (hdLe : dIdx ≤ rIdx) (hDsLe : ds.length ≤ 9)
    (hCont : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let bigBase := ab 0 + 464#64
      if dIdx < rIdx then
        (sc.fileOwn true (acc ++ ds) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         (|==> ptsToUninit (ab 0 + 427#64) 9) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 320
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8',
           Val.int .w64 x19, Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * (dIdx + 1))),
           Val.int .w64 x22, Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 x24]
      else
        (sc.fileOwn true (acc ++ ds) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         (|==> ptsToUninit (ab 0 + 427#64) 9) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 334
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8',
           Val.int .w64 x19, Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * (dIdx + 1))),
           Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 coreMagic10, Val.int .w64 x26]) :
    (sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 331
      [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ds.length)),
       Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
       Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
       Val.int .w64 x19, Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)),
       Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
       Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 x24] := by
  unfold CoreFpWpBlk
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td acc) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc
      (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full td acc ds) => _r0
  · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
    · have hSub := bv64_add_sub_add (ab 0) 436 (436 - ds.length) (by omega)
      rw [show (436#64 : BitVec 64) = BitVec.ofNat 64 436 from rfl, hSub,
          show 436 - (436 - ds.length) = ds.length by omega]
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (436 - ds.length) % 2 ^ 64 = 436 - ds.length := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  prog_steps_block
  prog_steps_block
  have hAdv : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * dIdx)) + 4#64 =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1)) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_ofNat_eq, Nat.mul_add]
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  rw [hAdv, hMagic]
  have hUle : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (dIdx + 1))).ule
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) = decide (dIdx < rIdx) := by
    have hBig : (ab 0 + 464#64).toNat = (ab 0).toNat + 464 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [bv64_add_ule_iff (ab 0 + 464#64) (by omega) (by omega)]
    by_cases h : dIdx < rIdx <;> simp [h] <;> omega
  rw [hUle]
  have hBuf := ptsTo_reclaim_suffix_buf (ab 0 + 427#64) 9 ds hDsLe
  rw [bv64_add_ofNat_eq, show 427 + (9 - ds.length) = 436 - ds.length by omega] at hBuf
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds) ∗
       (sc.fileOwn true (acc ++ ds) ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗ F)) ∗
      ⌜_r0 = BitVec.ofNat 64 ds.length⌝) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans (sepConj_mono hBuf (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn true (acc ++ ds) ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      (|==> ptsToUninit (ab 0 + 427#64) 9) ∗ F) ?_
  by_cases hlt : dIdx < rIdx
  · simp only [hlt, decide_true, ↓reduceIte]; simpa [hlt] using hCont _ (by assumption)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; simpa [hlt] using hCont _ (by assumption)

/-- `%f`/`%F` integer-limb emission loop (`b320..b333` → `b334`), emitting `dIdx .. rIdx`. -/
private theorem b320_f_int_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x22 x26 : BitVec 64}
    {rIdx aIdx zIdx zMemIdx : Nat} {limbs memLimbs : List (BitVec 32)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hrLt : rIdx < 1844) (haLt : aIdx < 1844)
    (hLimbsLt : LimbsLtBase limbs)
    (hEmptyLe : limbs = [] → rIdx ≤ aIdx)
    (hZRelF :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      (limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧ zMemIdx = aIdx + memLimbs.length))
    (hMemCovF : aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx) :
    ∀ (rem : Nat) (dIdx : Nat) (td : Bool) (acc : List (BitVec 8)) (v8 : BitVec 128),
      min aIdx rIdx ≤ dIdx → dIdx + rem = rIdx + 1 → 1 ≤ rem →
      let startIdx := min aIdx rIdx
      let bigBase := ab 0 + 464#64
      let seg : List (BitVec 8) :=
        (List.range rem).flatMap fun off =>
          let idx := dIdx + off
          let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
          if idx == startIdx then fmtU32MinDigits v else fmtU32Pad9Digits v
      (hAfter : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
        (sc.fileOwn true (acc ++ seg) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 334
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8',
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * (rIdx + 1))),
           Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 coreMagic10, Val.int .w64 x26]) →
      (sc.fileOwn td acc ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 320
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
         Val.int .w64 x22, Val.int .w64 coreMagic10, Val.int .w64 x26,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * startIdx))] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ hPos; omega
  | succ rem ih =>
    intro dIdx td acc v8 hdLo hSum _ startIdx bigBase seg hAfter
    -- Absorb `|==> ptsToUninit (ab 0 + 427#64) 9` at `b320`'s leading `.load .w32`!
    unfold CoreFpWpBlk
    prog_enter
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
        (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpOpsLoad ..)))
    have hdLe : dIdx ≤ rIdx := by omega
    have hReadCase : dIdx < aIdx ∨
        (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
         memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32 ∧
         (dIdx < zMemIdx ∨ (dIdx = aIdx ∧ zMemIdx = aIdx ∧ aIdx < 1844))) := by
      by_cases hda : dIdx < aIdx
      · exact Or.inl hda
      · right
        have har : aIdx ≤ rIdx := by omega
        rcases hZRelF with ⟨hzEq, hzLeMem, hMemEq⟩ | ⟨_, hrLtZ, hzLeA, _⟩
        · refine ⟨hzEq, hzLeMem, hMemEq, ?_⟩
          by_cases hnil : limbs = []
          · have hra := hEmptyLe hnil
            have hzA : zIdx = aIdx := by subst hnil; simp at hzEq; exact hzEq
            by_cases hzm : zMemIdx = aIdx
            · exact Or.inr ⟨by omega, hzm, haLt⟩
            · exact Or.inl (by omega)
          · exact Or.inl (by have := hMemCovF har hnil; omega)
        · omega
    let v32 : BitVec 32 := if aIdx ≤ dIdx ∧ dIdx < aIdx + limbs.length then limbs.getD (dIdx - aIdx) 0#32 else 0#32
    have hvLt : v32.toNat < BASE := by
      dsimp [v32]
      split
      · rename_i h
        have hk : dIdx - aIdx < limbs.length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact hLimbsLt _ (List.getElem_mem hk)
      · dsimp [BASE]; omega
    have hvEqModel : (if dIdx ≥ aIdx && dIdx < aIdx + limbs.length then (limbs.getD (dIdx - aIdx) 0#32).toNat else 0) =
        v32.toNat := by
      dsimp [v32]
      by_cases h1 : aIdx ≤ dIdx <;> by_cases h2 : dIdx < aIdx + limbs.length <;> simp [h1, h2]
    let ds : List (BitVec 8) := if dIdx == startIdx then fmtU32MinDigits v32.toNat else fmtU32Pad9Digits v32.toNat
    have hDsLe : ds.length ≤ 9 := by
      dsimp [ds]; split
      · exact (fmtU32MinDigits_length_bounds hvLt).2
      · rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9
    have hSegSplit : seg = ds ++
        ((List.range rem).flatMap fun off =>
          let idx := (dIdx + 1) + off
          let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
          if idx == startIdx then fmtU32MinDigits v else fmtU32Pad9Digits v) := by
      dsimp [seg]
      rw [show rem + 1 = 1 + rem by omega, List.range_add, List.flatMap_append,
        List.range_one, List.flatMap_singleton, Nat.add_zero, hvEqModel]
      congr 1
      rw [List.flatMap_map]
      congr 1; funext off
      simp only [show dIdx + (1 + off) = dIdx + 1 + off by omega]
    -- Focus slot `dIdx` in `BigBufOwn`, load `v32`, and immediately unfocus.
    have hFocus := bigBufOwn_read_u32_gen bigBase rIdx aIdx zIdx zMemIdx dIdx limbs memLimbs hdLo hReadCase
    refine Entails.trans (by sep_perm : _ ⊢
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
        (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
    refine Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 ∗
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
         sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
    prog_steps_block
    -- Unfocus `BigBufOwn` right after the load!
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
         ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32) ∗
        sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗ F) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    -- Shared continuation from `b331` after `ds` is written into `[ab 0 + (436 - ds.length) .. 436)`.
    have hTo331 :
        (sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 331
          [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ds.length)),
           Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
           Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 coreMagic10, Val.int .w64 x26,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * startIdx))] := by
      refine b331_f_int_emit_step_ok hab hBigNoWrap hrLt hdLe hDsLe (fun v8' hv8' => ?_)
      cases rem with
      | zero =>
        have hNotLt : ¬(dIdx < rIdx) := by omega
        simp only [hNotLt, ↓reduceIte]
        have hEqR : dIdx + 1 = rIdx + 1 := by omega
        have hSeg1 : seg = ds := by simp [hSegSplit]
        simpa [hEqR, hSeg1] using hAfter v8' hv8'
      | succ rem' =>
        have hLt : dIdx < rIdx := by omega
        simp only [hLt, ↓reduceIte]
        refine ih (dIdx + 1) true (acc ++ ds) v8' (by omega) (by omega) (by omega) (fun v8'' hv8'' => ?_)
        have hApp : acc ++ ds ++
            ((List.range (rem' + 1)).flatMap fun off =>
              let idx := dIdx + 1 + off
              let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
              if idx == startIdx then fmtU32MinDigits v else fmtU32Pad9Digits v) = acc ++ seg := by
          rw [List.append_assoc, ← hSegSplit]
        rw [hApp]; exact hAfter v8'' (hv8''.trans hv8')
    have hBigNat : bigBase.toNat = (ab 0).toNat + 464 := by
      simp only [bigBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hEqStart : (bigBase + BitVec.ofNat 64 (4 * dIdx) == bigBase + BitVec.ofNat 64 (4 * startIdx)) =
        decide (dIdx = startIdx) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        have h2 : (4 * dIdx) % 2 ^ 64 = 4 * dIdx := by omega
        have h3 : (4 * startIdx) % 2 ^ 64 = 4 * startIdx := by omega
        rw [h2, h3, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · rintro rfl; rfl
    by_cases hv0 : v32 = 0#32
    · -- `v32 = 0`: jumps to `b326`.
      simp only [hv0, beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hEqStart]
      by_cases hds0 : dIdx = startIdx
      · -- `dIdx = startIdx` (`b330`): write `'0'` at `ab 0 + 435`.
        simp only [hds0, decide_true, ↓reduceIte]
        have hDsEq : ds = [0x30#8] := by simp [ds, hds0, hv0, fmtU32MinDigits_zero]
        have hCarve : ptsToUninit (ab 0 + 427#64) 9 ⊢
            ptsToUninit (ab 0 + 427#64) 8 ∗ ptsToUninit (ab 0 + 435#64) 1 := by
          have h1 := uninit_carve_last_byte (ab 0 + 427#64) 8
          rwa [bv64_add_ofNat_eq] at h1
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 427#64) 9 ∗
            (BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
             sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗ F)) ?_
        refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 435#64) 1 ∗
            ptsToUninit (ab 0 + 427#64) 8 ∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
            sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗ F) ?_
        prog_steps_block
        have hDsLen1 : ds.length = 1 := by rw [hDsEq]; rfl
        have hEnc : Val.encodeLE MemW.w8 (Val.int W.w8 48#8) = [0x30#8] := rfl
        rw [hEnc]
        refine Entails.trans ?_ (by simpa [hDsEq, hDsLen1, hds0] using hTo331)
        sep_perm
      · -- `dIdx ≠ startIdx` (`b327`): write 9 `'0'`s into `[ab 0 + 427 .. 436)`.
        simp only [hds0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hDsEq : ds = List.replicate 9 0x30#8 := by
          simp [ds, show (dIdx == startIdx) = false by simp [hds0], hv0, fmtU32Pad9Digits_zero]
        have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 (427 + 9)) .full ([] : List (BitVec 8)) = emp := by
          simp [ptsTo_nil]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 427#64) 9 ∗
            (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
        refine Entails.trans ?_ (b327_zero_pad_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
          (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x27 := 10#64)
          (x29 := x29) (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx))
          (x28 := bigBase + BitVec.ofNat 64 (4 * rIdx))
          (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
          (x22 := x22) (x12 := coreMagic10) (x26 := x26)
          (x24 := bigBase + BitVec.ofNat 64 (4 * startIdx)) (v8 := v8)
          (F := sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
                BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
          hab 9 [] (by simp) (by omega) ?_)
        · rw [hEmp]; sep_perm
        · rw [List.append_nil]
          have hDsLen9 : ds.length = 9 := by rw [hDsEq]; simp
          refine Entails.trans (by sep_perm : _ ⊢
              sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              emp ∗ ptsTo (ab 0 + 427#64) .full (List.replicate 9 0x30#8) ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
          simpa [hDsEq, AtomSep.ptsToUninit_zero] using hTo331
    · -- `v32 ≠ 0`: `b321 → b322` (`b322_fmt_u_loop_ok`) → `b323`.
      have hvPos : 0 < v32.toNat :=
        Nat.pos_of_ne_zero (fun h => hv0 (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hBeq0 : (v32 == 0#32) = false := by simp [hv0]
      simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hV64 : BitVec.zeroExtend 64 v32 = BitVec.ofNat 64 v32.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have hLenRawLe : (fmtDecDigitsRaw v32.toNat).length ≤ 9 :=
        fmtDecDigitsRaw_len_le_of_lt_pow10 9 v32.toNat (by dsimp [BASE] at hvLt; omega)
      have hLenRawGe : 1 ≤ (fmtDecDigitsRaw v32.toNat).length :=
        fmtDecDigitsRaw_pos_len_ge1 hvPos (by dsimp [BASE] at hvLt; omega)
      rw [hV64]
      have hNeg10 : (18446744073709551606#64 : BitVec 64) = BitVec.ofInt 64 (Int.ofNat ([] : List (BitVec 8)).length - 10) := rfl
      rw [hNeg10]
      refine Entails.trans ?_ (b322_fmt_u_loop_ok (onExit := onExit) (symAddr := symAddr)
        (sc := sc) (vc := vc) (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25)
        (x29 := x29) (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx))
        (x28 := bigBase + BitVec.ofNat 64 (4 * rIdx))
        (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
        (x22 := x22) (x26 := x26) (x24 := bigBase + BitVec.ofNat 64 (4 * startIdx)) (v8 := v8)
        (F := sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
        v32.toNat [] hvPos hvLt (by simp; omega) ?_)
      · have hEmp : (ptsTo (ab 0 + BitVec.ofNat 64 436) .full ([] : List (BitVec 8))) = emp := by
          simp [ptsTo_nil]
        simp only [List.length_nil, Nat.sub_zero, hEmp]
        sep_perm
      · -- At `b323` with `raw = fmtDecDigitsRaw v32.toNat`.
        simp only [List.append_nil]
        generalize hRaw : fmtDecDigitsRaw v32.toNat = raw at hLenRawLe hLenRawGe ⊢
        prog_steps_block
        rw [hEqStart]
        by_cases hds0 : dIdx = startIdx
        · -- `dIdx = startIdx` (`b329`): `cmn x8, #10` (`raw.length ≠ 0`) → `b331`!
          simp only [hds0, decide_true, ↓reduceIte]
          prog_steps_block
          have h10 : BitVec.ofInt 64 (Int.ofNat raw.length - 10) + 10#64 = BitVec.ofNat 64 raw.length := by
            rw [show (10#64 : BitVec 64) = BitVec.ofInt 64 10 from rfl, ← BitVec.ofInt_add]
            simp only [Int.sub_add_cancel]; rfl
          have hNe0 : (BitVec.ofNat 64 raw.length != 0#64) = true := by
            simp only [bne_iff_ne]
            intro h; have h2 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at h2; omega
          rw [h10, hNe0]
          simp only [↓reduceIte]
          have hDsEq : ds = raw := by rw [← hRaw]; simp [ds, hds0, fmtU32MinDigits_pos hvPos hvLt]
          refine Entails.trans (by sep_perm : _ ⊢
              sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              ptsToUninit (ab 0 + 427#64) (9 - raw.length) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (436 - raw.length)) .full raw ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
          simpa [hDsEq, hds0] using hTo331
        · -- `dIdx ≠ startIdx` (`b324`): check `2 ≤ 10 - raw.length` (`raw.length < 9`).
          simp only [hds0, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hNeg : 0#64 - BitVec.ofInt 64 (Int.ofNat raw.length - 10) =
              BitVec.ofNat 64 (10 - raw.length) := by
            have hSum : BitVec.ofInt 64 (Int.ofNat raw.length - 10) + BitVec.ofNat 64 (10 - raw.length) = 0#64 := by
              rw [show BitVec.ofNat 64 (10 - raw.length) = BitVec.ofInt 64 (Int.ofNat (10 - raw.length)) from rfl,
                ← BitVec.ofInt_add]
              have hz : Int.ofNat raw.length - 10 + Int.ofNat (10 - raw.length) = 0 := by
                simp only [Int.ofNat_eq_natCast]; omega
              rw [hz]; rfl
            bv_omega
          rw [hNeg]
          have hSle : (2#64 : BitVec 64).sle (BitVec.ofNat 64 (10 - raw.length)) = decide (raw.length < 9) := by
            simp only [BitVec.sle]
            have h1 : (BitVec.ofNat 64 (10 - raw.length)).toInt = Int.ofNat (10 - raw.length) := by
              rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
            have h2 : (2#64 : BitVec 64).toInt = 2 := rfl
            rw [h1, h2]; simp only [Int.ofNat_eq_natCast]
            by_cases h9 : raw.length < 9 <;> simp [h9] <;> omega
          rw [hSle]
          have hDsEq : ds = List.replicate (9 - raw.length) 0x30#8 ++ raw := by
            rw [← hRaw]
            simp [ds, show (dIdx == startIdx) = false by simp [hds0], fmtU32Pad9Digits_pos hvPos hvLt]
          by_cases h9 : raw.length < 9
          · -- `raw.length < 9`: `b327` zero-pads `9 - raw.length` zeros!
            simp only [h9, decide_true, ↓reduceIte]
            rw [show 436 - raw.length = 427 + (9 - raw.length) by omega]
            refine b327_zero_pad_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
              (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x27 := 10#64)
              (x29 := x29) (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx))
              (x28 := bigBase + BitVec.ofNat 64 (4 * rIdx))
              (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
              (x22 := x22) (x12 := coreMagic10) (x26 := x26)
              (x24 := bigBase + BitVec.ofNat 64 (4 * startIdx)) (v8 := v8)
              (F := sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
                    BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
              hab (9 - raw.length) raw (by omega) (by omega) ?_
            have hDsLen9 : ds.length = 9 := by rw [hDsEq]; simp; omega
            refine Entails.trans (by sep_perm : _ ⊢
                sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
                emp ∗ ptsTo (ab 0 + 427#64) .full (List.replicate (9 - raw.length) 0x30#8 ++ raw) ∗
                BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
            simpa [← hDsEq, hDsLen9, AtomSep.ptsToUninit_zero] using hTo331
          · -- `raw.length = 9`: `b325 → b331` directly!
            simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hEq9 : raw.length = 9 := by omega
            have hDs9 : ds = raw := by simp [hDsEq, hEq9]
            refine Entails.trans (by sep_perm : _ ⊢
                sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
                ptsToUninit (ab 0 + 427#64) (9 - raw.length) ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (436 - raw.length)) .full raw ∗
                BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
            simpa [hDs9] using hTo331

private theorem b341_fmt_u_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x29 x19 x20 x22 x26 : BitVec 64} {v8 : BitVec 128} {F : SepProp} :
    ∀ (n : Nat) (accBs : List (BitVec 8)),
      0 < n → n < BASE → (fmtDecDigitsRaw n).length + accBs.length ≤ 9 →
      (hAfter :
        let ds := fmtDecDigitsRaw n ++ accBs
        (ptsToUninit (ab 0 + 427#64) (9 - ds.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - ds.length)) .full ds ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 342
          [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ds.length)),
           Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 x19, Val.int .w64 x20, Val.int .w64 x22,
           Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 9#64]) →
      (ptsToUninit (ab 0 + 427#64) (9 - accBs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 341
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - accBs.length)),
         Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 x19, Val.int .w64 (BitVec.ofNat 64 n),
         Val.int .w64 x20, Val.int .w64 x22,
         Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 9#64] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro accBs hnPos hnLt hLenLe hAfter
    have hn20 : n < 10 ^ 20 := by dsimp [BASE] at hnLt; omega
    have hPosLen : 1 ≤ (fmtDecDigitsRaw n).length := fmtDecDigitsRaw_pos_len_ge1 hnPos hn20
    have hAccLt9 : accBs.length < 9 := by omega
    have hCarve : ptsToUninit (ab 0 + 427#64) (9 - accBs.length) ⊢
        ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) (9 - (accBs.length + 1))
      rw [show 9 - (accBs.length + 1) + 1 = 9 - accBs.length by omega,
          bv64_add_ofNat_eq, show 427 + (9 - (accBs.length + 1)) = 436 - (accBs.length + 1) by omega] at h1
      exact h1
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) 1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗
        ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ?_
    unfold CoreFpWpBlk
    have hSub1 : (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1)) := by
      rw [bv64_add_sub1 _ _ (by omega), show 436 - accBs.length - 1 = 436 - (accBs.length + 1) by omega]
    have hDiv := umulh_coreMagic10_shr3 (n := n) (by dsimp [BASE] at hnLt; omega)
    have hRem := bv32_rem10_or48_trunc8 (n := n) (by dsimp [BASE] at hnLt; omega)
    prog_enter
    prog_pure_n 16
    prog_steps_block
    rw [hDiv, hRem, hSub1]
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs ∗
         ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ⊢
        (ptsToUninit (ab 0 + 427#64) (9 - (BitVec.ofNat 8 (48 + n % 10) :: accBs).length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - (BitVec.ofNat 8 (48 + n % 10) :: accBs).length)) .full
           (BitVec.ofNat 8 (48 + n % 10) :: accBs) ∗ F) := by
      have hAdj : (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) + 1#64 =
          ab 0 + BitVec.ofNat 64 (436 - accBs.length) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq,
            show 436 - (accBs.length + 1) + 1 = 436 - accBs.length by omega]
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full) (bs1 := [BitVec.ofNat 8 (48 + n % 10)]) (bs2 := accBs) hAdj
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBs.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBs.length)) .full accBs) ∗
          ptsToUninit (ab 0 + 427#64) (9 - (accBs.length + 1)) ∗ F) ?_
      refine Entails.trans (sepConj_mono hC (Entails.refl _)) ?_
      simp only [List.length_cons, List.singleton_append]; sep_perm
    refine Entails.trans hMerge ?_
    have hUlt : (9#64 : BitVec 64).ult (BitVec.ofNat 64 n) = decide (9 < n) :=
      bv64_ult_of_lt (by decide) (by dsimp [BASE] at hnLt; omega)
    rw [hUlt]
    by_cases hgt9 : 9 < n
    · simp only [hgt9, decide_true, ↓reduceIte]
      have hStep : fmtDecDigitsRaw n ++ accBs =
          fmtDecDigitsRaw (n / 10) ++ (BitVec.ofNat 8 (48 + n % 10) :: accBs) := by
        rw [fmtDecDigitsRaw_pos_step hnPos hn20, List.append_assoc, List.singleton_append]
      have hLenStep : (fmtDecDigitsRaw (n / 10)).length + (BitVec.ofNat 8 (48 + n % 10) :: accBs).length ≤ 9 := by
        have hEq := congrArg List.length hStep
        simp only [List.length_append] at hEq; omega
      have hRec := ih (n / 10) (by omega) (BitVec.ofNat 8 (48 + n % 10) :: accBs)
        (by omega) (by dsimp [BASE] at hnLt ⊢; omega) hLenStep (by simpa [hStep] using hAfter)
      simpa [List.length_cons] using hRec
    · simp only [hgt9, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hStep : fmtDecDigitsRaw n ++ accBs = BitVec.ofNat 8 (48 + n % 10) :: accBs := by
        rw [fmtDecDigitsRaw_pos_step hnPos hn20, show n / 10 = 0 by omega,
          fmtDecDigitsRaw_zero, List.nil_append, List.singleton_append]
      simpa [hStep, List.length_cons] using hAfter

private theorem b343_zero_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x29 x19 x20 x22 x26 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64) :
    ∀ (k : Nat) (accBs : List (BitVec 8)),
      accBs.length + k = 9 → 1 ≤ k →
      (hAfter :
        (ptsTo (ab 0 + 427#64) .full (List.replicate k 0x30#8 ++ accBs) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 344
          [Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 x19, Val.int .w64 x20, Val.int .w64 x22,
           Val.int .w64 (ab 0 + 427#64), Val.int .w64 coreMagic10,
           Val.int .w64 x26, Val.int .w64 9#64]) →
      (ptsToUninit (ab 0 + 427#64) k ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full accBs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 343
        [Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 + k)),
         Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 x19, Val.int .w64 x20, Val.int .w64 x22,
         Val.int .w64 (ab 0 + 427#64), Val.int .w64 48#64,
         Val.int .w64 coreMagic10, Val.int .w64 x26, Val.int .w64 9#64] := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro accBs hSum _ hAfter
    have hCarve : ptsToUninit (ab 0 + 427#64) (k + 1) ⊢
        ptsToUninit (ab 0 + 427#64) k ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (427 + k)) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) k
      rwa [bv64_add_ofNat_eq] at h1
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (427 + k)) 1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs ∗
        ptsToUninit (ab 0 + 427#64) k ∗ F) ?_
    unfold CoreFpWpBlk
    have hSub1 : (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (427 + k) := by
      rw [bv64_add_sub1 _ _ (by omega), show 427 + (k + 1) - 1 = 427 + k by omega]
    prog_enter
    prog_pure_n 4
    rw [hSub1]
    prog_steps_block
    have hMerge :
        (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full [0x30#8] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs ∗
         ptsToUninit (ab 0 + 427#64) k ∗ F) ⊢
        (ptsToUninit (ab 0 + 427#64) k ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full (0x30#8 :: accBs) ∗ F) := by
      have hAdj : (ab 0 + BitVec.ofNat 64 (427 + k)) + 1#64 =
          ab 0 + BitVec.ofNat 64 (427 + (k + 1)) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq, Nat.add_assoc]
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full) (bs1 := [0x30#8]) (bs2 := accBs) hAdj
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full [0x30#8] ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k + 1))) .full accBs) ∗
          ptsToUninit (ab 0 + 427#64) k ∗ F) ?_
      refine Entails.trans (sepConj_mono hC (Entails.refl _)) ?_
      simp only [List.singleton_append]; sep_perm
    refine Entails.trans hMerge ?_
    have hUlt : (ab 0 + 427#64).ult (ab 0 + BitVec.ofNat 64 (427 + k)) = decide (0 < k) := by
      have h := bv64_add_ult_iff (ab 0) (a := 427) (b := 427 + k) (by omega) (by omega)
      rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl, h]
      by_cases hk : 0 < k <;> simp [hk] <;> omega
    rw [hUlt]
    cases k with
    | zero =>
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + 427#64) .full (0x30#8 :: accBs) ∗ F) ∗ ptsToUninit (ab 0 + 427#64) 0) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      simpa [List.replicate_one] using hAfter
    | succ k' =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]
      have hRep : List.replicate (k' + 1) 0x30#8 ++ (0x30#8 :: accBs) =
          List.replicate (k' + 1 + 1) 0x30#8 ++ accBs := by
        rw [List.replicate_succ' (n := k' + 1), List.append_assoc, List.singleton_append]
      exact ih (0x30#8 :: accBs) (by simp; omega) (by omega) (by simpa [hRep] using hAfter)

/-- Helper: `b373` trailing `'0'` pad (`pad(f, '0', w8 + 9, 9, 0)`) → `bFloatEmitEnd = 374`. -/
private theorem b373_f_trail_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x8 x26 : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {w8Plus9 : Nat} {F : SepProp}
    (hW8 : x8.truncate 32 + 9#32 = BitVec.ofNat 32 w8Plus9)
    (hLt : w8Plus9 < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn (td || decide (0 < (w8Plus9 - 9)))
        (acc ++ List.replicate (w8Plus9 - 9) 0x30#8) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 x29, Val.v128 v8', Val.int .w64 x26]) :
    (sc.fileOwn td acc ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 373
      [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
       Val.int .w64 x29, Val.v128 v8, Val.int .w64 x8, Val.int .w64 x26] := by
  unfold CoreFpWpBlk
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc td acc 0x30#8
      (BitVec.ofNat 32 w8Plus9) 9#32 0#32) => _
  · refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, by decide⟩
    · simpa using hW8
    · simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  have hPadLen : zigPadLen (BitVec.ofNat 32 w8Plus9) 9#32 0#32 = w8Plus9 - 9 := by
    unfold zigPadLen
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w8Plus9 < 2 ^ 32)]
    have h0 : (0#32 &&& 0x12000#32) = 0#32 := rfl
    rw [h0]; by_cases h : w8Plus9 ≤ 9 <;> simp [h] <;> omega
  change sc.fileOwn (td || decide (0 < zigPadLen (BitVec.ofNat 32 w8Plus9) 9#32 0#32))
      (acc ++ List.replicate (zigPadLen (BitVec.ofNat 32 w8Plus9) 9#32 0#32) 0x30#8) ∗ F ⊢ _
  rw [hPadLen]
  exact hEnd _ (by assumption)

/-- `%f`/`%F` fractional-limb emission loop (`b339..b348` → `b373` → `b374`). -/
private theorem b339_f_frac_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x26 : BitVec 64}
    {rIdx aIdx zIdx zMemIdx : Nat} {limbs memLimbs : List (BitVec 32)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hzLt : zIdx ≤ 1844) (hLimbsLt : LimbsLtBase limbs)
    (hZRelF :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      (limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧ zMemIdx = aIdx + memLimbs.length)) :
    ∀ (rem : Nat) (dIdx pRem : Nat) (pRemVal : BitVec 64) (td : Bool) (acc : List (BitVec 8)) (v8 : BitVec 128),
      pRemVal.truncate 32 = BitVec.ofNat 32 pRem →
      rIdx + 1 ≤ dIdx → dIdx + rem = zIdx → 1 ≤ rem → 1 ≤ pRem → pRem + 9 < 2 ^ 31 →
      let bigBase := ab 0 + 464#64
      let fracTail : List (BitVec 32) :=
        (List.range rem).map fun off =>
          let idx := dIdx + off
          if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
      (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
        (sc.fileOwn true (acc ++ fmtFpBodyF.emitFrac pRem fracTail) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 x29, Val.v128 v8', Val.int .w64 x26]) →
      (sc.fileOwn td acc ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 339
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
         Val.int .w64 pRemVal,
         Val.int .w64 (ab 0 + 427#64), Val.int .w64 coreMagic10,
         Val.int .w64 x26, Val.int .w64 9#64] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ hPos; omega
  | succ rem ih =>
    intro dIdx pRem pRemVal td acc v8 hPRem hdLo hSum _ hpPos hpLt bigBase fracTail hEnd
    unfold CoreFpWpBlk
    prog_enter
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
        (sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpOpsLoad ..)))
    have hdLoMin : min aIdx rIdx ≤ dIdx := by omega
    have hdLtZ : dIdx < zIdx := by omega
    have hReadCase : dIdx < aIdx ∨
        (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
         memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32 ∧
         (dIdx < zMemIdx ∨ (dIdx = aIdx ∧ zMemIdx = aIdx ∧ aIdx < 1844))) := by
      by_cases hda : dIdx < aIdx
      · exact Or.inl hda
      · right
        rcases hZRelF with ⟨hzEq, hzLeMem, hMemEq⟩ | ⟨_, _, hzLeA, _⟩
        · exact ⟨hzEq, hzLeMem, hMemEq, Or.inl (by omega)⟩
        · omega
    let v32 : BitVec 32 := if aIdx ≤ dIdx ∧ dIdx < aIdx + limbs.length then limbs.getD (dIdx - aIdx) 0#32 else 0#32
    have hvLt : v32.toNat < BASE := by
      dsimp [v32]; split
      · rename_i h
        have hk : dIdx - aIdx < limbs.length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact hLimbsLt _ (List.getElem_mem hk)
      · dsimp [BASE]; omega
    have hFracCons : fracTail = v32 ::
        ((List.range rem).map fun off =>
          let idx := dIdx + 1 + off
          if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32) := by
      dsimp [fracTail]
      rw [show rem + 1 = 1 + rem by omega, List.range_add, List.map_append, List.range_one,
        List.map_singleton, List.singleton_append, Nat.add_zero]
      congr 1
      · dsimp [v32]
        by_cases hda : aIdx ≤ dIdx
        · rcases hZRelF with ⟨hzEq, _, _⟩ | ⟨_, _, hzLeA, _⟩
          · simp [hda, show dIdx < aIdx + limbs.length by omega]
          · omega
        · simp [hda]
      · rw [List.map_map]; congr 1; funext off
        dsimp only [Function.comp_apply]; rw [show dIdx + (1 + off) = dIdx + 1 + off by omega]
    let ds := fmtU32Pad9Digits v32.toNat
    have hDsLen : ds.length = 9 := fmtU32Pad9Digits_length hvLt
    have hFocus := bigBufOwn_read_u32_gen bigBase rIdx aIdx zIdx zMemIdx dIdx limbs memLimbs hdLoMin hReadCase
    refine Entails.trans (by sep_perm : _ ⊢
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
        (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
    refine Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 ∗
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
         sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
         ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32) ∗
        sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗ F) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    -- Shared continuation from `b344`: emit `ds.take (min pRem 9)`, reclaim `buf`, advance `dIdx` & `pRem`.
    have hTo344 :
        (ptsTo (ab 0 + 427#64) .full ds ∗
         sc.fileOwn td acc ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 344
          [Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 10#64, Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
           Val.int .w64 pRemVal,
           Val.int .w64 (ab 0 + 427#64), Val.int .w64 coreMagic10,
           Val.int .w64 x26, Val.int .w64 9#64] := by
      unfold CoreFpWpBlk
      refine Entails.trans (by sep_perm : _ ⊢
          sc.fileOwn td acc ∗ ptsTo (ab 0 + 427#64) .full ds ∗
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
      refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td acc) (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo sc.fAddr .full [0#8] ∗
          ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗
           ptsTo (ab 0 + 427#64) .full ds ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗ ptsTo sc.fAddr .full [0#8]) ∗
          ptsTo (ab 0 + 427#64) .full ds ∗
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      let takeN := min pRem 9
      have hTakeLen : (ds.take takeN).length = takeN := by rw [List.length_take, hDsLen]; omega
      have hSplitDs : ptsTo (ab 0 + 427#64) .full ds ⊢
          ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
          ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN) :=
        spatial_ptsTo_carve_prefix rfl rfl rfl (by omega) rfl
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (ab 0 + 427#64) .full ds ∗
          (sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
      refine Entails.trans (sepConj_mono hSplitDs (Entails.refl _)) ?_
      have hMinSel : BitVec.zeroExtend 64
          (if (BitVec.truncate 32 pRemVal).ult 9#32 = true
           then BitVec.truncate 32 pRemVal else 9#32) =
          BitVec.ofNat 64 takeN := by
        rw [hPRem]
        have hUlt : (BitVec.ofNat 32 pRem).ult 9#32 = decide (pRem < 9) := by
          simp only [BitVec.ult, BitVec.toNat_ofNat]
          have hm : pRem % 2 ^ 32 = pRem := by omega
          rw [hm]
        rw [hUlt]; dsimp [takeN]
        by_cases h : pRem < 9
        · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h)]
          apply BitVec.eq_of_toNat_eq; simp; omega
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_lt h)]
          rfl
      prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc (ab 0 + 427#64) .full td acc (ds.take takeN)) => _r0
      · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
        · rw [hMinSel, hTakeLen]
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      prog_steps_block
      prog_steps_block
      -- Reclaim `ds.take takeN ∗ ds.drop takeN` back to `|==> ptsToUninit (ab 0 + 427#64) 9`.
      have hRec :
          ((⌜_r0 = BitVec.ofNat 64 (ds.take takeN).length⌝ ∗
            ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗ sc.fileOwn true (acc ++ ds.take takeN)) ∗
           ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN) ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
          (sc.fileOwn true (acc ++ ds.take takeN) ∗
           (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) := by
        have hJoin : (ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
            ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN)) ⊢
            ptsTo (ab 0 + 427#64) .full ds := by
          have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
            (addr1 := ab 0 + 427#64) (addr2 := ab 0 + 427#64 + BitVec.ofNat 64 takeN)
            (bs1 := ds.take takeN) (bs2 := ds.drop takeN) (by rw [hTakeLen])
          rwa [List.take_append_drop] at hC
        have hDown : ptsTo (ab 0 + 427#64) .full ds ⊢ |==> ptsToUninit (ab 0 + 427#64) 9 :=
          AtomSep.stackFrame_ptsTo_to_uninit_len hDsLen
        refine Entails.trans (by sep_perm : _ ⊢
            ((ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
              ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN)) ∗
             (sc.fileOwn true (acc ++ ds.take takeN) ∗
              BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ∗
            ⌜_r0 = BitVec.ofNat 64 (ds.take takeN).length⌝) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (sepConj_mono (Entails.trans hJoin hDown) (Entails.refl _)) ?_
        sep_perm
      refine Entails.trans hRec ?_
      have hAdv : (bigBase + BitVec.ofNat 64 (4 * dIdx)) + 4#64 = bigBase + BitVec.ofNat 64 (4 * (dIdx + 1)) := by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, bv64_add_ofNat_eq, Nat.mul_add]
      have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
      have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
      have hUge : (bigBase + BitVec.ofNat 64 (4 * zIdx)).ule (bigBase + BitVec.ofNat 64 (4 * (dIdx + 1))) =
          decide (rem = 0) := by
        rw [bv64_add_ule_iff bigBase (by omega) (by omega)]
        by_cases h0 : rem = 0 <;> simp [h0] <;> omega
      rw [hAdv, hMagic, hUge]
      cases rem with
      | zero =>
        simp only [↓reduceIte, decide_true]
        refine Entails.trans (by sep_perm : _ ⊢
            (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
            (sc.fileOwn true (acc ++ ds.take takeN) ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
        refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_373)
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true (acc ++ ds.take takeN) ∗
            (ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
        refine b373_f_trail_pad_ok (w8Plus9 := pRem) ?_ (by omega) ?_
        · simp only [bv32_trunc_zext64, hPRem]; bv_omega
        · intro v8' hv8'
          have hEmit : fmtFpBodyF.emitFrac pRem fracTail =
              ds.take takeN ++ List.replicate (pRem - 9) 0x30#8 := by
            rw [hFracCons]; unfold fmtFpBodyF.emitFrac
            simp only [show (pRem == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
              List.range_zero, List.map_nil]
            dsimp [ds, takeN]
            by_cases hle : pRem ≤ 9
            · simp [hle, show pRem - 9 = 0 by omega, Nat.min_eq_left hle]
            · simp only [hle, ↓reduceIte, fmtFpBodyF.emitFrac, Nat.min_eq_right (by omega : 9 ≤ pRem)]
              rw [List.take_of_length_le (by rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9)]
          rw [List.append_assoc, ← hEmit]
          simpa using hEnd v8' (hv8'.trans (by assumption))
      | succ rem' =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hSlt : (9#32 : BitVec 32).slt (BitVec.truncate 32 pRemVal) = decide (9 < pRem) := by
          rw [hPRem]; simp only [BitVec.slt,
            bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 pRem).toNat < 2 ^ 31)]
          have h9 : (9#32 : BitVec 32).toInt = 9 := rfl
          rw [h9]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pRem < 2 ^ 32), Int.ofNat_eq_natCast]
          by_cases h : 9 < pRem <;> simp [h] <;> omega
        rw [hSlt]
        by_cases hgt9 : 9 < pRem
        · simp only [hgt9, decide_true, ↓reduceIte]
          refine ih (dIdx + 1) (pRem - 9) (BitVec.zeroExtend 64 (BitVec.truncate 32 pRemVal - 9#32))
            true (acc ++ ds.take takeN) _ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) ?_
          · simp only [bv32_trunc_zext64, hPRem]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
          intro v8' hv8'
          have hEmit : fmtFpBodyF.emitFrac pRem fracTail =
              ds.take takeN ++ fmtFpBodyF.emitFrac (pRem - 9)
                ((List.range (rem' + 1)).map fun off =>
                  let idx := dIdx + 1 + off
                  if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32) := by
            rw [hFracCons]
            have hStep : ∀ tail, fmtFpBodyF.emitFrac pRem (v32 :: tail) =
                fmtU32Pad9Digits v32.toNat ++ fmtFpBodyF.emitFrac (pRem - 9) tail := fun tail => by
              simp only [fmtFpBodyF.emitFrac, show (pRem == 0) = false by simp; omega,
                Bool.false_eq_true, show ¬(pRem ≤ 9) by omega, ↓reduceIte]
            rw [hStep]
            dsimp [ds, takeN]
            rw [Nat.min_eq_right (by omega : 9 ≤ pRem),
                List.take_of_length_le (by rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9)]
          rw [List.append_assoc, ← hEmit]
          exact hEnd v8' (hv8'.trans (by assumption))
        · simp only [hgt9, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          refine Entails.trans (by sep_perm : _ ⊢
              (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
              (sc.fileOwn true (acc ++ ds.take takeN) ∗
               BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
          refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_373)
          refine Entails.trans (by sep_perm : _ ⊢
              sc.fileOwn true (acc ++ ds.take takeN) ∗
              (ptsToUninit (ab 0 + 427#64) 9 ∗
               BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
          refine b373_f_trail_pad_ok (w8Plus9 := pRem) ?_ (by omega) ?_
          · simp only [bv32_trunc_zext64, hPRem]; bv_omega
          · intro v8' hv8'
            have hEmit : fmtFpBodyF.emitFrac pRem fracTail = ds.take takeN := by
              rw [hFracCons]; unfold fmtFpBodyF.emitFrac
              simp only [show (pRem == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
                show pRem ≤ 9 by omega]
              dsimp [ds, takeN]; rw [Nat.min_eq_left (by omega : pRem ≤ 9)]
            have hSub0 : pRem - 9 = 0 := by omega
            simp only [hSub0, List.replicate_zero, List.append_nil, ← hEmit, Bool.true_or]
            exact hEnd v8' (hv8'.trans (by assumption))
    -- Dispatch `v32 = 0` (`b343` 9 zeros) vs `v32 ≠ 0` (`b340 → b341 → b342 → b343/b344`).
    by_cases hv0 : v32 = 0#32
    · simp only [hv0, beq_self_eq_true, ↓reduceIte]
      have hDsEq : ds = List.replicate 9 0x30#8 := by simp [ds, hv0, fmtU32Pad9Digits_zero]
      have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 (427 + 9)) .full ([] : List (BitVec 8)) = emp := by
        simp [ptsTo_nil]
      refine Entails.trans ?_ (b343_zero_pad_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
        (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x29 := x29)
        (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx)) (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
        (x22 := pRemVal) (x26 := x26) (v8 := v8)
        (F := sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
        hab 9 [] (by simp) (by omega) ?_)
      · rw [hEmp]; sep_perm
      · rw [List.append_nil, ← hDsEq]; exact hTo344
    · have hvPos : 0 < v32.toNat :=
        Nat.pos_of_ne_zero (fun h => hv0 (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hBeq0 : (v32 == 0#32) = false := by simp [hv0]
      simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hV64 : BitVec.zeroExtend 64 v32 = BitVec.ofNat 64 v32.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have hLenRawLe : (fmtDecDigitsRaw v32.toNat).length ≤ 9 :=
        fmtDecDigitsRaw_len_le_of_lt_pow10 9 v32.toNat (by dsimp [BASE] at hvLt; omega)
      have hLenRawGe : 1 ≤ (fmtDecDigitsRaw v32.toNat).length :=
        fmtDecDigitsRaw_pos_len_ge1 hvPos (by dsimp [BASE] at hvLt; omega)
      rw [hV64]
      refine Entails.trans ?_ (b341_fmt_u_loop_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
        (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x29 := x29)
        (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx)) (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
        (x22 := pRemVal) (x26 := x26) (v8 := v8)
        (F := sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
        v32.toNat [] hvPos hvLt (by simp; omega) ?_)
      · have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 436) .full ([] : List (BitVec 8)) = emp := by
          simp [ptsTo_nil]
        simp only [List.length_nil, Nat.sub_zero, hEmp]; sep_perm
      · simp only [List.append_nil]
        generalize hRaw : fmtDecDigitsRaw v32.toNat = raw at hLenRawLe hLenRawGe ⊢
        prog_steps_block
        have hUle : (ab 0 + BitVec.ofNat 64 (436 - raw.length)).ule (ab 0 + 427#64) =
            decide (raw.length = 9) := by
          rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
              bv64_add_ule_iff (ab 0) (by omega) (by omega)]
          by_cases h9 : raw.length = 9 <;> simp [h9] <;> omega
        rw [hUle]
        have hDsEq : ds = List.replicate (9 - raw.length) 0x30#8 ++ raw := by
          rw [← hRaw]; exact fmtU32Pad9Digits_pos hvPos hvLt
        by_cases h9 : raw.length = 9
        · simp only [h9, decide_true, ↓reduceIte]
          have hDs9 : ds = raw := by simp [hDsEq, h9]
          refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo (ab 0 + 427#64) .full raw ∗ sc.fileOwn td acc ∗
               BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ∗
              ptsToUninit (ab 0 + 427#64) 0) ?_
          refine Entails.trans (sepConj_elim_left _ _) ?_
          simpa [hDs9] using hTo344
        · simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [show 436 - raw.length = 427 + (9 - raw.length) by omega]
          refine b343_zero_pad_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
            (ab := ab) (post := post) (x21 := x21) (x23 := sc.fAddr) (x25 := x25) (x29 := x29)
            (x19 := bigBase + BitVec.ofNat 64 (4 * zIdx)) (x20 := bigBase + BitVec.ofNat 64 (4 * dIdx))
            (x22 := pRemVal) (x26 := x26) (v8 := v8)
            (F := sc.fileOwn td acc ∗ BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)
            hab (9 - raw.length) raw (by omega) (by omega) ?_
          rw [← hDsEq]; exact hTo344

/-- Complete Part 2 (`bFloatEmitF = 319 .. b348, b372..b373` → `bFloatEmitEnd = 374`):
    emits exact `fmtFpBodyF rIdx aIdx p' fl limbs` to `sc.fileOwn`. -/
private theorem core_fp_emit_f_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zMemIdx : Nat} {sPtr fp pVal wVal : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl : BitVec 32}
    {limbs memLimbs : List (BitVec 32)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hrLt : rIdx < 1844) (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844)
    (hLimbsLt : LimbsLtBase limbs)
    (hEmptyLe : limbs = [] → rIdx ≤ aIdx)
    (hZRelF :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      (limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧ zMemIdx = aIdx + memLimbs.length))
    (hMemCovF : aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)
    (hPVal : pVal.truncate 32 = BitVec.ofNat 32 p') (hPLt : p' + 9 < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true (acc ++ fmtFpBodyF rIdx aIdx p' fl limbs) ∗
       ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) :
    (printfCoreFpRodataMem symAddr ∗
     sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitF
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 wVal] := by
  let bigBase := ab 0 + 464#64
  have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
  unfold CoreFpWpBlk
  prog_steps_block
  have hMinSel :
      (if (bigBase + BitVec.ofNat 64 (4 * rIdx)).ult (bigBase + BitVec.ofNat 64 (4 * aIdx)) = true
       then bigBase + BitVec.ofNat 64 (4 * rIdx)
       else bigBase + BitVec.ofNat 64 (4 * aIdx)) =
      bigBase + BitVec.ofNat 64 (4 * min aIdx rIdx) := by
    rw [bv64_add_ult_iff bigBase (by omega) (by omega)]
    by_cases h : rIdx < aIdx
    · simp only [show 4 * rIdx < 4 * aIdx by omega, decide_true, ↓reduceIte,
        Nat.min_eq_right (Nat.le_of_lt h)]
    · simp only [show ¬(4 * rIdx < 4 * aIdx) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.min_eq_left (Nat.le_of_not_lt h)]
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  change _ ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 320 _
  rw [hMinSel, hMagic]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 427#64) 9 ∗
      (sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
       (printfCoreFpRodataMem symAddr ∗
        ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F))) ?_
  refine Entails.trans (sepConj_mono (bupd_intro _) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn td acc ∗ ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
      BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
      (printfCoreFpRodataMem symAddr ∗
       ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F)) ?_
  refine b320_f_int_loop_ok hab hBigNoWrap hrLt haLt hLimbsLt hEmptyLe hZRelF hMemCovF
    (rIdx + 1 - min aIdx rIdx) (min aIdx rIdx) td acc v8 (Nat.le_refl _) (by omega) (by omega) ?_
  intro v8_1 hv8_1
  let intBytes : List (BitVec 8) :=
    (List.range (rIdx + 1 - min aIdx rIdx)).flatMap fun off =>
      let idx := min aIdx rIdx + off
      let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
      if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v
  have hSegEq :
      ((List.range (rIdx + 1 - min aIdx rIdx)).flatMap fun off =>
        let idx := min aIdx rIdx + off
        let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
        if idx == min aIdx rIdx then fmtU32MinDigits v else fmtU32Pad9Digits v) = intBytes := by
    dsimp [intBytes]; congr 1; funext off
    have hEq : (min aIdx rIdx + off == min aIdx rIdx) = (off == 0) := by
      by_cases h : off = 0
      · simp [h]
      · simp only [beq_eq_false_iff_ne.mpr (show min aIdx rIdx + off ≠ min aIdx rIdx by omega),
          beq_eq_false_iff_ne.mpr h]
    rw [hEq]
  rw [hSegEq]
  -- At `b334`: absorb `|==> ptsToUninit (ab 0 + 427#64) 9` at `b334`'s `.load .w32` (`[ab 0 + 288]`).
  unfold CoreFpWpBlk
  prog_enter
  prog_pure
  refine Entails.trans (by sep_perm : _ ⊢
      (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
      (sc.fileOwn true (acc ++ intBytes) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F)) ?_
  refine Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpOpsLoad ..)))
  prog_steps_block
  -- Helper for `b337` (used on both dot-skipped and dot-emitted paths).
  have hAt337 : ∀ (accMid : List (BitVec 8)) (v8m : BitVec 128),
      (∀ v8' : BitVec 128, v8'.truncate 64 = v8m.truncate 64 →
        let tail : List (BitVec 8) :=
          if p' = 0 then []
          else
            fmtFpBodyF.emitFrac p'
              (if rIdx + 1 < zIdx then
                (List.range (zIdx - (rIdx + 1))).map fun off =>
                  let idx := rIdx + 1 + off
                  if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
               else [])
        (printfCoreFpRodataMem symAddr ∗
         sc.fileOwn true (accMid ++ tail) ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
          [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
           Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) →
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true accMid ∗
       ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 337
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 10#64, Val.int .w64 fp, Val.v128 v8m,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * (rIdx + 1))),
         Val.int .w64 pVal, Val.int .w64 (ab 0 + 427#64),
         Val.int .w64 coreMagic10, Val.int .w64 wVal] := by
    intro accMid v8m hFin
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hPVal]
    have hSlt1 : (BitVec.ofNat 32 p').slt 1#32 = decide (p' = 0) := by
      simp only [BitVec.slt,
        bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 p').toNat < 2 ^ 31)]
      have h1 : (1#32 : BitVec 32).toInt = 1 := rfl
      rw [h1]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p' < 2 ^ 32), Int.ofNat_eq_natCast]
      by_cases h0 : p' = 0 <;> simp [h0] <;> omega
    rw [hSlt1]
    by_cases hp0 : p' = 0
    · simp only [hp0, decide_true, ↓reduceIte]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          sc.fileOwn true accMid ∗
          (printfCoreFpRodataMem symAddr ∗
           ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 0 ||| (fl &&& 8#32)) ∗
           ptsToUninit (ab 0 + 427#64) 9 ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
      refine b373_f_trail_pad_ok (w8Plus9 := 9) (by simp [hPVal, hp0]) (by omega) ?_
      intro v8' hv8'
      refine Entails.trans (by sep_perm : _ ⊢
          printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (accMid ++ []) ∗
          ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 0 ||| (fl &&& 8#32)) ∗
          ptsToUninit (ab 0 + 427#64) 9 ∗
          BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
      simpa [hp0] using hFin v8' hv8'
    · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hUge : (bigBase + BitVec.ofNat 64 (4 * zIdx)).ule (bigBase + BitVec.ofNat 64 (4 * (rIdx + 1))) =
          decide (¬(rIdx + 1 < zIdx)) := by
        rw [bv64_add_ule_iff bigBase (by omega) (by omega)]
        by_cases h : rIdx + 1 < zIdx <;> simp [h] <;> omega
      rw [hUge]
      by_cases hrz : rIdx + 1 < zIdx
      · simp only [hrz, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 427#64) 9 ∗
            (sc.fileOwn true accMid ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
             (printfCoreFpRodataMem symAddr ∗
              ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
              ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F))) ?_
        refine Entails.trans (sepConj_mono (bupd_intro _) (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true accMid ∗ (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
            (printfCoreFpRodataMem symAddr ∗
             ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗ F)) ?_
        refine b339_f_frac_loop_ok hab hBigNoWrap hzLt hLimbsLt hZRelF
          (zIdx - (rIdx + 1)) (rIdx + 1) p' pVal true accMid v8m hPVal
          (Nat.le_refl _) (by omega) (by omega) (by omega) hPLt ?_
        intro v8' hv8'
        refine Entails.trans (by sep_perm : _ ⊢
            printfCoreFpRodataMem symAddr ∗
            sc.fileOwn true (accMid ++ fmtFpBodyF.emitFrac p'
              ((List.range (zIdx - (rIdx + 1))).map fun off =>
                let idx := rIdx + 1 + off
                if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32)) ∗
            ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
            ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
            ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
            ptsToUninit (ab 0 + 427#64) 9 ∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
        simpa [hp0, hrz] using hFin v8' hv8'
      · simp only [hrz, not_false_eq_true, decide_true, ↓reduceIte]
        prog_steps_block
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true accMid ∗
            (printfCoreFpRodataMem symAddr ∗
             ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
        refine b373_f_trail_pad_ok (w8Plus9 := p' + 9) (by simp [hPVal]; bv_omega) (by omega) ?_
        intro v8' hv8'
        have hSub : p' + 9 - 9 = p' := by omega
        rw [hSub]
        refine Entails.trans (by sep_perm : _ ⊢
            printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (accMid ++ List.replicate p' 0x30#8) ∗
            ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
            ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
            ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
            ptsToUninit (ab 0 + 427#64) 9 ∗
            BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
        simpa [hp0, hrz, fmtFpBodyF.emitFrac] using hFin v8' hv8'
  -- Branch on `w15 = (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32`.
  have hOrZero : ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32) = decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    dsimp [flAltForm]
    constructor
    · intro h
      have h1 : BitVec.ofNat 32 p' = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp only [BitVec.getLsbD_zero]; exact this.1
      have h2 : fl &&& 8#32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp only [BitVec.getLsbD_zero]; exact this.2
      have hpz : p' = 0 := by have := congrArg BitVec.toNat h1; simp at this; omega
      exact ⟨hpz, h2⟩
    · rintro ⟨rfl, h2⟩; simp [h2]
  rw [hOrZero]
  by_cases hno : p' = 0 ∧ (fl &&& flAltForm) = 0#32
  · simp only [show decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) = true from decide_eq_true hno, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (acc ++ intBytes) ∗
        ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
    refine hAt337 (acc ++ intBytes) v8_1 ?_
    intro v8' hv8'
    have hBody : fmtFpBodyF rIdx aIdx p' fl limbs = intBytes := by
      unfold fmtFpBodyF; obtain ⟨rfl, hfl⟩ := hno
      simp [hfl, intBytes]
    dsimp only
    rw [show (if p' = 0 then ([] : List (BitVec 8)) else
          fmtFpBodyF.emitFrac p'
            (if rIdx + 1 < zIdx then
              (List.range (zIdx - (rIdx + 1))).map fun off =>
                let idx := rIdx + 1 + off
                if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
             else [])) = [] by simp [hno.1],
      List.append_nil, ← hBody]
    exact hEnd v8' (hv8'.trans hv8_1)
  · simp only [show decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) = false from decide_eq_false hno,
      Bool.false_eq_true, ↓reduceIte]
    -- `b335`: `ldrb w8, [x23]` (= 0) → `b336`: `__fwritex(symDotStr, 1, f)` → `b337`.
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true (acc ++ intBytes) ∗
        (printfCoreFpRodataMem symAddr ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc true (acc ++ intBytes)) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo sc.fAddr .full [0#8] ∗
        ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true (acc ++ intBytes)) ∗
         printfCoreFpRodataMem symAddr ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true (acc ++ intBytes)) ∗ ptsTo sc.fAddr .full [0#8]) ∗
        printfCoreFpRodataMem symAddr ∗
        ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
    -- Duplicate persistent `printfCoreFpRodataMem` and extract `[0x2e#8]`.
    have hDup : printfCoreFpRodataMem symAddr ⊢
        ptsTo (symAddr symDotStr) .discarded [0x2e#8] ∗ printfCoreFpRodataMem symAddr :=
      Entails.trans (by sep_perm : printfCoreFpRodataMem symAddr ⊢
          printfCoreFpRodataMem symAddr ∗ printfCoreFpRodataMem symAddr)
        (sepConj_mono (rodata_dot_byte symAddr) (Entails.refl _))
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗
        (sc.fileOwn true (acc ++ intBytes) ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine Entails.trans (sepConj_mono hDup (Entails.refl _)) ?_
    prog_steps_block
    prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc (symAddr symDotStr) .discarded
        true (acc ++ intBytes) [0x2e#8]) => _r0
    · exact ⟨rfl, rfl, rfl, by decide, by simp; have := (symAddr symDotStr).isLt; omega⟩
    prog_steps_block
    rw [hMagic]
    refine Entails.trans (by sep_perm : _ ⊢
        (printfCoreFpRodataMem symAddr ∗
         sc.fileOwn true (acc ++ intBytes ++ [0x2e#8]) ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F) ∗
        (⌜_r0 = 1#64⌝ ∗ ptsTo (symAddr symDotStr) .discarded [0x2e#8])) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine hAt337 (acc ++ intBytes ++ [0x2e#8]) _ ?_
    intro v8' hv8'
    have hBody : fmtFpBodyF rIdx aIdx p' fl limbs =
        intBytes ++ [0x2e#8] ++
        (if p' = 0 then []
         else fmtFpBodyF.emitFrac p'
          (if rIdx + 1 < zIdx then
            (List.range (zIdx - (rIdx + 1))).map fun off =>
              let idx := rIdx + 1 + off
              if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
           else [])) := by
      unfold fmtFpBodyF
      have hcond : (p' == 0 && (fl &&& flAltForm) == 0#32) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hp : p' = 0
        · right; intro hfl; exact hno ⟨hp, hfl⟩
        · left; exact hp
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, intBytes]
      rcases hZRelF with ⟨hzEq, _, _⟩ | ⟨hNil, _, hzLeA, _⟩
      · rw [← hzEq]
        by_cases hp : p' = 0
        · subst hp; simp only [↓reduceIte]
          cases hL : (if rIdx + 1 < zIdx then
              (List.range (zIdx - (rIdx + 1))).map fun off =>
                let idx := rIdx + 1 + off
                if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
              else []) <;> simp [fmtFpBodyF.emitFrac]
        · simp [hp]
      · subst hNil
        have hMapZero : ∀ (hi : Nat), hi ≤ aIdx →
            (if rIdx + 1 < hi then
              (List.range (hi - (rIdx + 1))).map fun off =>
                let idx := rIdx + 1 + off
                if idx ≥ aIdx then ([] : List (BitVec 32)).getD (idx - aIdx) 0#32 else 0#32
             else []) = List.replicate (hi - (rIdx + 1)) 0#32 := by
          intro hi hle
          by_cases hlt : rIdx + 1 < hi
          · simp only [hlt, ↓reduceIte]
            apply List.ext_getElem (by simp)
            intro i hi1 _
            simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
            have hnot : ¬(rIdx + 1 + i ≥ aIdx) := by simp at hi1; omega
            simp [hnot]
          · simp [hlt, show hi - (rIdx + 1) = 0 by omega]
        simp only [List.length_nil, Nat.add_zero]
        rw [hMapZero aIdx (Nat.le_refl _), hMapZero zIdx hzLeA,
          emitFrac_replicate_zero, emitFrac_replicate_zero]
        by_cases hp : p' = 0
        · subst hp; simp
        · simp [hp]
    dsimp only
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc intBytes, ← hBody]
    exact hEnd v8' ((hv8'.trans (by assumption)).trans hv8_1)

/-! ### Section 6: Part 3 — `%e`/`%E` Body Emit (`bFloatEmitE = 349 .. b371` → `bFloatEmitEnd = 374`) -/

private theorem bigBufOwn_read_e_head (bigBase : BitVec 64)
    (rIdx aIdx zIdx zPad : Nat) (limbs : List (BitVec 32))
    (haLt : aIdx < 1844) (hAZ : aIdx ≤ zIdx) (hLen : limbs.length = zIdx - aIdx) :
    BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (limbs.headD 0#32) ∗
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full (limbs.headD 0#32) -∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) := by
  cases limbs with
  | nil =>
    have hzEq : zIdx = aIdx := by simp at hLen; omega
    rw [hzEq]
    cases zPad with
    | zero =>
      simpa using bigBufOwn_read_zero_at_empty bigBase rIdx aIdx haLt
    | succ zp =>
      have hk : 0 < ([] ++ List.replicate (zp + 1) 0#32).length := by simp
      have hF := bigBufOwn_focus_limb bigBase rIdx aIdx (aIdx + (zp + 1))
        ([] ++ List.replicate (zp + 1) 0#32) 0 hk
      have hElem : (([] ++ List.replicate (zp + 1) 0#32)[0]'hk) = 0#32 := by simp
      have hSet : ([] ++ List.replicate (zp + 1) 0#32).set 0 0#32 = [] ++ List.replicate (zp + 1) 0#32 := by
        simp
      refine Entails.trans hF ?_
      rw [Nat.add_zero, hElem]
      exact sepConj_mono (Entails.refl _) (Entails.trans (sepForall_elim _ 0#32) (by rw [hSet]; exact Entails.refl _))
  | cons l0 rest =>
    have hk : 0 < ((l0 :: rest) ++ List.replicate zPad 0#32).length := by simp
    have hF := bigBufOwn_focus_limb bigBase rIdx aIdx (zIdx + zPad)
      ((l0 :: rest) ++ List.replicate zPad 0#32) 0 hk
    have hElem : (((l0 :: rest) ++ List.replicate zPad 0#32)[0]'hk) = l0 := by simp
    have hSet : ((l0 :: rest) ++ List.replicate zPad 0#32).set 0 l0 =
        (l0 :: rest) ++ List.replicate zPad 0#32 := by simp
    refine Entails.trans hF ?_
    rw [Nat.add_zero, hElem]
    exact sepConj_mono (Entails.refl _) (Entails.trans (sepForall_elim _ l0) (by rw [hSet]; exact Entails.refl _))

private theorem coreFpWpBlk_bupd_349
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    (|==> CoreFpWpBlk onExit symAddr sc vc ab post 349 args) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 349 args := by
  haveI : BlockAbsorbsBupd zigPrintfCore_l2 349 false := ⟨by decide⟩
  exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpBlockTermProg ..)

private theorem coreFpWpBlk_bupd_370
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {args : List Val} :
    (|==> CoreFpWpBlk onExit symAddr sc vc ab post 370 args) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 370 args := by
  haveI : BlockAbsorbsBupd zigPrintfCore_l2 370 false := ⟨by decide⟩
  exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpBlockTermProg ..)

private theorem fmtFpBodyE_emitRest_zero (ls : List (BitVec 32)) :
    fmtFpBodyE.emitRest 0 ls = [] := by
  cases ls <;> simp [fmtFpBodyE.emitRest]

private theorem bv32_bit31_zero_of_lt {x : BitVec 64} {n : Nat}
    (hT : BitVec.truncate 32 x = BitVec.ofNat 32 n) (hLt : n < 2 ^ 31) :
    (x &&& 2147483648#64) = 0#64 := by
  have hmod : x.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat hT
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hi31 : i = 31
  · subst hi31
    have hbit : x.getLsbD 31 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      have htb : x.toNat.testBit 31 = (x.toNat % 2 ^ 32).testBit 31 := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [htb, hmod, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : n / 2 ^ 31 = 0 := by omega
      simp [hdiv]
    rw [hbit, Bool.false_and]
  · have hmask : (2147483648#64 : BitVec 64).getLsbD i = false := by
      rw [show (2147483648#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 31) from rfl, BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm hi31)
    rw [hmask, Bool.and_false]

private theorem bv32_sub_bit31_eq_zero_iff (a b : Nat) (ha : a < 2 ^ 31) (hb : b ≤ 9) :
    ((BitVec.zeroExtend 64 (BitVec.ofNat 32 a - BitVec.ofNat 32 b) &&& 2147483648#64) == 0#64) =
      decide (b ≤ a) := by
  by_cases hba : b ≤ a
  · have hSub : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    have hz : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a - BitVec.ofNat 32 b) &&& 2147483648#64) = 0#64 :=
      bv32_bit31_zero_of_lt (by rw [bv32_trunc_zext64, hSub]) (by omega)
    simp [hba, hz]
  · have hBit31 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a - BitVec.ofNat 32 b) &&& 2147483648#64).getLsbD 31 = true := by
      rw [BitVec.getLsbD_and]
      have hm : (2147483648#64 : BitVec 64).getLsbD 31 = true := by decide
      rw [hm, Bool.and_true, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
        BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hv : (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 = 2 ^ 32 - (b - a) := by omega
      rw [hv, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (2 ^ 32 - (b - a)) / 2 ^ 31 = 1 := by omega
      simp [hdiv]
    have hNe : (BitVec.zeroExtend 64 (BitVec.ofNat 32 a - BitVec.ofNat 32 b) &&& 2147483648#64) ≠ 0#64 := by
      intro h; have := congrArg (fun v => v.getLsbD 31) h; rw [hBit31] at this; exact Bool.noConfusion this
    simp [hba, hNe]

/-- Inline `fmt_u` loop (`b353` → `b354` → `b356`) for `%e`/`%E` limbs. -/
private theorem b353_fmt_u_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x27 x29 x28 x20 x22 x26 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} :
    ∀ (n : Nat) (accBuf : List (BitVec 8)),
      0 < n → n < BASE → (fmtDecDigitsRaw n).length + accBuf.length ≤ 9 →
      (ptsToUninit (ab 0 + 427#64) (9 - ((fmtDecDigitsRaw n).length + accBuf.length)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - ((fmtDecDigitsRaw n).length + accBuf.length))) .full
         (fmtDecDigitsRaw n ++ accBuf) ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 356
         [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 x27,
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 x28, Val.int .w64 x20,
          Val.int .w64 x22, Val.int .w64 coreMagic10, Val.int .w64 x26,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - ((fmtDecDigitsRaw n).length + accBuf.length)))]) →
      (ptsToUninit (ab 0 + 427#64) (9 - accBuf.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBuf.length)) .full accBuf ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 353
         [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 x27,
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 (BitVec.ofNat 64 n),
          Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22, Val.int .w64 10#64,
          Val.int .w64 coreMagic10, Val.int .w64 x26,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - accBuf.length))]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro accBuf hnPos hnLt hRoom hCont
    have hn20 : n < 10 ^ 20 := by dsimp [BASE] at hnLt; omega
    have hRawStep := fmtDecDigitsRaw_pos_step hnPos hn20
    have hLenPos : 1 ≤ (fmtDecDigitsRaw n).length := by
      rw [hRawStep]; simp
    have hCarve : ptsToUninit (ab 0 + 427#64) (9 - accBuf.length) ⊢
        ptsToUninit (ab 0 + 427#64) (9 - (accBuf.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1))) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 427#64) (9 - (accBuf.length + 1))
      rw [show 9 - (accBuf.length + 1) + 1 = 9 - accBuf.length by omega,
          bv64_add_ofNat_eq (ab 0) 427 (9 - (accBuf.length + 1)),
          show 427 + (9 - (accBuf.length + 1)) = 436 - (accBuf.length + 1) by omega] at h1
      exact h1
    have hAddrSub : (ab 0 + BitVec.ofNat 64 (436 - accBuf.length)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1)) := by
      rw [bv64_add_sub1 (ab 0) (436 - accBuf.length) (by omega),
          show 436 - accBuf.length - 1 = 436 - (accBuf.length + 1) by omega]
    have hDiv := umulh_coreMagic10_shr3 (n := n) (by dsimp [BASE] at hnLt; omega)
    have hDig := bv32_rem10_or48_trunc8 (n := n) (by dsimp [BASE] at hnLt; omega)
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hAddrSub] at *
    have hPre := ptsTo_prepend_byte (ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1)))
      (BitVec.ofNat 8 (48 + n % 10)) accBuf
    have hAddrAdd1 : ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1)) + 1#64 =
        ab 0 + BitVec.ofNat 64 (436 - accBuf.length) := by
      rw [bv64_add_ofNat_eq (ab 0) (436 - (accBuf.length + 1)) 1,
          show 436 - (accBuf.length + 1) + 1 = 436 - accBuf.length by omega]
    rw [hAddrAdd1] at hPre
    rw [hDiv, hDig]
    have hUge : (10#64).ule (BitVec.ofNat 64 n) = decide (10 ≤ n) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat]
      have hm : n % 2 ^ 64 = n := by dsimp [BASE] at hnLt; omega
      rw [hm]
    rw [hUge]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - (accBuf.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - accBuf.length)) .full accBuf) ∗
        (ptsToUninit (ab 0 + 427#64) (9 - (accBuf.length + 1)) ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPre (Entails.refl _)) ?_
    by_cases hge10 : 10 ≤ n
    · simp only [hge10, decide_true, ↓reduceIte]
      have hqPos : 0 < n / 10 := by omega
      have hqLt : n / 10 < n := Nat.div_lt_self hnPos (by decide)
      have hqBase : n / 10 < BASE := Nat.lt_trans hqLt hnLt
      have hLenEq : (fmtDecDigitsRaw (n / 10)).length + (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length =
          (fmtDecDigitsRaw n).length + accBuf.length := by
        rw [hRawStep]; simp; omega
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) (9 - (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (436 - (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length)) .full
            (BitVec.ofNat 8 (48 + n % 10) :: accBuf) ∗ F) ?_
      refine ih (n / 10) hqLt (BitVec.ofNat 8 (48 + n % 10) :: accBuf) hqPos hqBase (by omega) ?_
      rw [hLenEq]
      have hApp : fmtDecDigitsRaw (n / 10) ++ BitVec.ofNat 8 (48 + n % 10) :: accBuf =
          fmtDecDigitsRaw n ++ accBuf := by rw [hRawStep]; simp
      rw [hApp]; exact hCont
    · simp only [hge10, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hRawEq : fmtDecDigitsRaw n = [BitVec.ofNat 8 (48 + n % 10)] := by
        rw [hRawStep, show n / 10 = 0 by omega, fmtDecDigitsRaw_zero, List.nil_append]
      have hLen1 : (fmtDecDigitsRaw n).length + accBuf.length = accBuf.length + 1 := by
        rw [hRawEq]; simp; omega
      rw [hLen1] at hCont
      have hApp : fmtDecDigitsRaw n ++ accBuf = BitVec.ofNat 8 (48 + n % 10) :: accBuf := by
        rw [hRawEq]; rfl
      rw [hApp] at hCont
      exact Entails.trans (by sep_perm) hCont

/-- Zero-pad loop (`b359` → `b360` → `b366`) for `%e`/`%E` non-leading limbs. -/
private theorem b359_zero_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x23 x25 x27 x29 x28 x20 x22 x12 x26 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64) :
    ∀ (k : Nat) (accBuf : List (BitVec 8)),
      k + accBuf.length = 9 → 1 ≤ k →
      (ptsTo (ab 0 + 427#64) .full (List.replicate k 0x30#8 ++ accBuf) ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 366
         [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 x27,
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 x28, Val.int .w64 x20,
          Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64), Val.int .w64 x12,
          Val.int .w64 x26, Val.int .w64 (ab 0 + 427#64)]) →
      (ptsToUninit (ab 0 + 427#64) k ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 + k)) .full accBuf ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 359
         [Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25, Val.int .w64 x27,
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 0x30#64, Val.int .w64 x28,
          Val.int .w64 x20, Val.int .w64 x22, Val.int .w64 (ab 0 + 427#64),
          Val.int .w64 x12, Val.int .w64 x26, Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 + k))]) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k' ih =>
    intro accBuf hSum _ hCont
    have hCarve := uninit_carve_last_byte (ab 0 + 427#64) k'
    rw [bv64_add_ofNat_eq (ab 0) 427 k'] at hCarve
    have hAddrSub : ab 0 + BitVec.ofNat 64 (427 + (k' + 1)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (427 + k') := by
      rw [bv64_add_sub1 (ab 0) (427 + (k' + 1)) (by omega),
          show 427 + (k' + 1) - 1 = 427 + k' by omega]
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hAddrSub] at *
    have hPre := ptsTo_prepend_byte (ab 0 + BitVec.ofNat 64 (427 + k')) 0x30#8 accBuf
    rw [bv64_add_ofNat_eq (ab 0) (427 + k') 1, show 427 + k' + 1 = 427 + (k' + 1) by omega] at hPre
    have hGt : (ab 0 + 427#64).ult (ab 0 + BitVec.ofNat 64 (427 + k')) = decide (0 < k') := by
      rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
          bv64_add_ult_iff (ab 0) (by omega) (by omega)]
      by_cases h : 0 < k' <;> simp [h] <;> omega
    rw [hGt]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (427 + k')) .full [0x30#8] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k' + 1))) .full accBuf) ∗
        (ptsToUninit (ab 0 + 427#64) k' ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPre (Entails.refl _)) ?_
    cases k' with
    | zero =>
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ab 0 + 427#64) .full (0x30#8 :: accBuf) ∗ F) ∗ ptsToUninit (ab 0 + 427#64) 0) ?_
      refine Entails.trans (sepConj_elim_left _ _) ?_
      simpa [List.replicate_succ] using hCont
    | succ k'' =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) (k'' + 1) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 + (k'' + 1))) .full (0x30#8 :: accBuf) ∗ F) ?_
      refine ih (0x30#8 :: accBuf) (by simp; omega) (by omega) ?_
      have hRep : List.replicate (k'' + 1) 0x30#8 ++ 0x30#8 :: accBuf =
          List.replicate (k'' + 2) 0x30#8 ++ accBuf := by
        simp only [show k'' + 2 = (k'' + 1) + 1 by omega, List.replicate_succ',
          List.append_assoc, List.cons_append, List.nil_append]
      rw [hRep]; exact hCont

/-- `%e`/`%E` trailing zeros (`b370`: `pad('0', w22 + 18, 18, 0)`) and exponent emit
    (`b371`: `__fwritex(estrPtr, elen, f)`) → `bFloatEmitEnd = 374`. -/
private theorem b370_e_tail_and_exp_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x22 x26 : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc expBytes : List (BitVec 8)} {pRemFinal : Int} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12)
    (hW22 : BitVec.truncate 32 x22 + 18#32 = BitVec.ofNat 32 (pRemFinal + 18).toNat)
    (hPRemLo : -9 ≤ pRemFinal) (hPRemHi : pRemFinal + 18 < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (sc.fileOwn true (acc ++ List.replicate pRemFinal.toNat 0x30#8 ++ expBytes) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 x29, Val.v128 v8', Val.int .w64 x26]) :
    (sc.fileOwn td acc ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 370
      [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
       Val.int .w64 x29, Val.v128 v8, Val.int .w64 x22, Val.int .w64 x26] := by
  unfold CoreFpWpBlk
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc td acc 0x30#8
      (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32) => _
  · refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, by decide⟩
    · simpa using hW22
    · simp only [BitVec.toNat_ofNat]; omega
  have hPadLen : zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32 = pRemFinal.toNat := by
    unfold zigPadLen
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (pRemFinal + 18).toNat < 2 ^ 32)]
    have h0 : (0#32 &&& 0x12000#32) = 0#32 := rfl
    rw [h0]
    by_cases h : (pRemFinal + 18).toNat ≤ 18 <;> simp [h] <;> omega
  let td1 : Bool := td || decide (0 < pRemFinal.toNat)
  let acc1 : List (BitVec 8) := acc ++ List.replicate pRemFinal.toNat 0x30#8
  have hRwFile :
      sc.fileOwn (td || decide (0 < zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32))
        (acc ++ List.replicate (zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32) 0x30#8) =
      sc.fileOwn td1 acc1 := by rw [hPadLen]
  change sc.fileOwn (td || decide (0 < zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32))
      (acc ++ List.replicate (zigPadLen (BitVec.ofNat 32 (pRemFinal + 18).toNat) 18#32 0#32) 0x30#8) ∗ _ ⊢ _
  rw [hRwFile]
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn td1 acc1 ∗
      (ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td1 acc1) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  -- `b371`: load `ab 0 + 427#64` from `[ab 0 + 216]`, `__fwritex(estrPtr, elen, f)` → `b374`.
  prog_steps_block
  have hSubLen : (ab 0 + 427#64) - (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) =
      BitVec.ofNat 64 expBytes.length := by
    rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
        bv64_add_sub_add (ab 0) 427 (427 - expBytes.length) (by omega),
        show 427 - (427 - expBytes.length) = expBytes.length by omega]
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc
      (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full td1 acc1 expBytes) => _r0
  · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
    · simpa using hSubLen
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      (sc.fileOwn true (acc1 ++ expBytes) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F) ∗
      ⌜_r0 = BitVec.ofNat 64 expBytes.length⌝) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  exact hEnd _ (by apply Eq.trans <;> assumption)

/-- `%e`/`%E` remaining-limbs loop (`b351..b369` → `b370` → `b374`) for `aIdx < dIdx < zEffIdx`. -/
private theorem b351_e_rest_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x21 x25 x29 x26 : BitVec 64}
    {rIdx aIdx zIdx zPad : Nat} {limbs : List (BitVec 32)} {expBytes : List (BitVec 8)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (hzLt : zIdx ≤ 1844) (hAZ : aIdx < zIdx)
    (hLen : limbs.length = zIdx - aIdx) (hLimbsLt : LimbsLtBase limbs)
    (hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12) :
    ∀ (rem dIdx pRem : Nat) (pRemVal : BitVec 64) (td : Bool) (acc : List (BitVec 8)) (v8 : BitVec 128),
      BitVec.truncate 32 pRemVal = BitVec.ofNat 32 pRem →
      aIdx < dIdx → dIdx + rem = zIdx → 1 ≤ rem → pRem + 18 < 2 ^ 31 →
      let bigBase := ab 0 + 464#64
      let restTail : List (BitVec 32) := limbs.drop (dIdx - aIdx)
      (∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
        (sc.fileOwn true (acc ++ fmtFpBodyE.emitRest pRem restTail ++ expBytes) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 x29, Val.v128 v8', Val.int .w64 x26]) →
      (sc.fileOwn td acc ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 351
        [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
         Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
         Val.int .w64 x29, Val.v128 v8,
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
         Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
         Val.int .w64 pRemVal, Val.int .w64 (ab 0 + 427#64),
         Val.int .w64 coreMagic10, Val.int .w64 x26] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro dIdx pRem pRemVal td acc v8 hPRem hdGtA hSum _ hpLt bigBase restTail hEnd
    have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
    have hBigNat : bigBase.toNat = (ab 0).toNat + 464 := by
      dsimp only [bigBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hdLtZ : dIdx < zIdx := by omega
    have hkLt : dIdx - aIdx < limbs.length := by omega
    let v32 : BitVec 32 := limbs[dIdx - aIdx]'hkLt
    have hvLt : v32.toNat < BASE := hLimbsLt v32 (List.getElem_mem hkLt)
    have hTailCons : restTail = v32 :: limbs.drop (dIdx + 1 - aIdx) := by
      dsimp [restTail, v32]
      rw [show dIdx + 1 - aIdx = (dIdx - aIdx) + 1 by omega]
      exact List.drop_eq_getElem_cons hkLt
    let ds : List (BitVec 8) := fmtU32Pad9Digits v32.toNat
    have hDsLen : ds.length = 9 := fmtU32Pad9Digits_length hvLt
    have hFocus :
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ⊢
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 ∗
        (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) := by
      have hF := bigBufOwn_read_u32 bigBase rIdx aIdx zIdx zPad dIdx limbs
        hLen (Nat.le_of_lt hAZ) (by omega) (Or.inl (by omega))
      have hVal : (if aIdx ≤ dIdx ∧ dIdx < zIdx then limbs.getD (dIdx - aIdx) 0#32 else 0#32) = v32 := by
        simp [show aIdx ≤ dIdx by omega, hdLtZ, List.getD, List.getElem?_eq_getElem hkLt, v32]
      dsimp only at hF
      rw [hVal] at hF
      exact hF
    -- Absorb `|==> ptsToUninit (ab 0 + 427#64) 9` at `b351`'s `.load .w32`.
    unfold CoreFpWpBlk
    prog_enter
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
        (BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
         sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    refine Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _ (instElimBupdWpOpsLoad ..)))
    refine Entails.trans (by sep_perm : _ ⊢
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
        (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    refine Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 ∗
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) ∗
         sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32 -∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) ∗
         ptsToU32 (bigBase + BitVec.ofNat 64 (4 * dIdx)) .full v32) ∗
        (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) 9 ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    -- Common continuation from `b366` once `ds` (9 bytes) is in `[ab 0 + 427..436)`.
    have hAt366 :
        (ptsTo (ab 0 + 427#64) .full ds ∗
         sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 366
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
           Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
           Val.int .w64 pRemVal, Val.int .w64 (ab 0 + 427#64),
           Val.int .w64 coreMagic10, Val.int .w64 x26,
           Val.int .w64 (ab 0 + 427#64)] := by
      refine Entails.trans (by sep_perm : _ ⊢
          sc.fileOwn td acc ∗
          (ptsTo (ab 0 + 427#64) .full ds ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td acc) (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo sc.fAddr .full [0#8] ∗
          ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗
           ptsTo (ab 0 + 427#64) .full ds ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      unfold CoreFpWpBlk
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
          ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗ ptsTo sc.fAddr .full [0#8]) ∗
          ptsTo (ab 0 + 427#64) .full ds ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
      -- `b367`: write `min 9 pRem` bytes from `[ab 0 + 427]`.
      let takeN : Nat := min 9 pRem
      have hTakeLen : (ds.take takeN).length = takeN := by rw [List.length_take, hDsLen]; omega
      have hSplitDs : ptsTo (ab 0 + 427#64) .full ds ⊢
          ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
          ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN) :=
        spatial_ptsTo_carve_prefix rfl rfl rfl (by omega) rfl
      have hSub9 : (ab 0 + 436#64) - (ab 0 + 427#64) = 9#64 := by
        rw [show (436#64 : BitVec 64) = BitVec.ofNat 64 436 from rfl,
            show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
            bv64_add_sub_add (ab 0) 436 427 (by omega)]
      rw [hSub9]
      prog_steps_block
      have hMinSel :
          (if (9#64).slt (BitVec.zeroExtend 64 (BitVec.truncate 32 pRemVal)) = true
           then 9#64
           else BitVec.zeroExtend 64 (BitVec.truncate 32 pRemVal)) =
          BitVec.ofNat 64 takeN := by
        rw [hPRem]
        have hZext : BitVec.zeroExtend 64 (BitVec.ofNat 32 pRem) = BitVec.ofNat 64 pRem := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [hZext]
        have hSlt : (9#64).slt (BitVec.ofNat 64 pRem) = decide (9 < pRem) := by
          simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
          simp only [show 9 % 2 ^ 64 = 9 by decide, Nat.mod_eq_of_lt (by omega : pRem < 2 ^ 64),
            show 2 * 9 < 2 ^ 64 by decide, show 2 * pRem < 2 ^ 64 by omega, ↓reduceIte, Int.ofNat_lt]
        rw [hSlt]; dsimp [takeN]
        by_cases h9 : 9 < pRem
        · simp [h9, Nat.min_eq_left (Nat.le_of_lt h9)]
        · simp [h9, Nat.min_eq_right (Nat.le_of_not_lt h9)]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsTo (ab 0 + 427#64) .full ds ∗
          (sc.fileOwn td acc ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      refine Entails.trans (sepConj_mono hSplitDs (Entails.refl _)) ?_
      prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc (ab 0 + 427#64) .full td acc (ds.take takeN)) => _r0
      · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
        · rw [hTakeLen]; simpa using hMinSel
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      prog_steps_block
      -- Reclaim `ds.take takeN ∗ ds.drop takeN` → `|==> ptsToUninit (ab 0 + 427#64) 9`.
      have hRec :
          ((⌜_r0 = BitVec.ofNat 64 (ds.take takeN).length⌝ ∗
            ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗ sc.fileOwn true (acc ++ ds.take takeN)) ∗
           ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
          (sc.fileOwn true (acc ++ ds.take takeN) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) := by
        have hJoin : (ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
            ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN)) ⊢
            ptsTo (ab 0 + 427#64) .full ds := by
          have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
            (addr1 := ab 0 + 427#64) (addr2 := ab 0 + 427#64 + BitVec.ofNat 64 takeN)
            (bs1 := ds.take takeN) (bs2 := ds.drop takeN) (by rw [hTakeLen])
          rwa [List.take_append_drop] at hC
        have hDown : ptsTo (ab 0 + 427#64) .full ds ⊢ |==> ptsToUninit (ab 0 + 427#64) 9 :=
          AtomSep.stackFrame_ptsTo_to_uninit_len hDsLen
        refine Entails.trans (by sep_perm : _ ⊢
            ((ptsTo (ab 0 + 427#64) .full (ds.take takeN) ∗
              ptsTo (ab 0 + 427#64 + BitVec.ofNat 64 takeN) .full (ds.drop takeN)) ∗
             (sc.fileOwn true (acc ++ ds.take takeN) ∗
              ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
              ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
              BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ∗
            ⌜_r0 = BitVec.ofNat 64 (ds.take takeN).length⌝) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (sepConj_mono (Entails.trans hJoin hDown) (Entails.refl _)) (by sep_perm)
      -- `b368`: load `zEffPtr` from `[ab 0 + 288]`, advance `dIdx + 1`, update `pRem' = pRem - 9`.
      prog_steps_block
      refine Entails.trans hRec ?_
      have hAdv : bigBase + BitVec.ofNat 64 (4 * dIdx) + 4#64 = bigBase + BitVec.ofNat 64 (4 * (dIdx + 1)) := by
        rw [bv64_add_ofNat_eq bigBase (4 * dIdx) 4, show 4 * dIdx + 4 = 4 * (dIdx + 1) by omega]
      have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
      rw [hAdv, hMagic]
      have hUge : (bigBase + BitVec.ofNat 64 (4 * zIdx)).ule (bigBase + BitVec.ofNat 64 (4 * (dIdx + 1))) =
          decide (rem' = 0) := by
        rw [bv64_add_ule_iff bigBase (by omega) (by omega)]
        by_cases h0 : rem' = 0 <;> simp [h0] <;> omega
      rw [hUge]
      -- Helper to exit to `b370` with `pRemFinal = (pRem : Int) - 9`.
      have hExit370 : ∀ (v8e : BitVec 128), v8e.truncate 64 = v8.truncate 64 → (rem' = 0 ∨ pRem < 9) →
          (sc.fileOwn true (acc ++ ds.take takeN) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post 370
            [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
             Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
             Val.int .w64 x29, Val.v128 v8e,
             Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 pRemVal - 9#32)),
             Val.int .w64 x26] := by
        intro v8e hv8e hExitCond
        refine Entails.trans (by sep_perm : _ ⊢
            (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
            (sc.fileOwn true (acc ++ ds.take takeN) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_370)
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true (acc ++ ds.take takeN) ∗
            ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
            (ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine b370_e_tail_and_exp_ok (pRemFinal := (pRem : Int) - 9) hab hExpLen ?_ (by omega) (by omega) ?_
        · rw [bv32_trunc_zext64, hPRem]
          have hToNat : ((pRem : Int) - 9 + 18).toNat = pRem + 9 := by omega
          rw [hToNat]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · intro v8' hv8'
          have hEmit : fmtFpBodyE.emitRest pRem restTail =
              ds.take takeN ++ List.replicate ((pRem : Int) - 9).toNat 0x30#8 := by
            rw [hTailCons]
            cases hExitCond with
            | inl hr0 =>
              have hDropNil : limbs.drop (dIdx + 1 - aIdx) = [] := by
                rw [List.drop_eq_nil_iff]; omega
              rw [hDropNil]
              by_cases hp0 : pRem = 0
              · subst hp0; simp [fmtFpBodyE.emitRest, takeN]
              · by_cases hle9 : pRem ≤ 9
                · simp only [fmtFpBodyE.emitRest, show (pRem == 0) = false by simp [hp0],
                    Bool.false_eq_true, ↓reduceIte, hle9,
                    show ((pRem : Int) - 9).toNat = 0 by omega, List.replicate_zero, List.append_nil]
                  dsimp [ds, takeN]; rw [Nat.min_eq_right hle9]
                · simp only [fmtFpBodyE.emitRest, show (pRem == 0) = false by simp [hp0],
                    Bool.false_eq_true, ↓reduceIte, hle9,
                    show ((pRem : Int) - 9).toNat = pRem - 9 by omega]
                  dsimp [ds, takeN]
                  rw [Nat.min_eq_left (by omega : 9 ≤ pRem),
                      List.take_of_length_le (by rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9)]
            | inr hlt9 =>
              have hZ0 : ((pRem : Int) - 9).toNat = 0 := by omega
              rw [hZ0, List.replicate_zero, List.append_nil]
              by_cases hp0 : pRem = 0
              · subst hp0; simp [fmtFpBodyE.emitRest, takeN]
              · simp only [fmtFpBodyE.emitRest, show (pRem == 0) = false by simp [hp0],
                  Bool.false_eq_true, ↓reduceIte, show pRem ≤ 9 by omega]
                dsimp [ds, takeN]; rw [Nat.min_eq_right (by omega : pRem ≤ 9)]
          refine Entails.trans (by sep_perm : _ ⊢
              sc.fileOwn true (acc ++ ds.take takeN ++ List.replicate ((pRem : Int) - 9).toNat 0x30#8 ++ expBytes) ∗
              ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
              ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
              ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
              ptsToUninit (ab 0 + 427#64) 9 ∗
              BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
          rw [List.append_assoc acc (ds.take takeN), ← hEmit]
          exact hEnd v8' (hv8'.trans hv8e)
      cases rem' with
      | zero =>
        simp only [↓reduceIte, decide_true]
        exact hExit370 _ (by assumption) (Or.inl rfl)
      | succ rem'' =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- `b369`: branch on `(x22' &&& 2147483648#64) == 0#64` (i.e., `9 ≤ pRem`).
        prog_steps_block
        have hBit := bv32_sub_bit31_eq_zero_iff pRem 9 (by omega) (by omega)
        rw [hPRem] at *
        rw [show (9#32 : BitVec 32) = BitVec.ofNat 32 9 from rfl, hBit]
        by_cases hge9 : 9 ≤ pRem
        · simp only [hge9, decide_true, ↓reduceIte]
          refine ih (dIdx + 1) (pRem - 9)
            (BitVec.zeroExtend 64 (BitVec.ofNat 32 pRem - BitVec.ofNat 32 9))
            true (acc ++ ds.take takeN) _ ?_ (by omega) (by omega) (by omega) (by omega) ?_
          · rw [bv32_trunc_zext64]; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          · intro v8' hv8'
            have hEmit : fmtFpBodyE.emitRest pRem restTail =
                ds.take takeN ++ fmtFpBodyE.emitRest (pRem - 9) (limbs.drop (dIdx + 1 - aIdx)) := by
              rw [hTailCons]
              by_cases hp9 : pRem = 9
              · subst hp9
                simp only [fmtFpBodyE.emitRest, show (9 == 0) = false by decide,
                  Bool.false_eq_true, ↓reduceIte, Nat.le_refl, Nat.sub_self, fmtFpBodyE_emitRest_zero,
                  List.append_nil]
                dsimp [ds, takeN]; rfl
              · have hStep : ∀ tail, fmtFpBodyE.emitRest pRem (v32 :: tail) =
                    fmtU32Pad9Digits v32.toNat ++ fmtFpBodyE.emitRest (pRem - 9) tail := fun tail => by
                  simp only [fmtFpBodyE.emitRest, show (pRem == 0) = false by simp; omega,
                    Bool.false_eq_true, show ¬(pRem ≤ 9) by omega, ↓reduceIte]
                rw [hStep]
                dsimp [ds, takeN]
                rw [Nat.min_eq_left hge9,
                    List.take_of_length_le (by rw [fmtU32Pad9Digits_length hvLt]; exact Nat.le_refl 9)]
            rw [List.append_assoc acc (ds.take takeN), ← hEmit]
            exact hEnd v8' (hv8'.trans (by assumption))
        · simp only [hge9, decide_false, Bool.false_eq_true, ↓reduceIte]
          simpa [hPRem] using hExit370 _ (by assumption) (Or.inr (by omega))
    -- Common continuation from `b356` once `s = fmtU32MinDigits v32.toNat` is in `[436 - s.length .. 436)`.
    let s : List (BitVec 8) := fmtU32MinDigits v32.toNat
    have hsLenGe : 1 ≤ s.length := by
      dsimp [s]; have := fmtU32MinDigits_length_bounds hvLt; omega
    have hsLenLe : s.length ≤ 9 := by
      dsimp [s]; have := fmtU32MinDigits_length_bounds hvLt; omega
    have hAt356 :
        (ptsToUninit (ab 0 + 427#64) (9 - s.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - s.length)) .full s ∗
         sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 356
          [Val.int .w64 x21, Val.int .w64 sc.fAddr, Val.int .w64 x25,
           Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
           Val.int .w64 x29, Val.v128 v8,
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * dIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
           Val.int .w64 pRemVal, Val.int .w64 coreMagic10, Val.int .w64 x26,
           Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - s.length))] := by
      unfold CoreFpWpBlk
      prog_steps_block
      have hNe : (bigBase + BitVec.ofNat 64 (4 * dIdx) == bigBase + BitVec.ofNat 64 (4 * aIdx)) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hEq
        have h1 : (bigBase + BitVec.ofNat 64 (4 * dIdx)).toNat = (bigBase + BitVec.ofNat 64 (4 * aIdx)).toNat :=
          congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- `b357`: check if `x24 ≤ ab 0 + 427` (i.e. `s.length = 9`).
      prog_steps_block
      have hUle : (ab 0 + BitVec.ofNat 64 (436 - s.length)).ule (ab 0 + 427#64) = decide (s.length = 9) := by
        rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
            bv64_add_ule_iff (ab 0) (by omega) (by omega)]
        by_cases h9 : s.length = 9 <;> simp [h9] <;> omega
      rw [hUle]
      have hDsEq : ds = List.replicate (9 - s.length) 0x30#8 ++ s := by
        dsimp [ds, s]
        by_cases hv0 : v32.toNat = 0
        · rw [hv0, fmtU32MinDigits_zero, fmtU32Pad9Digits_zero]; decide
        · have hvPos : 0 < v32.toNat := Nat.pos_of_ne_zero hv0
          rw [fmtU32MinDigits_pos hvPos hvLt, fmtU32Pad9Digits_pos hvPos hvLt]
      by_cases h9 : s.length = 9
      · simp only [h9, decide_true, ↓reduceIte]
        have hDs9 : ds = s := by simp [hDsEq, h9]
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (ab 0 + 427#64) .full s ∗
             sc.fileOwn td acc ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ∗
            ptsToUninit (ab 0 + 427#64) 0) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        simpa [hDs9] using hAt366
      · simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [show 436 - s.length = 427 + (9 - s.length) by omega]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 427#64) (9 - s.length) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (427 + (9 - s.length))) .full s ∗
            (sc.fileOwn td acc ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine b359_zero_pad_ok hab (9 - s.length) s (by omega) (by omega) ?_
        rw [← hDsEq]; exact Entails.trans (by sep_perm) hAt366
    -- Dispatch `v32 = 0` (`b355`) vs `v32 ≠ 0` (`b352 → b353 → b354`).
    by_cases hv0 : v32 = 0#32
    · simp only [hv0, beq_self_eq_true, ↓reduceIte]
      have hs0 : s = [0x30#8] := by simp [s, hv0, fmtU32MinDigits_zero]
      have hCarve := uninit_carve_last_byte (ab 0 + 427#64) 8
      rw [bv64_add_ofNat_eq (ab 0) 427 8] at hCarve
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) 9 ∗
          (BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
           sc.fileOwn td acc ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
      refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
      prog_steps_block
      have hLen1 : s.length = 1 := by simp [hs0]
      refine Entails.trans (by rw [hs0]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) (9 - s.length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (436 - s.length)) .full s ∗
          sc.fileOwn td acc ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
      simpa [hLen1] using hAt356
    · have hvPos : 0 < v32.toNat :=
        Nat.pos_of_ne_zero (fun h => hv0 (BitVec.eq_of_toNat_eq (by simpa using h)))
      have hBeq0 : (v32 == 0#32) = false := by simp [hv0]
      simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hV64 : BitVec.zeroExtend 64 v32 = BitVec.ofNat 64 v32.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have hsPos : s = fmtDecDigitsRaw v32.toNat := fmtU32MinDigits_pos hvPos hvLt
      rw [hV64]
      have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 436) .full ([] : List (BitVec 8)) = emp := by
        simp [ptsTo_nil]
      refine Entails.trans (by simp only [List.length_nil, Nat.sub_zero, hEmp]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 427#64) (9 - ([] : List (BitVec 8)).length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (436 - ([] : List (BitVec 8)).length)) .full [] ∗
          (sc.fileOwn td acc ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      refine b353_fmt_u_loop_ok v32.toNat [] hvPos hvLt (by rw [← hsPos]; simp; omega) ?_
      simp only [List.length_nil, Nat.add_zero, List.append_nil, ← hsPos]
      exact Entails.trans (by sep_perm) hAt356

/-- Head-limb tail continuation (`b366` → `b351`/`b370` → `b374`) for `%e`/`%E` after emitting
    `[leadDig]` (and optional `'.'`), extracted to keep `core_fp_emit_e_ok` fast. -/
private theorem b366_e_head_tail_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zPad : Nat} {sPtr fp pVal wVal : BitVec 64}
    {fl : BitVec 32} {limbs : List (BitVec 32)} {expBytes firstDs leadRest : List (BitVec 8)}
    {leadDig : BitVec 8} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (hAZ : aIdx ≤ zIdx)
    (hLen : limbs.length = zIdx - aIdx) (hLimbsLt : LimbsLtBase limbs)
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hPLt : p' + 18 < 2 ^ 31)
    (hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12)
    (hFdBounds : 1 ≤ firstDs.length ∧ firstDs.length ≤ 9)
    (hFdCons : firstDs = leadDig :: leadRest)
    (hRestLen : leadRest.length = firstDs.length - 1)
    (accMid : List (BitVec 8)) (v8m : BitVec 128)
    (hFin : ∀ v8' : BitVec 128, v8'.truncate 64 = v8m.truncate 64 →
      let bigBase := ab 0 + 464#64
      let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
      let effRest : List (BitVec 32) := if aIdx < zIdx then limbs.drop 1 else []
      let tailBytes : List (BitVec 8) :=
        if p' ≤ leadRest.length then leadRest.take p'
        else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) effRest
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true (accMid ++ tailBytes ++ expBytes) ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) :
    let bigBase := ab 0 + 464#64
    let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
    (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
     ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
     sc.fileOwn true accMid ∗
     printfCoreFpRodataMem symAddr ∗
     ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
     BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 366
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
       Val.int .w64 fp, Val.v128 v8m,
       Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 (ab 0 + 427#64),
       Val.int .w64 coreMagic10, Val.int .w64 wVal,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64)] := by
  let bigBase := ab 0 + 464#64
  let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
  have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
  have hZeffLt : zEffIdx ≤ 1844 := by dsimp [zEffIdx]; split <;> omega
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn true accMid ∗
      (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc true accMid) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true accMid) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  unfold CoreFpWpBlk
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true accMid) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
      ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
      printfCoreFpRodataMem symAddr ∗
      ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
      BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  -- `b367`: `x19 = (ab 0 + 436) - (ab 0 + (436 - firstDs.length) + 1) = leadRest.length`.
  have hRestAddr : ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 =
      ab 0 + BitVec.ofNat 64 (436 - leadRest.length) := by
    rw [bv64_add_ofNat_eq (ab 0) (436 - firstDs.length) 1,
        show 436 - firstDs.length + 1 = 436 - leadRest.length by omega]
  have hSubRL : (ab 0 + 436#64) - (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) =
      BitVec.ofNat 64 leadRest.length := by
    rw [hRestAddr, show (436#64 : BitVec 64) = BitVec.ofNat 64 436 from rfl,
        bv64_add_sub_add (ab 0) 436 (436 - leadRest.length) (by omega),
        show 436 - (436 - leadRest.length) = leadRest.length by omega]
  rw [hSubRL]
  prog_steps_block
  let takeN : Nat := min leadRest.length p'
  have hTakeLen : (leadRest.take takeN).length = takeN := by rw [List.length_take]; omega
  have hMinSel :
      (if (BitVec.ofNat 64 leadRest.length).slt (BitVec.zeroExtend 64 (BitVec.truncate 32 pVal)) = true
       then BitVec.ofNat 64 leadRest.length
       else BitVec.zeroExtend 64 (BitVec.truncate 32 pVal)) =
      BitVec.ofNat 64 takeN := by
    rw [hPVal]
    have hPZ : BitVec.zeroExtend 64 (BitVec.ofNat 32 p') = BitVec.ofNat 64 p' := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hPZ]
    have hSlt : (BitVec.ofNat 64 leadRest.length).slt (BitVec.ofNat 64 p') =
        decide (leadRest.length < p') := by
      simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      simp only [Nat.mod_eq_of_lt (by omega : leadRest.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : p' < 2 ^ 64),
        show 2 * leadRest.length < 2 ^ 64 by omega, show 2 * p' < 2 ^ 64 by omega, ↓reduceIte]
      by_cases hlt : leadRest.length < p' <;> simp [hlt] <;> omega
    rw [hSlt]; dsimp [takeN]
    by_cases hlt : leadRest.length < p'
    · simp [hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · simp [hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
  have hSplitRest : ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
      ptsTo ((ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) + BitVec.ofNat 64 takeN) .full
        (leadRest.drop takeN) :=
    spatial_ptsTo_carve_prefix rfl rfl rfl (by omega) rfl
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
      (sc.fileOwn true accMid ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono hSplitRest (Entails.refl _)) ?_
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc
      (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full true accMid (leadRest.take takeN)) => _r0
  · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
    · rw [hTakeLen]; exact hMinSel
    · rw [hRestAddr]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  prog_steps_block
  -- Reclaim `[427..436)` back to `|==> ptsToUninit (ab 0 + 427#64) 9`!
  have hRecBuf :
      ((⌜_r0 = BitVec.ofNat 64 (leadRest.take takeN).length⌝ ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
        sc.fileOwn true (accMid ++ leadRest.take takeN)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN) .full
         (leadRest.drop takeN) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      (sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
       (printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) := by
    have hJoinRest :
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN) .full
           (leadRest.drop takeN)) ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest := by
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
        (addr1 := ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64)
        (addr2 := ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN)
        (bs1 := leadRest.take takeN) (bs2 := leadRest.drop takeN) (by rw [hTakeLen])
      rwa [List.take_append_drop] at hC
    have hJoinAll :
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest) ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs := by
      have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
        (addr1 := ab 0 + BitVec.ofNat 64 (436 - firstDs.length))
        (addr2 := ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64)
        (bs1 := [leadDig]) (bs2 := leadRest) rfl
      simpa [← hFdCons] using hC
    have hBufAll :
        (ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs) ⊢
        |==> ptsToUninit (ab 0 + 427#64) 9 := by
      have hB := ptsTo_reclaim_suffix_buf (ab 0 + 427#64) 9 firstDs (by omega)
      rwa [bv64_add_ofNat_eq (ab 0) 427 (9 - firstDs.length),
           show 427 + (9 - firstDs.length) = 436 - firstDs.length by omega] at hB
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
           (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN) .full
              (leadRest.drop takeN)))) ∗
         (sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
          printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) ∗
        ⌜_r0 = BitVec.ofNat 64 (leadRest.take takeN).length⌝) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    have hStep1 :
        (ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (leadRest.take takeN) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64 + BitVec.ofNat 64 takeN) .full
             (leadRest.drop takeN)))) ⊢
        |==> ptsToUninit (ab 0 + 427#64) 9 :=
      Entails.trans
        (sepConj_mono (Entails.refl _)
          (Entails.trans (sepConj_mono (Entails.refl _) hJoinRest) hJoinAll))
        hBufAll
    refine Entails.trans (sepConj_mono hStep1 (Entails.refl _)) (by sep_perm)
  -- `b368`: load `zEffPtr`, advance `aIdx + 1`, update `w22' = p' - leadRest.length`.
  prog_steps_block
  refine Entails.trans hRecBuf ?_
  have hAdv : bigBase + BitVec.ofNat 64 (4 * aIdx) + 4#64 = bigBase + BitVec.ofNat 64 (4 * (aIdx + 1)) := by
    rw [bv64_add_ofNat_eq bigBase (4 * aIdx) 4, show 4 * aIdx + 4 = 4 * (aIdx + 1) by omega]
  rw [hAdv, hMagic]
  have hUge : (bigBase + BitVec.ofNat 64 (4 * zEffIdx)).ule (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) =
      decide (zEffIdx ≤ aIdx + 1) := by
    rw [bv64_add_ule_iff bigBase (by omega) (by omega)]
    by_cases h : zEffIdx ≤ aIdx + 1 <;> simp [h] <;> omega
  rw [hUge]
  have hTakeEq : leadRest.take takeN = leadRest.take p' := by
    dsimp [takeN]
    by_cases h : leadRest.length ≤ p'
    · rw [Nat.min_eq_left h, List.take_length, List.take_of_length_le h]
    · rw [Nat.min_eq_right (by omega)]
  -- Helper to exit directly to `b370` when `zEffIdx ≤ aIdx + 1 ∨ p' < leadRest.length`.
  have hExit370 : ∀ (v8e : BitVec 128), v8e.truncate 64 = v8m.truncate 64 → (zEffIdx ≤ aIdx + 1 ∨ p' < leadRest.length) →
      (sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
       (printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 370
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
         Val.int .w64 fp, Val.v128 v8e,
         Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 pVal - BitVec.truncate 32 (BitVec.ofNat 64 leadRest.length))),
         Val.int .w64 wVal] := by
    intro v8e hv8e hExitCond
    refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit (ab 0 + 427#64) 9) ∗
        (sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
         printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) ?_
    refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_370)
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true (accMid ++ leadRest.take takeN) ∗
        ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
        (ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
         printfCoreFpRodataMem symAddr ∗ ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ F)) ?_
    refine b370_e_tail_and_exp_ok (pRemFinal := (p' : Int) - (leadRest.length : Int))
      hab hExpLen ?_ (by omega) (by omega) ?_
    · rw [bv32_trunc_zext64, hPVal]
      have hTruncRL : BitVec.truncate 32 (BitVec.ofNat 64 leadRest.length) = BitVec.ofNat 32 leadRest.length := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hTruncRL]
      have hToNat : ((p' : Int) - (leadRest.length : Int) + 18).toNat = p' + 18 - leadRest.length := by omega
      rw [hToNat]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · intro v8' hv8'
      have hTailEq :
          (if p' ≤ leadRest.length then leadRest.take p'
           else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) (if aIdx < zIdx then limbs.drop 1 else [])) =
          leadRest.take takeN ++ List.replicate ((p' : Int) - (leadRest.length : Int)).toNat 0x30#8 := by
        rw [hTakeEq]
        by_cases hle : p' ≤ leadRest.length
        · simp only [hle, ↓reduceIte, show ((p' : Int) - (leadRest.length : Int)).toNat = 0 by omega,
            List.replicate_zero, List.append_nil]
        · have hZle : zEffIdx ≤ aIdx + 1 := by cases hExitCond <;> omega
          have hDropNil : (if aIdx < zIdx then limbs.drop 1 else []) = [] := by
            by_cases hlt : aIdx < zIdx
            · simp only [hlt, ↓reduceIte, List.drop_eq_nil_iff]
              have : zIdx ≤ aIdx + 1 := by dsimp [zEffIdx] at hZle; simp [hlt] at hZle; omega
              omega
            · simp [hlt]
          simp only [hle, ↓reduceIte, hDropNil, fmtFpBodyE.emitRest,
            List.take_of_length_le (by omega : leadRest.length ≤ p'),
            show ((p' : Int) - (leadRest.length : Int)).toNat = p' - leadRest.length by omega]
      refine Entails.trans (by sep_perm : _ ⊢
          printfCoreFpRodataMem symAddr ∗
          sc.fileOwn true (accMid ++ leadRest.take takeN ++
            List.replicate ((p' : Int) - (leadRest.length : Int)).toNat 0x30#8 ++ expBytes) ∗
          ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
          ptsToUninit (ab 0 + 427#64) 9 ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
      rw [List.append_assoc accMid (leadRest.take takeN), ← hTailEq]
      exact hFin v8' (hv8'.trans hv8e)
  by_cases hZle : zEffIdx ≤ aIdx + 1
  · simp only [hZle, decide_true, ↓reduceIte]
    exact hExit370 _ (by assumption) (Or.inl hZle)
  · simp only [hZle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hAZStrict : aIdx < zIdx := by
      by_cases h : aIdx < zIdx
      · exact h
      · exfalso; dsimp [zEffIdx] at hZle; simp [h] at hZle
    have hZeffEq : zEffIdx = zIdx := by dsimp [zEffIdx]; simp [hAZStrict]
    -- `b369`: check `(x22' &&& 2147483648#64) == 0#64` (i.e. `leadRest.length ≤ p'`).
    prog_steps_block
    have hTruncRL : BitVec.truncate 32 (BitVec.ofNat 64 leadRest.length) = BitVec.ofNat 32 leadRest.length := by
      apply BitVec.eq_of_toNat_eq; simp
    have hBit := bv32_sub_bit31_eq_zero_iff p' leadRest.length (by omega) (by omega)
    rw [hPVal, hTruncRL, hBit]
    by_cases hgeRL : leadRest.length ≤ p'
    · simp only [hgeRL, decide_true, ↓reduceIte]
      rw [hZeffEq]
      refine b351_e_rest_loop_ok hab hBigNoWrap hzLt hAZStrict hLen hLimbsLt hExpLen
        (zIdx - (aIdx + 1)) (aIdx + 1) (p' - leadRest.length)
        (BitVec.zeroExtend 64 (BitVec.ofNat 32 p' - BitVec.ofNat 32 leadRest.length))
        true (accMid ++ leadRest.take takeN) _ ?_ (by omega) (by omega) (by omega) (by omega) ?_
      · rw [bv32_trunc_zext64]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      · intro v8' hv8'
        have hTailEq :
            (if p' ≤ leadRest.length then leadRest.take p'
             else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) (if aIdx < zIdx then limbs.drop 1 else [])) =
            leadRest.take takeN ++ fmtFpBodyE.emitRest (p' - leadRest.length) (limbs.drop (aIdx + 1 - aIdx)) := by
          simp only [hTakeEq, show aIdx + 1 - aIdx = 1 by omega, hAZStrict, ↓reduceIte]
          by_cases hEq : p' = leadRest.length
          · subst hEq; simp [fmtFpBodyE_emitRest_zero]
          · simp [show ¬(p' ≤ leadRest.length) by omega, List.take_of_length_le hgeRL]
        refine Entails.trans (by sep_perm : _ ⊢
            printfCoreFpRodataMem symAddr ∗
            sc.fileOwn true (accMid ++ leadRest.take takeN ++
              fmtFpBodyE.emitRest (p' - leadRest.length) (limbs.drop (aIdx + 1 - aIdx)) ++ expBytes) ∗
            ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
            ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
            ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
            ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zIdx)) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
            ptsToUninit (ab 0 + 427#64) 9 ∗
            BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
        rw [List.append_assoc accMid (leadRest.take takeN), ← hTailEq]
        have hF' := hFin v8' (hv8'.trans (by assumption))
        dsimp only at hF'
        simp only [hAZStrict, ↓reduceIte] at hF' ⊢
        exact hF'
    · simp only [hgeRL, decide_false, Bool.false_eq_true, ↓reduceIte]
      simpa [hPVal, hTruncRL] using hExit370 _ (by assumption) (Or.inr (by omega))

/-- Head-limb emission (`b356` → `b361..b365` → `b366` → `b374`) for `%e`/`%E`, extracted from
    `core_fp_emit_e_ok` so both stay well under default heartbeats. -/
private theorem b356_e_head_emit_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zPad : Nat} {sPtr fp pVal wVal : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl t' : BitVec 32} {e' : Int}
    {limbs : List (BitVec 32)} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (hAZ : aIdx ≤ zIdx)
    (hLen : limbs.length = zIdx - aIdx) (hLimbsLt : LimbsLtBase limbs)
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hPLt : p' + 18 < 2 ^ 31) (heAbs : e'.natAbs < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true (acc ++ fmtFpBodyE p' fl t' e' limbs) ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full
         ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - (fmtFpExpStr t' e').length)) .full (fmtFpExpStr t' e') ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn (ab 0 + 464#64) rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) :
    let bigBase := ab 0 + 464#64
    let expBytes := fmtFpExpStr t' e'
    let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
    let firstDs : List (BitVec 8) := fmtU32MinDigits (limbs.headD 0#32).toNat
    (ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
     printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
     BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 356
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)),
       Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 coreMagic10, Val.int .w64 wVal,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (436 - firstDs.length))] := by
  let bigBase := ab 0 + 464#64
  let expBytes := fmtFpExpStr t' e'
  let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
  let v32 : BitVec 32 := limbs.headD 0#32
  have hvLt : v32.toNat < BASE := by
    cases limbs with
    | nil => simp [v32, BASE]
    | cons l0 rest => exact hLimbsLt l0 (by simp)
  have hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12 := fmtFpExpStr_length_bounds t' e' heAbs
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  let firstDs : List (BitVec 8) := fmtU32MinDigits v32.toNat
  have hFdBounds : 1 ≤ firstDs.length ∧ firstDs.length ≤ 9 := fmtU32MinDigits_length_bounds hvLt
  have hFdNe : firstDs ≠ [] := by intro h; rw [h] at hFdBounds; simp at hFdBounds
  let leadDig : BitVec 8 := firstDs.headD 0x30#8
  let leadRest : List (BitVec 8) := firstDs.drop 1
  have hFdCons : firstDs = leadDig :: leadRest := by
    cases h : firstDs with
    | nil => exact absurd h hFdNe
    | cons d rest => simp [leadDig, leadRest, h]
  have hRestLen : leadRest.length = firstDs.length - 1 := by simp [leadRest]
  dsimp only
  unfold CoreFpWpBlk
  prog_steps_block
  -- `x28 == x20` is TRUE → `b361` → `b362` (`__fwritex(x24, 1, f)` emits `[leadDig]`).
  simp only [beq_self_eq_true, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn td acc ∗
      (ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td acc) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td acc) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
      printfCoreFpRodataMem symAddr ∗
      ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
      BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  -- Split `firstDs` into `[leadDig]` and `leadRest`.
  have hSplitLead : ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest := by
    have hS : ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full (firstDs.take 1) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full (firstDs.drop 1) :=
      spatial_ptsTo_carve_prefix rfl rfl rfl (by omega) rfl
    have hTake1 : firstDs.take 1 = [leadDig] := by rw [hFdCons]; rfl
    have hDrop1 : firstDs.drop 1 = leadRest := rfl
    simpa [hTake1, hDrop1] using hS
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
      (sc.fileOwn td acc ∗ ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono hSplitLead (Entails.refl _)) ?_
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc
      (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full td acc [leadDig]) => _r0
  · refine ⟨rfl, rfl, rfl, by simp, ?_⟩
    simp only [List.length_singleton, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  prog_steps_block
  rw [hMagic]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
       ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
       sc.fileOwn true (acc ++ [leadDig]) ∗
       printfCoreFpRodataMem symAddr ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ∗
      ⌜_r0 = 1#64⌝) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  have hAt366Head := b366_e_head_tail_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
    (ab := ab) (post := post) (cnt := cnt) (p' := p') (rIdx := rIdx) (aIdx := aIdx) (zIdx := zIdx)
    (zPad := zPad) (sPtr := sPtr) (fp := fp) (pVal := pVal) (wVal := wVal) (fl := fl)
    (limbs := limbs) (expBytes := expBytes) (firstDs := firstDs) (leadRest := leadRest)
    (leadDig := leadDig) (F := F) hab hBigNoWrap haLt hzLt hAZ hLen hLimbsLt hPVal hPLt
    hExpLen hFdBounds hFdCons hRestLen
  -- `b363`: load `fl &&& 8` from `[ab 0 + 112]`, check `(p' ||| (fl &&& 8)) == 0`.
  prog_steps_block
  rw [hPVal]
  have hOrZero : ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32) = decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]; dsimp [flAltForm]
    constructor
    · intro h
      have h1 : BitVec.ofNat 32 p' = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp only [BitVec.getLsbD_zero]; exact this.1
      have h2 : fl &&& 8#32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp only [BitVec.getLsbD_zero]; exact this.2
      have hpz : p' = 0 := by have := congrArg BitVec.toNat h1; simp at this; omega
      exact ⟨hpz, h2⟩
    · rintro ⟨rfl, h2⟩; simp [h2]
  rw [hOrZero]
  have hEffHead : ((if limbs.isEmpty then [0#32] else limbs).headD 0#32) = v32 := by
    cases limbs <;> simp [v32]
  have hEffDrop : ((if limbs.isEmpty then [0#32] else limbs).drop 1) =
      (if aIdx < zIdx then limbs.drop 1 else []) := by
    cases limbs with
    | nil => simp at hLen; simp [show ¬(aIdx < zIdx) by omega]
    | cons l0 rest => simp at hLen; simp [show aIdx < zIdx by omega]
  by_cases hno : p' = 0 ∧ (fl &&& flAltForm) = 0#32
  · simp only [show decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) = true from decide_eq_true hno, ↓reduceIte]
    refine hAt366Head (acc ++ [leadDig]) _ ?_
    intro v8' hv8'; dsimp only
    have hBody : fmtFpBodyE p' fl t' e' limbs = [leadDig] ++ expBytes := by
      unfold fmtFpBodyE
      obtain ⟨hp0, hfl0⟩ := hno
      simp only [hp0, hfl0, beq_self_eq_true, Bool.and_self, ↓reduceIte, hEffHead]
      rfl
    have hTailNil :
        (if p' ≤ leadRest.length then leadRest.take p'
         else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) (if aIdx < zIdx then limbs.drop 1 else [])) = [] := by
      simp [hno.1]
    rw [hTailNil, List.append_nil, List.append_assoc, ← hBody]
    exact hEnd v8' (hv8'.trans (by assumption))
  · simp only [show decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) = false from decide_eq_false hno,
      Bool.false_eq_true, ↓reduceIte]
    -- `b364` (`ldrb [x23]` = 0) → `b365` (`__fwritex(symDotStr, 1, f)` emits `[0x2e#8]`) → `b366`.
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true (acc ++ [leadDig]) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
         ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         printfCoreFpRodataMem symAddr ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
    refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc true (acc ++ [leadDig])) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ptsTo sc.fAddr .full [0#8] ∗
        ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true (acc ++ [leadDig])) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
         ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         printfCoreFpRodataMem symAddr ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn true (acc ++ [leadDig])) ∗ ptsTo sc.fAddr .full [0#8]) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
        ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
        printfCoreFpRodataMem symAddr ∗
        ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
        ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
    refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
    simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
    have hDup : printfCoreFpRodataMem symAddr ⊢
        ptsTo (symAddr symDotStr) .discarded [0x2e#8] ∗ printfCoreFpRodataMem symAddr :=
      Entails.trans (by sep_perm : printfCoreFpRodataMem symAddr ⊢
          printfCoreFpRodataMem symAddr ∗ printfCoreFpRodataMem symAddr)
        (sepConj_mono (rodata_dot_byte symAddr) (Entails.refl _))
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗
        (sc.fileOwn true (acc ++ [leadDig]) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
         ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
    refine Entails.trans (sepConj_mono hDup (Entails.refl _)) ?_
    prog_steps_block
    prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc (symAddr symDotStr) .discarded
        true (acc ++ [leadDig]) [0x2e#8]) => _r0
    · exact ⟨rfl, rfl, rfl, by decide, by simp; have := (symAddr symDotStr).isLt; omega⟩
    prog_steps_block
    rw [hMagic]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full [leadDig] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length) + 1#64) .full leadRest ∗
         ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
         sc.fileOwn true (acc ++ [leadDig] ++ [0x2e#8]) ∗
         printfCoreFpRodataMem symAddr ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ∗
        (⌜_r0 = 1#64⌝ ∗ ptsTo (symAddr symDotStr) .discarded [0x2e#8])) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine hAt366Head (acc ++ [leadDig] ++ [0x2e#8]) _ ?_
    intro v8' hv8'; dsimp only
    have hBody : fmtFpBodyE p' fl t' e' limbs =
        [leadDig] ++ [0x2e#8] ++
        (if p' ≤ leadRest.length then leadRest.take p'
         else leadRest ++ fmtFpBodyE.emitRest (p' - leadRest.length) (if aIdx < zIdx then limbs.drop 1 else [])) ++
        expBytes := by
      unfold fmtFpBodyE
      have hcond : (p' == 0 && (fl &&& flAltForm) == 0#32) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hp : p' = 0
        · right; intro hfl; exact hno ⟨hp, hfl⟩
        · left; exact hp
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hEffHead, hEffDrop, firstDs, leadDig, leadRest, expBytes]
      simp
    rw [List.append_assoc acc [leadDig], List.append_assoc acc ([leadDig] ++ [0x2e#8]),
        List.append_assoc acc _ expBytes, ← hBody]
    exact hEnd v8' (by apply Eq.trans hv8'; apply Eq.trans <;> assumption)

/-- Complete Part 3 (`bFloatEmitE = 349 .. b371` → `bFloatEmitEnd = 374`):
    emits exact `fmtFpBodyE p' fl t' e' limbs` to `sc.fileOwn`. -/
private theorem core_fp_emit_e_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zPad : Nat} {sPtr fp pVal wVal : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc : List (BitVec 8)} {fl t' : BitVec 32} {e' : Int}
    {limbs : List (BitVec 32)} {u288 : BitVec 32} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hBigNoWrap : (ab 0 + 464#64).toNat + 7376 < 2 ^ 64)
    (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (hAZ : aIdx ≤ zIdx)
    (hLen : limbs.length = zIdx - aIdx) (hLimbsLt : LimbsLtBase limbs)
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hPLt : p' + 18 < 2 ^ 31) (heAbs : e'.natAbs < 2 ^ 31)
    (hEnd : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      (printfCoreFpRodataMem symAddr ∗
       sc.fileOwn true (acc ++ fmtFpBodyE p' fl t' e' limbs) ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full
         ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - (fmtFpExpStr t' e').length)) .full (fmtFpExpStr t' e') ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn (ab 0 + 464#64) rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEnd
        [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
         Val.int .w64 fp, Val.v128 v8', Val.int .w64 wVal]) :
    (printfCoreFpRodataMem symAddr ∗
     sc.fileOwn td acc ∗
     ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToU32 (ab 0 + 288#64) .full u288 ∗
     ptsToUninit (ab 0 + 292#64) 4 ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (427 - (fmtFpExpStr t' e').length)) .full (fmtFpExpStr t' e') ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     BigBufOwn (ab 0 + 464#64) rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitE
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - (fmtFpExpStr t' e').length)),
       Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 wVal] := by
  let bigBase := ab 0 + 464#64
  have hBigNoWrap' : bigBase.toNat + 7376 < 2 ^ 64 := hBigNoWrap
  let expBytes := fmtFpExpStr t' e'
  let zEffIdx : Nat := if aIdx < zIdx then zIdx else aIdx + 1
  have hZeffLt : zEffIdx ≤ 1844 := by dsimp [zEffIdx]; split <;> omega
  have hBigNat : bigBase.toNat = (ab 0).toNat + 464 := by
    dsimp only [bigBase]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12 := fmtFpExpStr_length_bounds t' e' heAbs
  -- Downgrade `[ab 0 + 288..292)` (`ptsToU32`) + `[ab 0 + 292..296)` (`ptsToUninit 4`) → `ptsToUninit 8`.
  have hSlot288 : (ptsToU32 (ab 0 + 288#64) .full u288 ∗ ptsToUninit (ab 0 + 292#64) 4) ⊢
      |==> ptsToUninit (ab 0 + 288#64) 8 := by
    refine Entails.trans (sepConj_mono (AtomSep.ptsToU32_to_uninit (ab 0 + 288#64) u288) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    exact AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU32 (ab 0 + 288#64) .full u288 ∗ ptsToUninit (ab 0 + 292#64) 4) ∗
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
  refine Entails.trans (sepConj_mono hSlot288 (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) coreFpWpBlk_bupd_349)
  -- `b349`: compute `zEffPtr`, store at `[ab 0 + 288]`, check `pVal` bit 31 = 0 → `b350` → `b351`.
  unfold CoreFpWpBlk
  prog_steps_block
  have hZeffSel :
      (if (bigBase + BitVec.ofNat 64 (4 * aIdx)).ult (bigBase + BitVec.ofNat 64 (4 * zIdx)) = true
       then bigBase + BitVec.ofNat 64 (4 * zIdx)
       else bigBase + BitVec.ofNat 64 (4 * aIdx) + 4#64) =
      bigBase + BitVec.ofNat 64 (4 * zEffIdx) := by
    rw [bv64_add_ult_iff bigBase (by omega) (by omega),
        bv64_add_ofNat_eq bigBase (4 * aIdx) 4]
    dsimp [zEffIdx]
    by_cases h : aIdx < zIdx
    · simp [h, show 4 * aIdx < 4 * zIdx by omega]
    · simp [h, show ¬(4 * aIdx < 4 * zIdx) by omega, show 4 * aIdx + 4 = 4 * (aIdx + 1) by omega]
  have hPBit0 : (pVal &&& 2147483648#64) = 0#64 := bv32_bit31_zero_of_lt hPVal (by omega)
  have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
  rw [hZeffSel, hPBit0, hMagic]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- `b350` → `b351` (first iteration: `d = aIdx`).
  prog_steps_block
  let v32 : BitVec 32 := limbs.headD 0#32
  have hvLt : v32.toNat < BASE := by
    cases limbs with
    | nil => simp [v32, BASE]
    | cons l0 rest => exact hLimbsLt l0 (by simp)
  have hFocus := bigBufOwn_read_e_head bigBase rIdx aIdx zIdx zPad limbs (by omega) hAZ hLen
  refine Entails.trans (by sep_perm : _ ⊢
      BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
  refine Entails.trans (sepConj_mono hFocus (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full v32 ∗
      ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full v32 -∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) ∗
       printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full v32 -∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)) ∗
       ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full v32) ∗
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  -- `firstDs = fmtU32MinDigits v32.toNat` (`1 ≤ firstDs.length ≤ 9`).
  let firstDs : List (BitVec 8) := fmtU32MinDigits v32.toNat
  have hFdBounds : 1 ≤ firstDs.length ∧ firstDs.length ≤ 9 := fmtU32MinDigits_length_bounds hvLt
  have hAt356 := b356_e_head_emit_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
    (ab := ab) (post := post) (cnt := cnt) (p' := p') (rIdx := rIdx) (aIdx := aIdx) (zIdx := zIdx)
    (zPad := zPad) (sPtr := sPtr) (fp := fp) (pVal := pVal) (wVal := wVal) (v8 := v8)
    (td := td) (acc := acc) (fl := fl) (t' := t') (e' := e') (limbs := limbs) (F := F)
    hab hBigNoWrap haLt hzLt hAZ hLen hLimbsLt hPVal hPLt heAbs hEnd
  dsimp only at hAt356
  -- Dispatch `v32 = 0` (`b355`) vs `v32 ≠ 0` (`b352 → b353 → b354`).
  by_cases hv0 : v32 = 0#32
  · simp only [hv0, beq_self_eq_true, ↓reduceIte]
    have hFd0 : firstDs = [0x30#8] := by simp [firstDs, hv0, fmtU32MinDigits_zero]
    have hCarve := uninit_carve_last_byte (ab 0 + 427#64) 8
    rw [bv64_add_ofNat_eq (ab 0) 427 8] at hCarve
    refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + 427#64) 9 ∗
        (BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
         printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗ F)) ?_
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    prog_steps_block
    have hLen1 : firstDs.length = 1 := by simp [hFd0]
    refine Entails.trans (by rw [hFd0]; sep_perm : _ ⊢
        ptsToUninit (ab 0 + 427#64) (9 - firstDs.length) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - firstDs.length)) .full firstDs ∗
        printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
        ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
        ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
        BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
    have hLen1' : (fmtU32MinDigits (limbs.headD 0#32).toNat).length = 1 := hLen1
    rw [hLen1]; rw [hLen1'] at hAt356
    exact hAt356
  · have hvPos : 0 < v32.toNat :=
      Nat.pos_of_ne_zero (fun h => hv0 (BitVec.eq_of_toNat_eq (by simpa using h)))
    have hBeq0 : (v32 == 0#32) = false := by simp [hv0]
    simp only [hBeq0, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hV64 : BitVec.zeroExtend 64 v32 = BitVec.ofNat 64 v32.toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    have hFdPos : firstDs = fmtDecDigitsRaw v32.toNat := fmtU32MinDigits_pos hvPos hvLt
    rw [hV64]
    have hEmp : ptsTo (ab 0 + BitVec.ofNat 64 436) .full ([] : List (BitVec 8)) = emp := by
      simp [ptsTo_nil]
    refine Entails.trans (by simp only [List.length_nil, Nat.sub_zero, hEmp]; sep_perm : _ ⊢
        ptsToUninit (ab 0 + 427#64) (9 - ([] : List (BitVec 8)).length) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (436 - ([] : List (BitVec 8)).length)) .full [] ∗
        (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 288#64) .full (bigBase + BitVec.ofNat 64 (4 * zEffIdx)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
    refine b353_fmt_u_loop_ok v32.toNat [] hvPos hvLt (by rw [← hFdPos]; simp; omega) ?_
    simp only [List.length_nil, Nat.add_zero, List.append_nil, ← hFdPos]
    exact Entails.trans (by sep_perm) hAt356

/-! ### Section 7: Part 1 (`b302..b318`) & Top-Level `core_fp_emit_slots_ok` / `core_fp_emit_ok` -/

private theorem bv64_add_sub2 (base : BitVec 64) (a : Nat) (ha : 2 ≤ a) :
    (base + BitVec.ofNat 64 a) + 18446744073709551614#64 = base + BitVec.ofNat 64 (a - 2) := by
  have h2 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - 2) + 2#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [h2, BitVec.add_assoc, BitVec.add_assoc]
  have hz : (2#64 : BitVec 64) + 18446744073709551614#64 = 0#64 := by decide
  rw [hz, BitVec.add_zero]

private theorem bv32_xor_int32Max {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.ofNat 32 n ^^^ 2147483647#32 = BitVec.ofNat 32 (2 ^ 31 - 1 - n) := by
  have hMaskToNat : (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 := by
    rw [show (2147483647#32 : BitVec 32) = BitVec.ofNat 32 2147483647 from rfl, BitVec.toNat_ofNat]
  have hMaskBit : ∀ i, i < 32 → (2147483647#32 : BitVec 32).getLsbD i = decide (i < 31) := by
    intro i hi
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hMaskToNat, Nat.testBit_two_pow_sub_one]
  have hn31 : (BitVec.ofNat 32 n).getLsbD 31 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp only [show (31 : Nat) < 32 by omega, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : n / 2 ^ 31 = 0 := Nat.div_eq_of_lt hn
    simp [hdiv]
  have hEq : BitVec.ofNat 32 n ^^^ 2147483647#32 = (~~~(BitVec.ofNat 32 n)) &&& 2147483647#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and, hMaskBit i hi]
    by_cases h31 : i < 31
    · simp only [h31, decide_true]; cases (BitVec.ofNat 32 n).getLsbD i <;> rfl
    · have hi31 : i = 31 := by omega
      subst hi31; simp only [Nat.lt_irrefl, decide_false, hn31]; rfl
  rw [hEq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hMaskToNat, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_not,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv32_ofInt_toInt_eq {e : Int} (he : e.natAbs < 2 ^ 31) :
    (BitVec.ofInt 32 e).toInt = e := by
  rw [BitVec.toInt_ofInt]
  have h1 : -(2 ^ 31 : Int) ≤ e := by omega
  have h2 : e < 2 ^ 31 := by omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_and_not_ashr31 (e : Int) (he : e.natAbs < 2 ^ 31) :
    (BitVec.ofInt 32 e &&& ~~~(BitVec.sshiftRight (BitVec.ofInt 32 e) 31)) =
      BitVec.ofNat 32 (if e < 0 then 0 else e.toNat) := by
  have hToInt := bv32_ofInt_toInt_eq he
  by_cases hneg : e < 0
  · simp only [hneg, ↓reduceIte]
    have hMsb : (BitVec.ofInt 32 e).msb = true := by
      rw [BitVec.msb_eq_toInt]; simp [hToInt, hneg]
    have hSshr : BitVec.sshiftRight (BitVec.ofInt 32 e) 31 = BitVec.allOnes 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes]
      simp only [hi, decide_true, show ¬(32 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
      by_cases h0 : i = 0
      · subst h0; simp only [Nat.add_zero, show (31 : Nat) < 32 by omega, ↓reduceIte]
        simpa [BitVec.msb_eq_getLsbD_last] using hMsb
      · simp [show ¬(31 + i < 32) by omega, hMsb]
    rw [hSshr]; simp
  · simp only [hneg, ↓reduceIte]
    have hMsb : (BitVec.ofInt 32 e).msb = false := by
      rw [BitVec.msb_eq_toInt]; simp [hToInt]; omega
    have hSshr : BitVec.sshiftRight (BitVec.ofInt 32 e) 31 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero]
      by_cases h0 : i = 0
      · subst h0; simp only [show ¬(32 ≤ 0) by omega, decide_false, Bool.not_false, Bool.true_and,
          Nat.add_zero, show (31 : Nat) < 32 by omega, ↓reduceIte]
        simpa [BitVec.msb_eq_getLsbD_last] using hMsb
      · simp [hMsb, show ¬(31 + i < 32) by omega]
    rw [hSshr]; simp only [BitVec.not_zero, BitVec.and_allOnes]
    have heNat : e = (e.toNat : Int) := by omega
    rw [heNat]; rfl

/-- Exponent digit-conversion loop (`b308` → `b309` → `b311`) into `ebuf` `[ab 0 + 415..427)`. -/
private theorem b308_ebuf_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x0 x21 x23 x25 x29 x19 x8 x28 x20 x22 x15 x16 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} :
    ∀ (n : Nat) (accBuf : List (BitVec 8)),
      0 < n → n < 2 ^ 31 → (fmtDecDigitsRaw n).length + accBuf.length ≤ 10 →
      (ptsToUninit (ab 0 + 415#64) (12 - ((fmtDecDigitsRaw n).length + accBuf.length)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - ((fmtDecDigitsRaw n).length + accBuf.length))) .full
         (fmtDecDigitsRaw n ++ accBuf) ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 311
         [Val.int .w64 x0, Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - ((fmtDecDigitsRaw n).length + accBuf.length))),
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 x19, Val.int .w64 x8,
          Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - ((fmtDecDigitsRaw n).length + accBuf.length))),
          Val.int .w64 x15, Val.int .w64 x16, Val.int .w64 x26, Val.int .w64 x24]) →
      (ptsToUninit (ab 0 + 415#64) (12 - accBuf.length) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)) .full accBuf ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 308
         [Val.int .w64 x0, Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)),
          Val.int .w64 x29, Val.v128 v8, Val.int .w64 x19, Val.int .w64 x8,
          Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)),
          Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 10#64, Val.int .w64 coreMagic10,
          Val.int .w64 x15, Val.int .w64 x16, Val.int .w64 x26, Val.int .w64 x24]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro accBuf hnPos hnLt hRoom hCont
    have hn20 : n < 10 ^ 20 := by omega
    have hRawStep := fmtDecDigitsRaw_pos_step hnPos hn20
    have hLenPos : 1 ≤ (fmtDecDigitsRaw n).length := by rw [hRawStep]; simp
    have hCarve : ptsToUninit (ab 0 + 415#64) (12 - accBuf.length) ⊢
        ptsToUninit (ab 0 + 415#64) (12 - (accBuf.length + 1)) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1))) 1 := by
      have h1 := uninit_carve_last_byte (ab 0 + 415#64) (12 - (accBuf.length + 1))
      rw [show 12 - (accBuf.length + 1) + 1 = 12 - accBuf.length by omega,
          bv64_add_ofNat_eq (ab 0) 415 (12 - (accBuf.length + 1)),
          show 415 + (12 - (accBuf.length + 1)) = 427 - (accBuf.length + 1) by omega] at h1
      exact h1
    have hAddrSub : (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1)) := by
      rw [bv64_add_sub1 (ab 0) (427 - accBuf.length) (by omega),
          show 427 - accBuf.length - 1 = 427 - (accBuf.length + 1) by omega]
    have hAddrSub1 : (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)) - 1#64 =
        ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1)) := by
      rw [show (1#64 : BitVec 64) = -18446744073709551615#64 by decide, BitVec.sub_neg]
      exact hAddrSub
    have hDiv := umulh_coreMagic10_shr3 (n := n) (by omega)
    have hDig := bv32_rem10_or48_trunc8 (n := n) (by omega)
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hAddrSub, hAddrSub1] at *
    have hPre := ptsTo_prepend_byte (ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1)))
      (BitVec.ofNat 8 (48 + n % 10)) accBuf
    rw [bv64_add_ofNat_eq (ab 0) (427 - (accBuf.length + 1)) 1,
        show 427 - (accBuf.length + 1) + 1 = 427 - accBuf.length by omega] at hPre
    rw [hDiv, hDig]
    have hUlt : (9#64 : BitVec 64).ult (BitVec.ofNat 64 n) = decide (9 < n) :=
      bv64_ult_of_lt (by decide) (by omega)
    rw [hUlt]
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (427 - (accBuf.length + 1))) .full [BitVec.ofNat 8 (48 + n % 10)] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - accBuf.length)) .full accBuf) ∗
        (ptsToUninit (ab 0 + 415#64) (12 - (accBuf.length + 1)) ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPre (Entails.refl _)) ?_
    by_cases hgt9 : 9 < n
    · simp only [hgt9, decide_true, ↓reduceIte]
      have hqPos : 0 < n / 10 := by omega
      have hqLt : n / 10 < n := Nat.div_lt_self hnPos (by decide)
      have hLenEq : (fmtDecDigitsRaw (n / 10)).length + (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length =
          (fmtDecDigitsRaw n).length + accBuf.length := by
        rw [hRawStep]; simp; omega
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 415#64) (12 - (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - (BitVec.ofNat 8 (48 + n % 10) :: accBuf).length)) .full
            (BitVec.ofNat 8 (48 + n % 10) :: accBuf) ∗ F) ?_
      refine ih (n / 10) hqLt (BitVec.ofNat 8 (48 + n % 10) :: accBuf) hqPos (by omega) (by omega) ?_
      rw [hLenEq]
      have hApp : fmtDecDigitsRaw (n / 10) ++ BitVec.ofNat 8 (48 + n % 10) :: accBuf =
          fmtDecDigitsRaw n ++ accBuf := by rw [hRawStep]; simp
      rw [hApp]; exact hCont
    · simp only [hgt9, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hRawEq : fmtDecDigitsRaw n = [BitVec.ofNat 8 (48 + n % 10)] := by
        rw [hRawStep, show n / 10 = 0 by omega, fmtDecDigitsRaw_zero, List.nil_append]
      have hLen1 : (fmtDecDigitsRaw n).length + accBuf.length = accBuf.length + 1 := by
        rw [hRawEq]; simp; omega
      rw [hLen1] at hCont
      have hApp : fmtDecDigitsRaw n ++ accBuf = BitVec.ofNat 8 (48 + n % 10) :: accBuf := by
        rw [hRawEq]; rfl
      rw [hApp] at hCont
      exact Entails.trans (by sep_perm) hCont

/-- Minimum-2-digit exponent zero-pad loop (`b313` → `b314`) into `ebuf` `[ab 0 + 425..427)`. -/
private theorem b313_ebuf_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {x0 x21 x23 x25 x29 x19 x8 x28 x20 x22 x15 x16 x26 x24 : BitVec 64} {v8 : BitVec 128}
    {F : SepProp} :
    ∀ (k : Nat) (accBuf : List (BitVec 8)),
      k + accBuf.length = 2 → 1 ≤ k →
      (ptsToUninit (ab 0 + 415#64) 10 ∗
       ptsTo (ab 0 + 425#64) .full (List.replicate k 0x30#8 ++ accBuf) ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 314
         [Val.int .w64 x0, Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
          Val.int .w64 (ab 0 + 425#64), Val.int .w64 x29, Val.v128 v8, Val.int .w64 x19,
          Val.int .w64 x8, Val.int .w64 x28, Val.int .w64 x20, Val.int .w64 x22,
          Val.int .w64 x15, Val.int .w64 x16, Val.int .w64 x26, Val.int .w64 x24]) →
      (ptsToUninit (ab 0 + 415#64) (10 + k) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (425 + k)) .full accBuf ∗ F ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 313
         [Val.int .w64 x0, Val.int .w64 x21, Val.int .w64 x23, Val.int .w64 x25,
          Val.int .w64 (ab 0 + BitVec.ofNat 64 (425 + k)), Val.int .w64 x29, Val.v128 v8,
          Val.int .w64 x19, Val.int .w64 x8, Val.int .w64 x28, Val.int .w64 x20,
          Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 accBuf.length), Val.int .w64 0x30#64,
          Val.int .w64 x15, Val.int .w64 x16, Val.int .w64 x26, Val.int .w64 x24]) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k' ih =>
    intro accBuf hSum _ hCont
    have hCarve := uninit_carve_last_byte (ab 0 + 415#64) (10 + k')
    rw [bv64_add_ofNat_eq (ab 0) 415 (10 + k'), show 415 + (10 + k') = 425 + k' by omega] at hCarve
    have hAddrSub : (ab 0 + BitVec.ofNat 64 (425 + (k' + 1))) + 18446744073709551615#64 =
        ab 0 + BitVec.ofNat 64 (425 + k') := by
      rw [bv64_add_sub1 (ab 0) (425 + (k' + 1)) (by omega), show 425 + (k' + 1) - 1 = 425 + k' by omega]
    refine Entails.trans (sepConj_mono hCarve (Entails.refl _)) ?_
    unfold CoreFpWpBlk
    prog_steps_block
    rw [hAddrSub] at *
    have hPre := ptsTo_prepend_byte (ab 0 + BitVec.ofNat 64 (425 + k')) 0x30#8 accBuf
    rw [bv64_add_ofNat_eq (ab 0) (425 + k') 1, show 425 + k' + 1 = 425 + (k' + 1) by omega] at hPre
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + BitVec.ofNat 64 (425 + k')) .full [0x30#8] ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (425 + (k' + 1))) .full accBuf) ∗
        (ptsToUninit (ab 0 + 415#64) (10 + k') ∗ F)) ?_
    refine Entails.trans (sepConj_mono hPre (Entails.refl _)) ?_
    cases k' with
    | zero =>
      have hLen1 : accBuf.length = 1 := by omega
      rw [hLen1]
      simp only [show (1#64 + 1#64 : BitVec 64).slt 2#64 = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.zero_add, List.replicate_one, List.singleton_append] at hCont
      exact Entails.trans (by sep_perm) hCont
    | succ k'' =>
      have hLen0 : accBuf.length = 0 := by omega
      have hK0 : k'' = 0 := by omega
      subst hK0; rw [hLen0]
      simp only [show (0#64 + 1#64 : BitVec 64).slt 2#64 = true by decide, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0 + 415#64) (10 + 1) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (425 + 1)) .full (0x30#8 :: accBuf) ∗ F) ?_
      have hRec := ih (0x30#8 :: accBuf) (by simp; omega) (by omega)
        (by simpa [show List.replicate 1 0x30#8 ++ 0x30#8 :: accBuf = List.replicate 2 0x30#8 ++ accBuf from rfl] using hCont)
      simpa [hLen0] using hRec

/-- Shared prefix/padding sequence (`b315..b318`) dispatching into `b319` (`%f`/`%F`) or
    `b349` (`%e`/`%E`). -/
private theorem b315_prefix_pad_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx : Nat}
    {sPtr x27 fp pVal wVal prefixPtr : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc prefixBytes : List (BitVec 8)} {fl t' : BitVec 32} {w : BitVec 32}
    {baseLen extraLen : Nat} {prefixDq : Dfrac} {F : SepProp}
    (hPlLe : prefixBytes.length ≤ 1)
    (hWVal : BitVec.truncate 32 wVal = w) (hWLt : w.toNat < 2 ^ 31)
    (hLenLt : prefixBytes.length + (baseLen + extraLen) < 2 ^ 31)
    (ht' : t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32)
    (hCont : ∀ (v8' : BitVec 128), v8'.truncate 64 = v8.truncate 64 →
      let l : Nat := prefixBytes.length + (baseLen + extraLen)
      let accPre : List (BitVec 8) :=
        acc ++
        List.replicate (zigPadLen w (BitVec.ofNat 32 l) fl) 0x20#8 ++
        prefixBytes ++
        List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) 0x30#8
      let preRes : SepProp :=
        sc.fileOwn true accPre ∗
        ptsTo prefixPtr prefixDq prefixBytes ∗
        ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
        ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
        ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU32 (ab 0 + 104#64) .full fl ∗
        ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
        ptsToUninit (ab 0 + 292#64) 4 ∗ F
      if (t' ||| 0x20#32) = 0x66#32 then
        preRes ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitF
            [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
             Val.int .w64 fp, Val.v128 v8',
             Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
             Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
             Val.int .w64 pVal, Val.int .w64 wVal]
      else
        preRes ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitE
            [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
             Val.int .w64 x27, Val.int .w64 fp, Val.v128 v8',
             Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
             Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
             Val.int .w64 pVal, Val.int .w64 wVal]) :
    (sc.fileOwn td acc ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 288#64) 8 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 315
      [Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr, Val.int .w64 sPtr,
       Val.int .w64 x27, Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       Val.int .w64 (BitVec.ofNat 64 baseLen),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 pVal, Val.int .w64 (BitVec.ofNat 64 extraLen),
       Val.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 p' ||| (fl &&& 8#32))),
       Val.int .w64 (BitVec.zeroExtend 64 (t' &&& 4294967263#32)),
       Val.int .w64 wVal] := by
  let bodyLen : Nat := baseLen + extraLen
  let l : Nat := prefixBytes.length + bodyLen
  -- Split `ptsToUninit (ab 0 + 288#64) 8` into `4 + 4` for `b316`'s `.w32` store.
  have hSplit288 : ptsToUninit (ab 0 + 288#64) 8 ⊢
      ptsToUninit (ab 0 + 288#64) 4 ∗ ptsToUninit (ab 0 + 292#64) 4 :=
    spatial_ptsToUninit_carve_prefix rfl (by bv_omega) (by omega) (by omega)
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 288#64) 8 ∗
      (sc.fileOwn td acc ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToUninit (ab 0 + 108#64) 4 ∗ F)) ?_
  refine Entails.trans (sepConj_mono hSplit288 (Entails.refl _)) ?_
  -- `b315`: overflow check `bodyLen > pl ^^^ 0x7fffffff` is FALSE.
  unfold CoreFpWpBlk
  prog_steps_block
  have hSumBody : BitVec.truncate 32 (BitVec.ofNat 64 extraLen) +
      BitVec.truncate 32 (BitVec.ofNat 64 baseLen) = BitVec.ofNat 32 bodyLen := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, bodyLen]; omega
  rw [hSumBody, bv32_xor_int32Max (by omega : prefixBytes.length < 2 ^ 31)]
  have hNoOvf : (BitVec.ofNat 32 (2 ^ 31 - 1 - prefixBytes.length)).slt (BitVec.ofNat 32 bodyLen) = false := by
    simp only [BitVec.slt,
      bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 (2 ^ 31 - 1 - prefixBytes.length)).toNat < 2 ^ 31),
      bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega : (BitVec.ofNat 32 bodyLen).toNat < 2 ^ 31),
      BitVec.toNat_ofNat, Int.ofNat_eq_natCast, decide_eq_false_iff_not]
    omega
  rw [hNoOvf]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- `b316`: spill `rPtr` (`+96`), `w15` (`+288`), `l` (`+108`), call `pad(' ', w, l, fl)`.
  prog_steps_block
  have hL32 : BitVec.ofNat 32 bodyLen + BitVec.ofNat 32 prefixBytes.length = BitVec.ofNat 32 l := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, l]; omega
  rw [hL32]
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc td acc 0x20#8 w (BitVec.ofNat 32 l) fl) => _
  · refine ⟨rfl, rfl, ?_, bv32_trunc_zext64 _, bv32_trunc_zext64 _, hWLt, ?_⟩
    · simpa using hWVal
    · simp only [BitVec.toNat_ofNat]; omega
  let td1 : Bool := td || decide (0 < zigPadLen w (BitVec.ofNat 32 l) fl)
  let acc1 : List (BitVec 8) := acc ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) fl) 0x20#8
  change sc.fileOwn td1 acc1 ∗
      ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
      ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
      ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗ _ ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢
      sc.fileOwn td1 acc1 ∗
      (ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 292#64) 4 ∗ F)) ?_
  refine Entails.trans (sepConj_mono (snFileOwn_expose_flag0 sc td1 acc1) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo sc.fAddr .full [0#8] ∗
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1) ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 292#64) 4 ∗ F)) ?_
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo sc.fAddr .full [0#8] -∗ sc.fileOwn td1 acc1) ∗ ptsTo sc.fAddr .full [0#8]) ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
      ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
      ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
      ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
      ptsToUninit (ab 0 + 292#64) 4 ∗ F) ?_
  refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
  simp only [bv64_flag0_check, Bool.false_eq_true, ↓reduceIte]
  -- `b317`: load `prefixPtr` from `[ab 0 + 80]`, call `__fwritex(prefixPtr, pl, f)`.
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_fwritex symAddr sc vc prefixPtr prefixDq td1 acc1 prefixBytes) => _r0
  · refine ⟨rfl, ?_, rfl, by omega, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · have := prefixPtr.isLt; omega
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
      (sc.fileOwn true (acc1 ++ prefixBytes) ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToU64 (ab 0 + 96#64) .full ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
       ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
       ptsToUninit (ab 0 + 292#64) 4 ∗ F) ∗
      ⌜_r0 = BitVec.ofNat 64 prefixBytes.length⌝) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  -- `b318`: load `fl` (`+104`) and `l` (`+108`), call `pad('0', w, l, fl ^^^ 0x10000)`.
  prog_steps_block
  prog_ext_call! (printfCoreFpEnvCtx_calls_pad symAddr sc vc true (acc1 ++ prefixBytes)
      0x30#8 w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) => _
  · refine ⟨rfl, rfl, ?_, bv32_trunc_zext64 _, bv32_trunc_zext64 _, hWLt, ?_⟩
    · simpa using hWVal
    · simp only [BitVec.toNat_ofNat]; omega
  prog_steps_block
  change sc.fileOwn (true || decide (0 < zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)))
      (acc1 ++ prefixBytes ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) 0x30#8) ∗ _ ⊢ _
  simp only [Bool.true_or]
  rcases ht' with rfl | rfl | rfl | rfl
  · simp only [show (0x66#32 &&& 4294967263#32 != 70#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hC := hCont
    simp only [show (0x66#32 ||| 0x20#32) = 0x66#32 by decide, ↓reduceIte] at hC
    exact Entails.trans (by sep_perm) (hC _ (by apply Eq.trans; assumption; apply Eq.trans <;> assumption))
  · simp only [show (0x46#32 &&& 4294967263#32 != 70#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hC := hCont
    simp only [show (0x46#32 ||| 0x20#32) = 0x66#32 by decide, ↓reduceIte] at hC
    exact Entails.trans (by sep_perm) (hC _ (by apply Eq.trans; assumption; apply Eq.trans <;> assumption))
  · simp only [show (0x65#32 &&& 4294967263#32 != 70#32) = true by decide, ↓reduceIte]
    have hC := hCont
    simp only [show ¬((0x65#32 ||| 0x20#32) = 0x66#32) by decide, ↓reduceIte] at hC
    exact Entails.trans (by sep_perm) (hC _ (by apply Eq.trans; assumption; apply Eq.trans <;> assumption))
  · simp only [show (0x45#32 &&& 4294967263#32 != 70#32) = true by decide, ↓reduceIte]
    have hC := hCont
    simp only [show ¬((0x45#32 ||| 0x20#32) = 0x66#32) by decide, ↓reduceIte] at hC
    exact Entails.trans (by sep_perm) (hC _ (by apply Eq.trans; assumption; apply Eq.trans <;> assumption))

/-- Minimal-footprint Phase 5 emit theorem (`b302` → `bLoop = 1`): consumes only the exact
    active emit stack slots (`+80`, `+92`, `+96`, `+104`, `+108..116`, `+216`, `+240`, `+288..296`,
    `+415..436`), `BigBufOwn`, `printfCoreFpRodataMem`, `prefixPtr`, and `sc.fileOwn`, reclaiming
    all mutated slots and `BigBufOwn` via `hReclaim` before handing off to `bLoop`. -/
public theorem core_fp_emit_slots_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt p' rIdx aIdx zIdx zMemIdx : Nat}
    {tVal sPtr x27Init fp pVal altVal wVal eVal prefixPtr : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc prefixBytes : List (BitVec 8)} {fl t' w : BitVec 32} {e' : Int}
    {limbs memLimbs : List (BitVec 32)} {prefixDq : Dfrac} {F F' : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hrLt : rIdx < 1844) (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (_hzMemLt : zMemIdx ≤ 1844)
    (hLimbsLt : LimbsLtBase limbs)
    (hZRel :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      ((t' ||| 0x20#32) = 0x66#32 ∧ limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hMemCov : (t' ||| 0x20#32) = 0x66#32 → aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)
    (hE : (limbs = [] → rIdx ≤ aIdx ∧ e' ≤ 0 ∧ ((t' ||| 0x20#32) ≠ 0x66#32 → e' = 0)) ∧
      (∀ l0 rest, limbs = l0 :: rest → 0 < l0.toNat ∧ e' = fmtFpCalcE aIdx rIdx limbs))
    (ht' : t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32)
    (hTVal : BitVec.truncate 32 tVal = t')
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hAltVal : BitVec.truncate 32 altVal = fl &&& 8#32)
    (hWVal : BitVec.truncate 32 wVal = w)
    (hEVal : BitVec.truncate 32 eVal = BitVec.ofInt 32 e')
    (hPlLe : prefixBytes.length ≤ 1)
    (hFlNorm : flPadMask fl ≠ 0x12000#32)
    (heAbs : e'.natAbs < 2 ^ 31)
    (hNoOvf : p' + (if e' < 0 then 0 else e'.toNat) + 20 < 2 ^ 31)
    (hWLt : w.toNat < 2 ^ 31)
    (hReclaim :
      (printfCoreFpRodataMem symAddr ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToUninit (ab 0 + 80#64) 8 ∗
       ptsToUninit (ab 0 + 92#64) 4 ∗
       ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 108#64) 4 ∗
       ptsToUninit (ab 0 + 112#64) 4 ∗
       ptsToUninit (ab 0 + 288#64) 8 ∗
       ptsToUninit (ab 0 + 415#64) 12 ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗
       ptsToUninit (ab 0 + 464#64) 7376 ∗ F) ⊢ |==> F')
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let body :=
        if (t' ||| 0x20#32) = 0x66#32 then fmtFpBodyF rIdx aIdx p' fl limbs
        else fmtFpBodyE p' fl t' e' limbs
      let outBytes := fmtFpPadWrap w fl prefixBytes body
      (sc.fileOwn true (acc ++ outBytes) ∗ F') ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr outBytes.length fp v8')) :
    (printfCoreFpRodataMem symAddr ∗
     sc.fileOwn td acc ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 112#64) 4 ∗
     ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
     ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
     ptsToUninit (ab 0 + 288#64) 8 ∗
     ptsToUninit (ab 0 + 415#64) 12 ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEntry
      (coreFpEmitArgs tVal cnt sc.fAddr sPtr x27Init fp v8
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx))
        pVal altVal wVal eVal) := by
  let bigBase := ab 0 + 464#64
  refine Entails.trans (by sep_perm : _ ⊢
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
       ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
       ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToU32 (ab 0 + 104#64) .full fl ∗
       ptsToUninit (ab 0 + 108#64) 4 ∗
       ptsToUninit (ab 0 + 112#64) 4 ∗
       ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
       ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
       ptsToUninit (ab 0 + 288#64) 8 ∗
       ptsToUninit (ab 0 + 415#64) 12 ∗
       ptsToUninit (ab 0 + 427#64) 9 ∗ F) ∗
      BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ?_
  refine bigBufOwn_extract_noWrap (fun hBigNoWrap => ?_)
  let body :=
    if (t' ||| 0x20#32) = 0x66#32 then fmtFpBodyF rIdx aIdx p' fl limbs
    else fmtFpBodyE p' fl t' e' limbs
  let outBytes := fmtFpPadWrap w fl prefixBytes body
  let pPart : Nat := if p' = 0 ∧ (fl &&& flAltForm) = 0#32 then 0 else 1 + p'
  have hOrZero : ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32) =
      decide (p' = 0 ∧ (fl &&& flAltForm) = 0#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]; dsimp [flAltForm]
    constructor
    · intro h
      have h1 : BitVec.ofNat 32 p' = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp only [BitVec.getLsbD_zero]; exact this.1
      have h2 : fl &&& 8#32 = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := congrArg (fun x => x.getLsbD i) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simp only [BitVec.getLsbD_zero]; exact this.2
      have hpz : p' = 0 := by have := congrArg BitVec.toNat h1; simp at this; omega
      exact ⟨hpz, h2⟩
    · rintro ⟨rfl, h2⟩; simp [h2]
  -- `b302`: store `fl &&& 8` at `[ab 0 + 112]`, overflow check on `p'` is FALSE → `b303`.
  unfold CoreFpWpBlk bFloatEmitEntry coreFpEmitArgs
  prog_steps_block
  rw [hPVal, hAltVal]
  change ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗ _ ⊢ _
  have hNoOvf302 :
      (if ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) != 0#32) = true
       then 2147483645#32 else 2147483646#32).slt (BitVec.ofNat 32 p') = false := by
    have hPToInt : (BitVec.ofNat 32 p').toInt = (p' : Int) := by
      rw [bv32_toInt_of_lt (by simp; omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p' < 2 ^ 32), Int.ofNat_eq_natCast]
    split
    · simp only [BitVec.slt, hPToInt, decide_eq_false_iff_not]
      have hC : (2147483645#32 : BitVec 32).toInt = 2147483645 := rfl
      rw [hC]; omega
    · simp only [BitVec.slt, hPToInt, decide_eq_false_iff_not]
      have hC : (2147483646#32 : BitVec 32).toInt = 2147483646 := rfl
      rw [hC]; omega
  rw [hNoOvf302]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- `b303`: compute `x8 = 1 + pPart`, `x16 = t' &&& 0xffffffdf`, dispatch `%f`/`%F` vs `%e`/`%E`.
  prog_steps_block
  rw [hTVal, hPVal]
  have hBaseX8 :
      BitVec.zeroExtend 64
        ((if ((BitVec.ofNat 32 p' ||| (fl &&& 8#32)) == 0#32) = true
          then BitVec.ofNat 32 p' else BitVec.ofNat 32 p' + 1#32) + 1#32) =
      BitVec.ofNat 64 (1 + pPart) := by
    rw [hOrZero]
    by_cases hno : p' = 0 ∧ (fl &&& flAltForm) = 0#32
    · obtain ⟨hp0, hfl0⟩ := hno
      simp [pPart, hp0, hfl0]
    · simp only [↓reduceIte, pPart, hno]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [hBaseX8]
  -- Split on `%f`/`%F` vs `%e`/`%E`.
  by_cases hIsF : (t' ||| 0x20#32) = 0x66#32
  · -- `%f`/`%F` path: `b304` → `b305` → `b315..b318` → `b319` (`core_fp_emit_f_ok`) → `b374` (`core_fp_emit_end_ok`).
    have hT70 : (t' &&& 4294967263#32) = 70#32 := by
      rcases ht' with rfl | rfl | rfl | rfl <;> simp at hIsF ⊢
    rw [hT70]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    -- `b304`: overflow check `e' > (1 + pPart) ^^^ 0x7fffffff` is FALSE → `b305`.
    prog_steps_block
    rw [hEVal]
    have hTruncBase : BitVec.truncate 32 (BitVec.ofNat 64 (1 + pPart)) = BitVec.ofNat 32 (1 + pPart) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hTruncBase, bv32_xor_int32Max (by dsimp [pPart]; split <;> omega : 1 + pPart < 2 ^ 31)]
    have hNoOvf304 :
        (BitVec.ofNat 32 (2 ^ 31 - 1 - (1 + pPart))).slt (BitVec.ofInt 32 e') = false := by
      have hPPLt : 1 + pPart < 2 ^ 31 - 18 := by dsimp [pPart]; split <;> omega
      have hMod : (2 ^ 31 - 1 - (1 + pPart)) % 2 ^ 32 = 2 ^ 31 - 1 - (1 + pPart) := by omega
      simp only [BitVec.slt, bv32_ofInt_toInt_eq heAbs,
        bv32_toInt_of_lt (by simp [BitVec.toNat_ofNat]; omega :
          (BitVec.ofNat 32 (2 ^ 31 - 1 - (1 + pPart))).toNat < 2 ^ 31),
        BitVec.toNat_ofNat, hMod, Int.ofNat_eq_natCast, decide_eq_false_iff_not]
      dsimp [pPart] at hPPLt ⊢
      by_cases hneg : e' < 0
      · omega
      · have hNoOvfPos : p' + e'.toNat + 20 < 2 ^ 31 := by simpa [hneg] using hNoOvf
        have hE' : e' = (e'.toNat : Int) := by omega
        rw [hE']; split <;> omega
    rw [hNoOvf304]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- `b305`: `x9 = max(e', 0)` → `b315`.
    prog_steps_block
    rw [hEVal, bv32_and_not_ashr31 e' heAbs]
    let eNonneg : Nat := if e' < 0 then 0 else e'.toNat
    have hZextE : BitVec.zeroExtend 64 (BitVec.ofNat 32 eNonneg) = BitVec.ofNat 64 eNonneg := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hZextE]
    have hBodyF : body = fmtFpBodyF rIdx aIdx p' fl limbs := by simp [body, hIsF]
    have hBodyFLen : (fmtFpBodyF rIdx aIdx p' fl limbs).length = (1 + pPart) + eNonneg := by
      rw [fmtFpBodyF_length rIdx aIdx p' fl e' limbs hLimbsLt
        ⟨fun h => let ⟨h1, h2, _⟩ := hE.1 h; ⟨h1, h2⟩, hE.2⟩]
      dsimp [pPart, eNonneg]; omega
    have hZRelF :
        (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
          memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
        (limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧ zMemIdx = aIdx + memLimbs.length) := by
      rcases hZRel with h1 | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    -- `b315..b318`: prefix & leading pad → `b319`.
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn td acc ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
        ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
        ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
        ptsToUninit (ab 0 + 96#64) 8 ∗
        ptsToU32 (ab 0 + 104#64) .full fl ∗
        ptsToUninit (ab 0 + 108#64) 4 ∗
        ptsToUninit (ab 0 + 288#64) 8 ∗
        (printfCoreFpRodataMem symAddr ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 415#64) 12 ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    rw [← hT70]
    refine b315_prefix_pad_ok (p' := p') (rIdx := rIdx) (aIdx := aIdx) (zIdx := zIdx)
      (baseLen := 1 + pPart) (extraLen := eNonneg)
      hPlLe hWVal hWLt (by dsimp [pPart, eNonneg]; split <;> omega) ht' ?_
    intro v8_1 hv8_1
    simp only [hIsF, ↓reduceIte]
    let l : Nat := prefixBytes.length + ((1 + pPart) + eNonneg)
    have hlEq : l = prefixBytes.length + body.length := by rw [hBodyF, hBodyFLen]
    let accPreF : List (BitVec 8) :=
      acc ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) fl) 0x20#8 ++
      prefixBytes ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) 0x30#8
    -- `b319` (`core_fp_emit_f_ok`) → `b374` (`core_fp_emit_end_ok`) → `bLoop (1)`.
    refine Entails.trans (by sep_perm : _ ⊢
        printfCoreFpRodataMem symAddr ∗
        sc.fileOwn true accPreF ∗
        ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
        ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
        ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗
        BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗
        (ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
         ptsToU32 (ab 0 + 104#64) .full fl ∗
         ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToUninit (ab 0 + 292#64) 4 ∗
         ptsToUninit (ab 0 + 415#64) 12 ∗ F)) ?_
    refine core_fp_emit_f_ok hab hBigNoWrap hrLt haLt hzLt hLimbsLt
      (fun h => (hE.1 h).1) hZRelF (hMemCov hIsF) hPVal (by omega) ?_
    intro v8_2 hv8_2
    refine Entails.trans (by sep_perm : _ ⊢
        sc.fileOwn true (accPreF ++ fmtFpBodyF rIdx aIdx p' fl limbs) ∗
        ptsToU32 (ab 0 + 104#64) .full fl ∗
        ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
        (printfCoreFpRodataMem symAddr ∗
         ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
         ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
         ptsToUninit (ab 0 + 292#64) 4 ∗
         ptsToUninit (ab 0 + 415#64) 12 ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs ∗ F)) ?_
    refine core_fp_emit_end_ok (F' := F') hWVal hWLt (by dsimp [l, pPart, eNonneg]; split <;> omega) ?_ ?_
    · -- Reclaim all mutated `%f` slots + `BigBufOwn` via `hReclaim`.
      have hRecSlots :
          (ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
           ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
           ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
           ptsToUninit (ab 0 + 292#64) 4 ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ⊢
          |==> (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 92#64) 4 ∗
                ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 4 ∗
                ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 7376) := by
        have h288 : (ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
            ptsToUninit (ab 0 + 292#64) 4) ⊢ |==> ptsToUninit (ab 0 + 288#64) 8 := by
          refine Entails.trans (sepConj_mono (AtomSep.ptsToU32_to_uninit _ _) (Entails.refl _)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          exact AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
        have hP := ProofLib.Arm64.V5.bupd_pair
          (AtomSep.ptsToU64_to_uninit (ab 0 + 80#64) prefixPtr)
          (ProofLib.Arm64.V5.bupd_pair
            (AtomSep.ptsToU32_to_uninit (ab 0 + 92#64) (BitVec.ofNat 32 prefixBytes.length))
            (ProofLib.Arm64.V5.bupd_pair
              (AtomSep.ptsToU64_to_uninit (ab 0 + 96#64) (bigBase + BitVec.ofNat 64 (4 * rIdx)))
              (ProofLib.Arm64.V5.bupd_pair
                (AtomSep.ptsToU32_to_uninit (ab 0 + 112#64) (fl &&& 8#32))
                (ProofLib.Arm64.V5.bupd_pair h288
                  (bigBufOwn_reclaim bigBase rIdx aIdx zMemIdx memLimbs)))))
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
            (ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             (ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
              (ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
               ((ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
                 ptsToUninit (ab 0 + 292#64) 4) ∗
                BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs))))) ?_
        exact Entails.trans hP (bupd_mono (by sep_perm))
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
           ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
           ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
           ptsToUninit (ab 0 + 292#64) 4 ∗
           BigBufOwn bigBase rIdx aIdx zMemIdx memLimbs) ∗
          (printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 4 ∗
           ptsToUninit (ab 0 + 415#64) 12 ∗ ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
      refine Entails.trans (sepConj_mono hRecSlots (Entails.refl _)) ?_
      exact AtomSep.goal_bupd_trans _ _ _ (bupd_frame_r _ _) (Entails.trans (by sep_perm) hReclaim)
    · intro v8' hv8'
      have hOutEq :
          accPreF ++ fmtFpBodyF rIdx aIdx p' fl limbs ++
          List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x2000#32)) 0x20#8 =
          acc ++ outBytes := by
        dsimp only [accPreF, outBytes]
        rw [← hBodyF, hlEq, fmtFpPadWrap_eq_zigPad w fl prefixBytes body hWLt
          (by rw [← hlEq]; dsimp [l, pPart, eNonneg]; split <;> omega)]
        simp [List.append_assoc]
      have hOutLen : outBytes.length = max w.toNat l := by
        rw [hlEq]
        exact fmtFpPadWrap_length w fl prefixBytes body hFlNorm hWLt
      simp only [Bool.true_or, hOutEq, ← hOutLen]
      exact hLoop v8' ((hv8'.trans hv8_2).trans hv8_1)
  · -- `%e`/`%E` path: `b306..b314` → `b315..b318` → `b349` (`core_fp_emit_e_ok`) → `b374` (`core_fp_emit_end_ok`).
    have hZRelE :
        zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
          memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32 := by
      rcases hZRel with h1 | ⟨hF, _⟩
      · exact h1
      · exact absurd hF hIsF
    rcases hZRelE with ⟨hzEq, hzLeMem, hMemEq⟩
    let zPad : Nat := zMemIdx - zIdx
    have hAZ : aIdx ≤ zIdx := by omega
    have hLen : limbs.length = zIdx - aIdx := by omega
    have hzMemEq : zMemIdx = zIdx + zPad := by omega
    have hMemEq' : memLimbs = limbs ++ List.replicate zPad 0#32 := hMemEq
    subst hMemEq'
    rw [hzMemEq]
    have hTNe70 : ((t' &&& 4294967263#32) != 70#32) = true := by
      rcases ht' with rfl | rfl | rfl | rfl <;> simp at hIsF ⊢
    rw [hTNe70]; simp only [↓reduceIte]
    -- `b306`: format `|e'|` into `ebuf` `[415..427)` (`e' = 0` → `b310`; `e' ≠ 0` → `b307..b309`) → `b311`.
    prog_steps_block
    rw [hEVal]
    let expDigs : List (BitVec 8) := if e' = 0 then [] else fmtDecDigitsRaw e'.natAbs
    have hDigsLenLe : expDigs.length ≤ 10 := by
      dsimp [expDigs]
      by_cases h0 : e' = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact fmtDecDigitsRaw_len_le_of_lt_pow10 10 e'.natAbs (by omega)
    let expBytes : List (BitVec 8) := fmtFpExpStr t' e'
    have hExpLen : 4 ≤ expBytes.length ∧ expBytes.length ≤ 12 := fmtFpExpStr_length_bounds t' e' heAbs
    -- Common continuation from `b311` once `expDigs` is in `[ab 0 + (427 - expDigs.length) .. ab 0 + 427)`.
    have hAt311 :
        (ptsToUninit (ab 0 + 415#64) (12 - expDigs.length) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)) .full expDigs ∗
         printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
         ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
         ptsToUninit (ab 0 + 96#64) 8 ∗
         ptsToU32 (ab 0 + 104#64) .full fl ∗
         ptsToUninit (ab 0 + 108#64) 4 ∗
         ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToUninit (ab 0 + 288#64) 8 ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 311
          [Val.int .w64 tVal, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr,
           Val.int .w64 sPtr, Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)),
           Val.int .w64 fp, Val.v128 v8, Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
           Val.int .w64 (BitVec.ofNat 64 (1 + pPart)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
           Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)), Val.int .w64 pVal,
           Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)),
           Val.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 p' ||| (fl &&& 8#32))),
           Val.int .w64 (BitVec.zeroExtend 64 (t' &&& 4294967263#32)),
           Val.int .w64 wVal, Val.int .w64 eVal] := by
      let expDigs2 : List (BitVec 8) := List.replicate (2 - expDigs.length) 0x30#8 ++ expDigs
      have hDigs2Bounds : 2 ≤ expDigs2.length ∧ expDigs2.length ≤ 10 := by
        dsimp [expDigs2]; simp only [List.length_append, List.length_replicate]; omega
      have hExpBytesEq : expBytes = [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8] ++ expDigs2 := by
        dsimp [expBytes, expDigs2, expDigs]; unfold fmtFpExpStr; dsimp only
        have hAbsEq : (if e' < 0 then (-e').toNat else e'.toNat) = e'.natAbs := by
          by_cases h : e' < 0 <;> simp [h] <;> omega
        rw [hAbsEq]
        by_cases h0 : e' = 0
        · rw [h0]; simp [natToBaseBytes_10_zero]
        · have hPos : 0 < e'.natAbs := by omega
          rw [natToBaseBytes_10_pos e'.natAbs 2 hPos (by omega)]
          simp only [h0, ↓reduceIte]
          by_cases hlt2 : (fmtDecDigitsRaw e'.natAbs).length < 2
          · simp [hlt2]
          · simp [hlt2, show 2 - (fmtDecDigitsRaw e'.natAbs).length = 0 by omega]
      -- Common continuation from `b314` once `expDigs2` is in `[ab 0 + (427 - expDigs2.length) .. ab 0 + 427)`.
      have hAt314 :
          (ptsToUninit (ab 0 + 415#64) (12 - expDigs2.length) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)) .full expDigs2 ∗
           printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
           ptsTo prefixPtr prefixDq prefixBytes ∗
           ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
           ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToU32 (ab 0 + 104#64) .full fl ∗
           ptsToUninit (ab 0 + 108#64) 4 ∗
           ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToUninit (ab 0 + 288#64) 8 ∗
           ptsToUninit (ab 0 + 427#64) 9 ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ⊢
          CoreFpWpBlk onExit symAddr sc vc ab post 314
            [Val.int .w64 tVal, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 sc.fAddr,
             Val.int .w64 sPtr, Val.int .w64 (ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)),
             Val.int .w64 fp, Val.v128 v8, Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * zIdx)),
             Val.int .w64 (BitVec.ofNat 64 (1 + pPart)),
             Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * rIdx)),
             Val.int .w64 (bigBase + BitVec.ofNat 64 (4 * aIdx)), Val.int .w64 pVal,
             Val.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 p' ||| (fl &&& 8#32))),
             Val.int .w64 (BitVec.zeroExtend 64 (t' &&& 4294967263#32)),
             Val.int .w64 wVal, Val.int .w64 eVal] := by
        have hExpLenEq : expBytes.length = expDigs2.length + 2 := by
          rw [hExpBytesEq]; simp
        -- Carve 2 bytes `[427 - expBytes.length .. 427 - expDigs2.length)` for `b314`'s coalesced `.w16` store (`t'` + sign).
        have hCarve2 : ptsToUninit (ab 0 + 415#64) (12 - expDigs2.length) ⊢
            ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) 2 := by
          have hS : ptsToUninit (ab 0 + 415#64) (12 - expDigs2.length) ⊢
              ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
              ptsToUninit ((ab 0 + 415#64) + BitVec.ofNat 64 (12 - expBytes.length)) 2 :=
            spatial_ptsToUninit_carve_prefix rfl rfl (by omega) (by omega)
          rwa [bv64_add_ofNat_eq (ab 0) 415 (12 - expBytes.length),
               show 415 + (12 - expBytes.length) = 427 - expBytes.length by omega] at hS
        refine Entails.trans (sepConj_mono hCarve2 (Entails.refl _)) ?_
        have hSub2 : ab 0 + BitVec.ofNat 64 (427 - expDigs2.length) + 18446744073709551614#64 =
            ab 0 + BitVec.ofNat 64 (427 - expBytes.length) := by
          rw [bv64_add_sub2 (ab 0) (427 - expDigs2.length) (by omega),
              show 427 - expDigs2.length - 2 = 427 - expBytes.length by omega]
        unfold CoreFpWpBlk
        prog_steps_block
        rw [hSub2] at *
        -- Coalesced `.w16` store wrote `[t'.truncate 8, signByte]` at `ab 0 + (427 - expBytes.length)`.
        have hTTrunc8 : BitVec.truncate 8 tVal = t'.truncate 8 := by
          rw [← hTVal]; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_setWidth]
        have hESlt0 : (BitVec.truncate 32 eVal).slt 0#32 = decide (e' < 0) := by
          rw [hEVal]; simp [BitVec.slt, bv32_ofInt_toInt_eq heAbs]
        have hSignByte :
            BitVec.truncate 8 (if (BitVec.truncate 32 eVal).slt 0#32 = true then 45#32 else 43#32) =
            (if e' < 0 then 0x2d#8 else 0x2b#8) := by
          rw [hESlt0]; by_cases h : e' < 0 <;> simp [h] <;> decide
        have hEnc2 :
            leBytes16
              (bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 tVal))
                (BitVec.zeroExtend 16 (BitVec.truncate 8 (if (BitVec.truncate 32 eVal).slt 0#32 = true then 45#32 else 43#32)))) =
            [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8] := by
          rw [hTTrunc8, hSignByte]
          have hPair : ∀ (a b : BitVec 8),
              leBytes16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b)) = [a, b] := by
            intro a b
            rw [ProofLib.V4.L2.bvInsertBits_pair_append (k := 8) a b]
            simp only [leBytes16, List.cons.injEq, and_true]
            constructor
            · apply BitVec.eq_of_getLsbD_eq; intro i hi
              rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
              simp only [hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
            · apply BitVec.eq_of_getLsbD_eq; intro i hi
              rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
              simp only [hi, decide_true, Bool.true_and, show ¬(8 + i < 8) by omega,
                ↓reduceIte, Nat.add_sub_cancel_left]
          exact hPair _ _
        rw [hEnc2]
        have hSubLen : (ab 0 + 427#64) - (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) =
            BitVec.ofNat 64 expBytes.length := by
          rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
              bv64_add_sub_add (ab 0) 427 (427 - expBytes.length) (by omega),
              show 427 - (427 - expBytes.length) = expBytes.length by omega]
        rw [hSubLen]
        have hTruncBase : BitVec.truncate 32 (BitVec.ofNat 64 (1 + pPart)) = BitVec.ofNat 32 (1 + pPart) := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hTruncBase, bv32_xor_int32Max (by dsimp [pPart]; split <;> omega : 1 + pPart < 2 ^ 31)]
        have hNoOvf314 :
            (BitVec.zeroExtend 64 (BitVec.ofNat 32 (2 ^ 31 - 1 - (1 + pPart)))).slt
              (BitVec.ofNat 64 expBytes.length) = false := by
          have hz : BitVec.zeroExtend 64 (BitVec.ofNat 32 (2 ^ 31 - 1 - (1 + pPart))) =
              BitVec.ofNat 64 (2 ^ 31 - 1 - (1 + pPart)) := by
            apply BitVec.eq_of_toNat_eq; simp; dsimp [pPart]; split <;> omega
          rw [hz]
          simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
          simp only [Nat.mod_eq_of_lt (by dsimp [pPart]; split <;> omega : 2 ^ 31 - 1 - (1 + pPart) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : expBytes.length < 2 ^ 64),
            show 2 * (2 ^ 31 - 1 - (1 + pPart)) < 2 ^ 64 by dsimp [pPart]; split <;> omega,
            show 2 * expBytes.length < 2 ^ 64 by omega, ↓reduceIte, decide_eq_false_iff_not]
          dsimp [pPart]; split <;> omega
        rw [hNoOvf314]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hBuildExp :
            (ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full
               [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8] ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)) .full expDigs2) ⊢
            ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes := by
          have hC := AtomSep.ptsTo_coalesce_entails (dq := .full)
            (addr1 := ab 0 + BitVec.ofNat 64 (427 - expBytes.length))
            (addr2 := ab 0 + BitVec.ofNat 64 (427 - expDigs2.length))
            (bs1 := [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8]) (bs2 := expDigs2)
            (by change ab 0 + BitVec.ofNat 64 (427 - expBytes.length) + BitVec.ofNat 64 2 =
                  ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)
                rw [bv64_add_ofNat_eq (ab 0) (427 - expBytes.length) 2,
                    show 427 - expBytes.length + 2 = 427 - expDigs2.length by omega])
          rwa [← hExpBytesEq] at hC
        -- `b315..b318`: prefix & leading pad → `b349` (`core_fp_emit_e_ok`) → `b374` (`core_fp_emit_end_ok`).
        have hBodyE : body = fmtFpBodyE p' fl t' e' limbs := by simp [body, hIsF]
        have hBodyELen : (fmtFpBodyE p' fl t' e' limbs).length = (1 + pPart) + expBytes.length :=
          fmtFpBodyE_length p' fl t' e' limbs hLimbsLt
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full
               [t'.truncate 8, if e' < 0 then 0x2d#8 else 0x2b#8] ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs2.length)) .full expDigs2) ∗
            (ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
             printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
             ptsTo prefixPtr prefixDq prefixBytes ∗
             ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             ptsToUninit (ab 0 + 96#64) 8 ∗
             ptsToU32 (ab 0 + 104#64) .full fl ∗
             ptsToUninit (ab 0 + 108#64) 4 ∗
             ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToUninit (ab 0 + 288#64) 8 ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine Entails.trans (sepConj_mono hBuildExp (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn td acc ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
            ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
            ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
            ptsToUninit (ab 0 + 96#64) 8 ∗
            ptsToU32 (ab 0 + 104#64) .full fl ∗
            ptsToUninit (ab 0 + 108#64) 4 ∗
            ptsToUninit (ab 0 + 288#64) 8 ∗
            (printfCoreFpRodataMem symAddr ∗
             ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine b315_prefix_pad_ok (p' := p') (rIdx := rIdx) (aIdx := aIdx) (zIdx := zIdx)
          (baseLen := 1 + pPart) (extraLen := expBytes.length)
          hPlLe hWVal hWLt (by dsimp [pPart]; split <;> omega) ht' ?_
        intro v8_1 hv8_1
        simp only [hIsF, ↓reduceIte]
        let l : Nat := prefixBytes.length + ((1 + pPart) + expBytes.length)
        have hlEq : l = prefixBytes.length + body.length := by rw [hBodyE, hBodyELen]
        let accPreE : List (BitVec 8) :=
          acc ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) fl) 0x20#8 ++
          prefixBytes ++ List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x10000#32)) 0x30#8
        -- `b349` (`core_fp_emit_e_ok`) → `b374` (`core_fp_emit_end_ok`) → `bLoop (1)`.
        refine Entails.trans (by sep_perm : _ ⊢
            printfCoreFpRodataMem symAddr ∗
            sc.fileOwn true accPreE ∗
            ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
            ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
            ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
            ptsToU32 (ab 0 + 288#64) .full (BitVec.ofNat 32 p' ||| (fl &&& 8#32)) ∗
            ptsToUninit (ab 0 + 292#64) 4 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
            ptsToUninit (ab 0 + 427#64) 9 ∗
            BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗
            (ptsTo prefixPtr prefixDq prefixBytes ∗
             ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU32 (ab 0 + 104#64) .full fl ∗
             ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
             ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗ F)) ?_
        refine core_fp_emit_e_ok hab hBigNoWrap haLt hzLt hAZ hLen hLimbsLt hPVal (by omega) heAbs ?_
        intro v8_2 hv8_2
        refine Entails.trans (by sep_perm : _ ⊢
            sc.fileOwn true (accPreE ++ fmtFpBodyE p' fl t' e' limbs) ∗
            ptsToU32 (ab 0 + 104#64) .full fl ∗
            ptsToU32 (ab 0 + 108#64) .full (BitVec.ofNat 32 l) ∗
            (printfCoreFpRodataMem symAddr ∗
             ptsTo prefixPtr prefixDq prefixBytes ∗
             ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToU64 (ab 0 + 288#64) .full
               (bigBase + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))) ∗
             ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine core_fp_emit_end_ok (F' := F') hWVal hWLt (by dsimp [l, pPart]; split <;> omega) ?_ ?_
        · -- Reclaim all mutated `%e` slots + `ebuf` + `BigBufOwn` via `hReclaim`.
          have hEbufRec :
              (ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
               ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes) ⊢
              |==> ptsToUninit (ab 0 + 415#64) 12 := by
            have hB := ptsTo_reclaim_suffix_buf (ab 0 + 415#64) 12 expBytes (by omega)
            rwa [bv64_add_ofNat_eq (ab 0) 415 (12 - expBytes.length),
                 show 415 + (12 - expBytes.length) = 427 - expBytes.length by omega] at hB
          have hP := ProofLib.Arm64.V5.bupd_pair
            (AtomSep.ptsToU64_to_uninit (ab 0 + 80#64) prefixPtr)
            (ProofLib.Arm64.V5.bupd_pair
              (AtomSep.ptsToU32_to_uninit (ab 0 + 92#64) (BitVec.ofNat 32 prefixBytes.length))
              (ProofLib.Arm64.V5.bupd_pair
                (AtomSep.ptsToU64_to_uninit (ab 0 + 96#64) (bigBase + BitVec.ofNat 64 (4 * rIdx)))
                (ProofLib.Arm64.V5.bupd_pair
                  (AtomSep.ptsToU32_to_uninit (ab 0 + 112#64) (fl &&& 8#32))
                  (ProofLib.Arm64.V5.bupd_pair
                    (AtomSep.ptsToU64_to_uninit (ab 0 + 288#64)
                      (bigBase + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))))
                    (ProofLib.Arm64.V5.bupd_pair hEbufRec
                      (bigBufOwn_reclaim bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32)))))))
          refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
               (ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
                (ptsToU64 (ab 0 + 96#64) .full (bigBase + BitVec.ofNat 64 (4 * rIdx)) ∗
                 (ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
                  (ptsToU64 (ab 0 + 288#64) .full
                     (bigBase + BitVec.ofNat 64 (4 * (if aIdx < zIdx then zIdx else aIdx + 1))) ∗
                   ((ptsToUninit (ab 0 + 415#64) (12 - expBytes.length) ∗
                     ptsTo (ab 0 + BitVec.ofNat 64 (427 - expBytes.length)) .full expBytes) ∗
                    BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32))))))) ∗
              (printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
               ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
               ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
               ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 108#64) 4 ∗
               ptsToUninit (ab 0 + 427#64) 9 ∗ F)) ?_
          refine Entails.trans (sepConj_mono hP (Entails.refl _)) ?_
          exact AtomSep.goal_bupd_trans _ _ _ (bupd_frame_r _ _) (Entails.trans (by sep_perm) hReclaim)
        · intro v8' hv8'
          have hOutEq :
              accPreE ++ fmtFpBodyE p' fl t' e' limbs ++
              List.replicate (zigPadLen w (BitVec.ofNat 32 l) (fl ^^^ 0x2000#32)) 0x20#8 =
              acc ++ outBytes := by
            dsimp only [accPreE, outBytes]
            rw [← hBodyE, hlEq, fmtFpPadWrap_eq_zigPad w fl prefixBytes body hWLt
              (by rw [← hlEq]; dsimp [l, pPart]; split <;> omega)]
            simp [List.append_assoc]
          have hOutLen : outBytes.length = max w.toNat l := by
            rw [hlEq]
            exact fmtFpPadWrap_length w fl prefixBytes body hFlNorm hWLt
          simp only [Bool.true_or, hOutEq, ← hOutLen]
          exact hLoop v8' ((hv8'.trans hv8_2).trans hv8_1)
      -- Now step `b311` (`expDigs.length > 1` → `b314`, else `b312 → b313 → b314`).
      unfold CoreFpWpBlk
      prog_steps_block
      have hDiff : (ab 0 + 427#64) - (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)) =
          BitVec.ofNat 64 expDigs.length := by
        rw [show (427#64 : BitVec 64) = BitVec.ofNat 64 427 from rfl,
            bv64_add_sub_add (ab 0) 427 (427 - expDigs.length) (by omega),
            show 427 - (427 - expDigs.length) = expDigs.length by omega]
      rw [hDiff]
      have hGt1 : (1#64 : BitVec 64).slt (BitVec.ofNat 64 expDigs.length) = decide (1 < expDigs.length) := by
        simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        simp only [show 1 % 2 ^ 64 = 1 by decide, Nat.mod_eq_of_lt (by omega : expDigs.length < 2 ^ 64),
          show 2 * 1 < 2 ^ 64 by decide, show 2 * expDigs.length < 2 ^ 64 by omega, ↓reduceIte, Int.ofNat_lt]
      rw [hGt1]
      by_cases hge2 : 1 < expDigs.length
      · simp only [hge2, decide_true, ↓reduceIte]
        have hEq2 : expDigs2 = expDigs := by dsimp [expDigs2]; simp [show 2 - expDigs.length = 0 by omega]
        simpa [hEq2] using hAt314
      · simp only [hge2, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [hDiff]
        have hKPos : 1 ≤ 2 - expDigs.length := by omega
        have hLen2 : expDigs2.length = 2 := by dsimp [expDigs2]; simp; omega
        rw [show 12 - expDigs.length = 10 + (2 - expDigs.length) by omega,
            show 427 - expDigs.length = 425 + (2 - expDigs.length) by omega]
        refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 415#64) (10 + (2 - expDigs.length)) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (425 + (2 - expDigs.length))) .full expDigs ∗
            (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
             ptsTo prefixPtr prefixDq prefixBytes ∗
             ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
             ptsToUninit (ab 0 + 96#64) 8 ∗
             ptsToU32 (ab 0 + 104#64) .full fl ∗
             ptsToUninit (ab 0 + 108#64) 4 ∗
             ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
             ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
             ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
             ptsToUninit (ab 0 + 288#64) 8 ∗
             ptsToUninit (ab 0 + 427#64) 9 ∗
             BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
        refine b313_ebuf_pad_ok (2 - expDigs.length) expDigs (by omega) hKPos ?_
        have h425 : ab 0 + BitVec.ofNat 64 (427 - expDigs2.length) = ab 0 + 425#64 := by
          rw [hLen2]
        have h10 : 12 - expDigs2.length = 10 := by omega
        rw [h425, h10] at hAt314
        exact Entails.trans (by sep_perm) hAt314
    -- Dispatch `e' = 0` (`b310` → `b311`) vs `e' ≠ 0` (`b307 → b308 → b309 → b311`).
    have hE0 : (BitVec.ofInt 32 e' == 0#32) = decide (e' = 0) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; have := congrArg BitVec.toInt h; rw [bv32_ofInt_toInt_eq heAbs] at this; exact this
      · rintro rfl; rfl
    rw [hE0]
    by_cases he0 : e' = 0
    · simp only [he0, decide_true, ↓reduceIte]
      prog_steps_block
      have hDigsNil : expDigs = [] := by simp [expDigs, he0]
      have hEmp : ptsTo (ab 0 + 427#64) .full ([] : List (BitVec 8)) = emp := by simp [ptsTo_nil]
      refine Entails.trans (by simp only [hDigsNil, List.length_nil, Nat.sub_zero, hEmp]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 415#64) (12 - expDigs.length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - expDigs.length)) .full expDigs ∗
          printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
          ptsTo prefixPtr prefixDq prefixBytes ∗
          ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
          ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
          ptsToUninit (ab 0 + 96#64) 8 ∗
          ptsToU32 (ab 0 + 104#64) .full fl ∗
          ptsToUninit (ab 0 + 108#64) 4 ∗
          ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToUninit (ab 0 + 288#64) 8 ∗
          ptsToUninit (ab 0 + 427#64) 9 ∗
          BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F) ?_
      simpa [hDigsNil] using hAt311
    · simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hEVal]
      have hAbs :
          BitVec.zeroExtend 64
            (if (0#32).sle (BitVec.ofInt 32 e') = true then BitVec.ofInt 32 e' else -BitVec.ofInt 32 e') =
          BitVec.ofNat 64 e'.natAbs := by
        have hSle : (0#32).sle (BitVec.ofInt 32 e') = decide (0 ≤ e') := by
          simp [BitVec.sle, bv32_ofInt_toInt_eq heAbs]
        rw [hSle]
        by_cases hneg : e' < 0
        · simp only [show ¬(0 ≤ e') by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hNegEq : -BitVec.ofInt 32 e' = BitVec.ofNat 32 e'.natAbs := by
            rw [← BitVec.ofInt_neg, show -e' = (e'.natAbs : Int) by omega]; rfl
          rw [hNegEq]; apply BitVec.eq_of_toNat_eq; simp; omega
        · simp only [show 0 ≤ e' by omega, decide_true, ↓reduceIte]
          have hPosEq : BitVec.ofInt 32 e' = BitVec.ofNat 32 e'.natAbs := by
            rw [show e' = (e'.natAbs : Int) by omega]; rfl
          rw [hPosEq]; apply BitVec.eq_of_toNat_eq; simp; omega
      have hMagic : (14757395258967641293#64 : BitVec 64) = coreMagic10 := rfl
      rw [hAbs, hMagic]
      have hDigsPos : expDigs = fmtDecDigitsRaw e'.natAbs := by simp [expDigs, he0]
      have hEmp : ptsTo (ab 0 + 427#64) .full ([] : List (BitVec 8)) = emp := by simp [ptsTo_nil]
      refine Entails.trans (by simp only [List.length_nil, Nat.sub_zero, hEmp]; sep_perm : _ ⊢
          ptsToUninit (ab 0 + 415#64) (12 - ([] : List (BitVec 8)).length) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (427 - ([] : List (BitVec 8)).length)) .full [] ∗
          (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
           ptsTo prefixPtr prefixDq prefixBytes ∗
           ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
           ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToU32 (ab 0 + 104#64) .full fl ∗
           ptsToUninit (ab 0 + 108#64) 4 ∗
           ptsToU32 (ab 0 + 112#64) .full (fl &&& 8#32) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToUninit (ab 0 + 288#64) 8 ∗
           ptsToUninit (ab 0 + 427#64) 9 ∗
           BigBufOwn bigBase rIdx aIdx (zIdx + zPad) (limbs ++ List.replicate zPad 0#32) ∗ F)) ?_
      refine b308_ebuf_loop_ok e'.natAbs [] (by omega) heAbs (by rw [← hDigsPos]; simp; omega) ?_
      simp only [List.length_nil, Nat.add_zero, List.append_nil, ← hDigsPos]
      exact Entails.trans (by sep_perm) hAt311

/-- Complete Phase 5 emit theorem (`b302` → `bLoop = 1`) with full `CoreFrameLoop` reclaim:
    handles length/overflow guards, exponent formatting (`ebuf`), leading space/zero padding,
    prefix emit, `%f`/`%F` and `%e`/`%E` decimal body emit, trailing space padding, `BigBufOwn`
    and `FloatFrameActive` reclaim back into `CoreFrameLoop`, and handoff to `hLoop` at `bLoop`. -/
public theorem core_fp_emit_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {apAddr nlArgAddr nlTypeAddr : BitVec 64}
    {cnt p' rIdx aIdx zIdx zMemIdx : Nat}
    {tVal sPtr x27Init fp pVal altVal wVal eVal prefixPtr : BitVec 64} {v8 : BitVec 128}
    {td : Bool} {acc prefixBytes : List (BitVec 8)} {fl t' w : BitVec 32} {e' : Int}
    {limbs memLimbs : List (BitVec 32)} {prefixDq : Dfrac} {F : SepProp}
    (hab : (ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hrLt : rIdx < 1844) (haLt : aIdx < 1844) (hzLt : zIdx ≤ 1844) (hzMemLt : zMemIdx ≤ 1844)
    (hLimbsLt : LimbsLtBase limbs)
    (hZRel :
      (zIdx = aIdx + limbs.length ∧ zIdx ≤ zMemIdx ∧
        memLimbs = limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∨
      ((t' ||| 0x20#32) = 0x66#32 ∧ limbs = [] ∧ rIdx < zIdx ∧ zIdx ≤ aIdx ∧
        zMemIdx = aIdx + memLimbs.length))
    (hMemCov : (t' ||| 0x20#32) = 0x66#32 → aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)
    (hE : (limbs = [] → rIdx ≤ aIdx ∧ e' ≤ 0 ∧ ((t' ||| 0x20#32) ≠ 0x66#32 → e' = 0)) ∧
      (∀ l0 rest, limbs = l0 :: rest → 0 < l0.toNat ∧ e' = fmtFpCalcE aIdx rIdx limbs))
    (ht' : t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32)
    (hTVal : BitVec.truncate 32 tVal = t')
    (hPVal : BitVec.truncate 32 pVal = BitVec.ofNat 32 p')
    (hAltVal : BitVec.truncate 32 altVal = fl &&& 8#32)
    (hWVal : BitVec.truncate 32 wVal = w)
    (hEVal : BitVec.truncate 32 eVal = BitVec.ofInt 32 e')
    (hPlLe : prefixBytes.length ≤ 1)
    (hFlNorm : flPadMask fl ≠ 0x12000#32)
    (heAbs : e'.natAbs < 2 ^ 31)
    (hNoOvf : p' + (if e' < 0 then 0 else e'.toNat) + 20 < 2 ^ 31)
    (hWLt : w.toNat < 2 ^ 31)
    (hLoop : ∀ v8' : BitVec 128, v8'.truncate 64 = v8.truncate 64 →
      let body :=
        if (t' ||| 0x20#32) = 0x66#32 then fmtFpBodyF rIdx aIdx p' fl limbs
        else fmtFpBodyE p' fl t' e' limbs
      let outBytes := fmtFpPadWrap w fl prefixBytes body
      (printfCoreFpRodataMem symAddr ∗
       ptsTo prefixPtr prefixDq prefixBytes ∗
       sc.fileOwn true (acc ++ outBytes) ∗
       CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr outBytes.length fp v8')) :
    (printfCoreFpRodataMem symAddr ∗
     sc.fileOwn td acc ∗
     ptsTo prefixPtr prefixDq prefixBytes ∗
     ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
     ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
     ptsToU64 (ab 0 + 256#64) .full apAddr ∗
     ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
     ptsToUninit (ab 0 + 360#64) 24 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗
     FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0) 80 ∗
     ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 112#64) 4 ∗
     ptsToUninit (ab 0 + 116#64) 20 ∗
     ptsToUninit (ab 0 + 288#64) 8 ∗
     ptsToUninit (ab 0 + 296#64) 64 ∗
     ptsToUninit (ab 0 + 392#64) 8 ∗
     ptsToUninit (ab 0 + 400#64) 15 ∗
     ptsToUninit (ab 0 + 415#64) 12 ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     ptsToUninit (ab 0 + 436#64) 28 ∗
     BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToUninit (ab 1 + 4#64) 4 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEntry
      (coreFpEmitArgs tVal cnt sc.fAddr sPtr x27Init fp v8
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx))
        pVal altVal wVal eVal) := by
  -- Extract `+216` and `+240` from `FloatPrologueConst`, delegate to `core_fp_emit_slots_ok`,
  -- then coalesce all uninit regions back into `FloatFrameActive` → `CoreFrameDead` → `CoreFrameLoop`.
  unfold FloatPrologueConst
  refine Entails.trans (by sep_perm : _ ⊢
      printfCoreFpRodataMem symAddr ∗
      sc.fileOwn td acc ∗
      ptsTo prefixPtr prefixDq prefixBytes ∗
      ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
      ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 prefixBytes.length) ∗
      ptsToUninit (ab 0 + 96#64) 8 ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToUninit (ab 0 + 108#64) 4 ∗
      ptsToUninit (ab 0 + 112#64) 4 ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToUninit (ab 0 + 288#64) 8 ∗
      ptsToUninit (ab 0 + 415#64) 12 ∗
      ptsToUninit (ab 0 + 427#64) 9 ∗
      BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx memLimbs ∗
      (ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToU64 (ab 0 + 256#64) .full apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
       ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗
       ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
       ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
       ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
       ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
       ptsToUninit (ab 0 + 192#64) 4 ∗
       ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
       ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
       ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
       ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
       ptsToUninit (ab 0 + 264#64) 4 ∗
       ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
       ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 88#64) 4 ∗
       ptsToUninit (ab 0 + 116#64) 20 ∗ ptsToUninit (ab 0 + 296#64) 64 ∗
       ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 15 ∗
       ptsToUninit (ab 0 + 436#64) 28 ∗ ptsToUninit (ab 1) 4 ∗
       ptsToUninit (ab 1 + 4#64) 4 ∗ F)) ?_
  refine core_fp_emit_slots_ok
    (F' := printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
           CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ F)
    hab.1 hrLt haLt hzLt hzMemLt hLimbsLt hZRel hMemCov hE ht'
    hTVal hPVal hAltVal hWVal hEVal hPlLe hFlNorm heAbs hNoOvf hWLt ?_ ?_
  · -- Reassemble `FloatFrameActive` + `FloatPrologueConst` → `CoreFrameDead` → `CoreFrameLoop`.
    have h104 : (ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
        ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToUninit (ab 0 + 92#64) 4 ∗
        ptsToUninit (ab 0 + 96#64) 8) ⊢ ptsToUninit (ab 0) 104 := by
      have c1 : (ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 8) ⊢ ptsToUninit (ab 0) 88 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 80) (n := 8) (by bv_omega)
      have c2 : (ptsToUninit (ab 0) 88 ∗ ptsToUninit (ab 0 + 88#64) 4) ⊢ ptsToUninit (ab 0) 92 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 88) (n := 4) (by bv_omega)
      have c3 : (ptsToUninit (ab 0) 92 ∗ ptsToUninit (ab 0 + 92#64) 4) ⊢ ptsToUninit (ab 0) 96 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 92) (n := 4) (by bv_omega)
      have c4 : (ptsToUninit (ab 0) 96 ∗ ptsToUninit (ab 0 + 96#64) 8) ⊢ ptsToUninit (ab 0) 104 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 96) (n := 8) (by bv_omega)
      refine Entails.trans (by sep_perm : _ ⊢
          ((((ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 8) ∗ ptsToUninit (ab 0 + 88#64) 4) ∗
            ptsToUninit (ab 0 + 92#64) 4) ∗ ptsToUninit (ab 0 + 96#64) 8)) ?_
      exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono c1 (Entails.refl _)) c2) (Entails.refl _)) c3) (Entails.refl _)) c4
    have h28 : (ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 4 ∗
        ptsToUninit (ab 0 + 116#64) 20) ⊢ ptsToUninit (ab 0 + 108#64) 28 := by
      have c1 : (ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 4) ⊢ ptsToUninit (ab 0 + 108#64) 8 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4) (by bv_omega)
      have c2 : (ptsToUninit (ab 0 + 108#64) 8 ∗ ptsToUninit (ab 0 + 116#64) 20) ⊢ ptsToUninit (ab 0 + 108#64) 28 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 20) (by bv_omega)
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono c1 (Entails.refl _)) c2)
    have h72 : (ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 64) ⊢
        ptsToUninit (ab 0 + 288#64) 72 :=
      AtomSep.ptsToUninit_coalesce_entails (m := 8) (n := 64) (by bv_omega)
    have h64 : (ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12 ∗
        ptsToUninit (ab 0 + 427#64) 9 ∗ ptsToUninit (ab 0 + 436#64) 28) ⊢
        ptsToUninit (ab 0 + 400#64) 64 := by
      have c1 : (ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12) ⊢ ptsToUninit (ab 0 + 400#64) 27 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 15) (n := 12) (by bv_omega)
      have c2 : (ptsToUninit (ab 0 + 400#64) 27 ∗ ptsToUninit (ab 0 + 427#64) 9) ⊢ ptsToUninit (ab 0 + 400#64) 36 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 27) (n := 9) (by bv_omega)
      have c3 : (ptsToUninit (ab 0 + 400#64) 36 ∗ ptsToUninit (ab 0 + 436#64) 28) ⊢ ptsToUninit (ab 0 + 400#64) 64 :=
        AtomSep.ptsToUninit_coalesce_entails (m := 36) (n := 28) (by bv_omega)
      refine Entails.trans (by sep_perm : _ ⊢
          (((ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12) ∗
            ptsToUninit (ab 0 + 427#64) 9) ∗ ptsToUninit (ab 0 + 436#64) 28)) ?_
      exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono c1 (Entails.refl _)) c2) (Entails.refl _)) c3
    refine Entails.trans ?_ (bupd_intro _)
    unfold CoreFrameLoop CoreFrameStatic
    have hDead := coreFrameDead_reclaim_float ab nlArgAddr nlTypeAddr
    unfold FloatPrologueConst FloatFrameActive at hDead
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 4 ∗
          ptsToUninit (ab 0 + 92#64) 4 ∗ ptsToUninit (ab 0 + 96#64) 8) ∗
         (ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 4 ∗ ptsToUninit (ab 0 + 116#64) 20) ∗
         (ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 64) ∗
         (ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12 ∗
          ptsToUninit (ab 0 + 427#64) 9 ∗ ptsToUninit (ab 0 + 436#64) 28)) ∗
        (printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         ptsToU64 (ab 0 + 256#64) .full apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsToUninit (ab 0 + 384#64) 8 ∗
         ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
         ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
         ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
         ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
         ptsToUninit (ab 0 + 192#64) 4 ∗ ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
         ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
         ptsToUninit (ab 0 + 264#64) 4 ∗ ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
         ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
         ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono h104 (sepConj_mono h28 (sepConj_mono h72 h64))) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
          ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
          ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
          ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
          ptsToUninit (ab 0 + 192#64) 4 ∗ ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
          ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
          ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
          ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
          ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
          ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
          ptsToUninit (ab 0 + 264#64) 4 ∗ ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val) ∗
         (ptsToUninit (ab 0) 104 ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
          ptsToUninit (ab 0 + 288#64) 72 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToUninit (ab 0 + 400#64) 64 ∗ ptsToUninit (ab 0 + 464#64) 7376 ∗
          ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4)) ∗
        (printfCoreFpRodataMem symAddr ∗ ptsTo prefixPtr prefixDq prefixBytes ∗
         ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         ptsToU64 (ab 0 + 256#64) .full apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsToUninit (ab 0 + 384#64) 8 ∗ F)) ?_
    refine Entails.trans (sepConj_mono hDead (Entails.refl _)) ?_
    have hPure : (emp : SepProp) ⊢ ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ :=
      pure_intro hab
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
    refine Entails.trans (sepConj_mono hPure (Entails.refl _)) ?_
    sep_perm
  · intro v8' hv8'
    exact Entails.trans (by sep_perm) (hLoop v8' hv8')

end VerifiedLibraries.Musl.Snprintf.Zig
