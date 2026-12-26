/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEnv
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpSpecial
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel

import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpExtract
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpScale
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpRoundTail
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpRound
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpEmit
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpExtract
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.StackFrame
import ProofLib.Core.BV.Solve

/-!
# End-to-End Decimal Floating-Point Arm (`bFloatEntry` → `bLoop`) for Zig/Musl `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFp`)

Composes the five verified ProofLib V5 (`MidProg` / `CoreFpWpBlk`) phases of musl 1.2.5 `fmt_fp`
inlined inside `zigPrintfCore` (`ZigFmtFpSpecial`, `ZigFmtFpExtract`, `ZigFmtFpScale`,
`ZigFmtFpRound`, and `ZigFmtFpEmit`) for every `binary128` input `y : BitVec 128` (finite, zero,
subnormal, `±∞`, and `NaN`) and every decimal conversion specifier (`e`/`E`/`f`/`F`/`g`/`G`),
producing exact `FmtFp.fmtFpDecBytes y w p fl t` and reclaiming `CoreFrameLoop`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Pure.FmtFp
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. Public Entry Frame Layout (`CoreFrameFloatEntry`) -/

public section

/-- Complete local stack frame layout at `bFloatEntry` (`b102`, right after `pop_arg` wrote the
    16-byte `long double` argument `y` into `ab 0 + 384#64`). Covers every byte of `CoreFrameLoop`
    with `arg[0..16)` (`+384..+400`) holding `y`. -/
@[expose] def CoreFrameFloatEntry (ab : AllocaId → BitVec 64)
    (apAddr nlArgAddr nlTypeAddr : BitVec 64) (y : BitVec 128) : SepProp :=
  ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
  ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
  ptsToU64 (ab 0 + 256#64) .full apAddr ∗
  ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
  FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
  FloatFrameActiveNoArg ab ∗
  ptsToUninit (ab 0 + 104#64) 4 ∗
  ptsToUninit (ab 0 + 360#64) 24 ∗
  ptsToU128 (ab 0 + 384#64) .full y

/-- Split `CoreFrameLoop` into the 16-byte `arg` slot (`ab 0 + 384#64`, ready for `pop_arg` to
    write `y`) plus the remaining static and float-scratch frame slots. -/
theorem coreFrameLoop_split_float_arg (ab : AllocaId → BitVec 64)
    (apAddr nlArgAddr nlTypeAddr : BitVec 64) :
    CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ⊢
      ptsToUninit (ab 0 + 384#64) 16 ∗
      (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
       ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
       ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
       ptsToU64 (ab 0 + 256#64) .full apAddr ∗
       ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
       FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
       FloatFrameActiveNoArg ab ∗
       ptsToUninit (ab 0 + 104#64) 4 ∗
       ptsToUninit (ab 0 + 360#64) 24) := by
  unfold CoreFrameLoop CoreFrameStatic
  refine Entails.trans (by sep_perm :
      _ ⊢ CoreFrameDead ab nlArgAddr nlTypeAddr ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ _) ?_
  refine Entails.trans (sepConj_mono (coreFrameDead_split_float ab nlArgAddr nlTypeAddr)
    (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ FloatFrameActive ab ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ _) ?_
  refine Entails.trans (sepConj_mono (floatFrameActive_split_arg ab) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8) ∗ _) ?_
  refine Entails.trans (sepConj_mono (coreArg16_join (ab 0)) (Entails.refl _)) ?_
  sep_perm

end

/-! ## 2. Pure Invariants for Flags, Extraction, Scaling, Rounding, & `%g` Adjustment -/

private theorem flPadMask_ne_both_of_flNorm {fl : BitVec 32}
    (hFlNorm : (fl &&& flLeftAdj) ≠ 0#32 → (fl &&& flZeroPad) = 0#32) :
    flPadMask fl ≠ 0x12000#32 := by
  unfold flPadMask flLeftAdj flZeroPad at *
  intro hEq
  have h13 : (fl &&& 0x2000#32).getLsbD 13 = true := by
    have := congrArg (fun x : BitVec 32 => x.getLsbD 13) hEq
    simpa [BitVec.getLsbD_and] using this
  have hL : (fl &&& 0x2000#32) ≠ 0#32 := by
    intro h0; rw [h0] at h13; simp at h13
  have hZ := hFlNorm hL
  have h16a : (fl &&& 0x10000#32).getLsbD 16 = true := by
    have := congrArg (fun x : BitVec 32 => x.getLsbD 16) hEq
    simpa [BitVec.getLsbD_and] using this
  rw [hZ] at h16a
  simp at h16a

private theorem fmtFpPrefixBytes_length_le (y : BitVec 128) (fl : BitVec 32) :
    (fmtFpPrefixBytes y fl).length ≤ 1 := by
  unfold fmtFpPrefixBytes
  split
  · simp
  · split
    · simp
    · split <;> simp

private theorem shlLoop_aIdx_lo :
    ∀ (e2 aIdx : Nat) (ls : List (BitVec 32)),
      aIdx - (e2 + 28) / 29 ≤ (shlLoop e2 aIdx ls).1 := by
  intro e2
  induction e2 using Nat.strongRecOn with
  | ind e2 ih =>
    intro aIdx ls
    cases e2 with
    | zero => simp [shlLoop]
    | succ e2' =>
      rw [shlLoop]
      dsimp only
      have hshPos : 0 < min 29 (e2' + 1) := by omega
      have hrec := ih (e2' + 1 - min 29 (e2' + 1)) (by omega)
        (if (shlInner (min 29 (e2' + 1)) ls).1 != 0#32 then aIdx - 1 else aIdx)
        (stripTrailingZeroLimbs
          (if (shlInner (min 29 (e2' + 1)) ls).1 != 0#32
           then (shlInner (min 29 (e2' + 1)) ls).1 :: (shlInner (min 29 (e2' + 1)) ls).2
           else (shlInner (min 29 (e2' + 1)) ls).2))
      have hDiv : (e2' + 1 - min 29 (e2' + 1) + 28) / 29 + 1 = (e2' + 1 + 28) / 29 := by
        by_cases hle : e2' + 1 ≤ 29
        · have : min 29 (e2' + 1) = e2' + 1 := Nat.min_eq_right hle
          rw [this]; omega
        · have : min 29 (e2' + 1) = 29 := Nat.min_eq_left (by omega)
          rw [this]; omega
      by_cases hC : ((shlInner (min 29 (e2' + 1)) ls).fst != 0#32) = true <;>
        simp only [hC, ↓reduceIte, Bool.false_eq_true] at hrec ⊢ <;> omega

private theorem shrInner_nil (sh : Nat) (c : BitVec 32) :
    shrInner sh c [] = ([], c) := rfl

private theorem shrInner_cons_head (sh : Nat) (c l : BitVec 32) (rest : List (BitVec 32)) :
    (shrInner sh c (l :: rest)).1 =
      BitVec.ofNat 32 (l.toNat / 2 ^ sh + c.toNat) ::
        (shrInner sh (BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))) rest).1 := rfl

private theorem nat_div_le_div_left {a b c : Nat} (hbc : b ≤ c) (hb : 0 < b) :
    a / c ≤ a / b := by
  exact (Nat.le_div_iff_mul_le hb).mpr
    (Nat.le_trans (Nat.mul_le_mul_left (a / c) hbc) (Nat.div_mul_le_self a c))

private theorem shrInner_carry_pos_of_pos {sh : Nat} (hsh9 : sh ≤ 9)
    {c : BitVec 32} (hcPos : 0 < c.toNat) (hcMul : c.toNat + BASE / 2 ^ sh ≤ BASE)
    (hcDvd : c.toNat % (BASE / 2 ^ sh) = 0)
    {ls : List (BitVec 32)} (hlt : LimbsLtBase ls) :
    match (shrInner sh c ls).1 with
    | [] => (shrInner sh c ls).2 = c
    | h :: _ => BASE / 2 ^ sh ≤ h.toNat := by
  cases ls with
  | nil => rfl
  | cons l rest =>
    rw [shrInner_cons_head]
    dsimp only
    have hl : l.toNat < BASE := hlt l (by simp)
    have hpowPos : 0 < 2 ^ sh := Nat.pow_pos (by omega)
    have hk : BASE / 2 ^ sh * 2 ^ sh = BASE := by
      have : 2 ^ 9 ∣ BASE := by decide
      exact Nat.div_mul_cancel (Nat.dvd_trans (Nat.pow_dvd_pow 2 hsh9) this)
    have hdivLe : l.toNat / 2 ^ sh < BASE / 2 ^ sh := by
      have h1 : l.toNat < (BASE / 2 ^ sh) * 2 ^ sh := by rw [hk]; exact hl
      exact (Nat.div_lt_iff_lt_mul hpowPos).mpr h1
    have hsumLt : l.toNat / 2 ^ sh + c.toNat < 2 ^ 32 := by
      have : BASE < 2 ^ 32 := by decide
      omega
    have htoNat : (BitVec.ofNat 32 (l.toNat / 2 ^ sh + c.toNat)).toNat =
        l.toNat / 2 ^ sh + c.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt]
    rw [htoNat]
    have hcGe : BASE / 2 ^ sh ≤ c.toNat := by
      have hpowLe : 2 ^ sh ≤ 512 := Nat.pow_le_pow_right (by omega) hsh9
      have hBaseDivPos : 0 < BASE / 2 ^ sh := by
        have : 1953125 ≤ BASE / 512 := by decide
        have := nat_div_le_div_left (a := BASE) hpowLe hpowPos
        omega
      have hdm := Nat.div_add_mod c.toNat (BASE / 2 ^ sh)
      rw [hcDvd, Nat.add_zero] at hdm
      have hqPos : 1 ≤ c.toNat / (BASE / 2 ^ sh) := by
        cases hq : c.toNat / (BASE / 2 ^ sh) with
        | zero => rw [hq, Nat.mul_zero] at hdm; omega
        | succ _ => omega
      have h1 : BASE / 2 ^ sh * 1 ≤ BASE / 2 ^ sh * (c.toNat / (BASE / 2 ^ sh)) :=
        Nat.mul_le_mul_left _ hqPos
      omega
    exact Nat.le_trans hcGe (Nat.le_add_left _ _)

private def shrStepOut (isF : Bool) (rIdx dCap sh aIdx : Nat) (ls : List (BitVec 32)) :
    Nat × List (BitVec 32) :=
  let (ls1, carry) := shrInner sh 0#32 ls
  let (aIdx1, ls2) :=
    match ls1 with
    | h :: tl => if h == 0#32 then (aIdx + 1, tl) else (aIdx, h :: tl)
    | [] => (aIdx, [])
  let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
  let sIdx := if isF then rIdx else aIdx1
  let zIdx := aIdx1 + ls3.length
  let ls4 := if zIdx > sIdx + dCap then ls3.take (sIdx + dCap - aIdx1) else ls3
  (aIdx1, ls4)

private theorem shrLoop_succ_eq (isF : Bool) (rIdx dCap n' aIdx : Nat) (ls : List (BitVec 32)) :
    let sh := min 9 (n' + 1)
    let st := shrStepOut isF rIdx dCap sh aIdx ls
    shrLoop isF rIdx dCap (n' + 1) aIdx ls =
      shrLoop isF rIdx dCap (n' + 1 - sh) st.1 st.2 := by
  dsimp only [shrStepOut]
  rw [shrLoop]
  rfl

private theorem shrStepOut_inv (isF : Bool) (rIdx dCap sh aIdx : Nat)
    (hdCap : 1 ≤ dCap) (hsh9 : sh ≤ 9) (ls : List (BitVec 32))
    (hlt : LimbsLtBase ls) (hhead : ∀ h : ls ≠ [], 0 < (ls.head h).toNat) :
    let st := shrStepOut isF rIdx dCap sh aIdx ls
    LimbsLtBase st.2 ∧
    (∀ h : st.2 ≠ [], 0 < (st.2.head h).toNat) ∧
    (aIdx ≤ st.1 ∧ st.1 ≤ aIdx + 1) ∧
    (st.1 = aIdx + 1 → ∀ h : st.2 ≠ [], BASE / 2 ^ sh ≤ (st.2.head h).toNat) ∧
    (st.1 = aIdx → ∀ h1 : ls ≠ [], ∀ h4 : st.2 ≠ [],
      (st.2.head h4).toNat = (ls.head h1).toNat / 2 ^ sh) ∧
    (st.1 = aIdx + 1 → ∀ h1 : ls ≠ [], (ls.head h1).toNat / 2 ^ sh = 0) ∧
    (ls ≠ [] → st.2 = [] → isF = true ∧ rIdx + dCap ≤ st.1) ∧
    (isF = false → st.2.length ≤ max ls.length dCap) ∧
    (isF = true → st.1 + st.2.length ≤ max (aIdx + ls.length) (rIdx + dCap)) ∧
    (isF = true → ls ≠ [] → st.1 = rIdx + dCap → st.2 = []) := by
  have hspec := shrInner_spec sh hsh9 0#32 ls (by
    have : BASE / 2 ^ sh ≤ BASE := Nat.div_le_self _ _
    simpa using this) (by simp) hlt
  rcases hspec with ⟨hlt1, hcarryLt, _, _⟩
  cases ls with
  | nil =>
    simp only [shrStepOut, shrInner, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.length_nil, Nat.add_zero, List.take_nil, ite_self]
    exact ⟨hlt, fun h => absurd rfl h, ⟨Nat.le_refl _, Nat.le_succ _⟩,
      fun h => by omega, fun _ h => absurd rfl h, fun h => by omega,
      fun h => absurd rfl h, fun _ => Nat.zero_le _, fun _ => Nat.le_max_left _ _,
      fun _ h => absurd rfl h⟩
  | cons l rest =>
    have hlPos : 0 < l.toNat := hhead (by simp)
    have hlLt : l.toNat < BASE := hlt l (by simp)
    have hltRest : LimbsLtBase rest := fun x hx => hlt x (by simp [hx])
    have hpowPos : 0 < 2 ^ sh := Nat.pow_pos (by omega)
    have hpowLe : 2 ^ sh ≤ 512 := Nat.pow_le_pow_right (by omega) hsh9
    have hdivLt32 : l.toNat / 2 ^ sh < 2 ^ 32 := by
      have : l.toNat / 2 ^ sh ≤ l.toNat := Nat.div_le_self _ _
      have : BASE < 2 ^ 32 := by decide
      omega
    have h0ToNat : (BitVec.ofNat 32 (l.toNat / 2 ^ sh + (0#32 : BitVec 32).toNat)).toNat =
        l.toNat / 2 ^ sh := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdivLt32]
    let c1 := BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))
    have hc1Rem : (l.toNat &&& (2 ^ sh - 1)) = l.toNat % 2 ^ sh := Nat.and_two_pow_sub_one_eq_mod _ _
    have hkMul : BASE / 2 ^ sh * 2 ^ sh = BASE := by
      have : 2 ^ 9 ∣ BASE := by decide
      exact Nat.div_mul_cancel (Nat.dvd_trans (Nat.pow_dvd_pow 2 hsh9) this)
    have hc1ValLt : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) + BASE / 2 ^ sh ≤ BASE := by
      have hremLt : l.toNat % 2 ^ sh + 1 ≤ 2 ^ sh := Nat.mod_lt _ hpowPos
      have h1 : (l.toNat % 2 ^ sh + 1) * (BASE / 2 ^ sh) ≤ 2 ^ sh * (BASE / 2 ^ sh) :=
        Nat.mul_le_mul_right _ hremLt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ sh), hkMul] at h1
      exact h1
    have hc1ToNat : c1.toNat = (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) := by
      dsimp only [c1]
      rw [hc1Rem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have hB32 : BASE < 2 ^ 32 := by decide
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hc1ValLt) hB32
    have hBaseDivGe : 1953125 ≤ BASE / 2 ^ sh := by
      have : 1953125 ≤ BASE / 512 := by decide
      exact Nat.le_trans this (nat_div_le_div_left hpowLe hpowPos)
    have hBaseDivPos : 0 < BASE / 2 ^ sh := by omega
    have hlt3_of : ∀ ls2, LimbsLtBase ls2 →
        LimbsLtBase (if (shrInner sh 0#32 (l :: rest)).2 != 0#32 then ls2 ++ [(shrInner sh 0#32 (l :: rest)).2] else ls2) := by
      intro ls2 h2
      split
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact h2 x hx; exact hcarryLt
      · exact h2
    have hTakeLt : ∀ (xs : List (BitVec 32)) k, LimbsLtBase xs → LimbsLtBase (xs.take k) :=
      fun xs k h x hx => h x (List.mem_of_mem_take hx)
    have hTakeHead : ∀ (xs : List (BitVec 32)) k (h1 : xs.take k ≠ []) (h2 : xs ≠ []),
        (xs.take k).head h1 = xs.head h2 := by
      intro xs k h1 h2
      cases xs with
      | nil => exact absurd rfl h2
      | cons a xs' =>
        cases k with
        | zero => simp at h1
        | succ k' => rfl
    have hLenRest : (shrInner sh c1 rest).1.length = rest.length := shrInner_length sh c1 rest
    dsimp only [shrStepOut]
    rw [shrInner_cons_head]
    by_cases hdiv0 : l.toNat / 2 ^ sh = 0
    · have hBeq : (BitVec.ofNat 32 (l.toNat / 2 ^ sh + (0#32 : BitVec 32).toNat) == 0#32) = true := by
        simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [h0ToNat]; exact hdiv0
      simp only [hBeq, ↓reduceIte]
      have hremPos : 0 < l.toNat % 2 ^ sh := by
        have := Nat.div_add_mod l.toNat (2 ^ sh); rw [hdiv0, Nat.mul_zero, Nat.zero_add] at this; omega
      have hc1Pos : 0 < c1.toNat := by
        rw [hc1ToNat]; exact Nat.mul_pos hremPos hBaseDivPos
      have hc1Dvd : c1.toNat % (BASE / 2 ^ sh) = 0 := by
        rw [hc1ToNat]; exact Nat.mul_mod_left _ _
      have hNext := shrInner_carry_pos_of_pos hsh9 hc1Pos (by rw [hc1ToNat]; exact hc1ValLt) hc1Dvd hltRest
      have hRestEq : (shrInner sh 0#32 (l :: rest)).2 = (shrInner sh c1 rest).2 := rfl
      have hlt2 : LimbsLtBase (shrInner sh c1 rest).1 := fun x hx =>
        hlt1 x (by rw [shrInner_cons_head]; exact List.mem_cons_of_mem _ hx)
      let ls3 := if (shrInner sh 0#32 (l :: rest)).2 != 0#32
        then (shrInner sh c1 rest).1 ++ [(shrInner sh 0#32 (l :: rest)).2]
        else (shrInner sh c1 rest).1
      have hlt3 : LimbsLtBase ls3 := hlt3_of _ hlt2
      have hLs3Len : ls3.length ≤ rest.length + 1 := by
        dsimp only [ls3]; split <;> simp [hLenRest]
      have hLs3Head : ∃ h3 : ls3 ≠ [], BASE / 2 ^ sh ≤ (ls3.head h3).toNat := by
        dsimp only [ls3]
        cases hR1 : (shrInner sh c1 rest).1 with
        | nil =>
          rw [hR1] at hNext
          have hcNe : ((shrInner sh 0#32 (l :: rest)).2 != 0#32) = true := by
            rw [hRestEq, hNext]
            simp only [bne_iff_ne]; intro h0; rw [h0] at hc1Pos; simp at hc1Pos
          simp only [hcNe, ↓reduceIte, List.nil_append]
          refine ⟨by simp, ?_⟩
          simp only [List.head_cons, hRestEq, hNext, hc1ToNat]
          have h1 : 1 * (BASE / 2 ^ sh) ≤ (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) :=
            Nat.mul_le_mul_right _ hremPos
          omega
        | cons b bs =>
          rw [hR1] at hNext
          split
          · exact ⟨by simp, by simpa using hNext⟩
          · exact ⟨by simp, by simpa using hNext⟩
      rcases hLs3Head with ⟨h3Ne, h3Ge⟩
      have h3Pos : 0 < ls3.length := List.length_pos_iff.mpr h3Ne
      let sIdx := if isF then rIdx else aIdx + 1
      let ls4 := if aIdx + 1 + ls3.length > sIdx + dCap then ls3.take (sIdx + dCap - (aIdx + 1)) else ls3
      have hHead4Ge : ∀ h4 : ls4 ≠ [], BASE / 2 ^ sh ≤ (ls4.head h4).toNat := by
        intro h4
        dsimp only [ls4] at h4 ⊢
        by_cases hgt : aIdx + 1 + ls3.length > sIdx + dCap
        · simp only [hgt, ↓reduceIte] at h4 ⊢
          rw [hTakeHead _ _ h4 h3Ne]; exact h3Ge
        · simp only [hgt, ↓reduceIte] at h4 ⊢
          exact h3Ge
      have hLt4 : LimbsLtBase ls4 := by
        dsimp only [ls4]; split
        · exact hTakeLt _ _ hlt3
        · exact hlt3
      have hNilImp4 : ls4 = [] → isF = true ∧ rIdx + dCap ≤ aIdx + 1 := by
        intro hNil
        dsimp only [ls4] at hNil
        by_cases hgt : aIdx + 1 + ls3.length > sIdx + dCap
        · simp only [hgt, ↓reduceIte] at hNil
          have hLen := congrArg List.length hNil
          rw [List.length_take] at hLen
          simp only [List.length_nil] at hLen
          cases isF with
          | false =>
            simp only [sIdx, Bool.false_eq_true, ↓reduceIte] at hgt hLen
            omega
          | true =>
            simp only [sIdx, ↓reduceIte] at hgt hLen
            exact ⟨rfl, by omega⟩
        · simp only [hgt, ↓reduceIte] at hNil
          exact absurd hNil h3Ne
      have hLenF4 : isF = false → ls4.length ≤ max (l :: rest).length dCap := by
        intro hF
        dsimp only [ls4, sIdx]
        simp only [hF, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        split
        · rw [List.length_take]; omega
        · omega
      have hLenT4 : isF = true → aIdx + 1 + ls4.length ≤ max (aIdx + (l :: rest).length) (rIdx + dCap) := by
        intro hT
        dsimp only [ls4, sIdx]
        simp only [hT, ↓reduceIte, List.length_cons]
        split
        · rw [List.length_take]; omega
        · omega
      have hCap4 : isF = true → aIdx + 1 = rIdx + dCap → ls4 = [] := by
        intro hT hEq
        dsimp only [ls4, sIdx]
        simp only [hT, ↓reduceIte]
        have hgt : aIdx + 1 + ls3.length > rIdx + dCap := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hgt h), hEq, Nat.sub_self, List.take_zero]
      exact ⟨hLt4, fun h4 => Nat.lt_of_lt_of_le hBaseDivPos (hHead4Ge h4), ⟨by omega, by omega⟩,
        fun _ => hHead4Ge, fun h => by omega, fun _ _ => hdiv0,
        fun _ => hNilImp4, hLenF4, hLenT4, fun hT _ => hCap4 hT⟩
    · have hBeq : (BitVec.ofNat 32 (l.toNat / 2 ^ sh + (0#32 : BitVec 32).toNat) == 0#32) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [h0ToNat] at this; exact hdiv0 this
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      have hlt2 : LimbsLtBase (BitVec.ofNat 32 (l.toNat / 2 ^ sh + (0#32 : BitVec 32).toNat) ::
          (shrInner sh c1 rest).1) := by
        rw [← shrInner_cons_head]; exact hlt1
      let ls3 := if (shrInner sh 0#32 (l :: rest)).2 != 0#32
        then (BitVec.ofNat 32 (l.toNat / 2 ^ sh + (0#32 : BitVec 32).toNat) :: (shrInner sh c1 rest).1) ++
          [(shrInner sh 0#32 (l :: rest)).2]
        else BitVec.ofNat 32 (l.toNat / 2 ^ sh + (0#32 : BitVec 32).toNat) :: (shrInner sh c1 rest).1
      have hlt3 : LimbsLtBase ls3 := hlt3_of _ hlt2
      have h3Ne : ls3 ≠ [] := by dsimp only [ls3]; split <;> simp
      have h3Pos : 0 < ls3.length := List.length_pos_iff.mpr h3Ne
      have hLs3Len : ls3.length ≤ rest.length + 2 := by
        dsimp only [ls3]; split <;> simp [hLenRest]
      have h3Head : (ls3.head h3Ne).toNat = l.toNat / 2 ^ sh := by
        dsimp only [ls3]; split
        · simp only [List.cons_append, List.head_cons]; exact h0ToNat
        · simp only [List.head_cons]; exact h0ToNat
      let sIdx := if isF then rIdx else aIdx
      let ls4 := if aIdx + ls3.length > sIdx + dCap then ls3.take (sIdx + dCap - aIdx) else ls3
      have hHead4Eq : ∀ h4 : ls4 ≠ [], (ls4.head h4).toNat = l.toNat / 2 ^ sh := by
        intro h4
        dsimp only [ls4] at h4 ⊢
        by_cases hgt : aIdx + ls3.length > sIdx + dCap
        · simp only [hgt, ↓reduceIte] at h4 ⊢
          rw [hTakeHead _ _ h4 h3Ne]; exact h3Head
        · simp only [hgt, ↓reduceIte] at h4 ⊢
          exact h3Head
      have hLt4 : LimbsLtBase ls4 := by
        dsimp only [ls4]; split
        · exact hTakeLt _ _ hlt3
        · exact hlt3
      have hNilImp4 : ls4 = [] → isF = true ∧ rIdx + dCap ≤ aIdx := by
        intro hNil
        dsimp only [ls4] at hNil
        by_cases hgt : aIdx + ls3.length > sIdx + dCap
        · simp only [hgt, ↓reduceIte] at hNil
          have hLen := congrArg List.length hNil
          rw [List.length_take] at hLen
          simp only [List.length_nil] at hLen
          cases isF with
          | false =>
            simp only [sIdx, Bool.false_eq_true, ↓reduceIte] at hgt hLen
            omega
          | true =>
            simp only [sIdx, ↓reduceIte] at hgt hLen
            exact ⟨rfl, by omega⟩
        · simp only [hgt, ↓reduceIte] at hNil
          exact absurd hNil h3Ne
      have hLenF4 : isF = false → ls4.length ≤ max (l :: rest).length dCap := by
        intro hF
        dsimp only [ls4, sIdx]
        simp only [hF, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        split
        · rw [List.length_take]; omega
        · omega
      have hLenT4 : isF = true → aIdx + ls4.length ≤ max (aIdx + (l :: rest).length) (rIdx + dCap) := by
        intro hT
        dsimp only [ls4, sIdx]
        simp only [hT, ↓reduceIte, List.length_cons]
        split
        · rw [List.length_take]; omega
        · omega
      have hCap4 : isF = true → aIdx = rIdx + dCap → ls4 = [] := by
        intro hT hEq
        dsimp only [ls4, sIdx]
        simp only [hT, ↓reduceIte]
        have hgt : aIdx + ls3.length > rIdx + dCap := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hgt h), hEq, Nat.sub_self, List.take_zero]
      exact ⟨hLt4, fun h4 => by rw [hHead4Eq h4]; omega, ⟨by omega, by omega⟩,
        fun h => by omega, fun _ _ h4 => hHead4Eq h4, fun h => by omega,
        fun _ => hNilImp4, hLenF4, hLenT4, fun hT _ => hCap4 hT⟩

private theorem shrLoop_nil (isF : Bool) (rIdx dCap : Nat) :
    ∀ (negE2 aIdx : Nat), shrLoop isF rIdx dCap negE2 aIdx [] = (aIdx, []) := by
  intro negE2
  induction negE2 using Nat.strongRecOn with
  | ind negE2 ih =>
    intro aIdx
    cases negE2 with
    | zero => simp [shrLoop]
    | succ n' =>
      rw [shrLoop_succ_eq]
      simp only [shrStepOut, shrInner_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, Nat.add_zero, List.take_nil, ite_self]
      exact ih (n' + 1 - min 9 (n' + 1)) (by omega) aIdx

private theorem shrLoop_common_inv (isF : Bool) (rIdx dCap : Nat) (hdCap : 1 ≤ dCap) :
    ∀ (negE2 aIdx : Nat) (ls : List (BitVec 32)),
      LimbsLtBase ls →
      (∀ h : ls ≠ [], 0 < (ls.head h).toNat) →
      let res := shrLoop isF rIdx dCap negE2 aIdx ls
      aIdx ≤ res.1 ∧
      LimbsLtBase res.2 ∧
      (∀ h : res.2 ≠ [], 0 < (res.2.head h).toNat) ∧
      (0 < negE2 → (∀ h : ls ≠ [], (ls.head h).toNat < 2 ^ 29) →
        aIdx + 1 ≤ res.1 ∨ ∀ h : res.2 ≠ [], (res.2.head h).toNat < 2 ^ 28) := by
  intro negE2
  induction negE2 using Nat.strongRecOn with
  | ind negE2 ih =>
    intro aIdx ls hlt hhead
    cases negE2 with
    | zero =>
      simp only [shrLoop]
      exact ⟨Nat.le_refl _, hlt, hhead, fun h => by omega⟩
    | succ n' =>
      let sh := min 9 (n' + 1)
      have hsh1 : 1 ≤ sh := by omega
      have hsh9 : sh ≤ 9 := Nat.min_le_left _ _
      have hstep := shrStepOut_inv isF rIdx dCap sh aIdx hdCap hsh9 ls hlt hhead
      dsimp only at hstep
      rcases hstep with ⟨hlt4, hhead4, ⟨haLe, haInc⟩, _, hHeadDiv, _, _, _, _, _⟩
      generalize hStEq : shrStepOut isF rIdx dCap sh aIdx ls = st at hlt4 hhead4 haLe haInc hHeadDiv
      have hEqLoop : shrLoop isF rIdx dCap (n' + 1) aIdx ls =
          shrLoop isF rIdx dCap (n' + 1 - sh) st.1 st.2 := by
        rw [shrLoop_succ_eq, hStEq]
      dsimp only
      rw [hEqLoop]
      have hrec := ih (n' + 1 - sh) (by omega) st.1 st.2 hlt4 hhead4
      rcases hrec with ⟨haRec, hltRec, hheadRec, hCarryRec⟩
      refine ⟨Nat.le_trans haLe haRec, hltRec, hheadRec, ?_⟩
      intro _ hLt29
      by_cases hInc : st.1 = aIdx + 1
      · left; omega
      · have hEq : st.1 = aIdx := by omega
        by_cases hLsNil : ls = []
        · subst hLsNil
          have hStNil : st.2 = [] := by rw [← hStEq]; simp [shrStepOut, shrInner_nil]
          rw [hStNil, shrLoop_nil]
          right; intro h; exact absurd rfl h
        · have hLs4Lt28 : ∀ h : st.2 ≠ [], (st.2.head h).toNat < 2 ^ 28 := by
            intro h4
            have hd := hHeadDiv hEq hLsNil h4
            have hltL := hLt29 hLsNil
            have h2sh : 2 ≤ 2 ^ sh := by
              calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
                _ ≤ 2 ^ sh := Nat.pow_le_pow_right (by omega) hsh1
            have : (ls.head hLsNil).toNat / 2 ^ sh ≤ (ls.head hLsNil).toNat / 2 :=
              nat_div_le_div_left h2sh (by omega)
            rw [hd]; omega
          by_cases hRem0 : n' + 1 - sh = 0
          · rw [hRem0, shrLoop]
            right; exact hLs4Lt28
          · have hC := hCarryRec (by omega) (fun h => Nat.lt_trans (hLs4Lt28 h) (by decide))
            rcases hC with hL | hR
            · left; omega
            · right; exact hR

private theorem shrLoop_isF_bounds (dCap : Nat) (hdCap : 2 ≤ dCap) :
    ∀ (negE2 aIdx : Nat) (ls : List (BitVec 32)),
      LimbsLtBase ls →
      (∀ h : ls ≠ [], 0 < (ls.head h).toNat) →
      aIdx ≤ dCap →
      (aIdx = dCap → ls = []) →
      (ls = [] → 0 < aIdx) →
      let res := shrLoop true 0 dCap negE2 aIdx ls
      res.1 ≤ dCap ∧
      res.1 + res.2.length ≤ max (aIdx + ls.length) dCap ∧
      (res.2 = [] → 0 < res.1) := by
  intro negE2
  induction negE2 using Nat.strongRecOn with
  | ind negE2 ih =>
    intro aIdx ls hlt hhead haLe hAtCap hNilPos
    cases negE2 with
    | zero =>
      simp only [shrLoop]
      exact ⟨haLe, Nat.le_max_left _ _, hNilPos⟩
    | succ n' =>
      by_cases hLsNil : ls = []
      · subst hLsNil
        dsimp only
        rw [shrLoop_nil]
        exact ⟨haLe, by simp; omega, fun _ => hNilPos rfl⟩
      · have haLtCap : aIdx < dCap := by
          by_cases hEq : aIdx = dCap
          · exact absurd (hAtCap hEq) hLsNil
          · omega
        let sh := min 9 (n' + 1)
        have hsh9 : sh ≤ 9 := Nat.min_le_left _ _
        have hstep := shrStepOut_inv true 0 dCap sh aIdx (by omega) hsh9 ls hlt hhead
        dsimp only at hstep
        rcases hstep with ⟨hlt4, hhead4, ⟨haGe, haInc⟩, _, _, _, hEmptyImp, _, hZLen, hAtCapImp⟩
        generalize hStEq : shrStepOut true 0 dCap sh aIdx ls = st at hlt4 hhead4 haGe haInc hEmptyImp hZLen hAtCapImp
        dsimp only
        rw [shrLoop_succ_eq, hStEq]
        have ha1Le : st.1 ≤ dCap := by omega
        have hAtCap1 : st.1 = dCap → st.2 = [] := fun hEq => hAtCapImp rfl hLsNil (by omega)
        have hNilPos1 : st.2 = [] → 0 < st.1 := fun hNil => by
          have := (hEmptyImp hLsNil hNil).2; omega
        have hZLen' : st.1 + st.2.length ≤ max (aIdx + ls.length) dCap := by
          simpa using hZLen rfl
        have hrec := ih (n' + 1 - sh) (by omega) st.1 st.2 hlt4 hhead4 ha1Le hAtCap1 hNilPos1
        exact ⟨hrec.1, Nat.le_trans hrec.2.1 (by omega), hrec.2.2⟩

private def shrHeadPhase (n : Nat) : Nat :=
  if 2 ^ 18 ≤ n then 0 else if 2 ^ 9 ≤ n then 1 else 2

private theorem shrLoop_nonF_tight_bounds (rIdx dCap : Nat) (hdCap : 2 ≤ dCap) :
    ∀ (negE2 aIdx : Nat) (ls : List (BitVec 32)),
      LimbsLtBase ls →
      (hne : ls ≠ []) →
      0 < (ls.head hne).toNat →
      let res := shrLoop false rIdx dCap negE2 aIdx ls
      res.1 ≤ aIdx + ((negE2 + 8) / 9 + shrHeadPhase (ls.head hne).toNat) / 3 ∧
      res.2.length ≤ max ls.length dCap := by
  intro negE2
  induction negE2 using Nat.strongRecOn with
  | ind negE2 ih =>
    intro aIdx ls hlt hne hhead
    cases negE2 with
    | zero =>
      simp only [shrLoop]
      exact ⟨Nat.le_add_right _ _, Nat.le_max_left _ _⟩
    | succ n' =>
      let sh := min 9 (n' + 1)
      have hsh9 : sh ≤ 9 := Nat.min_le_left _ _
      have hstep := shrStepOut_inv false rIdx dCap sh aIdx (by omega) hsh9 ls hlt (fun _ => hhead)
      dsimp only at hstep
      rcases hstep with ⟨hlt4, hhead4, ⟨haGe, haInc⟩, hHeadInc, hHeadDiv, hDiv0Imp, hEmptyImp, hLen4, _, _⟩
      generalize hStEq : shrStepOut false rIdx dCap sh aIdx ls = st at hlt4 hhead4 haGe haInc hHeadInc hHeadDiv hDiv0Imp hEmptyImp hLen4
      dsimp only
      rw [shrLoop_succ_eq, hStEq]
      have hLs4Ne : st.2 ≠ [] := fun hNil => by
        have := (hEmptyImp hne hNil).1; simp at this
      have hLs4Len : st.2.length ≤ max ls.length dCap := hLen4 rfl
      have hrec := ih (n' + 1 - sh) (by omega) st.1 st.2 hlt4 hLs4Ne (hhead4 hLs4Ne)
      have hSteps : (n' + 1 - sh + 8) / 9 + 1 = (n' + 1 + 8) / 9 := by
        by_cases hle : n' + 1 ≤ 9
        · have : sh = n' + 1 := Nat.min_eq_right hle
          rw [this]; omega
        · have : sh = 9 := Nat.min_eq_left (by omega)
          rw [this]; omega
      have h2shLe : 2 ^ sh ≤ 512 := Nat.pow_le_pow_right (by omega) hsh9
      have h2shPos : 0 < 2 ^ sh := Nat.pow_pos (by omega)
      refine ⟨?_, Nat.le_trans hrec.2 (by omega)⟩
      by_cases hInc : st.1 = aIdx + 1
      · have hGe := hHeadInc hInc hLs4Ne
        have hBaseDivGe : 2 ^ 18 ≤ BASE / 2 ^ sh := by
          have : 2 ^ 18 ≤ BASE / 512 := by decide
          exact Nat.le_trans this (nat_div_le_div_left h2shLe h2shPos)
        have hPh4 : shrHeadPhase (st.2.head hLs4Ne).toNat = 0 := by
          unfold shrHeadPhase; have : 2 ^ 18 ≤ (st.2.head hLs4Ne).toNat := by omega
          simp [this]
        have hDiv0 : (ls.head hne).toNat / 2 ^ sh = 0 := hDiv0Imp hInc hne
        have hLt512 : (ls.head hne).toNat < 2 ^ 9 := by
          have hdm := Nat.div_add_mod (ls.head hne).toNat (2 ^ sh)
          rw [hDiv0, Nat.mul_zero, Nat.zero_add] at hdm
          have hmod := Nat.mod_lt (ls.head hne).toNat h2shPos
          omega
        have hPhOld : shrHeadPhase (ls.head hne).toNat = 2 := by
          unfold shrHeadPhase
          have h1 : ¬ (2 ^ 18 ≤ (ls.head hne).toNat) := by omega
          have h2 : ¬ (2 ^ 9 ≤ (ls.head hne).toNat) := by omega
          simp [h1, h2]
        dsimp only at hrec
        have hrec1 : (shrLoop false rIdx dCap (n' + 1 - min 9 (n' + 1)) st.fst st.snd).fst ≤
            st.fst + ((n' + 1 - sh + 8) / 9 + shrHeadPhase (st.snd.head hLs4Ne).toNat) / 3 := hrec.1
        rw [hPh4, hInc] at hrec1
        rw [hInc, hPhOld]; omega
      · have hEq : st.1 = aIdx := by omega
        have hDiv := hHeadDiv hEq hne hLs4Ne
        have hPhStep : shrHeadPhase (st.2.head hLs4Ne).toNat ≤ shrHeadPhase (ls.head hne).toNat + 1 := by
          unfold shrHeadPhase
          rw [hDiv]
          by_cases h18 : 2 ^ 18 ≤ (ls.head hne).toNat
          · have hGe512 : 2 ^ 9 ≤ (ls.head hne).toNat / 2 ^ sh := by
              calc 2 ^ 9 = 2 ^ 18 / 512 := by decide
                _ ≤ (ls.head hne).toNat / 512 := Nat.div_le_div_right h18
                _ ≤ (ls.head hne).toNat / 2 ^ sh := nat_div_le_div_left h2shLe h2shPos
            simp only [h18, ↓reduceIte, hGe512]
            split <;> omega
          · by_cases h9 : 2 ^ 9 ≤ (ls.head hne).toNat
            · simp only [h18, h9, ↓reduceIte]
              split
              · omega
              · split <;> omega
            · simp only [h18, h9, ↓reduceIte]
              split
              · omega
              · split <;> omega
        dsimp only at hrec
        have hrec1 : (shrLoop false rIdx dCap (n' + 1 - min 9 (n' + 1)) st.fst st.snd).fst ≤
            st.fst + ((n' + 1 - sh + 8) / 9 + shrHeadPhase (st.snd.head hLs4Ne).toNat) / 3 := hrec.1
        rw [hEq] at hrec1
        have hShEq : (n' + 1 - sh + 8) / 9 + shrHeadPhase (st.snd.head hLs4Ne).toNat ≤
            (n' + 1 + 8) / 9 + shrHeadPhase (ls.head hne).toNat := by omega
        have hDiv3 := Nat.div_le_div_right (c := 3) hShEq
        rw [hEq]; omega

private theorem list_mem_set_elim {α : Type _} {xs : List α} {i : Nat} {a x : α}
    (hx : x ∈ xs.set i a) : x ∈ xs ∨ x = a := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ i' =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih h with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

private theorem carryProp_go_safe :
    ∀ (k aIdx : Nat) (ls : List (BitVec 32)),
      k < ls.length →
      LimbsLtBase ls →
      (hne : ls ≠ []) →
      0 < (ls.head hne).toNat →
      (1 ≤ aIdx ∨ (ls.head hne).toNat < 500000000) →
      let res := carryProp.go k aIdx ls
      res.1 ≤ aIdx ∧
      res.1 + res.2.length = aIdx + ls.length ∧
      LimbsLtBase res.2 ∧
      (∃ hne' : res.2 ≠ [], 0 < (res.2.head hne').toNat) := by
  intro k
  induction k with
  | zero =>
    intro aIdx ls hk hlt hne hpos hsafe
    cases ls with
    | nil => exact absurd rfl hne
    | cons l0 rest =>
      simp only [List.head_cons] at hpos hsafe
      have hl0Lt : l0.toNat < BASE := hlt l0 (by simp)
      have hltRest : LimbsLtBase rest := fun x hx => hlt x (by simp [hx])
      unfold carryProp.go
      simp only [List.getD_cons_zero]
      by_cases hle : l0.toNat + 1 ≤ 999999999
      · simp only [hle, ↓reduceIte, List.set_cons_zero]
        have hToNat : (BitVec.ofNat 32 (l0.toNat + 1)).toNat = l0.toNat + 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
        refine ⟨Nat.le_refl _, rfl, ?_, ⟨by simp, by simp [hToNat]⟩⟩
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [hToNat]; unfold BASE; omega
        · exact hltRest x hx
      · have ha1 : 1 ≤ aIdx := by rcases hsafe with h | h; exact h; omega
        simp only [hle, ↓reduceIte, List.set_cons_zero]
        refine ⟨by omega, by simp; omega, ?_, ⟨by simp, by simp only [List.head_cons]; decide⟩⟩
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · change (1#32 : BitVec 32).toNat < BASE; decide
        · change (0#32 : BitVec 32).toNat < BASE; decide
        · exact hltRest x hx
  | succ k' ih =>
    intro aIdx ls hk hlt hne hpos hsafe
    unfold carryProp.go
    have hltK : (ls.getD (k' + 1) 0#32).toNat < BASE := by
      have hget : ls.getD (k' + 1) 0#32 = ls[k' + 1]'hk := by
        simp [List.getD, List.getElem?_eq_getElem hk]
      rw [hget]; exact hlt _ (List.getElem_mem hk)
    by_cases hle : (ls.getD (k' + 1) 0#32).toNat + 1 ≤ 999999999
    · simp only [hle, ↓reduceIte]
      have hToNat : (BitVec.ofNat 32 ((ls.getD (k' + 1) 0#32).toNat + 1)).toNat =
          (ls.getD (k' + 1) 0#32).toNat + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
      have hne' : ls.set (k' + 1) (BitVec.ofNat 32 ((ls.getD (k' + 1) 0#32).toNat + 1)) ≠ [] := by
        cases ls with
        | nil => simp at hk
        | cons _ _ => simp
      have hhd' : (ls.set (k' + 1) (BitVec.ofNat 32 ((ls.getD (k' + 1) 0#32).toNat + 1))).head hne' =
          ls.head hne := by
        cases ls with
        | nil => simp at hk
        | cons _ _ => rfl
      refine ⟨Nat.le_refl _, by simp, ?_, ⟨hne', by rw [hhd']; exact hpos⟩⟩
      intro x hx
      rcases list_mem_set_elim hx with hx' | rfl
      · exact hlt x hx'
      · rw [hToNat]; unfold BASE; omega
    · simp only [hle, ↓reduceIte]
      have hne' : ls.set (k' + 1) 0#32 ≠ [] := by
        cases ls with
        | nil => simp at hk
        | cons _ _ => simp
      have hhd' : (ls.set (k' + 1) 0#32).head hne' = ls.head hne := by
        cases ls with
        | nil => simp at hk
        | cons _ _ => rfl
      have hlt' : LimbsLtBase (ls.set (k' + 1) 0#32) := by
        intro x hx
        rcases list_mem_set_elim hx with hx' | rfl
        · exact hlt x hx'
        · change (0#32 : BitVec 32).toNat < BASE; decide
      have hrec := ih aIdx (ls.set (k' + 1) 0#32) (by simp; omega) hlt' hne'
        (by rw [hhd']; exact hpos) (by rw [hhd']; exact hsafe)
      simpa using hrec

private theorem fmtFpCalcE_bounds {aIdx rIdx : Nat} {limbs : List (BitVec 32)}
    (ha : aIdx ≤ 1844) (hr : rIdx ≤ 1844) (hlt : LimbsLtBase limbs)
    (hhead : ∀ h : limbs ≠ [], 0 < (limbs.head h).toNat) :
    -16604 ≤ fmtFpCalcE aIdx rIdx limbs ∧ fmtFpCalcE aIdx rIdx limbs ≤ 16604 := by
  cases limbs with
  | nil => simp [fmtFpCalcE]
  | cons l0 rest =>
    simp only [fmtFpCalcE, Int.ofNat_eq_natCast]
    have hfl := floorLog10Limb_bounds l0.toNat (hhead (by simp)) (hlt l0 (by simp))
    omega

private theorem fmtFpRoundPhase_invariants
    (rIdx aIdx p0 : Nat) (tLower : BitVec 32) (limbs : List (BitVec 32))
    (hr : rIdx ≤ 1842) (ha : aIdx ≤ 1842) (hz : aIdx + limbs.length ≤ 1842)
    (hlt : LimbsLtBase limbs)
    (hhead : ∀ h : limbs ≠ [], 0 < (limbs.head h).toNat)
    (hACarry : 1 ≤ aIdx ∨ (∀ h : limbs ≠ [], (limbs.head h).toNat < 500000000))
    (hNilCase : limbs = [] → tLower = 0x66#32 ∧ rIdx < aIdx) :
    let (aIdx', limbs', e') := fmtFpRoundPhase rIdx aIdx p0 (decide (p0 ≠ 0)) tLower limbs
    aIdx' ≤ aIdx ∧
    aIdx' + limbs'.length ≤ 1843 ∧
    LimbsLtBase limbs' ∧
    (∀ l0 rest, limbs' = l0 :: rest → 0 < l0.toNat ∧ e' = fmtFpCalcE aIdx' rIdx limbs') ∧
    (limbs' = [] → tLower = 0x66#32 ∧ rIdx ≤ aIdx' ∧ e' ≤ 0) ∧
    (-16604 ≤ e' ∧ e' ≤ 16604) := by
  have he0Bounds := fmtFpCalcE_bounds (aIdx := aIdx) (rIdx := rIdx) (by omega) (by omega) hlt hhead
  have hStripWrap : ∀ (a1 : Nat) (ls1 : List (BitVec 32)) (e1 : Int),
      a1 ≤ aIdx →
      a1 + ls1.length ≤ 1843 →
      LimbsLtBase ls1 →
      (∀ h : ls1 ≠ [], 0 < (ls1.head h).toNat) →
      (ls1 ≠ [] → e1 = fmtFpCalcE a1 rIdx ls1) →
      (ls1 = [] → tLower = 0x66#32 ∧ rIdx ≤ a1 ∧ e1 ≤ 0) →
      (-16604 ≤ e1 ∧ e1 ≤ 16604) →
      let limbs' := stripTrailingZeroLimbs ls1
      a1 ≤ aIdx ∧
      a1 + limbs'.length ≤ 1843 ∧
      LimbsLtBase limbs' ∧
      (∀ l0 rest, limbs' = l0 :: rest → 0 < l0.toNat ∧ e1 = fmtFpCalcE a1 rIdx limbs') ∧
      (limbs' = [] → tLower = 0x66#32 ∧ rIdx ≤ a1 ∧ e1 ≤ 0) ∧
      (-16604 ≤ e1 ∧ e1 ≤ 16604) := by
    intro a1 ls1 e1 ha1 hz1 hlt1 hhead1 he1Ne he1Nil he1B
    have hLenLe := stripTrailingZeroLimbs_length_le ls1
    refine ⟨ha1, by omega, stripTrailingZeroLimbs_lt_base hlt1, ?_, ?_, he1B⟩
    · intro l0 rest hEq
      have hne' : stripTrailingZeroLimbs ls1 ≠ [] := by rw [hEq]; simp
      have hls1Ne : ls1 ≠ [] := by
        intro hNil; rw [hNil] at hne'; simp [stripTrailingZeroLimbs, stripTrailingZeroLimbs.go] at hne'
      have hhdEq := stripTrailingZeroLimbs_head_eq ls1 hne'
      rw [hEq] at hhdEq
      cases ls1 with
      | nil => exact absurd rfl hls1Ne
      | cons m0 mrest =>
        simp only [List.headD_cons] at hhdEq
        have hm0Pos : 0 < m0.toNat := hhead1 (by simp)
        refine ⟨by rw [hhdEq]; exact hm0Pos, ?_⟩
        rw [he1Ne (by simp), hEq]
        simp only [fmtFpCalcE, hhdEq]
    · intro hNil'
      have hls1Nil : ls1 = [] := by
        cases ls1 with
        | nil => rfl
        | cons x xs =>
          exact absurd hNil' (stripTrailingZeroLimbs_ne_nil_of_head_pos (by simp) (hhead1 (by simp)))
      exact he1Nil hls1Nil
  unfold fmtFpRoundPhase
  dsimp only
  let e0 := fmtFpCalcE aIdx rIdx limbs
  let need : Int := Int.ofNat p0 - (if tLower == 0x66#32 then 0 else e0) -
      (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)
  by_cases hCond : decide (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) > need) = true
  · have hCondRaw : decide (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) >
        (Int.ofNat p0 - if (tLower == 0x66#32) = true then 0 else fmtFpCalcE aIdx rIdx limbs) -
          if (tLower == 0x67#32 && decide (p0 ≠ 0)) = true then 1 else 0) = true := hCond
    simp only [hCondRaw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCondGt : 9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) > need :=
      of_decide_eq_true hCond
    have hFdivMod : 9 * Int.fdiv need 9 + Int.fmod need 9 = need := Int.mul_fdiv_add_fmod need 9
    have hFmodLo : 0 ≤ Int.fmod need 9 := Int.fmod_nonneg_of_pos need (by omega : (0 : Int) < 9)
    have hFmodHi : Int.fmod need 9 < 9 := Int.fmod_lt_of_pos need (by omega : (0 : Int) < 9)
    let dIdxInt : Int := Int.ofNat rIdx + Int.fdiv need 9 + 1
    let dIdx : Nat := dIdxInt.toNat
    have hDIdxLtA_onlyF : dIdx < aIdx → tLower = 0x66#32 ∧ rIdx < aIdx ∧ e0 ≤ 0 := by
      intro hDLtA
      by_cases hNil : limbs = []
      · have ⟨hF, hRLt⟩ := hNilCase hNil
        exact ⟨hF, hRLt, by simp [e0, hNil, fmtFpCalcE]⟩
      · cases limbs with
        | nil => exact absurd rfl hNil
        | cons l0 rest =>
          have hfl := floorLog10Limb_bounds l0.toNat (hhead (by simp)) (hlt l0 (by simp))
          by_cases hF : tLower = 0x66#32
          · have hNeedGe0 : 0 ≤ need := by
              dsimp only [need]; rw [hF]
              have h1 : (0x66#32 == 0x66#32) = true := by decide
              have h2 : (0x66#32 == 0x67#32) = false := by decide
              simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
              omega
            have hFdivGe0 : 0 ≤ Int.fdiv need 9 := by omega
            have hRLtA : rIdx < aIdx := by
              dsimp only [dIdx, dIdxInt] at hDLtA
              simp only [Int.ofNat_eq_natCast] at hDLtA
              omega
            have he0Neg : e0 ≤ 0 := by
              dsimp only [e0, fmtFpCalcE]
              simp only [Int.ofNat_eq_natCast]; omega
            exact ⟨hF, hRLtA, he0Neg⟩
          · have hNeedLo : need ≥ -9 * (Int.ofNat rIdx - Int.ofNat aIdx) - 8 := by
              dsimp only [need, e0, fmtFpCalcE]
              have hFBeq : (tLower == 0x66#32) = false := by
                simp [beq_eq_false_iff_ne, hF]
              rw [hFBeq]; simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
              split
              · rename_i hG
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
                omega
              · omega
            dsimp only [dIdx, dIdxInt] at hDLtA
            simp only [Int.ofNat_eq_natCast] at hDLtA hNeedLo
            omega
    by_cases hDLtA : dIdx < aIdx
    · have hDLtARaw : (Int.ofNat rIdx +
          ((Int.ofNat p0 - if (tLower == 0x66#32) = true then 0 else fmtFpCalcE aIdx rIdx limbs) -
            if (tLower == 0x67#32 && decide (p0 ≠ 0)) = true then 1 else 0).fdiv 9 + 1).toNat < aIdx := hDLtA
      simp only [hDLtARaw, ↓reduceIte]
      have hF := hDIdxLtA_onlyF hDLtA
      exact hStripWrap aIdx [] e0 (Nat.le_refl _) (by simp only [List.length_nil]; omega) (by simp [LimbsLtBase])
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun _ => ⟨hF.1, by omega, hF.2.2⟩) he0Bounds
    · have hDLtARaw : ¬ ((Int.ofNat rIdx +
          ((Int.ofNat p0 - if (tLower == 0x66#32) = true then 0 else fmtFpCalcE aIdx rIdx limbs) -
            if (tLower == 0x67#32 && decide (p0 ≠ 0)) = true then 1 else 0).fdiv 9 + 1).toNat < aIdx) := hDLtA
      simp only [hDLtARaw, ↓reduceIte]
      have hALeD : aIdx ≤ dIdx := by omega
      have hLimbsNe : limbs ≠ [] := by
        intro hNil
        have ⟨hF, hRLt⟩ := hNilCase hNil
        have he0Zero : e0 = 0 := by simp [e0, hNil, fmtFpCalcE]
        have hNeedEq : need = Int.ofNat p0 := by
          dsimp only [need]; rw [hF]
          have h1 : (0x66#32 == 0x66#32) = true := by decide
          have h2 : (0x66#32 == 0x67#32) = false := by decide
          simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
        have hNeedGe0 : 0 ≤ need := by rw [hNeedEq]; simp only [Int.ofNat_eq_natCast]; omega
        have hFdivGe0 : 0 ≤ Int.fdiv need 9 := by omega
        dsimp only [dIdx, dIdxInt] at hDLtA
        simp only [hNil, List.length_nil, Nat.add_zero, Int.ofNat_eq_natCast] at hCondGt hDLtA
        omega
      have hLimbsPos : 0 < limbs.length := List.length_pos_iff.mpr hLimbsNe
      have hDLtZ : dIdx < aIdx + limbs.length := by
        dsimp only [dIdx, dIdxInt]
        simp only [Int.ofNat_eq_natCast] at hCondGt ⊢
        omega
      have hRelDLt : dIdx - aIdx < limbs.length := by omega
      let relD := dIdx - aIdx
      let j : Nat := (need - 9 * Int.fdiv need 9).toNat
      have hjLt : j < 9 := by dsimp only [j]; omega
      let x : Nat := 10 ^ (9 - j)
      have hxGe10 : 10 ≤ x := by
        have h1 : 1 ≤ 9 - j := by omega
        calc 10 = 10 ^ 1 := (Nat.pow_one 10).symm
          _ ≤ 10 ^ (9 - j) := Nat.pow_le_pow_right (by omega) h1
      have hxLeBase : x ≤ BASE := by
        have h1 : 9 - j ≤ 9 := by omega
        calc 10 ^ (9 - j) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) h1
          _ = BASE := by decide
      let limbD := (limbs.getD relD 0#32).toNat
      have hLimbDLt : limbD < BASE := by
        have hget : limbs.getD relD 0#32 = limbs[relD]'hRelDLt := by
          rw [List.getD, List.getElem?_eq_getElem hRelDLt]; rfl
        dsimp only [limbD]; rw [hget]; exact hlt _ (List.getElem_mem hRelDLt)
      let rem := limbD % x
      have hRoundBody : ∀ (P : Nat × List (BitVec 32) × Int → Prop),
          P (aIdx, limbs, e0) →
          (∀ (b : Bool),
            (b = false → P (aIdx, (limbs.set relD (BitVec.ofNat 32 (limbD - rem))).take (relD + 1), e0)) →
            (b = true →
              P (let sumD := (limbD - rem) + x
                 let (aIdx', ls') :=
                   if sumD ≤ 999999999 then
                     (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
                   else if relD == 0 then
                     (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
                   else
                     let (a', l') := carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
                     (a', l')
                 (aIdx', ls', fmtFpCalcE aIdx' rIdx ls'))) →
            ∀ (c : Bool),
              P (if c = true then (aIdx, limbs, e0)
                 else if (!b) = true then
                   (aIdx, (limbs.set relD (BitVec.ofNat 32 (limbD - rem))).take (relD + 1), e0)
                 else
                   let sumD := (limbD - rem) + x
                   let (aIdx', ls') :=
                     if sumD ≤ 999999999 then
                       (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
                     else if relD == 0 then
                       (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
                     else
                       let (a', l') := carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
                       (a', l')
                   (aIdx', ls', fmtFpCalcE aIdx' rIdx ls'))) := by
        intro P h1 b hF hT c
        cases c with
        | true => exact h1
        | false =>
          cases b with
          | false => exact hF rfl
          | true => exact hT rfl
      refine hRoundBody
        (fun res =>
          let limbs' := stripTrailingZeroLimbs res.2.1
          res.1 ≤ aIdx ∧ res.1 + limbs'.length ≤ 1843 ∧ LimbsLtBase limbs' ∧
          (∀ l0 rest, limbs' = l0 :: rest → 0 < l0.toNat ∧ res.2.2 = fmtFpCalcE res.1 rIdx limbs') ∧
          (limbs' = [] → tLower = 0x66#32 ∧ rIdx ≤ res.1 ∧ res.2.2 ≤ 0) ∧
          (-16604 ≤ res.2.2 ∧ res.2.2 ≤ 16604))
        (hStripWrap aIdx limbs e0 (Nat.le_refl _) (by omega) hlt hhead (fun _ => rfl)
          (fun hNil => absurd hNil hLimbsNe) he0Bounds)
        (if rem > x / 2 then true
         else if rem < x / 2 then false
         else if dIdx + 1 < aIdx + limbs.length then true
         else if (limbD / x) % 2 == 1 then true
         else if x == 1000000000 && aIdx < dIdx then ((limbs.getD (relD - 1) 0#32).toNat % 2) == 1
         else false)
        ?_ ?_ (rem == 0 && dIdx + 1 == aIdx + limbs.length)
      · intro _
        let baseD := limbD - rem
        have hBaseDLe : baseD ≤ limbD := Nat.sub_le _ _
        let ls' := (limbs.set relD (BitVec.ofNat 32 baseD)).take (relD + 1)
        have hBaseDToNat : (BitVec.ofNat 32 baseD).toNat = baseD := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; unfold BASE at hLimbDLt; omega
        have hlt' : LimbsLtBase ls' := by
          intro v hv
          have hv1 := List.mem_of_mem_take hv
          rcases list_mem_set_elim hv1 with hv2 | rfl
          · exact hlt v hv2
          · rw [hBaseDToNat]; omega
        have hLen' : ls'.length = relD + 1 := by
          dsimp only [ls']; rw [List.length_take, List.length_set]; omega
        by_cases hBase0 : relD = 0 ∧ baseD = 0
        · have hLs'Eq : ls' = [0#32] := by
            cases limbs with
            | nil => exact absurd rfl hLimbsNe
            | cons l0 rest =>
              dsimp only [ls']
              rw [hBase0.1, List.set_cons_zero, hBase0.2]
              rfl
          have hStripNil : stripTrailingZeroLimbs ls' = [] := by
            rw [hLs'Eq]; decide
          have hOnlyF : tLower = 0x66#32 ∧ rIdx < aIdx ∧ e0 ≤ 0 := by
            cases limbs with
            | nil => exact absurd rfl hLimbsNe
            | cons l0 rest =>
              have hfl := floorLog10Limb_bounds l0.toNat (hhead (by simp)) (hlt l0 (by simp))
              have hHeadLtX : l0.toNat < x := by
                have hget : limbD = l0.toNat := by simp [limbD, hBase0.1]
                have hB0 : l0.toNat - l0.toNat % x = 0 := by
                  simpa [baseD, rem, hget] using hBase0.2
                have : l0.toNat % x < x := Nat.mod_lt _ (by omega)
                omega
              have hLogLt : floorLog10Limb l0.toNat < 9 - j := by
                by_cases hGe : 9 - j ≤ floorLog10Limb l0.toNat
                · have hpow := Nat.pow_le_pow_right (n := 10) (by omega) hGe
                  omega
                · omega
              by_cases hF : tLower = 0x66#32
              · have hNeedGe0 : 0 ≤ need := by
                  dsimp only [need]; rw [hF]
                  have h1 : (0x66#32 == 0x66#32) = true := by decide
                  have h2 : (0x66#32 == 0x67#32) = false := by decide
                  simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
                  omega
                have hFdivGe0 : 0 ≤ Int.fdiv need 9 := by omega
                have hRLtA : rIdx < aIdx := by
                  have hD0 : dIdx = aIdx := by omega
                  dsimp only [dIdx, dIdxInt] at hD0
                  simp only [Int.ofNat_eq_natCast] at hD0; omega
                have he0Neg : e0 ≤ 0 := by
                  dsimp only [e0, fmtFpCalcE]; simp only [Int.ofNat_eq_natCast]; omega
                exact ⟨hF, hRLtA, he0Neg⟩
              · have hD0 : dIdx = aIdx := by omega
                have hNeedLo : need ≥ -9 * (Int.ofNat rIdx - Int.ofNat aIdx) - Int.ofNat (floorLog10Limb l0.toNat) := by
                  dsimp only [need, e0, fmtFpCalcE]
                  have hFBeq : (tLower == 0x66#32) = false := by simp [beq_eq_false_iff_ne, hF]
                  rw [hFBeq]; simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
                  split
                  · rename_i hG
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
                    omega
                  · omega
                dsimp only [dIdx, dIdxInt, j] at hD0 hLogLt
                simp only [Int.ofNat_eq_natCast] at hD0 hNeedLo
                omega
          refine ⟨Nat.le_refl _, ?_, ?_, ?_, fun _ => ⟨hOnlyF.1, by omega, hOnlyF.2.2⟩, he0Bounds⟩
          · change aIdx + (stripTrailingZeroLimbs ls').length ≤ 1843
            rw [hStripNil]; simp; omega
          · change LimbsLtBase (stripTrailingZeroLimbs ls')
            rw [hStripNil]; simp [LimbsLtBase]
          · intro l0 rest h
            change stripTrailingZeroLimbs ls' = l0 :: rest at h
            rw [hStripNil] at h; simp at h
        · have hLs'Ne : ls' ≠ [] := by intro h0; rw [h0] at hLen'; simp at hLen'
          have hLs'HeadPos : 0 < (ls'.head hLs'Ne).toNat := by
            have hTakeHead : ∀ (l0 : BitVec 32) (rest : List (BitVec 32)) (k : Nat) (v : BitVec 32)
                (hne : ((l0 :: rest).set k v).take (k + 1) ≠ []),
                (((l0 :: rest).set k v).take (k + 1)).head hne = if k = 0 then v else l0 := by
              intro l0 rest k v hne
              cases k with
              | zero => rfl
              | succ k' => rfl
            cases limbs with
            | nil => exact absurd rfl hLimbsNe
            | cons l0 rest =>
              have hh := hTakeHead l0 rest relD (BitVec.ofNat 32 baseD) hLs'Ne
              rw [hh]
              split
              · rw [hBaseDToNat]; omega
              · exact hhead (by simp)
          have he0Eq : e0 = fmtFpCalcE aIdx rIdx ls' := by
            cases limbs with
            | nil => exact absurd rfl hLimbsNe
            | cons l0 rest =>
              cases hRel : relD with
              | zero =>
                simp only [e0, fmtFpCalcE, ls', hRel, List.set_cons_zero, List.take_succ_cons,
                  List.take_zero, hBaseDToNat]
                have hget : limbD = l0.toNat := by simp [limbD, hRel]
                have hfl := floorLog10Limb_bounds l0.toNat (hhead (by simp)) (hlt l0 (by simp))
                have hBasePos : 1 ≤ baseD := by omega
                have hxLeBaseD : x ≤ baseD := by
                  have hdm := Nat.div_add_mod limbD x
                  have hqPos : 1 ≤ limbD / x := by
                    cases hq : limbD / x with
                    | zero => rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; omega
                    | succ _ => omega
                  have h1 : x * 1 ≤ x * (limbD / x) := Nat.mul_le_mul_left x hqPos
                  omega
                have hflBase : floorLog10Limb baseD = floorLog10Limb l0.toNat := by
                  apply floorLog10Limb_unique baseD (floorLog10Limb l0.toNat)
                  · have h10kLe : 10 ^ floorLog10Limb l0.toNat ≤ l0.toNat := hfl.2.1
                    have hPowDvd : x ∣ 10 ^ floorLog10Limb l0.toNat := by
                      have hExpLe : 9 - j ≤ floorLog10Limb l0.toNat := by
                        by_cases hLt : floorLog10Limb l0.toNat < 9 - j
                        · have hPowLt : 10 ^ (floorLog10Limb l0.toNat + 1) ≤ 10 ^ (9 - j) :=
                            Nat.pow_le_pow_right (by omega) hLt
                          omega
                        · omega
                      exact Nat.pow_dvd_pow 10 hExpLe
                    have hDvdBaseD : x ∣ baseD := by
                      have hdm := Nat.div_add_mod limbD x
                      exact ⟨limbD / x, by omega⟩
                    have hRemLtX : rem < x := Nat.mod_lt _ (by omega)
                    rcases hPowDvd with ⟨q1, hq1⟩
                    rcases hDvdBaseD with ⟨q2, hq2⟩
                    have hqLe : q1 ≤ q2 := by
                      by_cases hGt : q2 < q1
                      · have hMul : x * (q2 + 1) ≤ x * q1 := Nat.mul_le_mul_left x hGt
                        rw [Nat.mul_add, Nat.mul_one] at hMul
                        omega
                      · omega
                    have := Nat.mul_le_mul_left x hqLe
                    omega
                  · omega
                  · omega
                rw [hflBase]
              | succ r' =>
                simp only [e0, fmtFpCalcE, ls', hRel, List.set_cons_succ, List.take_succ_cons]
          exact hStripWrap aIdx ls' e0 (Nat.le_refl _) (by omega) hlt' (fun _ => hLs'HeadPos)
            (fun _ => he0Eq) (fun hNil => absurd hNil hLs'Ne) he0Bounds
      · intro hRU
        let baseD := limbD - rem
        have hBaseDLe : baseD ≤ limbD := Nat.sub_le _ _
        have hBaseDAddX : baseD + x ≤ BASE := by
          have hdm := Nat.div_add_mod limbD x
          have hRemEq : baseD = x * (limbD / x) := by omega
          have hPowDvd : x ∣ BASE := by
            have : BASE = 10 ^ 9 := by decide
            rw [this]; exact Nat.pow_dvd_pow 10 (by omega)
          have hdivLt : limbD / x < BASE / x := by
            have hk : BASE / x * x = BASE := Nat.div_mul_cancel hPowDvd
            have h1 : limbD < (BASE / x) * x := by rw [hk]; exact hLimbDLt
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
          have h1 : x * (limbD / x + 1) ≤ x * (BASE / x) := Nat.mul_le_mul_left x hdivLt
          have h2 : x * (BASE / x) = BASE := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel hPowDvd
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega
        let sumD := baseD + x
        dsimp only
        by_cases hNoCarry : sumD ≤ 999999999
        · have hNoCarry' : (limbD - rem) + x ≤ 999999999 := hNoCarry
          simp only [hNoCarry', ↓reduceIte]
          let ls' := (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1)
          have hSumToNat : (BitVec.ofNat 32 sumD).toNat = sumD := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
          have hlt' : LimbsLtBase ls' := by
            intro v hv
            have hv1 := List.mem_of_mem_take hv
            rcases list_mem_set_elim hv1 with hv2 | rfl
            · exact hlt v hv2
            · rw [hSumToNat]; unfold BASE; omega
          have hLen' : ls'.length = relD + 1 := by
            dsimp only [ls']; rw [List.length_take, List.length_set]; omega
          have hLs'Ne : ls' ≠ [] := by intro h0; rw [h0] at hLen'; simp at hLen'
          have hLs'HeadPos : 0 < (ls'.head hLs'Ne).toNat := by
            have hTakeHead : ∀ (l0 : BitVec 32) (rest : List (BitVec 32)) (k : Nat) (v : BitVec 32)
                (hne : ((l0 :: rest).set k v).take (k + 1) ≠ []),
                (((l0 :: rest).set k v).take (k + 1)).head hne = if k = 0 then v else l0 := by
              intro l0 rest k v hne
              cases k with
              | zero => rfl
              | succ k' => rfl
            cases limbs with
            | nil => exact absurd rfl hLimbsNe
            | cons l0 rest =>
              have hh := hTakeHead l0 rest relD (BitVec.ofNat 32 sumD) hLs'Ne
              rw [hh]
              split
              · rw [hSumToNat]; omega
              · exact hhead (by simp)
          exact hStripWrap aIdx ls' (fmtFpCalcE aIdx rIdx ls') (Nat.le_refl _) (by omega)
            hlt' (fun _ => hLs'HeadPos) (fun _ => rfl) (fun hNil => absurd hNil hLs'Ne)
            (fmtFpCalcE_bounds (aIdx := aIdx) (rIdx := rIdx) (by omega) (by omega) hlt' (fun _ => hLs'HeadPos))
        · have hNoCarry' : ¬ ((limbD - rem) + x ≤ 999999999) := hNoCarry
          simp only [hNoCarry', ↓reduceIte]
          by_cases hRel0 : (relD == 0) = true
          · simp only [hRel0, ↓reduceIte]
            have hR0 : relD = 0 := by simpa using hRel0
            have ha1 : 1 ≤ aIdx := by
              rcases hACarry with h | h
              · exact h
              · have hHeadLt := h hLimbsNe
                have hLimbEq : limbD = (limbs.head hLimbsNe).toNat := by
                  cases limbs with
                  | nil => exact absurd rfl hLimbsNe
                  | cons l0 rest => simp [limbD, hR0]
                have hxEq : x = 1000000000 := by
                  by_cases hj0 : j = 0
                  · dsimp only [x]; rw [hj0]
                  · have hle8 : 9 - j ≤ 8 := by omega
                    have hxLe8 : x ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) hle8
                    omega
                have hRemEq : rem = limbD := Nat.mod_eq_of_lt (by omega)
                have h1 : ¬ (rem > x / 2) := by omega
                have h2 : rem < x / 2 := by omega
                simp [h1, h2] at hRU
            let ls' := 1#32 :: (limbs.set 0 0#32).take 1
            have hlt' : LimbsLtBase ls' := by
              intro v hv; simp only [ls', List.mem_cons] at hv
              rcases hv with rfl | hv
              · change (1#32 : BitVec 32).toNat < BASE; decide
              · rcases list_mem_set_elim (List.mem_of_mem_take hv) with hv2 | rfl
                · exact hlt v hv2
                · change (0#32 : BitVec 32).toNat < BASE; decide
            have hLen' : ls'.length ≤ 2 := by
              dsimp only [ls']; simp [List.length_take]; omega
            exact hStripWrap (aIdx - 1) ls' (fmtFpCalcE (aIdx - 1) rIdx ls') (by omega) (by omega)
              hlt' (fun _ => by simp [ls']) (fun _ => rfl) (fun h => by simp [ls'] at h)
              (fmtFpCalcE_bounds (aIdx := aIdx - 1) (rIdx := rIdx) (by omega) (by omega) hlt' (fun _ => by simp [ls']))
          · have hRel0F : (relD == 0) = false := Bool.eq_false_iff.mpr hRel0
            simp only [hRel0F, Bool.false_eq_true, ↓reduceIte]
            have hRelPos : 1 ≤ relD := by
              have : relD ≠ 0 := by simpa using hRel0
              omega
            let lsBase := (limbs.set relD 0#32).take (relD + 1)
            have hLenBase : lsBase.length = relD + 1 := by
              dsimp only [lsBase]; rw [List.length_take, List.length_set]; omega
            have hBaseNe : lsBase ≠ [] := by intro h0; rw [h0] at hLenBase; simp at hLenBase
            have hBaseHead : lsBase.head hBaseNe = limbs.head hLimbsNe := by
              cases limbs with
              | nil => exact absurd rfl hLimbsNe
              | cons l0 rest =>
                cases hRel : relD with
                | zero => omega
                | succ r' => simp [lsBase, hRel]
            have hBaseLt : LimbsLtBase lsBase := by
              intro v hv
              rcases list_mem_set_elim (List.mem_of_mem_take hv) with hv2 | rfl
              · exact hlt v hv2
              · change (0#32 : BitVec 32).toNat < BASE; decide
            have hCP := carryProp_go_safe (relD - 1) aIdx lsBase (by omega) hBaseLt hBaseNe
              (by rw [hBaseHead]; exact hhead hLimbsNe)
              (by rcases hACarry with h | h; exact Or.inl h; exact Or.inr (by rw [hBaseHead]; exact h hLimbsNe))
            change (carryProp aIdx lsBase (relD - 1)).1 ≤ aIdx ∧
              (carryProp aIdx lsBase (relD - 1)).1 + (carryProp aIdx lsBase (relD - 1)).2.length =
                aIdx + lsBase.length ∧
              LimbsLtBase (carryProp aIdx lsBase (relD - 1)).2 ∧
              (∃ hne' : (carryProp aIdx lsBase (relD - 1)).2 ≠ [],
                0 < ((carryProp aIdx lsBase (relD - 1)).2.head hne').toNat) at hCP
            rcases hCP with ⟨haLe, hSumLen, hltCP, ⟨hneCP, hheadCP⟩⟩
            exact hStripWrap (carryProp aIdx lsBase (relD - 1)).1 (carryProp aIdx lsBase (relD - 1)).2
              (fmtFpCalcE (carryProp aIdx lsBase (relD - 1)).1 rIdx (carryProp aIdx lsBase (relD - 1)).2)
              haLe (by omega) hltCP (fun _ => hheadCP) (fun _ => rfl) (fun h => absurd h hneCP)
              (fmtFpCalcE_bounds (aIdx := (carryProp aIdx lsBase (relD - 1)).1) (rIdx := rIdx)
                (by omega) (by omega) hltCP (fun _ => hheadCP))
  · have hCondRaw : decide (9 * (Int.ofNat (aIdx + limbs.length) - Int.ofNat rIdx - 1) >
        (Int.ofNat p0 - if (tLower == 0x66#32) = true then 0 else fmtFpCalcE aIdx rIdx limbs) -
          if (tLower == 0x67#32 && decide (p0 ≠ 0)) = true then 1 else 0) = false :=
      Bool.eq_false_iff.mpr hCond
    simp only [hCondRaw, Bool.not_false, ↓reduceIte]
    exact hStripWrap aIdx limbs e0 (Nat.le_refl _) (by omega) hlt hhead (fun _ => rfl)
      (fun hNil => by
        have ⟨hF, hRLt⟩ := hNilCase hNil
        refine ⟨hF, by omega, ?_⟩
        simp [e0, hNil, fmtFpCalcE]) he0Bounds

private theorem bv32_bit20_false : ∀ (i : Nat), i < 32 → i ≠ 5 → (0x20#32 : BitVec 32).getLsbD i = false := by
  decide

private theorem bv32_or20_cases {t c : BitVec 32} (hc : c.getLsbD 5 = true)
    (h : (t ||| 0x20#32) = c) : t = c ∨ t = c ^^^ 0x20#32 := by
  by_cases hb : t.getLsbD 5 = true
  · left
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hiEq := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    simp only [BitVec.getLsbD_or] at hiEq
    by_cases h5 : i = 5
    · subst h5; rw [hb, hc]
    · have h0 := bv32_bit20_false i hi h5
      rw [h0, Bool.or_false] at hiEq; exact hiEq
  · right
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hiEq := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    simp only [BitVec.getLsbD_or] at hiEq
    simp only [BitVec.getLsbD_xor]
    by_cases h5 : i = 5
    · subst h5
      have hbf : t.getLsbD 5 = false := Bool.eq_false_iff.mpr hb
      rw [hbf, hc]; rfl
    · have h0 := bv32_bit20_false i hi h5
      rw [h0, Bool.or_false] at hiEq; rw [h0]; simp [hiEq]

private theorem fmtFpAdjustG_invariants
    (rIdx aIdx p0 : Nat) (fl t : BitVec 32) (limbs : List (BitVec 32)) (e : Int)
    (hDec : isDecFloatConv t = true) (hp0 : p0 ≤ 1000) :
    let (t', p') := fmtFpAdjustG rIdx aIdx p0 fl t limbs e
    (t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32) ∧
    ((t ||| 0x20#32) = 0x66#32 → t' = t) ∧
    p' ≤ p0 + 4 := by
  have htCases : t = 0x65#32 ∨ t = 0x45#32 ∨ t = 0x66#32 ∨ t = 0x46#32 ∨ t = 0x67#32 ∨ t = 0x47#32 := by
    unfold isDecFloatConv at hDec
    simp only [Bool.or_eq_true, beq_iff_eq] at hDec
    rcases hDec with (h | h) | h
    · rcases bv32_or20_cases (by decide) h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · rcases bv32_or20_cases (by decide) h with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · rcases bv32_or20_cases (by decide) h with h1 | h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
  unfold fmtFpAdjustG
  let p1 := if p0 == 0 then 1 else p0
  have hp1 : p1 ≤ p0 + 1 := by dsimp only [p1]; split <;> omega
  rcases htCases with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only
    have hNe : (0x65#32 ||| 0x20#32 != 0x67#32) = true := by decide
    simp only [hNe, ↓reduceIte]
    exact ⟨by simp, fun h => by revert h; decide, by omega⟩
  · dsimp only
    have hNe : (0x45#32 ||| 0x20#32 != 0x67#32) = true := by decide
    simp only [hNe, ↓reduceIte]
    exact ⟨by simp, fun h => by revert h; decide, by omega⟩
  · dsimp only
    have hNe : (0x66#32 ||| 0x20#32 != 0x67#32) = true := by decide
    simp only [hNe, ↓reduceIte]
    exact ⟨by simp, fun _ => trivial, by omega⟩
  · dsimp only
    have hNe : (0x46#32 ||| 0x20#32 != 0x67#32) = true := by decide
    simp only [hNe, ↓reduceIte]
    exact ⟨by simp, fun _ => trivial, by omega⟩
  · dsimp only
    have hNe : (0x67#32 ||| 0x20#32 != 0x67#32) = false := by decide
    rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hNotF : ¬ (0x67#32 ||| 0x20#32) = 0x66#32 := by decide
    by_cases hCond : (decide (Int.ofNat p1 > e) && decide (e ≥ -4)) = true
    · simp only [p1] at hCond
      simp only [hCond, ↓reduceIte]
      have hGe : e ≥ -4 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.2
      have hBound : (Int.ofNat (if p0 == 0 then 1 else p0) - 1 - e).toNat ≤ p0 + 4 := by
        have hp1' : (if (p0 == 0) = true then 1 else p0) ≤ p0 + 1 := hp1
        simp only [Int.ofNat_eq_natCast]; omega
      by_cases hAlt : ((fl &&& flAltForm) != 0#32) = true
      · simp only [hAlt, ↓reduceIte]
        exact ⟨Or.inl (by decide), fun h => absurd h hNotF, hBound⟩
      · simp only [hAlt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inl (by decide), fun h => absurd h hNotF, Nat.le_trans (Nat.min_le_left _ _) hBound⟩
    · simp only [p1] at hCond
      have hCondF : (decide (Int.ofNat (if (p0 == 0) = true then 1 else p0) > e) && decide (e ≥ -4)) = false :=
        Bool.eq_false_iff.mpr hCond
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      have hBound : (if (p0 == 0) = true then 1 else p0) - 1 ≤ p0 + 4 := by
        have hp1' : (if (p0 == 0) = true then 1 else p0) ≤ p0 + 1 := hp1
        omega
      by_cases hAlt : ((fl &&& flAltForm) != 0#32) = true
      · simp only [hAlt, ↓reduceIte]
        exact ⟨Or.inr (Or.inr (Or.inl (by decide))), fun h => absurd h hNotF, hBound⟩
      · simp only [hAlt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr (Or.inr (Or.inl (by decide))), fun h => absurd h hNotF, Nat.le_trans (Nat.min_le_left _ _) hBound⟩
  · dsimp only
    have hNe : (0x47#32 ||| 0x20#32 != 0x67#32) = false := by decide
    rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hNotF : ¬ (0x47#32 ||| 0x20#32) = 0x66#32 := by decide
    by_cases hCond : (decide (Int.ofNat p1 > e) && decide (e ≥ -4)) = true
    · simp only [p1] at hCond
      simp only [hCond, ↓reduceIte]
      have hGe : e ≥ -4 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.2
      have hBound : (Int.ofNat (if p0 == 0 then 1 else p0) - 1 - e).toNat ≤ p0 + 4 := by
        have hp1' : (if (p0 == 0) = true then 1 else p0) ≤ p0 + 1 := hp1
        simp only [Int.ofNat_eq_natCast]; omega
      by_cases hAlt : ((fl &&& flAltForm) != 0#32) = true
      · simp only [hAlt, ↓reduceIte]
        exact ⟨Or.inr (Or.inl (by decide)), fun h => absurd h hNotF, hBound⟩
      · simp only [hAlt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr (Or.inl (by decide)), fun h => absurd h hNotF, Nat.le_trans (Nat.min_le_left _ _) hBound⟩
    · simp only [p1] at hCond
      have hCondF : (decide (Int.ofNat (if (p0 == 0) = true then 1 else p0) > e) && decide (e ≥ -4)) = false :=
        Bool.eq_false_iff.mpr hCond
      simp only [hCondF, Bool.false_eq_true, ↓reduceIte]
      have hBound : (if (p0 == 0) = true then 1 else p0) - 1 ≤ p0 + 4 := by
        have hp1' : (if (p0 == 0) = true then 1 else p0) ≤ p0 + 1 := hp1
        omega
      by_cases hAlt : ((fl &&& flAltForm) != 0#32) = true
      · simp only [hAlt, ↓reduceIte]
        exact ⟨Or.inr (Or.inr (Or.inr (by decide))), fun h => absurd h hNotF, hBound⟩
      · simp only [hAlt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr (Or.inr (Or.inr (by decide))), fun h => absurd h hNotF, Nat.le_trans (Nat.min_le_left _ _) hBound⟩

private theorem fmtFpDecBytes_finite_eq_padWrap
    (y : BitVec 128) (w p fl t : BitVec 32)
    (hNotSpecial : FmtFp.f128Exp y ≠ 0x7fff#15) :
    let pref := fmtFpPrefixBytes y fl
    let yAbs := FmtFp.f128Abs y
    let y1 := (f128FrexpNonneg yAbs).1
    let e2_0 := (f128FrexpNonneg yAbs).2
    let y2 := f128AddSpecFn y1 y1
    let e2_1 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
    let p0 : Nat := if p.toInt < 0 then 6 else p.toInt.toNat
    let y3 : BitVec 128 :=
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then f128MulSpecFn y2 f128Pow2_28 else y2
    let e2_2 : Int :=
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
    let e2Bv : BitVec 32 := BitVec.ofInt 32 e2_2
    let rIdx : Nat := if e2Bv.toInt < 0 then 0 else 1728
    let limbs0 := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 y3
    let sRes := fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0
    let rRes := fmtFpRoundPhase rIdx sRes.1 p0 (decide (p0 ≠ 0)) (t ||| 0x20#32) sRes.2.1
    let adj := fmtFpAdjustG rIdx rRes.1 p0 fl t rRes.2.1 rRes.2.2
    let body :=
      if (adj.1 ||| 0x20#32) = 0x66#32 then fmtFpBodyF rIdx rRes.1 adj.2 fl rRes.2.1
      else fmtFpBodyE adj.2 fl adj.1 rRes.2.2 rRes.2.1
    e2Bv.toInt = e2_2 →
    fmtFpPadWrap w fl pref body = fmtFpDecBytes y w p fl t := by
  dsimp only
  intro hE2Eq
  let yAbs := FmtFp.f128Abs y
  let y1 := (f128FrexpNonneg yAbs).1
  let e2_0 := (f128FrexpNonneg yAbs).2
  let y2 := f128AddSpecFn y1 y1
  let e2_1 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
  let p0 : Nat := if p.toInt < 0 then 6 else p.toInt.toNat
  let e2_2 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
  let e2Bv : BitVec 32 := BitVec.ofInt 32 e2_2
  let rIdx : Nat := if e2Bv.toInt < 0 then 0 else 1728
  have hSpecFalse : (FmtFp.f128Exp y == 0x7fff#15) = false := by
    simp [beq_eq_false_iff_ne, hNotSpecial]
  have hpNzEq : (decide (p.toInt < 0) || decide (p.toInt ≠ 0)) = decide (p0 ≠ 0) := by
    dsimp only [p0]
    by_cases hNeg : p.toInt < 0
    · simp [hNeg]
    · simp only [hNeg, ↓reduceIte, decide_false, Bool.false_or, decide_eq_decide]
      constructor <;> intro h <;> omega
  have hdCapEq : (if p.toInt < 0 then 6 else (p0 + 45) / 9 + 1) = (p0 + 45) / 9 + 1 := by
    dsimp only [p0]
    by_cases hNeg : p.toInt < 0
    · simp [hNeg]
    · simp [hNeg]
  have hrIdxEq : (if e2_2 ≥ 0 then 1728 else 0) = rIdx := by
    dsimp only [rIdx, e2Bv]
    rw [show (BitVec.ofInt 32 e2_2).toInt = e2_2 from hE2Eq]
    by_cases h : e2_2 < 0
    · have hGe : ¬ (e2_2 ≥ 0) := by omega
      simp [h, hGe]
    · have hGe : e2_2 ≥ 0 := by omega
      simp [h, hGe]
  have hCmpEq : ∀ (c : Bool) (a b : BitVec 128) (x y : Int),
      (if c then (a, x) else (b, y)) = (if c then a else b, if c then x else y) := by
    intro c a b x y; cases c <;> rfl
  have hE2BvEq : e2Bv.toInt = e2_2 := hE2Eq
  have hBodyEq : ∀ (r : Nat) (pNz : Bool) (dCap : Nat) (e2Int : Int),
      r = rIdx → pNz = decide (p0 ≠ 0) → dCap = (p0 + 45) / 9 + 1 → e2Int = e2Bv.toInt →
      let limbs0 := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12
        (if FmtFp.f128CmpLe y2 0#128 != 0#32 then f128MulSpecFn y2 f128Pow2_28 else y2)
      let s := fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0
      let r1 := fmtFpRoundPhase rIdx s.1 p0 (decide (p0 ≠ 0)) (t ||| 0x20#32) s.2.1
      let g1 := fmtFpAdjustG rIdx r1.1 p0 fl t r1.2.1 r1.2.2
      let b1 := if (g1.1 ||| 0x20#32) = 0x66#32 then fmtFpBodyF rIdx r1.1 g1.2 fl r1.2.1
                else fmtFpBodyE g1.2 fl g1.1 r1.2.2 r1.2.1
      let a1l1 := if e2Int > 0 then shlLoop e2Int.toNat r limbs0 else (r, limbs0)
      let a2l2 := if e2Int < 0 then shrLoop ((t ||| 0x20#32) == 0x66#32) r dCap (-e2Int).toNat a1l1.1 a1l1.2 else a1l1
      let r2 := fmtFpRoundPhase r a2l2.1 p0 pNz (t ||| 0x20#32) a2l2.2
      let g2 := fmtFpAdjustG r r2.1 p0 fl t r2.2.1 r2.2.2
      let b2 := if (g2.1 ||| 0x20#32) == 0x66#32 then fmtFpBodyF r r2.1 g2.2 fl r2.2.1
                else fmtFpBodyE g2.2 fl g2.1 r2.2.2 r2.2.1
      b1 = b2 := by
    rintro r pNz dCap e2Int rfl rfl rfl rfl
    dsimp only [fmtFpScaleModel]
    simp only [beq_iff_eq]
  unfold fmtFpDecBytes fmtFpPadWrap
  rw [hSpecFalse]
  simp only [Bool.false_eq_true, ↓reduceIte, hCmpEq]
  have hB := hBodyEq (if e2_2 ≥ 0 then 1728 else 0)
    (decide (p.toInt < 0) || decide (p.toInt ≠ 0))
    (if p.toInt < 0 then 6 else (p0 + 45) / 9 + 1)
    e2_2 hrIdxEq hpNzEq hdCapEq hE2BvEq.symm
  dsimp only at hB
  rw [hB]

/-! ## 3. Zero-Value Fast Path (`bFloatRoundCheck` → `core_fp_strip_ok` → `bFloatRoundExit`) -/

private theorem fmtFp_zero_eval (y : BitVec 128) (hZero : FmtFp.f128IsZero y = true) :
    let yAbs := FmtFp.f128Abs y
    let (y1, e2_0) := f128FrexpNonneg yAbs
    let y2 := f128AddSpecFn y1 y1
    let e2_1 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
    let y3 : BitVec 128 :=
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then f128MulSpecFn y2 f128Pow2_28 else y2
    let e2_2 : Int :=
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
    y3 = 0#128 ∧ e2_2 = 0 := by
  have hAbsZero : FmtFp.f128IsZero (FmtFp.f128Abs y) = true := by
    have hE : FmtFp.f128Exp (FmtFp.f128Abs y) = FmtFp.f128Exp y := by
      unfold FmtFp.f128Exp FmtFp.f128Abs
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
      have h1 : (((1#128 <<< 127) - 1#128) : BitVec 128).getLsbD (112 + i) = true := by
        have : ∀ k < 15, (((1#128 <<< 127) - 1#128) : BitVec 128).getLsbD (112 + k) = true := by decide
        exact this i hi
      rw [h1, Bool.and_true]
    have hM : FmtFp.f128Mant (FmtFp.f128Abs y) = FmtFp.f128Mant y := by
      unfold FmtFp.f128Mant FmtFp.f128Abs
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and, Nat.zero_add]
      have h1 : (((1#128 <<< 127) - 1#128) : BitVec 128).getLsbD i = true := by
        have : ∀ k < 112, (((1#128 <<< 127) - 1#128) : BitVec 128).getLsbD k = true := by decide
        exact this i hi
      rw [h1, Bool.and_true]
    unfold FmtFp.f128IsZero at *
    rw [hE, hM]; exact hZero
  have hFrexp : f128FrexpNonneg (FmtFp.f128Abs y) = (0#128, 0#32) := by
    unfold f128FrexpNonneg; rw [hAbsZero]; rfl
  have hAdd0 : f128AddSpecFn 0#128 0#128 = 0#128 := by decide
  have hCmp0 : FmtFp.f128CmpLe 0#128 0#128 = 0#32 := by decide
  dsimp only
  rw [hFrexp]
  simp only [hAdd0, hCmp0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, by decide⟩

private theorem fmtFp_extract_head_bounds (y : BitVec 128)
    (hNotSpecial : FmtFp.f128Exp y ≠ 0x7fff#15) (hNz : FmtFp.f128IsZero y = false) :
    let y1 := (FmtFp.f128FrexpNonneg (FmtFp.f128Abs y)).1
    let y2 := FmtFp.f128AddSpecFn y1 y1
    let y3 := if FmtFp.f128CmpLe y2 0#128 != 0#32 then FmtFp.f128MulSpecFn y2 FmtFp.f128Pow2_28 else y2
    let limbs0 := FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3
    ∃ hne : limbs0 ≠ [], 2 ^ 28 ≤ (limbs0.head hne).toNat ∧ (limbs0.head hne).toNat < 2 ^ 29 := by
  have hEx := fmtFp_extract_exact y hNotSpecial hNz
  dsimp only at hEx ⊢
  have hne := hEx.2.2.2.2.2.2.1
  have hLo := hEx.2.2.2.2.2.2.2.2.2.1
  have hHi := hEx.2.2.2.2.2.2.2.2.2.2.1
  have hPairFst : ∀ {α β : Type} (c : Bool) (a b : α) (x y : β),
      (if c = true then (a, x) else (b, y)).1 = if c = true then a else b := by
    intro _ _ c _ _ _ _; cases c <;> rfl
  have hGetHead : ∀ (xs : List (BitVec 32)) (h : xs ≠ []), xs.getD 0 0#32 = xs.head h := by
    intro xs h; cases xs with | nil => exact absurd rfl h | cons _ _ => rfl
  rw [hPairFst] at hne hLo hHi
  exact ⟨hne, by rw [← hGetHead _ hne]; exact hLo, by rw [← hGetHead _ hne]; exact hHi⟩

private theorem core_fp_round_zero_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cntVal fAddr sPtr fp wVal eRaw : BitVec 64} {v8 : BitVec 128}
    {t tLower fl : BitVec 32} {p0 zMemIdx : Nat} {R : SepProp}
    (hZMemGe : 1729 ≤ zMemIdx)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hTLow : tLower = t ||| 0x20#32)
    (hP0 : p0 ≤ 1000)
    (hERaw : eRaw.truncate 32 = BitVec.ofInt 32 0)
    (hEmit :
      let (aIdx', limbs', e') := FmtFp.fmtFpRoundPhase 1728 1728 p0 (decide (p0 ≠ 0)) tLower [0#32]
      let (t', p') := FmtFp.fmtFpAdjustG 1728 aIdx' p0 fl t limbs' e'
      ∀ (zOutIdx zOutMem : Nat) (outMemLimbs : List (BitVec 32)) (z27 : BitVec 64),
        zOutIdx = aIdx' + limbs'.length ∧ zOutIdx ≤ zOutMem ∧ zOutMem ≤ 1844 ∧
          outMemLimbs = limbs' ++ List.replicate (zOutMem - zOutIdx) 0#32 →
        zOutIdx ≤ 1844 →
        (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          BigBufOwn (ab 0 + 464#64) 1728 aIdx' zOutMem outMemLimbs) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundExit
          [.int .w64 (t'.zeroExtend 64), .int .w64 cntVal, .int .w64 fAddr, .int .w64 sPtr,
           .int .w64 z27, .int .w64 fp, .v128 v8,
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * 1728)),
           .int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx')),
           .int .w64 (BitVec.ofNat 64 p'),
           .int .w64 ((fl &&& FmtFp.flAltForm).zeroExtend 64),
           .int .w64 wVal, .int .w64 eRaw]) :
    (R ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
      BigBufOwn (ab 0 + 464#64) 1728 1728 zMemIdx ([0#32] ++ List.replicate (zMemIdx - 1729) 0#32)) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundCheck
      (coreFpRoundCheckArgs t tLower cntVal fAddr sPtr
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * 1729)) fp v8
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * 1728))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * 1728))
        (BitVec.ofNat 64 p0) wVal eRaw) := by
  have hRoundEq : FmtFp.fmtFpRoundPhase 1728 1728 p0 (decide (p0 ≠ 0)) tLower [0#32] =
      (1728, [], 0) := by
    unfold FmtFp.fmtFpRoundPhase
    have he0 : FmtFp.fmtFpCalcE 1728 1728 [0#32] = 0 := by decide
    have hNeedGe0 : 0 ≤ Int.ofNat p0 - (if tLower == 0x66#32 then 0 else 0) -
        (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0) := by
      simp only [Int.ofNat_eq_natCast]
      split
      · split
        · rename_i hG; simp only [Bool.and_eq_true, decide_eq_true_eq] at hG; omega
        · omega
      · split
        · rename_i hG; simp only [Bool.and_eq_true, decide_eq_true_eq] at hG; omega
        · omega
    have hCondF : decide (9 * (Int.ofNat (1728 + ([0#32] : List (BitVec 32)).length) - Int.ofNat 1728 - 1) >
        Int.ofNat p0 - (if tLower == 0x66#32 then 0 else 0) -
          (if tLower == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)) = false := by
      simp only [List.length_singleton, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
      simp only [Int.ofNat_eq_natCast] at hNeedGe0
      omega
    dsimp only
    rw [he0, hCondF]
    simp only [Bool.not_false, ↓reduceIte]
    rfl
  rw [hRoundEq] at hEmit
  dsimp only at hEmit
  have hStripStep := core_fp_strip_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
    (ab := ab) (post := post) (sPtr := cntVal) (fAddr := fAddr) (cntVal := sPtr) (fp := fp)
    (wVal := wVal) (eRaw := eRaw) (v8 := v8) (t := t) (tLower := tLower) (fl := fl)
    (rIdx := 1728) (aIdx := 1728) (zRawIdx := 1729) (zMemIdx := zMemIdx) (p0 := p0) (e := 0)
    (limbs := [0#32]) (memLimbs := [0#32] ++ List.replicate (zMemIdx - 1729) 0#32) (R := R)
    hDec hTLow (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hERaw
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; decide)
    (Or.inl ⟨rfl, hZMemGe, rfl⟩)
    (fun zOutIdx zOutMem outMemLimbs z27 hRel hLe => by
      have hStrip0 : FmtFp.stripTrailingZeroLimbs [0#32] = [] := by decide
      rw [hStrip0] at hRel ⊢
      rcases hRel with ⟨h1, h2, _, _, h5, h6⟩ | ⟨_, _, hLt, hLeA, _⟩
      · exact hEmit zOutIdx zOutMem outMemLimbs z27 ⟨h1, h2, h5, h6⟩ hLe
      · omega)
  unfold CoreFpWpBlk bFloatRoundCheck coreFpRoundCheckArgs
  prog_steps_block
  prog_branch_true by
    rw [hERaw, hTLow]
    have htCases : t = 0x65#32 ∨ t = 0x45#32 ∨ t = 0x66#32 ∨ t = 0x46#32 ∨ t = 0x67#32 ∨ t = 0x47#32 := by
      unfold FmtFp.isDecFloatConv at hDec
      simp only [Bool.or_eq_true, beq_iff_eq] at hDec
      rcases hDec with (h | h) | h
      · rcases bv32_or20_cases (by decide) h with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · rcases bv32_or20_cases (by decide) h with h1 | h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · rcases bv32_or20_cases (by decide) h with h1 | h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
    have hDiff : (ab 0 + 464#64 + BitVec.ofNat 64 (4 * 1729)) -
        (ab 0 + 464#64 + BitVec.ofNat 64 (4 * 1728)) = 4#64 := by bv_omega
    rw [hDiff]
    have hZ : (((4#64 <<< 1) + (4#64 : BitVec 64).sshiftRight 2) - 9#64) = 0#64 := by decide
    rw [hZ]
    have hSub0 : (if ((t ||| 0x20#32) == 0x66#32) = true then 0#32 else BitVec.ofInt 32 0) = 0#32 := by
      split <;> rfl
    rw [hSub0, BitVec.sub_zero]
    have hTrunc : BitVec.truncate 32 (BitVec.ofNat 64 p0) = BitVec.ofNat 32 p0 := by bv_omega
    rw [hTrunc]
    by_cases hp0 : p0 = 0
    · subst hp0
      have h0 : (0#32 != 0#32) = false := rfl
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.not_false, BitVec.sub_zero]
      decide
    · have hSub1 : ∀ d : BitVec 32, (d = 0#32 ∨ d = 1#32) →
          (0#64 : BitVec 64).sle (BitVec.signExtend 64 (BitVec.ofNat 32 p0 - d)) = true := by
        intro d hd
        have hSign : (BitVec.signExtend 64 (BitVec.ofNat 32 p0 - d)).toInt =
            (BitVec.ofNat 32 p0 - d).toInt := BitVec.toInt_signExtend_of_le (by decide)
        rw [BitVec.sle_iff_toInt_le, hSign]
        rcases hd with rfl | rfl
        · rw [BitVec.sub_zero,
            BitVec.toInt_eq_toNat_of_lt (x := BitVec.ofNat 32 p0) (by simp [BitVec.toNat_ofNat]; omega)]
          change (0 : Int) ≤ _; omega
        · have hSubEq : BitVec.ofNat 32 p0 - 1#32 = BitVec.ofNat 32 (p0 - 1) := by bv_omega
          rw [hSubEq,
            BitVec.toInt_eq_toNat_of_lt (x := BitVec.ofNat 32 (p0 - 1)) (by simp [BitVec.toNat_ofNat]; omega)]
          change (0 : Int) ≤ _; omega
      apply hSub1
      cases (if (BitVec.ofNat 32 p0 != 0#32) = true then t ||| 0x20#32 == 0x67#32 else false) with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
  exact hStripStep

/-! ## 4. Spatial Frame Plumbings & Phases 1–4 Composition (`bFloatEntry` → `bFloatEmitEntry`) -/

private theorem bupd_frame_r {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  ProofLib.Arm64.V5.bupd_pair h (bupd_intro R)

private theorem carve_uninit {a1 a2 : BitVec 64} {m n k : Nat}
    (ha : a1 + BitVec.ofNat 64 m = a2) (hk : m + n = k) :
    ptsToUninit a1 k ⊢ ptsToUninit a1 m ∗ ptsToUninit a2 n :=
  spatial_ptsToUninit_carve_prefix rfl ha (by omega) (by omega)

private theorem coal_uninit {a1 a2 : BitVec 64} {m n k : Nat}
    (ha : a1 + BitVec.ofNat 64 m = a2) (hk : m + n = k) :
    (ptsToUninit a1 m ∗ ptsToUninit a2 n) ⊢ ptsToUninit a1 k := by
  rw [← hk]
  exact AtomSep.ptsToUninit_coalesce_entails ha

private theorem uninit_56_split_round (base : BitVec 64) :
    ptsToUninit base 56 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 12 ∗ ptsToUninit (base + 44#64) 4 ∗
      ptsToUninit (base + 48#64) 8 := by
  have h1 := carve_uninit (a1 := base) (a2 := base + 16#64) (m := 16) (n := 40) (k := 56) rfl rfl
  have h2 := carve_uninit (a1 := base + 16#64) (a2 := base + 32#64) (m := 16) (n := 24) (k := 40) (by bv_omega) rfl
  have h3 := carve_uninit (a1 := base + 32#64) (a2 := base + 44#64) (m := 12) (n := 12) (k := 24) (by bv_omega) rfl
  have h4 := carve_uninit (a1 := base + 44#64) (a2 := base + 48#64) (m := 4) (n := 8) (k := 12) (by bv_omega) rfl
  exact Entails.trans h1 (sepConj_mono (Entails.refl _)
    (Entails.trans h2 (sepConj_mono (Entails.refl _)
      (Entails.trans h3 (sepConj_mono (Entails.refl _) h4)))))

private theorem uninit_80_from_round (base : BitVec 64) (rOff : BitVec 64) :
    (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
     ptsToUninit (base + 32#64) 12 ∗ ptsToUninit (base + 44#64) 4 ∗
     ptsToUninit (base + 48#64) 8 ∗ ptsToU64 (base + 56#64) .full rOff ∗
     ptsToUninit (base + 64#64) 16) ⊢ |==> ptsToUninit base 80 := by
  have h56 := AtomSep.ptsToU64_to_uninit (base + 56#64) rOff
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 (base + 56#64) .full rOff ∗
        (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
         ptsToUninit (base + 32#64) 12 ∗ ptsToUninit (base + 44#64) 4 ∗
         ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 64#64) 16)) ?_
  refine Entails.trans (bupd_frame_r h56) (bupd_mono ?_)
  have c1 := coal_uninit (a1 := base) (a2 := base + 16#64) (m := 16) (n := 16) (k := 32) rfl rfl
  have c2 := coal_uninit (a1 := base) (a2 := base + 32#64) (m := 32) (n := 12) (k := 44) rfl rfl
  have c3 := coal_uninit (a1 := base) (a2 := base + 44#64) (m := 44) (n := 4) (k := 48) rfl rfl
  have c4 := coal_uninit (a1 := base) (a2 := base + 48#64) (m := 48) (n := 8) (k := 56) rfl rfl
  have c5 := coal_uninit (a1 := base) (a2 := base + 56#64) (m := 56) (n := 8) (k := 64) rfl rfl
  have c6 := coal_uninit (a1 := base) (a2 := base + 64#64) (m := 64) (n := 16) (k := 80) rfl rfl
  refine Entails.trans (by sep_perm :
      _ ⊢ ((((((ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16) ∗
          ptsToUninit (base + 32#64) 12) ∗ ptsToUninit (base + 44#64) 4) ∗
          ptsToUninit (base + 48#64) 8) ∗ ptsToUninit (base + 56#64) 8) ∗
          ptsToUninit (base + 64#64) 16)) ?_
  exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono
    (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono
      (Entails.trans (sepConj_mono c1 (Entails.refl _)) c2)
      (Entails.refl _)) c3) (Entails.refl _)) c4) (Entails.refl _)) c5) (Entails.refl _)) c6

private theorem uninit_400_split_emit (base : BitVec 64) :
    ptsToUninit (base + 400#64) 64 ⊢
      ptsToUninit (base + 400#64) 15 ∗ ptsToUninit (base + 415#64) 12 ∗
      ptsToUninit (base + 427#64) 9 ∗ ptsToUninit (base + 436#64) 28 := by
  have h1 := carve_uninit (a1 := base + 400#64) (a2 := base + 415#64) (m := 15) (n := 49) (k := 64) (by bv_omega) rfl
  have h2 := carve_uninit (a1 := base + 415#64) (a2 := base + 427#64) (m := 12) (n := 37) (k := 49) (by bv_omega) rfl
  have h3 := carve_uninit (a1 := base + 427#64) (a2 := base + 436#64) (m := 9) (n := 28) (k := 37) (by bv_omega) rfl
  exact Entails.trans h1 (sepConj_mono (Entails.refl _)
    (Entails.trans h2 (sepConj_mono (Entails.refl _) h3)))

private theorem round_exit_to_emit_slots
    (ab : AllocaId → BitVec 64) (nlArgAddr nlTypeAddr prefixPtr : BitVec 64)
    (rIdx pl : Nat) (t fl tLower e2End : BitVec 32) :
    (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
     FloatRoundReadOnly ab rIdx prefixPtr t fl tLower ∗
     ptsToUninit (ab 0 + 32#64) 12 ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
     ptsToUninit (ab 0 + 100#64) 4 ∗
     ptsToUninit (ab 0 + 120#64) 8 ∗
     ptsToUninit (ab 0 + 128#64) 8 ∗
     ptsToUninit (ab 0 + 304#64) 56 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗
     ptsToUninit (ab 0 + 392#64) 8 ∗
     ptsToUninit (ab 0 + 400#64) 64 ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToU32 (ab 1 + 4#64) .full e2End) ⊢
    |==> (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
     ptsToUninit (ab 0) 80 ∗
     ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
     ptsToUninit (ab 0 + 88#64) 4 ∗
     ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗
     ptsToU32 (ab 0 + 104#64) .full fl ∗
     ptsToUninit (ab 0 + 108#64) 4 ∗
     ptsToUninit (ab 0 + 112#64) 4 ∗
     ptsToUninit (ab 0 + 116#64) 20 ∗
     ptsToUninit (ab 0 + 288#64) 8 ∗
     ptsToUninit (ab 0 + 296#64) 64 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗
     ptsToUninit (ab 0 + 392#64) 8 ∗
     ptsToUninit (ab 0 + 400#64) 15 ∗
     ptsToUninit (ab 0 + 415#64) 12 ∗
     ptsToUninit (ab 0 + 427#64) 9 ∗
     ptsToUninit (ab 0 + 436#64) 28 ∗
     ptsToUninit (ab 1) 4 ∗
     ptsToUninit (ab 1 + 4#64) 4) := by
  unfold FloatRoundScratch FloatRoundReadOnly
  have h80 := uninit_80_from_round (ab 0) (BitVec.ofNat 64 (4 * rIdx))
  have h96 : (ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4) ⊢
      |==> ptsToUninit (ab 0 + 96#64) 8 :=
    Entails.trans (bupd_frame_r (AtomSep.ptsToU32_to_uninit (ab 0 + 96#64) t))
      (bupd_mono (coal_uninit (a1 := ab 0 + 96#64) (a2 := ab 0 + 100#64) (m := 4) (n := 4) (k := 8) (by bv_omega) rfl))
  have h108 := AtomSep.ptsToU32_to_uninit (ab 0 + 108#64) tLower
  have h112 : (ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
      ptsToUninit (ab 0 + 128#64) 8) ⊢
      ptsToUninit (ab 0 + 112#64) 4 ∗ ptsToUninit (ab 0 + 116#64) 20 := by
    have s1 := carve_uninit (a1 := ab 0 + 112#64) (a2 := ab 0 + 116#64) (m := 4) (n := 4) (k := 8) (by bv_omega) rfl
    have c1 := coal_uninit (a1 := ab 0 + 116#64) (a2 := ab 0 + 120#64) (m := 4) (n := 8) (k := 12) (by bv_omega) rfl
    have c2 := coal_uninit (a1 := ab 0 + 116#64) (a2 := ab 0 + 128#64) (m := 12) (n := 8) (k := 20) (by bv_omega) rfl
    refine Entails.trans (sepConj_mono s1 (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (ab 0 + 112#64) 4 ∗
          ((ptsToUninit (ab 0 + 116#64) 4 ∗ ptsToUninit (ab 0 + 120#64) 8) ∗
           ptsToUninit (ab 0 + 128#64) 8)) ?_
    exact sepConj_mono (Entails.refl _) (Entails.trans (sepConj_mono c1 (Entails.refl _)) c2)
  have h288 : (ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 304#64) 56) ⊢
      ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 64 := by
    have s1 := carve_uninit (a1 := ab 0 + 288#64) (a2 := ab 0 + 296#64) (m := 8) (n := 8) (k := 16) (by bv_omega) rfl
    have c1 := coal_uninit (a1 := ab 0 + 296#64) (a2 := ab 0 + 304#64) (m := 8) (n := 56) (k := 64) (by bv_omega) rfl
    refine Entails.trans (sepConj_mono s1 (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (ab 0 + 288#64) 8 ∗
          (ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 304#64) 56)) ?_
    exact sepConj_mono (Entails.refl _) c1
  have h400 := uninit_400_split_emit (ab 0)
  have hAb1 := AtomSep.ptsToU32_to_uninit (ab 1 + 4#64) e2End
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
           ptsToUninit (ab 0 + 32#64) 12 ∗ ptsToUninit (ab 0 + 44#64) 4 ∗
           ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToUninit (ab 0 + 64#64) 16) ∗
          (ptsToU32 (ab 0 + 96#64) .full t ∗ ptsToUninit (ab 0 + 100#64) 4) ∗
          ptsToU32 (ab 0 + 108#64) .full tLower ∗
          ptsToU32 (ab 1 + 4#64) .full e2End ∗
          (ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
           ptsToUninit (ab 0 + 128#64) 8) ∗
          (ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 304#64) 56) ∗
          ptsToUninit (ab 0 + 400#64) 64 ∗
          (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
           ptsToU64 (ab 0 + 80#64) .full prefixPtr ∗
           ptsToUninit (ab 0 + 88#64) 4 ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pl) ∗
           ptsToU32 (ab 0 + 104#64) .full fl ∗
           ptsToUninit (ab 0 + 384#64) 8 ∗
           ptsToUninit (ab 0 + 392#64) 8 ∗
           ptsToUninit (ab 1) 4)) ?_
  refine Entails.trans
    (ProofLib.Arm64.V5.bupd_pair h80
      (ProofLib.Arm64.V5.bupd_pair h96
        (ProofLib.Arm64.V5.bupd_pair h108
          (ProofLib.Arm64.V5.bupd_pair hAb1
            (bupd_intro _)))))
    (bupd_mono ?_)
  refine Entails.trans
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono h112 (sepConj_mono h288 (sepConj_mono h400 (Entails.refl _)))))))) ?_
  sep_perm

/-- Phases 3–4 composition (`bFloatAfterExtract = 169` → `bFloatEmitEntry = 302`) parameterized by
    opaque extraction outputs so `isDefEq`/`sep_perm` never unfold `f128*`/`fmtFpExtractAux`. -/
private theorem core_fp_phases3to4_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr nlArgAddr nlTypeAddr pfx : BitVec 64} {v8_2 : BitVec 128}
    {t w fl e2Bv : BitVec 32} {td : Bool} {acc pref : List (BitVec 8)}
    {rIdx p0 : Nat} {limbs0 : List (BitVec 32)} {FStatic : SepProp}
    (hAb : printfCoreAbPred ab)
    (hAbBounds : (ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hV8_2Eq : v8_2.truncate 64 = 0x41b0000000000000#64)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hE2Lo : -16522 ≤ e2Bv.toInt)
    (hE2Hi : e2Bv.toInt ≤ 16355)
    (hrIdxDef : rIdx = if e2Bv.toInt < 0 then 0 else 1728)
    (hp0Le1000 : p0 ≤ 1000)
    (hLimbs0Ne : limbs0 ≠ [])
    (hLimbs0Len : limbs0.length ≤ 11)
    (hLimbs0Lt : FmtFp.LimbsLtBase limbs0)
    (hZeroOrNz : (e2Bv.toInt = 0 ∧ limbs0 = [0#32]) ∨
      (2 ^ 28 ≤ (limbs0.head hLimbs0Ne).toNat ∧ (limbs0.head hLimbs0Ne).toNat < 2 ^ 29))
    (hEmit :
      ∀ (aIdx3 p' zOutIdx zOutMem : Nat) (limbs3 outMemLimbs : List (BitVec 32))
        (e3 : Int) (t' : BitVec 32) (z27 e'Raw : BitVec 64) (v8' : BitVec 128),
        (let sRes := fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0
         FmtFp.fmtFpRoundPhase rIdx sRes.1 p0 (decide (p0 ≠ 0)) (t ||| 0x20#32) sRes.2.1 =
           (aIdx3, limbs3, e3)) →
        FmtFp.fmtFpAdjustG rIdx aIdx3 p0 fl t limbs3 e3 = (t', p') →
        rIdx < 1843 ∧ aIdx3 < 1843 ∧ zOutIdx < 1844 →
        zOutMem ≤ 1844 →
        FmtFp.LimbsLtBase limbs3 →
        ((zOutIdx = aIdx3 + limbs3.length ∧ zOutIdx ≤ zOutMem ∧
            outMemLimbs = limbs3 ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          ((t' ||| 0x20#32) = 0x66#32 ∧ limbs3 = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx3 ∧
            zOutMem = aIdx3 + outMemLimbs.length)) →
        ((t' ||| 0x20#32) = 0x66#32 → aIdx3 ≤ rIdx → limbs3 ≠ [] → rIdx < zOutMem) →
        ((limbs3 = [] → rIdx ≤ aIdx3 ∧ ((t' ||| 0x20#32) ≠ 0x66#32 → e3 = 0) ∧ e3 ≤ 0) ∧
          (∀ l0 rest, limbs3 = l0 :: rest → 0 < l0.toNat ∧ e3 = FmtFp.fmtFpCalcE aIdx3 rIdx limbs3)) →
        (t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32) →
        e'Raw.truncate 32 = BitVec.ofInt 32 e3 →
        v8'.truncate 64 = 0x41b0000000000000#64 →
        e3.natAbs < 2 ^ 31 →
        p' + (if e3 < 0 then 0 else e3.toNat) + 20 < 2 ^ 31 →
        (printfCoreFpRodataMem symAddr ∗
         sc.fileOwn td acc ∗
         ptsTo pfx .discarded pref ∗
         FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
         ptsToUninit (ab 0) 80 ∗
         ptsToU64 (ab 0 + 80#64) .full pfx ∗
         ptsToUninit (ab 0 + 88#64) 4 ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
         ptsToUninit (ab 0 + 96#64) 8 ∗
         ptsToU32 (ab 0 + 104#64) .full fl ∗
         ptsToUninit (ab 0 + 108#64) 4 ∗
         ptsToUninit (ab 0 + 112#64) 4 ∗
         ptsToUninit (ab 0 + 116#64) 20 ∗
         ptsToUninit (ab 0 + 288#64) 8 ∗
         ptsToUninit (ab 0 + 296#64) 64 ∗
         ptsToUninit (ab 0 + 384#64) 8 ∗
         ptsToUninit (ab 0 + 392#64) 8 ∗
         ptsToUninit (ab 0 + 400#64) 15 ∗
         ptsToUninit (ab 0 + 415#64) 12 ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗
         ptsToUninit (ab 0 + 436#64) 28 ∗
         BigBufOwn (ab 0 + 464#64) rIdx aIdx3 zOutMem outMemLimbs ∗
         ptsToUninit (ab 1) 4 ∗
         ptsToUninit (ab 1 + 4#64) 4 ∗ FStatic) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEntry
          (coreFpEmitArgs (t'.zeroExtend 64) cnt sc.fAddr sPtr z27 (ab 0 + 7856#64) v8'
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx3))
            (BitVec.ofNat 64 p') ((fl &&& FmtFp.flAltForm).zeroExtend 64)
            (w.zeroExtend 64) e'Raw)) :
    (BigBufOwn (ab 0 + 464#64) rIdx rIdx (rIdx + limbs0.length) limbs0 ∗
     ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
     ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
     (printfCoreFpRodataMem symAddr ∗ ptsTo pfx .discarded pref ∗ sc.fileOwn td acc ∗
      ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
      ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
      ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
      ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
      ptsToUninit (ab 0 + 192#64) 4 ∗
      ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
      ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
      ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
      ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
      ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
      ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
      ptsToUninit (ab 0 + 264#64) 4 ∗
      ptsToUninit (ab 0) 64 ∗
      ptsToU32 (ab 0 + 64#64) .full (if pref.length = 0 then 1#32 else 0#32) ∗
      ptsToUninit (ab 0 + 68#64) 12 ∗
      ptsToU64 (ab 0 + 80#64) .full pfx ∗
      ptsToUninit (ab 0 + 88#64) 4 ∗
      ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
      ptsToU32 (ab 0 + 96#64) .full t ∗
      ptsToUninit (ab 0 + 100#64) 4 ∗
      ptsToU32 (ab 0 + 104#64) .full fl ∗
      ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗
      ptsToUninit (ab 0 + 128#64) 8 ∗
      ptsToUninit (ab 0 + 304#64) 56 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToUninit (ab 0 + 400#64) 64 ∗
      ptsToUninit (ab 1) 4 ∗
      ptsToU32 (ab 1 + 4#64) .full e2Bv ∗ FStatic)) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract
      (coreFpExtractExitArgs ab (BitVec.ofNat 64 cnt) sc.fAddr sPtr (ab 0 + 7856#64) v8_2
        (e2Bv.zeroExtend 64) (BitVec.ofNat 64 p0) (w.zeroExtend 64) rIdx (rIdx + limbs0.length)) := by
  have hE2Trunc : (e2Bv.zeroExtend 64).truncate 32 = e2Bv := by bv_omega
  have hP0Reg : (BitVec.ofNat 64 p0).truncate 32 = BitVec.ofNat 32 p0 := by bv_omega
  have hRLe : rIdx ≤ 1842 := by subst hrIdxDef; split <;> omega
  have hZLe : rIdx + limbs0.length ≤ 1842 := by subst hrIdxDef; split <;> omega
  have hShlRoom : 0 < e2Bv.toInt → (e2Bv.toInt.toNat + 28) / 29 ≤ rIdx := by
    intro hPos
    have hN : ¬ (e2Bv.toInt < 0) := by omega
    rw [hrIdxDef]; simp only [hN, ↓reduceIte]; omega
  have hShrRoom : e2Bv.toInt < 0 →
      -(2 ^ 30 : Int) ≤ e2Bv.toInt ∧
      (∃ hne : limbs0 ≠ [], 0 < (limbs0.head hne).toNat) ∧
      (if ((t ||| 32#32) == 0x66#32) = true then rIdx + ((p0 + 45) / 9 + 1) ≤ 1842
       else rIdx + (((-e2Bv.toInt).toNat + 8) / 9 + 2) / 3 + ((p0 + 45) / 9 + 1) ≤ 1842) := by
    intro hNeg
    have hHeadPos : ∃ hne : limbs0 ≠ [], 0 < (limbs0.head hne).toNat := by
      rcases hZeroOrNz with ⟨he2Z, _⟩ | ⟨hLo, _⟩
      · omega
      · exact ⟨hLimbs0Ne, by omega⟩
    refine ⟨by omega, hHeadPos, ?_⟩
    rw [hrIdxDef]; simp only [hNeg, ↓reduceIte]
    split <;> omega
  -- Split `uninit(+0, 64)` into `uninit(+0, 56) ∗ uninit(+56, 8)` for Phase 3.
  have h64Split : ptsToUninit (ab 0) 64 ⊢ ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 56#64) 8 :=
    carve_uninit (a1 := ab 0) (a2 := ab 0 + 56#64) (m := 56) (n := 8) (k := 64) rfl rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 64 ∗ _) ?_
  refine Entails.trans (sepConj_mono h64Split (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ BigBufOwn (ab 0 + 464#64) rIdx rIdx (rIdx + limbs0.length) limbs0 ∗
        ptsToUninit (ab 0 + 56#64) 8 ∗
        ptsToU32 (ab 0 + 96#64) .full t ∗
        ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗
        ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
        ptsToU32 (ab 1 + 4#64) .full e2Bv ∗
        (printfCoreFpRodataMem symAddr ∗ ptsTo pfx .discarded pref ∗ sc.fileOwn td acc ∗
         ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
         ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
         ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
         ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
         ptsToUninit (ab 0 + 192#64) 4 ∗
         ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
         ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
         ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
         ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
         ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
         ptsToUninit (ab 0 + 264#64) 4 ∗
         ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
         ptsToUninit (ab 0) 56 ∗
         ptsToU32 (ab 0 + 64#64) .full (if pref.length = 0 then 1#32 else 0#32) ∗
         ptsToUninit (ab 0 + 68#64) 12 ∗
         ptsToU64 (ab 0 + 80#64) .full pfx ∗
         ptsToUninit (ab 0 + 88#64) 4 ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
         ptsToUninit (ab 0 + 100#64) 4 ∗
         ptsToU32 (ab 0 + 104#64) .full fl ∗
         ptsToUninit (ab 0 + 112#64) 16 ∗
         ptsToUninit (ab 0 + 128#64) 8 ∗
         ptsToUninit (ab 0 + 288#64) 16 ∗
         ptsToUninit (ab 0 + 304#64) 56 ∗
         ptsToUninit (ab 0 + 384#64) 8 ∗
         ptsToUninit (ab 0 + 392#64) 8 ∗
         ptsToUninit (ab 0 + 400#64) 64 ∗
         ptsToUninit (ab 1) 4 ∗ FStatic)) ?_
  -- Phase 3 (`ZigFmtFpScale.core_fp_scale_any_ok`): `bFloatAfterExtract` → `bFloatRoundCheck`.
  refine core_fp_scale_any_ok (tLower := t ||| 32#32) (e2 := e2Bv) (rIdx := rIdx)
    (zIdx := rIdx + limbs0.length) (p0 := p0) (limbs := limbs0)
    hAb hAbBounds.1 hE2Trunc hP0Reg (by omega) hLimbs0Lt rfl hRLe hZLe hShlRoom hShrRoom ?_
  dsimp only
  intro e0Reg hE0Reg hLimbs2Lt
  have h112Split8 : ptsToUninit (ab 0 + 112#64) 16 ⊢
      ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToUninit (ab 0 + 120#64) 8 :=
    carve_uninit (a1 := ab 0 + 112#64) (a2 := ab 0 + 120#64) (m := 8) (n := 8) (k := 16) (by bv_omega) rfl
  rcases hZeroOrNz with ⟨he2Z, hLimbs0Eq⟩ | ⟨hHeadLo, hHeadHi⟩
  · -- Zero case: `e2Bv = 0`, `rIdx = 1728`, `limbs0 = [0#32]`, `fmtFpScaleModel = (1728, [0#32], 0)`.
    have hE2BvZero : e2Bv = 0#32 := by
      apply BitVec.eq_of_toInt_eq; rw [he2Z]; rfl
    have hRIdxZero : rIdx = 1728 := by rw [hrIdxDef, hE2BvZero]; decide
    have hScaleZero : fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0 = (1728, [0#32], 0) := by
      unfold fmtFpScaleModel
      rw [hE2BvZero, hRIdxZero, hLimbs0Eq]
      have hNotGt : ¬ ((0#32 : BitVec 32).toInt > 0) := by decide
      have hNotLt : ¬ ((0#32 : BitVec 32).toInt < 0) := by decide
      simp only [hNotGt, hNotLt, ↓reduceIte]; rfl
    have hE0Zero : e0Reg.truncate 32 = BitVec.ofInt 32 0 := by
      rw [hScaleZero] at hE0Reg; exact hE0Reg
    have hBufEq : BigBufOwnScaled (ab 0 + 464#64) rIdx
          (fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0).1
          ((fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0).1 +
            (fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0).2.1.length)
          (fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0).2.1 e2Bv =
        ∃ₛ zMemIdx : Nat,
          ⌜1729 ≤ zMemIdx ∧ zMemIdx ≤ 1844 ∧
            (1728 ≤ 1728 → ([0#32] : List (BitVec 32)) ≠ [] → 1728 < zMemIdx)⌝ ∗
          BigBufOwn (ab 0 + 464#64) 1728 1728 zMemIdx ([0#32] ++ List.replicate (zMemIdx - 1729) 0#32) := by
      rw [hScaleZero, hRIdxZero, hE2BvZero]
      unfold BigBufOwnScaled
      simp only [List.cons_ne_nil, false_and, ↓reduceIte, List.length_singleton]
    have hScaleZero' : fmtFpScaleModel rIdx p0 e2Bv (t ||| 32#32) limbs0 = (1728, [0#32], 0) := hScaleZero
    rw [hBufEq, hScaleZero', hRIdxZero]
    dsimp only
    let RZero : SepProp :=
      printfCoreFpRodataMem symAddr ∗ ptsTo pfx .discarded pref ∗ sc.fileOwn td acc ∗
      FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
      FloatRoundScratch ab ∗
      ptsToU32 (ab 0 + 64#64) .full (if pref.length = 0 then 1#32 else 0#32) ∗
      ptsToUninit (ab 0 + 68#64) 12 ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * 1728)) ∗
      ptsToU64 (ab 0 + 80#64) .full pfx ∗
      ptsToU32 (ab 0 + 96#64) .full t ∗
      ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗
      ptsToUninit (ab 0 + 32#64) 12 ∗
      ptsToUninit (ab 0 + 88#64) 4 ∗
      ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
      ptsToUninit (ab 0 + 100#64) 4 ∗
      ptsToUninit (ab 0 + 120#64) 8 ∗
      ptsToUninit (ab 0 + 128#64) 8 ∗
      ptsToUninit (ab 0 + 304#64) 56 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToUninit (ab 0 + 400#64) 64 ∗
      ptsToUninit (ab 1) 4 ∗
      ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ FStatic
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) ?_
    apply sepExists_elim; intro zMemIdx
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    apply pure_sepConj_elim_left; intro ⟨hZMemGe, _, _⟩
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono (uninit_56_split_round (ab 0))
      (sepConj_mono h112Split8 (Entails.refl _))) ?_
    refine Entails.trans (by
        unfold RZero FloatPrologueConst FloatRoundScratch; sep_perm :
        _ ⊢ RZero ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
          BigBufOwn (ab 0 + 464#64) 1728 1728 zMemIdx ([0#32] ++ List.replicate (zMemIdx - 1729) 0#32)) ?_
    refine core_fp_round_zero_ok hZMemGe hDec rfl hp0Le1000 hE0Zero ?_
    dsimp only
    intro zOutIdx zOutMem outMemLimbs z27 hOutNorm hOutLe
    have hRoundZ : FmtFp.fmtFpRoundPhase 1728 1728 p0 (decide (p0 ≠ 0)) (t ||| 0x20#32) [0#32] =
        (1728, [], 0) := by
      unfold FmtFp.fmtFpRoundPhase
      have he0 : FmtFp.fmtFpCalcE 1728 1728 [0#32] = 0 := by decide
      have hCondF : decide (9 * (Int.ofNat (1728 + ([0#32] : List (BitVec 32)).length) - Int.ofNat 1728 - 1) >
          Int.ofNat p0 - (if (t ||| 0x20#32) == 0x66#32 then 0 else 0) -
            (if (t ||| 0x20#32) == 0x67#32 && decide (p0 ≠ 0) then 1 else 0)) = false := by
        simp only [List.length_singleton, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
        split
        · split
          · rename_i hG; simp only [Bool.and_eq_true, decide_eq_true_eq] at hG; omega
          · omega
        · split
          · rename_i hG; simp only [Bool.and_eq_true, decide_eq_true_eq] at hG; omega
          · omega
      dsimp only; rw [he0, hCondF]; simp only [Bool.not_false, ↓reduceIte]; rfl
    have hGInv := fmtFpAdjustG_invariants 1728 1728 p0 fl t [] 0 hDec hp0Le1000
    dsimp only at hGInv
    have hEmitInst := hEmit
    rw [hRIdxZero] at hEmitInst
    rw [hRoundZ] at hOutNorm
    dsimp only at hOutNorm
    have hRoundZ' : (let sRes := fmtFpScaleModel 1728 p0 e2Bv (t ||| 0x20#32) limbs0
        FmtFp.fmtFpRoundPhase 1728 sRes.1 p0 (decide (p0 ≠ 0)) (t ||| 0x20#32) sRes.2.1 = (1728, [], 0)) := by
      dsimp only; rw [← hRIdxZero, hScaleZero, hRIdxZero]; exact hRoundZ
    have hEmitCall := hEmitInst 1728 (FmtFp.fmtFpAdjustG 1728 1728 p0 fl t [] 0).2
      zOutIdx zOutMem [] outMemLimbs 0 (FmtFp.fmtFpAdjustG 1728 1728 p0 fl t [] 0).1 z27 e0Reg v8_2
      hRoundZ' rfl
      ⟨by omega, by omega, by rw [hOutNorm.1]; decide⟩
      hOutNorm.2.2.1
      (by simp [LimbsLtBase])
      (Or.inl ⟨hOutNorm.1, hOutNorm.2.1, hOutNorm.2.2.2⟩)
      (fun _ _ h => absurd rfl h)
      ⟨fun _ => ⟨Nat.le_refl _, fun _ => rfl, by omega⟩, fun _ _ h => by simp at h⟩
      hGInv.1 hE0Zero hV8_2Eq (by decide) (by have := hGInv.2.2; split <;> omega)
    have h64Down : (ptsToU32 (ab 0 + 64#64) .full (if pref.length = 0 then 1#32 else 0#32) ∗
        ptsToUninit (ab 0 + 68#64) 12) ⊢ |==> ptsToUninit (ab 0 + 64#64) 16 :=
      Entails.trans (bupd_frame_r (AtomSep.ptsToU32_to_uninit (ab 0 + 64#64) _))
        (bupd_mono (coal_uninit (a1 := ab 0 + 64#64) (a2 := ab 0 + 68#64) (m := 4) (n := 12) (k := 16) (by bv_omega) rfl))
    have hRepack := round_exit_to_emit_slots ab nlArgAddr nlTypeAddr pfx 1728 pref.length t fl (t ||| 32#32) 0#32
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    refine Entails.trans (by
        unfold RZero; sep_perm :
        _ ⊢ (ptsToU32 (ab 0 + 64#64) .full (if pref.length = 0 then 1#32 else 0#32) ∗
             ptsToUninit (ab 0 + 68#64) 12) ∗ _) ?_
    refine Entails.trans (bupd_frame_r h64Down) ?_
    refine Entails.trans (bupd_mono (by
        unfold FloatRoundReadOnly; sep_perm :
        _ ⊢ (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
             FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
             FloatRoundReadOnly ab 1728 pfx t fl (t ||| 32#32) ∗
             ptsToUninit (ab 0 + 32#64) 12 ∗
             ptsToUninit (ab 0 + 88#64) 4 ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
             ptsToUninit (ab 0 + 100#64) 4 ∗
             ptsToUninit (ab 0 + 120#64) 8 ∗
             ptsToUninit (ab 0 + 128#64) 8 ∗
             ptsToUninit (ab 0 + 304#64) 56 ∗
             ptsToUninit (ab 0 + 384#64) 8 ∗
             ptsToUninit (ab 0 + 392#64) 8 ∗
             ptsToUninit (ab 0 + 400#64) 64 ∗
             ptsToUninit (ab 1) 4 ∗
             ptsToU32 (ab 1 + 4#64) .full 0#32) ∗ _)) ?_
    refine Entails.trans (bupd_mono (Entails.trans (bupd_frame_r hRepack) (bupd_mono ?_)))
      (bupd_mono coreFpWpBlk_bFloatRoundExit_bupd)
    rw [hRoundZ]
    dsimp only
    refine Entails.trans (by sep_perm) hEmitCall
  · -- Nonzero finite case: discharge all `core_fp_round_scaled_ok` invariants from Phase 3.
    have hScaleInv :
        let sRes := fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0
        sRes.1 ≤ 1842 ∧
        sRes.1 + sRes.2.1.length ≤ 1842 ∧
        (∀ h : sRes.2.1 ≠ [], 0 < (sRes.2.1.head h).toNat) ∧
        (1 ≤ sRes.1 ∨ ∀ h : sRes.2.1 ≠ [], (sRes.2.1.head h).toNat < 500000000) ∧
        ((t ||| 0x20#32) ≠ 0x66#32 → sRes.2.1 ≠ []) ∧
        (sRes.2.1 = [] → (t ||| 0x20#32) = 0x66#32 ∧ rIdx < sRes.1) := by
      dsimp only [fmtFpScaleModel]
      by_cases hPos : e2Bv.toInt > 0
      · have hNotNeg : ¬ (e2Bv.toInt < 0) := by omega
        have hR1728 : rIdx = 1728 := by rw [hrIdxDef]; simp [hNotNeg]
        simp only [hPos, hNotNeg, ↓reduceIte]
        have hShl := shlLoop_spec e2Bv.toInt.toNat rIdx limbs0 hLimbs0Lt (hShlRoom hPos)
          hLimbs0Ne (by omega)
        have hLo := shlLoop_aIdx_lo e2Bv.toInt.toNat rIdx limbs0
        rcases hShl with ⟨haLe, hzLe, _, ⟨hne', hhd'⟩, _⟩
        refine ⟨by omega, by omega, fun _ => hhd', Or.inl (by omega), fun _ => hne',
          fun hNil => absurd hNil hne'⟩
      · by_cases hNeg : e2Bv.toInt < 0
        · have hR0 : rIdx = 0 := by rw [hrIdxDef]; simp [hNeg]
          simp only [hPos, hNeg, ↓reduceIte]
          have hdCapGe : 2 ≤ (p0 + 45) / 9 + 1 := by omega
          have hdCapLe : (p0 + 45) / 9 + 1 ≤ 117 := by omega
          have hComm := shrLoop_common_inv ((t ||| 0x20#32) == 0x66#32) rIdx ((p0 + 45) / 9 + 1) (by omega)
            (-e2Bv.toInt).toNat rIdx limbs0 hLimbs0Lt (fun _ => by omega)
          rcases hComm with ⟨_, _, hhd2, hCarry2⟩
          have hACarry2 : 1 ≤ (shrLoop ((t ||| 0x20#32) == 0x66#32) rIdx ((p0 + 45) / 9 + 1) (-e2Bv.toInt).toNat rIdx limbs0).1 ∨
              ∀ h : (shrLoop ((t ||| 0x20#32) == 0x66#32) rIdx ((p0 + 45) / 9 + 1) (-e2Bv.toInt).toNat rIdx limbs0).2 ≠ [],
                ((shrLoop ((t ||| 0x20#32) == 0x66#32) rIdx ((p0 + 45) / 9 + 1) (-e2Bv.toInt).toNat rIdx limbs0).2.head h).toNat < 500000000 := by
            rcases hCarry2 (by omega) (fun _ => hHeadHi) with hL | hR
            · exact Or.inl (by omega)
            · exact Or.inr fun h => Nat.lt_trans (hR h) (by omega)
          by_cases hIsF : (t ||| 0x20#32) = 0x66#32
          · have hBeq : ((t ||| 0x20#32) == 0x66#32) = true := by simp [hIsF]
            rw [hBeq, hR0] at hhd2 hACarry2 ⊢
            have hF := shrLoop_isF_bounds ((p0 + 45) / 9 + 1) hdCapGe (-e2Bv.toInt).toNat 0 limbs0
              hLimbs0Lt (fun _ => by omega) (by omega) (fun _ => by omega) (fun h => absurd h hLimbs0Ne)
            rcases hF with ⟨haLe, hzLe, hNilPos⟩
            exact ⟨by omega, by omega, hhd2, hACarry2, fun h => absurd hIsF h,
              fun hNil => ⟨hIsF, hNilPos hNil⟩⟩
          · have hBeq : ((t ||| 0x20#32) == 0x66#32) = false := by
              simp [beq_eq_false_iff_ne, hIsF]
            rw [hBeq, hR0] at hhd2 hACarry2 ⊢
            have hNF := shrLoop_nonF_tight_bounds 0 ((p0 + 45) / 9 + 1) hdCapGe (-e2Bv.toInt).toNat 0 limbs0
              hLimbs0Lt hLimbs0Ne (by omega)
            have hNFSpec := shrLoop_nonF_spec 0 ((p0 + 45) / 9 + 1) hdCapGe (-e2Bv.toInt).toNat 0 limbs0
              hLimbs0Lt hLimbs0Ne (by omega)
            have hPh0 : shrHeadPhase (limbs0.head hLimbs0Ne).toNat = 0 := by
              unfold shrHeadPhase; have : 2 ^ 18 ≤ (limbs0.head hLimbs0Ne).toNat := by omega
              simp [this]
            rw [hPh0] at hNF
            have hNe2 : (shrLoop false 0 ((p0 + 45) / 9 + 1) (-e2Bv.toInt).toNat 0 limbs0).2 ≠ [] :=
              hNFSpec.2.2.2.1.1
            exact ⟨by omega, by omega, hhd2, hACarry2, fun _ => hNe2,
              fun hNil => absurd hNil hNe2⟩
        · have hR1728 : rIdx = 1728 := by rw [hrIdxDef]; simp [hNeg]
          simp only [hPos, hNeg, ↓reduceIte]
          exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), fun _ => hLimbs0Ne,
            fun hNil => absurd hNil hLimbs0Ne⟩
    have hE0Calc : (fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0).2.2 =
        FmtFp.fmtFpCalcE (fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0).1 rIdx
          (fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0).2.1 := rfl
    -- Generalize `fmtFpScaleModel` so Phase 4 never unfolds it!
    generalize hScaleEq : fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0 = scaleOut at hScaleInv hE0Calc hE0Reg hLimbs2Lt ⊢
    rcases scaleOut with ⟨aIdx2, limbs2, e0⟩
    dsimp only at hScaleInv hE0Calc hE0Reg hLimbs2Lt ⊢
    rcases hScaleInv with ⟨hA2Le, hZ2Le, hHead2Pos, hACarry2, hNonF2, hNil2⟩
    have hE0Bounds := fmtFpCalcE_bounds (aIdx := aIdx2) (rIdx := rIdx) (by omega) (by omega) hLimbs2Lt hHead2Pos
    rw [← hE0Calc] at hE0Bounds
    have hRoundInv := fmtFpRoundPhase_invariants rIdx aIdx2 p0 (t ||| 0x20#32) limbs2
      hRLe hA2Le hZ2Le hLimbs2Lt hHead2Pos hACarry2 hNil2
    let RCarry : SepProp :=
      printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
      ptsToUninit (ab 0 + 32#64) 12 ∗
      ptsToUninit (ab 0 + 88#64) 4 ∗
      ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
      ptsToUninit (ab 0 + 100#64) 4 ∗
      ptsToUninit (ab 0 + 120#64) 8 ∗
      ptsToUninit (ab 0 + 128#64) 8 ∗
      ptsToUninit (ab 0 + 304#64) 56 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToUninit (ab 0 + 400#64) 64 ∗
      ptsToUninit (ab 1) 4 ∗
      ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ FStatic
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (ab 0) 56 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono (uninit_56_split_round (ab 0))
      (sepConj_mono h112Split8 (Entails.refl _))) ?_
    refine Entails.trans (by
        unfold RCarry FloatPrologueConst FloatRoundScratch FloatRoundReadOnly; sep_perm :
        _ ⊢ RCarry ∗ FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
          FloatRoundScratch ab ∗
          ptsToU32 (ab 0 + 64#64) .full (if pref.length = 0 then 1#32 else 0#32) ∗
          ptsToUninit (ab 0 + 68#64) 12 ∗
          FloatRoundReadOnly ab rIdx pfx t fl (t ||| 32#32) ∗
          ptsTo pfx .discarded pref ∗
          BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx2 (aIdx2 + limbs2.length) limbs2 e2Bv) ?_
    have hPrefixNonEmpty : ((if pref.length = 0 then 1#32 else 0#32) &&& 1#32) = 0#32 → pref ≠ [] := by
      intro h0 hNil
      rw [hNil] at h0; simp at h0
    -- Phase 4 (`ZigFmtFpRound.core_fp_round_scaled_ok`): `bFloatRoundCheck` → `bFloatRoundExit`.
    refine core_fp_round_scaled_ok (sPtr := BitVec.ofNat 64 cnt) (fAddr := sc.fAddr)
      (cntVal := sPtr) (fp := ab 0 + 7856#64) (wVal := w.zeroExtend 64) (eRaw := e0Reg)
      (prefixPtr := pfx) (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr)
      (v8 := v8_2) (t := t) (tLower := t ||| 0x20#32) (fl := fl)
      (noPrefix := if pref.length = 0 then 1#32 else 0#32) (e2 := e2Bv)
      (prefixDq := .discarded) (prefixBytes := pref)
      (rIdx := rIdx) (aIdx := aIdx2) (zRawIdx := aIdx2 + limbs2.length) (p0 := p0)
      (e := e0) (limbs := limbs2) (R := RCarry)
      hDec rfl (by omega) (by omega) (by omega) rfl (by omega) hE0Bounds.1 hE0Bounds.2 hE0Calc
      hE0Reg hLimbs2Lt (fun h => hHead2Pos h) hACarry2
      (fun hNe hNil => absurd hNil (hNonF2 hNe))
      (fun hNil _ => hNil2 hNil) hPrefixNonEmpty ?_
    dsimp only
    -- Generalize `fmtFpRoundPhase` and `fmtFpAdjustG` so post-round glue never unfolds them!
    generalize hRoundEq : FmtFp.fmtFpRoundPhase rIdx aIdx2 p0 (decide (p0 ≠ 0)) (t ||| 0x20#32) limbs2 = roundOut at hRoundInv ⊢
    rcases roundOut with ⟨aIdx3, limbs3, e3⟩
    dsimp only at hRoundInv ⊢
    rcases hRoundInv with ⟨hA3Le, hZ3Le, hLimbs3Lt, hE3Ne, hE3Nil, hE3Bounds⟩
    have hGInv := fmtFpAdjustG_invariants rIdx aIdx3 p0 fl t limbs3 e3 hDec hp0Le1000
    generalize hAdjEq : FmtFp.fmtFpAdjustG rIdx aIdx3 p0 fl t limbs3 e3 = adjOut at hGInv ⊢
    rcases adjOut with ⟨t', p'⟩
    dsimp only at hGInv ⊢
    intro zOutIdx zOutMem outMemLimbs z27 e'Raw v8_3 hE'Raw hV8_3 hOutRel hOutLe
    have hV8_3Eq : v8_3.truncate 64 = 0x41b0000000000000#64 := hV8_3.trans hV8_2Eq
    have hZOutLt : zOutIdx < 1844 := by
      rcases hOutRel with ⟨hZEq, _, _, _, _⟩ | ⟨_, _, _, hLeA, _⟩
      · omega
      · omega
    have hOutRelEmit :
        (zOutIdx = aIdx3 + limbs3.length ∧ zOutIdx ≤ zOutMem ∧
          outMemLimbs = limbs3 ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
        ((t' ||| 0x20#32) = 0x66#32 ∧ limbs3 = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx3 ∧
          zOutMem = aIdx3 + outMemLimbs.length) := by
      rcases hOutRel with ⟨h1, h2, _, h4, _⟩ | ⟨hF, hNil, hRlt, hZle, hM⟩
      · exact Or.inl ⟨h1, h2, h4⟩
      · have htEq : t' = t := hGInv.2.1 hF
        exact Or.inr ⟨by rw [htEq]; exact hF, hNil, hRlt, hZle, hM⟩
    have hMemCovEmit : (t' ||| 0x20#32) = 0x66#32 → aIdx3 ≤ rIdx → limbs3 ≠ [] → rIdx < zOutMem := by
      rcases hOutRel with ⟨_, _, _, _, hCov⟩ | ⟨_, hNil, _, _, _⟩
      · exact hCov
      · exact fun _ _ hNe => absurd hNil hNe
    have hE3Emit : (limbs3 = [] → rIdx ≤ aIdx3 ∧ ((t' ||| 0x20#32) ≠ 0x66#32 → e3 = 0) ∧ e3 ≤ 0) ∧
        (∀ l0 rest, limbs3 = l0 :: rest → 0 < l0.toNat ∧ e3 = FmtFp.fmtFpCalcE aIdx3 rIdx limbs3) := by
      refine ⟨fun hNil => ?_, hE3Ne⟩
      have ⟨hF, hRLeA, hELe0⟩ := hE3Nil hNil
      have htEq : t' = t := hGInv.2.1 hF
      exact ⟨hRLeA, fun hNe => absurd (by rw [htEq]; exact hF) hNe, hELe0⟩
    have hRoundFull : (let sRes := fmtFpScaleModel rIdx p0 e2Bv (t ||| 0x20#32) limbs0
        FmtFp.fmtFpRoundPhase rIdx sRes.1 p0 (decide (p0 ≠ 0)) (t ||| 0x20#32) sRes.2.1 =
          (aIdx3, limbs3, e3)) := by
      dsimp only; rw [hScaleEq]; exact hRoundEq
    refine Entails.trans (by sep_perm :
        _ ⊢ BigBufOwn (ab 0 + 464#64) rIdx aIdx3 zOutMem outMemLimbs ∗ _) ?_
    refine Entails.trans (sepConj_mono (bigBufOwn_noWrap _ _ _ _ _) (Entails.refl _)) ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    apply pure_sepConj_elim_left; intro ⟨_, _, _, hZOutMemLe, _⟩
    have hEmitCall := hEmit aIdx3 p' zOutIdx zOutMem limbs3 outMemLimbs e3 t' z27 e'Raw v8_3
      hRoundFull hAdjEq
      ⟨by omega, by omega, hZOutLt⟩ hZOutMemLe hLimbs3Lt hOutRelEmit hMemCovEmit hE3Emit
      hGInv.1 hE'Raw hV8_3Eq (by omega) (by have := hGInv.2.2; split <;> omega)
    have hRepack := round_exit_to_emit_slots ab nlArgAddr nlTypeAddr pfx rIdx pref.length t fl (t ||| 32#32) 0#32
    refine Entails.trans ?_ coreFpWpBlk_bFloatRoundExit_bupd
    refine Entails.trans (by
        unfold RCarry; sep_perm :
        _ ⊢ (FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
             FloatRoundScratch ab ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
             FloatRoundReadOnly ab rIdx pfx t fl (t ||| 32#32) ∗
             ptsToUninit (ab 0 + 32#64) 12 ∗
             ptsToUninit (ab 0 + 88#64) 4 ∗
             ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
             ptsToUninit (ab 0 + 100#64) 4 ∗
             ptsToUninit (ab 0 + 120#64) 8 ∗
             ptsToUninit (ab 0 + 128#64) 8 ∗
             ptsToUninit (ab 0 + 304#64) 56 ∗
             ptsToUninit (ab 0 + 384#64) 8 ∗
             ptsToUninit (ab 0 + 392#64) 8 ∗
             ptsToUninit (ab 0 + 400#64) 64 ∗
             ptsToUninit (ab 1) 4 ∗
             ptsToU32 (ab 1 + 4#64) .full 0#32) ∗ _) ?_
    refine Entails.trans (bupd_frame_r hRepack) (bupd_mono ?_)
    refine Entails.trans (by sep_perm) hEmitCall

/-- Phases 1–4 composition (`bFloatEntry = 102` → `bLoop = 1` on `±∞`/`NaN`, or `bFloatEmitEntry = 302`
    on finite `y`) with every stack slot and model invariant aligned to `ZigFmtFpEmit.core_fp_emit_ok`. -/
private theorem core_fp_phases1to4_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr apAddr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {y : BitVec 128} {xp : Bool} {t w p fl : BitVec 32} {td : Bool} {acc : List (BitVec 8)}
    {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hV8 : v8.truncate 64 = 0x41b0000000000000#64)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hWLt : w.toNat < 2 ^ 31)
    (hPLe : p.toInt ≤ 1000)
    (hFlNorm : (fl &&& FmtFp.flLeftAdj) ≠ 0#32 → (fl &&& FmtFp.flZeroPad) = 0#32)
    (hNoEovf : ¬ (p.toInt < 0 ∧ xp = true))
    (hLoopSpecial : FmtFp.f128Exp y = 0x7fff#15 →
      ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let out := FmtFp.fmtFpDecBytes y w p fl t
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (acc ++ out) ∗
       CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length (ab 0 + 7856#64) v8'))
    (hEmitFinite : FmtFp.f128Exp y ≠ 0x7fff#15 →
      let pref := FmtFp.fmtFpPrefixBytes y fl
      let pfx := floatPrefixAddr symAddr y fl
      ∀ (rIdx aIdx3 p' zOutIdx zOutMem : Nat) (limbs3 outMemLimbs : List (BitVec 32))
        (e3 : Int) (t' : BitVec 32) (z27 e'Raw : BitVec 64) (v8' : BitVec 128),
        fmtFpPadWrap w fl pref
            (if (t' ||| 0x20#32) = 0x66#32 then FmtFp.fmtFpBodyF rIdx aIdx3 p' fl limbs3
             else FmtFp.fmtFpBodyE p' fl t' e3 limbs3) =
          FmtFp.fmtFpDecBytes y w p fl t →
        (ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64 →
        rIdx < 1843 ∧ aIdx3 < 1843 ∧ zOutIdx < 1844 →
        zOutMem ≤ 1844 →
        FmtFp.LimbsLtBase limbs3 →
        ((zOutIdx = aIdx3 + limbs3.length ∧ zOutIdx ≤ zOutMem ∧
            outMemLimbs = limbs3 ++ List.replicate (zOutMem - zOutIdx) 0#32) ∨
          ((t' ||| 0x20#32) = 0x66#32 ∧ limbs3 = [] ∧ rIdx < zOutIdx ∧ zOutIdx ≤ aIdx3 ∧
            zOutMem = aIdx3 + outMemLimbs.length)) →
        ((t' ||| 0x20#32) = 0x66#32 → aIdx3 ≤ rIdx → limbs3 ≠ [] → rIdx < zOutMem) →
        ((limbs3 = [] → rIdx ≤ aIdx3 ∧ ((t' ||| 0x20#32) ≠ 0x66#32 → e3 = 0) ∧ e3 ≤ 0) ∧
          (∀ l0 rest, limbs3 = l0 :: rest → 0 < l0.toNat ∧ e3 = FmtFp.fmtFpCalcE aIdx3 rIdx limbs3)) →
        (t' = 0x66#32 ∨ t' = 0x46#32 ∨ t' = 0x65#32 ∨ t' = 0x45#32) →
        e'Raw.truncate 32 = BitVec.ofInt 32 e3 →
        v8'.truncate 64 = 0x41b0000000000000#64 →
        e3.natAbs < 2 ^ 31 →
        p' + (if e3 < 0 then 0 else e3.toNat) + 20 < 2 ^ 31 →
        (printfCoreFpRodataMem symAddr ∗
         sc.fileOwn td acc ∗
         ptsTo pfx .discarded pref ∗
         ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         ptsToU64 (ab 0 + 256#64) .full apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsToUninit (ab 0 + 384#64) 8 ∗
         FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
         ptsToUninit (ab 0) 80 ∗
         ptsToU64 (ab 0 + 80#64) .full pfx ∗
         ptsToUninit (ab 0 + 88#64) 4 ∗
         ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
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
         BigBufOwn (ab 0 + 464#64) rIdx aIdx3 zOutMem outMemLimbs ∗
         ptsToUninit (ab 1) 4 ∗
         ptsToUninit (ab 1 + 4#64) 4 ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatEmitEntry
          (coreFpEmitArgs (t'.zeroExtend 64) cnt sc.fAddr sPtr z27 (ab 0 + 7856#64) v8'
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zOutIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx3))
            (BitVec.ofNat 64 p') ((fl &&& FmtFp.flAltForm).zeroExtend 64)
            (w.zeroExtend 64) e'Raw)) :
    (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     CoreFrameFloatEntry ab apAddr nlArgAddr nlTypeAddr y ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEntry
      (coreFloatEntryArgs cnt sc.fAddr sPtr fl (ab 0 + 7856#64) v8 xp t w p) := by
  unfold CoreFrameFloatEntry
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hAbBounds => ?_
  let FStatic : SepProp :=
    ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
    ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
    ptsToU64 (ab 0 + 256#64) .full apAddr ∗
    ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
    ptsToUninit (ab 0 + 360#64) 24 ∗ F
  refine Entails.trans (by dsimp only [FStatic]; sep_perm :
      _ ⊢ printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
        FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
        FloatFrameActiveNoArg ab ∗
        ptsToUninit (ab 0 + 104#64) 4 ∗
        ptsToU128 (ab 0 + 384#64) .full y ∗ FStatic) ?_
  -- Phase 1 (`ZigFmtFpSpecial.core_fp_special_ok`): `bFloatEntry` → `bLoop` (`±∞`/`NaN`) or `bFloatExtract`.
  refine core_fp_special_ok hAb hV8 hDec hWLt hFlNorm hNoEovf ?_ ?_
  · -- Special (`±∞`/`NaN`): reassemble `CoreFrameLoop` and call `hLoopSpecial`.
    intro hSpec v8' hV8'
    refine Entails.trans ?_ (hLoopSpecial hSpec v8' hV8')
    unfold CoreFrameLoop CoreFrameStatic
    refine Entails.trans (by dsimp only [FStatic]; sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
             ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
             ptsToU64 (ab 0 + 256#64) .full apAddr ∗
             ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
             CoreFrameDead ab nlArgAddr nlTypeAddr) ∗
            (printfCoreFpRodataMem symAddr ∗
             sc.fileOwn true (acc ++ fmtFpDecBytes y w p fl t) ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗
             ptsToUninit (ab 0 + 360#64) 24 ∗
             ptsToUninit (ab 0 + 384#64) 8 ∗ F)) ?_
    refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hAbBounds (Entails.refl _)) (Entails.refl _)) ?_
    sep_perm
  · -- Finite (`f128Exp y ≠ 0x7fff#15`): chain Phase 2 → `core_fp_phases3to4_ok`.
    intro hNotSpecial v8_1 hV8_1
    dsimp only
    intro ⟨hE2Int, hE2Lo, hE2Hi, hP0ToNat, hP0Lt31⟩
    let pref := FmtFp.fmtFpPrefixBytes y fl
    let pfx := floatPrefixAddr symAddr y fl
    let p0 : Nat := if p.toInt < 0 then 6 else p.toInt.toNat
    let p0Bv : BitVec 32 := if p.toInt < 0 then 6#32 else p
    have hp0Le1000 : p0 ≤ 1000 := by dsimp only [p0]; split <;> omega
    have hP0BvEq : p0Bv = BitVec.ofNat 32 p0 := by
      apply BitVec.eq_of_toNat_eq
      rw [hP0ToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hP0Zext : p0Bv.zeroExtend 64 = BitVec.ofNat 64 p0 := by
      rw [hP0BvEq]; bv_omega
    -- Duplicate persistent `printfCoreFpRodataMem` to extract `ptsTo pfx .discarded pref`.
    have hDupRodata : printfCoreFpRodataMem symAddr ⊢
        printfCoreFpRodataMem symAddr ∗ ptsTo pfx .discarded pref := by
      have hDup : printfCoreFpRodataMem symAddr ⊢
          printfCoreFpRodataMem symAddr ∗ printfCoreFpRodataMem symAddr := by
        rw [← pers_dup]; exact Entails.refl _
      refine Entails.trans hDup (sepConj_mono (Entails.refl _)
        (Entails.trans (printfCoreFpRodataMem_prefix symAddr y fl)
          (pure_sepConj_elim_left fun _ => Entails.refl _)))
    let y2 := FmtFp.f128AddSpecFn (FmtFp.f128FrexpNonneg (FmtFp.f128Abs y)).1
      (FmtFp.f128FrexpNonneg (FmtFp.f128Abs y)).1
    let e2_1 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32
      then (FmtFp.f128FrexpNonneg (FmtFp.f128Abs y)).2.toInt - 1
      else (FmtFp.f128FrexpNonneg (FmtFp.f128Abs y)).2.toInt
    let e2_2 : Int := if FmtFp.f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
    let e2Bv : BitVec 32 := BitVec.ofInt 32 e2_2
    let y3 : BitVec 128 :=
      if FmtFp.f128CmpLe y2 0#128 != 0#32 then FmtFp.f128MulSpecFn y2 FmtFp.f128Pow2_28 else y2
    -- Downgrade `ptsToU128 (ab 0 + 288) .full y2` and split `uninit(+112, 24)` for Phase 2.
    unfold FloatExtractFrame FloatPrologueConst
    have hY2Down : ptsToU128 (ab 0 + 288#64) .full y2 ⊢ |==> ptsToUninit (ab 0 + 288#64) 16 :=
      AtomSep.stackFrame_ptsTo_to_uninit_len (by simp [leBytes128])
    have h112Split : ptsToUninit (ab 0 + 112#64) 24 ⊢
        ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 8 :=
      carve_uninit (a1 := ab 0 + 112#64) (a2 := ab 0 + 128#64) (m := 16) (n := 8) (k := 24) (by bv_omega) rfl
    refine Entails.trans (sepConj_mono hDupRodata (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU128 (ab 0 + 288#64) .full y2 ∗
          ptsToUninit (ab 0 + 112#64) 24 ∗ _) ?_
    refine Entails.trans (bupd_frame_r hY2Down) ?_
    refine Entails.trans (bupd_mono (sepConj_mono (Entails.refl _) (sepConj_mono h112Split (Entails.refl _)))) ?_
    refine Entails.trans (bupd_mono (by sep_perm :
        _ ⊢ ptsToUninit (ab 0 + 464#64) 7376 ∗
          ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
          ptsToU128 (ab 0 + 272#64) .full zigCst16Off0Val ∗
          (printfCoreFpRodataMem symAddr ∗ ptsTo pfx .discarded pref ∗ sc.fileOwn td acc ∗
           ptsToU64 (ab 0 + 136#64) .full (ab 0 + 464#64 - 0x10000#64) ∗
           ptsToU128 (ab 0 + 144#64) .full zigCst16Off30Val ∗
           ptsToU128 (ab 0 + 160#64) .full zigCst16Off20Val ∗
           ptsToU128 (ab 0 + 176#64) .full zigCst16Off10Val ∗
           ptsToUninit (ab 0 + 192#64) 4 ∗
           ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
           ptsToU64 (ab 0 + 200#64) .full (ab 0 + 426#64) ∗
           ptsToU64 (ab 0 + 216#64) .full (ab 0 + 427#64) ∗
           ptsToU64 (ab 0 + 232#64) .full nlTypeAddr ∗
           ptsToU64 (ab 0 + 240#64) .full (ab 0 + 436#64) ∗
           ptsToU64 (ab 0 + 248#64) .full nlArgAddr ∗
           ptsToUninit (ab 0 + 264#64) 4 ∗
           ptsToUninit (ab 0) 64 ∗
           ptsToU32 (ab 0 + 64#64) .full (if pref.length = 0 then 1#32 else 0#32) ∗
           ptsToUninit (ab 0 + 68#64) 12 ∗
           ptsToU64 (ab 0 + 80#64) .full pfx ∗
           ptsToUninit (ab 0 + 88#64) 4 ∗
           ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
           ptsToU32 (ab 0 + 96#64) .full t ∗
           ptsToUninit (ab 0 + 100#64) 4 ∗
           ptsToU32 (ab 0 + 104#64) .full fl ∗
           ptsToU32 (ab 0 + 108#64) .full (t ||| 32#32) ∗
           ptsToUninit (ab 0 + 128#64) 8 ∗
           ptsToUninit (ab 0 + 304#64) 56 ∗
           ptsToUninit (ab 0 + 384#64) 8 ∗
           ptsToUninit (ab 0 + 392#64) 8 ∗
           ptsToUninit (ab 0 + 400#64) 64 ∗
           ptsToUninit (ab 1) 4 ∗
           ptsToU32 (ab 1 + 4#64) .full e2Bv ∗ FStatic))) ?_
    refine Entails.trans (bupd_mono ?_) coreFpWpBlk_bFloatExtract_bupd
    -- Phase 2 (`ZigFmtFpExtract.core_fp_extract_of_finite_ok`): `bFloatExtract` → `bFloatAfterExtract`.
    refine core_fp_extract_of_finite_ok (y := y) hNotSpecial rfl ?_
    dsimp only
    intro ⟨hLimbs0Ne, hLimbs0Len, hLimbs0Lt, hLimbs0Zero, _⟩ v8_2 hV8_2
    have hV8_2Eq : v8_2.truncate 64 = 0x41b0000000000000#64 := hV8_2.trans hV8_1
    have hE2Trunc : (e2Bv.zeroExtend 64).truncate 32 = e2Bv := by bv_omega
    rw [hE2Trunc, hP0Zext]
    have hZeroOrNz :
        (e2Bv.toInt = 0 ∧
          FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3 = [0#32]) ∨
        (2 ^ 28 ≤ ((FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3).head hLimbs0Ne).toNat ∧
         ((FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3).head hLimbs0Ne).toNat < 2 ^ 29) := by
      by_cases hZ : FmtFp.f128IsZero y = true
      · have ⟨hy3Z, he2Z⟩ := fmtFp_zero_eval y hZ
        refine Or.inl ⟨?_, hLimbs0Zero hy3Z⟩
        rw [hE2Int]; exact he2Z
      · have hNz : FmtFp.f128IsZero y = false := Bool.eq_false_iff.mpr hZ
        have ⟨_, hLo, hHi⟩ := fmtFp_extract_head_bounds y hNotSpecial hNz
        exact Or.inr ⟨hLo, hHi⟩
    have hShuffle : ∀ (B : SepProp),
        (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗ ptsTo pfx .discarded pref ∗
         FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
         ptsToUninit (ab 0) 80 ∗ ptsToU64 (ab 0 + 80#64) .full pfx ∗
         ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
         ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
         ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 4 ∗
         ptsToUninit (ab 0 + 116#64) 20 ∗ ptsToUninit (ab 0 + 288#64) 8 ∗
         ptsToUninit (ab 0 + 296#64) 64 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
         ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 15 ∗
         ptsToUninit (ab 0 + 415#64) 12 ∗ ptsToUninit (ab 0 + 427#64) 9 ∗
         ptsToUninit (ab 0 + 436#64) 28 ∗ B ∗
         ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4 ∗ FStatic) ⊢
        (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗ ptsTo pfx .discarded pref ∗
         ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
         ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
         ptsToU64 (ab 0 + 256#64) .full apAddr ∗
         ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
         ptsToUninit (ab 0 + 360#64) 24 ∗
         ptsToUninit (ab 0 + 384#64) 8 ∗
         FloatPrologueConst ab nlArgAddr nlTypeAddr ∗
         ptsToUninit (ab 0) 80 ∗ ptsToU64 (ab 0 + 80#64) .full pfx ∗
         ptsToUninit (ab 0 + 88#64) 4 ∗ ptsToU32 (ab 0 + 92#64) .full (BitVec.ofNat 32 pref.length) ∗
         ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToU32 (ab 0 + 104#64) .full fl ∗
         ptsToUninit (ab 0 + 108#64) 4 ∗ ptsToUninit (ab 0 + 112#64) 4 ∗
         ptsToUninit (ab 0 + 116#64) 20 ∗ ptsToUninit (ab 0 + 288#64) 8 ∗
         ptsToUninit (ab 0 + 296#64) 64 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
         ptsToUninit (ab 0 + 400#64) 15 ∗ ptsToUninit (ab 0 + 415#64) 12 ∗
         ptsToUninit (ab 0 + 427#64) 9 ∗ ptsToUninit (ab 0 + 436#64) 28 ∗ B ∗
         ptsToUninit (ab 1) 4 ∗ ptsToUninit (ab 1 + 4#64) 4 ∗ F) := by
      intro B; dsimp only [FStatic]; sep_perm
    refine core_fp_phases3to4_ok hAb hAbBounds hV8_2Eq hDec
      (by rw [hE2Int]; exact hE2Lo) (by rw [hE2Int]; exact hE2Hi)
      rfl hp0Le1000 hLimbs0Ne hLimbs0Len hLimbs0Lt hZeroOrNz ?_
    intro aIdx3 p' zOutIdx zOutMem limbs3 outMemLimbs e3 t' z27 e'Raw v8' hRoundEq hAdjEq
      hIdx hZOutMemLe hLt hZRel hMemCov hE3 hT' hERaw hV8' hENat hPLen
    have hBytesEq : fmtFpPadWrap w fl pref
        (if (t' ||| 0x20#32) = 0x66#32 then FmtFp.fmtFpBodyF (if e2Bv.toInt < 0 then 0 else 1728) aIdx3 p' fl limbs3
         else FmtFp.fmtFpBodyE p' fl t' e3 limbs3) =
        FmtFp.fmtFpDecBytes y w p fl t := by
      have hMain := fmtFpDecBytes_finite_eq_padWrap y w p fl t hNotSpecial
      dsimp only at hMain hRoundEq
      have hMain' := hMain hE2Int
      -- Substitute `hRoundEq` and `hAdjEq` without unfolding any pure `FmtFp` functions.
      have hHelper : ∀ (r : Nat) (s : Nat × List (BitVec 32) × Int)
          (rp : Nat × List (BitVec 32) × Int) (ad : BitVec 32 × Nat),
          rp = (aIdx3, limbs3, e3) → ad = (t', p') →
          (let body := if (ad.1 ||| 0x20#32) = 0x66#32 then FmtFp.fmtFpBodyF r rp.1 ad.2 fl rp.2.1
             else FmtFp.fmtFpBodyE ad.2 fl ad.1 rp.2.2 rp.2.1
           fmtFpPadWrap w fl pref body = FmtFp.fmtFpDecBytes y w p fl t) →
          fmtFpPadWrap w fl pref
            (if (t' ||| 0x20#32) = 0x66#32 then FmtFp.fmtFpBodyF r aIdx3 p' fl limbs3
             else FmtFp.fmtFpBodyE p' fl t' e3 limbs3) =
            FmtFp.fmtFpDecBytes y w p fl t := by
        rintro r s rp ad rfl rfl h; exact h
      exact hHelper (if e2Bv.toInt < 0 then 0 else 1728)
        (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
          (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3))
        (FmtFp.fmtFpRoundPhase (if e2Bv.toInt < 0 then 0 else 1728)
          (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
            (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3)).1
          p0 (decide (p0 ≠ 0)) (t ||| 0x20#32)
          (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
            (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3)).2.1)
        (FmtFp.fmtFpAdjustG (if e2Bv.toInt < 0 then 0 else 1728)
          (FmtFp.fmtFpRoundPhase (if e2Bv.toInt < 0 then 0 else 1728)
            (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
              (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3)).1
            p0 (decide (p0 ≠ 0)) (t ||| 0x20#32)
            (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
              (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3)).2.1).1
          p0 fl t
          (FmtFp.fmtFpRoundPhase (if e2Bv.toInt < 0 then 0 else 1728)
            (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
              (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3)).1
            p0 (decide (p0 ≠ 0)) (t ||| 0x20#32)
            (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
              (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3)).2.1).2.1
          (FmtFp.fmtFpRoundPhase (if e2Bv.toInt < 0 then 0 else 1728)
            (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
              (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3)).1
            p0 (decide (p0 ≠ 0)) (t ||| 0x20#32)
            (fmtFpScaleModel (if e2Bv.toInt < 0 then 0 else 1728) p0 e2Bv (t ||| 0x20#32)
              (FmtFp.fmtFpExtractAux FmtFp.f128SubSpecFn FmtFp.f128MulSpecFn 12 y3)).2.1).2.2)
        hRoundEq (by rw [hRoundEq]; exact hAdjEq) hMain'
    exact Entails.trans (hShuffle _)
      (hEmitFinite hNotSpecial (if e2Bv.toInt < 0 then 0 else 1728) aIdx3 p' zOutIdx zOutMem
        limbs3 outMemLimbs e3 t' z27 e'Raw v8' hBytesEq
        hAbBounds hIdx hZOutMemLe hLt hZRel hMemCov hE3 hT' hERaw hV8' hENat hPLen)

/-! ## 5. End-to-End Public Decimal Float Arm Theorem (`bFloatEntry` → `bLoop`) -/

/-- End-to-end verification of the decimal floating-point arm (`bFloatEntry = 102` → `bLoop = 1`)
    of musl 1.2.5 `fmt_fp` inlined inside `printf_core` for every `binary128` input `y` (finite,
    zero, subnormal, `±∞`, `NaN`) and every decimal conversion specifier (`e`/`E`/`f`/`F`/`g`/`G`),
    emitting `FmtFp.fmtFpDecBytes y w p fl t` and reclaiming full `CoreFrameLoop`. -/
public theorem core_arm_float_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {sc : SnStreamCfg} {vc : VaFpCfg} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp}
    {cnt : Nat} {sPtr apAddr nlArgAddr nlTypeAddr : BitVec 64} {v8 : BitVec 128}
    {y : BitVec 128} {xp : Bool} {t w p fl : BitVec 32} {td : Bool} {acc : List (BitVec 8)}
    {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hV8 : v8.truncate 64 = 0x41b0000000000000#64)
    (hDec : FmtFp.isDecFloatConv t = true)
    (hWLt : w.toNat < 2 ^ 31)
    (hPLe : p.toInt ≤ 1000)
    (hFlNorm : (fl &&& FmtFp.flLeftAdj) ≠ 0#32 → (fl &&& FmtFp.flZeroPad) = 0#32)
    (hNoEovf : ¬ (p.toInt < 0 ∧ xp = true))
    (hLoop : ∀ (v8' : BitVec 128), v8'.truncate 64 = 0x41b0000000000000#64 →
      let out := FmtFp.fmtFpDecBytes y w p fl t
      (printfCoreFpRodataMem symAddr ∗ sc.fileOwn true (acc ++ out) ∗
       CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bLoop
        (coreLoopArgs cnt sc.fAddr sPtr out.length (ab 0 + 7856#64) v8')) :
    (printfCoreFpRodataMem symAddr ∗ sc.fileOwn td acc ∗
     CoreFrameFloatEntry ab apAddr nlArgAddr nlTypeAddr y ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatEntry
      (coreFloatEntryArgs cnt sc.fAddr sPtr fl (ab 0 + 7856#64) v8 xp t w p) := by
  refine core_fp_phases1to4_ok hAb hV8 hDec hWLt hPLe hFlNorm hNoEovf
    (fun _ => hLoop) ?_
  intro hNotSpecial
  dsimp only
  intro rIdx aIdx3 p' zOutIdx zOutMem limbs3 outMemLimbs e3 t' z27 e'Raw v8'
    hBytesEq hAbBounds hIdx hZOutMemLe hLt hZRel hMemCov hE3 hT' hERaw hV8' hENat hPLen
  refine core_fp_emit_ok hAbBounds (by omega) (by omega) (by omega) hZOutMemLe hLt hZRel hMemCov
    ⟨fun hNil => let ⟨h1, h2, h3⟩ := hE3.1 hNil; ⟨h1, h3, h2⟩, hE3.2⟩
    hT' (by bv_omega) (by bv_omega) (by unfold FmtFp.flAltForm; bv_omega) (by bv_omega) hERaw
    (fmtFpPrefixBytes_length_le y fl) (flPadMask_ne_both_of_flNorm hFlNorm) hENat hPLen hWLt ?_
  intro v8'' hV8''
  dsimp only
  rw [hBytesEq]
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (floatPrefixAddr symAddr y fl) .discarded (FmtFp.fmtFpPrefixBytes y fl) ∗
        (printfCoreFpRodataMem symAddr ∗
         sc.fileOwn true (acc ++ FmtFp.fmtFpDecBytes y w p fl t) ∗
         CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ F)) ?_
  exact Entails.trans (AtomSep.sepConj_elim_right _ _) (hLoop v8'' (hV8''.trans hV8'))

end VerifiedLibraries.Musl.Snprintf.Zig
