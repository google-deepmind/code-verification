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
import ProofLib.Core.BV.Solve

/-!
# Phase 3 (Base-`10^9` Scaling & Decimal Exponent `e0`) for Zig/Musl `fmt_fp`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFmtFpScale`)

Verifies `bFloatAfterExtract` (`b169`, `0x0ad8`) through `bFloatRoundCheck` (`b204`, `0x0d94`) of
`zigPrintfCore` (`VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4`) on ProofLib V5
(`MidProg`, `CoreFpWpBlk`):
- Part 1 (`b170..b179`): base-`10^9` left-shift (`e2 > 0`, `sh = min(e2, 29)`, magic division by
  `10^9`, carry prepend, trailing-zero limb stripping), matching `Base10e9.shlLoop`.
- Part 2 (`b188..b197`): base-`10^9` right-shift (`e2 < 0`, `need = 1 + (p0 + 45) / 9`,
  `sh = min(-e2, 9)`, carry append, leading-zero pop, stock musl truncation), matching
  `Base10e9Shr.shrLoop` (including `%f` underflow to an empty active slice with a non-zero sentinel).
- Part 3 (`b198..b203`): decimal exponent `e0` calculation, matching `FmtFpModel.fmtFpCalcE`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Pure.FmtFp
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. Public Constants, Entry/Exit Argument Lists, & Model Helpers -/

/-- `movi v3.4s, #10` constant initialized in `b170` / `b188` and live at `bFloatRoundCheck`. -/
@[expose] public def fpV3Const : BitVec 128 := 792281625327110816715484692490#128

/-- Exact 11-value entry argument list for `bFloatAfterExtract` (`b169`, `0x0ad8`). -/
@[expose] public def coreFpAfterExtractArgs
    (cntVal fAddr sPtr rOff fp : BitVec 64) (v8 : BitVec 128)
    (e2Reg rPtr p0Reg cntRem zPtr : BitVec 64) : List Val :=
  [Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 rOff,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 e2Reg, Val.int .w64 rPtr,
   Val.int .w64 p0Reg, Val.int .w64 cntRem, Val.int .w64 zPtr]

/-- Exact 14-value entry argument list for `bFloatRoundCheck` (`b204`, `0x0d94`). -/
@[expose] public def coreFpRoundCheckArgs
    (w96 tLower : BitVec 32) (cntVal fAddr sPtr zPtr fp : BitVec 64) (v8 : BitVec 128)
    (rPtr aPtr p0Reg cntRem e0Reg : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 zPtr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 rPtr, Val.int .w64 aPtr,
   Val.int .w64 p0Reg, Val.int .w64 cntRem, Val.int .w64 e0Reg, Val.v128 fpV3Const]

/-- `big[1844]` ownership after `%f`/`%F` right-shift underflow (`aIdx = zIdx`, `limbs = []`):
    `[0 .. rIdx)` is uninit, `[rIdx .. aIdx)` is zeroed, slot `aIdx` retains the non-zero carry
    `sentinel` read by `b196`, and `[aIdx + 1 .. 1844)` is uninit. -/
@[expose] public def BigBufOwnEmptySentinel (bigBase : BitVec 64) (rIdx aIdx : Nat)
    (sentinel : BitVec 32) : SepProp :=
  ⌜rIdx ≤ aIdx ∧ aIdx < 1844⌝ ∗
  ptsToUninit bigBase (4 * rIdx) ∗
  ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * rIdx)) .full (List.replicate (aIdx - rIdx) 0#32) ∗
  ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
  ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1)))

/-- Post-scaling `big[1844]` ownership:
    - On `%f`/`%F` right-shift underflow (`limbs = [] ∧ e2.toInt < 0`), `BigBufOwnEmptySentinel`
      with a non-zero sentinel at `aIdx`.
    - Otherwise, `BigBufOwn` covering `[aIdx .. zMemIdx)` with `zMemIdx - zIdx` trailing `0#32`
      padding limbs preserved from `shlLoop`'s trailing-zero strip (`zIdx ≤ zMemIdx ≤ 1844`, and
      `aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx`, so `%f` emit can safely read `big[aIdx .. rIdx]`). -/
@[expose] public def BigBufOwnScaled (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (e2 : BitVec 32) : SepProp :=
  if limbs = [] ∧ e2.toInt < 0 then
    ∃ₛ s : BitVec 32, ⌜s ≠ 0#32⌝ ∗ BigBufOwnEmptySentinel bigBase rIdx aIdx s
  else
    ∃ₛ zMemIdx : Nat,
      ⌜zIdx ≤ zMemIdx ∧ zMemIdx ≤ 1844 ∧ (aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx)⌝ ∗
      BigBufOwn bigBase rIdx aIdx zMemIdx (limbs ++ List.replicate (zMemIdx - zIdx) 0#32)

/-- Downgrade `k` trailing `0#32` padding limbs back to uninitialized memory (`|==>`). -/
public theorem bigBufOwn_drop_trailing_zeros (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) :
    ∀ k : Nat,
      BigBufOwn bigBase rIdx aIdx (zIdx + k) (limbs ++ List.replicate k 0#32) ⊢
        |==> BigBufOwn bigBase rIdx aIdx zIdx limbs
  | 0 => by simpa using bupd_intro (BigBufOwn bigBase rIdx aIdx zIdx limbs)
  | k + 1 => by
    have hRepSucc : ∀ n, List.replicate (n + 1) (0#32 : BitVec 32) =
        List.replicate n 0#32 ++ [0#32] := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn =>
        calc List.replicate (n + 1 + 1) (0#32 : BitVec 32)
            = 0#32 :: List.replicate (n + 1) 0#32 := rfl
          _ = 0#32 :: (List.replicate n 0#32 ++ [0#32]) := congrArg (0#32 :: ·) ihn
          _ = List.replicate (n + 1) 0#32 ++ [0#32] := rfl
    have hRep : limbs ++ List.replicate (k + 1) 0#32 =
        (limbs ++ List.replicate k 0#32) ++ [0#32] := by
      rw [hRepSucc k, List.append_assoc]
    rw [hRep]
    have hStep := bigBufOwn_pop_back_zero bigBase rIdx aIdx (zIdx + (k + 1))
      (limbs ++ List.replicate k 0#32)
    rw [show zIdx + (k + 1) - 1 = zIdx + k by omega] at hStep
    rw [← bupd_trans (BigBufOwn bigBase rIdx aIdx zIdx limbs)]
    exact Entails.trans hStep (bupd_mono (bigBufOwn_drop_trailing_zeros bigBase rIdx aIdx zIdx limbs k))

/-- Pack a `BigBufOwn` with `zMemIdx - zIdx` trailing `0#32` limbs into `BigBufOwnScaled`. -/
public theorem bigBufOwnScaled_intro (bigBase : BitVec 64) (rIdx aIdx zIdx zMemIdx : Nat)
    (limbs : List (BitVec 32)) (e2 : BitVec 32)
    (hNotUnderflow : ¬ (limbs = [] ∧ e2.toInt < 0))
    (hZLe : zIdx ≤ zMemIdx) (hZMemLe : zMemIdx ≤ 1844)
    (hMemGtR : aIdx ≤ rIdx → limbs ≠ [] → rIdx < zMemIdx) :
    BigBufOwn bigBase rIdx aIdx zMemIdx (limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ⊢
      BigBufOwnScaled bigBase rIdx aIdx zIdx limbs e2 := by
  unfold BigBufOwnScaled
  simp only [hNotUnderflow, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro
    (fun zM =>
      ⌜zIdx ≤ zM ∧ zM ≤ 1844 ∧ (aIdx ≤ rIdx → limbs ≠ [] → rIdx < zM)⌝ ∗
      BigBufOwn bigBase rIdx aIdx zM (limbs ++ List.replicate (zM - zIdx) 0#32))
    zMemIdx)
  exact pure_sepConj_intro_left ⟨hZLe, hZMemLe, hMemGtR⟩ (Entails.refl _)

/-- Pack a plain `BigBufOwn` (zero trailing padding) into `BigBufOwnScaled`. -/
public theorem bigBufOwnScaled_of_bigBufOwn (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (e2 : BitVec 32)
    (hNotUnderflow : ¬ (limbs = [] ∧ e2.toInt < 0))
    (hZLe : zIdx ≤ 1844)
    (hGtR : aIdx ≤ rIdx → limbs ≠ [] → rIdx < zIdx) :
    BigBufOwn bigBase rIdx aIdx zIdx limbs ⊢
      BigBufOwnScaled bigBase rIdx aIdx zIdx limbs e2 := by
  have h := bigBufOwnScaled_intro bigBase rIdx aIdx zIdx zIdx limbs e2 hNotUnderflow
    (Nat.le_refl _) hZLe hGtR
  simpa using h

/-- Focus the leading limb `l0` at `aIdx` inside `BigBufOwnScaled` when `limbs = l0 :: tl`. -/
public theorem bigBufOwnScaled_focus_head (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (l0 : BitVec 32) (tl : List (BitVec 32)) (e2 : BitVec 32) :
    BigBufOwnScaled bigBase rIdx aIdx zIdx (l0 :: tl) e2 ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full l0 ∗
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full l0 -∗
        BigBufOwnScaled bigBase rIdx aIdx zIdx (l0 :: tl) e2) := by
  unfold BigBufOwnScaled
  simp only [reduceCtorEq, false_and, ↓reduceIte]
  refine sepExists_elim fun zMemIdx => pure_sepConj_elim_left fun hMem => ?_
  have hF := bigBufOwn_focus_limb bigBase rIdx aIdx zMemIdx
    ((l0 :: tl) ++ List.replicate (zMemIdx - zIdx) 0#32) 0 (by simp)
  simp only [Nat.add_zero, List.cons_append, List.getElem_cons_zero] at hF
  refine Entails.trans hF (sepConj_mono (Entails.refl _) (sepImp_intro ?_))
  refine Entails.trans
    (Entails.trans (sepConj_mono (sepForall_elim _ l0) (Entails.refl _)) (sepImp_mp _ _)) ?_
  refine Entails.trans ?_ (sepExists_intro
    (fun zM =>
      ⌜zIdx ≤ zM ∧ zM ≤ 1844 ∧ (aIdx ≤ rIdx → l0 :: tl ≠ [] → rIdx < zM)⌝ ∗
      BigBufOwn bigBase rIdx aIdx zM ((l0 :: tl) ++ List.replicate (zM - zIdx) 0#32))
    zMemIdx)
  exact pure_sepConj_intro_left hMem (Entails.refl _)

/-- Downgrade a non-underflow `BigBufOwnScaled` to plain `BigBufOwn` (`|==>`). -/
public theorem bigBufOwnScaled_to_bigBufOwn_bupd (bigBase : BitVec 64) (rIdx aIdx zIdx : Nat)
    (limbs : List (BitVec 32)) (e2 : BitVec 32)
    (hNotUnderflow : ¬ (limbs = [] ∧ e2.toInt < 0)) :
    BigBufOwnScaled bigBase rIdx aIdx zIdx limbs e2 ⊢
      |==> BigBufOwn bigBase rIdx aIdx zIdx limbs := by
  unfold BigBufOwnScaled
  simp only [hNotUnderflow, ↓reduceIte]
  refine sepExists_elim fun zMemIdx => pure_sepConj_elim_left fun ⟨hZLe, _, _⟩ => ?_
  have hD := bigBufOwn_drop_trailing_zeros bigBase rIdx aIdx zIdx limbs (zMemIdx - zIdx)
  rwa [show zIdx + (zMemIdx - zIdx) = zMemIdx by omega] at hD

/-- Pure scaling + exponent computation matching `fmtFpDecBytes` (`shlLoop`, `shrLoop`, `fmtFpCalcE`). -/
@[expose] public def fmtFpScaleModel (rIdx p0 : Nat) (e2 tLower : BitVec 32)
    (limbs : List (BitVec 32)) : Nat × List (BitVec 32) × Int :=
  let dCap : Nat := (p0 + 45) / 9 + 1
  let (aIdx1, limbs1) :=
    if e2.toInt > 0 then shlLoop e2.toInt.toNat rIdx limbs
    else (rIdx, limbs)
  let isF0 := tLower == 0x66#32
  let (aIdx2, limbs2) :=
    if e2.toInt < 0 then shrLoop isF0 rIdx dCap (-e2.toInt).toNat aIdx1 limbs1
    else (aIdx1, limbs1)
  (aIdx2, limbs2, fmtFpCalcE aIdx2 rIdx limbs2)

/-- Reclaim `BigBufOwnEmptySentinel` back into `ptsToUninit bigBase 7376`. -/
public theorem bigBufOwnEmptySentinel_reclaim (bigBase : BitVec 64) (rIdx aIdx : Nat)
    (sentinel : BitVec 32) :
    BigBufOwnEmptySentinel bigBase rIdx aIdx sentinel ⊢ |==> ptsToUninit bigBase 7376 := by
  unfold BigBufOwnEmptySentinel
  refine pure_sepConj_elim_left fun ⟨hr, ha⟩ => ?_
  have hRep := ptsToU32Array_to_uninit (bigBase + BitVec.ofNat 64 (4 * rIdx)) (List.replicate (aIdx - rIdx) 0#32)
  rw [List.length_replicate] at hRep
  have hSent := AtomSep.ptsToU32_to_uninit (bigBase + BitVec.ofNat 64 (4 * aIdx)) sentinel
  refine Entails.trans
    (ProofLib.Arm64.V5.bupd_pair (bupd_intro _)
      (ProofLib.Arm64.V5.bupd_pair hRep (ProofLib.Arm64.V5.bupd_pair hSent (bupd_intro _))))
    (bupd_mono ?_)
  have hA1 : (bigBase + BitVec.ofNat 64 (4 * aIdx)) + 4#64 =
      bigBase + BitVec.ofNat 64 (4 * (aIdx + 1)) := by
    rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    congr 2
  have hm3 := AtomSep.ptsToUninit_coalesce_entails (m := 4) (n := 4 * (1844 - (aIdx + 1))) hA1
  rw [show 4 + 4 * (1844 - (aIdx + 1)) = 4 * (1844 - aIdx) by omega] at hm3
  have hA2 : (bigBase + BitVec.ofNat 64 (4 * rIdx)) + BitVec.ofNat 64 (4 * (aIdx - rIdx)) =
      bigBase + BitVec.ofNat 64 (4 * aIdx) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hm2 := AtomSep.ptsToUninit_coalesce_entails (m := 4 * (aIdx - rIdx)) (n := 4 * (1844 - aIdx)) hA2
  rw [show 4 * (aIdx - rIdx) + 4 * (1844 - aIdx) = 4 * (1844 - rIdx) by omega] at hm2
  have hm1 := AtomSep.ptsToUninit_coalesce_entails (addr1 := bigBase)
    (addr2 := bigBase + BitVec.ofNat 64 (4 * rIdx)) (m := 4 * rIdx) (n := 4 * (1844 - rIdx)) rfl
  rw [show 4 * rIdx + 4 * (1844 - rIdx) = 7376 by omega] at hm1
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hm3))
    (Entails.trans (sepConj_mono (Entails.refl _) hm2) hm1)

/-- Focus any zeroed prefix slot `i ∈ [rIdx, aIdx)` inside `BigBufOwnEmptySentinel`. -/
public theorem bigBufOwnEmptySentinel_focus_zero_prefix (bigBase : BitVec 64)
    (rIdx aIdx : Nat) (sentinel : BitVec 32) (i : Nat) (hLo : rIdx ≤ i) (hHi : i < aIdx) :
    BigBufOwnEmptySentinel bigBase rIdx aIdx sentinel ⊢
      ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full 0#32 ∗
      (ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full 0#32 -∗
        BigBufOwnEmptySentinel bigBase rIdx aIdx sentinel) := by
  unfold BigBufOwnEmptySentinel
  refine pure_sepConj_elim_left fun ⟨hr, ha⟩ => ?_
  have hk : i - rIdx < (List.replicate (aIdx - rIdx) 0#32).length := by simp; omega
  have hF := ptsToU32Array_focus (bigBase + BitVec.ofNat 64 (4 * rIdx)) .full
    (List.replicate (aIdx - rIdx) 0#32) (i - rIdx) hk
  have hAddr : (bigBase + BitVec.ofNat 64 (4 * rIdx)) + BitVec.ofNat 64 (4 * (i - rIdx)) =
      bigBase + BitVec.ofNat 64 (4 * i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hElem : (List.replicate (aIdx - rIdx) 0#32)[i - rIdx]'hk = 0#32 := by simp
  have hSet : (List.replicate (aIdx - rIdx) 0#32).set (i - rIdx) 0#32 =
      List.replicate (aIdx - rIdx) 0#32 := by
    apply List.ext_getElem (by simp)
    intro j hj _
    by_cases hje : j = i - rIdx <;> simp [hje]
  rw [hAddr, hElem] at hF
  have hPull :
      (ptsToUninit bigBase (4 * rIdx) ∗
       ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * rIdx)) .full (List.replicate (aIdx - rIdx) 0#32) ∗
       ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
       ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1)))) ⊢
      (ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * rIdx)) .full (List.replicate (aIdx - rIdx) 0#32) ∗
       (ptsToUninit bigBase (4 * rIdx) ∗
        ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
        ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1))))) := by
    sep_perm
  refine Entails.trans hPull ?_
  refine Entails.trans (sepConj_mono hF (Entails.refl _)) ?_
  rw [sepConj_assoc]
  refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
  let W := ∀ₛ w, ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full w -∗
    ptsToU32Array (bigBase + BitVec.ofNat 64 (4 * rIdx)) .full
      ((List.replicate (aIdx - rIdx) 0#32).set (i - rIdx) w)
  let R := ptsToUninit bigBase (4 * rIdx) ∗
    ptsToU32 (bigBase + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
    ptsToUninit (bigBase + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1)))
  refine Entails.trans (by sep_perm :
      (W ∗ R) ∗ ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full 0#32 ⊢
      (W ∗ ptsToU32 (bigBase + BitVec.ofNat 64 (4 * i)) .full 0#32) ∗ R) ?_
  refine Entails.trans (sepConj_mono
    (Entails.trans (sepConj_mono (sepForall_elim _ 0#32) (Entails.refl _)) (sepImp_mp _ _))
    (Entails.refl _)) ?_
  rw [hSet]
  exact pure_sepConj_intro_left ⟨hr, ha⟩ (by dsimp only [R]; sep_perm)

/-! ## 2. Pure Arithmetic, Magic Division, Pointer, & List Lemmas -/

private def magic1e9 : BitVec 64 := 0x0044b82fa09b5a53#64

private theorem big_addr_toNat {ab : AllocaId → BitVec 64}
    (hNoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) {i : Nat} (hi : i ≤ 1843) :
    ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * i)).toNat = (ab 0).toNat + 464 + 4 * i := by
  have h1 : (ab 0 + 464#64).toNat = (ab 0).toNat + 464 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem big_addr_add4 (base : BitVec 64) (i : Nat) :
    (base + BitVec.ofNat 64 (4 * i)) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 2

private theorem big_addr_sub4 (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (base + BitVec.ofNat 64 (4 * i)) - 4#64 = base + BitVec.ofNat 64 (4 * (i - 1)) := by
  have h1 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * (i - 1)) + 4#64 := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem big_addr_add_neg4 (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (base + BitVec.ofNat 64 (4 * i)) + 18446744073709551612#64 =
      base + BitVec.ofNat 64 (4 * (i - 1)) := by
  have hNeg : (18446744073709551612#64 : BitVec 64) = -4#64 := rfl
  rw [hNeg, ← BitVec.sub_eq_add_neg]; exact big_addr_sub4 base hi

private theorem big_addr_ule {ab : AllocaId → BitVec 64}
    (hNoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) {i j : Nat} (hi : i ≤ 1843) (hj : j ≤ 1843) :
    ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * j)).ule
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * i)) = decide (j ≤ i) := by
  simp only [BitVec.ule, big_addr_toNat hNoWrap hi, big_addr_toNat hNoWrap hj]
  by_cases h : j ≤ i <;> simp [h] <;> omega

private theorem big_addr_sub4_ule {ab : AllocaId → BitVec 64}
    (hNoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) {i j : Nat} (hi : i ≤ 1843) (hj : j ≤ 1843) :
    ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * j)).ule
      (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * i)) - 4#64) = decide (j + 1 ≤ i) := by
  have hSub : (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * i)) - 4#64).toNat =
      (ab 0).toNat + 464 + 4 * i - 4 := by
    have hPos : 4 ≤ ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * i)).toNat := by
      rw [big_addr_toNat hNoWrap hi]; omega
    rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hPos),
      big_addr_toNat hNoWrap hi, BitVec.toNat_ofNat]
  simp only [BitVec.ule, hSub, big_addr_toNat hNoWrap hj]
  by_cases h : j + 1 ≤ i <;> simp [h] <;> omega

private theorem big_addr_add_neg4_ule {ab : AllocaId → BitVec 64}
    (hNoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) {i j : Nat} (hi : i ≤ 1843) (hj : j ≤ 1843) :
    ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * j)).ule
      (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * i)) + 18446744073709551612#64) = decide (j + 1 ≤ i) := by
  have hNeg : (18446744073709551612#64 : BitVec 64) = -4#64 := rfl
  rw [hNeg, ← BitVec.sub_eq_add_neg]
  exact big_addr_sub4_ule hNoWrap hi hj

private theorem big_addr_eq {ab : AllocaId → BitVec 64}
    (hNoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) {i j : Nat} (hi : i ≤ 1843) (hj : j ≤ 1843) :
    (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * i)) ==
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * j))) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro hEq
    have hN := congrArg BitVec.toNat hEq
    rw [big_addr_toNat hNoWrap hi, big_addr_toNat hNoWrap hj] at hN
    omega

/-- Exactness of LLVM's magic division by `10^9`: `(x >>> 9) * 0x0044b82fa09b5a53 >>> (64 + 11)`. -/
private theorem umulh_magic1e9_div (x : BitVec 64) (hx : x.toNat < 2 ^ 29 * BASE) :
    evalBinOp .mulhU .w64 (x >>> 9) magic1e9 >>> 11 = BitVec.ofNat 64 (x.toNat / BASE) := by
  have hBase : BASE = 1000000000 := rfl
  have hMagic : magic1e9.toNat = 19342813113834067 := rfl
  change (BitVec.ofNat 64 (((x >>> 9).toNat * magic1e9.toNat) / 2 ^ 64)) >>> 11 = _
  apply BitVec.eq_of_toNat_eq
  have hShr9 : (x >>> 9).toNat = x.toNat / 512 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hMulLt : (x.toNat / 512 * magic1e9.toNat) / 2 ^ 64 < 2 ^ 64 := by
    rw [hMagic]
    have hx512 : x.toNat / 512 < 2 ^ 29 * 1953125 := by rw [hBase] at hx; omega
    have hC64 : 2 ^ 29 * 1953125 * 19342813113834067 < 2 ^ 64 * 2 ^ 64 := by decide
    calc (x.toNat / 512 * 19342813113834067) / 2 ^ 64
      _ ≤ (2 ^ 29 * 1953125 * 19342813113834067) / 2 ^ 64 :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt hx512))
      _ < 2 ^ 64 := Nat.div_lt_of_lt_mul hC64
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hShr9,
    Nat.mod_eq_of_lt hMulLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hBase] at *; omega)]
  rw [Nat.div_div_eq_div_mul, hMagic, hBase]
  let q := x.toNat / 1000000000
  let r := x.toNat % 1000000000
  have hDivMod : x.toNat = 1000000000 * q + r := (Nat.div_add_mod x.toNat 1000000000).symm
  have hRemLt : r < 1000000000 := Nat.mod_lt _ (by decide)
  have hQLt : q < 2 ^ 29 := by rw [hBase] at hx; omega
  have hX512 : x.toNat / 512 = q * 1953125 + r / 512 := by omega
  have hR512 : r / 512 ≤ 1953124 := by omega
  rw [hX512]
  change (q * 1953125 + r / 512) * 19342813113834067 / (2 ^ 64 * 2 ^ 11) = q
  apply Nat.div_eq_of_lt_le
  · have hC : 2 ^ 64 * 2 ^ 11 ≤ 1953125 * 19342813113834067 := by decide
    calc q * (2 ^ 64 * 2 ^ 11)
      _ ≤ q * (1953125 * 19342813113834067) := Nat.mul_le_mul_left q hC
      _ = (q * 1953125) * 19342813113834067 := by rw [Nat.mul_assoc]
      _ ≤ (q * 1953125 + r / 512) * 19342813113834067 :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have hEq : 1953125 * 19342813113834067 = 2 ^ 64 * 2 ^ 11 + 399807 := by decide
    have hGap : 2 ^ 29 * 399807 + 1953124 * 19342813113834067 < 2 ^ 64 * 2 ^ 11 := by decide
    calc (q * 1953125 + r / 512) * 19342813113834067
      _ = q * (1953125 * 19342813113834067) + (r / 512) * 19342813113834067 := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ = q * (2 ^ 64 * 2 ^ 11) + (q * 399807 + (r / 512) * 19342813113834067) := by
          rw [hEq, Nat.mul_add, Nat.add_assoc]
      _ < q * (2 ^ 64 * 2 ^ 11) + (2 ^ 64 * 2 ^ 11) := by
          refine Nat.add_lt_add_left ?_ _
          exact Nat.lt_of_le_of_lt
            (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_lt hQLt))
              (Nat.mul_le_mul_right _ hR512)) hGap
      _ = (q + 1) * (2 ^ 64 * 2 ^ 11) := by rw [Nat.add_mul, Nat.one_mul]

/-- Exact 32-bit remainder from `msub w12, w10, w13, w11` (`x - (x / 10^9) * 10^9`). -/
private theorem bv32_msub_1e9 (x : BitVec 64) (hx : x.toNat < 2 ^ 29 * BASE) :
    x.truncate 32 - (BitVec.ofNat 64 (x.toNat / BASE)).truncate 32 * 1000000000#32 =
      BitVec.ofNat 32 (x.toNat % BASE) := by
  have hAdd : (BitVec.ofNat 64 (x.toNat / BASE)).truncate 32 * 1000000000#32 +
      BitVec.ofNat 32 (x.toNat % BASE) = x.truncate 32 := by
    apply BitVec.eq_of_toNat_eq
    have hQLt29 : x.toNat / BASE < 2 ^ 29 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hQLt32 : x.toNat / BASE < 2 ^ 32 := Nat.lt_trans hQLt29 (by decide)
    have hQLt64 : x.toNat / BASE < 2 ^ 64 := Nat.lt_trans hQLt32 (by decide)
    have hRLt : x.toNat % BASE < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt x.toNat base_pos) (by decide)
    have hB : (1000000000#32 : BitVec 32).toNat = BASE := by decide
    rw [BitVec.toNat_add, BitVec.toNat_mul, hB]
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hQLt64, Nat.mod_eq_of_lt hQLt32, Nat.mod_eq_of_lt hRLt]
    rw [Nat.mod_add_mod, Nat.mul_comm (x.toNat / BASE) BASE, Nat.div_add_mod]
  rw [← hAdd, BitVec.add_comm, BitVec.add_sub_cancel]

/-- Exactness of LLVM's magic division by `9`: `(n * 0x38e38e39) >>> 33 = n / 9` for `n < 2^32`. -/
private theorem umull_magic9_div (n : Nat) (hn : n < 2 ^ 32) :
    (((BitVec.ofNat 32 n).zeroExtend 64 * (954437177#32).zeroExtend 64) >>> 33).truncate 32 + 1#32 =
      BitVec.ofNat 32 (n / 9 + 1) := by
  apply BitVec.eq_of_toNat_eq
  have hZ1 : ((BitVec.ofNat 32 n).zeroExtend 64).toNat = n := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]
  have hZ2 : ((954437177#32).zeroExtend 64).toNat = 954437177 := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by decide)]
  have hMulLt : n * 954437177 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hn (by decide)) (by decide)
  have hMul : ((BitVec.ofNat 32 n).zeroExtend 64 * (954437177#32).zeroExtend 64).toNat =
      n * 954437177 := by
    rw [BitVec.toNat_mul, hZ1, hZ2, Nat.mod_eq_of_lt hMulLt]
  have hDiv : (n * 954437177) / 2 ^ 33 = n / 9 := by
    let q := n / 9
    let r := n % 9
    have hEq : n = 9 * q + r := (Nat.div_add_mod n 9).symm
    have hr : r ≤ 8 := by omega
    have hq : q < 477218589 := by omega
    have hLhs : n * 954437177 = (9 * q + r) * 954437177 := congrArg (· * 954437177) hEq
    rw [hLhs]
    change ((9 * q + r) * 954437177) / 2 ^ 33 = q
    apply Nat.div_eq_of_lt_le
    · have hC : 2 ^ 33 ≤ 9 * 954437177 := by decide
      calc q * 2 ^ 33 ≤ q * (9 * 954437177) := Nat.mul_le_mul_left q hC
        _ = (9 * q) * 954437177 := by rw [← Nat.mul_assoc, Nat.mul_comm q 9]
        _ ≤ (9 * q + r) * 954437177 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · have hC : 9 * 954437177 = 2 ^ 33 + 1 := by decide
      have hGap : 477218589 + 8 * 954437177 < 2 ^ 33 := by decide
      calc (9 * q + r) * 954437177
        _ = q * (9 * 954437177) + r * 954437177 := by
            rw [Nat.add_mul, Nat.mul_comm 9 q, Nat.mul_assoc]
        _ = q * 2 ^ 33 + (q + r * 954437177) := by rw [hC, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        _ < q * 2 ^ 33 + 2 ^ 33 :=
            Nat.add_lt_add_left (Nat.lt_of_le_of_lt
              (Nat.add_le_add (Nat.le_of_lt hq) (Nat.mul_le_mul_right _ hr)) hGap) _
        _ = (q + 1) * 2 ^ 33 := by rw [Nat.add_mul, Nat.one_mul]
  have hQlt : n / 9 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  have h1lt : (1#32 : BitVec 32).toNat = 1 := rfl
  have hQ1lt : n / 9 + 1 < 2 ^ 32 := by
    have : n / 9 < 477218589 := by omega
    omega
  rw [BitVec.toNat_add, h1lt, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hMul, hDiv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hQlt, Nat.mod_eq_of_lt hQ1lt]

private theorem bv32_shr_mask_eq (sh : Nat) (h1 : 1 ≤ sh) (h9 : sh ≤ 9) :
    ~~~(4294967295#32 <<< ((BitVec.ofNat 32 sh).toNat % 32)) = BitVec.ofNat 32 (2 ^ sh - 1) := by
  have h : sh = 1 ∨ sh = 2 ∨ sh = 3 ∨ sh = 4 ∨ sh = 5 ∨ sh = 6 ∨ sh = 7 ∨ sh = 8 ∨ sh = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bv32_base_shr_eq (sh : Nat) (h1 : 1 ≤ sh) (h9 : sh ≤ 9) :
    (1000000000#32 : BitVec 32) >>> ((BitVec.ofNat 32 sh).toNat % 32) = BitVec.ofNat 32 (BASE / 2 ^ sh) := by
  have h : sh = 1 ∨ sh = 2 ∨ sh = 3 ∨ sh = 4 ∨ sh = 5 ∨ sh = 6 ∨ sh = 7 ∨ sh = 8 ∨ sh = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `b199` computes `x24 = zext (((rPtr - aPtr) >>> 2).truncate 32 <<< 3) + ((rPtr - aPtr) >>> 2)`
    whose low 32 bits equal `BitVec.ofInt 32 (9 * (rIdx - aIdx))` for both `rIdx ≥ aIdx` and `rIdx < aIdx`. -/
private theorem bv64_e0_init_trunc32 (base : BitVec 64) {rIdx aIdx : Nat}
    (hr : rIdx ≤ 1844) (ha : aIdx ≤ 1844) :
    let diff := (base + BitVec.ofNat 64 (4 * rIdx)) - (base + BitVec.ofNat 64 (4 * aIdx))
    let q := diff >>> 2
    ((q.truncate 32 <<< 3).zeroExtend 64 + q).truncate 32 =
      BitVec.ofInt 32 (9 * (Int.ofNat rIdx - Int.ofNat aIdx)) := by
  dsimp only
  have hDiff : (base + BitVec.ofNat 64 (4 * rIdx)) - (base + BitVec.ofNat 64 (4 * aIdx)) =
      BitVec.ofNat 64 (4 * rIdx) - BitVec.ofNat 64 (4 * aIdx) := by bv_omega
  rw [hDiff]
  by_cases hle : aIdx ≤ rIdx
  · have hSub : BitVec.ofNat 64 (4 * rIdx) - BitVec.ofNat 64 (4 * aIdx) =
        BitVec.ofNat 64 (4 * (rIdx - aIdx)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * rIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * aIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * (rIdx - aIdx) < 2 ^ 64)]
      omega
    rw [hSub]
    have hQ : BitVec.ofNat 64 (4 * (rIdx - aIdx)) >>> 2 = BitVec.ofNat 64 (rIdx - aIdx) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 * (rIdx - aIdx) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rIdx - aIdx < 2 ^ 64)]
      omega
    rw [hQ]
    have hInt : (9 * (Int.ofNat rIdx - Int.ofNat aIdx) : Int) = ((9 * (rIdx - aIdx) : Nat) : Int) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hInt, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    let m := rIdx - aIdx
    have hm1 : m < 2 ^ 64 := by omega
    have hm2 : m < 2 ^ 32 := by omega
    have hm3 : m * 8 < 2 ^ 32 := by omega
    have hm4 : m * 8 < 2 ^ 64 := by omega
    have hm5 : m * 8 + m < 2 ^ 64 := by omega
    have hm6 : m * 8 + m < 2 ^ 32 := by omega
    have hm7 : 9 * m < 2 ^ 32 := by omega
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_shiftLeft, BitVec.toNat_add,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change ((((m % 2 ^ 64 % 2 ^ 32) <<< 3) % 2 ^ 32) % 2 ^ 64 + m % 2 ^ 64) % 2 ^ 64 % 2 ^ 32 =
      (9 * m) % 2 ^ 32
    rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.shiftLeft_eq,
      show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt hm3, Nat.mod_eq_of_lt hm4,
      Nat.mod_eq_of_lt hm5, Nat.mod_eq_of_lt hm6, Nat.mod_eq_of_lt hm7]
    omega
  · have hlt : rIdx < aIdx := by omega
    let d := aIdx - rIdx
    have hd1 : 1 ≤ d := by omega
    have hdMax : d ≤ 1844 := by omega
    have hSub : BitVec.ofNat 64 (4 * rIdx) - BitVec.ofNat 64 (4 * aIdx) =
        BitVec.ofNat 64 (2 ^ 64 - 4 * d) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 4 * rIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * aIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 4 * d < 2 ^ 64)]
      omega
    rw [hSub]
    have hQ : BitVec.ofNat 64 (2 ^ 64 - 4 * d) >>> 2 = BitVec.ofNat 64 (2 ^ 62 - d) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 4 * d < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 ^ 62 - d < 2 ^ 64)]
      omega
    rw [hQ]
    have hInt : (9 * (Int.ofNat rIdx - Int.ofNat aIdx) : Int) = -((9 * d : Nat) : Int) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hInt, BitVec.ofInt_neg, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have hMod : (2 ^ 62 - d) % 2 ^ 32 = 2 ^ 32 - d := by omega
    have hShl : ((BitVec.ofNat 64 (2 ^ 62 - d)).truncate 32 <<< 3).toNat = 2 ^ 32 - 8 * d := by
      simp only [BitVec.truncate, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ 62 - d < 2 ^ 64), hMod, Nat.shiftLeft_eq]
      omega
    have hNeg : (-BitVec.ofNat 32 (9 * d)).toNat = 2 ^ 32 - 9 * d := by
      have h1 : 9 * d < 2 ^ 32 := by omega
      have h2 : 2 ^ 32 - 9 * d < 2 ^ 32 := by omega
      rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    have hA : 2 ^ 62 - d < 2 ^ 64 := by omega
    have hB : 2 ^ 32 - 8 * d < 2 ^ 64 := by omega
    have hC : 2 ^ 32 - 8 * d + (2 ^ 62 - d) < 2 ^ 64 := by omega
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [hShl, hNeg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB,
      Nat.mod_eq_of_lt hC]
    omega

private theorem bv32_signed_sub_lt (a b : BitVec 32) :
    (((a - b).slt 0#32) != evalOvfPred .subS .w32 a b) = decide (a.toInt < b.toInt) :=
  Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using cmp_lt_signed_iff .w32 a b)

private theorem bv32_signed_sub_gt (a b : BitVec 32) :
    ((!((a - b) == 0#32)) &&
      !(((a - b).slt 0#32) != evalOvfPred .subS .w32 a b)) = decide (b.toInt < a.toInt) :=
  Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using cmp_gt_signed_iff .w32 a b)

private theorem bv64_signed_sub_lt (a b : BitVec 64) :
    (((a - b).slt 0#64) != evalOvfPred .subS .w64 a b) = decide (a.toInt < b.toInt) :=
  Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using cmp_lt_signed_iff .w64 a b)

private theorem bv64_e2_bit31_eq_zero (x : BitVec 64) :
    ((x &&& 2147483648#64) == 0#64) = decide (0 ≤ (x.truncate 32).toInt) := by
  have hBit : ((x &&& 2147483648#64) == 0#64) = !(x.truncate 32).msb := by
    have hMask : (2147483648#64 : BitVec 64) = BitVec.twoPow 64 31 := rfl
    rw [hMask]
    have hMsb : (x.truncate 32).msb = x.getLsbD 31 := by
      simp [BitVec.msb_eq_getLsbD_last, BitVec.truncate]
    rw [hMsb]
    cases h : x.getLsbD 31
    · have hz : x &&& BitVec.twoPow 64 31 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_twoPow]
        by_cases hEq : 31 = i
        · subst hEq; simp only [decide_true, Bool.and_true]; simpa [BitVec.getLsbD_eq_getElem] using h
        · simp [hEq]
      simp [hz]
    · have hne : x &&& BitVec.twoPow 64 31 ≠ 0#64 := fun h0 => by
        have h31 := congrArg (fun v => v.getLsbD 31) h0
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_twoPow, h] at h31
        simp at h31
      simp [hne]
  rw [hBit, BitVec.msb_eq_toInt]
  by_cases h : (x.truncate 32).toInt < 0
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

private theorem list_take_succ_append_drop {α : Type _} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
  rw [List.take_succ_eq_append_getElem hk]

private def shlInnerWithCarry (sh : Nat) (cIn : BitVec 32) :
    List (BitVec 32) → BitVec 32 × List (BitVec 32)
  | [] => (cIn, [])
  | l :: ls =>
    let (carry, ls') := shlInnerWithCarry sh cIn ls
    let x : Nat := l.toNat * 2 ^ sh + carry.toNat
    (BitVec.ofNat 32 (x / BASE), BitVec.ofNat 32 (x % BASE) :: ls')

private theorem shlInnerWithCarry_zero (sh : Nat) (ls : List (BitVec 32)) :
    shlInnerWithCarry sh 0#32 ls = shlInner sh ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [shlInnerWithCarry, shlInner, ih]

private theorem shlInnerWithCarry_length (sh : Nat) (cIn : BitVec 32) (ls : List (BitVec 32)) :
    (shlInnerWithCarry sh cIn ls).2.length = ls.length := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [shlInnerWithCarry, ih]

private theorem shlInnerWithCarry_snoc (sh : Nat) (cIn : BitVec 32)
    (xs : List (BitVec 32)) (l : BitVec 32) :
    let x : Nat := l.toNat * 2 ^ sh + cIn.toNat
    let q : BitVec 32 := BitVec.ofNat 32 (x / BASE)
    let r : BitVec 32 := BitVec.ofNat 32 (x % BASE)
    let (cOut, xs') := shlInnerWithCarry sh q xs
    shlInnerWithCarry sh cIn (xs ++ [l]) = (cOut, xs' ++ [r]) := by
  induction xs with
  | nil => simp [shlInnerWithCarry]
  | cons a tl ih =>
    dsimp only at ih ⊢
    simp only [List.cons_append, shlInnerWithCarry, ih]

private theorem stripTrailingZeroLimbs_nil : stripTrailingZeroLimbs [] = [] := rfl

private theorem stripTrailingZeroLimbs_snoc_zero (xs : List (BitVec 32)) :
    stripTrailingZeroLimbs (xs ++ [0#32]) = stripTrailingZeroLimbs xs := by
  simp [stripTrailingZeroLimbs, stripTrailingZeroLimbs.go]

private theorem stripTrailingZeroLimbs_snoc_ne (xs : List (BitVec 32)) {w : BitVec 32}
    (hw : w ≠ 0#32) :
    stripTrailingZeroLimbs (xs ++ [w]) = xs ++ [w] := by
  have hBeq : (w == 0#32) = false := beq_eq_false_iff_ne.mpr hw
  simp [stripTrailingZeroLimbs, stripTrailingZeroLimbs.go, hBeq]

/-- Potential bonus for bounding `aIdx` growth in `shrLoop`: `3 * aIdx + (2 - shrHeadBonus ls)`
    increases by at most `1` per right-shift iteration (`sh ≤ 9`). -/
private def shrHeadBonus : List (BitVec 32) → Nat
  | [] => 0
  | l :: _ => if l.toNat < 512 then 0 else if l.toNat < 512 * 512 then 1 else 2

private theorem shrHeadBonus_le2 (ls : List (BitVec 32)) : shrHeadBonus ls ≤ 2 := by
  cases ls with
  | nil => decide
  | cons l _ =>
    dsimp only [shrHeadBonus]
    by_cases h1 : l.toNat < 512
    · simp [h1]
    · by_cases h2 : l.toNat < 512 * 512 <;> simp [h1, h2]

private theorem shrLoop_nil (isF : Bool) (rIdx dCap : Nat) :
    ∀ n aIdx, shrLoop isF rIdx dCap n aIdx [] = (aIdx, []) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro aIdx
    cases n with
    | zero => unfold shrLoop; rfl
    | succ n' =>
      unfold shrLoop
      simp only [shrInner, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        Nat.add_zero, List.take_nil, ite_self]
      exact ih (n' + 1 - min 9 (n' + 1)) (by omega) aIdx

/-! ## 3. Part 3: Decimal Exponent `e0` Calculation (`b198..b203` → `b204`) -/
-- paused
private def coreFpCalcELoopArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr zPtr fp : BitVec 64) (v8 : BitVec 128)
    (l0 : BitVec 32) (rPtr aPtr p0Reg : BitVec 64) (pow10 : BitVec 32)
    (cntRem eCurReg : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 zPtr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 (l0.zeroExtend 64), Val.int .w64 rPtr,
   Val.int .w64 aPtr, Val.int .w64 p0Reg, Val.int .w64 (pow10.zeroExtend 64),
   Val.int .w64 cntRem, Val.int .w64 eCurReg, Val.v128 fpV3Const]

private theorem core_fp_calc_e_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr zPtr fp rPtr aPtr p0Reg cntRem : BitVec 64}
    {v8 : BitVec 128} {F : SepProp} (l0 : BitVec 32) (hL0Lt : l0.toNat < BASE) :
    ∀ (rem k : Nat) (eCurReg : BitVec 64) (eCur : BitVec 32),
      eCurReg.truncate 32 = eCur →
      1 ≤ k → k + rem = 9 → 10 ^ k ≤ l0.toNat →
      (∀ e0Reg : BitVec 64,
        e0Reg.truncate 32 = eCur + BitVec.ofNat 32 (floorLog10Limb l0.toNat - (k - 1)) →
        F ⊢ CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundCheck
          (coreFpRoundCheckArgs w96 tLower cntVal fAddr sPtr zPtr fp v8 rPtr aPtr p0Reg cntRem e0Reg)) →
      F ⊢ CoreFpWpBlk onExit symAddr sc vc ab post 201
        (coreFpCalcELoopArgs w96 tLower cntVal fAddr sPtr zPtr fp v8 l0 rPtr aPtr p0Reg
          (BitVec.ofNat 32 (10 ^ k)) cntRem eCurReg) := by
  intro rem
  induction rem with
  | zero =>
    intro k _ _ _ _ hSum hGe _
    have hk : k = 9 := by omega
    subst hk; have hBase : BASE = 10 ^ 9 := by decide
    omega
  | succ rem' ih =>
    intro k eCurReg eCur hECur hk1 hSum hGe hCont
    have hkLe8 : k ≤ 8 := by omega
    have hPow10Lt : 10 ^ k ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) hkLe8
    have hPow10Next : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
    have hPow10NextLt : 10 ^ (k + 1) < 2 ^ 32 := by
      have : 10 ^ 8 * 10 < 2 ^ 32 := by decide
      omega
    have hMul5 : BitVec.ofNat 32 (10 ^ k) + (BitVec.ofNat 32 (10 ^ k) <<< 2) =
        BitVec.ofNat 32 (5 * 10 ^ k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : 10 ^ k < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 5 * 10 ^ k < 2 ^ 32)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hMul10 : BitVec.ofNat 32 (5 * 10 ^ k) <<< 1 = BitVec.ofNat 32 (10 ^ (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : 5 * 10 ^ k < 2 ^ 32),
        Nat.mod_eq_of_lt hPow10NextLt]
      rw [Nat.mod_eq_of_lt (by omega), hPow10Next]; omega
    have hUle : (BitVec.ofNat 32 (10 ^ (k + 1))).ule l0 = decide (10 ^ (k + 1) ≤ l0.toNat) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPow10NextLt]
    have hZextTrunc (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by bv_omega
    unfold CoreFpWpBlk coreFpCalcELoopArgs
    prog_enter; prog_pure_n 24
    simp only [hECur, hMul5, hMul10]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq
      (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      (cond := (BitVec.ofNat 32 (10 ^ (k + 1))).ule l0) (inst := inferInstance)
      (tVals := coreFpCalcELoopArgs w96 tLower cntVal fAddr sPtr zPtr fp v8 l0 rPtr aPtr p0Reg
        (BitVec.ofNat 32 (10 ^ (k + 1))) cntRem ((eCur + 1#32).zeroExtend 64))
      (fVals := coreFpRoundCheckArgs w96 tLower cntVal fAddr sPtr zPtr fp v8 rPtr aPtr p0Reg
        cntRem ((eCur + 1#32).zeroExtend 64))
      rfl rfl rfl rfl rfl ?_
    rw [hUle]
    by_cases hNext : 10 ^ (k + 1) ≤ l0.toNat
    · rw [decide_eq_true hNext]; simp only [↓reduceIte]
      have hLogGe : k + 1 ≤ floorLog10Limb l0.toNat := by
        have ⟨_, _, hHi⟩ := floorLog10Limb_bounds l0.toNat (by
          have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega); omega) hL0Lt
        by_cases hLt : k + 1 ≤ floorLog10Limb l0.toNat
        · exact hLt
        · have hLe : floorLog10Limb l0.toNat + 1 ≤ k + 1 := by omega
          have := Nat.pow_le_pow_right (n := 10) (by omega) hLe
          omega
      refine ih (k + 1) ((eCur + 1#32).zeroExtend 64) (eCur + 1#32) (hZextTrunc _)
        (by omega) (by omega) hNext (fun e0Reg hE0 => hCont e0Reg ?_)
      rw [hE0, BitVec.add_assoc, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        ← BitVec.ofNat_add]
      congr 2; omega
    · rw [decide_eq_false hNext]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hLogEq : floorLog10Limb l0.toNat = k :=
        floorLog10Limb_unique l0.toNat k hGe (by omega) hL0Lt
      prog_steps_block
      refine hCont ((eCur + 1#32).zeroExtend 64) ?_
      rw [hZextTrunc, hLogEq, show k - (k - 1) = 1 by omega]

private theorem sep_apply_u32_wand {P : BitVec 32 → SepProp} {Q : BitVec 32 → SepProp} {F : SepProp}
    (w : BitVec 32) :
    (P w ∗ (∀ₛ w', P w' -∗ Q w') ∗ F) ⊢ (Q w ∗ F) :=
  Entails.trans (by sep_perm : (P w ∗ (∀ₛ w', P w' -∗ Q w') ∗ F) ⊢ (((∀ₛ w', P w' -∗ Q w') ∗ P w) ∗ F))
    (sepConj_mono (Entails.trans (sepConj_mono (sepForall_elim _ w) (Entails.refl _)) (sepImp_mp _ _))
      (Entails.refl F))

private theorem core_fp_calc_e_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr fp p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {rIdx aIdx zIdx : Nat} {limbs : List (BitVec 32)} {e2 : BitVec 32} {F : SepProp}
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hLimbsLt : LimbsLtBase limbs)
    (hRLe : rIdx ≤ 1843) (hALe : aIdx ≤ 1843) (hZLe : zIdx ≤ 1843)
    (hZIdx : zIdx = aIdx + limbs.length)
    (hRound : ∀ e0Reg : BitVec 64,
      e0Reg.truncate 32 = BitVec.ofInt 32 (fmtFpCalcE aIdx rIdx limbs) →
      (BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx zIdx limbs e2 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundCheck
        (coreFpRoundCheckArgs w96 tLower cntVal fAddr sPtr
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) fp v8
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem e0Reg)) :
    (BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx zIdx limbs e2 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatE
      [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
       Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr,
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
       Val.int .w64 fp, Val.v128 v8,
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
       Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
       Val.int .w64 p0Reg, Val.int .w64 cntRem, Val.v128 fpV3Const] := by
  unfold CoreFpWpBlk bFloatE
  prog_steps_block
  rw [big_addr_ule hAb0NoWrap hALe hZLe]
  cases limbs with
  | nil =>
    have hEq : zIdx = aIdx := by simpa using hZIdx
    rw [decide_eq_true (by omega : zIdx ≤ aIdx)]; simp only [↓reduceIte]
    prog_steps_block
    exact hRound 0#64 rfl
  | cons l0 tl =>
    have hLt : aIdx < zIdx := by simp at hZIdx; omega
    rw [decide_eq_false (by omega : ¬ (zIdx ≤ aIdx))]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hFocus := bigBufOwnScaled_focus_head (ab 0 + 464#64) rIdx aIdx zIdx l0 tl e2
    refine Entails.trans (sepConj_mono hFocus (Entails.refl F)) ?_
    rw [sepConj_assoc]
    prog_enter; prog_pure_n 7; prog_load; prog_pure_n 13
    have hReassemble :
        (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full l0 ∗
         (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full l0 -∗
            BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx zIdx (l0 :: tl) e2) ∗ F) ⊢
        (BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx zIdx (l0 :: tl) e2 ∗ F) := by
      refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full l0 -∗
                BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx zIdx (l0 :: tl) e2) ∗
              ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full l0) ∗ F) ?_
      exact sepConj_mono (sepImp_mp _ _) (Entails.refl F)
    refine Entails.trans hReassemble ?_
    have hL0Lt : l0.toNat < BASE := hLimbsLt l0 (by simp)
    let diff := ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) -
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx))
    let eInit : BitVec 64 := ((diff >>> 2).truncate 32 <<< 3).zeroExtend 64 + (diff >>> 2)
    have hEInit : eInit.truncate 32 = BitVec.ofInt 32 (9 * (Int.ofNat rIdx - Int.ofNat aIdx)) :=
      bv64_e0_init_trunc32 (ab 0 + 464#64) (by omega) (by omega)
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq
      (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      (cond := l0.ult 10#32) (inst := inferInstance)
      (tVals := coreFpRoundCheckArgs w96 tLower cntVal fAddr sPtr
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) fp v8
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem eInit)
      (fVals := [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
        Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr,
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
        Val.int .w64 fp, Val.v128 v8, Val.int .w64 (l0.zeroExtend 64),
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
        Val.int .w64 p0Reg, Val.int .w64 cntRem, Val.int .w64 eInit, Val.v128 fpV3Const])
      rfl rfl rfl rfl rfl ?_
    have hLt10 : l0.ult 10#32 = decide (l0.toNat < 10) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [hLt10]
    by_cases hl : l0.toNat < 10
    · rw [decide_eq_true hl]; simp only [↓reduceIte]
      have hLog0 : floorLog10Limb l0.toNat = 0 := by simp [floorLog10Limb, hl]
      refine hRound eInit ?_
      rw [hEInit]; simp [fmtFpCalcE, hLog0]
    · rw [decide_eq_false hl]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      exact core_fp_calc_e_loop_ok (onExit := onExit) (symAddr := symAddr)
        (sc := sc) (vc := vc) (ab := ab) (post := post) (w96 := w96) (tLower := tLower)
        (cntVal := cntVal) (fAddr := fAddr) (sPtr := sPtr)
        (zPtr := (ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) (fp := fp)
        (rPtr := (ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        (aPtr := (ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx))
        (p0Reg := p0Reg) (cntRem := cntRem) (v8 := v8)
        (F := BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx zIdx (l0 :: tl) e2 ∗ F)
        l0 hL0Lt 8 1 eInit (BitVec.ofInt 32 (9 * (Int.ofNat rIdx - Int.ofNat aIdx)))
        hEInit (by omega) (by omega) (by omega) (fun e0Reg hE0 => by
          refine hRound e0Reg ?_
          rw [hE0]
          simp only [Nat.sub_self, Nat.sub_zero, fmtFpCalcE, Int.ofNat_eq_natCast,
            ← BitVec.ofInt_natCast, ← BitVec.ofInt_add])

/-! ## 4. Part 1: Base-`10^9` Left-Shift Loop (`b170..b179` → `b189`) -/

private def coreFpShlLoopArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (e2Reg rPtr aPtr p0Reg cntRem zPtr : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
   Val.int .w64 e2Reg, Val.int .w64 rPtr, Val.int .w64 aPtr, Val.int .w64 p0Reg,
   Val.int .w64 1000000000#64, Val.int .w64 29#64, Val.int .w64 magic1e9,
   Val.int .w64 cntRem, Val.int .w64 zPtr, Val.v128 fpV3Const]

private def coreFpShlInnerArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (sh : BitVec 32) (rPtr aPtr p0Reg curPtr : BitVec 64) (carry : BitVec 32)
    (cntRem zPtr : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
   Val.int .w64 (sh.zeroExtend 64), Val.int .w64 rPtr, Val.int .w64 aPtr, Val.int .w64 p0Reg,
   Val.int .w64 curPtr, Val.int .w64 (carry.zeroExtend 64),
   Val.int .w64 1000000000#64, Val.int .w64 29#64, Val.int .w64 magic1e9,
   Val.int .w64 cntRem, Val.int .w64 zPtr, Val.v128 fpV3Const]

private def coreFpShlStripArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (sh : BitVec 32) (rPtr aPtr p0Reg cntRem zPtr : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8,
   Val.int .w64 (sh.zeroExtend 64), Val.int .w64 rPtr, Val.int .w64 aPtr, Val.int .w64 p0Reg,
   Val.int .w64 1000000000#64, Val.int .w64 29#64, Val.int .w64 magic1e9,
   Val.int .w64 cntRem, Val.int .w64 zPtr, Val.v128 fpV3Const]

private def coreFpShlStepArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr zPtr fp : BitVec 64) (v8 : BitVec 128)
    (sh : BitVec 32) (rPtr aPtr p0Reg cntRem : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 zPtr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 (sh.zeroExtend 64), Val.int .w64 rPtr,
   Val.int .w64 aPtr, Val.int .w64 p0Reg,
   Val.int .w64 1000000000#64, Val.int .w64 29#64, Val.int .w64 magic1e9,
   Val.int .w64 cntRem, Val.v128 fpV3Const]

private def coreFpShrCheckArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr zPtr fp : BitVec 64) (v8 : BitVec 128)
    (e2Reg rPtr aPtr p0Reg cntRem : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 zPtr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 e2Reg, Val.int .w64 rPtr,
   Val.int .w64 aPtr, Val.int .w64 p0Reg, Val.int .w64 cntRem, Val.v128 fpV3Const]

private theorem list_exists_snoc {α : Type _} :
    ∀ {xs : List α}, xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: zs, _ => by
    obtain ⟨init, last, h⟩ := list_exists_snoc (xs := y :: zs) (by simp)
    exact ⟨x :: init, last, by simp [h]⟩

/-- Any `|==>` update on the LHS is absorbed by a `CoreFp` `.load` operation. -/
private theorem coreFp_wpOps_load_elim_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ wpOps (progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (printfCoreFpEnvCtx symAddr sc vc) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load w addrVar :: rest) env k) :
    (|==> P) ⊢ wpOps (progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (printfCoreFpEnvCtx symAddr sc vc) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load w addrVar :: rest) env k :=
  Entails.trans (bupd_mono h)
    (instElimBupdWpOpsLoad
      (progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      (printfCoreFpEnvCtx symAddr sc vc) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      w addrVar rest env k).elim_bupd

/-- `b176..b177` trailing-zero limb strip loop (`while (z > a && z[-1] == 0) z--`),
    matching `stripTrailingZeroLimbs`, preserving stripped `0#32` slots as trailing padding up to
    `zMemIdx`, and handing off to `b178`. -/
private theorem core_fp_shl_strip_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr fp p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {sh : BitVec 32} {rIdx aIdx zMemIdx : Nat} {F : SepProp}
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64) (hALe : aIdx ≤ 1843) (hZMemLe : zMemIdx ≤ 1843) :
    ∀ (n : Nat) (limbs : List (BitVec 32)) (zIdx : Nat),
      limbs.length = n → zIdx = aIdx + limbs.length → zIdx ≤ zMemIdx →
      ((BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx
          (stripTrailingZeroLimbs limbs ++
            List.replicate (zMemIdx - (aIdx + (stripTrailingZeroLimbs limbs).length)) 0#32) ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 178
          (coreFpShlStepArgs w96 tLower cntVal fAddr sPtr
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (stripTrailingZeroLimbs limbs).length)))
            fp v8 sh ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem)) →
      (BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx
          (limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 176
        (coreFpShlStripArgs w96 tLower cntVal fAddr sPtr fp v8 sh
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))) := by
  intro n
  induction n with
  | zero =>
    intro limbs zIdx hLen hZIdx hZLeMem hStep
    cases limbs with
    | nil =>
      have hZ : zIdx = aIdx := by simpa using hZIdx
      rw [hZ]
      unfold CoreFpWpBlk coreFpShlStripArgs
      prog_steps_block
      rw [big_addr_ule hAb0NoWrap hALe hALe, decide_eq_true (Nat.le_refl _)]
      simp only [↓reduceIte]
      rw [stripTrailingZeroLimbs_nil, List.length_nil, Nat.add_zero] at hStep
      exact hStep
    | cons _ _ => simp at hLen
  | succ n' ih =>
    intro limbs zIdx hLen hZIdx hZLeMem hStep
    have hNe : limbs ≠ [] := by intro h; subst h; simp at hLen
    obtain ⟨rest, last, rfl⟩ := list_exists_snoc hNe
    have hRestLen : rest.length = n' := by simp at hLen; omega
    have hZPos : 1 ≤ zIdx := by simp at hZIdx; omega
    have hZLe : zIdx ≤ 1843 := by omega
    unfold CoreFpWpBlk coreFpShlStripArgs
    prog_steps_block
    rw [big_addr_ule hAb0NoWrap hALe hZLe, decide_eq_false (by simp at hZIdx; omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4
    rw [big_addr_add_neg4 (ab 0 + 464#64) hZPos]
    let pad := List.replicate (zMemIdx - zIdx) 0#32
    have hFocus := bigBufOwn_focus_limb (ab 0 + 464#64) rIdx aIdx zMemIdx
      ((rest ++ [last]) ++ pad) rest.length (by simp)
    have hIdxEq : aIdx + rest.length = zIdx - 1 := by simp at hZIdx; omega
    have hElem : ((rest ++ [last]) ++ pad)[rest.length]'(by simp) = last := by
      rw [List.getElem_append_left (by simp)]; simp
    have hSetSame : ((rest ++ [last]) ++ pad).set rest.length last = (rest ++ [last]) ++ pad := by
      apply List.ext_getElem (by simp)
      intro i hi _
      by_cases hie : i = rest.length
      · subst hie; simp
      · simp
    rw [hIdxEq, hElem] at hFocus
    refine Entails.trans (sepConj_mono hFocus (Entails.refl F)) ?_
    rw [sepConj_assoc]
    prog_load; prog_pure_n 4
    have hReassemble :
        (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (zIdx - 1))) .full last ∗
         (∀ₛ w, ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (zIdx - 1))) .full w -∗
            BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx (((rest ++ [last]) ++ pad).set rest.length w)) ∗ F) ⊢
        (BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx ((rest ++ [last]) ++ pad) ∗ F) := by
      have h := sep_apply_u32_wand
        (P := fun w => ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (zIdx - 1))) .full w)
        (Q := fun w => BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx (((rest ++ [last]) ++ pad).set rest.length w))
        (F := F) last
      rwa [hSetSame] at h
    refine Entails.trans hReassemble ?_
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq
      (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      (cond := (last == 0#32)) (inst := inferInstance)
      (tVals := coreFpShlStripArgs w96 tLower cntVal fAddr sPtr fp v8 sh
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (zIdx - 1))))
      (fVals := coreFpShlStepArgs w96 tLower cntVal fAddr sPtr
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) fp v8 sh
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem)
      rfl rfl rfl rfl rfl ?_
    by_cases hZero : last = 0#32
    · subst hZero
      simp only [beq_self_eq_true, ↓reduceIte]
      have hMemEq : (rest ++ [0#32]) ++ pad = rest ++ List.replicate (zMemIdx - (zIdx - 1)) 0#32 := by
        dsimp only [pad]
        rw [List.append_assoc, List.cons_append, List.nil_append,
          show zMemIdx - (zIdx - 1) = (zMemIdx - zIdx) + 1 by omega, List.replicate_succ]
      rw [hMemEq]
      exact ih rest (zIdx - 1) hRestLen (by omega) (by omega)
        (by simpa [stripTrailingZeroLimbs_snoc_zero] using hStep)
    · have hBeq : (last == 0#32) = false := beq_eq_false_iff_ne.mpr hZero
      rw [hBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [stripTrailingZeroLimbs_snoc_ne rest hZero] at hStep
      dsimp only [pad]
      rw [hZIdx]
      exact hStep

/-- `b173` inner right-to-left shift-and-carry loop, stepping through `pref` (`k + 1` limbs)
    from right to left and exiting to `b174` with `shlInnerWithCarry sh carryIn pref`. -/
private theorem core_fp_shl_inner_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr fp p0Reg cntRem zPtr : BitVec 64} {v8 : BitVec 128}
    {shNat rIdx aIdx zMemIdx : Nat} {F : SepProp}
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hShLe : shNat ≤ 29) (hALe : aIdx ≤ 1843) (hZLe : zMemIdx ≤ 1843) :
    ∀ (k : Nat) (pref suff : List (BitVec 32)) (carryIn : BitVec 32),
      pref.length = k + 1 →
      zMemIdx = aIdx + (pref ++ suff).length →
      LimbsLtBase pref → carryIn.toNat < 2 ^ shNat →
      (let (cOut, pref') := shlInnerWithCarry shNat carryIn pref
       ∀ lastX11 : BitVec 64,
         lastX11.toNat < 2 ^ shNat * BASE → lastX11.toNat / BASE = cOut.toNat →
         (BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx (pref' ++ suff) ∗ F) ⊢
         CoreFpWpBlk onExit symAddr sc vc ab post 174
           [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
            Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
            Val.v128 v8, Val.int .w64 ((BitVec.ofNat 32 shNat).zeroExtend 64),
            Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
            Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
            Val.int .w64 p0Reg, Val.int .w64 (cOut.zeroExtend 64),
            Val.int .w64 1000000000#64, Val.int .w64 29#64, Val.int .w64 magic1e9,
            Val.int .w64 lastX11, Val.int .w64 cntRem,
            Val.int .w64 zPtr,
            Val.v128 fpV3Const]) →
      (BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx (pref ++ suff) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 173
        (coreFpShlInnerArgs w96 tLower cntVal fAddr sPtr fp v8 (BitVec.ofNat 32 shNat)
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + k))) carryIn cntRem
          zPtr) := by
  intro k
  induction k with
  | zero =>
    intro pref suff carryIn hLen hZIdx hPrefLt hCarryLt hPost
    cases pref with
    | nil => simp at hLen
    | cons l tl =>
      have hTl : tl = [] := by cases tl with | nil => rfl | cons _ _ => simp at hLen
      subst hTl
      have hLLt : l.toNat < BASE := hPrefLt l (by simp)
      have hShToNat : ((BitVec.ofNat 32 shNat).zeroExtend 64).toNat = shNat := by
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hShMod64 : ((BitVec.ofNat 32 shNat).zeroExtend 64).toNat % 64 = shNat := by
        rw [hShToNat, Nat.mod_eq_of_lt (by omega)]
      have hPow2Le : 2 ^ shNat ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) hShLe
      have hXBound : l.toNat * 2 ^ shNat + carryIn.toNat < 2 ^ shNat * BASE := by
        have h1 : (l.toNat + 1) * 2 ^ shNat ≤ BASE * 2 ^ shNat := Nat.mul_le_mul_right _ hLLt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm BASE] at h1; omega
      have hXBound29 : l.toNat * 2 ^ shNat + carryIn.toNat < 2 ^ 29 * BASE :=
        Nat.lt_of_lt_of_le hXBound (Nat.mul_le_mul_right BASE hPow2Le)
      have hXBound64 : l.toNat * 2 ^ shNat + carryIn.toNat < 2 ^ 64 :=
        Nat.lt_trans hXBound29 (by decide)
      let xVal : BitVec 64 := (l.zeroExtend 64 <<< (((BitVec.ofNat 32 shNat).zeroExtend 64).toNat % 64)) +
        carryIn.zeroExtend 64
      have hXToNat : xVal.toNat = l.toNat * 2 ^ shNat + carryIn.toNat := by
        dsimp only [xVal]
        have hL64 : (l.zeroExtend 64).toNat = l.toNat := by
          rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans l.isLt (by decide))]
        have hC64 : (carryIn.zeroExtend 64).toNat = carryIn.toNat := by
          rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans carryIn.isLt (by decide))]
        have hMul64 : l.toNat * 2 ^ shNat < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hL64, hShMod64, Nat.shiftLeft_eq, hC64,
          Nat.mod_eq_of_lt hMul64, Nat.mod_eq_of_lt hXBound64]
      have hQDiv := umulh_magic1e9_div xVal (by rw [hXToNat]; exact hXBound29)
      have hRRem := bv32_msub_1e9 xVal (by rw [hXToNat]; exact hXBound29)
      have hQLtSh : xVal.toNat / BASE < 2 ^ shNat :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hXToNat]; exact hXBound)
      have hQ32Zext : (BitVec.ofNat 32 (xVal.toNat / BASE)).zeroExtend 64 =
          BitVec.ofNat 64 (xVal.toNat / BASE) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hFocus := bigBufOwn_focus_limb (ab 0 + 464#64) rIdx aIdx zMemIdx ([l] ++ suff) 0 (by simp)
      simp only [Nat.add_zero, List.cons_append, List.nil_append, List.getElem_cons_zero] at hFocus
      refine Entails.trans (sepConj_mono hFocus (Entails.refl F)) ?_
      rw [sepConj_assoc]
      unfold CoreFpWpBlk coreFpShlInnerArgs
      simp only [Nat.add_zero]
      prog_enter; prog_load; prog_pure_n 17
      rw [hQDiv, hRRem]
      prog_store; prog_pure
      let rLimb := BitVec.ofNat 32 (xVal.toNat % BASE)
      have hReassemble := sep_apply_u32_wand
        (P := fun w => ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full w)
        (Q := fun w => BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx ((l :: suff).set 0 w))
        (F := F) rLimb
      refine Entails.trans hReassemble ?_
      have hExitCond : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)).ule
          (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) + 18446744073709551612#64) = false := by
        rw [big_addr_add_neg4_ule hAb0NoWrap hALe hALe]; exact decide_eq_false (by omega)
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq
        (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        (cond := ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)).ule
          (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) + 18446744073709551612#64))
        (inst := inferInstance)
        (tVals := coreFpShlInnerArgs w96 tLower cntVal fAddr sPtr fp v8 (BitVec.ofNat 32 shNat)
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg
          (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) + 18446744073709551612#64)
          (BitVec.ofNat 32 (xVal.toNat / BASE)) cntRem
          zPtr)
        (fVals := [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
          Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
          Val.v128 v8, Val.int .w64 ((BitVec.ofNat 32 shNat).zeroExtend 64),
          Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
          Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
          Val.int .w64 p0Reg, Val.int .w64 ((BitVec.ofNat 32 (xVal.toNat / BASE)).zeroExtend 64),
          Val.int .w64 1000000000#64, Val.int .w64 29#64, Val.int .w64 magic1e9,
          Val.int .w64 xVal, Val.int .w64 cntRem,
          Val.int .w64 zPtr,
          Val.v128 fpV3Const])
        rfl (by rw [← hQ32Zext]; rfl) (by rw [← hQ32Zext]; rfl) rfl rfl ?_
      rw [hExitCond]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hPost' := hPost xVal (by rw [hXToNat]; exact hXBound)
        (by simp only [BitVec.toNat_ofNat, ← hXToNat]; rw [Nat.mod_eq_of_lt (by omega)])
      simp only [List.set_cons_zero, rLimb, hXToNat]
      rw [List.cons_append, List.nil_append] at hPost'
      exact hPost'
  | succ k' ih =>
    intro pref suff carryIn hLen hZIdx hPrefLt hCarryLt hPost
    have hNe : pref ≠ [] := by intro h; subst h; simp at hLen
    obtain ⟨init, l, rfl⟩ := list_exists_snoc hNe
    have hInitLen : init.length = k' + 1 := by simp at hLen; omega
    have hLLt : l.toNat < BASE := hPrefLt l (by simp)
    have hInitLt : LimbsLtBase init := fun x hx => hPrefLt x (by simp [hx])
    have hShToNat : ((BitVec.ofNat 32 shNat).zeroExtend 64).toNat = shNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hShMod64 : ((BitVec.ofNat 32 shNat).zeroExtend 64).toNat % 64 = shNat := by
      rw [hShToNat, Nat.mod_eq_of_lt (by omega)]
    have hPow2Le : 2 ^ shNat ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) hShLe
    have hXBound : l.toNat * 2 ^ shNat + carryIn.toNat < 2 ^ shNat * BASE := by
      have h1 : (l.toNat + 1) * 2 ^ shNat ≤ BASE * 2 ^ shNat := Nat.mul_le_mul_right _ hLLt
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm BASE] at h1; omega
    have hXBound29 : l.toNat * 2 ^ shNat + carryIn.toNat < 2 ^ 29 * BASE :=
      Nat.lt_of_lt_of_le hXBound (Nat.mul_le_mul_right BASE hPow2Le)
    have hXBound64 : l.toNat * 2 ^ shNat + carryIn.toNat < 2 ^ 64 :=
      Nat.lt_trans hXBound29 (by decide)
    let xVal : BitVec 64 := (l.zeroExtend 64 <<< (((BitVec.ofNat 32 shNat).zeroExtend 64).toNat % 64)) +
      carryIn.zeroExtend 64
    have hXToNat : xVal.toNat = l.toNat * 2 ^ shNat + carryIn.toNat := by
      dsimp only [xVal]
      have hL64 : (l.zeroExtend 64).toNat = l.toNat := by
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans l.isLt (by decide))]
      have hC64 : (carryIn.zeroExtend 64).toNat = carryIn.toNat := by
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans carryIn.isLt (by decide))]
      have hMul64 : l.toNat * 2 ^ shNat < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hL64, hShMod64, Nat.shiftLeft_eq, hC64,
        Nat.mod_eq_of_lt hMul64, Nat.mod_eq_of_lt hXBound64]
    have hQDiv := umulh_magic1e9_div xVal (by rw [hXToNat]; exact hXBound29)
    have hRRem := bv32_msub_1e9 xVal (by rw [hXToNat]; exact hXBound29)
    have hQLtSh : xVal.toNat / BASE < 2 ^ shNat :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hXToNat]; exact hXBound)
    let q32 : BitVec 32 := BitVec.ofNat 32 (xVal.toNat / BASE)
    let r32 : BitVec 32 := BitVec.ofNat 32 (xVal.toNat % BASE)
    have hQ32ToNat : q32.toNat = xVal.toNat / BASE := by
      dsimp only [q32]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hQ32Zext : q32.zeroExtend 64 = BitVec.ofNat 64 (xVal.toNat / BASE) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hQ32ToNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hFocus := bigBufOwn_focus_limb (ab 0 + 464#64) rIdx aIdx zMemIdx ((init ++ [l]) ++ suff)
      (k' + 1) (by simp [hInitLen])
    have hElem : ((init ++ [l]) ++ suff)[k' + 1]'(by simp [hInitLen]) = l := by
      rw [List.getElem_append_left (by simp [hInitLen]), List.getElem_append_right (by omega)]
      simp [hInitLen]
    have hSetEq : ((init ++ [l]) ++ suff).set (k' + 1) r32 = init ++ (r32 :: suff) := by
      simp [hInitLen]
    rw [hElem] at hFocus
    refine Entails.trans (sepConj_mono hFocus (Entails.refl F)) ?_
    rw [sepConj_assoc]
    unfold CoreFpWpBlk coreFpShlInnerArgs
    prog_enter; prog_load; prog_pure_n 17
    rw [hQDiv, hRRem]
    prog_store; prog_pure
    have hReassemble := sep_apply_u32_wand
      (P := fun w => ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (k' + 1)))) .full w)
      (Q := fun w => BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx (((init ++ [l]) ++ suff).set (k' + 1) w))
      (F := F) r32
    rw [hSetEq] at hReassemble
    refine Entails.trans hReassemble ?_
    have hCurLe : aIdx + (k' + 1) ≤ 1843 := by simp [hInitLen] at hZIdx; omega
    have hContCond : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)).ule
        (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (k' + 1)))) + 18446744073709551612#64) = true := by
      rw [big_addr_add_neg4_ule hAb0NoWrap hCurLe hALe]; exact decide_eq_true (by omega)
    have hPrevAddr : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (k' + 1)))) + 18446744073709551612#64 =
        (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + k')) := by
      rw [big_addr_add_neg4 (ab 0 + 464#64) (by omega), show aIdx + (k' + 1) - 1 = aIdx + k' by omega]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq
      (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      (cond := ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)).ule
        (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (k' + 1)))) + 18446744073709551612#64))
      (inst := inferInstance)
      (tVals := coreFpShlInnerArgs w96 tLower cntVal fAddr sPtr fp v8 (BitVec.ofNat 32 shNat)
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + k'))) q32 cntRem
        zPtr)
      (fVals := [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
        Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp,
        Val.v128 v8, Val.int .w64 ((BitVec.ofNat 32 shNat).zeroExtend 64),
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
        Val.int .w64 p0Reg, Val.int .w64 (q32.zeroExtend 64),
        Val.int .w64 1000000000#64, Val.int .w64 29#64, Val.int .w64 magic1e9,
        Val.int .w64 xVal, Val.int .w64 cntRem,
        Val.int .w64 zPtr,
        Val.v128 fpV3Const])
      rfl (by simp [coreFpShlInnerArgs, envGetList, hPrevAddr, hQ32Zext])
      (by simp [envGetList, hQ32Zext, xVal]) rfl rfl ?_
    rw [hContCond]; simp only [↓reduceIte]
    have hSnoc := shlInnerWithCarry_snoc shNat carryIn init l
    dsimp only at hSnoc
    refine ih init (r32 :: suff) q32 hInitLen (by simp [hInitLen] at hZIdx ⊢; omega)
      hInitLt (by rw [hQ32ToNat]; exact hQLtSh) ?_
    intro lastX11 hLastLt hLastDiv
    have hSnocEq : shlInnerWithCarry shNat carryIn (init ++ [l]) =
        ((shlInnerWithCarry shNat q32 init).1, (shlInnerWithCarry shNat q32 init).2 ++ [r32]) := by
      simpa [q32, r32, hXToNat] using hSnoc
    have hPost' := hPost lastX11 hLastLt (by rw [hSnocEq]; exact hLastDiv)
    simpa [hSnocEq, List.append_assoc] using hPost'

/-- `b171..b179` outer left-shift loop (`while (e2 > 0)`), matching `Base10e9.shlLoop` and exiting
    to `bFloatShrCheck` (`b189`) with `e2 = 0#32` in both `x19` and `ab 1 + 4#64`. -/
private theorem core_fp_shl_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {rIdx zMemIdx : Nat} {F : SepProp}
    (hAb : printfCoreAbPred ab) (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hZMemLe : zMemIdx ≤ 1843) :
    ∀ (e2Nat aIdx zIdx : Nat) (e2Reg : BitVec 64) (e2 : BitVec 32) (limbs : List (BitVec 32)),
      e2Reg.truncate 32 = e2 →
      0 < e2.toInt → e2.toInt.toNat = e2Nat →
      LimbsLtBase limbs →
      aIdx ≤ rIdx → (e2Nat + 28) / 29 ≤ aIdx → zIdx = aIdx + limbs.length → zIdx ≤ zMemIdx →
      (let (aFin, lsFin) := shlLoop e2Nat aIdx limbs
       (BigBufOwn (ab 0 + 464#64) rIdx aFin zMemIdx
          (lsFin ++ List.replicate (zMemIdx - (aFin + lsFin.length)) 0#32) ∗
        ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post bFloatShrCheck
         (coreFpShrCheckArgs w96 tLower cntVal fAddr sPtr
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aFin + lsFin.length)))
           (ab 0 + 7856#64) v8 0#64
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aFin)) p0Reg cntRem)) →
      (BigBufOwn (ab 0 + 464#64) rIdx aIdx zMemIdx
          (limbs ++ List.replicate (zMemIdx - zIdx) 0#32) ∗
       ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 171
        (coreFpShlLoopArgs w96 tLower cntVal fAddr sPtr (ab 0 + 7856#64) v8 e2Reg
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))) := by
  intro e2Nat
  induction e2Nat using Nat.strongRecOn with
  | ind e2Nat ih =>
    intro aIdx zIdx e2Reg e2 limbs hE2Reg hE2Pos hE2Nat hLimbsLt hALeR hEnoughA hZIdx hZLeMem hExit
    have hZLe : zIdx ≤ 1843 := by omega
    cases e2Nat with
    | zero => omega
    | succ e2' =>
      let e2Val := e2' + 1
      let shNat := min 29 e2Val
      have hShPos : 1 ≤ shNat := by omega
      have hShLe : shNat ≤ 29 := Nat.min_le_left 29 e2Val
      have hE2ToNat : e2.toNat = e2Val := by
        have := e2.toInt_lt; have := e2.le_toInt
        rw [BitVec.toInt_eq_toNat_cond] at hE2Pos hE2Nat
        split at hE2Pos <;> omega
      have hE2Lt31 : e2Val < 2 ^ 31 := by
        have := e2.toInt_lt; omega
      have hShEq : (if e2.ult 29#32 = true then e2 else 29#32) = BitVec.ofNat 32 shNat := by
        apply BitVec.eq_of_toNat_eq
        by_cases hLt : e2Val < 29
        · have hUlt : e2.ult 29#32 = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, hE2ToNat]; exact decide_eq_true hLt
          rw [hUlt]; simp only [↓reduceIte, hE2ToNat, BitVec.toNat_ofNat]
          rw [show shNat = e2Val by omega, Nat.mod_eq_of_lt (by omega)]
        · have hUlt : e2.ult 29#32 = false := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, hE2ToNat]; exact decide_eq_false hLt
          rw [hUlt]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
          rw [show shNat = 29 by omega]
      have hALe : aIdx ≤ 1843 := by omega
      have hE2Sub : e2 - BitVec.ofNat 32 shNat = BitVec.ofNat 32 (e2Val - shNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, hE2ToNat]; omega),
          hE2ToNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      -- Continuation from `b176` (after inner loop + optional carry prepend) through `b178` → `b171`/`b179`.
      have hFromStrip :
          ∀ (aIdx1 : Nat) (ls2 : List (BitVec 32)),
            aIdx1 ≤ rIdx → (e2Val - shNat + 28) / 29 ≤ aIdx1 →
            aIdx1 + ls2.length ≤ zIdx → LimbsLtBase ls2 →
            shlLoop e2Val aIdx limbs = shlLoop (e2Val - shNat) aIdx1 (stripTrailingZeroLimbs ls2) →
            (BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zMemIdx
                (ls2 ++ List.replicate (zMemIdx - (aIdx1 + ls2.length)) 0#32) ∗
             ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
            CoreFpWpBlk onExit symAddr sc vc ab post 176
              (coreFpShlStripArgs w96 tLower cntVal fAddr sPtr (ab 0 + 7856#64) v8
                (BitVec.ofNat 32 shNat)
                ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
                ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx1)) p0Reg cntRem
                ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx1 + ls2.length)))) := by
        intro aIdx1 ls2 hA1LeR hA1Enough hZ1Le hLs2Lt hLoopStep
        refine core_fp_shl_strip_ok hAb0NoWrap (by omega) hZMemLe ls2.length ls2
          (aIdx1 + ls2.length) rfl rfl (by omega) ?_
        let ls3 := stripTrailingZeroLimbs ls2
        have hLs3LenLe : ls3.length ≤ ls2.length := stripTrailingZeroLimbs_length_le ls2
        have hLs3Lt : LimbsLtBase ls3 := stripTrailingZeroLimbs_lt_base hLs2Lt
        have hE2Addr : ab 0 + 7852#64 = ab 1 + 4#64 := by
          have h := printfCoreAbPred_e2_addr_add hAb
          rw [← h]; bv_omega
        unfold CoreFpWpBlk coreFpShlStepArgs
        prog_enter; prog_pure_n 2
        rw [hE2Addr]
        refine Entails.trans (by sep_perm :
            BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zMemIdx
                (ls3 ++ List.replicate (zMemIdx - (aIdx1 + ls3.length)) 0#32) ∗
              ptsToU32 (ab 1 + 4#64) .full e2 ∗ F ⊢
            ptsToU32 (ab 1 + 4#64) .full e2 ∗
              (BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zMemIdx
                  (ls3 ++ List.replicate (zMemIdx - (aIdx1 + ls3.length)) 0#32) ∗ F)) ?_
        prog_load; prog_pure_n 7
        rw [hE2Addr]
        prog_store; prog_pure
        rw [hE2Sub]
        dsimp only [wpOps]
        have hGtCond : (BitVec.ofNat 32 shNat).slt e2 = decide (0 < e2Val - shNat) := by
          have hShInt : (BitVec.ofNat 32 shNat).toInt = (shNat : Int) := by
            rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp [show 2 * shNat < 2 ^ 32 by omega]
          apply Bool.eq_iff_iff.mpr
          rw [BitVec.slt_iff_toInt_lt, decide_eq_true_iff, hShInt]
          have hE2Int : e2.toInt = (e2Val : Int) := by dsimp only [e2Val]; omega
          rw [hE2Int]; omega
        refine wpTerm_condBr_erased_eq
          (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          (cond := (BitVec.ofNat 32 shNat).slt e2)
          (inst := inferInstance)
          (tVals := coreFpShlLoopArgs w96 tLower cntVal fAddr sPtr (ab 0 + 7856#64) v8
            ((BitVec.ofNat 32 (e2Val - shNat)).zeroExtend 64)
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx1)) p0Reg cntRem
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx1 + ls3.length))))
          (fVals := coreFpShrCheckArgs w96 tLower cntVal fAddr sPtr
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx1 + ls3.length)))
            (ab 0 + 7856#64) v8 ((BitVec.ofNat 32 (e2Val - shNat)).zeroExtend 64)
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx1)) p0Reg cntRem)
          rfl rfl rfl rfl rfl ?_
        rw [hGtCond]
        refine Entails.trans (by sep_perm :
            ptsToU32 (ab 1 + 4#64) .full (BitVec.ofNat 32 (e2Val - shNat)) ∗
              (BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zMemIdx
                  (ls3 ++ List.replicate (zMemIdx - (aIdx1 + ls3.length)) 0#32) ∗ F) ⊢
            BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zMemIdx
                (ls3 ++ List.replicate (zMemIdx - (aIdx1 + ls3.length)) 0#32) ∗
              ptsToU32 (ab 1 + 4#64) .full (BitVec.ofNat 32 (e2Val - shNat)) ∗ F) ?_
        by_cases hRemPos : 0 < e2Val - shNat
        · rw [decide_eq_true hRemPos]; simp only [↓reduceIte]
          have hRemLt31 : e2Val - shNat < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hE2Lt31
          have hRemInt : (BitVec.ofNat 32 (e2Val - shNat)).toInt = ((e2Val - shNat : Nat) : Int) := by
            rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp [show 2 * (e2Val - shNat) < 2 ^ 32 by omega]
          exact ih (e2Val - shNat) (by omega) aIdx1 (aIdx1 + ls3.length)
            ((BitVec.ofNat 32 (e2Val - shNat)).zeroExtend 64) (BitVec.ofNat 32 (e2Val - shNat)) ls3
            (by bv_omega) (by rw [hRemInt]; omega) (by rw [hRemInt]; omega)
            hLs3Lt hA1LeR hA1Enough rfl (by omega) (by rw [← hLoopStep]; exact hExit)
        · rw [decide_eq_false hRemPos]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hRem0 : e2Val - shNat = 0 := by omega
          have hZero32 : BitVec.ofNat 32 (e2Val - shNat) = 0#32 := by rw [hRem0]
          rw [hZero32]
          prog_steps_block
          have hFinEq : shlLoop (e2' + 1) aIdx limbs = (aIdx1, ls3) := by
            change shlLoop e2Val aIdx limbs = (aIdx1, ls3)
            rw [hLoopStep, hRem0, shlLoop]
          rw [hFinEq] at hExit
          exact hExit
      -- Now step `b171` (`0xb14`) and dispatch empty vs non-empty `limbs`.
      unfold CoreFpWpBlk coreFpShlLoopArgs
      prog_enter; prog_pure_n 22
      simp only [hE2Reg, hShEq]
      dsimp only [wpOps]
      have hSkipCond :
          (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) - 4#64).ult
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) =
          decide (zIdx ≤ aIdx) := by
        have hUle := big_addr_sub4_ule hAb0NoWrap hZLe hALe
        have hRel : (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) - 4#64).ult
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) =
            !((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)).ule
              (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) - 4#64) := by
          simp only [BitVec.ult, BitVec.ule]
          by_cases h : (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) - 4#64).toNat <
              ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)).toNat
          · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
          · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
        rw [hRel, hUle]
        by_cases h : zIdx ≤ aIdx
        · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
        · rw [decide_eq_true (by omega), decide_eq_false h]; rfl
      refine wpTerm_condBr_erased_eq
        (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        (cond := (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) - 4#64).ult
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)))
        (inst := inferInstance)
        (tVals := coreFpShlStripArgs w96 tLower cntVal fAddr sPtr (ab 0 + 7856#64) v8
          (BitVec.ofNat 32 shNat)
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)))
        (fVals := [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
          Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr,
          Val.int .w64 (ab 0 + 7856#64), Val.v128 v8,
          Val.int .w64 ((BitVec.ofNat 32 shNat).zeroExtend 64),
          Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
          Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
          Val.int .w64 p0Reg,
          Val.int .w64 (((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) - 4#64),
          Val.int .w64 1000000000#64, Val.int .w64 29#64, Val.int .w64 magic1e9,
          Val.int .w64 cntRem,
          Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
          Val.v128 fpV3Const])
        rfl rfl rfl rfl rfl ?_
      rw [hSkipCond]
      cases limbs with
      | nil =>
        have hZ : zIdx = aIdx := by simpa using hZIdx
        rw [hZ]
        rw [decide_eq_true (Nat.le_refl _)]; simp only [↓reduceIte]
        have hStepEq : shlLoop e2Val aIdx [] = shlLoop (e2Val - shNat) aIdx (stripTrailingZeroLimbs []) := by
          dsimp only [e2Val, shNat]
          rw [shlLoop]
          simp [shlInner, stripTrailingZeroLimbs_nil]
        exact hFromStrip aIdx [] hALeR (by omega) (by omega) hLimbsLt hStepEq
      | cons l0 tl =>
        have hZGt : aIdx < zIdx := by simp at hZIdx; omega
        rw [decide_eq_false (by omega : ¬ (zIdx ≤ aIdx))]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hSub4 : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) - 4#64 =
            (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + tl.length)) := by
          rw [big_addr_sub4 (ab 0 + 464#64) (by omega)]
          congr 2; simp at hZIdx; omega
        rw [hSub4]
        refine core_fp_shl_inner_ok (onExit := onExit) (symAddr := symAddr)
          (sc := sc) (vc := vc) (ab := ab) (post := post) (w96 := w96) (tLower := tLower)
          (cntVal := cntVal) (fAddr := fAddr) (sPtr := sPtr) (fp := ab 0 + 7856#64)
          (p0Reg := p0Reg) (cntRem := cntRem)
          (zPtr := (ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) (v8 := v8)
          (shNat := shNat) (rIdx := rIdx) (aIdx := aIdx) (zMemIdx := zMemIdx)
          (F := ptsToU32 (ab 1 + 4#64) .full e2 ∗ F)
          hAb0NoWrap hShLe hALe hZMemLe tl.length (l0 :: tl)
          (List.replicate (zMemIdx - zIdx) 0#32) 0#32
          (by simp) (by simp at hZIdx ⊢; omega) hLimbsLt (Nat.pow_pos (by omega)) ?_
        intro lastX11 hLastLt hLastDiv
        rw [shlInnerWithCarry_zero] at hLastDiv ⊢
        let cOut := (shlInner shNat (l0 :: tl)).1
        let ls1 := (shlInner shNat (l0 :: tl)).2
        have hSpec := shlInner_spec shNat hShLe (l0 :: tl) hLimbsLt
        have hLs1Len : ls1.length = (l0 :: tl).length := shlInner_length shNat (l0 :: tl)
        have hLs1Lt : LimbsLtBase ls1 := hSpec.2.1
        have hCOutLt : cOut.toNat < BASE := by
          have h1 : cOut.toNat < 2 ^ shNat := hSpec.1
          have h2 : 2 ^ shNat ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) hShLe
          have h3 : 2 ^ 29 < BASE := by decide
          omega
        unfold CoreFpWpBlk
        prog_steps_block
        have hNoCarryCond : lastX11.ult 1000000000#64 = decide (cOut = 0#32) := by
          have hBase : BASE = 1000000000 := rfl
          simp only [BitVec.ult, BitVec.toNat_ofNat]
          by_cases hc : cOut = 0#32
          · have hC0 : cOut.toNat = 0 := by rw [hc]; rfl
            have h0 : lastX11.toNat / 1000000000 = 0 := by
              simpa [hBase, cOut, shlInner] using hLastDiv.trans hC0
            have hLt : lastX11.toNat < 1000000000 := by omega
            rw [decide_eq_true hLt, decide_eq_true hc]
          · have hPos : 0 < cOut.toNat :=
              Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
            have hGe : 1000000000 ≤ lastX11.toNat := by
              have h1 : 0 < lastX11.toNat / 1000000000 := by
                have hDivEq : lastX11.toNat / 1000000000 = cOut.toNat := by
                  simpa [hBase, cOut, shlInner] using hLastDiv
                omega
              omega
            rw [decide_eq_false (by omega), decide_eq_false hc]
        rw [hNoCarryCond]
        by_cases hc : cOut = 0#32
        · rw [decide_eq_true hc]; simp only [↓reduceIte]
          have hStepEq : shlLoop e2Val aIdx (l0 :: tl) =
              shlLoop (e2Val - shNat) aIdx (stripTrailingZeroLimbs ls1) := by
            have hBne : ((shlInner shNat (l0 :: tl)).1 != 0#32) = false := by
              change (cOut != 0#32) = false; rw [hc]; rfl
            change shlLoop (e2' + 1) aIdx (l0 :: tl) = _
            rw [shlLoop]
            simp only [shNat, e2Val, hBne, Bool.false_eq_true, ↓reduceIte, ls1]
          have hZ1Eq : aIdx + ls1.length = zIdx := by rw [hLs1Len]; exact hZIdx.symm
          rw [← hZ1Eq]
          exact hFromStrip aIdx ls1 hALeR (by omega) (by omega) hLs1Lt hStepEq
        · rw [decide_eq_false hc]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hAPos : 0 < aIdx := by omega
          have hPush := bigBufOwn_push_front_lt (ab 0 + 464#64) rIdx aIdx zMemIdx
            (ls1 ++ List.replicate (zMemIdx - zIdx) 0#32) hAPos hALeR (by omega)
          refine Entails.trans (sepConj_mono hPush (Entails.refl _)) ?_
          rw [sepConj_assoc]
          prog_enter; prog_pure_n 3
          rw [big_addr_add_neg4 (ab 0 + 464#64) hAPos]
          prog_store; prog_term
          have hReassemble := sep_apply_u32_wand
            (P := fun w => ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx - 1))) .full w)
            (Q := fun w => BigBufOwn (ab 0 + 464#64) rIdx (aIdx - 1) zMemIdx
              (w :: (ls1 ++ List.replicate (zMemIdx - zIdx) 0#32)))
            (F := ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) cOut
          refine Entails.trans hReassemble ?_
          rw [← List.cons_append]
          have hZ2Eq : (aIdx - 1) + (cOut :: ls1).length = zIdx := by
            simp only [List.length_cons] at hZIdx
            simp [hLs1Len]; omega
          have hLs2Lt : LimbsLtBase (cOut :: ls1) := by
            intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hCOutLt
            · exact hLs1Lt x hx
          have hStepEq : shlLoop e2Val aIdx (l0 :: tl) =
              shlLoop (e2Val - shNat) (aIdx - 1) (stripTrailingZeroLimbs (cOut :: ls1)) := by
            have hBne : ((shlInner shNat (l0 :: tl)).1 != 0#32) = true := bne_iff_ne.mpr hc
            change shlLoop (e2' + 1) aIdx (l0 :: tl) = _
            rw [shlLoop]
            simp only [shNat, e2Val, hBne, ↓reduceIte, cOut, ls1]
          rw [← hZ2Eq]
          exact hFromStrip (aIdx - 1) (cOut :: ls1) (by omega) (by omega) (by omega) hLs2Lt hStepEq

/-! ## 5. Part 2: Base-`10^9` Right-Shift Loop (`b188..b197` → `b198`) -/

private theorem bigBufOwn_truncate_to_sentinel (bigBase : BitVec 64)
    (rIdx aIdx zIdx : Nat) (h : BitVec 32) (tl : List (BitVec 32))
    (hRLe : rIdx ≤ aIdx) (hZIdx : zIdx = aIdx + (h :: tl).length) (_hZLe : zIdx ≤ 1844) :
    BigBufOwn bigBase rIdx aIdx zIdx (h :: tl) ⊢
      |==> BigBufOwnEmptySentinel bigBase rIdx aIdx h := by
  have hTrunc := bigBufOwn_truncate bigBase rIdx aIdx zIdx (aIdx + 1) (h :: tl)
    (by omega) (by simp only [List.length_cons] at hZIdx; omega)
  have hTake : (h :: tl).take (aIdx + 1 - aIdx) = [h] := by
    rw [show aIdx + 1 - aIdx = 1 by omega]; rfl
  rw [hTake] at hTrunc
  refine Entails.trans hTrunc (bupd_mono ?_)
  unfold BigBufOwn BigBufOwnEmptySentinel
  refine pure_sepConj_elim_left fun ⟨_, _, _, _⟩ => ?_
  have hMin : min aIdx rIdx = rIdx := Nat.min_eq_right hRLe
  have hNe : ¬ (aIdx + 1 = aIdx ∧ aIdx < 1844) := by omega
  simp only [hMin, hNe, ↓reduceIte, ptsToU32Array]
  refine pure_sepConj_intro_left ⟨hRLe, by simp only [List.length_cons] at hZIdx; omega⟩ ?_
  sep_perm

private theorem bv32_toInt_add_small {e2 : BitVec 32} {sh : Nat}
    (hNeg : e2.toInt < 0) (hGe : -(2 ^ 30 : Int) ≤ e2.toInt) (hSh : sh ≤ 9)
    (hShLeNeg : (sh : Int) ≤ -e2.toInt) :
    (e2 + BitVec.ofNat 32 sh).toInt = e2.toInt + (sh : Int) := by
  have hE2Lt := e2.isLt
  have hE2Int : e2.toInt = (e2.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt_eq_toNat_cond] at hNeg ⊢
    by_cases h : 2 * e2.toNat < 2 ^ 32
    · simp only [h, ↓reduceIte] at hNeg; omega
    · simp only [h, ↓reduceIte]; rfl
  have hSumNat : (e2 + BitVec.ofNat 32 sh).toNat = (e2.toNat + sh) % 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sh % 2 ^ 32 = sh by omega]
  rw [BitVec.toInt_eq_toNat_cond, hSumNat]
  by_cases hZero : e2.toNat + sh = 2 ^ 32
  · rw [hZero, Nat.mod_self]; simp; omega
  · have hLt : e2.toNat + sh < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hLt]
    have hGeHalf : ¬ (2 * (e2.toNat + sh) < 2 ^ 32) := by omega
    simp only [hGeHalf, ↓reduceIte]; omega

private theorem bv64_signed_sub_asr2_lt (bigBase : BitVec 64) {sIdx zIdx dCap : Nat}
    (hSL : sIdx ≤ zIdx) (hZLe : zIdx ≤ 1843) (hDLe : dCap ≤ 1843) :
    (BitVec.ofNat 64 dCap).slt
      (((bigBase + BitVec.ofNat 64 (4 * zIdx)) - (bigBase + BitVec.ofNat 64 (4 * sIdx))).sshiftRight 2) =
    decide (sIdx + dCap < zIdx) := by
  have hSub : (bigBase + BitVec.ofNat 64 (4 * zIdx)) - (bigBase + BitVec.ofNat 64 (4 * sIdx)) =
      BitVec.ofNat 64 (4 * (zIdx - sIdx)) := by
    apply BitVec.eq_of_toNat_eq
    have hDiff : (bigBase + BitVec.ofNat 64 (4 * zIdx)) - (bigBase + BitVec.ofNat 64 (4 * sIdx)) =
        BitVec.ofNat 64 (4 * zIdx) - BitVec.ofNat 64 (4 * sIdx) := by bv_omega
    rw [hDiff, BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hSub]
  have hAshr : (BitVec.ofNat 64 (4 * (zIdx - sIdx))).sshiftRight 2 =
      BitVec.ofNat 64 (zIdx - sIdx) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight]
    have h1 : (BitVec.ofNat 64 (4 * (zIdx - sIdx))).toInt = ((4 * (zIdx - sIdx) : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [show 2 * (4 * (zIdx - sIdx)) < 2 ^ 64 by omega]
    have h2 : (BitVec.ofNat 64 (zIdx - sIdx)).toInt = ((zIdx - sIdx : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [show 2 * (zIdx - sIdx) < 2 ^ 64 by omega]
    rw [h1, h2]
    have hShift : ((4 * (zIdx - sIdx) : Nat) : Int) >>> 2 = (((4 * (zIdx - sIdx)) >>> 2 : Nat) : Int) := rfl
    rw [hShift, Nat.shiftRight_eq_div_pow]; omega
  rw [hAshr]
  have hdInt : (BitVec.ofNat 64 dCap).toInt = (dCap : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [show 2 * dCap < 2 ^ 64 by omega]
  have hzInt : (BitVec.ofNat 64 (zIdx - sIdx)).toInt = ((zIdx - sIdx : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp [show 2 * (zIdx - sIdx) < 2 ^ 64 by omega]
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, decide_eq_true_iff, hdInt, hzInt]
  omega

private theorem shrLoop_succ_step (isF : Bool) (rIdx dCap m' aIdx : Nat) (ls : List (BitVec 32)) :
    shrLoop isF rIdx dCap (m' + 1) aIdx ls =
      let sh := min 9 (m' + 1)
      let ls1 := (shrInner sh 0#32 ls).1
      let carry := (shrInner sh 0#32 ls).2
      let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
      let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
      let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
      let sIdx := if isF then rIdx else aIdx1
      let ls4 := if aIdx1 + ls3.length > sIdx + dCap then ls3.take (sIdx + dCap - aIdx1) else ls3
      shrLoop isF rIdx dCap (m' + 1 - sh) aIdx1 ls4 := by
  rw [shrLoop]
  dsimp only
  cases hpair : shrInner (min 9 (m' + 1)) 0#32 ls with
  | mk l1 c =>
    cases l1 with
    | nil => rfl
    | cons hd tl => by_cases hz : (hd == 0#32) = true <;> simp [hz]

/-- Combined single-step invariant and `shrHeadBonus` potential bound for `shrLoop` (both `%f` and
    non-`%f`). -/
private theorem shrStep_inv (isF : Bool) (rIdx dCap sh aIdx : Nat) (ls : List (BitVec 32))
    (_hdCap : 2 ≤ dCap) (hsh1 : 1 ≤ sh) (hsh9 : sh ≤ 9) (_hRLe : rIdx ≤ aIdx)
    (hlt : LimbsLtBase ls) (hne : ls ≠ []) (hhead : 0 < (ls.head hne).toNat) :
    let ls1 := (shrInner sh 0#32 ls).1
    let carry := (shrInner sh 0#32 ls).2
    let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
    let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let sIdx := if isF then rIdx else aIdx1
    let zIdx1 := aIdx1 + ls3.length
    let ls4 := if zIdx1 > sIdx + dCap then ls3.take (sIdx + dCap - aIdx1) else ls3
    aIdx ≤ aIdx1 ∧ aIdx1 ≤ aIdx + 1 ∧
    LimbsLtBase ls1 ∧ LimbsLtBase ls3 ∧ LimbsLtBase ls4 ∧
    (∃ hne3 : ls3 ≠ [], 0 < (ls3.head hne3).toNat) ∧
    zIdx1 ≤ aIdx + ls.length + 1 ∧
    (aIdx1 < sIdx + dCap → ls4 ≠ []) ∧
    (∀ hne4 : ls4 ≠ [],
      0 < (ls4.head hne4).toNat ∧
      3 * aIdx1 + (2 - shrHeadBonus ls4) ≤ 3 * aIdx + (2 - shrHeadBonus ls) + 1) := by
  have h2p : 0 < 2 ^ sh := Nat.pow_pos (by omega)
  have h2pLe : 2 ^ sh ≤ 512 := Nat.pow_le_pow_right (by omega) hsh9
  have hBaseDivPos : 0 < BASE / 2 ^ sh := by
    have : 512 ≤ BASE := by decide
    exact Nat.div_pos (Nat.le_trans h2pLe this) h2p
  have hBaseDivGe : 512 * 512 ≤ BASE / 2 ^ sh := by
    have h1 : 512 * 512 * 512 ≤ BASE := by decide
    have h2 : 512 * 512 * 2 ^ sh ≤ BASE :=
      Nat.le_trans (Nat.mul_le_mul_left _ h2pLe) h1
    exact (Nat.le_div_iff_mul_le h2p).mpr h2
  have hBaseDivMul : (BASE / 2 ^ sh) * 2 ^ sh = BASE := by
    have hcases : sh = 1 ∨ sh = 2 ∨ sh = 3 ∨ sh = 4 ∨ sh = 5 ∨ sh = 6 ∨ sh = 7 ∨ sh = 8 ∨ sh = 9 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hspec := shrInner_spec sh hsh9 0#32 ls
    (by simpa using Nat.div_le_self BASE (2 ^ sh)) (by simp) hlt
  rcases hspec with ⟨hlt1, hc_lt, _, _⟩
  cases hls_eq : ls with
  | nil => exact absurd hls_eq hne
  | cons l0 tl =>
    have hl0_pos : 0 < l0.toNat := by simpa [hls_eq] using hhead
    have hl0_lt : l0.toNat < BASE := hlt l0 (by rw [hls_eq]; simp)
    have hrem0 : l0.toNat &&& (2 ^ sh - 1) = l0.toNat % 2 ^ sh :=
      Nat.and_two_pow_sub_one_eq_mod l0.toNat sh
    let new0 : BitVec 32 := BitVec.ofNat 32 (l0.toNat / 2 ^ sh + 0)
    let c0 : BitVec 32 := BitVec.ofNat 32 ((l0.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))
    have hls1_eq : (shrInner sh 0#32 (l0 :: tl)).1 = new0 :: (shrInner sh c0 tl).1 := by
      simp [shrInner, new0, c0]
    have hcarry_eq : (shrInner sh 0#32 (l0 :: tl)).2 = (shrInner sh c0 tl).2 := by
      simp [shrInner, c0]
    have hnew0_toNat : new0.toNat = l0.toNat / 2 ^ sh := by
      have : l0.toNat / 2 ^ sh < 2 ^ 32 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hl0_lt) (by decide : BASE < 2 ^ 32)
      simp only [new0, Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    dsimp only
    let ls1 := (shrInner sh 0#32 (l0 :: tl)).1
    let carry := (shrInner sh 0#32 (l0 :: tl)).2
    let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
    let ls2 := match ls1 with | h :: tl' => if h == 0#32 then tl' else h :: tl' | [] => []
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let sIdx := if isF then rIdx else aIdx1
    let zIdx1 := aIdx1 + ls3.length
    let ls4 := if zIdx1 > sIdx + dCap then ls3.take (sIdx + dCap - aIdx1) else ls3
    have ha1_b : aIdx ≤ aIdx1 ∧ aIdx1 ≤ aIdx + 1 ∧ aIdx1 + ls2.length = aIdx + (l0 :: tl).length := by
      dsimp only [aIdx1, ls2, ls1]; rw [hls1_eq]; dsimp only
      split
      · simp only [shrInner_length, List.length_cons]; omega
      · exact ⟨Nat.le_refl _, Nat.le_succ _, by simp [shrInner_length]⟩
    have hlt1' : LimbsLtBase ls1 := by simpa [ls1, hls_eq] using hlt1
    have hlt2 : LimbsLtBase ls2 := by
      dsimp only [ls2, ls1]; rw [hls1_eq]; dsimp only
      split
      · intro x hx; exact hlt1' x (by rw [show ls1 = new0 :: (shrInner sh c0 tl).1 from hls1_eq]; exact List.mem_cons_of_mem _ hx)
      · intro x hx; exact hlt1' x (by rw [show ls1 = new0 :: (shrInner sh c0 tl).1 from hls1_eq]; exact hx)
    have hlt3 : LimbsLtBase ls3 := by
      dsimp only [ls3]; split
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hlt2 x hx
        · simpa [carry, hls_eq] using hc_lt
      · exact hlt2
    have hlt4 : LimbsLtBase ls4 := by
      dsimp only [ls4]; split
      · intro x hx; exact hlt3 x (List.mem_of_mem_take hx)
      · exact hlt3
    have hz1_le : zIdx1 ≤ aIdx + (l0 :: tl).length + 1 := by
      dsimp only [zIdx1, ls3]; split
      · simp only [List.length_append, List.length_singleton]; omega
      · omega
    have hls3_head_pot :
        ∃ hne3 : ls3 ≠ [],
          0 < (ls3.head hne3).toNat ∧
          3 * aIdx1 + (2 - shrHeadBonus ls3) ≤ 3 * aIdx + (2 - shrHeadBonus (l0 :: tl)) + 1 := by
      by_cases hnew0_z : (new0 == 0#32) = true
      · have h0' : new0.toNat = 0 := by
          have : new0 = 0#32 := by simpa using hnew0_z
          simp [this]
        have hl0_lt_sh : l0.toNat < 2 ^ sh := by
          by_cases h : l0.toNat < 2 ^ sh
          · exact h
          · have : 1 ≤ l0.toNat / 2 ^ sh := Nat.div_pos (by omega) h2p
            omega
        have hBon0 : ∀ t, shrHeadBonus (l0 :: t) = 0 := fun _ => by
          simp [shrHeadBonus, show l0.toNat < 512 by omega]
        have ha1_eq : aIdx1 = aIdx + 1 := by
          dsimp only [aIdx1, ls1]; rw [hls1_eq]; simp [hnew0_z]
        have hc0_toNat : c0.toNat = l0.toNat * (BASE / 2 ^ sh) := by
          have hlt32 : l0.toNat * (BASE / 2 ^ sh) < 2 ^ 32 := by
            have h1 : l0.toNat * (BASE / 2 ^ sh) < 2 ^ sh * (BASE / 2 ^ sh) :=
              Nat.mul_lt_mul_of_pos_right hl0_lt_sh hBaseDivPos
            rw [Nat.mul_comm (2 ^ sh), hBaseDivMul] at h1
            exact Nat.lt_trans h1 (by decide : BASE < 2 ^ 32)
          simp only [c0, hrem0, Nat.mod_eq_of_lt hl0_lt_sh, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt32]
        have hc0_ge : 512 * 512 ≤ c0.toNat := by
          rw [hc0_toNat]
          exact Nat.le_trans hBaseDivGe (Nat.le_mul_of_pos_left _ hl0_pos)
        cases htl_eq : tl with
        | nil =>
          have hls2_nil : ls2 = [] := by
            dsimp only [ls2, ls1]; rw [hls1_eq, htl_eq]; simp [hnew0_z, shrInner]
          have hc_eq : carry = c0 := by dsimp only [carry]; rw [hcarry_eq, htl_eq]; rfl
          have hc_nz : (carry != 0#32) = true := by
            rw [hc_eq]; simp only [bne_iff_ne]
            intro hz; rw [hz] at hc0_ge; simp at hc0_ge
          have hls3_eq : ls3 = [c0] := by
            dsimp only [ls3]; rw [hc_nz, hls2_nil, hc_eq]; rfl
          have hBon3 : shrHeadBonus ls3 = 2 := by
            rw [hls3_eq]; dsimp only [shrHeadBonus]
            simp only [show ¬ (c0.toNat < 512) by omega, show ¬ (c0.toNat < 512 * 512) by omega, ↓reduceIte]
          exact ⟨by rw [hls3_eq]; simp, by simp [hls3_eq]; omega, by rw [hBon0, hBon3, ha1_eq]; omega⟩
        | cons l1 tl' =>
          have hls2_cons : ls2 = BitVec.ofNat 32 (l1.toNat / 2 ^ sh + c0.toNat) ::
              (shrInner sh (BitVec.ofNat 32 ((l1.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))) tl').1 := by
            dsimp only [ls2, ls1]; rw [hls1_eq, htl_eq]; simp [hnew0_z, shrInner]
          have h1_lt : l1.toNat / 2 ^ sh + c0.toNat < BASE := by
            have hl1_lt : l1.toNat < BASE := hlt l1 (by rw [hls_eq, htl_eq]; simp)
            have hd_lt : l1.toNat / 2 ^ sh < BASE / 2 ^ sh := by
              rw [Nat.div_lt_iff_lt_mul h2p, hBaseDivMul]; exact hl1_lt
            have hc0_le : c0.toNat + BASE / 2 ^ sh ≤ BASE := by
              rw [hc0_toNat]
              have h1 : (l0.toNat + 1) * (BASE / 2 ^ sh) ≤ 2 ^ sh * (BASE / 2 ^ sh) :=
                Nat.mul_le_mul_right _ hl0_lt_sh
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ sh), hBaseDivMul] at h1
              exact h1
            omega
          have h1_lt32 : l1.toNat / 2 ^ sh + c0.toNat < 2 ^ 32 :=
            Nat.lt_trans h1_lt (by decide : BASE < 2 ^ 32)
          have hhead2_ge : 512 * 512 ≤ (BitVec.ofNat 32 (l1.toNat / 2 ^ sh + c0.toNat)).toNat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt32]
            exact Nat.le_trans hc0_ge (Nat.le_add_left _ _)
          have hls3_head_eq : ∃ t3, ls3 = BitVec.ofNat 32 (l1.toNat / 2 ^ sh + c0.toNat) :: t3 := by
            dsimp only [ls3]; split
            · rw [hls2_cons]; exact ⟨_, rfl⟩
            · rw [hls2_cons]; exact ⟨_, rfl⟩
          obtain ⟨t3, ht3⟩ := hls3_head_eq
          have hBon3 : shrHeadBonus ls3 = 2 := by
            rw [ht3]; dsimp only [shrHeadBonus]
            simp only [show ¬ ((BitVec.ofNat 32 (l1.toNat / 2 ^ sh + c0.toNat)).toNat < 512) by omega,
              show ¬ ((BitVec.ofNat 32 (l1.toNat / 2 ^ sh + c0.toNat)).toNat < 512 * 512) by omega,
              ↓reduceIte]
          have hHead3Pos : 0 < (ls3.head (by rw [ht3]; simp)).toNat := by
            simp only [ht3, List.head_cons]; omega
          exact ⟨by rw [ht3]; simp, hHead3Pos, by rw [hBon0, hBon3, ha1_eq]; omega⟩
      · have ha1_eq : aIdx1 = aIdx := by
          dsimp only [aIdx1, ls1]; rw [hls1_eq]; simp [hnew0_z]
        have hls2_cons : ls2 = new0 :: (shrInner sh c0 tl).1 := by
          dsimp only [ls2, ls1]; rw [hls1_eq]; simp [hnew0_z]
        have hnew0_pos : 0 < new0.toNat := by
          have hne0 : new0 ≠ 0#32 := by simpa using hnew0_z
          have : new0.toNat ≠ 0 := fun hz => hne0 (BitVec.eq_of_toNat_eq (by simpa using hz))
          omega
        have hls3_head_eq : ∃ t3, ls3 = new0 :: t3 := by
          dsimp only [ls3]; split
          · rw [hls2_cons]; exact ⟨_, rfl⟩
          · rw [hls2_cons]; exact ⟨_, rfl⟩
        obtain ⟨t3, ht3⟩ := hls3_head_eq
        have hBonStep : shrHeadBonus (l0 :: tl) ≤ shrHeadBonus ls3 + 1 := by
          rw [ht3]; dsimp only [shrHeadBonus]
          by_cases h1 : l0.toNat < 512
          · simp [h1]
          · by_cases h2 : l0.toNat < 512 * 512
            · simp [h1, h2]
            · have hGe512 : 512 ≤ new0.toNat := by
                rw [hnew0_toNat]
                exact (Nat.le_div_iff_mul_le h2p).mpr
                  (Nat.le_trans (Nat.mul_le_mul_left 512 h2pLe) (by omega))
              simp only [h1, h2, show ¬ (new0.toNat < 512) by omega, ↓reduceIte]
              split <;> omega
        have hB1 := shrHeadBonus_le2 ls3
        have hB2 := shrHeadBonus_le2 (l0 :: tl)
        exact ⟨by rw [ht3]; simp, by simp [ht3, hnew0_pos], by rw [ha1_eq]; omega⟩
    rcases hls3_head_pot with ⟨hne3, hhd3, hpot3⟩
    refine ⟨ha1_b.1, ha1_b.2.1, hlt1', hlt3, hlt4, ⟨hne3, hhd3⟩, hz1_le, ?_, ?_⟩
    · intro hLtCap
      change aIdx1 < sIdx + dCap at hLtCap
      change ls4 ≠ []
      dsimp only [ls4]; split
      · obtain ⟨x, xs, h3⟩ : ∃ x xs, ls3 = x :: xs := by
          cases h : ls3 with | nil => exact absurd h hne3 | cons a b => exact ⟨a, b, rfl⟩
        rw [h3]
        have hkPos : 0 < sIdx + dCap - aIdx1 := by omega
        cases hk : sIdx + dCap - aIdx1 with
        | zero => omega
        | succ k' => simp
      · exact hne3
    · intro hne4
      change 0 < (ls4.head hne4).toNat ∧
        3 * aIdx1 + (2 - shrHeadBonus ls4) ≤ 3 * aIdx + (2 - shrHeadBonus (l0 :: tl)) + 1
      by_cases hgt : zIdx1 > sIdx + dCap
      · have hls4Eq : ls4 = ls3.take (sIdx + dCap - aIdx1) := by dsimp only [ls4]; simp [hgt]
        obtain ⟨x, xs, h3⟩ : ∃ x xs, ls3 = x :: xs := by
          cases h : ls3 with | nil => exact absurd h hne3 | cons a b => exact ⟨a, b, rfl⟩
        have hhd3' : 0 < x.toNat := by simpa [h3] using hhd3
        cases hk : sIdx + dCap - aIdx1 with
        | zero =>
          exfalso; exact hne4 (by change ls4 = []; rw [hls4Eq, hk]; rfl)
        | succ k' =>
          have htake : ls4 = x :: xs.take k' := by rw [hls4Eq, hk, h3]; rfl
          have hBonEq : shrHeadBonus ls4 = shrHeadBonus ls3 := by rw [htake, h3]; rfl
          refine ⟨by simpa [htake] using hhd3', ?_⟩
          rw [hBonEq]; exact hpot3
      · have hls4Eq : ls4 = ls3 := by dsimp only [ls4]; simp [hgt]
        refine ⟨by simpa [hls4Eq] using hhd3, ?_⟩
        rw [hls4Eq]; exact hpot3

private def coreFpShrLoopArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr zPtr fp : BitVec 64) (v8 : BitVec 128)
    (e2Reg dCap64 rPtr aPtr p0Reg cntRem : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 zPtr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 e2Reg, Val.int .w64 dCap64,
   Val.int .w64 rPtr, Val.int .w64 aPtr, Val.int .w64 p0Reg,
   Val.int .w64 9#64, Val.int .w64 1000000000#64, Val.int .w64 4#64,
   Val.int .w64 cntRem, Val.v128 fpV3Const]

private def coreFpShrInnerArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr zPtr fp : BitVec 64) (v8 : BitVec 128)
    (dCap64 rPtr aPtr p0Reg : BitVec 64) (sh carry : BitVec 32)
    (curPtr : BitVec 64) (kVal maskVal : BitVec 32) (cntRem : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 zPtr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 dCap64, Val.int .w64 rPtr,
   Val.int .w64 aPtr, Val.int .w64 p0Reg, Val.int .w64 (sh.zeroExtend 64),
   Val.int .w64 (carry.zeroExtend 64), Val.int .w64 curPtr,
   Val.int .w64 9#64, Val.int .w64 1000000000#64, Val.int .w64 4#64,
   Val.int .w64 (kVal.zeroExtend 64), Val.int .w64 (maskVal.zeroExtend 64),
   Val.int .w64 cntRem, Val.v128 fpV3Const]

private def coreFpShrStepArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr zPtr fp : BitVec 64) (v8 : BitVec 128)
    (dCap64 rPtr aPtr p0Reg : BitVec 64) (sh : BitVec 32)
    (aInc cntRem : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 zPtr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 dCap64, Val.int .w64 rPtr,
   Val.int .w64 aPtr, Val.int .w64 p0Reg, Val.int .w64 (sh.zeroExtend 64),
   Val.int .w64 9#64, Val.int .w64 1000000000#64, Val.int .w64 4#64,
   Val.int .w64 aInc, Val.int .w64 cntRem, Val.v128 fpV3Const]

private def coreFpCalcEArgs (w96 tLower : BitVec 32)
    (cntVal fAddr sPtr zPtr fp : BitVec 64) (v8 : BitVec 128)
    (rPtr aPtr p0Reg cntRem : BitVec 64) : List Val :=
  [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
   Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 zPtr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 rPtr, Val.int .w64 aPtr,
   Val.int .w64 p0Reg, Val.int .w64 cntRem, Val.v128 fpV3Const]

/-- `b197` (`0xd24`): advance `a` by `aInc`, apply stock musl `z` truncation, update `e2 += sh`
    at `ab 1 + 4#64` (absorbing any pending `|==>` update), and branch back to `b191` or exit
    to `bFloatE` (`b198`). -/
private theorem core_fp_shr_step_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {rIdx aIdx zIdx1 dCap aIncNat nVal shNat : Nat} {e2 : BitVec 32} {F : SepProp}
    (hAb : printfCoreAbPred ab)
    (hE2Neg : e2.toInt < 0) (hE2Ge : -(2 ^ 30 : Int) ≤ e2.toInt)
    (hNegNat : (-e2.toInt).toNat = nVal)
    (hShEq : shNat = min 9 nVal) (hNPos : 0 < nVal)
    (hRLe : rIdx ≤ aIdx + aIncNat) (hALeZ : aIdx + aIncNat ≤ zIdx1)
    (hZ1Le : zIdx1 ≤ 1843) (hDLe : dCap ≤ 1843) (_hAIncLe : aIncNat ≤ 1)
    (hCont : 0 < nVal - shNat →
      let aIdx1 := aIdx + aIncNat
      let sIdx := if tLower == 0x66#32 then rIdx else aIdx1
      let zIdx2 := if sIdx + dCap < zIdx1 then sIdx + dCap else zIdx1
      let e2' := e2 + BitVec.ofNat 32 shNat
      (ptsToU32 (ab 1 + 4#64) .full e2' ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 191
        (coreFpShrLoopArgs w96 tLower cntVal fAddr sPtr
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx2)) (ab 0 + 7856#64) v8
          (e2'.zeroExtend 64) (BitVec.ofNat 64 dCap)
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx1)) p0Reg cntRem))
    (hDone : nVal - shNat = 0 →
      let aIdx1 := aIdx + aIncNat
      let sIdx := if tLower == 0x66#32 then rIdx else aIdx1
      let zIdx2 := if sIdx + dCap < zIdx1 then sIdx + dCap else zIdx1
      (ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post bFloatE
        (coreFpCalcEArgs w96 tLower cntVal fAddr sPtr
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx2)) (ab 0 + 7856#64) v8
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx1)) p0Reg cntRem)) :
    (|==> (ptsToU32 (ab 1 + 4#64) .full e2 ∗ F)) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post 197
      (coreFpShrStepArgs w96 tLower cntVal fAddr sPtr
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx1)) (ab 0 + 7856#64) v8
        (BitVec.ofNat 64 dCap)
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg
        (BitVec.ofNat 32 shNat) (BitVec.ofNat 64 (4 * aIncNat)) cntRem) := by
  have hE2Addr : ab 0 + 7852#64 = ab 1 + 4#64 := by
    have h := printfCoreAbPred_e2_addr_add hAb
    rw [← h]; bv_omega
  have hAPtrAdd : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) + BitVec.ofNat 64 (4 * aIncNat) =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + aIncNat)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  let aIdx1 := aIdx + aIncNat
  let isF := (tLower == 0x66#32)
  let sIdx := if isF then rIdx else aIdx1
  let zIdx2 := if sIdx + dCap < zIdx1 then sIdx + dCap else zIdx1
  have hSLeZ : sIdx ≤ zIdx1 := by dsimp only [sIdx]; split <;> omega
  have hSPtrEq : (if (tLower == 102#32) = true
        then (ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)
        else (ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx1)) =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * sIdx) := by
    by_cases h : (tLower == 102#32) = true <;> simp [sIdx, isF, h]
  have hSCapPtr : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * sIdx)) + (BitVec.ofNat 64 dCap <<< 2) =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (sIdx + dCap)) := by
    have hShl2 : BitVec.ofNat 64 dCap <<< 2 = BitVec.ofNat 64 (4 * dCap) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [hShl2, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hTruncCond := bv64_signed_sub_asr2_lt (ab 0 + 464#64) hSLeZ hZ1Le hDLe
  have hZ2Ptr : (if decide (sIdx + dCap < zIdx1) = true
        then (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (sIdx + dCap))
        else (ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx1)) =
      (ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx2) := by
    dsimp only [zIdx2]; by_cases h : sIdx + dCap < zIdx1 <;> simp [h]
  have hE2AddInt : (e2 + BitVec.ofNat 32 shNat).toInt = e2.toInt + (shNat : Int) :=
    bv32_toInt_add_small hE2Neg hE2Ge (by omega) (by omega)
  have hMiCond : (e2 + BitVec.ofNat 32 shNat).slt 0#32 = decide (0 < nVal - shNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.slt_iff_toInt_lt, decide_eq_true_iff, hE2AddInt]
    simp only [BitVec.toInt_zero]; omega
  unfold CoreFpWpBlk coreFpShrStepArgs
  prog_enter; prog_pure_n 6
  rw [hE2Addr]
  refine coreFp_wpOps_load_elim_bupd ?_
  prog_load; prog_pure_n 17
  rw [hE2Addr, hAPtrAdd, hSPtrEq, hSCapPtr, hTruncCond, hZ2Ptr]
  prog_store
  dsimp only [wpOps]
  refine wpTerm_condBr_erased_eq
    (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (cond := (e2 + BitVec.ofNat 32 shNat).slt 0#32)
    (inst := inferInstance)
    (tVals := coreFpShrLoopArgs w96 tLower cntVal fAddr sPtr
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx2)) (ab 0 + 7856#64) v8
      ((e2 + BitVec.ofNat 32 shNat).zeroExtend 64) (BitVec.ofNat 64 dCap)
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx1)) p0Reg cntRem)
    (fVals := coreFpCalcEArgs w96 tLower cntVal fAddr sPtr
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx2)) (ab 0 + 7856#64) v8
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx1)) p0Reg cntRem)
    rfl rfl rfl rfl rfl ?_
  rw [hMiCond]
  by_cases hRem : 0 < nVal - shNat
  · rw [decide_eq_true hRem]; simp only [↓reduceIte]
    exact hCont hRem
  · rw [decide_eq_false hRem]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hRem0 : nVal - shNat = 0 := by omega
    have hE2Zero : e2 + BitVec.ofNat 32 shNat = 0#32 := by
      apply BitVec.eq_of_toInt_eq; rw [hE2AddInt]; simp; omega
    rw [hE2Zero]
    exact hDone hRem0

/-- `b191` → `b196` → `b197` empty-slice loop after `%f` underflow: `BigBufOwnEmptySentinel`
    preserves `a = z` and counts `e2` up to `0#32` (`shrLoop_nil`). -/
private theorem core_fp_shr_empty_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {rIdx aIdx dCap : Nat} {sentinel : BitVec 32} {F : SepProp}
    (hAb : printfCoreAbPred ab) (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hSentNe : sentinel ≠ 0#32) (hRLe : rIdx ≤ aIdx) (hALe : aIdx ≤ 1843) (hDLe : dCap ≤ 1843)
    (hALeCap : aIdx ≤ (if tLower == 0x66#32 then rIdx else aIdx) + dCap) :
    ∀ (nVal : Nat) (e2Reg : BitVec 64) (e2 : BitVec 32),
      e2Reg.truncate 32 = e2 →
      e2.toInt < 0 → -(2 ^ 30 : Int) ≤ e2.toInt → (-e2.toInt).toNat = nVal → 0 < nVal →
      ((BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ∗
        ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post bFloatE
         (coreFpCalcEArgs w96 tLower cntVal fAddr sPtr
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) (ab 0 + 7856#64) v8
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem)) →
      (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ∗
       ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 191
        (coreFpShrLoopArgs w96 tLower cntVal fAddr sPtr
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) (ab 0 + 7856#64) v8
          e2Reg (BitVec.ofNat 64 dCap)
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem) := by
  intro nVal
  induction nVal using Nat.strongRecOn with
  | ind nVal ih =>
    intro e2Reg e2 hE2Reg hE2Neg hE2Ge hNegNat hNPos hExit
    let shNat := min 9 nVal
    have hNegToNat : (-e2).toNat = nVal := by
      have hNegInt : (-e2).toInt = -e2.toInt := by
        rw [BitVec.toInt_neg_of_ne_intMin (by
          intro h; rw [h] at hE2Ge; simp [BitVec.toInt_intMin] at hE2Ge)]
      have hNegPos : 0 < (-e2).toInt := by omega
      have hNegLt := (-e2).toInt_lt
      rw [BitVec.toInt_eq_toNat_cond] at hNegPos hNegInt
      split at hNegPos <;> omega
    have hShSel : (if (9#32).ule (0#32 - e2) = true then 9#32 else -e2) = BitVec.ofNat 32 shNat := by
      rw [BitVec.zero_sub]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.ule, BitVec.toNat_ofNat, hNegToNat]
      by_cases h9 : 9 ≤ nVal
      · rw [decide_eq_true h9]; simp only [↓reduceIte, show shNat = 9 by omega]; decide
      · rw [decide_eq_false h9]; simp only [Bool.false_eq_true, ↓reduceIte, hNegToNat]
        rw [show shNat = nVal by omega, Nat.mod_eq_of_lt (by omega)]
    unfold CoreFpWpBlk coreFpShrLoopArgs
    prog_steps_block
    rw [hE2Reg, hShSel, big_addr_ule hAb0NoWrap hALe hALe, decide_eq_true (Nat.le_refl _)]
    simp only [↓reduceIte]
    -- `b196`: read `sentinel ≠ 0#32` from `big[aIdx]` → `aInc = 0#64`.
    have hPull :
        (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ∗
         ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
        (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
         (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel -∗
          BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel) ∗
         (ptsToU32 (ab 1 + 4#64) .full e2 ∗ F)) := by
      have hSentFocus :
          BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ⊢
          (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
           (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel -∗
            BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel)) := by
        unfold BigBufOwnEmptySentinel
        refine pure_sepConj_elim_left fun hP => ?_
        refine Entails.trans (by sep_perm :
          (ptsToUninit (ab 0 + 464#64) (4 * rIdx) ∗
           ptsToU32Array ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) .full (List.replicate (aIdx - rIdx) 0#32) ∗
           ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
           ptsToUninit ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1)))) ⊢
          (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
           (ptsToUninit (ab 0 + 464#64) (4 * rIdx) ∗
            ptsToU32Array ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) .full (List.replicate (aIdx - rIdx) 0#32) ∗
            ptsToUninit ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + 1))) (4 * (1844 - (aIdx + 1)))))) ?_
        refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
        exact pure_sepConj_intro_left hP (by sep_perm)
      refine Entails.trans (sepConj_mono hSentFocus (Entails.refl _)) ?_
      rw [sepConj_assoc]
      exact Entails.refl _
    refine Entails.trans hPull ?_
    prog_enter; prog_load; prog_pure_n 4; prog_term
    have hSentBeq : (sentinel == 0#32) = false := beq_eq_false_iff_ne.mpr hSentNe
    rw [hSentBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hReassemble :
        (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel ∗
         (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel -∗
          BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel) ∗
         (ptsToU32 (ab 1 + 4#64) .full e2 ∗ F)) ⊢
        |==> (ptsToU32 (ab 1 + 4#64) .full e2 ∗
          (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ∗ F)) := by
      refine Entails.trans (by sep_perm :
          _ ⊢ (((ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel -∗
                BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel) ∗
               ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full sentinel) ∗
              (ptsToU32 (ab 1 + 4#64) .full e2 ∗ F))) ?_
      refine Entails.trans (sepConj_mono (sepImp_mp _ _) (Entails.refl _)) ?_
      exact Entails.trans (by sep_perm) (bupd_intro _)
    refine Entails.trans hReassemble ?_
    refine core_fp_shr_step_ok (aIncNat := 0) (shNat := shNat) hAb hE2Neg hE2Ge hNegNat
      rfl hNPos (by omega) (by omega) hALe hDLe (by omega) ?_ ?_
    · intro hRem
      dsimp only
      simp only [Nat.add_zero]
      have hNoTrunc : ¬ ((if (tLower == 102#32) = true then rIdx else aIdx) + dCap < aIdx) := by
        omega
      simp only [hNoTrunc, ↓reduceIte]
      have hE2'Int : (e2 + BitVec.ofNat 32 shNat).toInt = e2.toInt + (shNat : Int) :=
        bv32_toInt_add_small hE2Neg hE2Ge (by omega) (by omega)
      refine Entails.trans (by sep_perm :
          ptsToU32 (ab 1 + 4#64) .full (e2 + BitVec.ofNat 32 shNat) ∗
            (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ∗ F) ⊢
          BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ∗
            ptsToU32 (ab 1 + 4#64) .full (e2 + BitVec.ofNat 32 shNat) ∗ F) ?_
      exact ih (nVal - shNat) (by omega) ((e2 + BitVec.ofNat 32 shNat).zeroExtend 64)
        (e2 + BitVec.ofNat 32 shNat) (by bv_omega) (by omega) (by omega) (by omega) hRem hExit
    · intro _
      dsimp only
      simp only [Nat.add_zero]
      have hNoTrunc : ¬ ((if (tLower == 102#32) = true then rIdx else aIdx) + dCap < aIdx) := by
        omega
      simp only [hNoTrunc, ↓reduceIte]
      exact Entails.trans (by sep_perm :
          ptsToU32 (ab 1 + 4#64) .full 0#32 ∗
            (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ∗ F) ⊢
          BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx sentinel ∗
            ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) hExit

/-- `b193` inner left-to-right right-shift-and-carry loop over `done ++ rem` (`rem ≠ []`),
    matching `Base10e9Shr.shrInner` and exiting to `b194`. -/
private theorem core_fp_shr_inner_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr fp p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {dCap64 : BitVec 64} {shNat rIdx aIdx zIdx : Nat} {F : SepProp}
    (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hShPos : 1 ≤ shNat) (hShLe : shNat ≤ 9) (hZLe : zIdx ≤ 1843) :
    ∀ (rem done : List (BitVec 32)) (carryIn : BitVec 32),
      rem ≠ [] →
      zIdx = aIdx + (done ++ rem).length →
      LimbsLtBase rem →
      carryIn.toNat + BASE / 2 ^ shNat ≤ BASE →
      (let (rem', cOut) := shrInner shNat carryIn rem
       (BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx (done ++ rem') ∗ F) ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post 194
         [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
          Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr,
          Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
          Val.int .w64 fp, Val.v128 v8, Val.int .w64 dCap64,
          Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
          Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
          Val.int .w64 p0Reg, Val.int .w64 ((BitVec.ofNat 32 shNat).zeroExtend 64),
          Val.int .w64 (cOut.zeroExtend 64),
          Val.int .w64 9#64, Val.int .w64 1000000000#64, Val.int .w64 4#64,
          Val.int .w64 cntRem, Val.v128 fpV3Const]) →
      (BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx (done ++ rem) ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 193
        (coreFpShrInnerArgs w96 tLower cntVal fAddr sPtr
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) fp v8 dCap64
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg
          (BitVec.ofNat 32 shNat) carryIn
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + done.length)))
          (BitVec.ofNat 32 (BASE / 2 ^ shNat)) (BitVec.ofNat 32 (2 ^ shNat - 1)) cntRem) := by
  intro rem
  induction rem with
  | nil => intro _ _ hNe; exact absurd rfl hNe
  | cons l tl ih =>
    intro done carryIn _ hZIdx hRemLt hCarryLe hPost
    have hLLt : l.toNat < BASE := hRemLt l (by simp)
    have hTlLt : LimbsLtBase tl := fun x hx => hRemLt x (by simp [hx])
    have h2p : 0 < 2 ^ shNat := Nat.pow_pos (by omega)
    have hBaseDivMul : (BASE / 2 ^ shNat) * 2 ^ shNat = BASE := by
      have hcases : shNat = 1 ∨ shNat = 2 ∨ shNat = 3 ∨ shNat = 4 ∨ shNat = 5 ∨
          shNat = 6 ∨ shNat = 7 ∨ shNat = 8 ∨ shNat = 9 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hDivLt : l.toNat / 2 ^ shNat < BASE / 2 ^ shNat := by
      rw [Nat.div_lt_iff_lt_mul h2p, hBaseDivMul]; exact hLLt
    have hNewLLt32 : l.toNat / 2 ^ shNat + carryIn.toNat < 2 ^ 32 :=
      Nat.lt_trans (by omega : l.toNat / 2 ^ shNat + carryIn.toNat < BASE) (by decide)
    have hRemEq : l.toNat &&& (2 ^ shNat - 1) = l.toNat % 2 ^ shNat :=
      Nat.and_two_pow_sub_one_eq_mod l.toNat shNat
    have hRemLtPow : l.toNat % 2 ^ shNat < 2 ^ shNat := Nat.mod_lt _ h2p
    have hCarry'Le : (l.toNat % 2 ^ shNat) * (BASE / 2 ^ shNat) + BASE / 2 ^ shNat ≤ BASE := by
      have h1 : (l.toNat % 2 ^ shNat + 1) * (BASE / 2 ^ shNat) ≤ 2 ^ shNat * (BASE / 2 ^ shNat) :=
        Nat.mul_le_mul_right _ hRemLtPow
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ shNat), hBaseDivMul] at h1; exact h1
    have hCarry'Lt32 : (l.toNat % 2 ^ shNat) * (BASE / 2 ^ shNat) < 2 ^ 32 := by
      have hBaseLt32 : BASE < 2 ^ 32 := by decide
      have hBaseDivPos : 0 < BASE / 2 ^ shNat :=
        Nat.div_pos (Nat.le_trans (Nat.pow_le_pow_right (by omega) hShLe) (by decide : 2 ^ 9 ≤ BASE)) h2p
      omega
    let newL : BitVec 32 := BitVec.ofNat 32 (l.toNat / 2 ^ shNat + carryIn.toNat)
    let carry' : BitVec 32 := BitVec.ofNat 32 ((l.toNat &&& (2 ^ shNat - 1)) * (BASE / 2 ^ shNat))
    have hNewLEq : (l >>> ((BitVec.ofNat 32 shNat).toNat % 32)) + carryIn = newL := by
      apply BitVec.eq_of_toNat_eq
      have hSh32 : (BitVec.ofNat 32 shNat).toNat % 32 = shNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, hSh32, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLLt32]
    have hCarry'Eq : (l &&& BitVec.ofNat 32 (2 ^ shNat - 1)) * BitVec.ofNat 32 (BASE / 2 ^ shNat) = carry' := by
      apply BitVec.eq_of_toNat_eq
      have hM : (2 ^ shNat - 1) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by
        have : 2 ^ shNat ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hShLe; omega)
      have hK : BASE / 2 ^ shNat < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self BASE (2 ^ shNat)) (by decide : BASE < 2 ^ 32)
      rw [BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hK, hRemEq,
        Nat.mod_eq_of_lt hCarry'Lt32]
    have hCarry'ToNat : carry'.toNat = (l.toNat % 2 ^ shNat) * (BASE / 2 ^ shNat) := by
      dsimp only [carry']; rw [hRemEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCarry'Lt32]
    have hFocus := bigBufOwn_focus_limb (ab 0 + 464#64) rIdx aIdx zIdx (done ++ l :: tl)
      done.length (by simp)
    have hElem : (done ++ l :: tl)[done.length]'(by simp) = l := by simp
    have hSetEq : (done ++ l :: tl).set done.length newL = (done ++ [newL]) ++ tl := by
      simp [List.append_assoc]
    rw [hElem] at hFocus
    refine Entails.trans (sepConj_mono hFocus (Entails.refl F)) ?_
    rw [sepConj_assoc]
    unfold CoreFpWpBlk coreFpShrInnerArgs
    prog_enter; prog_load; prog_pure_n 11
    rw [hNewLEq, hCarry'Eq]
    prog_store; prog_pure_n 3
    have hReassemble := sep_apply_u32_wand
      (P := fun w => ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + done.length))) .full w)
      (Q := fun w => BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx ((done ++ l :: tl).set done.length w))
      (F := F) newL
    rw [hSetEq] at hReassemble
    refine Entails.trans hReassemble ?_
    have hNextAddr : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + done.length))) + 4#64 =
        (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (done ++ [newL]).length)) := by
      rw [big_addr_add4 (ab 0 + 464#64)]; congr 2; simp; omega
    have hNextLe : aIdx + (done ++ [newL]).length ≤ 1843 := by simp at hZIdx ⊢; omega
    have hUltCond : ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (done ++ [newL]).length))).ult
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) = decide (aIdx + (done ++ [newL]).length < zIdx) := by
      simp only [BitVec.ult, big_addr_toNat hAb0NoWrap hNextLe, big_addr_toNat hAb0NoWrap hZLe]
      by_cases h : aIdx + (done ++ [newL]).length < zIdx
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    rw [hNextAddr]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq
      (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      (cond := ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (done ++ [newL]).length))).ult
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)))
      (inst := inferInstance)
      (tVals := coreFpShrInnerArgs w96 tLower cntVal fAddr sPtr
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) fp v8 dCap64
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg
        (BitVec.ofNat 32 shNat) carry'
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + (done ++ [newL]).length)))
        (BitVec.ofNat 32 (BASE / 2 ^ shNat)) (BitVec.ofNat 32 (2 ^ shNat - 1)) cntRem)
      (fVals := [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
        Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr,
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
        Val.int .w64 fp, Val.v128 v8, Val.int .w64 dCap64,
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
        Val.int .w64 p0Reg, Val.int .w64 ((BitVec.ofNat 32 shNat).zeroExtend 64),
        Val.int .w64 (carry'.zeroExtend 64),
        Val.int .w64 9#64, Val.int .w64 1000000000#64, Val.int .w64 4#64,
        Val.int .w64 cntRem, Val.v128 fpV3Const])
      rfl rfl rfl rfl rfl ?_
    rw [hUltCond]
    cases tl with
    | nil =>
      have hGe : ¬ (aIdx + (done ++ [newL]).length < zIdx) := by simp at hZIdx ⊢; omega
      rw [decide_eq_false hGe]; simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [shrInner, List.append_nil] at hPost ⊢
      exact hPost
    | cons l' tl' =>
      have hLt : aIdx + (done ++ [newL]).length < zIdx := by simp at hZIdx ⊢; omega
      rw [decide_eq_true hLt]; simp only [↓reduceIte]
      refine ih (done ++ [newL]) carry' (by simp) (by simp at hZIdx ⊢; omega)
        hTlLt (by rw [hCarry'ToNat]; exact hCarry'Le) ?_
      simpa only [shrInner, List.append_assoc, List.singleton_append] using hPost

/-- `b191..b197` outer right-shift loop (`while (e2 < 0)`), matching `Base10e9Shr.shrLoop` and
    exiting to `bFloatE` (`b198`) with `e2 = 0#32` in `ab 1 + 4#64` and `BigBufOwnScaled`. -/
private theorem core_fp_shr_loop_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {w96 tLower : BitVec 32} {cntVal fAddr sPtr p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {rIdx dCap : Nat} {e2Init : BitVec 32} {F : SepProp}
    (hAb : printfCoreAbPred ab) (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hE2InitNeg : e2Init.toInt < 0) (hDCapGe2 : 2 ≤ dCap) (hDLe : dCap ≤ 1842) :
    ∀ (nVal aIdx zIdx : Nat) (e2Reg : BitVec 64) (e2 : BitVec 32) (limbs : List (BitVec 32)),
      e2Reg.truncate 32 = e2 →
      e2.toInt < 0 → -(2 ^ 30 : Int) ≤ e2.toInt → (-e2.toInt).toNat = nVal → 0 < nVal →
      LimbsLtBase limbs →
      (∃ hne : limbs ≠ [], 0 < (limbs.head hne).toNat) →
      rIdx ≤ aIdx → zIdx = aIdx + limbs.length → zIdx ≤ 1842 →
      (if tLower == 0x66#32 then rIdx + dCap ≤ 1842 ∧ aIdx < rIdx + dCap
       else 3 * aIdx + (2 - shrHeadBonus limbs) + (nVal + 8) / 9 + 3 * dCap ≤ 3 * 1842 + 2) →
      (let (aFin, lsFin) := shrLoop (tLower == 0x66#32) rIdx dCap nVal aIdx limbs
       (BigBufOwnScaled (ab 0 + 464#64) rIdx aFin (aFin + lsFin.length) lsFin e2Init ∗
        ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
       CoreFpWpBlk onExit symAddr sc vc ab post bFloatE
         (coreFpCalcEArgs w96 tLower cntVal fAddr sPtr
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aFin + lsFin.length))) (ab 0 + 7856#64) v8
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
           ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aFin)) p0Reg cntRem)) →
      (BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx limbs ∗
       ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
      CoreFpWpBlk onExit symAddr sc vc ab post 191
        (coreFpShrLoopArgs w96 tLower cntVal fAddr sPtr
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) (ab 0 + 7856#64) v8
          e2Reg (BitVec.ofNat 64 dCap)
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
          ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg cntRem) := by
  intro nVal
  induction nVal using Nat.strongRecOn with
  | ind nVal ih =>
    intro aIdx zIdx e2Reg e2 limbs hE2Reg hE2Neg hE2Ge hNegNat hNPos
      hLimbsLt hHeadPos hRLe hZIdx hZLe hCapBound hExit
    obtain ⟨hne, hHead⟩ := hHeadPos
    let shNat := min 9 nVal
    have hShPos : 1 ≤ shNat := by omega
    have hShLe : shNat ≤ 9 := Nat.min_le_left 9 nVal
    have hNegToNat : (-e2).toNat = nVal := by
      have hNegInt : (-e2).toInt = -e2.toInt := by
        rw [BitVec.toInt_neg_of_ne_intMin (by
          intro h; rw [h] at hE2Ge; simp [BitVec.toInt_intMin] at hE2Ge)]
      have hNegPos : 0 < (-e2).toInt := by omega
      have hNegLt := (-e2).toInt_lt
      rw [BitVec.toInt_eq_toNat_cond] at hNegPos hNegInt
      split at hNegPos <;> omega
    have hShSel : (if (9#32).ule (0#32 - e2) = true then 9#32 else -e2) = BitVec.ofNat 32 shNat := by
      rw [BitVec.zero_sub]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.ule, BitVec.toNat_ofNat, hNegToNat]
      by_cases h9 : 9 ≤ nVal
      · rw [decide_eq_true h9]; simp only [↓reduceIte, show shNat = 9 by omega]; decide
      · rw [decide_eq_false h9]; simp only [Bool.false_eq_true, ↓reduceIte, hNegToNat]
        rw [show shNat = nVal by omega, Nat.mod_eq_of_lt (by omega)]
    have hLenPos : 0 < limbs.length := List.length_pos_iff.mpr hne
    have hALe : aIdx ≤ 1843 := by omega
    -- Step `b191` (`a < z` since `limbs ≠ []`) → `b192` → `b193` (`core_fp_shr_inner_ok`).
    unfold CoreFpWpBlk coreFpShrLoopArgs
    prog_steps_block
    rw [hE2Reg, hShSel, big_addr_ule hAb0NoWrap hALe (by omega),
      decide_eq_false (by omega : ¬ (zIdx ≤ aIdx))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hMaskEq := bv32_shr_mask_eq shNat hShPos hShLe
    have hKEq := bv32_base_shr_eq shNat hShPos hShLe
    rw [hMaskEq, hKEq]
    have hDone0 : (ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx) =
        (ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx + ([] : List (BitVec 32)).length)) := by
      simp
    rw [← List.nil_append limbs, hDone0]
    refine core_fp_shr_inner_ok (onExit := onExit) (symAddr := symAddr) (sc := sc) (vc := vc)
      (ab := ab) (post := post) (w96 := w96) (tLower := tLower) (cntVal := cntVal)
      (fAddr := fAddr) (sPtr := sPtr) (fp := ab 0 + 7856#64) (p0Reg := p0Reg) (cntRem := cntRem)
      (v8 := v8) (dCap64 := BitVec.ofNat 64 dCap) (shNat := shNat) (rIdx := rIdx)
      (aIdx := aIdx) (zIdx := zIdx) (F := ptsToU32 (ab 1 + 4#64) .full e2 ∗ F)
      hAb0NoWrap hShPos hShLe (by omega) limbs [] 0#32 hne (by simpa using hZIdx)
      hLimbsLt (by simpa using Nat.div_le_self BASE (2 ^ shNat)) ?_
    simp only [List.nil_append]
    -- Now at `b194`: unpack `shrStep_inv`.
    let ls1 := (shrInner shNat 0#32 limbs).1
    let carry := (shrInner shNat 0#32 limbs).2
    have hLs1Len : ls1.length = limbs.length := shrInner_length shNat 0#32 limbs
    have hLs1Ne : ls1 ≠ [] := fun h => by rw [h] at hLs1Len; simp at hLs1Len; omega
    obtain ⟨h0, tl1, hLs1Cons⟩ : ∃ h0 tl1, ls1 = h0 :: tl1 := by
      cases h : ls1 with | nil => exact absurd h hLs1Ne | cons a b => exact ⟨a, b, rfl⟩
    let aIncNat : Nat := if h0 == 0#32 then 1 else 0
    let aIdx1 := aIdx + aIncNat
    let ls2 := if h0 == 0#32 then tl1 else h0 :: tl1
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let isF := (tLower == 0x66#32)
    let sIdx := if isF then rIdx else aIdx1
    let zIdx1 := aIdx1 + ls3.length
    let ls4 := if zIdx1 > sIdx + dCap then ls3.take (sIdx + dCap - aIdx1) else ls3
    have hStepInv := shrStep_inv (tLower == 0x66#32) rIdx dCap shNat aIdx limbs
      hDCapGe2 hShPos hShLe hRLe hLimbsLt hne hHead
    have hA1Match : (match (shrInner shNat 0#32 limbs).1 with
        | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx) = aIdx1 := by
      rw [show (shrInner shNat 0#32 limbs).1 = h0 :: tl1 from hLs1Cons]
      dsimp only [aIdx1, aIncNat]; split <;> simp
    have hLs2Match : (match (shrInner shNat 0#32 limbs).1 with
        | h :: tl => if h == 0#32 then tl else h :: tl | [] => []) = ls2 := by
      rw [show (shrInner shNat 0#32 limbs).1 = h0 :: tl1 from hLs1Cons]
    dsimp only at hStepInv
    rw [hA1Match, hLs2Match] at hStepInv
    change aIdx ≤ aIdx1 ∧ aIdx1 ≤ aIdx + 1 ∧ LimbsLtBase ls1 ∧ LimbsLtBase ls3 ∧ LimbsLtBase ls4 ∧
      (∃ hne3 : ls3 ≠ [], 0 < (ls3.head hne3).toNat) ∧ zIdx1 ≤ aIdx + limbs.length + 1 ∧
      (aIdx1 < sIdx + dCap → ls4 ≠ []) ∧
      (∀ hne4 : ls4 ≠ [],
        0 < (ls4.head hne4).toNat ∧
        3 * aIdx1 + (2 - shrHeadBonus ls4) ≤ 3 * aIdx + (2 - shrHeadBonus limbs) + 1) at hStepInv
    rcases hStepInv with ⟨_, _, hLs1Lt, hLs3Lt, hLs4Lt, ⟨hne3, hHead3⟩, hZ1Le, hLs4NeOfLt, hLs4Pot⟩
    have hShrLoopStep : shrLoop isF rIdx dCap nVal aIdx limbs =
        shrLoop isF rIdx dCap (nVal - shNat) aIdx1 ls4 := by
      cases hn : nVal with
      | zero => omega
      | succ n' =>
        rw [shrLoop_succ_step]
        dsimp only
        have hSh' : min 9 (n' + 1) = shNat := by rw [← hn]
        rw [hSh', hA1Match, hLs2Match]
    -- Shared continuation from `b197` given `BigBufOwn ... aIdx zIdxRaw lsRaw` (before pop-front & truncate).
    have hAt197 : ∀ (zIdxRaw : Nat) (lsRaw : List (BitVec 32)),
        lsRaw = (if carry != 0#32 then (h0 :: tl1) ++ [carry] else h0 :: tl1) →
        zIdxRaw = aIdx + lsRaw.length → zIdxRaw ≤ 1843 →
        (BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdxRaw lsRaw ∗
         ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post 197
          (coreFpShrStepArgs w96 tLower cntVal fAddr sPtr
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdxRaw)) (ab 0 + 7856#64) v8
            (BitVec.ofNat 64 dCap)
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg
            (BitVec.ofNat 32 shNat) (BitVec.ofNat 64 (4 * aIncNat)) cntRem) := by
      intro zIdxRaw lsRaw hLsRaw hZRaw hZRawLe
      have hZRawEq : zIdxRaw = zIdx1 := by
        dsimp only [zIdx1, aIdx1, aIncNat, ls3, ls2]
        rw [hZRaw, hLsRaw]
        by_cases hc : (carry != 0#32) = true <;> by_cases hz : (h0 == 0#32) = true <;>
          simp [hc, hz] <;> omega
      -- Step 1: pop leading zero if `h0 = 0#32` (`BigBufOwn` → `|==> BigBufOwn ... aIdx1 zIdx1 ls3`).
      have hPopFront :
          BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdxRaw lsRaw ⊢
          |==> BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdxRaw ls3 := by
        by_cases hz : h0 = 0#32
        · have hBeq : (h0 == 0#32) = true := beq_iff_eq.mpr hz
          have hRawCons : lsRaw = 0#32 :: ls3 := by
            rw [hLsRaw]; dsimp only [ls3, ls2]; rw [hBeq, hz]
            by_cases hc : (carry != 0#32) = true <;> simp [hc]
          rw [hRawCons, show aIdx1 = aIdx + 1 by simp [aIdx1, aIncNat, hBeq]]
          exact bigBufOwn_pop_front_zero _ _ _ _ _ hne3
        · have hBeq : (h0 == 0#32) = false := beq_eq_false_iff_ne.mpr hz
          have hRawEq : lsRaw = ls3 := by
            rw [hLsRaw]; dsimp only [ls3, ls2]; rw [hBeq]
            by_cases hc : (carry != 0#32) = true <;> simp [hc]
          rw [hRawEq, show aIdx1 = aIdx by simp [aIdx1, aIncNat, hBeq]]
          exact bupd_intro _
      have hALeZRaw : aIdx1 ≤ zIdxRaw := by omega
      -- Step 2: branch on `aIdx1 < sIdx + dCap` (normal) vs `aIdx1 = rIdx + dCap` (`%f` underflow sentinel).
      by_cases hLtCap : aIdx1 < sIdx + dCap
      · have hLs4Ne : ls4 ≠ [] := hLs4NeOfLt hLtCap
        have hLs4Spec := hLs4Pot hLs4Ne
        let zIdx2 := if sIdx + dCap < zIdxRaw then sIdx + dCap else zIdxRaw
        have hZ2Eq : zIdx2 = aIdx1 + ls4.length := by
          dsimp only [zIdx2, ls4]
          rw [hZRawEq]
          by_cases hgt : sIdx + dCap < zIdx1
          · simp only [hgt, ↓reduceIte, List.length_take]
            dsimp only [zIdx1] at hgt; omega
          · simp only [hgt, ↓reduceIte]; rfl
        have hTruncBupd :
            BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdxRaw ls3 ⊢
            |==> BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 := by
          by_cases hgt : sIdx + dCap < zIdxRaw
          · have hgt1 : zIdx1 > sIdx + dCap := by omega
            have hLs4Eq : ls4 = ls3.take (sIdx + dCap - aIdx1) := by simp [ls4, hgt1]
            have hZ2Eq' : zIdx2 = sIdx + dCap := by simp [zIdx2, hgt]
            rw [hZ2Eq', hLs4Eq]
            exact bigBufOwn_truncate _ _ _ _ _ _ hLtCap (by omega)
          · have hgt1 : ¬ (zIdx1 > sIdx + dCap) := by omega
            have hLs4Eq : ls4 = ls3 := by simp [ls4, hgt1]
            have hZ2Eq' : zIdx2 = zIdxRaw := by simp [zIdx2, hgt]
            rw [hZ2Eq', hLs4Eq]; exact bupd_intro _
        have hPopTrunc :
            BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdxRaw lsRaw ⊢
            |==> BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 := by
          rw [← bupd_trans (BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4)]
          exact Entails.trans hPopFront (bupd_mono hTruncBupd)
        have hPrep :
            (BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdxRaw lsRaw ∗
             ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
            |==> (ptsToU32 (ab 1 + 4#64) .full e2 ∗
              (BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 ∗ F)) := by
          refine Entails.trans (sepConj_mono hPopTrunc (Entails.refl _)) ?_
          exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
        refine Entails.trans hPrep ?_
        refine core_fp_shr_step_ok (aIncNat := aIncNat) (shNat := shNat) hAb hE2Neg hE2Ge hNegNat
          rfl hNPos (by omega) hALeZRaw hZRawLe (by omega) (by dsimp only [aIncNat]; split <;> omega) ?_ ?_
        · intro hRem
          dsimp only
          have hE2'Int : (e2 + BitVec.ofNat 32 shNat).toInt = e2.toInt + (shNat : Int) :=
            bv32_toInt_add_small hE2Neg hE2Ge (by omega) (by omega)
          have hStepsEq : (nVal - shNat + 8) / 9 + 1 = (nVal + 8) / 9 := by
            dsimp only [shNat]; omega
          have hCapNext :
              if tLower == 0x66#32 then rIdx + dCap ≤ 1842 ∧ aIdx1 < rIdx + dCap
              else 3 * aIdx1 + (2 - shrHeadBonus ls4) + (nVal - shNat + 8) / 9 + 3 * dCap ≤ 3 * 1842 + 2 := by
            by_cases hf : (tLower == 0x66#32) = true
            · simp only [hf, ↓reduceIte] at hCapBound ⊢
              exact ⟨hCapBound.1, by simpa [sIdx, isF, hf] using hLtCap⟩
            · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hCapBound ⊢
              have hPot : 3 * aIdx1 + (2 - shrHeadBonus ls4) ≤ 3 * aIdx + (2 - shrHeadBonus limbs) + 1 :=
                hLs4Spec.2
              omega
          have hZ2Le1842 : zIdx2 ≤ 1842 := by
            by_cases hgt : sIdx + dCap < zIdxRaw
            · simp only [zIdx2, hgt, ↓reduceIte]
              by_cases hf : (tLower == 0x66#32) = true
              · simp only [sIdx, isF, hf, ↓reduceIte]; simp only [hf, ↓reduceIte] at hCapBound; omega
              · simp only [sIdx, isF, hf, Bool.false_eq_true, ↓reduceIte]
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hCapNext
                have := shrHeadBonus_le2 ls4; omega
            · simp only [zIdx2, hgt, ↓reduceIte]
              by_cases hf : (tLower == 0x66#32) = true
              · simp only [sIdx, isF, hf, ↓reduceIte] at hgt; simp only [hf, ↓reduceIte] at hCapBound; omega
              · simp only [sIdx, isF, hf, Bool.false_eq_true, ↓reduceIte] at hgt
                simp only [hf, Bool.false_eq_true, ↓reduceIte] at hCapNext
                have := shrHeadBonus_le2 ls4; omega
          refine Entails.trans (by sep_perm :
              ptsToU32 (ab 1 + 4#64) .full (e2 + BitVec.ofNat 32 shNat) ∗
                (BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 ∗ F) ⊢
              BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 ∗
                ptsToU32 (ab 1 + 4#64) .full (e2 + BitVec.ofNat 32 shNat) ∗ F) ?_
          exact ih (nVal - shNat) (by omega) aIdx1 zIdx2 ((e2 + BitVec.ofNat 32 shNat).zeroExtend 64)
            (e2 + BitVec.ofNat 32 shNat) ls4 (by bv_omega) (by omega) (by omega) (by omega) hRem
            hLs4Lt ⟨hLs4Ne, hLs4Spec.1⟩ (by omega) hZ2Eq hZ2Le1842 hCapNext
            (by rw [← hShrLoopStep]; exact hExit)
        · intro hRem0
          dsimp only
          have hFinEq : shrLoop (tLower == 0x66#32) rIdx dCap nVal aIdx limbs = (aIdx1, ls4) := by
            rw [hShrLoopStep, hRem0, shrLoop]
          have hScaled :
              BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 ⊢
              BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 e2Init :=
            bigBufOwnScaled_of_bigBufOwn _ _ _ _ _ _ (fun ⟨h, _⟩ => hLs4Ne h)
              (by dsimp only [zIdx2]; split <;> omega) (by
                intro hLe hne
                have : 0 < ls4.length := List.length_pos_iff.mpr hne
                omega)
          rw [hFinEq] at hExit; dsimp only at hExit
          rw [← hZ2Eq] at hExit
          refine Entails.trans (by sep_perm :
              ptsToU32 (ab 1 + 4#64) .full 0#32 ∗
                (BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 ∗ F) ⊢
              BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdx2 ls4 ∗
                (ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F)) ?_
          exact Entails.trans (sepConj_mono hScaled (Entails.refl _)) hExit
      · -- `%f` underflow case: `aIdx1 = rIdx + dCap`, `ls4 = []`, transition to `BigBufOwnEmptySentinel`.
        have hIsF : (tLower == 0x66#32) = true := by
          by_cases hf : (tLower == 0x66#32) = true
          · exact hf
          · exfalso; dsimp only [sIdx, isF] at hLtCap; simp only [hf, Bool.false_eq_true, ↓reduceIte] at hLtCap; omega
        have hA1EqCap : aIdx1 = rIdx + dCap := by
          simp only [hIsF, ↓reduceIte] at hCapBound
          dsimp only [sIdx, isF] at hLtCap; simp only [hIsF, ↓reduceIte] at hLtCap
          dsimp only [aIdx1, aIncNat] at hLtCap ⊢
          by_cases hz : (h0 == 0#32) = true <;> simp only [hz, ↓reduceIte, Bool.false_eq_true] at hLtCap ⊢ <;> omega
        obtain ⟨sent, ls3Tl, hLs3Cons⟩ : ∃ sent ls3Tl, ls3 = sent :: ls3Tl := by
          cases h : ls3 with | nil => exact absurd h hne3 | cons a b => exact ⟨a, b, rfl⟩
        have hSentNe : sent ≠ 0#32 := by
          have hPos : 0 < sent.toNat := by simpa [hLs3Cons] using hHead3
          intro hz; rw [hz] at hPos; simp at hPos
        have hZ1GtCap : sIdx + dCap < zIdxRaw := by
          have : sIdx = rIdx := by simp [sIdx, isF, hIsF]
          rw [hZRawEq]; dsimp only [zIdx1]; rw [hLs3Cons]; simp; omega
        have hLs4Nil : ls4 = [] := by
          dsimp only [ls4]
          have hgt : zIdx1 > sIdx + dCap := by omega
          have hsub : sIdx + dCap - aIdx1 = 0 := by
            have : sIdx = rIdx := by simp [sIdx, isF, hIsF]
            omega
          simp [hgt, hsub]
        have hTruncSent :
            BigBufOwn (ab 0 + 464#64) rIdx aIdx1 zIdxRaw ls3 ⊢
            |==> BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent := by
          rw [hLs3Cons]
          exact bigBufOwn_truncate_to_sentinel _ _ _ _ _ _ (by omega)
            (by rw [hZRawEq]; dsimp only [zIdx1]; rw [hLs3Cons]) (by omega)
        have hPopSent :
            BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdxRaw lsRaw ⊢
            |==> BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent := by
          rw [← bupd_trans (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent)]
          exact Entails.trans hPopFront (bupd_mono hTruncSent)
        have hPrep :
            (BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdxRaw lsRaw ∗
             ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
            |==> (ptsToU32 (ab 1 + 4#64) .full e2 ∗
              (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent ∗ F)) := by
          refine Entails.trans (sepConj_mono hPopSent (Entails.refl _)) ?_
          exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
        refine Entails.trans hPrep ?_
        refine core_fp_shr_step_ok (aIncNat := aIncNat) (shNat := shNat) hAb hE2Neg hE2Ge hNegNat
          rfl hNPos (by omega) hALeZRaw hZRawLe (by omega) (by dsimp only [aIncNat]; split <;> omega) ?_ ?_
        · intro hRem
          dsimp only
          have hSCapEq : (if (tLower == 102#32) = true then rIdx else aIdx1) + dCap = aIdx1 := by
            change sIdx + dCap = aIdx1; simp [sIdx, isF, hIsF, hA1EqCap]
          have hGtA1 : aIdx1 < zIdxRaw := by
            have hGt' : (if (tLower == 102#32) = true then rIdx else aIdx1) + dCap < zIdxRaw := by
              simpa [sIdx, isF] using hZ1GtCap
            rwa [hSCapEq] at hGt'
          have hZ2Eq : (if (if (tLower == 102#32) = true then rIdx else aIdx1) + dCap < zIdxRaw
                then (if (tLower == 102#32) = true then rIdx else aIdx1) + dCap else zIdxRaw) = aIdx1 := by
            rw [hSCapEq]; simp only [hGtA1, ↓reduceIte]
          rw [hZ2Eq]
          have hE2'Int : (e2 + BitVec.ofNat 32 shNat).toInt = e2.toInt + (shNat : Int) :=
            bv32_toInt_add_small hE2Neg hE2Ge (by omega) (by omega)
          have hFinEq : shrLoop (tLower == 0x66#32) rIdx dCap nVal aIdx limbs = (aIdx1, []) := by
            rw [hShrLoopStep, hLs4Nil, shrLoop_nil]
          rw [hFinEq] at hExit; dsimp only at hExit
          have hScaledIntro :
              (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent ∗
               ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
              (BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx1 (aIdx1 + ([] : List (BitVec 32)).length) [] e2Init ∗
               ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) := by
            unfold BigBufOwnScaled
            simp only [hE2InitNeg, and_self, ↓reduceIte]
            exact sepConj_mono
              (Entails.trans (pure_sepConj_intro_left hSentNe (Entails.refl _))
                (sepExists_intro (fun s => ⌜s ≠ 0#32⌝ ∗ BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 s) sent))
              (Entails.refl _)
          refine Entails.trans (by sep_perm :
              ptsToU32 (ab 1 + 4#64) .full (e2 + BitVec.ofNat 32 shNat) ∗
                (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent ∗ F) ⊢
              BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent ∗
                ptsToU32 (ab 1 + 4#64) .full (e2 + BitVec.ofNat 32 shNat) ∗ F) ?_
          exact core_fp_shr_empty_loop_ok hAb hAb0NoWrap hSentNe (by omega) (by
            simp only [hIsF, ↓reduceIte] at hCapBound; omega) (by omega) (by omega)
            (nVal - shNat) ((e2 + BitVec.ofNat 32 shNat).zeroExtend 64)
            (e2 + BitVec.ofNat 32 shNat) (by bv_omega) (by omega) (by omega) (by omega) hRem
            (Entails.trans hScaledIntro (by simpa using hExit))
        · intro hRem0
          dsimp only
          have hSCapEq : (if (tLower == 102#32) = true then rIdx else aIdx1) + dCap = aIdx1 := by
            change sIdx + dCap = aIdx1; simp [sIdx, isF, hIsF, hA1EqCap]
          have hGtA1 : aIdx1 < zIdxRaw := by
            have hGt' : (if (tLower == 102#32) = true then rIdx else aIdx1) + dCap < zIdxRaw := by
              simpa [sIdx, isF] using hZ1GtCap
            rwa [hSCapEq] at hGt'
          have hZ2Eq : (if (if (tLower == 102#32) = true then rIdx else aIdx1) + dCap < zIdxRaw
                then (if (tLower == 102#32) = true then rIdx else aIdx1) + dCap else zIdxRaw) = aIdx1 := by
            rw [hSCapEq]; simp only [hGtA1, ↓reduceIte]
          rw [hZ2Eq]
          have hFinEq : shrLoop (tLower == 0x66#32) rIdx dCap nVal aIdx limbs = (aIdx1, []) := by
            rw [hShrLoopStep, hLs4Nil, hRem0, shrLoop]
          rw [hFinEq] at hExit; dsimp only at hExit
          have hScaledIntro :
              (ptsToU32 (ab 1 + 4#64) .full 0#32 ∗
               (BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent ∗ F)) ⊢
              (BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx1 (aIdx1 + ([] : List (BitVec 32)).length) [] e2Init ∗
               ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) := by
            unfold BigBufOwnScaled
            simp only [hE2InitNeg, and_self, ↓reduceIte]
            refine Entails.trans (by sep_perm :
                _ ⊢ BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 sent ∗
                  (ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F)) ?_
            exact sepConj_mono
              (Entails.trans (pure_sepConj_intro_left hSentNe (Entails.refl _))
                (sepExists_intro (fun s => ⌜s ≠ 0#32⌝ ∗ BigBufOwnEmptySentinel (ab 0 + 464#64) rIdx aIdx1 s) sent))
              (Entails.refl _)
          exact Entails.trans hScaledIntro (by simpa using hExit)
    -- Now step `b194` (load `*a = h0`, compute `aInc`, branch on `carry == 0#32`).
    change BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx ls1 ∗ ptsToU32 (ab 1 + 4#64) .full e2 ∗ F ⊢ _
    rw [hLs1Cons]
    have hFocus0 := bigBufOwn_focus_limb (ab 0 + 464#64) rIdx aIdx zIdx (h0 :: tl1) 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hFocus0
    have hSet0 : (h0 :: tl1).set 0 h0 = h0 :: tl1 := rfl
    refine Entails.trans (sepConj_mono hFocus0 (Entails.refl _)) ?_
    rw [sepConj_assoc]
    unfold CoreFpWpBlk
    prog_enter; prog_load; prog_pure_n 7
    have hReassemble0 :
        (ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full h0 ∗
         (∀ₛ w, ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full w -∗
            BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx ((h0 :: tl1).set 0 w)) ∗
         ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
        (BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx (h0 :: tl1) ∗
         ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) := by
      have h := sep_apply_u32_wand
        (P := fun w => ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) .full w)
        (Q := fun w => BigBufOwn (ab 0 + 464#64) rIdx aIdx zIdx ((h0 :: tl1).set 0 w))
        (F := ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) h0
      rwa [hSet0] at h
    refine Entails.trans hReassemble0 ?_
    have hAIncEq : (if (h0 == 0#32) = true then 4#64 else 0#64) = BitVec.ofNat 64 (4 * aIncNat) := by
      dsimp only [aIncNat]; by_cases hz : (h0 == 0#32) = true <;> simp [hz]
    rw [hAIncEq]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq
      (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      (cond := (carry == 0#32)) (inst := inferInstance)
      (tVals := coreFpShrStepArgs w96 tLower cntVal fAddr sPtr
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) (ab 0 + 7856#64) v8
        (BitVec.ofNat 64 dCap)
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)) p0Reg
        (BitVec.ofNat 32 shNat) (BitVec.ofNat 64 (4 * aIncNat)) cntRem)
      (fVals := [Val.int .w64 (w96.zeroExtend 64), Val.int .w64 (tLower.zeroExtend 64),
        Val.int .w64 cntVal, Val.int .w64 fAddr, Val.int .w64 sPtr,
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)),
        Val.int .w64 (ab 0 + 7856#64), Val.v128 v8, Val.int .w64 (BitVec.ofNat 64 dCap),
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)),
        Val.int .w64 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx)),
        Val.int .w64 p0Reg, Val.int .w64 ((BitVec.ofNat 32 shNat).zeroExtend 64),
        Val.int .w64 (carry.zeroExtend 64),
        Val.int .w64 9#64, Val.int .w64 1000000000#64, Val.int .w64 4#64,
        Val.int .w64 (BitVec.ofNat 64 (4 * aIncNat)), Val.int .w64 cntRem, Val.v128 fpV3Const])
      rfl rfl rfl rfl rfl ?_
    by_cases hc : carry = 0#32
    · have hBeq : (carry == 0#32) = true := beq_iff_eq.mpr hc
      have hBne : (carry != 0#32) = false := by rw [hc]; rfl
      rw [hBeq]; simp only [↓reduceIte]
      exact hAt197 zIdx (h0 :: tl1) (by simp [hBne]) (by rw [← hLs1Cons, hLs1Len]; exact hZIdx) (by omega)
    · have hBeq : (carry == 0#32) = false := beq_eq_false_iff_ne.mpr hc
      have hBne : (carry != 0#32) = true := bne_iff_ne.mpr hc
      rw [hBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- `b195`: push `carry` to `big[zIdx]` and advance `zPtr` to `zIdx + 1`.
      have hPush := bigBufOwn_push_back_ne (ab 0 + 464#64) rIdx aIdx zIdx (h0 :: tl1)
        (by omega) (by omega)
      refine Entails.trans (sepConj_mono hPush (Entails.refl _)) ?_
      rw [sepConj_assoc]
      prog_enter; prog_pure_n 3; prog_store; prog_term
      have hReassemblePush := sep_apply_u32_wand
        (P := fun w => ptsToU32 ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)) .full w)
        (Q := fun w => BigBufOwn (ab 0 + 464#64) rIdx aIdx (zIdx + 1) ((h0 :: tl1) ++ [w]))
        (F := ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) carry
      refine Entails.trans hReassemblePush ?_
      rw [big_addr_add4 (ab 0 + 464#64)]
      exact hAt197 (zIdx + 1) ((h0 :: tl1) ++ [carry]) (by simp [hBne])
        (by simp; rw [← List.length_cons, ← hLs1Cons, hLs1Len]; omega) (by omega)

/-! ## 6. Top-Level Phase 3 Entry (`bFloatAfterExtract = 169` → `bFloatRoundCheck = 204`) -/

/-- Whenever `tLower ≠ 0x66#32` (`%e`/`%E`/`%g`/`%G`) and `limbs` starts with a positive limb,
    `fmtFpScaleModel` yields a non-empty scaled limb list. -/
public theorem fmtFpScaleModel_nonempty_of_ne_f (rIdx p0 : Nat) (e2 tLower : BitVec 32)
    (limbs : List (BitVec 32))
    (hLimbsLt : LimbsLtBase limbs) (hne : limbs ≠ []) (hhead : 0 < (limbs.head hne).toNat)
    (hNeF : tLower ≠ 0x66#32) (hShlRoom : 0 < e2.toInt → (e2.toInt.toNat + 28) / 29 ≤ rIdx) :
    (fmtFpScaleModel rIdx p0 e2 tLower limbs).2.1 ≠ [] := by
  unfold fmtFpScaleModel
  dsimp only
  by_cases hPos : e2.toInt > 0
  · have hNeg : ¬ (e2.toInt < 0) := by omega
    simp only [hPos, hNeg, ↓reduceIte]
    have hSpec := shlLoop_spec e2.toInt.toNat rIdx limbs hLimbsLt (hShlRoom hPos) hne hhead
    exact hSpec.2.2.2.1.1
  · by_cases hNeg : e2.toInt < 0
    · have hIsF : (tLower == 0x66#32) = false := beq_eq_false_iff_ne.mpr hNeF
      simp only [hPos, hNeg, hIsF, ↓reduceIte]
      have hSpec := shrLoop_nonF_spec rIdx ((p0 + 45) / 9 + 1) (by omega)
        (-e2.toInt).toNat rIdx limbs hLimbsLt hne hhead
      exact hSpec.2.2.2.1.1
    · simp only [hPos, hNeg, ↓reduceIte]; exact hne

/-- General Phase 3 theorem (`bFloatAfterExtract = 169` → `bFloatRoundCheck = 204`), covering all
    paths (`e2 > 0` left-shift, `e2 = 0` pass-through, `e2 < 0` right-shift including `%f`
    underflow to `BigBufOwnEmptySentinel`) and matching `fmtFpScaleModel` (`shlLoop` / `shrLoop` /
    `fmtFpCalcE`). -/
public theorem core_fp_scale_any_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cntVal fAddr sPtr e2Reg p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {w96 tLower e2 : BitVec 32} {rIdx zIdx p0 : Nat} {limbs : List (BitVec 32)} {F : SepProp}
    (hAb : printfCoreAbPred ab) (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hE2Reg : e2Reg.truncate 32 = e2) (hP0Reg : p0Reg.truncate 32 = BitVec.ofNat 32 p0)
    (hP0Lt : p0 + 45 < 2 ^ 31)
    (hLimbsLt : LimbsLtBase limbs)
    (hZIdx : zIdx = rIdx + limbs.length) (hRLe : rIdx ≤ 1842) (hZLe : zIdx ≤ 1842)
    (hShlRoom : 0 < e2.toInt → (e2.toInt.toNat + 28) / 29 ≤ rIdx)
    (hShrRoom : e2.toInt < 0 →
      -(2 ^ 30 : Int) ≤ e2.toInt ∧
      (∃ hne : limbs ≠ [], 0 < (limbs.head hne).toNat) ∧
      (if tLower == 0x66#32 then rIdx + ((p0 + 45) / 9 + 1) ≤ 1842
       else rIdx + (((-e2.toInt).toNat + 8) / 9 + 2) / 3 + ((p0 + 45) / 9 + 1) ≤ 1842))
    (hRound :
      let (aIdx', limbs', e0) := fmtFpScaleModel rIdx p0 e2 tLower limbs
      ∀ e0Reg : BitVec 64, e0Reg.truncate 32 = BitVec.ofInt 32 e0 →
        LimbsLtBase limbs' →
        (BigBufOwnScaled (ab 0 + 464#64) rIdx aIdx' (aIdx' + limbs'.length) limbs' e2 ∗
         ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU32 (ab 0 + 96#64) .full w96 ∗
         ptsToU32 (ab 0 + 108#64) .full tLower ∗
         ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
         ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundCheck
          (coreFpRoundCheckArgs w96 tLower cntVal fAddr sPtr
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx' + limbs'.length)))
            (ab 0 + 7856#64) v8
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx')) p0Reg cntRem e0Reg)) :
    (BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗
     ptsToU32 (ab 0 + 96#64) .full w96 ∗
     ptsToU32 (ab 0 + 108#64) .full tLower ∗
     ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
     ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract
      (coreFpAfterExtractArgs cntVal fAddr sPtr (BitVec.ofNat 64 (4 * rIdx)) (ab 0 + 7856#64) v8
        e2Reg ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) p0Reg cntRem
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))) := by
  let FRest :=
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
    ptsToU32 (ab 0 + 96#64) .full w96 ∗
    ptsToU32 (ab 0 + 108#64) .full tLower ∗
    ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗ F
  -- Step `b169`: store `rOff` to `ab 0 + 56#64` and branch on `e2 < 1` (`e2.toInt ≤ 0`).
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (ab 0 + 56#64) 8 ∗
        (ptsToU32 (ab 0 + 96#64) .full w96 ∗
         ptsToU32 (ab 0 + 108#64) .full tLower ∗
         ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
         BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
         ptsToU32 (ab 1 + 4#64) .full e2 ∗ F)) ?_
  unfold CoreFpWpBlk coreFpAfterExtractArgs
  prog_enter; prog_pure_n 5; prog_store; prog_pure_n 4
  dsimp only [wpOps]
  rw [hE2Reg]
  have hLt1 : e2.slt 1#32 = decide (e2.toInt ≤ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.slt_iff_toInt_lt, decide_eq_true_iff]
    have h1 : (1#32 : BitVec 32).toInt = 1 := by decide
    rw [h1]; omega
  refine wpTerm_condBr_erased_eq
    (A := progArch arm64V4Arch .erased printfCoreProg (printfCoreFpEnvCtx symAddr sc vc)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (cond := e2.slt 1#32) (inst := inferInstance)
    (tVals := coreFpAfterExtractArgs cntVal fAddr sPtr (BitVec.ofNat 64 (4 * rIdx)) (ab 0 + 7856#64) v8
      e2Reg ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) p0Reg cntRem
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)))
    (fVals := coreFpAfterExtractArgs cntVal fAddr sPtr (BitVec.ofNat 64 (4 * rIdx)) (ab 0 + 7856#64) v8
      e2Reg ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) p0Reg cntRem
      ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx)))
    rfl rfl rfl rfl rfl ?_
  rw [hLt1]
  by_cases hLe0 : e2.toInt ≤ 0
  · -- `e2 ≤ 0`: step `b188` (`0xc70`) loading `w96` and `tLower`, then `b189` (`tbz w19, #31`).
    rw [decide_eq_true hLe0]; simp only [↓reduceIte]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU32 (ab 0 + 96#64) .full w96 ∗
          ptsToU32 (ab 0 + 108#64) .full tLower ∗
          (ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
           BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
           ptsToU32 (ab 1 + 4#64) .full e2 ∗
           ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗ F)) ?_
    prog_enter; prog_pure_n 4; prog_load; prog_pure_n 2
    refine Entails.trans (by sep_perm) ?_
    prog_load; prog_pure_n 5; prog_term
    -- Now at `b189`: `tbz w19, #31, b198`.
    prog_steps_block
    rw [bv64_e2_bit31_eq_zero, hE2Reg]
    by_cases hNeg : e2.toInt < 0
    · -- `e2 < 0`: `b190` → `core_fp_shr_loop_ok` → `core_fp_calc_e_ok` → `b204`.
      rw [decide_eq_false (by omega : ¬ (0 ≤ e2.toInt))]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
            (BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
             ptsToU32 (ab 1 + 4#64) .full e2 ∗
             ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU32 (ab 0 + 96#64) .full w96 ∗
             ptsToU32 (ab 0 + 108#64) .full tLower ∗ F)) ?_
      prog_enter; prog_pure_n 5; prog_load; prog_pure_n 14; prog_term
      have hDCapEq :
          (((BitVec.ofNat 32 p0 + 45#32).zeroExtend 64 * 954437177#64) >>> 33).truncate 32 + 1#32 =
          BitVec.ofNat 32 ((p0 + 45) / 9 + 1) := by
        have hAdd : BitVec.ofNat 32 p0 + 45#32 = BitVec.ofNat 32 (p0 + 45) := by
          rw [show (45#32 : BitVec 32) = BitVec.ofNat 32 45 from rfl, ← BitVec.ofNat_add]
        rw [hAdd, show (954437177#64 : BitVec 64) = (954437177#32).zeroExtend 64 from rfl]
        exact umull_magic9_div (p0 + 45) (by omega)
      rcases hShrRoom hNeg with ⟨hE2Ge, hHeadPos, hShrCap⟩
      let dCap := (p0 + 45) / 9 + 1
      have hDCapLe1842 : dCap ≤ 1842 := by
        dsimp only [dCap]
        by_cases hf : (tLower == 0x66#32) = true
        · simp only [hf, ↓reduceIte] at hShrCap; omega
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hShrCap; omega
      have hDCapZext : (BitVec.ofNat 32 dCap).zeroExtend 64 = BitVec.ofNat 64 dCap := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hP0Reg, hDCapEq, hDCapZext]
      have hCapInit :
          if tLower == 0x66#32 then rIdx + dCap ≤ 1842 ∧ rIdx < rIdx + dCap
          else 3 * rIdx + (2 - shrHeadBonus limbs) + ((-e2.toInt).toNat + 8) / 9 + 3 * dCap ≤ 3 * 1842 + 2 := by
        by_cases hf : (tLower == 0x66#32) = true
        · simp only [hf, ↓reduceIte] at hShrCap ⊢; exact ⟨hShrCap, by dsimp only [dCap]; omega⟩
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hShrCap ⊢
          have := shrHeadBonus_le2 limbs; omega
      refine Entails.trans (by
          dsimp only [FRest]; sep_perm :
          ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
            (BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
             ptsToU32 (ab 1 + 4#64) .full e2 ∗
             ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU32 (ab 0 + 96#64) .full w96 ∗
             ptsToU32 (ab 0 + 108#64) .full tLower ∗ F) ⊢
          BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗ ptsToU32 (ab 1 + 4#64) .full e2 ∗ FRest) ?_
      refine core_fp_shr_loop_ok (dCap := dCap) (e2Init := e2) hAb hAb0NoWrap hNeg
        (by dsimp only [dCap]; omega) hDCapLe1842
        (-e2.toInt).toNat rIdx zIdx e2Reg e2 limbs hE2Reg hNeg hE2Ge rfl (by omega)
        hLimbsLt hHeadPos (Nat.le_refl _) hZIdx hZLe hCapInit ?_
      -- Pure post-`shrLoop` bounds (`LimbsLtBase`, `aFin ≤ 1842`, `aFin + lsFin.length ≤ 1842`).
      have hShrInv :
          ∀ (m a : Nat) (ls : List (BitVec 32)),
            LimbsLtBase ls → (∃ hne : ls ≠ [], 0 < (ls.head hne).toNat) →
            rIdx ≤ a → a + ls.length ≤ 1842 →
            (if tLower == 0x66#32 then rIdx + dCap ≤ 1842 ∧ a < rIdx + dCap
             else 3 * a + (2 - shrHeadBonus ls) + (m + 8) / 9 + 3 * dCap ≤ 3 * 1842 + 2) →
            let res := shrLoop (tLower == 0x66#32) rIdx dCap m a ls
            LimbsLtBase res.2 ∧ res.1 ≤ 1842 ∧ res.1 + res.2.length ≤ 1842 := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro a ls hlt hhd hrl hzl hcb
          cases m with
          | zero => rw [shrLoop]; exact ⟨hlt, by omega, hzl⟩
          | succ m' =>
            obtain ⟨hne, hhead⟩ := hhd
            let sh := min 9 (m' + 1)
            let ls1 := (shrInner sh 0#32 ls).1
            let carry := (shrInner sh 0#32 ls).2
            let a1 := match ls1 with | h :: _ => if h == 0#32 then a + 1 else a | [] => a
            let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
            let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
            let s := if tLower == 0x66#32 then rIdx else a1
            let ls4 := if a1 + ls3.length > s + dCap then ls3.take (s + dCap - a1) else ls3
            have hinv := shrStep_inv (tLower == 0x66#32) rIdx dCap sh a ls
              (by dsimp only [dCap]; omega) (by omega) (Nat.min_le_left 9 _) hrl hlt hne hhead
            change a ≤ a1 ∧ a1 ≤ a + 1 ∧ LimbsLtBase ls1 ∧ LimbsLtBase ls3 ∧ LimbsLtBase ls4 ∧
              (∃ hne3 : ls3 ≠ [], 0 < (ls3.head hne3).toNat) ∧ a1 + ls3.length ≤ a + ls.length + 1 ∧
              (a1 < s + dCap → ls4 ≠ []) ∧
              (∀ hne4 : ls4 ≠ [],
                0 < (ls4.head hne4).toNat ∧
                3 * a1 + (2 - shrHeadBonus ls4) ≤ 3 * a + (2 - shrHeadBonus ls) + 1) at hinv
            rcases hinv with ⟨ha1ge, ha1le, _, _, hlt4, ⟨hne3, _⟩, _, hne4Of, hpot4⟩
            have hStepEq : shrLoop (tLower == 0x66#32) rIdx dCap (m' + 1) a ls =
                shrLoop (tLower == 0x66#32) rIdx dCap (m' + 1 - sh) a1 ls4 :=
              shrLoop_succ_step (tLower == 0x66#32) rIdx dCap m' a ls
            rw [hStepEq]
            by_cases hLt : a1 < s + dCap
            · have hne4 : ls4 ≠ [] := hne4Of hLt
              have hsp4 := hpot4 hne4
              have hStepsEq : (m' + 1 - sh + 8) / 9 + 1 = (m' + 1 + 8) / 9 := by dsimp only [sh]; omega
              have hcb' :
                  if tLower == 0x66#32 then rIdx + dCap ≤ 1842 ∧ a1 < rIdx + dCap
                  else 3 * a1 + (2 - shrHeadBonus ls4) + (m' + 1 - sh + 8) / 9 + 3 * dCap ≤ 3 * 1842 + 2 := by
                by_cases hf : (tLower == 0x66#32) = true
                · simp only [hf, ↓reduceIte] at hcb ⊢; exact ⟨hcb.1, by simpa [s, hf] using hLt⟩
                · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcb ⊢; omega
              have hz4Le : a1 + ls4.length ≤ 1842 := by
                have hleCap : a1 + ls4.length ≤ s + dCap := by
                  dsimp only [ls4]; split
                  · simp [List.length_take]; omega
                  · omega
                by_cases hf : (tLower == 0x66#32) = true
                · simp only [s, hf, ↓reduceIte] at hleCap; simp only [hf, ↓reduceIte] at hcb; omega
                · simp only [s, hf, Bool.false_eq_true, ↓reduceIte] at hleCap
                  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hcb'
                  have := shrHeadBonus_le2 ls4; omega
              exact ihm (m' + 1 - sh) (by omega) a1 ls4 hlt4 ⟨hne4, hsp4.1⟩ (by omega) hz4Le hcb'
            · have hIsF : (tLower == 0x66#32) = true := by
                by_cases hf : (tLower == 0x66#32) = true
                · exact hf
                · exfalso; dsimp only [s] at hLt; simp only [hf, Bool.false_eq_true, ↓reduceIte] at hLt; omega
              simp only [hIsF, ↓reduceIte] at hcb
              have ha1Eq : a1 = rIdx + dCap := by
                dsimp only [s] at hLt; simp only [hIsF, ↓reduceIte] at hLt; omega
              have hls4Nil : ls4 = [] := by
                dsimp only [ls4]; split
                · have : s + dCap - a1 = 0 := by dsimp only [s]; simp only [hIsF, ↓reduceIte]; omega
                  simp [this]
                · exfalso
                  have : 0 < ls3.length := List.length_pos_iff.mpr hne3
                  dsimp only [s] at *; simp only [hIsF, ↓reduceIte] at *; omega
              rw [hls4Nil, shrLoop_nil]
              exact ⟨fun _ hx => by simp at hx, by omega, by simp; omega⟩
      have hResInv := hShrInv (-e2.toInt).toNat rIdx limbs hLimbsLt hHeadPos (Nat.le_refl _)
        (by omega) hCapInit
      let aFin := (shrLoop (tLower == 0x66#32) rIdx dCap (-e2.toInt).toNat rIdx limbs).1
      let lsFin := (shrLoop (tLower == 0x66#32) rIdx dCap (-e2.toInt).toNat rIdx limbs).2
      have hAFinLe : aFin ≤ 1842 := hResInv.2.1
      have hZFinLe : aFin + lsFin.length ≤ 1842 := hResInv.2.2
      have hModel : fmtFpScaleModel rIdx p0 e2 tLower limbs = (aFin, lsFin, fmtFpCalcE aFin rIdx lsFin) := by
        unfold fmtFpScaleModel; simp [show ¬ (e2.toInt > 0) by omega, hNeg, aFin, lsFin, dCap]
      refine Entails.trans (by
          dsimp only [FRest]; sep_perm :
          _ ⊢ BigBufOwnScaled (ab 0 + 464#64) rIdx aFin (aFin + lsFin.length) lsFin e2 ∗
            (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
             ptsToU32 (ab 0 + 96#64) .full w96 ∗
             ptsToU32 (ab 0 + 108#64) .full tLower ∗
             ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
             ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F)) ?_
      refine core_fp_calc_e_ok hAb0NoWrap hResInv.1 (by omega) (by omega) (by omega) rfl ?_
      intro e0Reg hE0
      rw [hModel] at hRound; dsimp only at hRound
      exact hRound e0Reg hE0 hResInv.1
    · -- `e2 = 0`: `b189` skips directly to `b198` (`core_fp_calc_e_ok`) → `b204`.
      rw [decide_eq_true (by omega : 0 ≤ e2.toInt)]; simp only [↓reduceIte]
      have hE2Zero : e2 = 0#32 := by apply BitVec.eq_of_toInt_eq; simp; omega
      have hModel : fmtFpScaleModel rIdx p0 e2 tLower limbs = (rIdx, limbs, fmtFpCalcE rIdx rIdx limbs) := by
        unfold fmtFpScaleModel; simp [show ¬ (e2.toInt > 0) by omega, hNeg]
      have hScaled :
          BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ⊢
          BigBufOwnScaled (ab 0 + 464#64) rIdx rIdx zIdx limbs e2 :=
        bigBufOwnScaled_of_bigBufOwn _ _ _ _ _ _ (fun ⟨_, h⟩ => hNeg h) (by omega) (by
          intro _ hne
          have : 0 < limbs.length := List.length_pos_iff.mpr hne
          omega)
      rw [hE2Zero]
      refine Entails.trans (by
        sep_perm :
        _ ⊢ BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
          (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToU32 (ab 0 + 96#64) .full w96 ∗
           ptsToU32 (ab 0 + 108#64) .full tLower ∗
           ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
           ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F)) ?_
      refine Entails.trans (sepConj_mono hScaled (Entails.refl _)) ?_
      refine core_fp_calc_e_ok hAb0NoWrap hLimbsLt (by omega) (by omega) (by omega) hZIdx ?_
      intro e0Reg hE0
      rw [hModel] at hRound; dsimp only at hRound
      rw [hZIdx]
      exact hRound e0Reg hE0 hLimbsLt
  · -- `e2 > 0`: step `b170` (`0xae4`) → `core_fp_shl_loop_ok` → `b189` (`e2 = 0`) → `core_fp_calc_e_ok` → `b204`.
    rw [decide_eq_false hLe0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hE2Pos : 0 < e2.toInt := by omega
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU32 (ab 0 + 96#64) .full w96 ∗
          ptsToU32 (ab 0 + 108#64) .full tLower ∗
          (BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
           ptsToU32 (ab 1 + 4#64) .full e2 ∗
           ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
           ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗ F)) ?_
    prog_enter; prog_pure_n 9; prog_load; prog_pure_n 4
    refine Entails.trans (by sep_perm) ?_
    prog_load; prog_pure_n 8; prog_term
    refine Entails.trans (by dsimp only [FRest]; sep_perm :
        _ ⊢ BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
          ptsToU32 (ab 1 + 4#64) .full e2 ∗ FRest) ?_
    have hInitPad : limbs = limbs ++ List.replicate (zIdx - zIdx) 0#32 := by simp
    rw [hInitPad]
    refine core_fp_shl_loop_ok (zMemIdx := zIdx) hAb hAb0NoWrap (by omega)
      e2.toInt.toNat rIdx zIdx e2Reg e2 limbs
      hE2Reg hE2Pos rfl hLimbsLt (Nat.le_refl _) (hShlRoom hE2Pos) hZIdx (Nat.le_refl _) ?_
    let aFin := (shlLoop e2.toInt.toNat rIdx limbs).1
    let lsFin := (shlLoop e2.toInt.toNat rIdx limbs).2
    have hShlInv : aFin ≤ rIdx ∧ aFin + lsFin.length ≤ zIdx ∧ LimbsLtBase lsFin ∧
        (lsFin ≠ [] → rIdx < zIdx) := by
      cases limbs with
      | nil =>
        have hNil : ∀ k a, shlLoop k a [] = (a, []) := by
          intro k; induction k using Nat.strongRecOn with
          | ind k ihk =>
            intro a; cases k with
            | zero => rw [shlLoop]
            | succ k' =>
              rw [shlLoop]; simp [shlInner, stripTrailingZeroLimbs_nil]
              exact ihk _ (by omega) a
        have hEq := hNil e2.toInt.toNat rIdx
        simp [aFin, lsFin, hEq, hZIdx, LimbsLtBase]
      | cons l0 tl =>
        -- Even if `l0 = 0#32`, `shlLoop` preserves `aFin ≤ rIdx`, `aFin + lsFin.length ≤ zIdx`, `LimbsLtBase`.
        have hGen : ∀ k a ls, LimbsLtBase ls → (k + 28) / 29 ≤ a →
            (shlLoop k a ls).1 ≤ a ∧
            (shlLoop k a ls).1 + (shlLoop k a ls).2.length ≤ a + ls.length ∧
            LimbsLtBase (shlLoop k a ls).2 := by
          intro k; induction k using Nat.strongRecOn with
          | ind k ihk =>
            intro a ls hlt hRoom
            cases k with
            | zero => rw [shlLoop]; exact ⟨Nat.le_refl _, Nat.le_refl _, hlt⟩
            | succ k' =>
              let sh := min 29 (k' + 1)
              have hsp := shlInner_spec sh (Nat.min_le_left 29 _) ls hlt
              have hlen := shlInner_length sh ls
              have hcLt : (shlInner sh ls).1.toNat < BASE := by
                have h1 : (shlInner sh ls).1.toNat < 2 ^ sh := hsp.1
                have h2 : 2 ^ sh ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (Nat.min_le_left 29 _)
                have h3 : 2 ^ 29 < BASE := by decide
                omega
              let c := (shlInner sh ls).1
              let l1 := (shlInner sh ls).2
              let a1 := if c != 0#32 then a - 1 else a
              let l2 := if c != 0#32 then c :: l1 else l1
              have hStep : shlLoop (k' + 1) a ls =
                  shlLoop (k' + 1 - sh) a1 (stripTrailingZeroLimbs l2) := by
                rw [shlLoop]
                by_cases hc : (c != 0#32) = true <;> simp [sh, c, l1, a1, l2, hc]
              rw [hStep]
              have hl2Lt : LimbsLtBase l2 := by
                dsimp only [l2]; split
                · intro x hx; simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact hcLt
                  · exact hsp.2.1 x hx
                · exact hsp.2.1
              have hRoom1 : (k' + 1 - sh + 28) / 29 ≤ a1 := by
                dsimp only [a1, sh]; split <;> omega
              have hSub := ihk (k' + 1 - sh) (by omega) a1 (stripTrailingZeroLimbs l2)
                (stripTrailingZeroLimbs_lt_base hl2Lt) hRoom1
              have hStripLe := stripTrailingZeroLimbs_length_le l2
              have ha1Le : a1 ≤ a := by dsimp only [a1]; split <;> omega
              have hz1Le : a1 + l2.length ≤ a + ls.length := by
                have haPos : 1 ≤ a := by omega
                by_cases hc : (c != 0#32) = true
                · simp only [a1, l2, hc, ↓reduceIte, List.length_cons, l1, hlen]; omega
                · simp only [a1, l2, hc, Bool.false_eq_true, ↓reduceIte, l1, hlen]; omega
              exact ⟨Nat.le_trans hSub.1 ha1Le, by omega, hSub.2.2⟩
        have hG := hGen e2.toInt.toNat rIdx (l0 :: tl) hLimbsLt (hShlRoom hE2Pos)
        rw [← hZIdx] at hG
        exact ⟨hG.1, hG.2.1, hG.2.2, fun _ => by simp at hZIdx; omega⟩
    dsimp only
    unfold CoreFpWpBlk coreFpShrCheckArgs
    prog_steps_block
    have hNegFalse : ¬ (e2.toInt < 0) := by omega
    have hModel : fmtFpScaleModel rIdx p0 e2 tLower limbs = (aFin, lsFin, fmtFpCalcE aFin rIdx lsFin) := by
      unfold fmtFpScaleModel; simp [hE2Pos, hNegFalse, aFin, lsFin]
    have hScaled :
        BigBufOwn (ab 0 + 464#64) rIdx aFin zIdx
          (lsFin ++ List.replicate (zIdx - (aFin + lsFin.length)) 0#32) ⊢
        BigBufOwnScaled (ab 0 + 464#64) rIdx aFin (aFin + lsFin.length) lsFin e2 :=
      bigBufOwnScaled_intro _ _ _ _ _ _ _ (fun ⟨_, h⟩ => hNegFalse h)
        hShlInv.2.1 (by omega) (fun _ hne => hShlInv.2.2.2 hne)
    refine Entails.trans (by
      dsimp only [FRest]; sep_perm :
      _ ⊢ BigBufOwn (ab 0 + 464#64) rIdx aFin zIdx
            (lsFin ++ List.replicate (zIdx - (aFin + lsFin.length)) 0#32) ∗
        (ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU32 (ab 0 + 96#64) .full w96 ∗
         ptsToU32 (ab 0 + 108#64) .full tLower ∗
         ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
         ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F)) ?_
    refine Entails.trans (sepConj_mono hScaled (Entails.refl _)) ?_
    refine core_fp_calc_e_ok hAb0NoWrap hShlInv.2.2.1 (by omega) (by omega) (by omega) rfl ?_
    intro e0Reg hE0
    rw [hModel] at hRound; dsimp only at hRound
    exact hRound e0Reg hE0 hShlInv.2.2.1

/-- Main Phase 3 theorem (`bFloatAfterExtract = 169` → `bFloatRoundCheck = 204`) returning
    `BigBufOwn` (with `zMemIdx - (aIdx' + limbs'.length)` trailing `0#32` padding limbs preserved
    from `shlLoop`) whenever `%f` underflow to an empty slice does not occur (automatically
    discharged for `%e`/`%E`/`%g`/`%G` via `fmtFpScaleModel_nonempty_of_ne_f`, and trivially for
    `e2 ≥ 0`). -/
public theorem core_fp_scale_ok
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaFpCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {cntVal fAddr sPtr e2Reg p0Reg cntRem : BitVec 64} {v8 : BitVec 128}
    {w96 tLower e2 : BitVec 32} {rIdx zIdx p0 : Nat} {limbs : List (BitVec 32)} {F : SepProp}
    (hAb : printfCoreAbPred ab) (hAb0NoWrap : (ab 0).toNat + 7840 ≤ 2 ^ 64)
    (hE2Reg : e2Reg.truncate 32 = e2) (hP0Reg : p0Reg.truncate 32 = BitVec.ofNat 32 p0)
    (hP0Lt : p0 + 45 < 2 ^ 31)
    (hLimbsLt : LimbsLtBase limbs)
    (hZIdx : zIdx = rIdx + limbs.length) (hRLe : rIdx ≤ 1842) (hZLe : zIdx ≤ 1842)
    (hShlRoom : 0 < e2.toInt → (e2.toInt.toNat + 28) / 29 ≤ rIdx)
    (hShrRoom : e2.toInt < 0 →
      -(2 ^ 30 : Int) ≤ e2.toInt ∧
      (∃ hne : limbs ≠ [], 0 < (limbs.head hne).toNat) ∧
      (if tLower == 0x66#32 then rIdx + ((p0 + 45) / 9 + 1) ≤ 1842
       else rIdx + (((-e2.toInt).toNat + 8) / 9 + 2) / 3 + ((p0 + 45) / 9 + 1) ≤ 1842))
    (hNoUnderflow : e2.toInt < 0 → (fmtFpScaleModel rIdx p0 e2 tLower limbs).2.1 ≠ [])
    (hRound :
      let (aIdx', limbs', e0) := fmtFpScaleModel rIdx p0 e2 tLower limbs
      ∀ (zMemIdx : Nat) (e0Reg : BitVec 64),
        e0Reg.truncate 32 = BitVec.ofInt 32 e0 →
        LimbsLtBase limbs' →
        aIdx' + limbs'.length ≤ zMemIdx → zMemIdx ≤ 1844 →
        (aIdx' ≤ rIdx → limbs' ≠ [] → rIdx < zMemIdx) →
        (BigBufOwn (ab 0 + 464#64) rIdx aIdx' zMemIdx
            (limbs' ++ List.replicate (zMemIdx - (aIdx' + limbs'.length)) 0#32) ∗
         ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 (4 * rIdx)) ∗
         ptsToU32 (ab 0 + 96#64) .full w96 ∗
         ptsToU32 (ab 0 + 108#64) .full tLower ∗
         ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
         ptsToU32 (ab 1 + 4#64) .full 0#32 ∗ F) ⊢
        CoreFpWpBlk onExit symAddr sc vc ab post bFloatRoundCheck
          (coreFpRoundCheckArgs w96 tLower cntVal fAddr sPtr
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * (aIdx' + limbs'.length)))
            (ab 0 + 7856#64) v8
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx))
            ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * aIdx')) p0Reg cntRem e0Reg)) :
    (BigBufOwn (ab 0 + 464#64) rIdx rIdx zIdx limbs ∗
     ptsToUninit (ab 0 + 56#64) 8 ∗
     ptsToU32 (ab 0 + 96#64) .full w96 ∗
     ptsToU32 (ab 0 + 108#64) .full tLower ∗
     ptsToU32 (ab 0 + 196#64) .full 1000000000#32 ∗
     ptsToU32 (ab 1 + 4#64) .full e2 ∗ F) ⊢
    CoreFpWpBlk onExit symAddr sc vc ab post bFloatAfterExtract
      (coreFpAfterExtractArgs cntVal fAddr sPtr (BitVec.ofNat 64 (4 * rIdx)) (ab 0 + 7856#64) v8
        e2Reg ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * rIdx)) p0Reg cntRem
        ((ab 0 + 464#64) + BitVec.ofNat 64 (4 * zIdx))) := by
  refine core_fp_scale_any_ok hAb hAb0NoWrap hE2Reg hP0Reg hP0Lt hLimbsLt hZIdx hRLe hZLe
    hShlRoom hShrRoom ?_
  intro e0Reg hE0 hLt'
  have hUnpack : ∀ (a' : Nat) (ls' : List (BitVec 32)) (F' Q : SepProp),
      (e2.toInt < 0 → ls' ≠ []) →
      (∀ zMemIdx, a' + ls'.length ≤ zMemIdx → zMemIdx ≤ 1844 →
        (a' ≤ rIdx → ls' ≠ [] → rIdx < zMemIdx) →
        (BigBufOwn (ab 0 + 464#64) rIdx a' zMemIdx
            (ls' ++ List.replicate (zMemIdx - (a' + ls'.length)) 0#32) ∗ F') ⊢ Q) →
      (BigBufOwnScaled (ab 0 + 464#64) rIdx a' (a' + ls'.length) ls' e2 ∗ F') ⊢ Q := by
    intro a' ls' F' Q hne hk
    unfold BigBufOwnScaled
    have h : ¬ (ls' = [] ∧ e2.toInt < 0) := fun ⟨h1, h2⟩ => hne h2 h1
    simp only [h, ↓reduceIte]
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun zMemIdx => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hZLe', hZMemLe', hGtR'⟩ => ?_
    exact hk zMemIdx hZLe' hZMemLe' hGtR'
  exact hUnpack _ _ _ _ (by exact hNoUnderflow) fun zMemIdx hZLe' hZMemLe' hGtR' =>
    hRound zMemIdx e0Reg hE0 hLt' hZLe' hZMemLe' hGtR'

end VerifiedLibraries.Musl.Snprintf.Zig
