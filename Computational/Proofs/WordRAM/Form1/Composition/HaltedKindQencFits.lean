/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst  -- proof-setup: allow-public-import (statements mention kindInvN / e2eTargetGameCodecSat)
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase

/-!
# `ValFitsW` of the saturating `BhG` query encoding (`HaltedKindQencFits`, #66 P6 `KindFitsStep`)

Untrusted, proofs only (`Computational/Proofs/`).

* `bhQenc_valFitsW`: for every `t : (BhG S ℓ).Domain` with `Fits w |BitCodec.encode t|`,
  `ValFitsW w sEnc (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)`
  (no width side condition: `2 ≤ w` follows from `|BitCodec.encode (.inr ⟨i, sq⟩)| ≥ 3`).
  Left arms via `valFitsW_of_noNatList` on `kiOrCtlLayA`; the session arm via the clamp
  `min i (2 ^ (w - 2))` and `valFitsW_of_noNatListTag` on `smQTagLay` (`smQ_bits_eq`).
* `bhQenc_valFitsW_of_le`: the same from `|BitCodec.encode t| ≤ nIO` and `Fits w nIO`.
* `fits_of_ramWidthOK`: `Fits w n` from `RAMWidthOK w T n`.
* `kindStep_envFitsW` (and `kindStep_envFitsW_of_ramWidthOK`): `EnvFitsW` of the handle environment `[s, qenc t]` at the halted kind
  reduction, from `kindInvN … k snap s` (state half: `Phase.InvN` → `Repr` → `Repr_valFitsW`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindQencFits

open scoped BigOperators
open _root_.MainSecurity (BitCodec Fits RAMSnapshot RAMWordWindow)
open _root_.ReductionDsl (Ty atomicSig keyIndQT sidT sidV keyIndQenc smQT smQenc)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (BHDRCtlQuery)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.RAM (BhG bhGame)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW EnvFitsW numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.Layout (layEnc tagPay)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (valFitsW_of_noNatList
  valFitsW_of_noNatListTag)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (kiOrCtlLayA
  kiOrCtlLayA_noNatList keyIndQLayA_layEnc sidLayA_layEnc)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (smQTagLay smQ_bits_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (TwoUncoveredInlineOps
  CompKindQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindInvN)

/-! ## 1. `ValFitsW` of the saturating query encoding -/

section Qenc

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {w : ℕ}

/-- `smQT` payload fits whenever the SM query's wire encoding fits. -/
theorem smQenc_valFitsW (sq : (CryptoVerification.E2E.RAM.SessG ℓ).Domain)
    (hf : Fits w (BitCodec.encode sq).length) :
    ValFitsW w (aEnc ℓ Pt) (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) sq) := by
  have hbits := congrArg List.length (smQ_bits_eq (ℓ := ℓ) (Pt := Pt) sq)
  rw [List.length_append] at hbits
  exact valFitsW_of_noNatListTag (aEnc ℓ Pt) (smQTagLay ℓ Pt) rfl _
    (fits_mono hf (by omega))

/-- **`ValFitsW` for the saturating `BhG` query encoding** from `Fits w |BitCodec.encode t|`. -/
theorem bhQenc_valFitsW (t : (BhG S ℓ).Domain) (hf : Fits w (BitCodec.encode t).length) :
    ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · let v0 : (Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)).denote :=
      .inl (keyIndQenc kq)
    have hbs : (bhGame S ℓ).encQ (.inl (.inl kq)) =
        false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
      rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inl,
        keyIndQLayA_layEnc]
      rfl
    have hf' : Fits w ((bhGame S ℓ).encQ (.inl (.inl kq))).length := hf
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length := by
      rw [hbs] at hf'; exact fits_mono hf' (by simp only [List.length_cons]; omega)
    exact valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0 hf0
  · cases cq with
    | startDR sid =>
      let v0 : (Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)).denote :=
        .inr (sidV sid)
      have hbs : (bhGame S ℓ).encQ (.inl (.inr (.startDR sid))) =
          false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
        rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inr,
          sidLayA_layEnc]
        rfl
      have hf' : Fits w ((bhGame S ℓ).encQ (.inl (.inr (.startDR sid)))).length := hf
      have hf0 : Fits w (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length := by
        rw [hbs] at hf'; exact fits_mono hf' (by simp only [List.length_cons]; omega)
      exact valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0 hf0
  · have hbs : (bhGame S ℓ).encQ (.inr ⟨i, sq⟩) =
        true :: (BitCodec.encode i ++ BitCodec.encode sq) := rfl
    have hf' : Fits w ((bhGame S ℓ).encQ (.inr ⟨i, sq⟩)).length := hf
    rw [hbs] at hf'
    simp only [List.length_cons, List.length_append] at hf'
    have hi2 : 2 ≤ (BitCodec.encode i).length := by
      change 2 ≤ (((MainSecurity.natToBits i).flatMap fun b => [true, b]) ++ [false, false]).length
      rw [List.length_append]
      simp
    have hfsq : Fits w (BitCodec.encode sq).length := fits_mono hf' (by omega)
    have hw2 : 2 ≤ w := by
      by_contra hlt
      have h4 : 2 ^ w ≤ 2 := by
        interval_cases w <;> simp
      unfold Fits at hf'
      omega
    refine ⟨?_, smQenc_valFitsW sq hfsq⟩
    show Fits w (min i (2 ^ (w - 2)))
    have hlt : 2 ^ (w - 2) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    unfold Fits
    exact lt_of_le_of_lt (min_le_right _ _) hlt

/-- `bhQenc_valFitsW` from `|BitCodec.encode t| ≤ nIO` and `Fits w nIO`. -/
theorem bhQenc_valFitsW_of_le {nIO : ℕ} (t : (BhG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ nIO) (hfit : Fits w nIO) :
    ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) :=
  bhQenc_valFitsW t (fits_mono hfit ht)

end Qenc

/-! ## 2. Width premise from `RAMWidthOK` -/

/-- `Fits w n` from the transdichotomous width condition `RAMWidthOK w T n`. -/
theorem fits_of_ramWidthOK {w T n : ℕ} (hW : MainSecurity.RAMWidthOK w T n) : Fits w n := by
  unfold MainSecurity.RAMBound.RAMWidthOK at hW
  have hlog : Nat.log 2 ((T + n + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
  have hne : (T + n + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt : (T + n + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have h1 : n ≤ (T + n + 1) * (w + 1) :=
    le_trans (by omega : n ≤ T + n + 1) (Nat.le_mul_of_pos_right _ (by omega))
  unfold Fits
  omega

/-! ## 3. `EnvFitsW` of the halted kind handle environment -/

section Kind

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`EnvFitsW` at the halted kind handle** (`KindFitsStep` environment): the state half from
`kindInvN` (`Phase.InvN` → `Repr` → `Repr_valFitsW`), the query half from `bhQenc_valFitsW`. -/
theorem kindStep_envFitsW {k : ℕ} {snap : RAMSnapshot numRegs}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (t : (BhG S ℓ).Domain) (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    (hfit : Fits w (sessionIOBound ℓ qep n))
    (hInv : kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs k snap s) :
    EnvFitsW w (@sEnc (atomicSig ℓ Pt) _)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) :=
  ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w _ _ _ _ _ s _ hInv.2.2,
    bhQenc_valFitsW_of_le t ht hfit, trivial⟩

omit [DecidableEq Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `kindStep_envFitsW` with the width premise discharged from any `RAMWidthOK w T nIO`
(e.g. the P6 outer `hW`), so only hypotheses available inside `KindFitsStep` remain. -/
theorem kindStep_envFitsW_of_ramWidthOK {T k : ℕ} {snap : RAMSnapshot numRegs}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (hW : MainSecurity.RAMWidthOK w T (sessionIOBound ℓ qep n))
    (t : (BhG S ℓ).Domain) (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    (hInv : kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs k snap s) :
    EnvFitsW w (@sEnc (atomicSig ℓ Pt) _)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) :=
  kindStep_envFitsW S ℓ MP qep w n hWin b qStart qs twoOps qcs t ht (fits_of_ramWidthOK hW) hInv

end Kind

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindQencFits
