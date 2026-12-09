/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
-- proof-setup: allow-public-import RAMPhaseMPrimWordsAt appears in PrefixStage2PostWordsWithin and PrefixChainWithin
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge

/-!
# 2-Stage Prefix `MPrimGA` Word-Chain Certificate (`PrefixChainWords`)

Untrusted, proofs only (`std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.PrefixChainWords

open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot TwoStageRAMTransducer ansBudgetSum
  evalRAMPhase stepFuel supportAnsAt)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.RAM (prefixWire)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA SessGA mprimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt)

@[expose] def PrefixStage2PostWordsWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns : ℕ) (x₂ : Bool) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ b_out : Bool, ∃ wF : ℕ, wF ≤ W_rem ∧
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wF ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂)
  | fuel + 1, c0, c1, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      (∀ b_out : Bool, ∃ wF : ℕ, wF ≤ W_rem ∧
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wF ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂)) ∧
      (∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        ∃ wO : ℕ, wO ≤ W_rem ∧
          RAMPhaseMPrimWordsAt W_chal w R.handlePostP tO wO ansChal snap (BitCodec.encode gq) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tO snap
                (BitCodec.encode gq)),
            p.1 ≠ [] →
              PrefixStage2PostWordsWithin (Pt := Pt) S ℓ w nIO nAns x₂ R fuel c0' c1'
                (W_rem - wO) p.2)

@[expose] def PrefixStage2PausedWordsWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₂ c0 c1 W_rem : ℕ)
    (R : TwoStageRAMTransducer) (snap : RAMSnapshot R.r) : Prop :=
  let W_chal := MPrimGA ℓ Pt + SessGA ℓ
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  ∀ x₂ : Bool, ∃ wRes : ℕ, wRes ≤ W_rem ∧
    RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes wRes ansChal snap (BitCodec.encode x₂) ∧
    ∀ p₁ ∈ supportAnsAt (spec := W_chal) ansChal
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP R.tRes snap (BitCodec.encode x₂)),
      p₁.1 ≠ [] →
        PrefixStage2PostWordsWithin (Pt := Pt) S ℓ w nIO nAns x₂ R qFuel₂ c0 c1 (W_rem - wRes) p₁.2

@[expose] def PrefixStage1LoopWordsWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₂ : ℕ) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ b_out : Bool, ∃ wCD : ℕ, wCD ≤ W_rem ∧
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD wCD ansChal snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap (BitCodec.encode b_out)),
          ∀ x₂ : Bool, ∃ wF : ℕ, wF ≤ W_rem - wCD ∧
            RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wF ansChal
              p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂)
  | fuel + 1, c0, c1, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      (∀ b_out : Bool, ∃ wCD : ℕ, wCD ≤ W_rem ∧
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD wCD ansChal snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap (BitCodec.encode b_out)),
          ∀ x₂ : Bool, ∃ wF : ℕ, wF ≤ W_rem - wCD ∧
            RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wF ansChal
              p.2 (BitCodec.encode b_out ++ BitCodec.encode x₂)) ∧
      (∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        ∃ wPre : ℕ, wPre ≤ W_rem ∧
          RAMPhaseMPrimWordsAt W_chal w R.handlePreP tPre wPre ansChal snap (BitCodec.encode gq) ∧
          ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
                (BitCodec.encode gq)),
            match p.1 with
            | true :: _ =>
                PrefixStage2PausedWordsWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ c0' c1'
                  (W_rem - wPre) R p.2
            | false :: _ =>
                PrefixStage1LoopWordsWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ R fuel c0' c1'
                  (W_rem - wPre) p.2
            | [] => True)

@[expose] def PrefixChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 W_R : ℕ)
    (R : TwoStageRAMTransducer) : Prop :=
  let W_chal := MPrimGA ℓ Pt + SessGA ℓ
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  ∃ wI : ℕ, wI ≤ W_R ∧
    RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit wI ansChal
      (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (BitCodec.encode ())),
      PrefixStage1LoopWordsWithin (Pt := Pt) S ℓ w nIO nAns qFuel₂ R qFuel₁ cnt0 cnt1
        (W_R - wI) p.2

theorem PrefixChainWithin.of_perPhase {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot cnt0 cnt1 W_R : ℕ} {R : TwoStageRAMTransducer}
    (Inv1 : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop) (InvDone : Bool → RAMSnapshot R.r → Prop)
    (InvPaused : ℕ → ℕ → RAMSnapshot R.r → Prop) (Inv2 : Bool → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (wInit wCD wRes wFin : ℕ) (wPreK wPostK : Fin 2 → ℕ)
    (hInit :
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      RAMPhaseMPrimWordsAt W_chal w R.initP R.tInit wInit ansChal
        (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
      ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit
            (RAMSnapshot.empty R.r) (BitCodec.encode ())),
        Inv1 qTot cnt0 cnt1 p.2)
    (hCD : ∀ {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv1 m c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ b_out : Bool,
        RAMPhaseMPrimWordsAt W_chal w R.chDoneP R.tCD wCD ansChal snap (BitCodec.encode b_out) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.chDoneP R.tCD snap
              (BitCodec.encode b_out)),
          InvDone b_out p.2)
    (hFinDone : ∀ {b_out : Bool} {snap : RAMSnapshot R.r}, InvDone b_out snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ x₂ : Bool,
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wFin ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂))
    (hPre : ∀ {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv1 (m + 1) c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        RAMPhaseMPrimWordsAt W_chal w R.handlePreP tPre (wPreK ki) ansChal
          snap (BitCodec.encode gq) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap
              (BitCodec.encode gq)),
          match p.1 with
          | true :: _ => InvPaused c0' c1' p.2
          | false :: _ => Inv1 m c0' c1' p.2
          | [] => True)
    (hRes : ∀ {c0 c1 : ℕ} {snap : RAMSnapshot R.r}, InvPaused c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ x₂ : Bool,
        RAMPhaseMPrimWordsAt W_chal w R.resumeP R.tRes wRes ansChal snap (BitCodec.encode x₂) ∧
        ∀ p₁ ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.resumeP R.tRes snap
              (BitCodec.encode x₂)),
          p₁.1 ≠ [] → Inv2 x₂ qTot c0 c1 p₁.2)
    (hPost : ∀ {x₂ : Bool} {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv2 x₂ (m + 1) c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        RAMPhaseMPrimWordsAt W_chal w R.handlePostP tO (wPostK ki) ansChal
          snap (BitCodec.encode gq) ∧
        ∀ p ∈ supportAnsAt (spec := W_chal) ansChal
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePostP tO snap
              (BitCodec.encode gq)),
          p.1 ≠ [] → Inv2 x₂ m c0' c1' p.2)
    (hFinPost : ∀ {x₂ : Bool} {m c0 c1 : ℕ} {snap : RAMSnapshot R.r}, Inv2 x₂ m c0 c1 snap →
      let W_chal := MPrimGA ℓ Pt + SessGA ℓ
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
      ∀ b_out : Bool,
        RAMPhaseMPrimWordsAt W_chal w R.finishP R.tFin wFin ansChal
          snap (BitCodec.encode b_out ++ BitCodec.encode x₂))
    (hW :
      wInit + qTot * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) +
          wFin ≤ W_R ∨
      wInit + cnt0 * max (wPreK 0) (wPostK 0) + cnt1 * max (wPreK 1) (wPostK 1) +
          max wCD wRes + wFin ≤ W_R) :
    PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot cnt0 cnt1 W_R R := by
  have subMul : ∀ {c a : ℕ}, 1 ≤ c → c * a = (c - 1) * a + a := fun {c a} hc => by
    have := Nat.add_mul (c - 1) 1 a; rw [Nat.one_mul, Nat.sub_add_cancel hc] at this; exact this
  have hStage2 : ∀ (x₂ : Bool) (m c0 c1 W_rem : ℕ) (snap : RAMSnapshot R.r), Inv2 x₂ m c0 c1 snap →
      (m * max (wPostK 0) (wPostK 1) + wFin ≤ W_rem ∨
        c0 * wPostK 0 + c1 * wPostK 1 + wFin ≤ W_rem) →
      PrefixStage2PostWordsWithin (Pt := Pt) S ℓ w nIO nAns x₂ R m c0 c1 W_rem snap := by
    intro x₂ m; induction m with
    | zero => intro _ _ _ _ hI2 hw2 b_out; exact ⟨wFin, by omega, hFinPost hI2 b_out⟩
    | succ m ih =>
      intro c0 c1 W_rem snap hI2 hw2
      refine ⟨fun b_out => ⟨wFin, by omega, hFinPost hI2 b_out⟩, fun gq hLen hKP => ?_⟩
      obtain ⟨hWO, hNext2⟩ := hPost hI2 gq hLen hKP
      let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
      have hStep : wPostK ki ≤ W_rem ∧
          (m * max (wPostK 0) (wPostK 1) + wFin ≤ W_rem - wPostK ki ∨
            (if bhQueryKind gq = 1 then c0 else c0 - 1) * wPostK 0 +
              (if bhQueryKind gq = 1 then c1 - 1 else c1) * wPostK 1 + wFin ≤ W_rem - wPostK ki) := by
        rcases hw2 with hU | hK
        · have := Nat.add_mul m 1 (max (wPostK 0) (wPostK 1))
          have := Nat.le_max_left (wPostK 0) (wPostK 1); have := Nat.le_max_right (wPostK 0) (wPostK 1)
          by_cases hk1 : bhQueryKind gq = 1 <;> simp only [ki, hk1, ↓reduceIte] <;> exact ⟨by omega, Or.inl (by omega)⟩
        · by_cases hk1 : bhQueryKind gq = 1 <;> simp only [ki, hk1, ↓reduceIte] at hKP ⊢
          · have := subMul (a := wPostK 1) hKP; exact ⟨by omega, Or.inr (by omega)⟩
          · have := subMul (a := wPostK 0) hKP; exact ⟨by omega, Or.inr (by omega)⟩
      exact ⟨wPostK ki, hStep.1, hWO, fun p hp hNe => ih _ _ _ p.2 (hNext2 p hp hNe) hStep.2⟩
  have hCD_arm : ∀ {m c0 c1 W_rem : ℕ} {snap : RAMSnapshot R.r}, Inv1 m c0 c1 snap →
      (m * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) + wFin ≤ W_rem ∨
        c0 * max (wPreK 0) (wPostK 0) + c1 * max (wPreK 1) (wPostK 1) + max wCD wRes + wFin ≤ W_rem) →
      PrefixStage1LoopWordsWithin (Pt := Pt) S ℓ w nIO nAns qTot R 0 c0 c1 W_rem snap := by
    intro _ _ _ W_rem _ hI1 hw1 b_out
    obtain ⟨hWCD, hDone⟩ := hCD hI1 b_out
    have := Nat.le_max_left wCD (wRes + qTot * max (wPostK 0) (wPostK 1)); have := Nat.le_max_left wCD wRes
    have : wCD + wFin ≤ W_rem := by rcases hw1 with _ | _ <;> omega
    exact ⟨wCD, by omega, hWCD, fun p hp x₂ => ⟨wFin, by omega, hFinDone (hDone p hp) x₂⟩⟩
  have hStage1 : ∀ (m c0 c1 W_rem : ℕ) (snap : RAMSnapshot R.r), Inv1 m c0 c1 snap →
      (m * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) + wFin ≤ W_rem ∨
        c0 * max (wPreK 0) (wPostK 0) + c1 * max (wPreK 1) (wPostK 1) + max wCD wRes + wFin ≤ W_rem) →
      PrefixStage1LoopWordsWithin (Pt := Pt) S ℓ w nIO nAns qTot R m c0 c1 W_rem snap := by
    intro m; induction m with
    | zero => intro _ _ _ _ hI1 hw1; exact hCD_arm hI1 hw1
    | succ m ih =>
      intro c0 c1 W_rem snap hI1 hw1
      refine ⟨hCD_arm hI1 hw1, fun gq hLen hKP => ?_⟩
      obtain ⟨hWPre, hNext1⟩ := hPre hI1 gq hLen hKP
      let ki : Fin 2 := if bhQueryKind gq = 1 then 1 else 0
      let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
      let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
      have hStep : wPreK ki ≤ W_rem ∧
          (m * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) +
              wFin ≤ W_rem - wPreK ki ∨
            c0' * max (wPreK 0) (wPostK 0) + c1' * max (wPreK 1) (wPostK 1) +
              max wCD wRes + wFin ≤ W_rem - wPreK ki) ∧
          (wRes + qTot * max (wPostK 0) (wPostK 1) + wFin ≤ W_rem - wPreK ki ∨
            wRes + c0' * wPostK 0 + c1' * wPostK 1 + wFin ≤ W_rem - wPreK ki) := by
        rcases hw1 with hU | hK
        · have := Nat.add_mul m 1 (max (wPreK 0) (wPreK 1))
          have := Nat.le_max_right wCD (wRes + qTot * max (wPostK 0) (wPostK 1))
          have := Nat.le_max_left (wPreK 0) (wPreK 1); have := Nat.le_max_right (wPreK 0) (wPreK 1)
          by_cases hk1 : bhQueryKind gq = 1 <;> simp only [ki, hk1, ↓reduceIte] <;>
            exact ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
        · have := Nat.le_max_right wCD wRes
          have h0p := Nat.mul_le_mul_left c0' (Nat.le_max_right (wPreK 0) (wPostK 0))
          have h1p := Nat.mul_le_mul_left c1' (Nat.le_max_right (wPreK 1) (wPostK 1))
          by_cases hk1 : bhQueryKind gq = 1 <;> simp only [ki, c0', c1', hk1, ↓reduceIte] at hKP h0p h1p ⊢
          · have := subMul (a := max (wPreK 1) (wPostK 1)) hKP; have := Nat.le_max_left (wPreK 1) (wPostK 1)
            exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
          · have := subMul (a := max (wPreK 0) (wPostK 0)) hKP; have := Nat.le_max_left (wPreK 0) (wPostK 0)
            exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
      refine ⟨wPreK ki, hStep.1, hWPre, fun p hp => ?_⟩
      have hpInv := hNext1 p hp
      rcases hp1 : p.1 with _ | ⟨_ | _, _⟩
      · trivial
      · rw [hp1] at hpInv; exact ih c0' c1' _ p.2 hpInv hStep.2.1
      · rw [hp1] at hpInv; intro x₂
        obtain ⟨hWRes, hNextRes⟩ := hRes hpInv x₂
        have hW2 : wRes ≤ W_rem - wPreK ki ∧
            (qTot * max (wPostK 0) (wPostK 1) + wFin ≤ W_rem - wPreK ki - wRes ∨
              c0' * wPostK 0 + c1' * wPostK 1 + wFin ≤ W_rem - wPreK ki - wRes) := by
          rcases hStep.2.2 with _ | _ <;> [exact ⟨by omega, Or.inl (by omega)⟩; exact ⟨by omega, Or.inr (by omega)⟩]
        exact ⟨wRes, hW2.1, hWRes, fun p₁ hp₁ hNe => hStage2 x₂ qTot c0' c1' _ p₁.2 (hNextRes p₁ hp₁ hNe) hW2.2⟩
  obtain ⟨hWI, hI0⟩ := hInit
  have hWI_le : wInit ≤ W_R ∧
      (qTot * max (wPreK 0) (wPreK 1) + max wCD (wRes + qTot * max (wPostK 0) (wPostK 1)) +
          wFin ≤ W_R - wInit ∨
        cnt0 * max (wPreK 0) (wPostK 0) + cnt1 * max (wPreK 1) (wPostK 1) +
          max wCD wRes + wFin ≤ W_R - wInit) := by
    rcases hW with _ | _ <;> [exact ⟨by omega, Or.inl (by omega)⟩; exact ⟨by omega, Or.inr (by omega)⟩]
  exact ⟨wInit, hWI_le.1, hWI, fun p hp => hStage1 qTot cnt0 cnt1 _ p.2 (hI0 p hp) hWI_le.2⟩

end Computational.Proofs.WordRAM.Form1.Composition.PrefixChainWords
