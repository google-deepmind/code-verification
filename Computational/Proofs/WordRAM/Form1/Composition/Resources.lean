/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.NativeCodecsLawfulWires  -- proof-setup: allow-public-import

/-!
# Word-RAM multi-session composition (L3, form 1): resource-bound builder

Untrusted. Assembles `ModelRAMRedsOK` (`Specifications/Composition/HeadlineRAM.lean`, option C:
`RAMMacros.none`, primitives as oracles) from its reduction-specific inputs, discharging the
generic parts:

* the codec conjuncts (`LawfulBitCodec` domains, `CanonBitCodec` transcript entries, D-8) are
  consumed via `ramTransducerBounded_iff` / `ramTwoStageBounded_iff`;
* `descBits ≤ (ramBudget …).desc` from `descBits < 2 ^ 64`;
* the four per-stage time fields of `prefixRed k` at `ramBudget2 w n T T` from
  `RAMTwoStageTotalTime` and the handler fuels.

The remaining inputs are reduction-specific: the uniform times of `kindRed`, the handler fuels of
`prefixRed k`, the halting chains and the per-kind budgets.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec CanonBitCodec LawfulBitCodec OracleRAMTransducer RAMHandleChainHaltsWithin RAMStage1ChainHaltsWithin TwoStageRAMTransducer)
open MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 RAMTwoStageTotalTime adviceBudget ramBudget ramBudget2)

namespace Computational.Proofs.WordRAM.Form1.Composition.Resources

open scoped BigOperators
open OracleSpec OracleComp
open CryptoVerification.E2E.RAM (ModelRAMReds ModelRAMRedsOK modelRAMTime modelRAMTimeByKind
  kindWire prefixWire SessG MPrimG)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawfulWires (ramTransducerBounded_iff
  ramTwoStageBounded_iff)

/-- One-stage: `< 2 ^ 64` gives the `descBits` conjunct at any `ramBudget`. -/
theorem descBits_le_ramBudget_desc' {R : OracleRAMTransducer} {w n Tm : Nat}
    (h : R.descBits < 2 ^ 64) : R.descBits ≤ (ramBudget w n Tm).desc := by
  simp only [ramBudget, adviceBudget]
  omega

/-- Two-stage: `< 2 ^ 64` gives the `descBits` conjunct at any `ramBudget2`. -/
theorem descBits_le_ramBudget2_desc' {R : TwoStageRAMTransducer} {w n T₁ T₂ : Nat}
    (h : R.descBits < 2 ^ 64) : R.descBits ≤ (ramBudget2 w n T₁ T₂).desc := by
  simp only [ramBudget2, adviceBudget]
  omega

/-- Per-stage fields of `RAMTwoStageBounded` at `ramBudget2 w n T T` from the total cap and the
two handler fuels. -/
theorem ramBudget2_stageTimes_of_totalTime'' {R : TwoStageRAMTransducer} {q w n Tm : Nat}
    (h : RAMTwoStageTotalTime R q Tm) (hPre : R.tPre ≤ Tm) (hPost : R.tPost ≤ Tm) :
    R.tPre ≤ (ramBudget2 w n Tm Tm).steps₁ ∧
      R.tInit + q * R.tPre + R.tCD ≤ (ramBudget2 w n Tm Tm).steps₁ ∧
      R.tPost ≤ (ramBudget2 w n Tm Tm).steps₂ ∧
      R.tRes + q * R.tPost + R.tFin ≤ (ramBudget2 w n Tm Tm).steps₂ := by
  simp only [ramBudget2]
  unfold RAMTwoStageTotalTime at h
  have h1 : q * R.tPre ≤ q * max R.tPre R.tPost := Nat.mul_le_mul_left q (le_max_left _ _)
  have h2 : q * R.tPost ≤ q * max R.tPre R.tPost := Nat.mul_le_mul_left q (le_max_right _ _)
  omega

/-- **`ModelRAMRedsOK` from its reduction-specific inputs** (option C). -/
theorem modelRAMRedsOK_of (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (qep w n : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (R : ModelRAMReds)
    (hLKD : LawfulBitCodec (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain)
    (hLKS : CanonBitCodec (Σ q : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain,
      (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Range q))
    (hLSD : LawfulBitCodec (MPrimG ℓ Pt + SessG ℓ).Domain)
    (hLSS : CanonBitCodec (Σ q : (MPrimG ℓ Pt + SessG ℓ).Domain, (MPrimG ℓ Pt + SessG ℓ).Range q))
    -- `kindRed`
    (hKD : R.kindRed.descBits < 2 ^ 64)
    (hKS : R.kindRed.tStep ≤ modelRAMTime S ℓ qep b qStart qs n)
    (hKT : R.kindRed.tInit + (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) *
        R.kindRed.tStep + R.kindRed.tFin ≤ modelRAMTime S ℓ qep b qStart qs n)
    (hKC : RAMHandleChainHaltsWithin (kindWire S ℓ Pt) R.kindRed w MainSecurity.RAMMacros.none
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) n
      (ramBudget w n (modelRAMTime S ℓ qep b qStart qs n)).space)
    (hKK : RAMKindBudget R.kindRed w n 2
      (CryptoVerification.E2E.bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k))
      (modelRAMTimeByKind S ℓ qep b qStart qs n))
    -- `prefixRed k`
    (hPD : ∀ k < qStart, (R.prefixRed k).descBits < 2 ^ 64)
    (hPTot : ∀ k < qStart, RAMTwoStageTotalTime (R.prefixRed k)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (modelRAMTime S ℓ qep b qStart qs n))
    (hPPre : ∀ k < qStart, (R.prefixRed k).tPre ≤ modelRAMTime S ℓ qep b qStart qs n)
    (hPPost : ∀ k < qStart, (R.prefixRed k).tPost ≤ modelRAMTime S ℓ qep b qStart qs n)
    (hPC : ∀ k < qStart, RAMStage1ChainHaltsWithin (prefixWire S ℓ Pt) (R.prefixRed k) w
      MainSecurity.RAMMacros.none
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) n
      (ramBudget2 w n (modelRAMTime S ℓ qep b qStart qs n)
        (modelRAMTime S ℓ qep b qStart qs n)).space)
    (hPK : ∀ k < qStart, RAMKindBudget2 (R.prefixRed k) w n 2
      (CryptoVerification.E2E.bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k))
      (modelRAMTimeByKind S ℓ qep b qStart qs n)) :
    ModelRAMRedsOK S ℓ Pt qep w n b qStart qs R := by
  refine ⟨⟨(ramTransducerBounded_iff hLKD hLKS _ _ _ _ _).2
      ⟨descBits_le_ramBudget_desc' hKD, hKS, hKT, hKC⟩, hKK⟩, fun k hk => ?_⟩
  obtain ⟨t1, t2, t3, t4⟩ := ramBudget2_stageTimes_of_totalTime'' (w := w) (n := n)
    (hPTot k hk) (hPPre k hk) (hPPost k hk)
  exact ⟨(ramTwoStageBounded_iff hLSD hLSS hLSD hLSS _ _ _ _ _ _).2
      ⟨descBits_le_ramBudget2_desc' (hPD k hk), t1, t2, t3, t4, hPC k hk⟩,
    hPTot k hk, hPK k hk⟩

end Computational.Proofs.WordRAM.Form1.Composition.Resources
