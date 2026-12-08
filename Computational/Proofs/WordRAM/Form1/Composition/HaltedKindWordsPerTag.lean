/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`WCost`, `PhaseOKG`, `PhaseOK` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
-- proof-setup: allow-public-import (`qBufWD`, `qBufWE`, `RAMPhaseMPrimWordsAt` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
-- proof-setup: allow-public-import (`compKindExactBuf`, `GenCanonCF` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Split Per-Tag `MPrim` Words Bridge for `COMP-ADVK-1` (`HaltedKindWordsPerTag`, C11B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot ShortAnsAt
  RAMPhaseCanonQueriesWhere ramRunPhase ramRunWithin wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindBij)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono
  wCost_simulateQ_wireIso phaseOK_wCost_ramRunPhase wireEval_queriesWithinAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (qBufWD wordsFor_mono_w
  ramMPrimWordsAt_of_wCost_canonD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunWithin_transport)

/-! ## §1. Additive & monotone `WCost` and `wordsFor` arithmetic -/

theorem wCost_add {ι : Type} {spec : OracleSpec ι} {Ok : ∀ q : spec.Domain, spec.Range q → Prop}
    {wt₁ wt₂ : spec.Domain → ℕ} {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    ∀ (r₁ r₂ : ℕ), WCost Ok wt₁ oa r₁ → WCost Ok wt₂ oa r₂ →
      WCost Ok (fun q => wt₁ q + wt₂ q) oa (r₁ + r₂) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp [WCost]
  | query_bind t _ ih =>
    intro r₁ r₂ h₁ h₂
    rcases t with u | q
    · exact fun v => ih v r₁ r₂ (h₁ v) (h₂ v)
    · have h1 := h₁.1; have h2 := h₂.1
      refine ⟨by change wt₁ q + wt₂ q ≤ r₁ + r₂; omega, fun a ha => ?_⟩
      change WCost Ok (fun q => wt₁ q + wt₂ q) _ ((r₁ + r₂) - (wt₁ q + wt₂ q))
      rw [show (r₁ + r₂) - (wt₁ q + wt₂ q) = (r₁ - wt₁ q) + (r₂ - wt₂ q) by omega]
      exact ih a (r₁ - wt₁ q) (r₂ - wt₂ q) (h₁.2 a ha) (h₂.2 a ha)

theorem wordsFor_antitone_w {w₁ w₂ : ℕ} (hw₁ : 0 < w₁) (hle : w₁ ≤ w₂) (n : ℕ) :
    wordsFor w₂ n ≤ wordsFor w₁ n := by
  unfold wordsFor
  simp only [show w₁ ≠ 0 by omega, show w₂ ≠ 0 by omega, ↓reduceIte]
  rcases n with _ | n
  · simp [Nat.div_eq_of_lt (show w₂ - 1 < w₂ by omega)]
  · have hmul := Nat.div_add_mod' (n + w₁) w₁
    have hmod := Nat.mod_lt (n + w₁) hw₁
    have hmul2 := Nat.mul_le_mul_left ((n + w₁) / w₁) hle
    have hsum : n + w₂ < ((n + w₁) / w₁ + 1) * w₂ := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by
      simpa [show n + 1 + w₂ - 1 = n + w₂ by omega, show n + 1 + w₁ - 1 = n + w₁ by omega]
        using hsum))

/-- Generic `w ≥ 35` per-bucket I/O word cap (reduces to `w = 35` at caps `qCap`, `aCap`). -/
theorem bucket_words_le {w qLen aLen qCap aCap B : ℕ} (hw : 35 ≤ w)
    (hq : qLen ≤ qCap) (ha : aLen ≤ aCap)
    (hB : wordsFor 35 qCap + wordsFor 35 (qCap + aCap) ≤ B) :
    wordsFor w qLen + wordsFor w (qLen + aLen) ≤ B := by
  have h1 := (wordsFor_mono_w w hq).trans (wordsFor_antitone_w (by omega) hw qCap)
  have h2 := (wordsFor_mono_w w (by omega : qLen + aLen ≤ qCap + aCap)).trans
    (wordsFor_antitone_w (by omega) hw (qCap + aCap))
  omega

/-! ## §2. Generic split-weight `RAMPhaseMPrimWordsAt` over a `WireIso` -/

section GenericSplitBridge

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem ramPhaseMPrimWordsAt_of_split_wCost_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (w : ℕ) (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (wtC wtIO : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wtC g + wtIO g)
    (hC_buf : RAMPhaseCanonQueriesWhere W w (qBufWD W w ansW wtW) p fuel ansW snap bs)
    (rC rIO : ℕ)
    (hWC : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun q => wtC q.1)
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) rC)
    (hWIO : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun q => wtIO q.1)
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) rIO) :
    RAMPhaseMPrimWordsAt W w p fuel (rC + rIO) ansW snap bs := by
  have hWSum := wCost_add _ rC rIO hWC hWIO
  intro c₀ hload
  have h1 : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun q => wtC q.1 + wtIO q.1)
      (ramRunWithin (spec := wireSpec I) w RAMMacros.none p fuel fuel c₀) (rC + rIO) := by
    simpa [ramRunPhase, hload] using hWSum
  have h2 := wCost_simulateQ_wireIso e
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).1 ha) (fun q => hwt q.1 q.2) _ _ h1
  rw [← ramRunWithin_transport e] at h2
  exact ramMPrimWordsAt_of_wCost_canonD ansW wtW w p fuel fuel _ c₀ (hC_buf c₀ hload) h2

theorem ramPhaseMPrimWordsAt_of_split_phaseOK_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (wtC wtIO : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wtC g + wtIO g)
    (hC_buf : RAMPhaseCanonQueriesWhere W w (qBufWD W w ansW wtW) p fuel ansW snap bs)
    (hQFit : compQFit Ans Q_dom cm ρ) (rC rIO : ℕ)
    (hrC : cm.queriesAt wtC (fun _ => 0) ρ ≤ rC) (hrIO : cm.queriesAt wtIO (fun _ => 0) ρ ≤ rIO) :
    RAMPhaseMPrimWordsAt W w p fuel (rC + rIO) ansW snap bs :=
  ramPhaseMPrimWordsAt_of_split_wCost_wireIso e ansW wtW w p fuel snap bs wtC wtIO hwt hC_buf
    rC rIO
    (wCost_mono (phaseOK_wCost_ramRunPhase w RAMMacros.none enc Ans Q_dom p fuel snap bs cm ρ m Rel
      h (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA wtC _
      (wireEval_queriesWithinAt Ans Q_dom wtC (fun _ => 0) cm ρ hQFit)) hrC)
    (wCost_mono (phaseOK_wCost_ramRunPhase w RAMMacros.none enc Ans Q_dom p fuel snap bs cm ρ m Rel
      h (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA wtIO _
      (wireEval_queriesWithinAt Ans Q_dom wtIO (fun _ => 0) cm ρ hQFit)) hrIO)

end GenericSplitBridge

/-! ## §3. `compKindIface` wire weight pullback -/

@[expose] def compKindWireWt {Pt : Type} [BitCodec Pt] (S : Setup) {ℓ w : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (wtC wtIO : (compKindIface S ℓ Pt MP w hw).Tag → ℕ)
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) : ℕ :=
  let g := ((compKindBij S ℓ Pt MP w hw).ofQ q).1
  wtC g + wtIO g

theorem compKindWireWt_toQ {Pt : Type} [BitCodec Pt] (S : Setup) {ℓ w : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (wtC wtIO : (compKindIface S ℓ Pt MP w hw).Tag → ℕ)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    compKindWireWt S MP hw wtC wtIO ((compKindBij S ℓ Pt MP w hw).toQ g x) = wtC g + wtIO g := by
  simp only [compKindWireWt, (compKindBij S ℓ Pt MP w hw).ofQ_toQ]

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag
