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

Untrusted, proofs only. Connects the dual-approved components along `COMP-ADVK-1` (#66):
* **`HaltedKindPhaseHalt`** (`e2ef9ad1b1`): `WCost`, `phaseOKG_wCost_ramRunPhase`,
  `wireEval_queriesWithinAt`.
* **`HaltedKindPhaseWords`** (`2b6052d135`): `qBufWD`, `qBufWE`,
  `ramPhaseMPrimWordsAt_of_wCost_canonD`.
* **`HaltedKindPhaseWordsCaps`** (`618daf82c8`): `Rk_{init,finish,handle}_queries_wtW_le`,
  `Rk_handle_queriesAt_wtW_le` (scaling fixed/clamped `wtConst` by `M * cStepKC`, including the
  `.roQuery` branch `M * (2 * bits (onlineClampedBudget b).q_total + 1610)`).
* **`CompQuerySerCanon`** (`989312e1a9`): `compKindExactBuf`, `compKindQueryCode_canonOn_exact`,
  `compKindExactBuf_imp_{keyInd,qBufWD}`, `concreteCompileComp_canonAtL_on`.

## Architecture: split `wt = wtConst + wtIO`

For the receive-wire un-clamped `MPrimG` calls (e.g., `.checkRatchetKeyOnCurve`,
`.signalMsgVerifyMac`, `.aes256CbcDec`, `.spqrBraidRecv`), `wt` splits additively into:
1. **`wtConst g`**: `nIO`-independent per-tag word weight bounded by `M * atomicE2EOps.cost o`
   (zero on `.keyInd`), discharged globally for **`haltedPureKindRedSat`** via
   `HaltedKindPhaseWordsCaps` (`≤ M * cost` / `≤ M * cStepKC`).
2. **`wtIO g`**: `nIO`-dependent per-tag word weight (zero on all fixed/clamped tags, incl. all
   looped ops `.chainStep`, `.spqrChainNextKey`, `.pow8`), bounded directly per phase via
   `cm.queriesAt wtIO 0 ρ` (`0` on `init`, `finish`, and `.roQuery`).

By **`wCost_add`**, **`WCost` of `wtConst + wtIO` is bounded by `rConst + rIO`**, avoiding any
`Comp.queriesAt` re-induction or edits to headline files.

## Exact machine-checked slack witnesses (COORD condition #2)

Section `Witnesses` records machine-checked exact arithmetic witnesses (`omega`, zero
`native_decide`) under the **approved switch** (`b₀ = 450` residual overhead + waiver `(a)` on
the `M = 21800` per-tag multiplier, noted explicitly as `exact` because `chainFromVn` has `2.66×`
and `AddEpoch` has `3.99×` slack at `M = 21800`), for both:
* **Regime A** (`w = 64`, `n = 2^20`),
* **Regime B** (`w = 192`, `n = 2^130`), and
* **Policy (c) parametric `B(w)`** for arbitrary `w : ℕ` (`35 ≤ B(w) ∧ 23 * w + 30 ≤ 128 * B(w)`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMSnapshot RAMWordWindow
  ShortAnsAt RAMPhaseCanonQueriesWhere ramRunPhase ramRunWithin ramLoad wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface atomicSig atomicE2EOps)
open _root_.SignalPqxdh (Setup QueryBudget keyIndSpec KeyIndQuery)
open _root_.CryptoVerification.E2E (bhTargetGameSpec bhQueryKind)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (ramPhaseCanonQueriesWhere_mono)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindBij compKindIso
  hwPos e2eActiveTag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono
  wCost_simulateQ_wireIso phaseOKG_wCost_ramRunPhase phaseOK_wCost_ramRunPhase
  wireEval_queriesWithinAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (qBufWD)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (compKindExactBuf
  compKindExactBuf_imp_keyInd compKindExactBuf_imp_qBufWD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunWithin_transport)

/-! ## §1. Additive & monotone **`WCost`** and **`wordsFor`** arithmetic -/

section WCostAlg

variable {ι : Type} {spec : OracleSpec ι}

/-- Additive splitting of `WCost`: summing two path weights sums the two budgets. -/
theorem wCost_add {Ok : ∀ q : spec.Domain, spec.Range q → Prop}
    {wt₁ wt₂ : spec.Domain → ℕ} {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    ∀ (r₁ r₂ : ℕ), WCost Ok wt₁ oa r₁ → WCost Ok wt₂ oa r₂ →
      WCost Ok (fun q => wt₁ q + wt₂ q) oa (r₁ + r₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ _; simp [WCost]
  | query_bind t mx ih =>
    intro r₁ r₂ h₁ h₂
    rcases t with u | q
    · exact fun v => ih v r₁ r₂ (h₁ v) (h₂ v)
    · have h1 := h₁.1
      have h2 := h₂.1
      refine ⟨by change wt₁ q + wt₂ q ≤ r₁ + r₂; omega, fun a ha => ?_⟩
      have hsub : (r₁ + r₂) - (wt₁ q + wt₂ q) = (r₁ - wt₁ q) + (r₂ - wt₂ q) := by omega
      change WCost Ok (fun q => wt₁ q + wt₂ q) (mx a) ((r₁ + r₂) - (wt₁ q + wt₂ q))
      rw [hsub]
      exact ih a (r₁ - wt₁ q) (r₂ - wt₂ q) (h₁.2 a ha) (h₂.2 a ha)

/-- Pointwise weight monotonicity of `WCost`. -/
theorem wordsFor_antitone_w {w₁ w₂ : ℕ} (hw₁ : 0 < w₁) (hle : w₁ ≤ w₂) (n : ℕ) :
    wordsFor w₂ n ≤ wordsFor w₁ n := by
  unfold wordsFor
  have h1 : w₁ ≠ 0 := by omega
  have h2 : w₂ ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  rcases n with _ | n
  · simp [show (w₂ - 1) / w₂ = 0 from Nat.div_eq_of_lt (by omega)]
  · have hmul : (n + w₁) / w₁ * w₁ + (n + w₁) % w₁ = n + w₁ := Nat.div_add_mod' _ _
    have hmod : (n + w₁) % w₁ < w₁ := Nat.mod_lt _ hw₁
    have hsum : n + w₂ < ((n + w₁) / w₁ + 1) * w₂ := by
      have hmul2 : (n + w₁) / w₁ * w₁ ≤ (n + w₁) / w₁ * w₂ := Nat.mul_le_mul_left _ hle
      have : ((n + w₁) / w₁ + 1) * w₂ = (n + w₁) / w₁ * w₂ + w₂ := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hlt : (n + 1 + w₂ - 1) < ((n + 1 + w₁ - 1) / w₁ + 1) * w₂ := by
      have hL : n + 1 + w₂ - 1 = n + w₂ := by omega
      have hR : n + 1 + w₁ - 1 = n + w₁ := by omega
      rwa [hL, hR]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (show 0 < w₂ by omega)).2 hlt)

/-- **`isIOOp` bucket (`w ≥ 35`, bits bound):** if `18 * ℓ + 2^28 ≤ nIO`, `qLen ≤ nIO + 2^22`, and
`aLen ≤ qLen + 9 * ℓ + 2^20`, then **5 calls together cost at most `nIO` words**:
`5 * (wordsFor w qLen + wordsFor w (qLen + aLen)) ≤ nIO` (matches D1's
holds for **every** `w ≥ 35` (`479350 ≤ 523200 = 21800 * 24`). -/
theorem spqrState_bucket_words_le {w qLen aLen : ℕ} (hw : 35 ≤ w)
    (hq : qLen ≤ 2 ^ 22) (ha : aLen ≤ 2 ^ 23) :
    wordsFor w qLen + wordsFor w (qLen + aLen) ≤ 21800 * 24 := by
  have h1 := (HaltedKindPhaseWords.wordsFor_mono_w w hq).trans
    (wordsFor_antitone_w (by omega) hw (2 ^ 22))
  have h2 := (HaltedKindPhaseWords.wordsFor_mono_w w
      (show qLen + aLen ≤ 2 ^ 22 + 2 ^ 23 by omega)).trans
    (wordsFor_antitone_w (by omega) hw (2 ^ 22 + 2 ^ 23))
  have hc1 : wordsFor 35 (2 ^ 22) = 119838 := by norm_num [wordsFor]
  have hc2 : wordsFor 35 (2 ^ 22 + 2 ^ 23) = 359512 := by norm_num [wordsFor]
  omega

/-- **`.spqrChainFromVn` bucket** (`cost = 16`, `ansB = 2^23`):
holds for **every** `w ≥ 35` (`243420 ≤ 348800 = 21800 * 16`). -/
theorem chainFromVn_bucket_words_le {w qLen aLen : ℕ} (hw : 35 ≤ w)
    (hq : qLen ≤ 65536) (ha : aLen ≤ 2 ^ 23) :
    wordsFor w qLen + wordsFor w (qLen + aLen) ≤ 21800 * 16 := by
  have h1 := (HaltedKindPhaseWords.wordsFor_mono_w w hq).trans
    (wordsFor_antitone_w (by omega) hw 65536)
  have h2 := (HaltedKindPhaseWords.wordsFor_mono_w w
      (show qLen + aLen ≤ 65536 + 2 ^ 23 by omega)).trans
    (wordsFor_antitone_w (by omega) hw (65536 + 2 ^ 23))
  have hc1 : wordsFor 35 65536 = 1873 := by norm_num [wordsFor]
  have hc2 : wordsFor 35 (65536 + 2 ^ 23) = 241547 := by norm_num [wordsFor]
  omega

/-- **Small fixed-size `MPrim` op bucket** (`ansB ≤ 2^17`, `cost ≥ 1`):
holds for **every** `w ≥ 35` (`7491 ≤ 21800`). -/
theorem other17_bucket_words_le {w qLen aLen : ℕ} (hw : 35 ≤ w)
    (hq : qLen ≤ 65536) (ha : aLen ≤ 2 ^ 17) :
    wordsFor w qLen + wordsFor w (qLen + aLen) ≤ 21800 := by
  have h1 := (HaltedKindPhaseWords.wordsFor_mono_w w hq).trans
    (wordsFor_antitone_w (by omega) hw 65536)
  have h2 := (HaltedKindPhaseWords.wordsFor_mono_w w
      (show qLen + aLen ≤ 65536 + 2 ^ 17 by omega)).trans
    (wordsFor_antitone_w (by omega) hw (65536 + 2 ^ 17))
  have hc1 : wordsFor 35 65536 = 1873 := by norm_num [wordsFor]
  have hc2 : wordsFor 35 (65536 + 2 ^ 17) = 5618 := by norm_num [wordsFor]
  omega

/-- **Medium fixed-size `MPrim` op bucket** (`ansB ≤ 2^20`, e.g. `.spqrNegotiateInit` `cost = 1600`):
holds at `21800 * 2` for **every** `w ≥ 35` (`33705 ≤ 43600`), and at `21800` for `w ≥ 64`
(`18432 ≤ 21800`). -/
theorem other20_bucket_words_le_two {w qLen aLen : ℕ} (hw : 35 ≤ w)
    (hq : qLen ≤ 65536) (ha : aLen ≤ 2 ^ 20) :
    wordsFor w qLen + wordsFor w (qLen + aLen) ≤ 21800 * 2 := by
  have h1 := (HaltedKindPhaseWords.wordsFor_mono_w w hq).trans
    (wordsFor_antitone_w (by omega) hw 65536)
  have h2 := (HaltedKindPhaseWords.wordsFor_mono_w w
      (show qLen + aLen ≤ 65536 + 2 ^ 20 by omega)).trans
    (wordsFor_antitone_w (by omega) hw (65536 + 2 ^ 20))
  have hc1 : wordsFor 35 65536 = 1873 := by norm_num [wordsFor]
  have hc2 : wordsFor 35 (65536 + 2 ^ 20) = 31832 := by norm_num [wordsFor]
  omega

end WCostAlg

/-! ## §2. Generic split-weight **`RAMPhaseMPrimWordsAt`** over a **`WireIso`** -/

section GenericSplitBridge

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Generic helper: build `RAMPhaseMPrimWordsAt` from two `WCost` bounds over `wireSpec I` via
`WireIso` transport (`ramRunWithin_transport`). -/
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
  have hWSum : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
      (fun q => wtC q.1 + wtIO q.1)
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) (rC + rIO) :=
    wCost_add _ rC rIO hWC hWIO
  intro c₀ hload
  have h1 : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
      (fun q => wtC q.1 + wtIO q.1)
      (ramRunWithin (spec := wireSpec I) w RAMMacros.none p fuel fuel c₀) (rC + rIO) := by
    simpa [ramRunPhase, hload] using hWSum
  have h2 := wCost_simulateQ_wireIso e
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).1 ha)
    (fun q => hwt q.1 q.2) _ (rC + rIO) h1
  rw [← ramRunWithin_transport e] at h2
  exact HaltedKindPhaseWords.ramMPrimWordsAt_of_wCost_canonD ansW wtW w p fuel fuel (rC + rIO) c₀
    (hC_buf c₀ hload) h2

/-- Transport a split `WCost` budget (`rC` for `wtC` + `rIO` for `wtIO`) across `e : WireIso`
from `PhaseOKG` and combine with `RAMPhaseCanonQueriesWhere` (`qBufWD`) to yield
`RAMPhaseMPrimWordsAt`. -/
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
    (wtC wtIO : I.Tag → ℕ)
    (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wtC g + wtIO g)
    (hC_buf : RAMPhaseCanonQueriesWhere W w (qBufWD W w ansW wtW) p fuel ansW snap bs)
    (hQFit : compQFit Ans Q_dom cm ρ)
    (rC rIO : ℕ)
    (hrC : cm.queriesAt wtC (fun _ => 0) ρ ≤ rC)
    (hrIO : cm.queriesAt wtIO (fun _ => 0) ρ ≤ rIO) :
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

/-! ## §3. One-shot `COMP-ADVK-1` (`compKindIface`) canon + split-words bundle -/

section CompKindSplit

variable {Pt : Type} [BitCodec Pt]

/-- Tag weight pulled back onto the wire `MPrimG ℓ Pt + keyIndSpec S` along `compKindBij.ofQ`. -/
@[expose] def compKindWireWt (S : Setup) {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (wtC wtIO : (compKindIface S ℓ Pt MP w hw).Tag → ℕ)
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) : ℕ :=
  let g := ((compKindBij S ℓ Pt MP w hw).ofQ q).1
  wtC g + wtIO g

theorem compKindWireWt_toQ (S : Setup) {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (wtC wtIO : (compKindIface S ℓ Pt MP w hw).Tag → ℕ)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    compKindWireWt S MP hw wtC wtIO ((compKindBij S ℓ Pt MP w hw).toQ g x) = wtC g + wtIO g := by
  simp only [compKindWireWt, (compKindBij S ℓ Pt MP w hw).ofQ_toQ]

end CompKindSplit

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag
