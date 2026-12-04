/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Specifications.Session.MultiWireDefs
import Computational.Proofs.SessionCostedDF
import Computational.Proofs.WordRAM.Form1.SessionMapsCaps

/-!
# Algebraic & Measure Collapse from `sessionAdvantageBoundG` to Scalar `InSec*` Bounds

Untrusted, proofs only. Bridges the Form-1 map-parameterized Session bound `sessionAdvantageBoundG`
(`BoundsNative.lean`) to the closed-form scalar `sessionAbstractBound` shape (`HeadlineAbstract.lean`):

1. **Epoch & slot index bounds** (`healEpoch_le_of_mem_admissibleLastLeakGuesses`,
   `slotToHybridHopIndex_div_two_lt`): discharges `healEpoch … ≤ qep + 2` across all five CKA call
   sites (`fig8MixShortAuthV1G`, `fig8MixShortPrivV1G`, and the three `DeliverForge` sums in
   `hiddenSaltMixtureBoundG`) and `slotToHybridHopIndex qR j / 2 < fsSlotCount qR` across all
   FS-AEAD slot sums.
2. **Single-context (`oa = pure x`) collapse** (`prefixPrgAvg_pure`, `prefixPrfAvg_pure`,
   `prefixWireAvg_pure`, `prefixAdvAvg_pure`, `lintegral_evalDist_pure_top`): collapses every
   `prefix*Avg (pure ())` mixture and every `∫⁻ o, … ∂𝒟[pure ()]` integral identically (`=`) with
   zero Jensen gap.
3. **Automatic `MakesAtMostQueries` transfer on `SessionRAMReds.toMaps`**
   (`toMaps_cka_queries`, `toMaps_prng_queries`): lifts each CKA map's `capQ` bound
   (`min (2 * q) (q + 2)` or `2 + 2 * q`) to `2 + 2 * q` and each PRNG map's `capQ` bound
   (`min (2 + 2 * q) (q + 3)` or `min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2))`) to
   `min (2 + 2 * q) (q + 3)`.
4. **Full scalar bound collapse** (`sessionAdvantageBoundG_pure_le_of_preds`,
   `sessionAdvantageBoundG_toMaps_pure_le`): bounds `sessionAdvantageBoundG` at `oa = pure ()` by
   `sessionBoundScalar` (syntactically identical to `sessionAbstractBound`) whenever the leaf
   adversaries belong to target classes `(P.cka, …, P.expandPrg)` bounded by `(E.cka, …, E.expandPrg)`,
   plus general-`oa` mixture collapse lemmas (`fig8MixShortAuthV1G_le`, `fig8MixShortPrivV1G_le`,
   `fsAeadMixtureBoundG_le`, `fsAeadAuthMixtureCompBoundG_le`) reusable by L3 (`Composition`).
5. **Session cost, `ramTime`, and `RAMWidthOK` monotonicity** (`ramTime_mono`,
   `ramWidthOK_mono`, per-layer `ramTime ≤ sessionRAMTimeMax` bounds).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open scoped BigOperators ENNReal
open CryptoGames (MACScheme PRFPRNG WireAEAD)
open CryptoGames.CKA (DHFun advantage dhScheme)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec maxForwardJumps)
open CryptoGames.Ratchet (expandPRG extractPRF rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (MultiSlotIdsSpec lChainPRG lMultiWireRedOfIds lSaltPRF32
  lWire macForgeryProb prependIdsSlot)
open CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg spuriousStepTerm)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes CkaAdv Fig8AdvDF FsMaps PrngAdv PtPrfAdv SaltPrfAdv SessAdv
  SessionMaps WireAdv epoch0ChainForgeryTerm eps0IdealUnit fig8MixShortAuthV1G fig8MixShortPrivV1G
  fsAeadAuthMixtureCompBoundG fsAeadAuthSlotSumBoundG fsAeadMixtureBoundG fsRatchetCostBudgetN
  hiddenSaltMixtureBoundG hop2CreateCollTerm lintegral_congr_of_support prefixAdvAvg prefixPrfAvg
  prefixPrgAvg prefixWireAvg ratchetCostBudgetN ratchetFsAdapterBudgetN refineConst
  sessionAdvantageBoundG spkHopBudgetN spkLeakRedUBudgetN spkSwapCreationPointHitTerm
  spkSwapHiddenScalarGuessTerm spkSwapHybridCount spkSwapSpuriousStepTerm
  uniformStartMixtureBoundG)
open CryptoVerification.E2E.RAM (SessPrimArgs SessionRAMReds fsQ runAdv_isQueryBoundP
  sessionRAMTimeMax)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv fsSlotCount macForgeryTerm)
open MainSecurity (BitCodec RAMWidthOK)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open MeasureTheory (lintegral lintegral_const)

namespace Computational.Proofs.WordRAM.Session.AbstractBoundCollapse

/-! ## 1. Epoch and FS-AEAD slot index range lemmas -/

/-- For any gap `2 ≤ Δ` and target ceiling `tStar ≤ N`, every `tL ∈ admissibleLastLeakGuesses Δ tStar`
has `healEpoch tL ≤ N`. -/
theorem healEpoch_le_of_mem_admissibleLastLeakGuesses {Δ tStar N : ℕ} (hΔ : 2 ≤ Δ) (ht : tStar ≤ N)
    {tL : Option ℕ} (h : tL ∈ admissibleLastLeakGuesses Δ tStar) :
    healEpoch tL ≤ N := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at h
  rcases h with rfl | ⟨l, hl, rfl⟩
  · simp [healEpoch]
  · simp only [healEpoch]
    omega

theorem healEpoch_le_qep_add_two_of_auth {qep : ℕ} {tL : Option ℕ}
    (h : tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1)) :
    healEpoch tL ≤ qep + 2 :=
  healEpoch_le_of_mem_admissibleLastLeakGuesses (by omega) (by omega) h

theorem healEpoch_le_qep_add_two_of_priv {qep i : ℕ} (hi : i ∈ Finset.range ((qep + 1) + 1))
    {tL : Option ℕ} (h : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    healEpoch tL ≤ qep + 2 := by
  rw [Finset.mem_range] at hi
  exact healEpoch_le_of_mem_admissibleLastLeakGuesses (by omega) (by omega) h

theorem healEpoch_some_sub_two_le {qep t : ℕ} (ht : t ∈ Finset.Ico 2 ((qep + 1) + 2)) :
    healEpoch (some (t - 2)) ≤ qep + 2 := by
  rw [Finset.mem_Ico] at ht
  simp only [healEpoch]
  omega

theorem healEpoch_some_sub_three_le {qep t : ℕ} (ht : t ∈ Finset.Ico 3 ((qep + 1) + 2)) :
    healEpoch (some (t - 3)) ≤ qep + 2 := by
  rw [Finset.mem_Ico] at ht
  simp only [healEpoch]
  omega

theorem healEpoch_le_qep_add_two_of_df_u {qep : ℕ} {tL : Option ℕ}
    (h : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) :
    healEpoch tL ≤ qep + 2 :=
  healEpoch_le_of_mem_admissibleLastLeakGuesses (by omega) (by omega) h

/-- Every slot `j < fsSlotCount qR` maps to a chain index `slotToHybridHopIndex qR j / 2 < fsSlotCount qR`. -/
theorem slotToHybridHopIndex_div_two_lt {qR j : ℕ} (hj : j < fsSlotCount qR) :
    slotToHybridHopIndex qR j / 2 < fsSlotCount qR := by
  unfold fsSlotCount at hj ⊢
  unfold slotToHybridHopIndex
  split_ifs with hlt <;> omega

theorem slotToHybridHopIndex_div_two_lt_of_mem {qR j : ℕ}
    (hj : j ∈ Finset.range (fsSlotCount qR)) :
    slotToHybridHopIndex qR j / 2 < fsSlotCount qR :=
  slotToHybridHopIndex_div_two_lt (Finset.mem_range.mp hj)

/-! ## 2. Single-context (`oa = pure x`) collapse lemmas -/

@[simp] theorem prefixPrgAvg_pure {α R : Type} (x : α) (D : α → PRGScheme.PRGAdversary R) :
    prefixPrgAvg (pure x) D = D x := by
  funext r
  simp [prefixPrgAvg]

@[simp] theorem prefixPrfAvg_pure {α Input Tag : Type} (x : α)
    (D : α → MACScheme.PRFAdversary Input Tag) :
    prefixPrfAvg (pure x) D = D x := by
  simp [prefixPrfAvg]

@[simp] theorem prefixWireAvg_pure {α AD H M M' T : Type} (x : α)
    (A : α → WireAEAD.WireAdversary AD H M M' T) :
    prefixWireAvg (pure x) A = A x := by
  simp [prefixWireAvg]

@[simp] theorem prefixAdvAvg_pure {ι : Type} {spec : OracleSpec ι} {α β : Type} (x : α)
    (D : α → OracleComp (unifSpec + spec) β) :
    prefixAdvAvg (pure x) D = D x := by
  simp [prefixAdvAvg]

theorem lintegral_evalDist_pure_top {α : Type} (x : α) (f : α → ℝ≥0∞) :
    (letI : MeasurableSpace α := ⊤; ∫⁻ o, f o ∂𝒟[(pure x : ProbComp α)]) = f x := by
  let _ : MeasurableSpace α := ⊤
  have h1 := lintegral_congr_of_support (pure x : ProbComp α) f (fun _ => f x)
    (fun o ho => by simp at ho; subst ho; rfl)
  exact h1.trans (by simp [lintegral_const])

private theorem addL {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ + b₁ ≤ a₂ + b₂ :=
  add_le_add ha hb

private theorem mulL (c : ℝ≥0∞) {a₁ a₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) : c * a₁ ≤ c * a₂ :=
  mul_le_mul_of_nonneg_left ha zero_le

private theorem sumL {ι : Type} (s : Finset ι) {f g : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i :=
  Finset.sum_le_sum h

/-! ## 3. Scalar bound combinations matching `HeadlineAbstract` definitionally -/

/-- 8-field scalar insecurity tuple matching `Abstract.SessInSecValues`. -/
structure SessScalarVals where
  cka : ℝ≥0∞
  prng : ℝ≥0∞
  chainPrg : ℝ≥0∞
  saltPrf : ℝ≥0∞
  multiWireOtcca : ℝ≥0∞
  rootPrg : ℝ≥0∞
  extractPrf : ℝ≥0∞
  expandPrg : ℝ≥0∞

@[expose] noncomputable def fsSlotScalar (qR : ℕ) (E : SessScalarVals) : ℝ≥0∞ :=
  (∑ _k ∈ Finset.range (fsSlotCount qR), (E.chainPrg + 2 * E.saltPrf)) + 2 * E.multiWireOtcca

@[expose] noncomputable def fsPrivScalar (C : Crypto) (qR qd : ℕ) (E : SessScalarVals) : ℝ≥0∞ :=
  2 * fsSlotScalar qR E + 4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

@[expose] noncomputable def hiddenSaltScalar {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞)
    (E : SessScalarVals) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  (∑ _t ∈ Finset.Ico 2 ((qep + 1) + 2),
      (E.cka + E.prng + (∑ _j ∈ Finset.range q, fsSlotScalar qR E) + 2 * macForgeryTerm C q)) +
    (∑ _t ∈ Finset.Ico 3 ((qep + 1) + 2),
      (E.cka + E.prng + (∑ _j ∈ Finset.range q, fsSlotScalar qR E) + 2 * macForgeryTerm C q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ _par ∈ ({false, true} : Finset Bool),
      (E.cka +
        (∑ _t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (E.prng + (∑ _j ∈ Finset.range q, 2 * fsSlotScalar qR E))) +
        4 * macForgeryTerm C q)) +
    spuriousStepTerm C.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

@[expose] noncomputable def fig8AuthScalar (C : Crypto) (qep q : ℕ) (E : SessScalarVals) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (E.cka +
      (∑ _t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (2 * E.prng + ∑ _j ∈ Finset.range (q + 1), fsSlotScalar qR E)) +
      8 * macForgeryTerm C q)

@[expose] noncomputable def fig8PrivScalar (C : Crypto) (qep q : ℕ) (E : SessScalarVals) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    ((∑ _tL ∈ admissibleLastLeakGuesses (2 + 1) i, (2 * E.cka + 2 * E.cka + 2 * E.prng)) +
      fsPrivScalar C qR q E +
      2 * fsPrivScalar C qR q E)

@[expose] noncomputable def sessionBoundScalar {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (E : SessScalarVals) : ℝ≥0∞ :=
  (2 * fig8AuthScalar C qep q E +
      fig8PrivScalar C qep q E +
      2 * refineConst C Dh encPt q qep δ +
      2 * (E.rootPrg + q * eps0IdealUnit C.F) +
      2 * hiddenSaltScalar C Dh encPt qep q δ E +
      2 * E.rootPrg) +
    2 * E.extractPrf +
    2 * E.extractPrf +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ _j ∈ Finset.range spkSwapHybridCount, (E.expandPrg + E.extractPrf)) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-- Componentwise order on `SessScalarVals`. -/
structure SessScalarVals.Le (E₁ E₂ : SessScalarVals) : Prop where
  cka : E₁.cka ≤ E₂.cka
  prng : E₁.prng ≤ E₂.prng
  chainPrg : E₁.chainPrg ≤ E₂.chainPrg
  saltPrf : E₁.saltPrf ≤ E₂.saltPrf
  multiWireOtcca : E₁.multiWireOtcca ≤ E₂.multiWireOtcca
  rootPrg : E₁.rootPrg ≤ E₂.rootPrg
  extractPrf : E₁.extractPrf ≤ E₂.extractPrf
  expandPrg : E₁.expandPrg ≤ E₂.expandPrg

theorem fsSlotScalar_mono {qR : ℕ} {E₁ E₂ : SessScalarVals} (h : E₁.Le E₂) :
    fsSlotScalar qR E₁ ≤ fsSlotScalar qR E₂ :=
  addL (sumL _ fun _ _ => addL h.chainPrg (mulL 2 h.saltPrf)) (mulL 2 h.multiWireOtcca)

theorem fsPrivScalar_mono {C : Crypto} {qR qd : ℕ} {E₁ E₂ : SessScalarVals} (h : E₁.Le E₂) :
    fsPrivScalar C qR qd E₁ ≤ fsPrivScalar C qR qd E₂ :=
  addL (mulL 2 (fsSlotScalar_mono h)) le_rfl

theorem hiddenSaltScalar_mono {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {qep q : ℕ} {δ : ℝ≥0∞}
    {E₁ E₂ : SessScalarVals} (h : E₁.Le E₂) :
    hiddenSaltScalar C Dh encPt qep q δ E₁ ≤ hiddenSaltScalar C Dh encPt qep q δ E₂ := by
  have hfs := fsSlotScalar_mono (qR := min (2 * q) (q + 2)) h
  exact addL (addL (addL (addL
    (sumL _ fun _ _ => addL (addL (addL h.cka h.prng) (sumL _ fun _ _ => hfs)) le_rfl)
    (sumL _ fun _ _ => addL (addL (addL h.cka h.prng) (sumL _ fun _ _ => hfs)) le_rfl))
    (sumL _ fun _ _ => sumL _ fun _ _ =>
      addL (addL h.cka (sumL _ fun _ _ => addL h.prng (sumL _ fun _ _ => mulL 2 hfs))) le_rfl))
    le_rfl) le_rfl

theorem fig8AuthScalar_mono {C : Crypto} {qep q : ℕ} {E₁ E₂ : SessScalarVals} (h : E₁.Le E₂) :
    fig8AuthScalar C qep q E₁ ≤ fig8AuthScalar C qep q E₂ := by
  have hfs := fsSlotScalar_mono (qR := min (2 * q) (q + 2)) h
  exact mulL 2 (sumL _ fun _ _ =>
    addL (addL h.cka (sumL _ fun _ _ => addL (mulL 2 h.prng) (sumL _ fun _ _ => hfs))) le_rfl)

theorem fig8PrivScalar_mono {C : Crypto} {qep q : ℕ} {E₁ E₂ : SessScalarVals} (h : E₁.Le E₂) :
    fig8PrivScalar C qep q E₁ ≤ fig8PrivScalar C qep q E₂ := by
  have hfs := fsPrivScalar_mono (C := C) (qR := min (2 * q) (q + 2)) (qd := q) h
  exact mulL 2 (sumL _ fun _ _ =>
    addL (addL
      (sumL _ fun _ _ => addL (addL (mulL 2 h.cka) (mulL 2 h.cka)) (mulL 2 h.prng))
      hfs) (mulL 2 hfs))

theorem sessionBoundScalar_mono {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {qep q : ℕ} {δ : ℝ≥0∞}
    {E₁ E₂ : SessScalarVals} (h : E₁.Le E₂) :
    sessionBoundScalar C Dh encPt qep q δ E₁ ≤ sessionBoundScalar C Dh encPt qep q δ E₂ :=
  addL (addL (addL
    (addL (addL (addL (addL (addL
      (mulL 2 (fig8AuthScalar_mono h))
      (fig8PrivScalar_mono h))
      le_rfl)
      (mulL 2 (addL h.rootPrg le_rfl)))
      (mulL 2 (hiddenSaltScalar_mono h)))
      (mulL 2 h.rootPrg))
    (mulL 2 h.extractPrf))
    (mulL 2 h.extractPrf))
    (mulL 2 (addL (addL (addL (addL (addL
      le_rfl
      (sumL _ fun _ _ => addL h.expandPrg h.extractPrf))
      le_rfl) le_rfl) le_rfl) le_rfl))

/-! ## 4. General-`oa` multi-wire bounds & component collapse lemmas (reusable by L2 and L3) -/

/-- Leaf adversary class predicates for the 8 Session assumptions. -/
structure SessLeafPreds (Pt : Type) (ℓ : ℕ) where
  cka : CkaAdv Pt → Prop
  prng : PrngAdv Pt → Prop
  chainPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop
  saltPrf : SaltPrfAdv → Prop
  multiWireOtcca : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool → Prop
  rootPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop
  extractPrf : PtPrfAdv Pt → Prop
  expandPrg : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256) → Prop

/-- `E` upper-bounds every leaf advantage in `P` at the `evalSessInSecs` epoch/slot/query ranges. -/
structure SessLeafPredsBounded {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (qep q : ℕ) (P : SessLeafPreds Pt ℓ) (E : SessScalarVals) : Prop where
  cka_le : ∀ h_ep ≤ qep + 2, ∀ B : CkaAdv Pt,
    CryptoGames.CKA.MakesAtMostQueries B (2 + 2 * q) → P.cka B →
      advantage (dhScheme Dh) 1 h_ep B ≤ E.cka
  prng_le : ∀ B : PrngAdv Pt,
    CryptoGames.PRFPRNG.MakesAtMostQueries B (min (2 + 2 * q) (q + 3)) → P.prng B →
      PRFPRNG.advantage (rootPRNG C.F encPt) B ≤ E.prng
  chainPrg_le : ∀ idx < fsSlotCount (min (2 * q) (q + 2)),
    ∀ B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256), P.chainPrg B →
      (lChainPRG C.F idx).prgAdvantage B ≤ E.chainPrg
  saltPrf_le : ∀ B : SaltPrfAdv, P.saltPrf B →
    (lSaltPRF32 C.F).prfAdvantage B ≤ E.saltPrf
  multiWireOtcca_le : ∀ B : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool,
    P.multiWireOtcca B →
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT B) ≤ E.multiWireOtcca
  rootPrg_le : ∀ B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256), P.rootPrg B →
    (rootKdfAsPrg C.F (encPt 0)).prgAdvantage B ≤ E.rootPrg
  extractPrf_le : ∀ B : PtPrfAdv Pt, P.extractPrf B →
    (extractPRF C.F encPt).prfAdvantage B ≤ E.extractPrf
  expandPrg_le : ∀ B : PRGScheme.PRGAdversary (BitVec 256 × BitVec 256), P.expandPrg B →
    (expandPRG C.F).prgAdvantage B ≤ E.expandPrg

/-- Plain-map multi-wire FS-AEAD per-session authentication mixture bound (matches
`MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW` on `dslMaps` by `rfl`). -/
@[expose] noncomputable def fsAeadAuthMixtureCompBoundGMW {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {α : Type} (C : Crypto) (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (qR : ℕ)
    (M : α → FsMaps Pt ℓ) (A : Bool → Bool → α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    ((lChainPRG C.F (m / 2)).prgAdvantage
        (prefixPrgAvg oa fun o => (M o).prgRedAuth m ((M o).pubRed (A false la o))) +
      2 * (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRedAuth la ((M o).pubRed (A false la o))))))) +
    ((lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (ida o, idb o) ((M o).multiRedAuth false ((M o).pubRed (A true false o))))) +
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (ida o, idb o) ((M o).multiRedAuth true ((M o).pubRed (A true true o))))))

/-- Plain-map multi-wire FS-AEAD privacy mixture bound (matches
`MultiWireSessionBridge.fsAeadMixtureBoundMW` on `dslMaps` by `rfl`). -/
@[expose] noncomputable def fsAeadMixtureBoundGMW {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (qR qd : ℕ)
    (M : α → FsMaps Pt ℓ) (A : α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ((∑ j ∈ Finset.range (fsSlotCount qR),
        let m := slotToHybridHopIndex qR j
        let la := isLookaheadHop m
        ((lChainPRG C.F (m / 2)).prgAdvantage
            (prefixPrgAvg oa fun o => (M o).prgRedZero m ((M o).pubRed (A o))) +
          2 * (lSaltPRF32 C.F).prfAdvantage
            (prefixPrfAvg oa fun o =>
              (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRed la ((M o).pubRed (A o))))))) +
      ((lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (ida o, idb o) ((M o).multiRed false ((M o).pubRed (A o))))) +
        (lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (ida o, idb o) ((M o).multiRed true ((M o).pubRed (A o))))))) +
    4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- Plain-map multi-wire Fig. 8 authentication mixture bound (matches
`MultiWireFig8Mix.fig8MixShortAuthV1MW` on `dslMaps` by `rfl`). -/
@[expose] noncomputable def fig8MixShortAuthV1GMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (M o).simFig8 (A o)
  let challAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.challSim (simAdv o)
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o => (M o).fig8.redCKAAuth tL (challAdv o)) +
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => (M o).fig8.redPRNGAuth tL t (challAdv o)) +
          ∑ j ∈ Finset.range (q + 1),
            fsAeadAuthMixtureCompBoundGMW Z protoSignalCodec encT oa ida idb qR (fun o => (M o).fs)
              (fun stage la o => (M o).fig8.redFSAuth stage la j tL t (challAdv o)))) +
      8 * macForgeryTerm Z q)

/-- Plain-map multi-wire Fig. 8 privacy mixture bound (matches
`MultiWireFig8Mix.fig8MixShortPrivV1MW` on `dslMaps` by `rfl`). -/
@[expose] noncomputable def fig8MixShortPrivV1GMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (M o).simFig8 (A o)
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    let privAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.privRedB i (simAdv o)
    ((∑ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (2 * advantage (dhScheme Dh) 1 (healEpoch tL)
              (prefixAdvAvg oa fun o => (M o).fig8.redCKAPriv tL i (privAdv o)) +
          2 * advantage (dhScheme Dh) 1 (healEpoch tL)
              (prefixAdvAvg oa fun o => (M o).fig8.redCKAPrivU tL i (privAdv o)) +
          2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => (M o).fig8.redPRNGPriv tL i (privAdv o)))) +
      fsAeadMixtureBoundGMW Z protoSignalCodec encT oa ida idb qR q (fun o => (M o).fs)
        (fun o => (M o).fig8.redFSPriv i (privAdv o)) +
      2 * fsAeadMixtureBoundGMW Z protoSignalCodec encT oa ida idb qR q (fun o => (M o).fs)
        (fun o => (M o).fig8.redFSPrivCoin i (privAdv o)))

theorem fsAeadAuthMixtureCompBoundGMW_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (C : Crypto) (encT : Pt → PublicKey) (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qR : ℕ) (E : SessScalarVals)
    (M : α → FsMaps Pt ℓ) (A : Bool → Bool → α → FsAdv Pt ℓ)
    (hChain : ∀ j ∈ Finset.range (fsSlotCount qR),
      let m := slotToHybridHopIndex qR j
      let la := isLookaheadHop m
      (lChainPRG C.F (m / 2)).prgAdvantage
        (prefixPrgAvg oa fun o => (M o).prgRedAuth m ((M o).pubRed (A false la o))) ≤ E.chainPrg)
    (hSalt : ∀ j ∈ Finset.range (fsSlotCount qR),
      let m := slotToHybridHopIndex qR j
      let la := isLookaheadHop m
      (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRedAuth la ((M o).pubRed (A false la o))))) ≤
        E.saltPrf)
    (hWire : ∀ la : Bool,
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (ida o, idb o) ((M o).multiRedAuth la ((M o).pubRed (A true la o))))) ≤
        E.multiWireOtcca) :
    fsAeadAuthMixtureCompBoundGMW C protoSignalCodec encT oa ida idb qR M A ≤ fsSlotScalar qR E := by
  unfold fsAeadAuthMixtureCompBoundGMW fsSlotScalar
  refine addL (sumL _ fun j hj => addL (hChain j hj) (mulL 2 (hSalt j hj))) ?_
  calc _ ≤ E.multiWireOtcca + E.multiWireOtcca := addL (hWire false) (hWire true)
    _ = 2 * E.multiWireOtcca := (two_mul _).symm

theorem fsAeadMixtureBoundGMW_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (C : Crypto) (encT : Pt → PublicKey) (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qR qd : ℕ) (E : SessScalarVals)
    (M : α → FsMaps Pt ℓ) (A : α → FsAdv Pt ℓ)
    (hChain : ∀ j ∈ Finset.range (fsSlotCount qR),
      (lChainPRG C.F (slotToHybridHopIndex qR j / 2)).prgAdvantage
        (prefixPrgAvg oa fun o =>
          (M o).prgRedZero (slotToHybridHopIndex qR j) ((M o).pubRed (A o))) ≤ E.chainPrg)
    (hSalt : ∀ j ∈ Finset.range (fsSlotCount qR),
      let m := slotToHybridHopIndex qR j
      let la := isLookaheadHop m
      (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRed la ((M o).pubRed (A o))))) ≤ E.saltPrf)
    (hWire : ∀ la : Bool,
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (ida o, idb o) ((M o).multiRed la ((M o).pubRed (A o))))) ≤
        E.multiWireOtcca) :
    fsAeadMixtureBoundGMW C protoSignalCodec encT oa ida idb qR qd M A ≤ fsPrivScalar C qR qd E := by
  unfold fsAeadMixtureBoundGMW fsPrivScalar fsSlotScalar
  refine addL (mulL 2 (addL (sumL _ fun j hj => addL (hChain j hj) (mulL 2 (hSalt j hj))) ?_)) le_rfl
  calc _ ≤ E.multiWireOtcca + E.multiWireOtcca := addL (hWire false) (hWire true)
    _ = 2 * E.multiWireOtcca := (two_mul _).symm

/-- Plain-map multi-wire mixture-averaged `DeliverForge` (`hiddenSalt`) bound (matches
`HeadlineSessionMix.hiddenSaltMixAvgMW` on `dslMaps` by `rfl`). -/
@[expose] noncomputable def hiddenSaltMixAvgGMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α)
    (ida idb : α → IdentityKey) (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let dfAdv : α → Fig8AdvDF Pt ℓ := fun o => (M o).simDeliverForge (A o)
  let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o => (M o).challSimDF (dfAdv o)
  (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 2)
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) +
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o)) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundGMW Z protoSignalCodec encT oa ida idb qR (fun o => (M o).fs)
            (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))) +
        2 * macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 3)
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) +
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o)) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundGMW Z protoSignalCodec encT oa ida idb qR (fun o => (M o).fs)
            (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))) +
        2 * macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka_u tL par (challAdvDF o)) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => (M o).B_prng_u tL par t (challAdvDF o)) +
            (∑ j ∈ Finset.range q,
              2 * fsAeadAuthMixtureCompBoundGMW Z protoSignalCodec encT oa ida idb qR
                (fun o => (M o).fs)
                (fun stage la o => (M o).B_fs_u stage la j tL par t (challAdvDF o))))) +
        4 * macForgeryTerm Z q)) +
    spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- Plain-map multi-wire mixture-averaged Session bound (matches
`HeadlineSessionMix.sessionAdvantageMixAvgMW` on `dslMaps` by `rfl`). -/
@[expose] noncomputable def sessionAdvantageMixAvgGMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α)
    (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  (2 * fig8MixShortAuthV1GMW C Dh encPt encT qep q oa ida idb M (fun o => refuseCorrB0 (A o)) +
      fig8MixShortPrivV1GMW C Dh encPt encT qep q oa ida idb M (fun o => refuseCorrB0 (A o)) +
      2 * refineConst C Dh encPt q qep δ +
      2 * ((rootKdfAsPrg C.F (encPt 0)).prgAdvantage
            (prefixPrgAvg oa fun o => (M o).epoch0Red (refuseCorrB0 (A o))) +
          q * eps0IdealUnit C.F) +
      2 * hiddenSaltMixAvgGMW C Dh encPt encT qep q δ oa ida idb M (fun o => refuseCorrB0 (A o)) +
      2 * (rootKdfAsPrg C.F (encPt 0)).prgAdvantage
          (prefixPrgAvg oa fun o => (M o).uniformStartRed (refuseCorrB0 (A o)))) +
    2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => (M o).spk.spkLeakRed (s o) (A o))) +
    2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))) +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((expandPRG C.F).prgAdvantage
            (prefixPrgAvg oa (fun o => (M o).spk.hop2PrgRedK j (s o) (A o))) +
          (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa (fun o => (M o).spk.hop2PrfRedK j (s o) (A o))))) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-- Mixture-averaged `DeliverForge` (`hiddenSalt`) bound over `SessionMaps` (legacy scalarized
per-slot wire form, kept for compatibility with existing congruence helpers). -/
@[expose] noncomputable def hiddenSaltMixAvgG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let dfAdv : α → Fig8AdvDF Pt ℓ := fun o => (M o).simDeliverForge (A o)
  let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o => (M o).challSimDF (dfAdv o)
  (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 2)
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) +
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o)) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundG Z protoSignalCodec oa qR (fun o => (M o).fs)
            (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))) +
        4 * macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 3)
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) +
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o)) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundG Z protoSignalCodec oa qR (fun o => (M o).fs)
            (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))) +
        4 * macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => (M o).B_cka_u tL par (challAdvDF o)) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => (M o).B_prng_u tL par t (challAdvDF o)) +
            (∑ j ∈ Finset.range q,
              fsAeadAuthMixtureCompBoundG Z protoSignalCodec oa qR (fun o => (M o).fs)
                (fun stage la o => (M o).B_fs_u stage la j tL par t (challAdvDF o))))) +
        4 * macForgeryTerm Z q)) +
    spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- At `oa = pure x`, `hiddenSaltMixAvgG` agrees identically with `hiddenSaltMixtureBoundG`. -/
theorem hiddenSaltMixAvgG_pure_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (x : α) (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) :
    hiddenSaltMixAvgG Z Dh encPt qep q δ (pure x) M A =
      hiddenSaltMixtureBoundG Z Dh encPt qep q δ (pure x) M A := by
  unfold hiddenSaltMixAvgG hiddenSaltMixtureBoundG fsAeadAuthMixtureCompBoundG fsAeadAuthSlotSumBoundG
  simp only [prefixAdvAvg_pure, prefixPrgAvg_pure, prefixPrfAvg_pure, prefixWireAvg_pure,
    lintegral_evalDist_pure_top]

/-- Mixture-averaged `sessionAdvantageBoundG` replacing `hiddenSaltMixtureBoundG` with
`hiddenSaltMixAvgG` (legacy scalarized per-slot wire form). -/
@[expose] noncomputable def sessionAdvantageMixAvgG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (s : α → BitVec 256)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ) : ℝ≥0∞ :=
  (2 * fig8MixShortAuthV1G C Dh encPt qep q oa M (fun o => refuseCorrB0 (A o)) +
      fig8MixShortPrivV1G C Dh encPt qep q oa M (fun o => refuseCorrB0 (A o)) +
      2 * refineConst C Dh encPt q qep δ +
      2 * ((rootKdfAsPrg C.F (encPt 0)).prgAdvantage
            (prefixPrgAvg oa fun o => (M o).epoch0Red (refuseCorrB0 (A o))) +
          q * eps0IdealUnit C.F) +
      2 * hiddenSaltMixAvgG C Dh encPt qep q δ oa M (fun o => refuseCorrB0 (A o)) +
      2 * (rootKdfAsPrg C.F (encPt 0)).prgAdvantage
          (prefixPrgAvg oa fun o => (M o).uniformStartRed (refuseCorrB0 (A o)))) +
    2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => (M o).spk.spkLeakRed (s o) (A o))) +
    2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))) +
    2 * (epoch0ChainForgeryTerm C.F q +
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((expandPRG C.F).prgAdvantage
            (prefixPrgAvg oa (fun o => (M o).spk.hop2PrgRedK j (s o) (A o))) +
          (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa (fun o => (M o).spk.hop2PrfRedK j (s o) (A o))))) +
      hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
      spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-- General-`oa` FS-AEAD auth-slot mixture membership in `P` (hoisted multi-wire OT-CCA outside
the per-slot sum). -/
@[expose] def FsSlotAuthMixInPreds {Pt : Type} {ℓ : ℕ} {α : Type} (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qR : ℕ)
    (P : SessLeafPreds Pt ℓ) (M : α → FsMaps Pt ℓ)
    (A : Bool → Bool → α → FsAdv Pt ℓ) : Prop :=
  (∀ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    P.chainPrg (prefixPrgAvg oa fun o => (M o).prgRedAuth m ((M o).pubRed (A false la o))) ∧
      P.saltPrf (prefixPrfAvg oa fun o =>
        (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRedAuth la ((M o).pubRed (A false la o)))))) ∧
  (∀ la : Bool,
    P.multiWireOtcca (prefixAdvAvg oa fun o =>
      prependIdsSlot (ida o, idb o) ((M o).multiRedAuth la ((M o).pubRed (A true la o)))))

/-- General-`oa` FS-AEAD priv-slot mixture membership in `P` (hoisted multi-wire OT-CCA outside
the per-slot sum). -/
@[expose] def FsPrivMixInPreds {Pt : Type} {ℓ : ℕ} {α : Type} (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qR : ℕ)
    (P : SessLeafPreds Pt ℓ) (M : α → FsMaps Pt ℓ) (A : α → FsAdv Pt ℓ) : Prop :=
  (∀ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    P.chainPrg (prefixPrgAvg oa fun o => (M o).prgRedZero m ((M o).pubRed (A o))) ∧
      P.saltPrf (prefixPrfAvg oa fun o =>
        (M o).lSaltRed ((M o).slotSaltRed m ((M o).multiRed la ((M o).pubRed (A o)))))) ∧
  (∀ la : Bool,
    P.multiWireOtcca (prefixAdvAvg oa fun o =>
      prependIdsSlot (ida o, idb o) ((M o).multiRed la ((M o).pubRed (A o)))))

/-- General-`oa` mixture leaf membership obligations for `sessionAdvantageMixAvgGMW` (reusable by L3). -/
structure SessMixMapsInPreds {Pt : Type} {ℓ : ℕ} {α : Type} (oa : ProbComp α)
    (ida idb : α → IdentityKey) (qep q : ℕ)
    (s : α → BitVec 256) (P : SessLeafPreds Pt ℓ) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) : Prop where
  fig8Auth :
    let qR := min (2 * q) (q + 2)
    let challAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.challSim ((M o).simFig8 (refuseCorrB0 (A o)))
    ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      (CryptoGames.CKA.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).fig8.redCKAAuth tL (challAdv o)) (2 + 2 * q) ∧
        P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAAuth tL (challAdv o))) ∧
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (CryptoGames.PRFPRNG.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).fig8.redPRNGAuth tL t (challAdv o))
            (min (2 + 2 * q) (q + 3)) ∧
          P.prng (prefixAdvAvg oa fun o => (M o).fig8.redPRNGAuth tL t (challAdv o))) ∧
        ∀ j ∈ Finset.range (q + 1),
          FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
            (fun stage la o => (M o).fig8.redFSAuth stage la j tL t (challAdv o))
  fig8Priv :
    let qR := min (2 * q) (q + 2)
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (M o).simFig8 (refuseCorrB0 (A o))
    ∀ i ∈ Finset.range ((qep + 1) + 1),
      let privAdv : α → Fig8Adv Pt ℓ := fun o => (M o).fig8.privRedB i (simAdv o)
      (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (CryptoGames.CKA.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).fig8.redCKAPriv tL i (privAdv o)) (2 + 2 * q) ∧
          P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAPriv tL i (privAdv o))) ∧
        (CryptoGames.CKA.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).fig8.redCKAPrivU tL i (privAdv o)) (2 + 2 * q) ∧
          P.cka (prefixAdvAvg oa fun o => (M o).fig8.redCKAPrivU tL i (privAdv o))) ∧
        (CryptoGames.PRFPRNG.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).fig8.redPRNGPriv tL i (privAdv o))
            (min (2 + 2 * q) (q + 3)) ∧
          P.prng (prefixAdvAvg oa fun o => (M o).fig8.redPRNGPriv tL i (privAdv o)))) ∧
      FsPrivMixInPreds oa ida idb qR P (fun o => (M o).fs)
        (fun o => (M o).fig8.redFSPriv i (privAdv o)) ∧
      FsPrivMixInPreds oa ida idb qR P (fun o => (M o).fs)
        (fun o => (M o).fig8.redFSPrivCoin i (privAdv o))
  hiddenSalt2 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL := some (t - 2)
      (CryptoGames.CKA.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) (2 + 2 * q) ∧
        P.cka (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o))) ∧
      (CryptoGames.PRFPRNG.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o))
          (min (2 + 2 * q) (q + 3)) ∧
        P.prng (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o))) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
          (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))
  hiddenSalt3 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL := some (t - 3)
      (CryptoGames.CKA.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o)) (2 + 2 * q) ∧
        P.cka (prefixAdvAvg oa fun o => (M o).B_cka tL t (challAdvDF o))) ∧
      (CryptoGames.PRFPRNG.MakesAtMostQueries
          (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o))
          (min (2 + 2 * q) (q + 3)) ∧
        P.prng (prefixAdvAvg oa fun o => (M o).B_prng tL t (challAdvDF o))) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
          (fun stage la o => (M o).B_fs stage la j tL t (challAdvDF o))
  hiddenSaltU :
    let qR := min (2 * q) (q + 2)
    let challAdvDF : α → Fig8AdvDF Pt ℓ := fun o =>
      (M o).challSimDF ((M o).simDeliverForge (refuseCorrB0 (A o)))
    ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1),
      ∀ par ∈ ({false, true} : Finset Bool),
        (CryptoGames.CKA.MakesAtMostQueries
            (prefixAdvAvg oa fun o => (M o).B_cka_u tL par (challAdvDF o)) (2 + 2 * q) ∧
          P.cka (prefixAdvAvg oa fun o => (M o).B_cka_u tL par (challAdvDF o))) ∧
        ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (CryptoGames.PRFPRNG.MakesAtMostQueries
              (prefixAdvAvg oa fun o => (M o).B_prng_u tL par t (challAdvDF o))
              (min (2 + 2 * q) (q + 3)) ∧
            P.prng (prefixAdvAvg oa fun o => (M o).B_prng_u tL par t (challAdvDF o))) ∧
          ∀ j ∈ Finset.range q,
            FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs)
              (fun stage la o => (M o).B_fs_u stage la j tL par t (challAdvDF o))
  epoch0 : P.rootPrg (prefixPrgAvg oa fun o => (M o).epoch0Red (refuseCorrB0 (A o)))
  uniformStart : P.rootPrg (prefixPrgAvg oa fun o => (M o).uniformStartRed (refuseCorrB0 (A o)))
  spkLeak : P.extractPrf (prefixPrfAvg oa fun o => (M o).spk.spkLeakRed (s o) (A o))
  spkLeakU :
    P.extractPrf (prefixPrfAvg oa fun o =>
      (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))
  hop2Prg :
    ∀ j ∈ Finset.range spkSwapHybridCount,
      P.expandPrg (prefixPrgAvg oa fun o => (M o).spk.hop2PrgRedK j (s o) (A o))
  hop2Prf :
    ∀ j ∈ Finset.range spkSwapHybridCount,
      P.extractPrf (prefixPrfAvg oa fun o => (M o).spk.hop2PrfRedK j (s o) (A o))

/-- **General-`oa` multi-wire mixture collapse** (for L2, L3, and Main): bounds
`sessionAdvantageMixAvgGMW` by `sessionBoundScalar` whenever all `prefix*Avg oa` leaf adversaries
belong to `P` bounded by `E`. -/
theorem sessionAdvantageMixAvgGMW_le_of_preds {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (M : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (P : SessLeafPreds Pt ℓ) (E : SessScalarVals)
    (hM : SessMixMapsInPreds oa ida idb qep q s P M A)
    (hE : SessLeafPredsBounded C Dh encPt encT qep q P E) :
    sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ oa ida idb s M A ≤
      sessionBoundScalar C Dh encPt qep q δ E := by
  let qR := min (2 * q) (q + 2)
  have hSlotAuthMix : ∀ B : Bool → Bool → α → FsAdv Pt ℓ,
      FsSlotAuthMixInPreds oa ida idb qR P (fun o => (M o).fs) B →
        fsAeadAuthMixtureCompBoundGMW C protoSignalCodec encT oa ida idb qR (fun o => (M o).fs) B ≤
          fsSlotScalar qR E := by
    intro B hB
    exact fsAeadAuthMixtureCompBoundGMW_le C encT oa ida idb qR E (fun o => (M o).fs) B
      (fun k hk => hE.chainPrg_le _ (slotToHybridHopIndex_div_two_lt_of_mem hk) _ (hB.1 k hk).1)
      (fun k hk => hE.saltPrf_le _ (hB.1 k hk).2)
      (fun la => hE.multiWireOtcca_le _ (hB.2 la))
  have hSlotPrivMix : ∀ B : α → FsAdv Pt ℓ,
      FsPrivMixInPreds oa ida idb qR P (fun o => (M o).fs) B →
        fsAeadMixtureBoundGMW C protoSignalCodec encT oa ida idb qR q (fun o => (M o).fs) B ≤
          fsPrivScalar C qR q E := by
    intro B hB
    exact fsAeadMixtureBoundGMW_le C encT oa ida idb qR q E (fun o => (M o).fs) B
      (fun k hk => hE.chainPrg_le _ (slotToHybridHopIndex_div_two_lt_of_mem hk) _ (hB.1 k hk).1)
      (fun k hk => hE.saltPrf_le _ (hB.1 k hk).2)
      (fun la => hE.multiWireOtcca_le _ (hB.2 la))
  have hAuth :
      fig8MixShortAuthV1GMW C Dh encPt encT qep q oa ida idb M (fun o => refuseCorrB0 (A o)) ≤
        fig8AuthScalar C qep q E :=
    mulL 2 (sumL _ fun tL htL =>
      addL (addL
        (hE.cka_le _ (healEpoch_le_qep_add_two_of_auth htL) _
          (hM.fig8Auth tL htL).1.1 (hM.fig8Auth tL htL).1.2)
        (sumL _ fun t ht =>
          addL
            (mulL 2 (hE.prng_le _ ((hM.fig8Auth tL htL).2 t ht).1.1
              ((hM.fig8Auth tL htL).2 t ht).1.2))
            (sumL _ fun j hj => hSlotAuthMix _ (((hM.fig8Auth tL htL).2 t ht).2 j hj))))
        le_rfl)
  have hPriv :
      fig8MixShortPrivV1GMW C Dh encPt encT qep q oa ida idb M (fun o => refuseCorrB0 (A o)) ≤
        fig8PrivScalar C qep q E :=
    mulL 2 (sumL _ fun i hi =>
      addL (addL
        (sumL _ fun tL htL =>
          addL (addL
            (mulL 2 (hE.cka_le _ (healEpoch_le_qep_add_two_of_priv hi htL) _
              ((hM.fig8Priv i hi).1 tL htL).1.1 ((hM.fig8Priv i hi).1 tL htL).1.2))
            (mulL 2 (hE.cka_le _ (healEpoch_le_qep_add_two_of_priv hi htL) _
              ((hM.fig8Priv i hi).1 tL htL).2.1.1 ((hM.fig8Priv i hi).1 tL htL).2.1.2)))
            (mulL 2 (hE.prng_le _ ((hM.fig8Priv i hi).1 tL htL).2.2.1
              ((hM.fig8Priv i hi).1 tL htL).2.2.2)))
        (hSlotPrivMix _ (hM.fig8Priv i hi).2.1))
        (mulL 2 (hSlotPrivMix _ (hM.fig8Priv i hi).2.2)))
  have hHid :
      hiddenSaltMixAvgGMW C Dh encPt encT qep q δ oa ida idb M (fun o => refuseCorrB0 (A o)) ≤
        hiddenSaltScalar C Dh encPt qep q δ E :=
    addL (addL (addL (addL
      (sumL _ fun t ht =>
        addL (addL (addL
          (hE.cka_le _ (healEpoch_some_sub_two_le ht) _
            (hM.hiddenSalt2 t ht).1.1 (hM.hiddenSalt2 t ht).1.2)
          (hE.prng_le _ (hM.hiddenSalt2 t ht).2.1.1 (hM.hiddenSalt2 t ht).2.1.2))
          (sumL _ fun j hj => hSlotAuthMix _ ((hM.hiddenSalt2 t ht).2.2 j hj)))
          le_rfl)
      (sumL _ fun t ht =>
        addL (addL (addL
          (hE.cka_le _ (healEpoch_some_sub_three_le ht) _
            (hM.hiddenSalt3 t ht).1.1 (hM.hiddenSalt3 t ht).1.2)
          (hE.prng_le _ (hM.hiddenSalt3 t ht).2.1.1 (hM.hiddenSalt3 t ht).2.1.2))
          (sumL _ fun j hj => hSlotAuthMix _ ((hM.hiddenSalt3 t ht).2.2 j hj)))
          le_rfl))
      (sumL _ fun tL htL => sumL _ fun par hpar =>
        addL (addL
          (hE.cka_le _ (healEpoch_le_qep_add_two_of_df_u htL) _
            (hM.hiddenSaltU tL htL par hpar).1.1 (hM.hiddenSaltU tL htL par hpar).1.2)
          (sumL _ fun t ht =>
            addL
              (hE.prng_le _ ((hM.hiddenSaltU tL htL par hpar).2 t ht).1.1
                ((hM.hiddenSaltU tL htL par hpar).2 t ht).1.2)
              (sumL _ fun j hj =>
                mulL 2 (hSlotAuthMix _ (((hM.hiddenSaltU tL htL par hpar).2 t ht).2 j hj)))))
          le_rfl))
      le_rfl) le_rfl
  exact addL (addL (addL
    (addL (addL (addL (addL (addL
      (mulL 2 hAuth)
      hPriv)
      le_rfl)
      (mulL 2 (addL (hE.rootPrg_le _ hM.epoch0) le_rfl)))
      (mulL 2 hHid))
      (mulL 2 (hE.rootPrg_le _ hM.uniformStart)))
    (mulL 2 (hE.extractPrf_le _ hM.spkLeak)))
    (mulL 2 (hE.extractPrf_le _ hM.spkLeakU)))
    (mulL 2 (addL (addL (addL (addL (addL
      le_rfl
      (sumL _ fun j hj => addL (hE.expandPrg_le _ (hM.hop2Prg j hj))
        (hE.extractPrf_le _ (hM.hop2Prf j hj))))
      le_rfl) le_rfl) le_rfl) le_rfl))

/-! ## 5. Single-session (`oa = pure ()`) membership & full `sessionAdvantageMixAvgGMW` collapse -/

/-- All FS-AEAD auth-slot leaf adversaries produced from `A` lie in `P` (hoisted multi-wire). -/
@[expose] def FsSlotAuthInPreds {Pt : Type} {ℓ : ℕ} (idA idB : IdentityKey) (qR : ℕ)
    (P : SessLeafPreds Pt ℓ) (M : FsMaps Pt ℓ) (A : Bool → Bool → FsAdv Pt ℓ) : Prop :=
  (∀ k ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR k
    let la := isLookaheadHop m
    P.chainPrg (M.prgRedAuth m (M.pubRed (A false la))) ∧
      P.saltPrf (M.lSaltRed (M.slotSaltRed m (M.multiRedAuth la (M.pubRed (A false la)))))) ∧
  (∀ la : Bool,
    P.multiWireOtcca (prependIdsSlot (idA, idB) (M.multiRedAuth la (M.pubRed (A true la)))))

/-- All FS-AEAD priv-slot leaf adversaries produced from `A` lie in `P` (hoisted multi-wire). -/
@[expose] def FsPrivInPreds {Pt : Type} {ℓ : ℕ} (idA idB : IdentityKey) (qR : ℕ)
    (P : SessLeafPreds Pt ℓ) (M : FsMaps Pt ℓ) (A : FsAdv Pt ℓ) : Prop :=
  (∀ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    P.chainPrg (M.prgRedZero m (M.pubRed A)) ∧
      P.saltPrf (M.lSaltRed (M.slotSaltRed m (M.multiRed la (M.pubRed A))))) ∧
  (∀ la : Bool,
    P.multiWireOtcca (prependIdsSlot (idA, idB) (M.multiRed la (M.pubRed A))))

/-- Every leaf assumption adversary constructed by `M : SessionMaps Pt ℓ` at `(idA, idB, qep, q, s, A)`
lies in the corresponding leaf predicate of `P` and satisfies the CKA/PRNG query bounds `(2 + 2 * q)` /
`min (2 + 2 * q) (q + 3)`. -/
structure SessMapsInPreds {Pt : Type} {ℓ : ℕ} (idA idB : IdentityKey) (qep q : ℕ) (s : BitVec 256)
    (P : SessLeafPreds Pt ℓ) (M : SessionMaps Pt ℓ) (A : SessAdv ℓ) : Prop where
  fig8Auth :
    let qR := min (2 * q) (q + 2)
    let challAdv := M.fig8.challSim (M.simFig8 (refuseCorrB0 A))
    ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      (CryptoGames.CKA.MakesAtMostQueries (M.fig8.redCKAAuth tL challAdv) (2 + 2 * q) ∧
        P.cka (M.fig8.redCKAAuth tL challAdv)) ∧
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (CryptoGames.PRFPRNG.MakesAtMostQueries (M.fig8.redPRNGAuth tL t challAdv)
            (min (2 + 2 * q) (q + 3)) ∧
          P.prng (M.fig8.redPRNGAuth tL t challAdv)) ∧
        ∀ j ∈ Finset.range (q + 1),
          FsSlotAuthInPreds idA idB qR P M.fs
            (fun stage la => M.fig8.redFSAuth stage la j tL t challAdv)
  fig8Priv :
    let qR := min (2 * q) (q + 2)
    let simAdv := M.simFig8 (refuseCorrB0 A)
    ∀ i ∈ Finset.range ((qep + 1) + 1),
      let privAdv := M.fig8.privRedB i simAdv
      (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (CryptoGames.CKA.MakesAtMostQueries (M.fig8.redCKAPriv tL i privAdv) (2 + 2 * q) ∧
          P.cka (M.fig8.redCKAPriv tL i privAdv)) ∧
        (CryptoGames.CKA.MakesAtMostQueries (M.fig8.redCKAPrivU tL i privAdv) (2 + 2 * q) ∧
          P.cka (M.fig8.redCKAPrivU tL i privAdv)) ∧
        (CryptoGames.PRFPRNG.MakesAtMostQueries (M.fig8.redPRNGPriv tL i privAdv)
            (min (2 + 2 * q) (q + 3)) ∧
          P.prng (M.fig8.redPRNGPriv tL i privAdv))) ∧
      FsPrivInPreds idA idB qR P M.fs (M.fig8.redFSPriv i privAdv) ∧
      FsPrivInPreds idA idB qR P M.fs (M.fig8.redFSPrivCoin i privAdv)
  hiddenSalt2 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL := some (t - 2)
      (CryptoGames.CKA.MakesAtMostQueries (M.B_cka tL t challAdvDF) (2 + 2 * q) ∧
        P.cka (M.B_cka tL t challAdvDF)) ∧
      (CryptoGames.PRFPRNG.MakesAtMostQueries (M.B_prng tL t challAdvDF)
          (min (2 + 2 * q) (q + 3)) ∧
        P.prng (M.B_prng tL t challAdvDF)) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthInPreds idA idB qR P M.fs (fun stage la => M.B_fs stage la j tL t challAdvDF)
  hiddenSalt3 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL := some (t - 3)
      (CryptoGames.CKA.MakesAtMostQueries (M.B_cka tL t challAdvDF) (2 + 2 * q) ∧
        P.cka (M.B_cka tL t challAdvDF)) ∧
      (CryptoGames.PRFPRNG.MakesAtMostQueries (M.B_prng tL t challAdvDF)
          (min (2 + 2 * q) (q + 3)) ∧
        P.prng (M.B_prng tL t challAdvDF)) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthInPreds idA idB qR P M.fs (fun stage la => M.B_fs stage la j tL t challAdvDF)
  hiddenSaltU :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1),
      ∀ par ∈ ({false, true} : Finset Bool),
        (CryptoGames.CKA.MakesAtMostQueries (M.B_cka_u tL par challAdvDF) (2 + 2 * q) ∧
          P.cka (M.B_cka_u tL par challAdvDF)) ∧
        ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (CryptoGames.PRFPRNG.MakesAtMostQueries (M.B_prng_u tL par t challAdvDF)
              (min (2 + 2 * q) (q + 3)) ∧
            P.prng (M.B_prng_u tL par t challAdvDF)) ∧
          ∀ j ∈ Finset.range q,
            FsSlotAuthInPreds idA idB qR P M.fs
              (fun stage la => M.B_fs_u stage la j tL par t challAdvDF)
  epoch0 : P.rootPrg (M.epoch0Red (refuseCorrB0 A))
  uniformStart : P.rootPrg (M.uniformStartRed (refuseCorrB0 A))
  spkLeak : P.extractPrf (M.spk.spkLeakRed s A)
  spkLeakU : P.extractPrf (M.spk.spkLeakRedU (fun x => M.spk.spkLeakRed x A))
  hop2Prg : ∀ j ∈ Finset.range spkSwapHybridCount, P.expandPrg (M.spk.hop2PrgRedK j s A)
  hop2Prf : ∀ j ∈ Finset.range spkSwapHybridCount, P.extractPrf (M.spk.hop2PrfRedK j s A)

/-- At `oa = pure x`, `sessionAdvantageMixAvgG` agrees identically with `sessionAdvantageBoundG`. -/
theorem sessionAdvantageMixAvgG_pure_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) (x : α) (s : α → BitVec 256) (M : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) :
    sessionAdvantageMixAvgG C Dh encPt qep q δ (pure x) s M A =
      sessionAdvantageBoundG C Dh encPt qep q δ (pure x) s M A := by
  unfold sessionAdvantageMixAvgG sessionAdvantageBoundG uniformStartMixtureBoundG
  rw [hiddenSaltMixAvgG_pure_eq]

/-- `SessMapsInPreds` lifts directly to `SessMixMapsInPreds` at `oa = pure ()`. -/
theorem sessMixMapsInPreds_pure {Pt : Type} {ℓ : ℕ} {idA idB : IdentityKey} {qep q : ℕ}
    {s : BitVec 256} {P : SessLeafPreds Pt ℓ} {M : SessionMaps Pt ℓ} {A : SessAdv ℓ}
    (hM : SessMapsInPreds idA idB qep q s P M A) :
    SessMixMapsInPreds (pure ()) (fun _ => idA) (fun _ => idB) qep q (fun _ => s) P
      (fun _ => M) (fun _ => A) where
  fig8Auth tL htL := by
    refine ⟨?_, fun t ht => ⟨?_, fun j hj => ⟨fun k hk => ?_, fun la => ?_⟩⟩⟩
    · simpa only [prefixAdvAvg_pure] using (hM.fig8Auth tL htL).1
    · simpa only [prefixAdvAvg_pure] using ((hM.fig8Auth tL htL).2 t ht).1
    · simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using
        (((hM.fig8Auth tL htL).2 t ht).2 j hj).1 k hk
    · simpa only [prefixAdvAvg_pure] using (((hM.fig8Auth tL htL).2 t ht).2 j hj).2 la
  fig8Priv i hi := by
    refine ⟨fun tL htL => ?_, ⟨fun k hk => ?_, fun la => ?_⟩, ⟨fun k hk => ?_, fun la => ?_⟩⟩
    · simpa only [prefixAdvAvg_pure] using (hM.fig8Priv i hi).1 tL htL
    · simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using (hM.fig8Priv i hi).2.1.1 k hk
    · simpa only [prefixAdvAvg_pure] using (hM.fig8Priv i hi).2.1.2 la
    · simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using (hM.fig8Priv i hi).2.2.1 k hk
    · simpa only [prefixAdvAvg_pure] using (hM.fig8Priv i hi).2.2.2 la
  hiddenSalt2 t ht := by
    refine ⟨?_, ?_, fun j hj => ⟨fun k hk => ?_, fun la => ?_⟩⟩
    · simpa only [prefixAdvAvg_pure] using (hM.hiddenSalt2 t ht).1
    · simpa only [prefixAdvAvg_pure] using (hM.hiddenSalt2 t ht).2.1
    · simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using
        ((hM.hiddenSalt2 t ht).2.2 j hj).1 k hk
    · simpa only [prefixAdvAvg_pure] using ((hM.hiddenSalt2 t ht).2.2 j hj).2 la
  hiddenSalt3 t ht := by
    refine ⟨?_, ?_, fun j hj => ⟨fun k hk => ?_, fun la => ?_⟩⟩
    · simpa only [prefixAdvAvg_pure] using (hM.hiddenSalt3 t ht).1
    · simpa only [prefixAdvAvg_pure] using (hM.hiddenSalt3 t ht).2.1
    · simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using
        ((hM.hiddenSalt3 t ht).2.2 j hj).1 k hk
    · simpa only [prefixAdvAvg_pure] using ((hM.hiddenSalt3 t ht).2.2 j hj).2 la
  hiddenSaltU tL htL par hpar := by
    refine ⟨?_, fun t ht => ⟨?_, fun j hj => ⟨fun k hk => ?_, fun la => ?_⟩⟩⟩
    · simpa only [prefixAdvAvg_pure] using (hM.hiddenSaltU tL htL par hpar).1
    · simpa only [prefixAdvAvg_pure] using ((hM.hiddenSaltU tL htL par hpar).2 t ht).1
    · simpa only [prefixPrgAvg_pure, prefixPrfAvg_pure] using
        (((hM.hiddenSaltU tL htL par hpar).2 t ht).2 j hj).1 k hk
    · simpa only [prefixAdvAvg_pure] using
        (((hM.hiddenSaltU tL htL par hpar).2 t ht).2 j hj).2 la
  epoch0 := by simpa only [prefixPrgAvg_pure] using hM.epoch0
  uniformStart := by simpa only [prefixPrgAvg_pure] using hM.uniformStart
  spkLeak := by simpa only [prefixPrfAvg_pure] using hM.spkLeak
  spkLeakU := by simpa only [prefixPrfAvg_pure] using hM.spkLeakU
  hop2Prg j hj := by simpa only [prefixPrgAvg_pure] using hM.hop2Prg j hj
  hop2Prf j hj := by simpa only [prefixPrfAvg_pure] using hM.hop2Prf j hj

/-- **Full single-session collapse (`oa = pure ()`)**: bounds `sessionAdvantageMixAvgGMW` by the
closed-form scalar `sessionBoundScalar` whenever `M` maps `A` into `P` (`SessMapsInPreds`) and `E`
bounds `P` (`SessLeafPredsBounded`). -/
theorem sessionAdvantageMixAvgGMW_pure_le_of_preds {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idA idB : IdentityKey) (qep q : ℕ) (δ : ℝ≥0∞)
    (s : BitVec 256) (M : SessionMaps Pt ℓ) (A : SessAdv ℓ)
    (P : SessLeafPreds Pt ℓ) (E : SessScalarVals)
    (hM : SessMapsInPreds idA idB qep q s P M A)
    (hE : SessLeafPredsBounded C Dh encPt encT qep q P E) :
    sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ (pure ()) (fun _ => idA) (fun _ => idB)
        (fun _ => s) (fun _ => M) (fun _ => A) ≤
      sessionBoundScalar C Dh encPt qep q δ E :=
  sessionAdvantageMixAvgGMW_le_of_preds C Dh encPt encT qep q δ (pure ()) (fun _ => idA)
    (fun _ => idB) (fun _ => s) (fun _ => M) (fun _ => A) P E (sessMixMapsInPreds_pure hM) hE

/-- Pure class-membership obligations on `SessionMaps` WITHOUT `MakesAtMostQueries` conjuncts
(since `SessionRAMReds.toMaps` guarantees all CKA/PRNG query caps automatically via `capQ`). -/
structure SessMapsPurePreds {Pt : Type} {ℓ : ℕ} (idA idB : IdentityKey) (qep q : ℕ)
    (s : BitVec 256) (P : SessLeafPreds Pt ℓ) (M : SessionMaps Pt ℓ) (A : SessAdv ℓ) : Prop where
  fig8Auth :
    let qR := min (2 * q) (q + 2)
    let challAdv := M.fig8.challSim (M.simFig8 (refuseCorrB0 A))
    ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      P.cka (M.fig8.redCKAAuth tL challAdv) ∧
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        P.prng (M.fig8.redPRNGAuth tL t challAdv) ∧
        ∀ j ∈ Finset.range (q + 1),
          FsSlotAuthInPreds idA idB qR P M.fs
            (fun stage la => M.fig8.redFSAuth stage la j tL t challAdv)
  fig8Priv :
    let qR := min (2 * q) (q + 2)
    let simAdv := M.simFig8 (refuseCorrB0 A)
    ∀ i ∈ Finset.range ((qep + 1) + 1),
      let privAdv := M.fig8.privRedB i simAdv
      (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        P.cka (M.fig8.redCKAPriv tL i privAdv) ∧
        P.cka (M.fig8.redCKAPrivU tL i privAdv) ∧
        P.prng (M.fig8.redPRNGPriv tL i privAdv)) ∧
      FsPrivInPreds idA idB qR P M.fs (M.fig8.redFSPriv i privAdv) ∧
      FsPrivInPreds idA idB qR P M.fs (M.fig8.redFSPrivCoin i privAdv)
  hiddenSalt2 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL := some (t - 2)
      P.cka (M.B_cka tL t challAdvDF) ∧
      P.prng (M.B_prng tL t challAdvDF) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthInPreds idA idB qR P M.fs (fun stage la => M.B_fs stage la j tL t challAdvDF)
  hiddenSalt3 :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL := some (t - 3)
      P.cka (M.B_cka tL t challAdvDF) ∧
      P.prng (M.B_prng tL t challAdvDF) ∧
      ∀ j ∈ Finset.range q,
        FsSlotAuthInPreds idA idB qR P M.fs (fun stage la => M.B_fs stage la j tL t challAdvDF)
  hiddenSaltU :
    let qR := min (2 * q) (q + 2)
    let challAdvDF := M.challSimDF (M.simDeliverForge (refuseCorrB0 A))
    ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1),
      ∀ par ∈ ({false, true} : Finset Bool),
        P.cka (M.B_cka_u tL par challAdvDF) ∧
        ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          P.prng (M.B_prng_u tL par t challAdvDF) ∧
          ∀ j ∈ Finset.range q,
            FsSlotAuthInPreds idA idB qR P M.fs
              (fun stage la => M.B_fs_u stage la j tL par t challAdvDF)
  epoch0 : P.rootPrg (M.epoch0Red (refuseCorrB0 A))
  uniformStart : P.rootPrg (M.uniformStartRed (refuseCorrB0 A))
  spkLeak : P.extractPrf (M.spk.spkLeakRed s A)
  spkLeakU : P.extractPrf (M.spk.spkLeakRedU (fun x => M.spk.spkLeakRed x A))
  hop2Prg : ∀ j ∈ Finset.range spkSwapHybridCount, P.expandPrg (M.spk.hop2PrgRedK j s A)
  hop2Prf : ∀ j ∈ Finset.range spkSwapHybridCount, P.extractPrf (M.spk.hop2PrfRedK j s A)

/-- For `M = R.toMaps P_args w q qep`, `SessMapsPurePreds` upgrades automatically to `SessMapsInPreds`
via `runAdv_isQueryBoundP` and `min` monotonicity. -/
theorem sessMapsInPreds_of_toMaps {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (R : SessionRAMReds) (P_args : SessPrimArgs ℓ Pt) (w qep q : ℕ) (idA idB : IdentityKey)
    (s : BitVec 256) (P : SessLeafPreds Pt ℓ) (A : SessAdv ℓ)
    (hPure : SessMapsPurePreds idA idB qep q s P (R.toMaps P_args w q qep) A) :
    SessMapsInPreds idA idB qep q s P (R.toMaps P_args w q qep) A where
  fig8Auth tL htL :=
    ⟨⟨(runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h).mono (by omega),
      (hPure.fig8Auth tL htL).1⟩,
     fun t ht =>
      ⟨⟨runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h,
        ((hPure.fig8Auth tL htL).2 t ht).1⟩,
       ((hPure.fig8Auth tL htL).2 t ht).2⟩⟩
  fig8Priv i hi :=
    ⟨fun tL htL =>
      ⟨⟨(runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h).mono (by omega),
        ((hPure.fig8Priv i hi).1 tL htL).1⟩,
       ⟨(runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h).mono (by omega),
        ((hPure.fig8Priv i hi).1 tL htL).2.1⟩,
       ⟨(runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h).mono (by omega),
        ((hPure.fig8Priv i hi).1 tL htL).2.2⟩⟩,
     (hPure.fig8Priv i hi).2.1,
     (hPure.fig8Priv i hi).2.2⟩
  hiddenSalt2 t ht :=
    ⟨⟨runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h,
      (hPure.hiddenSalt2 t ht).1⟩,
     ⟨runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h,
      (hPure.hiddenSalt2 t ht).2.1⟩,
     (hPure.hiddenSalt2 t ht).2.2⟩
  hiddenSalt3 t ht :=
    ⟨⟨runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h,
      (hPure.hiddenSalt3 t ht).1⟩,
     ⟨runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h,
      (hPure.hiddenSalt3 t ht).2.1⟩,
     (hPure.hiddenSalt3 t ht).2.2⟩
  hiddenSaltU tL htL par hpar :=
    ⟨⟨runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h,
      (hPure.hiddenSaltU tL htL par hpar).1⟩,
     fun t ht =>
      ⟨⟨runAdv_isQueryBoundP _ _ _ _ _ _ _ _ _ _ _ _ fun _ h => by simp at h,
        ((hPure.hiddenSaltU tL htL par hpar).2 t ht).1⟩,
       ((hPure.hiddenSaltU tL htL par hpar).2 t ht).2⟩⟩
  epoch0 := hPure.epoch0
  uniformStart := hPure.uniformStart
  spkLeak := hPure.spkLeak
  spkLeakU := hPure.spkLeakU
  hop2Prg := hPure.hop2Prg
  hop2Prf := hPure.hop2Prf

/-- **`sessionAdvantageMixAvgGMW` collapse on `R.toMaps` at `oa = pure ()`**. -/
theorem sessionAdvantageMixAvgGMW_toMaps_pure_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (R : SessionRAMReds) (P_args : SessPrimArgs ℓ Pt) (w qep q : ℕ) (δ : ℝ≥0∞)
    (idA idB : IdentityKey) (s : BitVec 256) (A : SessAdv ℓ)
    (P : SessLeafPreds Pt ℓ) (E : SessScalarVals)
    (hPure : SessMapsPurePreds idA idB qep q s P (R.toMaps P_args w q qep) A)
    (hE : SessLeafPredsBounded C Dh encPt encT qep q P E) :
    sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ (pure ()) (fun _ => idA) (fun _ => idB)
        (fun _ => s) (fun _ => R.toMaps P_args w q qep) (fun _ => A) ≤
      sessionBoundScalar C Dh encPt qep q δ E :=
  sessionAdvantageMixAvgGMW_pure_le_of_preds C Dh encPt encT idA idB qep q δ s
    (R.toMaps P_args w q qep) A P E
    (sessMapsInPreds_of_toMaps R P_args w qep q idA idB s P A hPure) hE

/-! ## 6. Session cost, `ramTime`, and `RAMWidthOK` monotonicity lemmas -/

theorem fsQ_le_add_two (q : ℕ) : fsQ q ≤ q + 2 := by
  simp [fsQ]

theorem ramTime_mono {c₁ c₂ q₁ q₂ n₁ n₂ : ℕ} (hc : c₁ ≤ c₂) (hq : q₁ ≤ q₂) (hn : n₁ ≤ n₂) :
    ramTime c₁ q₁ n₁ ≤ ramTime c₂ q₂ n₂ := by
  unfold ramTime
  gcongr

theorem ramWidthOK_mono {w T₁ T₂ n₁ n₂ : ℕ} (hT : T₁ ≤ T₂) (hn : n₁ ≤ n₂)
    (hW : RAMWidthOK w T₂ n₂) : RAMWidthOK w T₁ n₁ := by
  unfold RAMWidthOK at hW ⊢
  refine le_trans (Nat.add_le_add_right (Nat.log_mono_right ?_) 1) hW
  exact Nat.mul_le_mul_right (w + 1) (by omega)

theorem ratchetCostBudgetN_mono {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqe : qep₁ ≤ qep₂) :
    ratchetCostBudgetN q₁ qep₁ ≤ ratchetCostBudgetN q₂ qep₂ := by
  unfold ratchetCostBudgetN
  have hlog : Nat.log 2 qep₁ ≤ Nat.log 2 qep₂ := Nat.log_mono_right hqe
  gcongr

theorem ratchetFsAdapterBudgetN_mono {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqe : qep₁ ≤ qep₂) :
    ratchetFsAdapterBudgetN q₁ qep₁ ≤ ratchetFsAdapterBudgetN q₂ qep₂ := by
  unfold ratchetFsAdapterBudgetN
  have hlog : Nat.log 2 qep₁ ≤ Nat.log 2 qep₂ := Nat.log_mono_right hqe
  gcongr

theorem fsRatchetCostBudgetN_mono {q₁ q₂ qep₁ qep₂ : ℕ} (hq : q₁ ≤ q₂) (hqe : qep₁ ≤ qep₂) :
    fsRatchetCostBudgetN q₁ qep₁ ≤ fsRatchetCostBudgetN q₂ qep₂ := by
  unfold fsRatchetCostBudgetN
  have h1 := ratchetCostBudgetN_mono hq hqe
  have hlog : Nat.log 2 qep₁ ≤ Nat.log 2 qep₂ := Nat.log_mono_right hqe
  refine le_min (le_trans (min_le_left _ _) h1) (le_trans (min_le_right _ _) ?_)
  gcongr

theorem ramTime_ratchet_le_sessionRAMTimeMax (ℓ qep q n : ℕ) :
    ramTime (ratchetCostBudgetN q (qep + 1)) q n ≤ sessionRAMTimeMax ℓ qep q n := by
  unfold sessionRAMTimeMax
  refine ramTime_mono ?_ (by omega) le_rfl
  have h := ratchetCostBudgetN_mono (q₁ := q) (q₂ := q + 2) (qep₁ := qep + 1) (qep₂ := qep + 1)
    (by omega) le_rfl
  omega

theorem ramTime_fsAdapter_le_sessionRAMTimeMax (ℓ qep q n : ℕ) :
    ramTime (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) (fsQ q) n ≤ sessionRAMTimeMax ℓ qep q n := by
  unfold sessionRAMTimeMax
  refine ramTime_mono ?_ (fsQ_le_add_two q) le_rfl
  have h := ratchetFsAdapterBudgetN_mono (fsQ_le_add_two q) (le_refl (qep + 1))
  omega

theorem ramTime_fsRatchet_le_sessionRAMTimeMax (ℓ qep q n : ℕ) :
    ramTime (fsRatchetCostBudgetN (fsQ q) (qep + 1)) (fsQ q) n ≤ sessionRAMTimeMax ℓ qep q n := by
  unfold sessionRAMTimeMax
  refine ramTime_mono ?_ (fsQ_le_add_two q) le_rfl
  have h := fsRatchetCostBudgetN_mono (fsQ_le_add_two q) (le_refl (qep + 1))
  omega

theorem ramTime_spkHop_le_sessionRAMTimeMax (ℓ qep q n : ℕ) :
    ramTime (spkHopBudgetN q qep ℓ) q n ≤ sessionRAMTimeMax ℓ qep q n := by
  unfold sessionRAMTimeMax
  exact ramTime_mono (by omega) (by omega) le_rfl

theorem ramTime_spkLeakRedU_le_sessionRAMTimeMax (ℓ qep q n : ℕ) :
    ramTime (spkLeakRedUBudgetN q) (q + 1) n ≤ sessionRAMTimeMax ℓ qep q n := by
  unfold sessionRAMTimeMax
  exact ramTime_mono (by omega) (by omega) le_rfl

end Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
