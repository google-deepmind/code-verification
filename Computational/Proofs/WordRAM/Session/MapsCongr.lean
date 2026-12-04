/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import DEqS appears in public AdvEq/FsAgree/Fig8Agree/SessAgree signatures
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import SessionMaps/sessionAdvantageBoundG and native game specs appear in public signatures
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedDF

/-!
# Class-restricted distributional congruence of the session bound in its adversary maps

Proves that two map bundles `M`, `M'` give the exact same `sessionAdvantageBoundG` under `AdvEq` /
`AdvEqW` / `PrgEq` agreement, congruence, and class preservation on the prefix support. Unindexed
`*_congr` theorems are corollaries of the `WF`-indexed `*_congrW` theorems at `WFits.trivial`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec

open CryptoGames (CKAScheme MACScheme PRFPRNG WireAEAD)
open CryptoGames.CKA (Adversary DHFun advantage)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto SignalMessageProtoCodec)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Fig8AdvDF Fig8Maps FsMaps FsPubAdv PtPrfAdv SessAdv SessionMaps
  SlotAdv fig8MixShortAuthV1G fig8MixShortPrivV1G fsAeadAuthMixtureCompBoundG
  fsAeadAuthSlotSumBoundG fsAeadMixtureBoundG hiddenSaltMixtureBoundG lintegral_congr_of_support
  prefixAdvAvg prefixPrfAvg prefixPrgAvg prefixWireAvg sessionAdvantageBoundG spkSwapHybridCount
  uniformStartMixtureBoundG)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv fsSlotCount)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SlotG WireG)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (CoinSimEquiv ValidCoinSim
  ckaAdvantage_congr prfAdvantage_congr prgAdvantage_congr prngAdvantage_congr
  wireOtccaAdvantage_congr)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS sim_coin)

namespace Computational.Proofs.WordRAM.Session.MapsCongr

/-! ## 1. `AdvEq`, `AdvEqW`, `PrgEq`, and advantage-congruence lemmas -/

/-- Canonical coin forwarder on `unifSpec + W`. -/
@[expose] def advCoin {ι : Type} (W : OracleSpec ι) :
    QueryImpl unifSpec (OracleComp (unifSpec + W)) :=
  fun n => query (spec := unifSpec + W) (.inl n)

/-- Distributional agreement of two `OracleComp (unifSpec + W)` adversaries under every `CoinUnif`
stateful challenger or simulator (`ReSampDist.DEqS`). -/
abbrev AdvEq {ι : Type} {W : OracleSpec ι} {α : Type} (a b : OracleComp (unifSpec + W) α) : Prop :=
  DEqS (advCoin W) a b

/-- Pointwise distributional agreement (`=ᵈ` in `ProbComp`) of two coin-only PRG distinguishers. -/
abbrev PrgEq {R : Type} (a b : PRGScheme.PRGAdversary R) : Prop :=
  ∀ rc : R, a rc =ᵈ b rc

theorem AdvEq.refl {ι : Type} {W : OracleSpec ι} {α : Type} (a : OracleComp (unifSpec + W) α) :
    AdvEq a a := DEqS.refl a

theorem AdvEq.symm {ι : Type} {W : OracleSpec ι} {α : Type} {a b : OracleComp (unifSpec + W) α}
    (h : AdvEq a b) : AdvEq b a := DEqS.symm h

theorem AdvEq.trans {ι : Type} {W : OracleSpec ι} {α : Type} {a b c : OracleComp (unifSpec + W) α}
    (h₁ : AdvEq a b) (h₂ : AdvEq b c) : AdvEq a c := DEqS.trans h₁ h₂

theorem AdvEq.of_eq {ι : Type} {W : OracleSpec ι} {α : Type} {a b : OracleComp (unifSpec + W) α}
    (h : a = b) : AdvEq a b := h ▸ DEqS.refl a

theorem PrgEq.refl {R : Type} (a : PRGScheme.PRGAdversary R) : PrgEq a a :=
  fun _ => EvalDistEq.refl _

theorem PrgEq.symm {R : Type} {a b : PRGScheme.PRGAdversary R} (h : PrgEq a b) : PrgEq b a :=
  fun rc => (h rc).symm

theorem PrgEq.trans {R : Type} {a b c : PRGScheme.PRGAdversary R}
    (h₁ : PrgEq a b) (h₂ : PrgEq b c) : PrgEq a c :=
  fun rc => (h₁ rc).trans (h₂ rc)

theorem PrgEq.of_eq {R : Type} {a b : PRGScheme.PRGAdversary R} (h : a = b) : PrgEq a b :=
  h ▸ PrgEq.refl a

/-- Stateful challenger invariant for `unifSpec + W`: coin draws preserve `Inv`, and `.inr` oracle
calls preserve `Inv` while returning answers in `WFit`. -/
structure ImplWFit {ι : Type} {W : OracleSpec ι}
    (WFit : ∀ t : W.Domain, W.Range t → Prop) {σ : Type}
    (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop) : Prop where
  coin_inv : ∀ (u : ℕ) (s : σ), Inv s → ∀ p ∈ support ((impl (.inl u)).run s), Inv p.2
  chal_fit : ∀ (t : W.Domain) (s : σ), Inv s →
    ∀ p ∈ support ((impl (.inr t)).run s), WFit t p.1 ∧ Inv p.2

/-- Distributional agreement of two `OracleComp (unifSpec + W)` adversaries under every `CoinUnif`
stateful challenger satisfying `ImplWFit WFit`. -/
@[expose] def AdvEqW {ι : Type} {W : OracleSpec ι}
    (WFit : ∀ t : W.Domain, W.Range t → Prop) {α : Type}
    (a b : OracleComp (unifSpec + W) α) : Prop :=
  ∀ (σ : Type) (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
      ∀ s : σ, Inv s → (simulateQ impl a).run s =ᵈ (simulateQ impl b).run s

theorem AdvEqW.refl {ι : Type} {W : OracleSpec ι} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {α : Type} (a : OracleComp (unifSpec + W) α) : AdvEqW WFit a a :=
  fun _ _ _ _ _ _ _ => EvalDistEq.refl _

theorem AdvEqW.symm {ι : Type} {W : OracleSpec ι} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {α : Type} {a b : OracleComp (unifSpec + W) α} (h : AdvEqW WFit a b) : AdvEqW WFit b a :=
  fun σ impl Inv hc hFit s hs => (h σ impl Inv hc hFit s hs).symm

theorem AdvEqW.trans {ι : Type} {W : OracleSpec ι} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {α : Type} {a b c : OracleComp (unifSpec + W) α}
    (h₁ : AdvEqW WFit a b) (h₂ : AdvEqW WFit b c) : AdvEqW WFit a c :=
  fun σ impl Inv hc hFit s hs => (h₁ σ impl Inv hc hFit s hs).trans (h₂ σ impl Inv hc hFit s hs)

theorem AdvEqW.of_eq {ι : Type} {W : OracleSpec ι} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {α : Type} {a b : OracleComp (unifSpec + W) α} (h : a = b) : AdvEqW WFit a b :=
  h ▸ AdvEqW.refl a

/-- `AdvEqW` is antitone in `WFit`. -/
theorem AdvEqW.mono {ι : Type} {W : OracleSpec ι}
    {WFit₁ WFit₂ : ∀ t : W.Domain, W.Range t → Prop} {α : Type}
    (hle : ∀ t y, WFit₁ t y → WFit₂ t y) {a b : OracleComp (unifSpec + W) α}
    (h : AdvEqW WFit₂ a b) : AdvEqW WFit₁ a b :=
  fun σ impl Inv hc hFit s hs =>
    h σ impl Inv hc
      ⟨hFit.coin_inv, fun t s' hs' p hp => let ⟨hw, hi⟩ := hFit.chal_fit t s' hs' p hp; ⟨hle t p.1 hw, hi⟩⟩
      s hs

/-- Unindexed `AdvEq` (`DEqS`) implies `AdvEqW WFit` for every `WFit`. -/
theorem AdvEq.toAdvEqW {ι : Type} {W : OracleSpec ι}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {α : Type}
    {a b : OracleComp (unifSpec + W) α} (h : AdvEq a b) : AdvEqW WFit a b :=
  fun σ impl _ hc _ s _ => h σ impl hc s

/-- At `WFit := fun _ _ => True`, `AdvEqW` is equivalent to `AdvEq`. -/
theorem advEqW_true_iff {ι : Type} {W : OracleSpec ι} {α : Type}
    {a b : OracleComp (unifSpec + W) α} : AdvEqW (fun _ _ => True) a b ↔ AdvEq a b :=
  ⟨fun h σ impl hc s => h σ impl (fun _ => True) hc
    ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨trivial, trivial⟩⟩ s trivial,
   AdvEq.toAdvEqW⟩

private theorem advEq_toCoinSimEquiv {ι : Type} {W : OracleSpec ι} {α : Type}
    {a b : OracleComp (unifSpec + W) α} (h : AdvEq a b) :
    CoinSimEquiv (fun n => query (spec := unifSpec + W) (.inl n)) a b := ⟨by
  intro σ impl hv s
  exact h σ impl (fun n s' => by rw [map_eq_bind_pure_comp, ProbComp.uniformFin_def]; exact hv.coin_eq n s') s⟩

private theorem simulateQ_advCoin_eq_liftM {ι : Type} (W : OracleSpec ι) {α : Type}
    (oa : ProbComp α) : simulateQ (advCoin W) oa = (liftM oa : OracleComp (unifSpec + W) α) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih => simp only [simulateQ_bind, simulateQ_spec_query, advCoin]; exact bind_congr ih

/-- `prefixAdvAvg oa` preserves `AdvEqW WFit` when `D₁ o` and `D₂ o` agree on `support oa`. -/
theorem advEqW_prefixAdvAvg_of_support {ι : Type} {W : OracleSpec ι}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {α β : Type}
    (oa : ProbComp α) (D₁ D₂ : α → OracleComp (unifSpec + W) β)
    (hD : ∀ o ∈ support oa, AdvEqW WFit (D₁ o) (D₂ o)) :
    AdvEqW WFit (prefixAdvAvg oa D₁) (prefixAdvAvg oa D₂) := by
  intro σ impl Inv hc hFit s hs
  unfold prefixAdvAvg
  rw [← simulateQ_advCoin_eq_liftM W oa]
  simp only [simulateQ_bind, StateT.run_bind]
  refine ((EvalDistEq.bind (sim_coin hc oa s) fun _ => EvalDistEq.refl _).trans ?_).trans
    (EvalDistEq.bind (sim_coin hc oa s) fun _ => EvalDistEq.refl _).symm
  simp only [bind_map_left]
  let : MeasurableSpace (β × σ) := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support oa _ _ fun o ho =>
      (hD o ho σ impl Inv hc hFit s hs).evalDist_eq)

/-- `prefixAdvAvg oa` preserves `AdvEq` when `D₁ o` and `D₂ o` agree on `support oa`. -/
theorem advEq_prefixAdvAvg_of_support {ι : Type} {W : OracleSpec ι} {α β : Type}
    (oa : ProbComp α) (D₁ D₂ : α → OracleComp (unifSpec + W) β)
    (hD : ∀ o ∈ support oa, AdvEq (D₁ o) (D₂ o)) :
    AdvEq (prefixAdvAvg oa D₁) (prefixAdvAvg oa D₂) :=
  advEqW_true_iff.mp (advEqW_prefixAdvAvg_of_support oa D₁ D₂ fun o ho => (hD o ho).toAdvEqW)

theorem prgEq_prefixPrgAvg_of_support {α R : Type} (oa : ProbComp α)
    (D₁ D₂ : α → PRGScheme.PRGAdversary R) (hD : ∀ o ∈ support oa, PrgEq (D₁ o) (D₂ o)) :
    PrgEq (prefixPrgAvg oa D₁) (prefixPrgAvg oa D₂) := fun rc =>
  evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support oa _ _ fun o ho => (hD o ho rc).evalDist_eq)

theorem ckaAdvantage_congr_advEq {Key State Coins Msg CKey : Type}
    [SampleableType Key] [SampleableType Coins] [SampleableType CKey]
    (cka : CKAScheme Key State Coins Msg CKey) (Δ tStar : ℕ)
    {adv₁ adv₂ : Adversary State Coins Msg CKey} (h : AdvEq adv₁ adv₂) :
    advantage cka Δ tStar adv₁ = advantage cka Δ tStar adv₂ :=
  ckaAdvantage_congr cka Δ tStar (advEq_toCoinSimEquiv h)

theorem ckaAdvantage_prefixAdvAvg_congr_advEq {α Key State Coins Msg CKey : Type}
    [SampleableType Key] [SampleableType Coins] [SampleableType CKey]
    (cka : CKAScheme Key State Coins Msg CKey) (Δ tStar : ℕ) (oa : ProbComp α)
    (D₁ D₂ : α → Adversary State Coins Msg CKey) (hD : ∀ o ∈ support oa, AdvEq (D₁ o) (D₂ o)) :
    advantage cka Δ tStar (prefixAdvAvg oa D₁) = advantage cka Δ tStar (prefixAdvAvg oa D₂) :=
  ckaAdvantage_congr_advEq cka Δ tStar (advEq_prefixAdvAvg_of_support oa D₁ D₂ hD)

theorem prngAdvantage_congr_advEq {Key State Input Output : Type}
    [DecidableEq Input] [SampleableType Key] [SampleableType Input] [SampleableType Output]
    (P : PRFPRNG Key State Input Output)
    {adv₁ adv₂ : PRFPRNG.Adversary State Input Output} (h : AdvEq adv₁ adv₂) :
    PRFPRNG.advantage P adv₁ = PRFPRNG.advantage P adv₂ :=
  prngAdvantage_congr P (advEq_toCoinSimEquiv h)

theorem prngAdvantage_prefixAdvAvg_congr_advEq {α Key State Input Output : Type}
    [DecidableEq Input] [SampleableType Key] [SampleableType Input] [SampleableType Output]
    (P : PRFPRNG Key State Input Output) (oa : ProbComp α)
    (D₁ D₂ : α → PRFPRNG.Adversary State Input Output) (hD : ∀ o ∈ support oa, AdvEq (D₁ o) (D₂ o)) :
    PRFPRNG.advantage P (prefixAdvAvg oa D₁) = PRFPRNG.advantage P (prefixAdvAvg oa D₂) :=
  prngAdvantage_congr_advEq P (advEq_prefixAdvAvg_of_support oa D₁ D₂ hD)

theorem prfAdvantage_congr_advEq {Key Input Tag : Type}
    [DecidableEq Input] [SampleableType Key] [SampleableType Tag]
    (mac : MACScheme Key Input Tag) {adv₁ adv₂ : MACScheme.PRFAdversary Input Tag}
    (h : AdvEq adv₁ adv₂) : mac.prfAdvantage adv₁ = mac.prfAdvantage adv₂ :=
  prfAdvantage_congr mac (advEq_toCoinSimEquiv h)

theorem prfAdvantage_prefixPrfAvg_congr_advEq {α Key Input Tag : Type}
    [DecidableEq Input] [SampleableType Key] [SampleableType Tag]
    (mac : MACScheme Key Input Tag) (oa : ProbComp α)
    (D₁ D₂ : α → MACScheme.PRFAdversary Input Tag) (hD : ∀ o ∈ support oa, AdvEq (D₁ o) (D₂ o)) :
    mac.prfAdvantage (prefixPrfAvg oa D₁) = mac.prfAdvantage (prefixPrfAvg oa D₂) :=
  prfAdvantage_congr_advEq mac (advEq_prefixAdvAvg_of_support oa D₁ D₂ hD)

theorem wireOtccaAdvantage_congr_advEq {K AD H M M' C T : Type}
    [SampleableType K] [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T) {adv₁ adv₂ : WireAEAD.WireAdversary AD H M M' T}
    (h : AdvEq adv₁ adv₂) : ae.wireOtccaAdvantage adv₁ = ae.wireOtccaAdvantage adv₂ :=
  wireOtccaAdvantage_congr ae (advEq_toCoinSimEquiv h)

theorem wireOtccaAdvantage_prefixWireAvg_congr_advEq {α K AD H M M' C T : Type}
    [SampleableType K] [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T) (oa : ProbComp α)
    (D₁ D₂ : α → WireAEAD.WireAdversary AD H M M' T) (hD : ∀ o ∈ support oa, AdvEq (D₁ o) (D₂ o)) :
    ae.wireOtccaAdvantage (prefixWireAvg oa D₁) = ae.wireOtccaAdvantage (prefixWireAvg oa D₂) :=
  wireOtccaAdvantage_congr_advEq ae (advEq_prefixAdvAvg_of_support oa D₁ D₂ hD)

theorem prgAdvantage_congr_prgEq {Seed R : Type} [SampleableType Seed] [SampleableType R]
    (prg : PRGScheme Seed R) {adv₁ adv₂ : PRGScheme.PRGAdversary R} (h : PrgEq adv₁ adv₂) :
    prg.prgAdvantage adv₁ = prg.prgAdvantage adv₂ :=
  prgAdvantage_congr prg h

theorem prgAdvantage_prefixPrgAvg_congr_prgEq {α Seed R : Type}
    [SampleableType Seed] [SampleableType R] (prg : PRGScheme Seed R) (oa : ProbComp α)
    (D₁ D₂ : α → PRGScheme.PRGAdversary R) (hD : ∀ o ∈ support oa, PrgEq (D₁ o) (D₂ o)) :
    prg.prgAdvantage (prefixPrgAvg oa D₁) = prg.prgAdvantage (prefixPrgAvg oa D₂) :=
  prgAdvantage_congr prg (prgEq_prefixPrgAvg_of_support oa D₁ D₂ hD)

/-- Answers reachable in a single oracle call of `ae.wireEncrypt + ae.wireDecrypt` in
`WireAEAD.wireOtccaGame`. -/
@[expose] def wireGameFit {K AD H M M' C T : Type}
    [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T) :
    ∀ t : (WireAEAD.wireSpec AD H M M' T).Domain,
      (WireAEAD.wireSpec AD H M M' T).Range t → Prop :=
  fun t y => ∃ (st st' : WireAEAD.WireState K AD T),
    (y, st') ∈ support (((ae.wireEncrypt + ae.wireDecrypt) t).run st)

/-- `wireOtccaAdvantage` respects `AdvEqW WFit` whenever `WFit` contains `wireGameFit ae`. -/
theorem wireOtccaAdvantage_congr_advEqW {K AD H M M' C T : Type}
    [SampleableType K] [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T)
    {WFit : ∀ t : (WireAEAD.wireSpec AD H M M' T).Domain,
      (WireAEAD.wireSpec AD H M M' T).Range t → Prop}
    (hW : ∀ t y, wireGameFit ae t y → WFit t y)
    {adv₁ adv₂ : WireAEAD.WireAdversary AD H M M' T} (h : AdvEqW WFit adv₁ adv₂) :
    ae.wireOtccaAdvantage adv₁ = ae.wireOtccaAdvantage adv₂ := by
  let impl : QueryImpl (unifSpec + WireAEAD.wireSpec AD H M M' T)
      (StateT (WireAEAD.WireState K AD T) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (WireAEAD.WireState K AD T) ProbComp) +
      (ae.wireEncrypt + ae.wireDecrypt)
  have hv := Computational.Proofs.ReductionDsl.PureAuxMacroLift.validCoinSim_challengerImpl
    (ae.wireEncrypt + ae.wireDecrypt)
  have hc : CoinUnif (advCoin _) impl := fun n s' => by
    rw [map_eq_bind_pure_comp, ProbComp.uniformFin_def]; exact hv.coin_eq n s'
  have hFit : ImplWFit WFit impl (fun _ => True) :=
    ⟨fun _ _ _ _ _ => trivial, fun t s _ p hp => by
      dsimp only [impl] at hp; rw [QueryImpl.add_apply_inr] at hp; exact ⟨hW t p.1 ⟨s, p.2, hp⟩, trivial⟩⟩
  unfold WireAEAD.wireOtccaAdvantage
  have hg : ae.wireOtccaGame adv₁ =ᵈ ae.wireOtccaGame adv₂ := by
    unfold WireAEAD.wireOtccaGame
    refine EvalDistEq.rfl.bind fun b => EvalDistEq.rfl.bind fun key => ?_
    simp only [StateT.run']
    exact ((h _ impl (fun _ => True) hc hFit
      ({ key := key, b := b } : WireAEAD.WireState K AD T) trivial).map Prod.fst).bind
      fun _ => EvalDistEq.rfl
  rw [hg.evalDist_eq]

theorem wireOtccaAdvantage_prefixWireAvg_congr_advEqW {α K AD H M M' C T : Type}
    [SampleableType K] [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T)
    {WFit : ∀ t : (WireAEAD.wireSpec AD H M M' T).Domain,
      (WireAEAD.wireSpec AD H M M' T).Range t → Prop}
    (hW : ∀ t y, wireGameFit ae t y → WFit t y)
    (oa : ProbComp α) (D₁ D₂ : α → WireAEAD.WireAdversary AD H M M' T)
    (hD : ∀ o ∈ support oa, AdvEqW WFit (D₁ o) (D₂ o)) :
    ae.wireOtccaAdvantage (prefixWireAvg oa D₁) = ae.wireOtccaAdvantage (prefixWireAvg oa D₂) :=
  wireOtccaAdvantage_congr_advEqW ae hW (advEqW_prefixAdvAvg_of_support oa D₁ D₂ hD)

/-! ## 2. Classes, `WFits`, agreement, congruence, and preservation predicates -/

/-- `W`-answer-fit invariants for the six non-trivial oracle specs in the Session reduction graph. -/
structure WFits (Pt : Type) (ℓ : ℕ) where
  f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop
  df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop
  fs : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop
  pub : ∀ t : (FsPubG Pt ℓ).Domain, (FsPubG Pt ℓ).Range t → Prop
  slot : ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop
  wire : ∀ t : (WireG ℓ).Domain, (WireG ℓ).Range t → Prop

/-- Trivial (`True`) answer-fit bundle, recovering unindexed `FsAgree` / `Fig8Agree` / `SessAgree`. -/
@[expose] def WFits.trivial (Pt : Type) (ℓ : ℕ) : WFits Pt ℓ where
  f8 _ _ := True
  df _ _ := True
  fs _ _ := True
  pub _ _ := True
  slot _ _ := True
  wire _ _ := True

section Preds

variable {Pt : Type} {ℓ : ℕ}

/-- Input classes (one per non-terminal adversary type) on which two map bundles are compared. -/
structure Classes (Pt : Type) (ℓ : ℕ) where
  sess : SessAdv ℓ → Prop
  f8 : Fig8Adv Pt ℓ → Prop
  df : Fig8AdvDF Pt ℓ → Prop
  fs : FsAdv Pt ℓ → Prop
  pub : FsPubAdv Pt ℓ → Prop
  slot : SlotAdv Pt ℓ → Prop
  prfFam : (BitVec 256 → PtPrfAdv Pt) → Prop

structure FsAgree (K : Classes Pt ℓ) (qR : ℕ) (M M' : FsMaps Pt ℓ) : Prop where
  pubRed : ∀ X, K.fs X → AdvEq (M.pubRed X) (M'.pubRed X)
  prgRedZero : ∀ j < fsSlotCount qR, ∀ X, K.pub X →
    PrgEq (M.prgRedZero (slotToHybridHopIndex qR j) X) (M'.prgRedZero (slotToHybridHopIndex qR j) X)
  multiRed : ∀ la X, K.pub X → AdvEq (M.multiRed la X) (M'.multiRed la X)
  slotSaltRed : ∀ j < fsSlotCount qR, ∀ X, K.slot X →
    AdvEq (M.slotSaltRed (slotToHybridHopIndex qR j) X) (M'.slotSaltRed (slotToHybridHopIndex qR j) X)
  lSaltRed : ∀ X, K.slot X → AdvEq (M.lSaltRed X) (M'.lSaltRed X)
  slotWireRed : ∀ j < fsSlotCount qR, ∀ X, K.slot X →
    AdvEq (M.slotWireRed (slotToHybridHopIndex qR j) X) (M'.slotWireRed (slotToHybridHopIndex qR j) X)
  lWireRed : ∀ X, K.slot X → AdvEq (M.lWireRed X) (M'.lWireRed X)
  prgRedAuth : ∀ j < fsSlotCount qR, ∀ X, K.pub X →
    PrgEq (M.prgRedAuth (slotToHybridHopIndex qR j) X) (M'.prgRedAuth (slotToHybridHopIndex qR j) X)
  multiRedAuth : ∀ la X, K.pub X → AdvEq (M.multiRedAuth la X) (M'.multiRedAuth la X)

structure FsCongr (qR : ℕ) (M : FsMaps Pt ℓ) : Prop where
  pubRed : ∀ {X X'}, AdvEq X X' → AdvEq (M.pubRed X) (M.pubRed X')
  prgRedZero : ∀ j < fsSlotCount qR, ∀ {X X'}, AdvEq X X' →
    PrgEq (M.prgRedZero (slotToHybridHopIndex qR j) X) (M.prgRedZero (slotToHybridHopIndex qR j) X')
  multiRed : ∀ la {X X'}, AdvEq X X' → AdvEq (M.multiRed la X) (M.multiRed la X')
  slotSaltRed : ∀ j < fsSlotCount qR, ∀ {X X'}, AdvEq X X' →
    AdvEq (M.slotSaltRed (slotToHybridHopIndex qR j) X) (M.slotSaltRed (slotToHybridHopIndex qR j) X')
  lSaltRed : ∀ {X X'}, AdvEq X X' → AdvEq (M.lSaltRed X) (M.lSaltRed X')
  slotWireRed : ∀ j < fsSlotCount qR, ∀ {X X'}, AdvEq X X' →
    AdvEq (M.slotWireRed (slotToHybridHopIndex qR j) X) (M.slotWireRed (slotToHybridHopIndex qR j) X')
  lWireRed : ∀ {X X'}, AdvEq X X' → AdvEq (M.lWireRed X) (M.lWireRed X')
  prgRedAuth : ∀ j < fsSlotCount qR, ∀ {X X'}, AdvEq X X' →
    PrgEq (M.prgRedAuth (slotToHybridHopIndex qR j) X) (M.prgRedAuth (slotToHybridHopIndex qR j) X')
  multiRedAuth : ∀ la {X X'}, AdvEq X X' → AdvEq (M.multiRedAuth la X) (M.multiRedAuth la X')

structure FsPres (K : Classes Pt ℓ) (qR : ℕ) (M' : FsMaps Pt ℓ) : Prop where
  pubRed : ∀ X, K.fs X → K.pub (M'.pubRed X)
  multiRed : ∀ la X, K.pub X → K.slot (M'.multiRed la X)
  multiRedAuth : ∀ la X, K.pub X → K.slot (M'.multiRedAuth la X)
  slotSaltRed : ∀ j < fsSlotCount qR, ∀ X, K.slot X → K.slot (M'.slotSaltRed (slotToHybridHopIndex qR j) X)
  slotWireRed : ∀ j < fsSlotCount qR, ∀ X, K.slot X → K.slot (M'.slotWireRed (slotToHybridHopIndex qR j) X)

structure Fig8Agree (K : Classes Pt ℓ) (qe q : ℕ) (M M' : Fig8Maps Pt ℓ) : Prop where
  challSim : ∀ X, K.f8 X → AdvEq (M.challSim X) (M'.challSim X)
  privRedB : ∀ i < qe + 1, ∀ X, K.f8 X → AdvEq (M.privRedB i X) (M'.privRedB i X)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1), ∀ X, K.f8 X →
    AdvEq (M.redCKAAuth tL X) (M'.redCKAAuth tL X)
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ X, K.f8 X →
      AdvEq (M.redPRNGAuth tL t X) (M'.redPRNGAuth tL t X)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ j < q + 1, ∀ stage la, ∀ X, K.f8 X →
      AdvEq (M.redFSAuth stage la j tL t X) (M'.redFSAuth stage la j tL t X)
  redCKAPriv : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, K.f8 X →
    AdvEq (M.redCKAPriv tL i X) (M'.redCKAPriv tL i X)
  redCKAPrivU : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, K.f8 X →
    AdvEq (M.redCKAPrivU tL i X) (M'.redCKAPrivU tL i X)
  redPRNGPriv : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, K.f8 X →
    AdvEq (M.redPRNGPriv tL i X) (M'.redPRNGPriv tL i X)
  redFSPriv : ∀ i < qe + 1, ∀ X, K.f8 X → AdvEq (M.redFSPriv i X) (M'.redFSPriv i X)
  redFSPrivCoin : ∀ i < qe + 1, ∀ X, K.f8 X → AdvEq (M.redFSPrivCoin i X) (M'.redFSPrivCoin i X)

structure Fig8Congr (qe q : ℕ) (M : Fig8Maps Pt ℓ) : Prop where
  challSim : ∀ {X X'}, AdvEq X X' → AdvEq (M.challSim X) (M.challSim X')
  privRedB : ∀ i < qe + 1, ∀ {X X'}, AdvEq X X' → AdvEq (M.privRedB i X) (M.privRedB i X')
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1), ∀ {X X'}, AdvEq X X' →
    AdvEq (M.redCKAAuth tL X) (M.redCKAAuth tL X')
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ {X X'}, AdvEq X X' →
      AdvEq (M.redPRNGAuth tL t X) (M.redPRNGAuth tL t X')
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ j < q + 1, ∀ stage la, ∀ {X X'}, AdvEq X X' →
      AdvEq (M.redFSAuth stage la j tL t X) (M.redFSAuth stage la j tL t X')
  redCKAPriv : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ {X X'}, AdvEq X X' →
    AdvEq (M.redCKAPriv tL i X) (M.redCKAPriv tL i X')
  redCKAPrivU : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ {X X'}, AdvEq X X' →
    AdvEq (M.redCKAPrivU tL i X) (M.redCKAPrivU tL i X')
  redPRNGPriv : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ {X X'}, AdvEq X X' →
    AdvEq (M.redPRNGPriv tL i X) (M.redPRNGPriv tL i X')
  redFSPriv : ∀ i < qe + 1, ∀ {X X'}, AdvEq X X' → AdvEq (M.redFSPriv i X) (M.redFSPriv i X')
  redFSPrivCoin : ∀ i < qe + 1, ∀ {X X'}, AdvEq X X' → AdvEq (M.redFSPrivCoin i X) (M.redFSPrivCoin i X')

structure Fig8Pres (K : Classes Pt ℓ) (qe q : ℕ) (M' : Fig8Maps Pt ℓ) : Prop where
  challSim : ∀ X, K.f8 X → K.f8 (M'.challSim X)
  privRedB : ∀ i < qe + 1, ∀ X, K.f8 X → K.f8 (M'.privRedB i X)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ j < q + 1, ∀ stage la, ∀ X, K.f8 X →
      K.fs (M'.redFSAuth stage la j tL t X)
  redFSPriv : ∀ i < qe + 1, ∀ X, K.f8 X → K.fs (M'.redFSPriv i X)
  redFSPrivCoin : ∀ i < qe + 1, ∀ X, K.f8 X → K.fs (M'.redFSPrivCoin i X)

structure SessAgree (K : Classes Pt ℓ) (qep q : ℕ) (M M' : SessionMaps Pt ℓ) : Prop where
  fs : FsAgree K (min (2 * q) (q + 2)) M.fs M'.fs
  fig8 : Fig8Agree K (qep + 1) q M.fig8 M'.fig8
  spkLeakRed : ∀ s X, K.sess X → AdvEq (M.spk.spkLeakRed s X) (M'.spk.spkLeakRed s X)
  spkLeakRedU : ∀ F, K.prfFam F → AdvEq (M.spk.spkLeakRedU F) (M'.spk.spkLeakRedU F)
  hop2PrgRedK : ∀ j < spkSwapHybridCount, ∀ s X, K.sess X →
    PrgEq (M.spk.hop2PrgRedK j s X) (M'.spk.hop2PrgRedK j s X)
  hop2PrfRedK : ∀ j < spkSwapHybridCount, ∀ s X, K.sess X →
    AdvEq (M.spk.hop2PrfRedK j s X) (M'.spk.hop2PrfRedK j s X)
  simFig8 : ∀ X, K.sess X → AdvEq (M.simFig8 X) (M'.simFig8 X)
  simDeliverForge : ∀ X, K.sess X → AdvEq (M.simDeliverForge X) (M'.simDeliverForge X)
  epoch0Red : ∀ X, K.sess X → PrgEq (M.epoch0Red X) (M'.epoch0Red X)
  uniformStartRed : ∀ X, K.sess X → PrgEq (M.uniformStartRed X) (M'.uniformStartRed X)
  challSimDF : ∀ X, K.df X → AdvEq (M.challSimDF X) (M'.challSimDF X)
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, K.df X → AdvEq (M.B_cka (some (t - 2)) t X) (M'.B_cka (some (t - 2)) t X)
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, K.df X → AdvEq (M.B_prng (some (t - 2)) t X) (M'.B_prng (some (t - 2)) t X)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X →
    AdvEq (M.B_fs stage la j (some (t - 2)) t X) (M'.B_fs stage la j (some (t - 2)) t X)
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, K.df X → AdvEq (M.B_cka (some (t - 3)) t X) (M'.B_cka (some (t - 3)) t X)
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, K.df X → AdvEq (M.B_prng (some (t - 3)) t X) (M'.B_prng (some (t - 3)) t X)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X →
    AdvEq (M.B_fs stage la j (some (t - 3)) t X) (M'.B_fs stage la j (some (t - 3)) t X)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ X, K.df X →
    AdvEq (M.B_cka_u tL par X) (M'.B_cka_u tL par X)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ X, K.df X →
      AdvEq (M.B_prng_u tL par t X) (M'.B_prng_u tL par t X)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X →
      AdvEq (M.B_fs_u stage la j tL par t X) (M'.B_fs_u stage la j tL par t X)

structure SessCongr (qep q : ℕ) (M : SessionMaps Pt ℓ) : Prop where
  fs : FsCongr (min (2 * q) (q + 2)) M.fs
  fig8 : Fig8Congr (qep + 1) q M.fig8
  spkLeakRedU : ∀ {F F'}, (∀ x, AdvEq (F x) (F' x)) → AdvEq (M.spk.spkLeakRedU F) (M.spk.spkLeakRedU F')
  challSimDF : ∀ {X X'}, AdvEq X X' → AdvEq (M.challSimDF X) (M.challSimDF X')
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ {X X'}, AdvEq X X' → AdvEq (M.B_cka (some (t - 2)) t X) (M.B_cka (some (t - 2)) t X')
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ {X X'}, AdvEq X X' → AdvEq (M.B_prng (some (t - 2)) t X) (M.B_prng (some (t - 2)) t X')
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, AdvEq X X' →
    AdvEq (M.B_fs stage la j (some (t - 2)) t X) (M.B_fs stage la j (some (t - 2)) t X')
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ {X X'}, AdvEq X X' → AdvEq (M.B_cka (some (t - 3)) t X) (M.B_cka (some (t - 3)) t X')
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ {X X'}, AdvEq X X' → AdvEq (M.B_prng (some (t - 3)) t X) (M.B_prng (some (t - 3)) t X')
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, AdvEq X X' →
    AdvEq (M.B_fs stage la j (some (t - 3)) t X) (M.B_fs stage la j (some (t - 3)) t X')
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ {X X'}, AdvEq X X' →
    AdvEq (M.B_cka_u tL par X) (M.B_cka_u tL par X')
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ {X X'}, AdvEq X X' →
      AdvEq (M.B_prng_u tL par t X) (M.B_prng_u tL par t X')
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, AdvEq X X' →
      AdvEq (M.B_fs_u stage la j tL par t X) (M.B_fs_u stage la j tL par t X')

structure SessPres (K : Classes Pt ℓ) (qep q : ℕ) (M' : SessionMaps Pt ℓ) : Prop where
  fs : FsPres K (min (2 * q) (q + 2)) M'.fs
  fig8 : Fig8Pres K (qep + 1) q M'.fig8
  spkLeakRed : ∀ X, K.sess X → K.prfFam (fun x => M'.spk.spkLeakRed x X)
  simFig8 : ∀ X, K.sess X → K.f8 (M'.simFig8 X)
  simDeliverForge : ∀ X, K.sess X → K.df (M'.simDeliverForge X)
  challSimDF : ∀ X, K.df X → K.df (M'.challSimDF X)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X → K.fs (M'.B_fs stage la j (some (t - 2)) t X)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X → K.fs (M'.B_fs stage la j (some (t - 3)) t X)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X →
      K.fs (M'.B_fs_u stage la j tL par t X)

structure FsAgreeW (WF : WFits Pt ℓ) (K : Classes Pt ℓ) (qR : ℕ) (M M' : FsMaps Pt ℓ) : Prop where
  pubRed : ∀ X, K.fs X → AdvEqW WF.pub (M.pubRed X) (M'.pubRed X)
  prgRedZero : ∀ j < fsSlotCount qR, ∀ X, K.pub X →
    PrgEq (M.prgRedZero (slotToHybridHopIndex qR j) X) (M'.prgRedZero (slotToHybridHopIndex qR j) X)
  multiRed : ∀ la X, K.pub X → AdvEqW WF.slot (M.multiRed la X) (M'.multiRed la X)
  slotSaltRed : ∀ j < fsSlotCount qR, ∀ X, K.slot X →
    AdvEqW WF.slot (M.slotSaltRed (slotToHybridHopIndex qR j) X) (M'.slotSaltRed (slotToHybridHopIndex qR j) X)
  lSaltRed : ∀ X, K.slot X → AdvEq (M.lSaltRed X) (M'.lSaltRed X)
  slotWireRed : ∀ j < fsSlotCount qR, ∀ X, K.slot X →
    AdvEqW WF.slot (M.slotWireRed (slotToHybridHopIndex qR j) X) (M'.slotWireRed (slotToHybridHopIndex qR j) X)
  lWireRed : ∀ X, K.slot X → AdvEqW WF.wire (M.lWireRed X) (M'.lWireRed X)
  prgRedAuth : ∀ j < fsSlotCount qR, ∀ X, K.pub X →
    PrgEq (M.prgRedAuth (slotToHybridHopIndex qR j) X) (M'.prgRedAuth (slotToHybridHopIndex qR j) X)
  multiRedAuth : ∀ la X, K.pub X → AdvEqW WF.slot (M.multiRedAuth la X) (M'.multiRedAuth la X)

structure FsCongrW (WF : WFits Pt ℓ) (K : Classes Pt ℓ) (qR : ℕ) (M : FsMaps Pt ℓ) : Prop where
  pubRed : ∀ {X X'}, K.fs X' → AdvEqW WF.fs X X' → AdvEqW WF.pub (M.pubRed X) (M.pubRed X')
  prgRedZero : ∀ j < fsSlotCount qR, ∀ {X X'}, K.pub X' → AdvEqW WF.pub X X' →
    PrgEq (M.prgRedZero (slotToHybridHopIndex qR j) X) (M.prgRedZero (slotToHybridHopIndex qR j) X')
  multiRed : ∀ la {X X'}, K.pub X' → AdvEqW WF.pub X X' → AdvEqW WF.slot (M.multiRed la X) (M.multiRed la X')
  slotSaltRed : ∀ j < fsSlotCount qR, ∀ {X X'}, K.slot X' → AdvEqW WF.slot X X' →
    AdvEqW WF.slot (M.slotSaltRed (slotToHybridHopIndex qR j) X) (M.slotSaltRed (slotToHybridHopIndex qR j) X')
  lSaltRed : ∀ {X X'}, K.slot X' → AdvEqW WF.slot X X' → AdvEq (M.lSaltRed X) (M.lSaltRed X')
  slotWireRed : ∀ j < fsSlotCount qR, ∀ {X X'}, K.slot X' → AdvEqW WF.slot X X' →
    AdvEqW WF.slot (M.slotWireRed (slotToHybridHopIndex qR j) X) (M.slotWireRed (slotToHybridHopIndex qR j) X')
  lWireRed : ∀ {X X'}, K.slot X' → AdvEqW WF.slot X X' → AdvEqW WF.wire (M.lWireRed X) (M.lWireRed X')
  prgRedAuth : ∀ j < fsSlotCount qR, ∀ {X X'}, K.pub X' → AdvEqW WF.pub X X' →
    PrgEq (M.prgRedAuth (slotToHybridHopIndex qR j) X) (M.prgRedAuth (slotToHybridHopIndex qR j) X')
  multiRedAuth : ∀ la {X X'}, K.pub X' → AdvEqW WF.pub X X' → AdvEqW WF.slot (M.multiRedAuth la X) (M.multiRedAuth la X')

structure Fig8AgreeW (WF : WFits Pt ℓ) (K : Classes Pt ℓ) (qe q : ℕ) (M M' : Fig8Maps Pt ℓ) : Prop where
  challSim : ∀ X, K.f8 X → AdvEqW WF.f8 (M.challSim X) (M'.challSim X)
  privRedB : ∀ i < qe + 1, ∀ X, K.f8 X → AdvEqW WF.f8 (M.privRedB i X) (M'.privRedB i X)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1), ∀ X, K.f8 X →
    AdvEq (M.redCKAAuth tL X) (M'.redCKAAuth tL X)
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ X, K.f8 X →
      AdvEq (M.redPRNGAuth tL t X) (M'.redPRNGAuth tL t X)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ j < q + 1, ∀ stage la, ∀ X, K.f8 X →
      AdvEqW WF.fs (M.redFSAuth stage la j tL t X) (M'.redFSAuth stage la j tL t X)
  redCKAPriv : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, K.f8 X →
    AdvEq (M.redCKAPriv tL i X) (M'.redCKAPriv tL i X)
  redCKAPrivU : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, K.f8 X →
    AdvEq (M.redCKAPrivU tL i X) (M'.redCKAPrivU tL i X)
  redPRNGPriv : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ X, K.f8 X →
    AdvEq (M.redPRNGPriv tL i X) (M'.redPRNGPriv tL i X)
  redFSPriv : ∀ i < qe + 1, ∀ X, K.f8 X → AdvEqW WF.fs (M.redFSPriv i X) (M'.redFSPriv i X)
  redFSPrivCoin : ∀ i < qe + 1, ∀ X, K.f8 X → AdvEqW WF.fs (M.redFSPrivCoin i X) (M'.redFSPrivCoin i X)

structure Fig8CongrW (WF : WFits Pt ℓ) (K : Classes Pt ℓ) (qe q : ℕ) (M : Fig8Maps Pt ℓ) : Prop where
  challSim : ∀ {X X'}, K.f8 X' → AdvEqW WF.f8 X X' → AdvEqW WF.f8 (M.challSim X) (M.challSim X')
  privRedB : ∀ i < qe + 1, ∀ {X X'}, K.f8 X' → AdvEqW WF.f8 X X' → AdvEqW WF.f8 (M.privRedB i X) (M.privRedB i X')
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1), ∀ {X X'}, K.f8 X' →
    AdvEqW WF.f8 X X' → AdvEq (M.redCKAAuth tL X) (M.redCKAAuth tL X')
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ {X X'}, K.f8 X' → AdvEqW WF.f8 X X' →
      AdvEq (M.redPRNGAuth tL t X) (M.redPRNGAuth tL t X')
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qe + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qe + 2), ∀ j < q + 1, ∀ stage la, ∀ {X X'}, K.f8 X' →
      AdvEqW WF.f8 X X' → AdvEqW WF.fs (M.redFSAuth stage la j tL t X) (M.redFSAuth stage la j tL t X')
  redCKAPriv : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ {X X'}, K.f8 X' →
    AdvEqW WF.f8 X X' → AdvEq (M.redCKAPriv tL i X) (M.redCKAPriv tL i X')
  redCKAPrivU : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ {X X'}, K.f8 X' →
    AdvEqW WF.f8 X X' → AdvEq (M.redCKAPrivU tL i X) (M.redCKAPrivU tL i X')
  redPRNGPriv : ∀ i < qe + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, ∀ {X X'}, K.f8 X' →
    AdvEqW WF.f8 X X' → AdvEq (M.redPRNGPriv tL i X) (M.redPRNGPriv tL i X')
  redFSPriv : ∀ i < qe + 1, ∀ {X X'}, K.f8 X' → AdvEqW WF.f8 X X' → AdvEqW WF.fs (M.redFSPriv i X) (M.redFSPriv i X')
  redFSPrivCoin : ∀ i < qe + 1, ∀ {X X'}, K.f8 X' → AdvEqW WF.f8 X X' → AdvEqW WF.fs (M.redFSPrivCoin i X) (M.redFSPrivCoin i X')

structure SessAgreeW (WF : WFits Pt ℓ) (K : Classes Pt ℓ) (qep q : ℕ) (M M' : SessionMaps Pt ℓ) : Prop where
  fs : FsAgreeW WF K (min (2 * q) (q + 2)) M.fs M'.fs
  fig8 : Fig8AgreeW WF K (qep + 1) q M.fig8 M'.fig8
  spkLeakRed : ∀ s X, K.sess X → AdvEq (M.spk.spkLeakRed s X) (M'.spk.spkLeakRed s X)
  spkLeakRedU : ∀ F, K.prfFam F → AdvEq (M.spk.spkLeakRedU F) (M'.spk.spkLeakRedU F)
  hop2PrgRedK : ∀ j < spkSwapHybridCount, ∀ s X, K.sess X →
    PrgEq (M.spk.hop2PrgRedK j s X) (M'.spk.hop2PrgRedK j s X)
  hop2PrfRedK : ∀ j < spkSwapHybridCount, ∀ s X, K.sess X →
    AdvEq (M.spk.hop2PrfRedK j s X) (M'.spk.hop2PrfRedK j s X)
  simFig8 : ∀ X, K.sess X → AdvEqW WF.f8 (M.simFig8 X) (M'.simFig8 X)
  simDeliverForge : ∀ X, K.sess X → AdvEqW WF.df (M.simDeliverForge X) (M'.simDeliverForge X)
  epoch0Red : ∀ X, K.sess X → PrgEq (M.epoch0Red X) (M'.epoch0Red X)
  uniformStartRed : ∀ X, K.sess X → PrgEq (M.uniformStartRed X) (M'.uniformStartRed X)
  challSimDF : ∀ X, K.df X → AdvEqW WF.df (M.challSimDF X) (M'.challSimDF X)
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, K.df X → AdvEq (M.B_cka (some (t - 2)) t X) (M'.B_cka (some (t - 2)) t X)
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, K.df X → AdvEq (M.B_prng (some (t - 2)) t X) (M'.B_prng (some (t - 2)) t X)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X →
    AdvEqW WF.fs (M.B_fs stage la j (some (t - 2)) t X) (M'.B_fs stage la j (some (t - 2)) t X)
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, K.df X → AdvEq (M.B_cka (some (t - 3)) t X) (M'.B_cka (some (t - 3)) t X)
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, K.df X → AdvEq (M.B_prng (some (t - 3)) t X) (M'.B_prng (some (t - 3)) t X)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X →
    AdvEqW WF.fs (M.B_fs stage la j (some (t - 3)) t X) (M'.B_fs stage la j (some (t - 3)) t X)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ X, K.df X →
    AdvEq (M.B_cka_u tL par X) (M'.B_cka_u tL par X)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ X, K.df X →
      AdvEq (M.B_prng_u tL par t X) (M'.B_prng_u tL par t X)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ X, K.df X →
      AdvEqW WF.fs (M.B_fs_u stage la j tL par t X) (M'.B_fs_u stage la j tL par t X)

structure SessCongrW (WF : WFits Pt ℓ) (K : Classes Pt ℓ) (qep q : ℕ) (M : SessionMaps Pt ℓ) : Prop where
  fs : FsCongrW WF K (min (2 * q) (q + 2)) M.fs
  fig8 : Fig8CongrW WF K (qep + 1) q M.fig8
  spkLeakRedU : ∀ {F F'}, (∀ x, AdvEq (F x) (F' x)) → AdvEq (M.spk.spkLeakRedU F) (M.spk.spkLeakRedU F')
  challSimDF : ∀ {X X'}, K.df X' → AdvEqW WF.df X X' → AdvEqW WF.df (M.challSimDF X) (M.challSimDF X')
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' → AdvEq (M.B_cka (some (t - 2)) t X) (M.B_cka (some (t - 2)) t X')
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' → AdvEq (M.B_prng (some (t - 2)) t X) (M.B_prng (some (t - 2)) t X')
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
    AdvEqW WF.fs (M.B_fs stage la j (some (t - 2)) t X) (M.B_fs stage la j (some (t - 2)) t X')
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' → AdvEq (M.B_cka (some (t - 3)) t X) (M.B_cka (some (t - 3)) t X')
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' → AdvEq (M.B_prng (some (t - 3)) t X) (M.B_prng (some (t - 3)) t X')
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
    AdvEqW WF.fs (M.B_fs stage la j (some (t - 3)) t X) (M.B_fs stage la j (some (t - 3)) t X')
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
    AdvEq (M.B_cka_u tL par X) (M.B_cka_u tL par X')
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
      AdvEq (M.B_prng_u tL par t X) (M.B_prng_u tL par t X')
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la, ∀ {X X'}, K.df X' → AdvEqW WF.df X X' →
      AdvEqW WF.fs (M.B_fs_u stage la j tL par t X) (M.B_fs_u stage la j tL par t X')

theorem FsAgreeW.symm {WF : WFits Pt ℓ} {K : Classes Pt ℓ} {qR : ℕ} {M M' : FsMaps Pt ℓ}
    (h : FsAgreeW WF K qR M M') : FsAgreeW WF K qR M' M :=
  ⟨fun X hX => (h.pubRed X hX).symm, fun j hj X hX => (h.prgRedZero j hj X hX).symm,
   fun la X hX => (h.multiRed la X hX).symm, fun j hj X hX => (h.slotSaltRed j hj X hX).symm,
   fun X hX => (h.lSaltRed X hX).symm, fun j hj X hX => (h.slotWireRed j hj X hX).symm,
   fun X hX => (h.lWireRed X hX).symm, fun j hj X hX => (h.prgRedAuth j hj X hX).symm,
   fun la X hX => (h.multiRedAuth la X hX).symm⟩

theorem Fig8AgreeW.symm {WF : WFits Pt ℓ} {K : Classes Pt ℓ} {qe q : ℕ} {M M' : Fig8Maps Pt ℓ}
    (h : Fig8AgreeW WF K qe q M M') : Fig8AgreeW WF K qe q M' M :=
  ⟨fun X hX => (h.challSim X hX).symm, fun i hi X hX => (h.privRedB i hi X hX).symm,
   fun tL htL X hX => (h.redCKAAuth tL htL X hX).symm,
   fun tL htL t ht X hX => (h.redPRNGAuth tL htL t ht X hX).symm,
   fun tL htL t ht j hj st la X hX => (h.redFSAuth tL htL t ht j hj st la X hX).symm,
   fun i hi tL htL X hX => (h.redCKAPriv i hi tL htL X hX).symm,
   fun i hi tL htL X hX => (h.redCKAPrivU i hi tL htL X hX).symm,
   fun i hi tL htL X hX => (h.redPRNGPriv i hi tL htL X hX).symm,
   fun i hi X hX => (h.redFSPriv i hi X hX).symm,
   fun i hi X hX => (h.redFSPrivCoin i hi X hX).symm⟩

theorem SessAgreeW.symm {WF : WFits Pt ℓ} {K : Classes Pt ℓ} {qep q : ℕ}
    {M M' : SessionMaps Pt ℓ} (h : SessAgreeW WF K qep q M M') : SessAgreeW WF K qep q M' M :=
  ⟨h.fs.symm, h.fig8.symm, fun s X hX => (h.spkLeakRed s X hX).symm,
   fun F hF => (h.spkLeakRedU F hF).symm, fun j hj s X hX => (h.hop2PrgRedK j hj s X hX).symm,
   fun j hj s X hX => (h.hop2PrfRedK j hj s X hX).symm, fun X hX => (h.simFig8 X hX).symm,
   fun X hX => (h.simDeliverForge X hX).symm, fun X hX => (h.epoch0Red X hX).symm,
   fun X hX => (h.uniformStartRed X hX).symm, fun X hX => (h.challSimDF X hX).symm,
   fun t ht X hX => (h.B_cka2 t ht X hX).symm, fun t ht X hX => (h.B_prng2 t ht X hX).symm,
   fun t ht j hj st la X hX => (h.B_fs2 t ht j hj st la X hX).symm,
   fun t ht X hX => (h.B_cka3 t ht X hX).symm, fun t ht X hX => (h.B_prng3 t ht X hX).symm,
   fun t ht j hj st la X hX => (h.B_fs3 t ht j hj st la X hX).symm,
   fun tL htL par X hX => (h.B_cka_u tL htL par X hX).symm,
   fun tL htL par t ht X hX => (h.B_prng_u tL htL par t ht X hX).symm,
   fun tL htL par t ht j hj st la X hX => (h.B_fs_u tL htL par t ht j hj st la X hX).symm⟩

private theorem FsAgree.toW {K : Classes Pt ℓ} {qR : ℕ} {M M' : FsMaps Pt ℓ}
    (h : FsAgree K qR M M') : FsAgreeW (WFits.trivial Pt ℓ) K qR M M' :=
  ⟨fun X hX => (h.pubRed X hX).toAdvEqW, h.prgRedZero,
   fun la X hX => (h.multiRed la X hX).toAdvEqW, fun j hj X hX => (h.slotSaltRed j hj X hX).toAdvEqW,
   h.lSaltRed, fun j hj X hX => (h.slotWireRed j hj X hX).toAdvEqW,
   fun X hX => (h.lWireRed X hX).toAdvEqW, h.prgRedAuth,
   fun la X hX => (h.multiRedAuth la X hX).toAdvEqW⟩

private theorem FsCongr.toW {K : Classes Pt ℓ} {qR : ℕ} {M : FsMaps Pt ℓ}
    (h : FsCongr qR M) : FsCongrW (WFits.trivial Pt ℓ) K qR M where
  pubRed {_ _} _ hX := (h.pubRed (advEqW_true_iff.mp hX)).toAdvEqW
  prgRedZero j hj {_ _} _ hX := h.prgRedZero j hj (advEqW_true_iff.mp hX)
  multiRed la {_ _} _ hX := (h.multiRed la (advEqW_true_iff.mp hX)).toAdvEqW
  slotSaltRed j hj {_ _} _ hX := (h.slotSaltRed j hj (advEqW_true_iff.mp hX)).toAdvEqW
  lSaltRed {_ _} _ hX := h.lSaltRed (advEqW_true_iff.mp hX)
  slotWireRed j hj {_ _} _ hX := (h.slotWireRed j hj (advEqW_true_iff.mp hX)).toAdvEqW
  lWireRed {_ _} _ hX := (h.lWireRed (advEqW_true_iff.mp hX)).toAdvEqW
  prgRedAuth j hj {_ _} _ hX := h.prgRedAuth j hj (advEqW_true_iff.mp hX)
  multiRedAuth la {_ _} _ hX := (h.multiRedAuth la (advEqW_true_iff.mp hX)).toAdvEqW

private theorem Fig8Agree.toW {K : Classes Pt ℓ} {qe q : ℕ} {M M' : Fig8Maps Pt ℓ}
    (h : Fig8Agree K qe q M M') : Fig8AgreeW (WFits.trivial Pt ℓ) K qe q M M' :=
  ⟨fun X hX => (h.challSim X hX).toAdvEqW, fun i hi X hX => (h.privRedB i hi X hX).toAdvEqW,
   h.redCKAAuth, h.redPRNGAuth,
   fun tL htL t ht j hj st la X hX => (h.redFSAuth tL htL t ht j hj st la X hX).toAdvEqW,
   h.redCKAPriv, h.redCKAPrivU, h.redPRNGPriv,
   fun i hi X hX => (h.redFSPriv i hi X hX).toAdvEqW,
   fun i hi X hX => (h.redFSPrivCoin i hi X hX).toAdvEqW⟩

private theorem Fig8Congr.toW {K : Classes Pt ℓ} {qe q : ℕ} {M : Fig8Maps Pt ℓ}
    (h : Fig8Congr qe q M) : Fig8CongrW (WFits.trivial Pt ℓ) K qe q M where
  challSim {_ _} _ hX := (h.challSim (advEqW_true_iff.mp hX)).toAdvEqW
  privRedB i hi {_ _} _ hX := (h.privRedB i hi (advEqW_true_iff.mp hX)).toAdvEqW
  redCKAAuth tL htL {_ _} _ hX := h.redCKAAuth tL htL (advEqW_true_iff.mp hX)
  redPRNGAuth tL htL t ht {_ _} _ hX := h.redPRNGAuth tL htL t ht (advEqW_true_iff.mp hX)
  redFSAuth tL htL t ht j hj st la {_ _} _ hX := (h.redFSAuth tL htL t ht j hj st la (advEqW_true_iff.mp hX)).toAdvEqW
  redCKAPriv i hi tL htL {_ _} _ hX := h.redCKAPriv i hi tL htL (advEqW_true_iff.mp hX)
  redCKAPrivU i hi tL htL {_ _} _ hX := h.redCKAPrivU i hi tL htL (advEqW_true_iff.mp hX)
  redPRNGPriv i hi tL htL {_ _} _ hX := h.redPRNGPriv i hi tL htL (advEqW_true_iff.mp hX)
  redFSPriv i hi {_ _} _ hX := (h.redFSPriv i hi (advEqW_true_iff.mp hX)).toAdvEqW
  redFSPrivCoin i hi {_ _} _ hX := (h.redFSPrivCoin i hi (advEqW_true_iff.mp hX)).toAdvEqW

private theorem SessAgree.toW {K : Classes Pt ℓ} {qep q : ℕ} {M M' : SessionMaps Pt ℓ}
    (h : SessAgree K qep q M M') : SessAgreeW (WFits.trivial Pt ℓ) K qep q M M' :=
  ⟨h.fs.toW, h.fig8.toW, h.spkLeakRed, h.spkLeakRedU, h.hop2PrgRedK, h.hop2PrfRedK,
   fun X hX => (h.simFig8 X hX).toAdvEqW, fun X hX => (h.simDeliverForge X hX).toAdvEqW,
   h.epoch0Red, h.uniformStartRed, fun X hX => (h.challSimDF X hX).toAdvEqW,
   h.B_cka2, h.B_prng2, fun t ht j hj st la X hX => (h.B_fs2 t ht j hj st la X hX).toAdvEqW,
   h.B_cka3, h.B_prng3, fun t ht j hj st la X hX => (h.B_fs3 t ht j hj st la X hX).toAdvEqW,
   h.B_cka_u, h.B_prng_u,
   fun tL htL par t ht j hj st la X hX => (h.B_fs_u tL htL par t ht j hj st la X hX).toAdvEqW⟩

private theorem SessCongr.toW {K : Classes Pt ℓ} {qep q : ℕ} {M : SessionMaps Pt ℓ}
    (h : SessCongr qep q M) : SessCongrW (WFits.trivial Pt ℓ) K qep q M where
  fs := h.fs.toW
  fig8 := h.fig8.toW
  spkLeakRedU := h.spkLeakRedU
  challSimDF {_ _} _ hX := (h.challSimDF (advEqW_true_iff.mp hX)).toAdvEqW
  B_cka2 t ht {_ _} _ hX := h.B_cka2 t ht (advEqW_true_iff.mp hX)
  B_prng2 t ht {_ _} _ hX := h.B_prng2 t ht (advEqW_true_iff.mp hX)
  B_fs2 t ht j hj st la {_ _} _ hX := (h.B_fs2 t ht j hj st la (advEqW_true_iff.mp hX)).toAdvEqW
  B_cka3 t ht {_ _} _ hX := h.B_cka3 t ht (advEqW_true_iff.mp hX)
  B_prng3 t ht {_ _} _ hX := h.B_prng3 t ht (advEqW_true_iff.mp hX)
  B_fs3 t ht j hj st la {_ _} _ hX := (h.B_fs3 t ht j hj st la (advEqW_true_iff.mp hX)).toAdvEqW
  B_cka_u tL htL par {_ _} _ hX := h.B_cka_u tL htL par (advEqW_true_iff.mp hX)
  B_prng_u tL htL par t ht {_ _} _ hX := h.B_prng_u tL htL par t ht (advEqW_true_iff.mp hX)
  B_fs_u tL htL par t ht j hj st la {_ _} _ hX := (h.B_fs_u tL htL par t ht j hj st la (advEqW_true_iff.mp hX)).toAdvEqW

end Preds

/-! ## 3. `WF`-indexed FS-AEAD, chain, and session bounds -/

private theorem addC {a a' b b' : ℝ≥0∞} (h₁ : a = a') (h₂ : b = b') : a + b = a' + b' :=
  h₁ ▸ h₂ ▸ rfl

private theorem mulC (c : ℝ≥0∞) {a a' : ℝ≥0∞} (h : a = a') : c * a = c * a' :=
  congrArg (c * ·) h

section FsW

variable {Pt : Type} {ℓ : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ} {qR : ℕ}

theorem FsAgreeW.chain {M M' : FsMaps Pt ℓ} (hCg : FsCongrW WF K qR M)
    (hAg : FsAgreeW WF K qR M M') (hP : FsPres K qR M') {X X' : FsAdv Pt ℓ}
    (hX : AdvEqW WF.fs X X') (hK : K.fs X') :
    AdvEqW WF.pub (M.pubRed X) (M'.pubRed X') ∧
    (∀ j < fsSlotCount qR, PrgEq (M.prgRedZero (slotToHybridHopIndex qR j) (M.pubRed X))
      (M'.prgRedZero (slotToHybridHopIndex qR j) (M'.pubRed X'))) ∧
    (∀ j < fsSlotCount qR, PrgEq (M.prgRedAuth (slotToHybridHopIndex qR j) (M.pubRed X))
      (M'.prgRedAuth (slotToHybridHopIndex qR j) (M'.pubRed X'))) ∧
    (∀ j < fsSlotCount qR, ∀ la,
      AdvEq (M.lSaltRed (M.slotSaltRed (slotToHybridHopIndex qR j) (M.multiRed la (M.pubRed X))))
        (M'.lSaltRed (M'.slotSaltRed (slotToHybridHopIndex qR j) (M'.multiRed la (M'.pubRed X'))))) ∧
    (∀ j < fsSlotCount qR, ∀ la,
      AdvEqW WF.wire
        (M.lWireRed (M.slotWireRed (slotToHybridHopIndex qR j) (M.multiRed la (M.pubRed X))))
        (M'.lWireRed (M'.slotWireRed (slotToHybridHopIndex qR j) (M'.multiRed la (M'.pubRed X'))))) ∧
    (∀ j < fsSlotCount qR, ∀ la,
      AdvEq (M.lSaltRed (M.slotSaltRed (slotToHybridHopIndex qR j) (M.multiRedAuth la (M.pubRed X))))
        (M'.lSaltRed (M'.slotSaltRed (slotToHybridHopIndex qR j) (M'.multiRedAuth la (M'.pubRed X'))))) ∧
    (∀ j < fsSlotCount qR, ∀ la,
      AdvEqW WF.wire (M.lWireRed (M.slotWireRed (slotToHybridHopIndex qR j) (M.multiRedAuth la (M.pubRed X))))
        (M'.lWireRed (M'.slotWireRed (slotToHybridHopIndex qR j) (M'.multiRedAuth la (M'.pubRed X'))))) := by
  have hp := (hCg.pubRed hK hX).trans (hAg.pubRed X' hK)
  have hpk := hP.pubRed X' hK
  have hSalt : ∀ j (hj : j < fsSlotCount qR) {S S'}, K.slot S' → AdvEqW WF.slot S S' →
      AdvEq (M.lSaltRed (M.slotSaltRed (slotToHybridHopIndex qR j) S))
        (M'.lSaltRed (M'.slotSaltRed (slotToHybridHopIndex qR j) S')) := fun j hj _ _ hS' hS =>
    let hk := hP.slotSaltRed j hj _ hS'
    (hCg.lSaltRed hk ((hCg.slotSaltRed j hj hS' hS).trans (hAg.slotSaltRed j hj _ hS'))).trans (hAg.lSaltRed _ hk)
  have hWire : ∀ j (hj : j < fsSlotCount qR) {S S'}, K.slot S' → AdvEqW WF.slot S S' →
      AdvEqW WF.wire (M.lWireRed (M.slotWireRed (slotToHybridHopIndex qR j) S))
        (M'.lWireRed (M'.slotWireRed (slotToHybridHopIndex qR j) S')) := fun j hj _ _ hS' hS =>
    let hk := hP.slotWireRed j hj _ hS'
    (hCg.lWireRed hk ((hCg.slotWireRed j hj hS' hS).trans (hAg.slotWireRed j hj _ hS'))).trans (hAg.lWireRed _ hk)
  exact ⟨hp,
    fun j hj => (hCg.prgRedZero j hj hpk hp).trans (hAg.prgRedZero j hj _ hpk),
    fun j hj => (hCg.prgRedAuth j hj hpk hp).trans (hAg.prgRedAuth j hj _ hpk),
    fun j hj la => hSalt j hj (hP.multiRed la _ hpk) ((hCg.multiRed la hpk hp).trans (hAg.multiRed la _ hpk)),
    fun j hj la => hWire j hj (hP.multiRed la _ hpk) ((hCg.multiRed la hpk hp).trans (hAg.multiRed la _ hpk)),
    fun j hj la => hSalt j hj (hP.multiRedAuth la _ hpk) ((hCg.multiRedAuth la hpk hp).trans (hAg.multiRedAuth la _ hpk)),
    fun j hj la => hWire j hj (hP.multiRedAuth la _ hpk) ((hCg.multiRedAuth la hpk hp).trans (hAg.multiRedAuth la _ hpk))⟩

theorem fsAeadAuthSlotSumBoundG_congrW [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec)
    (hWire : ∀ t y, wireGameFit (lWire C codec ℓ) t y → WF.wire t y)
    (M M' : FsMaps Pt ℓ) (A A' : Bool → Bool → FsAdv Pt ℓ)
    (hCg : FsCongrW WF K qR M) (hAg : FsAgreeW WF K qR M M') (hP : FsPres K qR M')
    (hA : ∀ stage la, AdvEqW WF.fs (A stage la) (A' stage la)) (hK : ∀ stage la, K.fs (A' stage la)) :
    fsAeadAuthSlotSumBoundG C codec qR M A = fsAeadAuthSlotSumBoundG C codec qR M' A' := by
  unfold fsAeadAuthSlotSumBoundG
  refine mulC 2 (Finset.sum_congr rfl fun k hk => ?_)
  have hk' : k < fsSlotCount qR := Finset.mem_range.mp hk
  have hc := fun b l => hAg.chain hCg hP (hA b l) (hK b l)
  exact addC (addC (prgAdvantage_congr_prgEq _ ((hc false _).2.2.1 k hk'))
    (mulC 2 (prfAdvantage_congr_advEq _ ((hc false _).2.2.2.2.2.1 k hk' _))))
    (wireOtccaAdvantage_congr_advEqW _ hWire ((hc true _).2.2.2.2.2.2 k hk' _))

theorem fsAeadMixtureBoundG_congrW {α : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec)
    (hWire : ∀ t y, wireGameFit (lWire C codec ℓ) t y → WF.wire t y)
    (oa : ProbComp α) (qd : ℕ) (M M' : α → FsMaps Pt ℓ) (A A' : α → FsAdv Pt ℓ)
    (hCg : ∀ o ∈ support oa, FsCongrW WF K qR (M o))
    (hAg : ∀ o ∈ support oa, FsAgreeW WF K qR (M o) (M' o))
    (hP : ∀ o ∈ support oa, FsPres K qR (M' o))
    (hA : ∀ o ∈ support oa, AdvEqW WF.fs (A o) (A' o)) (hK : ∀ o ∈ support oa, K.fs (A' o)) :
    fsAeadMixtureBoundG C codec oa qR qd M A = fsAeadMixtureBoundG C codec oa qR qd M' A' := by
  unfold fsAeadMixtureBoundG
  have hc := fun o (ho : o ∈ support oa) => (hAg o ho).chain (hCg o ho) (hP o ho) (hA o ho) (hK o ho)
  refine addC (mulC 2 (Finset.sum_congr rfl fun j hj => ?_)) rfl
  have hj' : j < fsSlotCount qR := Finset.mem_range.mp hj
  exact addC (prgAdvantage_prefixPrgAvg_congr_prgEq _ oa _ _ fun o ho => (hc o ho).2.1 j hj')
    (addC (mulC 2 (prfAdvantage_prefixPrfAvg_congr_advEq _ oa _ _ fun o ho => (hc o ho).2.2.2.1 j hj' _))
      (wireOtccaAdvantage_prefixWireAvg_congr_advEqW _ hWire oa _ _ fun o ho => (hc o ho).2.2.2.2.1 j hj' _))

theorem fsAeadAuthMixtureCompBoundG_congrW {α : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec)
    (hWire : ∀ t y, wireGameFit (lWire C codec ℓ) t y → WF.wire t y)
    (oa : ProbComp α) (M M' : α → FsMaps Pt ℓ) (A A' : Bool → Bool → α → FsAdv Pt ℓ)
    (hCg : ∀ o ∈ support oa, FsCongrW WF K qR (M o))
    (hAg : ∀ o ∈ support oa, FsAgreeW WF K qR (M o) (M' o))
    (hP : ∀ o ∈ support oa, FsPres K qR (M' o))
    (hA : ∀ stage la, ∀ o ∈ support oa, AdvEqW WF.fs (A stage la o) (A' stage la o))
    (hK : ∀ stage la, ∀ o ∈ support oa, K.fs (A' stage la o)) :
    fsAeadAuthMixtureCompBoundG C codec oa qR M A = fsAeadAuthMixtureCompBoundG C codec oa qR M' A' := by
  unfold fsAeadAuthMixtureCompBoundG
  have hc := fun b l o (ho : o ∈ support oa) =>
    (hAg o ho).chain (hCg o ho) (hP o ho) (hA b l o ho) (hK b l o ho)
  refine mulC 2 (Finset.sum_congr rfl fun j hj => ?_)
  have hj' : j < fsSlotCount qR := Finset.mem_range.mp hj
  exact addC (addC (prgAdvantage_prefixPrgAvg_congr_prgEq _ oa _ _ fun o ho => (hc false _ o ho).2.2.1 j hj')
    (mulC 2 (prfAdvantage_prefixPrfAvg_congr_advEq _ oa _ _ fun o ho => (hc false _ o ho).2.2.2.2.2.1 j hj' _)))
    (wireOtccaAdvantage_prefixWireAvg_congr_advEqW _ hWire oa _ _ fun o ho => (hc true _ o ho).2.2.2.2.2.2 j hj' _)

end FsW

section ChainsW

variable {Pt : Type} {ℓ : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ} {qep q : ℕ}
  {M M' : SessionMaps Pt ℓ}

theorem SessAgreeW.simChain (hCg : SessCongrW WF K qep q M) (hAg : SessAgreeW WF K qep q M M')
    (hP : SessPres K qep q M') {X : SessAdv ℓ} (hX : K.sess X) :
    AdvEqW WF.f8 (M.simFig8 X) (M'.simFig8 X) ∧ K.f8 (M'.simFig8 X) ∧
    AdvEqW WF.f8 (M.fig8.challSim (M.simFig8 X)) (M'.fig8.challSim (M'.simFig8 X)) ∧
    K.f8 (M'.fig8.challSim (M'.simFig8 X)) ∧
    (∀ i < (qep + 1) + 1,
      AdvEqW WF.f8 (M.fig8.privRedB i (M.simFig8 X)) (M'.fig8.privRedB i (M'.simFig8 X)) ∧
        K.f8 (M'.fig8.privRedB i (M'.simFig8 X))) :=
  let h1 := hAg.simFig8 X hX; let k1 := hP.simFig8 X hX
  ⟨h1, k1, (hCg.fig8.challSim k1 h1).trans (hAg.fig8.challSim _ k1), hP.fig8.challSim _ k1,
   fun i hi => ⟨(hCg.fig8.privRedB i hi k1 h1).trans (hAg.fig8.privRedB i hi _ k1), hP.fig8.privRedB i hi _ k1⟩⟩

theorem SessAgreeW.dfChain (hCg : SessCongrW WF K qep q M) (hAg : SessAgreeW WF K qep q M M')
    (hP : SessPres K qep q M') {X : SessAdv ℓ} (hX : K.sess X) :
    AdvEqW WF.df (M.challSimDF (M.simDeliverForge X)) (M'.challSimDF (M'.simDeliverForge X)) ∧
    K.df (M'.challSimDF (M'.simDeliverForge X)) :=
  let h1 := hAg.simDeliverForge X hX; let k1 := hP.simDeliverForge X hX
  ⟨(hCg.challSimDF k1 h1).trans (hAg.challSimDF _ k1), hP.challSimDF _ k1⟩

end ChainsW

section BoundsW

variable {Pt : Type} {ℓ : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ} {qep q : ℕ}
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem fig8MixShortAuthV1G_congrW {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hWire : ∀ t y, wireGameFit (lWire Z protoSignalCodec ℓ) t y → WF.wire t y)
    (oa : ProbComp α) (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o)) (hK : ∀ o ∈ support oa, K.sess (A o)) :
    fig8MixShortAuthV1G Z Dh encPt qep q oa M A = fig8MixShortAuthV1G Z Dh encPt qep q oa M' A := by
  unfold fig8MixShortAuthV1G; dsimp only
  have hc := fun o (ho : o ∈ support oa) => (hAg o ho).simChain (hCg o ho) (hP o ho) (hK o ho)
  refine mulC 2 (Finset.sum_congr rfl fun tL htL => addC (addC ?_ (Finset.sum_congr rfl fun t ht => ?_)) rfl)
  · exact ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
      ((hCg o ho).fig8.redCKAAuth tL htL (hc o ho).2.2.2.1 (hc o ho).2.2.1).trans
        ((hAg o ho).fig8.redCKAAuth tL htL _ (hc o ho).2.2.2.1)
  · refine addC (mulC 2 (prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
        ((hCg o ho).fig8.redPRNGAuth tL htL t ht (hc o ho).2.2.2.1 (hc o ho).2.2.1).trans
          ((hAg o ho).fig8.redPRNGAuth tL htL t ht _ (hc o ho).2.2.2.1)))
      (Finset.sum_congr rfl fun j hj => ?_)
    have hj' : j < q + 1 := Finset.mem_range.mp hj
    exact fsAeadAuthMixtureCompBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire oa _ _ _ _
      (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
      (fun stage la o ho =>
        ((hCg o ho).fig8.redFSAuth tL htL t ht j hj' stage la (hc o ho).2.2.2.1 (hc o ho).2.2.1).trans
          ((hAg o ho).fig8.redFSAuth tL htL t ht j hj' stage la _ (hc o ho).2.2.2.1))
      (fun stage la o ho => (hP o ho).fig8.redFSAuth tL htL t ht j hj' stage la _ (hc o ho).2.2.2.1)

theorem fig8MixShortPrivV1G_congrW {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hWire : ∀ t y, wireGameFit (lWire Z protoSignalCodec ℓ) t y → WF.wire t y)
    (oa : ProbComp α) (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o)) (hK : ∀ o ∈ support oa, K.sess (A o)) :
    fig8MixShortPrivV1G Z Dh encPt qep q oa M A = fig8MixShortPrivV1G Z Dh encPt qep q oa M' A := by
  unfold fig8MixShortPrivV1G; dsimp only
  have hc := fun o (ho : o ∈ support oa) => (hAg o ho).simChain (hCg o ho) (hP o ho) (hK o ho)
  refine mulC 2 (Finset.sum_congr rfl fun i hi => ?_)
  have hi' : i < (qep + 1) + 1 := Finset.mem_range.mp hi
  have hpv := fun o (ho : o ∈ support oa) => (hc o ho).2.2.2.2 i hi'
  exact addC (addC (Finset.sum_congr rfl fun tL htL =>
      addC (addC (mulC 2 (ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
          ((hCg o ho).fig8.redCKAPriv i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
            ((hAg o ho).fig8.redCKAPriv i hi' tL htL _ (hpv o ho).2)))
        (mulC 2 (ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
          ((hCg o ho).fig8.redCKAPrivU i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
            ((hAg o ho).fig8.redCKAPrivU i hi' tL htL _ (hpv o ho).2))))
        (mulC 2 (prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
          ((hCg o ho).fig8.redPRNGPriv i hi' tL htL (hpv o ho).2 (hpv o ho).1).trans
            ((hAg o ho).fig8.redPRNGPriv i hi' tL htL _ (hpv o ho).2))))
      (fsAeadMixtureBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire oa q _ _ _ _
        (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
        (fun o ho => ((hCg o ho).fig8.redFSPriv i hi' (hpv o ho).2 (hpv o ho).1).trans
          ((hAg o ho).fig8.redFSPriv i hi' _ (hpv o ho).2))
        (fun o ho => (hP o ho).fig8.redFSPriv i hi' _ (hpv o ho).2)))
    (mulC 2 (fsAeadMixtureBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire oa q _ _ _ _
      (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
      (fun o ho => ((hCg o ho).fig8.redFSPrivCoin i hi' (hpv o ho).2 (hpv o ho).1).trans
        ((hAg o ho).fig8.redFSPrivCoin i hi' _ (hpv o ho).2))
      (fun o ho => (hP o ho).fig8.redFSPrivCoin i hi' _ (hpv o ho).2)))

theorem hiddenSaltMixtureBoundG_congrW {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hWire : ∀ t y, wireGameFit (lWire Z protoSignalCodec ℓ) t y → WF.wire t y)
    (δ : ℝ≥0∞) (oa : ProbComp α) (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o)) (hK : ∀ o ∈ support oa, K.sess (A o)) :
    hiddenSaltMixtureBoundG Z Dh encPt qep q δ oa M A =
      hiddenSaltMixtureBoundG Z Dh encPt qep q δ oa M' A := by
  unfold hiddenSaltMixtureBoundG; dsimp only
  have hc := fun o (ho : o ∈ support oa) => (hAg o ho).dfChain (hCg o ho) (hP o ho) (hK o ho)
  refine addC (addC (addC (addC (Finset.sum_congr rfl fun t ht => ?_)
    (Finset.sum_congr rfl fun t ht => ?_))
    (Finset.sum_congr rfl fun tL htL => Finset.sum_congr rfl fun par _ => ?_)) rfl) rfl
  · refine addC (addC (addC
      (lintegral_congr_of_support oa _ _ fun o ho => ckaAdvantage_congr_advEq _ _ _
        (((hCg o ho).B_cka2 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_cka2 t ht _ (hc o ho).2)))
      (lintegral_congr_of_support oa _ _ fun o ho => prngAdvantage_congr_advEq _
        (((hCg o ho).B_prng2 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_prng2 t ht _ (hc o ho).2))))
      (Finset.sum_congr rfl fun j hj => lintegral_congr_of_support oa _ _ fun o ho =>
        fsAeadAuthSlotSumBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire _ _ _ _
          (hCg o ho).fs (hAg o ho).fs (hP o ho).fs
          (fun stage la => ((hCg o ho).B_fs2 t ht j (Finset.mem_range.mp hj) stage la (hc o ho).2 (hc o ho).1).trans
            ((hAg o ho).B_fs2 t ht j (Finset.mem_range.mp hj) stage la _ (hc o ho).2))
          (fun stage la => (hP o ho).B_fs2 t ht j (Finset.mem_range.mp hj) stage la _ (hc o ho).2))) rfl
  · refine addC (addC (addC
      (lintegral_congr_of_support oa _ _ fun o ho => ckaAdvantage_congr_advEq _ _ _
        (((hCg o ho).B_cka3 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_cka3 t ht _ (hc o ho).2)))
      (lintegral_congr_of_support oa _ _ fun o ho => prngAdvantage_congr_advEq _
        (((hCg o ho).B_prng3 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_prng3 t ht _ (hc o ho).2))))
      (Finset.sum_congr rfl fun j hj => lintegral_congr_of_support oa _ _ fun o ho =>
        fsAeadAuthSlotSumBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire _ _ _ _
          (hCg o ho).fs (hAg o ho).fs (hP o ho).fs
          (fun stage la => ((hCg o ho).B_fs3 t ht j (Finset.mem_range.mp hj) stage la (hc o ho).2 (hc o ho).1).trans
            ((hAg o ho).B_fs3 t ht j (Finset.mem_range.mp hj) stage la _ (hc o ho).2))
          (fun stage la => (hP o ho).B_fs3 t ht j (Finset.mem_range.mp hj) stage la _ (hc o ho).2))) rfl
  · refine addC (addC
      (lintegral_congr_of_support oa _ _ fun o ho => ckaAdvantage_congr_advEq _ _ _
        (((hCg o ho).B_cka_u tL htL par (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_cka_u tL htL par _ (hc o ho).2)))
      (Finset.sum_congr rfl fun t ht => addC
        (lintegral_congr_of_support oa _ _ fun o ho => prngAdvantage_congr_advEq _
          (((hCg o ho).B_prng_u tL htL par t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_prng_u tL htL par t ht _ (hc o ho).2)))
        (Finset.sum_congr rfl fun j hj => lintegral_congr_of_support oa _ _ fun o ho =>
          fsAeadAuthSlotSumBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire _ _ _ _
            (hCg o ho).fs (hAg o ho).fs (hP o ho).fs
            (fun stage la => ((hCg o ho).B_fs_u tL htL par t ht j (Finset.mem_range.mp hj) stage la (hc o ho).2 (hc o ho).1).trans
              ((hAg o ho).B_fs_u tL htL par t ht j (Finset.mem_range.mp hj) stage la _ (hc o ho).2))
            (fun stage la => (hP o ho).B_fs_u tL htL par t ht j (Finset.mem_range.mp hj) stage la _ (hc o ho).2)))) rfl

theorem uniformStartMixtureBoundG_congrW {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hWire : ∀ t y, wireGameFit (lWire Z protoSignalCodec ℓ) t y → WF.wire t y)
    (lam : Pt) (δ : ℝ≥0∞) (oa : ProbComp α) (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o))
    (hR : ∀ X, K.sess X → K.sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 X))
    (hK : ∀ o ∈ support oa, K.sess (A o)) :
    uniformStartMixtureBoundG Z Dh encPt lam qep q δ oa M A =
      uniformStartMixtureBoundG Z Dh encPt lam qep q δ oa M' A := by
  have hK' : ∀ o ∈ support oa, K.sess ((fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)) o) :=
    fun o ho => hR _ (hK o ho)
  unfold uniformStartMixtureBoundG
  rw [fig8MixShortAuthV1G_congrW Z Dh encPt hWire oa M M' _ hCg hAg hP hK',
    fig8MixShortPrivV1G_congrW Z Dh encPt hWire oa M M' _ hCg hAg hP hK',
    hiddenSaltMixtureBoundG_congrW Z Dh encPt hWire δ oa M M' _ hCg hAg hP hK',
    prgAdvantage_prefixPrgAvg_congr_prgEq _ oa
      (fun o => (M o).epoch0Red (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)))
      (fun o => (M' o).epoch0Red (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)))
      fun o ho => (hAg o ho).epoch0Red _ (hK' o ho),
    prgAdvantage_prefixPrgAvg_congr_prgEq _ oa
      (fun o => (M o).uniformStartRed (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)))
      (fun o => (M' o).uniformStartRed (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)))
      fun o ho => (hAg o ho).uniformStartRed _ (hK' o ho)]

/-- **`WF`-indexed distributional congruence of `sessionAdvantageBoundG` in the adversary maps.** -/
theorem sessionAdvantageBoundG_congrW {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hWire : ∀ t y, wireGameFit (lWire C protoSignalCodec ℓ) t y → WF.wire t y)
    (δ : ℝ≥0∞) (oa : ProbComp α) (s : α → BitVec 256) (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o))
    (hR : ∀ X, K.sess X → K.sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 X))
    (hK : ∀ o ∈ support oa, K.sess (A o)) :
    sessionAdvantageBoundG C Dh encPt qep q δ oa s M A =
      sessionAdvantageBoundG C Dh encPt qep q δ oa s M' A := by
  have hU : ∀ o ∈ support oa,
      AdvEq ((M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))
        ((M' o).spk.spkLeakRedU (fun x => (M' o).spk.spkLeakRed x (A o))) := fun o ho =>
    ((hCg o ho).spkLeakRedU fun x => (hAg o ho).spkLeakRed x _ (hK o ho)).trans
      ((hAg o ho).spkLeakRedU _ ((hP o ho).spkLeakRed _ (hK o ho)))
  unfold sessionAdvantageBoundG
  rw [uniformStartMixtureBoundG_congrW C Dh encPt hWire 0 δ oa M M' A hCg hAg hP hR hK,
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa
      (fun o => (M o).spk.spkLeakRed (s o) (A o)) (fun o => (M' o).spk.spkLeakRed (s o) (A o))
      fun o ho => (hAg o ho).spkLeakRed _ _ (hK o ho),
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa
      (fun o => (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))
      (fun o => (M' o).spk.spkLeakRedU (fun x => (M' o).spk.spkLeakRed x (A o))) hU]
  refine addC rfl (mulC 2 (addC (addC (addC (addC (addC rfl
    (Finset.sum_congr rfl fun j hj => ?_)) rfl) rfl) rfl) rfl))
  have hj' : j < spkSwapHybridCount := Finset.mem_range.mp hj
  rw [prgAdvantage_prefixPrgAvg_congr_prgEq _ oa
      (fun o => (M o).spk.hop2PrgRedK j (s o) (A o)) (fun o => (M' o).spk.hop2PrgRedK j (s o) (A o))
      fun o ho => (hAg o ho).hop2PrgRedK j hj' _ _ (hK o ho),
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa
      (fun o => (M o).spk.hop2PrfRedK j (s o) (A o)) (fun o => (M' o).spk.hop2PrfRedK j (s o) (A o))
      fun o ho => (hAg o ho).hop2PrfRedK j hj' _ _ (hK o ho)]

end BoundsW

/-! ## 4. Unindexed corollaries (`WF := WFits.trivial Pt ℓ`) -/

section UnindexedCorollaries

variable {Pt : Type} {ℓ : ℕ} {K : Classes Pt ℓ} {qR qep q : ℕ}

theorem FsAgree.chain {M M' : FsMaps Pt ℓ} (hCg : FsCongr qR M) (hAg : FsAgree K qR M M')
    (hP : FsPres K qR M') {X X' : FsAdv Pt ℓ} (hX : AdvEq X X') (hK : K.fs X') :
    AdvEq (M.pubRed X) (M'.pubRed X') ∧
    (∀ j < fsSlotCount qR, PrgEq (M.prgRedZero (slotToHybridHopIndex qR j) (M.pubRed X))
      (M'.prgRedZero (slotToHybridHopIndex qR j) (M'.pubRed X'))) ∧
    (∀ j < fsSlotCount qR, PrgEq (M.prgRedAuth (slotToHybridHopIndex qR j) (M.pubRed X))
      (M'.prgRedAuth (slotToHybridHopIndex qR j) (M'.pubRed X'))) ∧
    (∀ j < fsSlotCount qR, ∀ la,
      AdvEq (M.lSaltRed (M.slotSaltRed (slotToHybridHopIndex qR j) (M.multiRed la (M.pubRed X))))
        (M'.lSaltRed (M'.slotSaltRed (slotToHybridHopIndex qR j) (M'.multiRed la (M'.pubRed X'))))) ∧
    (∀ j < fsSlotCount qR, ∀ la,
      AdvEq (M.lWireRed (M.slotWireRed (slotToHybridHopIndex qR j) (M.multiRed la (M.pubRed X))))
        (M'.lWireRed (M'.slotWireRed (slotToHybridHopIndex qR j) (M'.multiRed la (M'.pubRed X'))))) ∧
    (∀ j < fsSlotCount qR, ∀ la,
      AdvEq (M.lSaltRed (M.slotSaltRed (slotToHybridHopIndex qR j) (M.multiRedAuth la (M.pubRed X))))
        (M'.lSaltRed (M'.slotSaltRed (slotToHybridHopIndex qR j) (M'.multiRedAuth la (M'.pubRed X'))))) ∧
    (∀ j < fsSlotCount qR, ∀ la,
      AdvEq (M.lWireRed (M.slotWireRed (slotToHybridHopIndex qR j) (M.multiRedAuth la (M.pubRed X))))
        (M'.lWireRed (M'.slotWireRed (slotToHybridHopIndex qR j) (M'.multiRedAuth la (M'.pubRed X'))))) :=
  let h := hAg.toW.chain hCg.toW hP hX.toAdvEqW hK
  ⟨advEqW_true_iff.mp h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j hj la => advEqW_true_iff.mp (h.2.2.2.2.1 j hj la),
   h.2.2.2.2.2.1, fun j hj la => advEqW_true_iff.mp (h.2.2.2.2.2.2 j hj la)⟩

theorem fsAeadAuthSlotSumBoundG_congr [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (M M' : FsMaps Pt ℓ) (A A' : Bool → Bool → FsAdv Pt ℓ)
    (hCg : FsCongr qR M) (hAg : FsAgree K qR M M') (hP : FsPres K qR M')
    (hA : ∀ stage la, AdvEq (A stage la) (A' stage la)) (hK : ∀ stage la, K.fs (A' stage la)) :
    fsAeadAuthSlotSumBoundG C codec qR M A = fsAeadAuthSlotSumBoundG C codec qR M' A' :=
  fsAeadAuthSlotSumBoundG_congrW (WF := WFits.trivial Pt ℓ) C codec (fun _ _ _ => trivial) M M' A A'
    hCg.toW hAg.toW hP (fun s l => (hA s l).toAdvEqW) hK

theorem fsAeadMixtureBoundG_congr {α : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (oa : ProbComp α) (qd : ℕ)
    (M M' : α → FsMaps Pt ℓ) (A A' : α → FsAdv Pt ℓ)
    (hCg : ∀ o ∈ support oa, FsCongr qR (M o)) (hAg : ∀ o ∈ support oa, FsAgree K qR (M o) (M' o))
    (hP : ∀ o ∈ support oa, FsPres K qR (M' o)) (hA : ∀ o ∈ support oa, AdvEq (A o) (A' o))
    (hK : ∀ o ∈ support oa, K.fs (A' o)) :
    fsAeadMixtureBoundG C codec oa qR qd M A = fsAeadMixtureBoundG C codec oa qR qd M' A' :=
  fsAeadMixtureBoundG_congrW (WF := WFits.trivial Pt ℓ) C codec (fun _ _ _ => trivial) oa qd M M' A A'
    (fun o ho => (hCg o ho).toW) (fun o ho => (hAg o ho).toW) hP (fun o ho => (hA o ho).toAdvEqW) hK

theorem fsAeadAuthMixtureCompBoundG_congr {α : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (oa : ProbComp α)
    (M M' : α → FsMaps Pt ℓ) (A A' : Bool → Bool → α → FsAdv Pt ℓ)
    (hCg : ∀ o ∈ support oa, FsCongr qR (M o)) (hAg : ∀ o ∈ support oa, FsAgree K qR (M o) (M' o))
    (hP : ∀ o ∈ support oa, FsPres K qR (M' o))
    (hA : ∀ stage la, ∀ o ∈ support oa, AdvEq (A stage la o) (A' stage la o))
    (hK : ∀ stage la, ∀ o ∈ support oa, K.fs (A' stage la o)) :
    fsAeadAuthMixtureCompBoundG C codec oa qR M A = fsAeadAuthMixtureCompBoundG C codec oa qR M' A' :=
  fsAeadAuthMixtureCompBoundG_congrW (WF := WFits.trivial Pt ℓ) C codec (fun _ _ _ => trivial) oa M M' A A'
    (fun o ho => (hCg o ho).toW) (fun o ho => (hAg o ho).toW) hP (fun s l o ho => (hA s l o ho).toAdvEqW) hK

theorem SessAgree.simChain {M M' : SessionMaps Pt ℓ} (hCg : SessCongr qep q M)
    (hAg : SessAgree K qep q M M') (hP : SessPres K qep q M') {X : SessAdv ℓ} (hX : K.sess X) :
    AdvEq (M.simFig8 X) (M'.simFig8 X) ∧ K.f8 (M'.simFig8 X) ∧
    AdvEq (M.fig8.challSim (M.simFig8 X)) (M'.fig8.challSim (M'.simFig8 X)) ∧
    K.f8 (M'.fig8.challSim (M'.simFig8 X)) ∧
    (∀ i < (qep + 1) + 1,
      AdvEq (M.fig8.privRedB i (M.simFig8 X)) (M'.fig8.privRedB i (M'.simFig8 X)) ∧
        K.f8 (M'.fig8.privRedB i (M'.simFig8 X))) :=
  let h := hAg.toW.simChain hCg.toW hP hX
  ⟨advEqW_true_iff.mp h.1, h.2.1, advEqW_true_iff.mp h.2.2.1, h.2.2.2.1,
   fun i hi => ⟨advEqW_true_iff.mp (h.2.2.2.2 i hi).1, (h.2.2.2.2 i hi).2⟩⟩

theorem SessAgree.dfChain {M M' : SessionMaps Pt ℓ} (hCg : SessCongr qep q M)
    (hAg : SessAgree K qep q M M') (hP : SessPres K qep q M') {X : SessAdv ℓ} (hX : K.sess X) :
    AdvEq (M.challSimDF (M.simDeliverForge X)) (M'.challSimDF (M'.simDeliverForge X)) ∧
    K.df (M'.challSimDF (M'.simDeliverForge X)) :=
  let h := hAg.toW.dfChain hCg.toW hP hX
  ⟨advEqW_true_iff.mp h.1, h.2⟩

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem fig8MixShortAuthV1G_congr {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (oa : ProbComp α) (M M' : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) (hCg : ∀ o ∈ support oa, SessCongr qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgree K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o)) (hK : ∀ o ∈ support oa, K.sess (A o)) :
    fig8MixShortAuthV1G Z Dh encPt qep q oa M A = fig8MixShortAuthV1G Z Dh encPt qep q oa M' A :=
  fig8MixShortAuthV1G_congrW (WF := WFits.trivial Pt ℓ) Z Dh encPt (fun _ _ _ => trivial) oa M M' A
    (fun o ho => (hCg o ho).toW) (fun o ho => (hAg o ho).toW) hP hK

theorem fig8MixShortPrivV1G_congr {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (oa : ProbComp α) (M M' : α → SessionMaps Pt ℓ)
    (A : α → SessAdv ℓ) (hCg : ∀ o ∈ support oa, SessCongr qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgree K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o)) (hK : ∀ o ∈ support oa, K.sess (A o)) :
    fig8MixShortPrivV1G Z Dh encPt qep q oa M A = fig8MixShortPrivV1G Z Dh encPt qep q oa M' A :=
  fig8MixShortPrivV1G_congrW (WF := WFits.trivial Pt ℓ) Z Dh encPt (fun _ _ _ => trivial) oa M M' A
    (fun o ho => (hCg o ho).toW) (fun o ho => (hAg o ho).toW) hP hK

theorem hiddenSaltMixtureBoundG_congr {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (δ : ℝ≥0∞) (oa : ProbComp α)
    (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongr qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgree K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o)) (hK : ∀ o ∈ support oa, K.sess (A o)) :
    hiddenSaltMixtureBoundG Z Dh encPt qep q δ oa M A =
      hiddenSaltMixtureBoundG Z Dh encPt qep q δ oa M' A :=
  hiddenSaltMixtureBoundG_congrW (WF := WFits.trivial Pt ℓ) Z Dh encPt (fun _ _ _ => trivial) δ oa M M' A
    (fun o ho => (hCg o ho).toW) (fun o ho => (hAg o ho).toW) hP hK

theorem uniformStartMixtureBoundG_congr {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (lam : Pt) (δ : ℝ≥0∞) (oa : ProbComp α)
    (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongr qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgree K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o))
    (hR : ∀ X, K.sess X → K.sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 X))
    (hK : ∀ o ∈ support oa, K.sess (A o)) :
    uniformStartMixtureBoundG Z Dh encPt lam qep q δ oa M A =
      uniformStartMixtureBoundG Z Dh encPt lam qep q δ oa M' A :=
  uniformStartMixtureBoundG_congrW (WF := WFits.trivial Pt ℓ) Z Dh encPt (fun _ _ _ => trivial) lam δ oa M M' A
    (fun o ho => (hCg o ho).toW) (fun o ho => (hAg o ho).toW) hP hR hK

/-- **Class-restricted distributional congruence of `sessionAdvantageBoundG` in the adversary maps.** -/
theorem sessionAdvantageBoundG_congr {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (δ : ℝ≥0∞) (oa : ProbComp α)
    (s : α → BitVec 256) (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongr qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgree K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o))
    (hR : ∀ X, K.sess X → K.sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 X))
    (hK : ∀ o ∈ support oa, K.sess (A o)) :
    sessionAdvantageBoundG C Dh encPt qep q δ oa s M A =
      sessionAdvantageBoundG C Dh encPt qep q δ oa s M' A :=
  sessionAdvantageBoundG_congrW (WF := WFits.trivial Pt ℓ) C Dh encPt (fun _ _ _ => trivial) δ oa s M M' A
    (fun o ho => (hCg o ho).toW) (fun o ho => (hAg o ho).toW) hP hR hK

end UnindexedCorollaries

end Computational.Proofs.WordRAM.Session.MapsCongr
