/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.ComposedNative
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKemCorrect
public import LibsignalBinary.Specifications.CryptoGames.SM.Game
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Rnd
import LibsignalBinary.Proofs.SpqrV1Sync.CoinBridge
import LibsignalBinary.Proofs.SpqrV1Sync.InSyncCalib
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidRecvCt
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidRecvEk
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidSendClosed
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ErasureDecAdd
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ErasureDecMsg
import Mathlib.Tactic.Ring
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Honest-Send-Coins SPQR V1 ML-KEM Failure Supermartingale (Single-Session)

**Checked by Lean.** Under `SMHonestSendCoins A` (every `transmit`/`chall` query passes `r = none`,
so the game draws fresh uniform 64-byte send coins `$ᵗ BitVec 512`), `Encaps1Total K`, and
`K.CorrectWith δ_spqr`, bounds the halt event of `gameRTrackHalted` by `q * δ_spqr` via a
1-step `ℝ≥0∞` supermartingale on the braid tracker's well-formedness (`TrackBOk`) and pending-seed
failure potential (`sessExtra`), and couples `SM.gameR` directly to `gameRTrackHalted` without
passing through the quadratic coin-log predicate `KemFailBad`.

Also exports the reusable per-session building blocks (`expVal`, `TrackBOk`, `pFail`, `sessExtra`,
`nextTrack`, `trackBOk_init`, `trackBOk_nextTrack`, `trackBOk_stepKemFailDeliver`,
`expVal_sessExtra_nextTrack_le`, `sessExtra_stepKemFailDeliver_le`, and the `boolDist`/`boolBias`
coupling helpers) for the multi-session additive supermartingale in `HonestCoinsMultiSessionBound`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound

open MeasureTheory (Measure IsProbabilityMeasure lintegral_congr lintegral_indicator)
open OracleComp OracleSpec
open scoped ENNReal
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey ShaCompress)
open CryptoGames.SM (Adversary ConfigR GameState MakesAtMostQueries RecvResult challImpl challR
  corrR deliverR gameR initState injectR oracleImplR runR samIfNec spec transmitImpl transmitR)
open CryptoVerification.E2E (Bytes Encaps1Total SMHonestSendCoins SampledSessionKey
  configRefuseEarlyBobCorr liftStateT paramsIdsWithSpqr sessionSchemeFixedSpk smChoosesCoins
  smSpecChoosesCoins)
open CryptoVerification.LibsignalSpqrV1 (Authenticator Epoch MlKem SHARED_SECRET_SIZE States
  bytesToVector? coinBytes coinBytes_length encaps1 expectEncodeBytes hkdfToVecUnchecked
  hkdfToVec_of_le sckaKeyInfoPrefix spqrAuthApi spqrPolyApi spqrV1SessionUniformCoins u64ToBeBytes)
open CryptoVerification.SpqrV1Sync.InSync (Seed decoderNew_eq freshDec)
open CryptoVerification.SpqrV1Sync.Braid (EncRand coinEquiv coinEquiv_apply ekSide encRandOf
  nextCoins nextCoins_init_coin nextCoins_seed_coin toLEBytes_injective toLEBytes_length)
open CryptoVerification.SpqrV1Sync.SendTotal (AuthOk BOk DecWF isEkSide st_bRecvCt st_bRecvEk
  st_bSendClosed st_decAdd st_decFresh st_decMsg st_encNew st_encNext)
open Computational.Proofs.GameHop.Rnd (evalDistEq_marginal_snd_of_bijective
  evalDistEq_uniformSample_equiv)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  KemFailTrackState challRTrackHalted deliverRTrackHalted gameRTrackHalted initKemFailTrack
  kemBraidParty oracleImplRTrackHalted stepKemFailDeliver stepKemFailSend
  transmitRTrackHalted)

/-! ## 0. Discrete `ℝ≥0∞` expectation helpers (`expVal`) and coupling utilities -/

/-- Discrete expectation of an `ℝ≥0∞`-valued function over a `ProbComp`. -/
@[expose] noncomputable def expVal {α : Type} (m : ProbComp α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  ∫⁻ x, f x ∂𝒟[m]

theorem prEvent_bind_pure {α β : Type} (m : ProbComp α) (f : α → β) (p : β → Prop) :
    Pr{let y ← (m >>= fun a => pure (f a))}[p y] = Pr{let a ← m}[p (f a)] := by
  rw [← Function.comp_def, ← map_eq_bind_pure_comp, prEvent_map]

theorem expVal_pure {α : Type} (a : α) (f : α → ℝ≥0∞) :
    expVal (pure a : ProbComp α) f = f a := by
  let : MeasurableSpace α := ⊤
  change ∫⁻ x, f x ∂𝒟[(pure a : ProbComp α)] = f a
  rw [evalDist_pure, MeasureTheory.lintegral_dirac' _ (Measurable.of_discrete)]

theorem expVal_bind {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (f : β → ℝ≥0∞) :
    expVal (m >>= k) f = expVal m (fun a => expVal (k a) f) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  change ∫⁻ b, f b ∂𝒟[m >>= k] = ∫⁻ a, (∫⁻ b, f b ∂𝒟[k a]) ∂𝒟[m]
  rw [evalDist_bind]
  · exact MeasureTheory.Measure.lintegral_bind
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  · exact Measurable.of_discrete

theorem expVal_const {α : Type} (m : ProbComp α) (c : ℝ≥0∞) :
    expVal m (fun _ => c) = c := by
  let : MeasurableSpace α := ⊤
  change ∫⁻ _, c ∂𝒟[m] = c
  rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

theorem expVal_add_const {α : Type} (m : ProbComp α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    expVal m (fun x => f x + c) = expVal m f + c := by
  let : MeasurableSpace α := ⊤
  change ∫⁻ x, (f x + c) ∂𝒟[m] = (∫⁻ x, f x ∂𝒟[m]) + c
  rw [MeasureTheory.lintegral_add_right _ (Measurable.of_discrete),
    MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

theorem expVal_const_add {α : Type} (m : ProbComp α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    expVal m (fun x => c + f x) = c + expVal m f := by
  let : MeasurableSpace α := ⊤
  change ∫⁻ x, (c + f x) ∂𝒟[m] = c + ∫⁻ x, f x ∂𝒟[m]
  rw [MeasureTheory.lintegral_add_left (Measurable.of_discrete),
    MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]

theorem expVal_congr {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞} (h : ∀ x, f x = g x) :
    expVal m f = expVal m g := by
  let : MeasurableSpace α := ⊤
  exact lintegral_congr h

theorem expVal_mono {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    expVal m f ≤ expVal m g := by
  let : MeasurableSpace α := ⊤
  exact MeasureTheory.lintegral_mono h

theorem expVal_mono_of_support {α : Type} (m : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support m, f x ≤ g x) :
    expVal m f ≤ expVal m g := by
  let : MeasurableSpace α := ⊤
  refine MeasureTheory.lintegral_mono_ae ?_
  rw [MeasureTheory.ae_iff]
  have hsub : {x : α | ¬ f x ≤ g x} ⊆ (support m)ᶜ := fun x hx hmem => hx (h x hmem)
  have hnull : (𝒟[m]) (support m)ᶜ = 0 := by
    change (𝒟[m]) {x | x ∉ support m} = 0
    rw [← prEvent_eq_evalDist_of_discrete]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ hx hnot => hnot hx
  exact MeasureTheory.measure_mono_null hsub hnull

theorem prEvent_bind_eq_expVal {α β : Type} (m : ProbComp α) (k : α → ProbComp β) (p : β → Prop) :
    Pr{let b ← (m >>= k)}[p b] = expVal m (fun a => Pr{let b ← k a}[p b]) := by
  let : MeasurableSpace α := ⊤
  exact prEvent_bind_eq_lintegral_of_discrete m k p

theorem prEvent_le_expVal {α : Type} (m : ProbComp α) (p : α → Prop) (f : α → ℝ≥0∞)
    (h : ∀ x, p x → 1 ≤ f x) :
    Pr{let x ← m}[p x] ≤ expVal m f := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete,
    ← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  refine MeasureTheory.lintegral_mono fun x => ?_
  by_cases hp : p x
  · simp only [Set.indicator_of_mem (show x ∈ {y | p y} from hp), Pi.one_apply]
    exact h x hp
  · simp only [Set.indicator_of_notMem (show x ∉ {y | p y} from hp)]
    exact bot_le

theorem boolDist_fst_le_prEvent_of_good_le {β : Type}
    (exp : ProbComp (Bool × β)) (exp₀ : ProbComp Bool) (badEv : Bool × β → Prop)
    (hgood : ∀ b : Bool, Pr{let z ← exp}[z.1 = b ∧ ¬ badEv z] ≤ Pr{let b' ← exp₀}[b' = b]) :
    (𝒟[Prod.fst <$> exp]).boolDist (𝒟[exp₀]) ≤ Pr{let z ← exp}[badEv z] := by
  let : MeasurableSpace (Bool × β) := ⊤
  refine Measure.boolDist_le_of_apply_le _ _ fun b => ?_
  have hsing : ({b} : Set Bool) = {x | x = b} := Set.ext fun _ => Set.mem_singleton_iff
  have hfst : (𝒟[Prod.fst <$> exp]) {b} = (𝒟[exp]) {z | z.1 = b} := by
    rw [hsing, ← prEvent_eq_evalDist_of_discrete, prEvent_map, prEvent_eq_evalDist_of_discrete]
  have hrhs : (𝒟[exp₀]) {b} = Pr{let b' ← exp₀}[b' = b] := by
    rw [hsing, ← prEvent_eq_evalDist_of_discrete]
  rw [hfst, hrhs]
  have hsub : {z : Bool × β | z.1 = b} ⊆ {z | z.1 = b ∧ ¬ badEv z} ∪ {z | badEv z} :=
    fun z hz => by by_cases hb : badEv z <;> [exact Or.inr hb; exact Or.inl ⟨hz, hb⟩]
  calc (𝒟[exp]) {z | z.1 = b}
      ≤ (𝒟[exp]) ({z | z.1 = b ∧ ¬ badEv z} ∪ {z | badEv z}) := MeasureTheory.measure_mono hsub
    _ ≤ (𝒟[exp]) {z | z.1 = b ∧ ¬ badEv z} + (𝒟[exp]) {z | badEv z} :=
        MeasureTheory.measure_union_le _ _
    _ = Pr{let z ← exp}[z.1 = b ∧ ¬ badEv z] + Pr{let z ← exp}[badEv z] := by
        rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    _ ≤ Pr{let b' ← exp₀}[b' = b] + Pr{let z ← exp}[badEv z] := by gcongr; exact hgood b

theorem boolBias_le_add_two_mul_of_boolDist_le (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ≥0∞) (h : μ.boolDist ν ≤ ε) :
    μ.boolBias ≤ ν.boolBias + 2 * ε := by
  have hbd : μ.boolDist ν = ENNReal.absDiff (μ {true}) (ν {true}) := Measure.boolDist.eq_1 μ ν
  calc μ.boolBias = 2 * ENNReal.absDiff (μ {true}) (1 / 2) :=
        Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure μ
    _ ≤ 2 * (ENNReal.absDiff (μ {true}) (ν {true}) + ENNReal.absDiff (ν {true}) (1 / 2)) := by
        gcongr; exact ENNReal.absDiff_triangle _ _ _
    _ = 2 * ENNReal.absDiff (ν {true}) (1 / 2) + 2 * μ.boolDist ν := by rw [← hbd]; ring
    _ = ν.boolBias + 2 * μ.boolDist ν := by
        rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure ν]
    _ ≤ ν.boolBias + 2 * ε := by gcongr

/-! ## 1. Uniformity of `coinEquiv` and `encRandOf` -/

private def splitCoinsLocal : BitVec 512 ≃ BitVec 256 × BitVec 256 where
  toFun r := (r.extractLsb' 256 256, r.extractLsb' 0 256)
  invFun p := p.1 ++ p.2
  left_inv r := BitVec.extractLsb'_append_extractLsb' (w := 256) (len := 256)
  right_inv p := by
    obtain ⟨a, b⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, show ¬ 256 + i < 256 by omega]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi]

private def encRandVec (x : BitVec 256) : EncRand :=
  ⟨CryptoVerification.LibsignalAesCbc.toLEBytes 32 x, toLEBytes_length 32 x⟩

private theorem encRandOf_eq_encRandVec_splitCoins (r : BitVec 512) :
    encRandOf r = encRandVec (splitCoinsLocal r).2 := by
  apply List.Vector.eq
  change (coinBytes r).take 32 =
    CryptoVerification.LibsignalAesCbc.toLEBytes 32 (r.extractLsb' 0 256)
  apply List.ext_getElem
  · simp [coinBytes, CryptoVerification.LibsignalAesCbc.toLEBytes]
  · intro j hj1 hj2
    have hj32 : j < 32 := by
      simpa [CryptoVerification.LibsignalAesCbc.toLEBytes] using hj2
    simp only [coinBytes, CryptoVerification.LibsignalAesCbc.toLEBytes, List.getElem_take,
      List.getElem_ofFn]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hlt : 8 * j + i < 256 := by omega
    simp [hi, hlt]

private theorem encRandVec_bijective : Function.Bijective encRandVec := by
  refine ⟨fun _ _ h => toLEBytes_injective 32 (congrArg List.Vector.toList h), fun v => ?_⟩
  let v64 : Seed := ⟨v.toList ++ List.replicate 32 0#8, by simp⟩
  let r : BitVec 512 := coinEquiv.symm v64
  refine ⟨(splitCoinsLocal r).2, ?_⟩
  rw [← encRandOf_eq_encRandVec_splitCoins r]
  apply List.Vector.eq
  change (coinBytes r).take 32 = v.toList
  have hr : coinBytes r = v64.toList := by
    rw [← coinEquiv_apply r]
    simp [r]
  rw [hr]
  simp [v64]

/-- `coinEquiv` pushes `$ᵗ BitVec 512` forward to `$ᵗ Seed`. -/
theorem evalDistEq_map_coinEquiv :
    coinEquiv <$> ($ᵗ BitVec 512 : ProbComp (BitVec 512)) =ᵈ ($ᵗ Seed : ProbComp Seed) :=
  evalDistEq_uniformSample_equiv coinEquiv

/-- `encRandOf` pushes `$ᵗ BitVec 512` forward to `$ᵗ EncRand`. -/
theorem evalDistEq_map_encRandOf :
    encRandOf <$> ($ᵗ BitVec 512 : ProbComp (BitVec 512)) =ᵈ ($ᵗ EncRand : ProbComp EncRand) := by
  let g : BitVec 512 → BitVec 256 × EncRand :=
    fun r => ((splitCoinsLocal r).1, encRandVec (splitCoinsLocal r).2)
  have hg : Function.Bijective g :=
    (Prod.map_bijective.mpr ⟨Function.bijective_id, encRandVec_bijective⟩).comp
      splitCoinsLocal.bijective
  have hfun : encRandOf = fun r => (g r).2 := funext encRandOf_eq_encRandVec_splitCoins
  rw [hfun]
  exact evalDistEq_marginal_snd_of_bijective hg

/-! ## 2. Braid tracker well-formedness (`TrackBOk`) and `.headerReceived` send totality -/

/-- Both party braid states in a `KemFailTrackState` satisfy `SendTotal.BOk`. -/
@[expose] def TrackBOk {F : ShaCompress} (tr : KemFailTrackState F) : Prop :=
  ∀ P : Party, BOk (tr.st P)

/-- Post-step `KemFailTrackState` after one halted send attempt by `Q` with coins `r`
(matches both `transmitRTrackHalted`/`challRTrackHalted` and `kemFailCoreTracker.onSend`). -/
@[expose] def nextTrack (F : ShaCompress) (K : MlKem) (tr : KemFailTrackState F) (Q : Party)
    (r : BitVec 512) : KemFailTrackState F :=
  let tr' := stepKemFailSend F K tr Q r
  if tr'.cand.isSome then { tr with cand := tr'.cand } else tr'

theorem trackBOk_init (F : ShaCompress) (k : BitVec 256) :
    TrackBOk (initKemFailTrack F k) := by
  have hAuth : AuthOk (Authenticator.new F (CryptoGames.HMAC.keyToBytes32 k) 1#64) := by
    unfold AuthOk Authenticator.new Authenticator.update
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked
    simp [CryptoVerification.LibsignalSpqrV1.length_hkdfExpand]
  have hDec : DecWF 48 (freshDec 96) := by
    obtain ⟨d, hd, hwf⟩ := st_decFresh 96 (by decide)
    rw [decoderNew_eq 96 (by decide)] at hd
    cases hd
    simpa using hwf
  intro P
  cases P
  · exact hAuth
  · exact ⟨hAuth, hDec⟩

theorem trackBOk_stepKemFailSend {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} (hB : TrackBOk tr) (Q : Party) (r : BitVec 512) :
    TrackBOk (stepKemFailSend F K tr Q r) := by
  intro P
  unfold stepKemFailSend
  cases hsend : (tr.st Q).send K (coinBytes r) with
  | error _ => exact hB P
  | ok val =>
    rcases val with ⟨⟨m, key, st'⟩, tape'⟩
    dsimp only
    by_cases hPQ : P = Q
    · subst hPQ
      simp only [Function.update_self]
      exact st_bSendClosed F K st_encNew st_encNext (tr.st P) st' (coinBytes r) tape' m key
        (hB P) hsend
    · simp only [Function.update_of_ne hPQ]
      exact hB P

theorem trackBOk_nextTrack {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} (hB : TrackBOk tr) (Q : Party) (r : BitVec 512) :
    TrackBOk (nextTrack F K tr Q r) := by
  unfold nextTrack
  dsimp only
  split_ifs
  · exact hB
  · exact trackBOk_stepKemFailSend hB Q r

theorem trackBOk_stepKemFailDeliver {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} (hB : TrackBOk tr) (Q : Party) (j : ℕ) :
    TrackBOk (stepKemFailDeliver F K tr Q j) := by
  intro P
  unfold stepKemFailDeliver
  cases hget : tr.sentB[j]? with
  | none => exact hB P
  | some p =>
    rcases p with ⟨m, _⟩
    dsimp only
    cases hrecv : (tr.st Q).recv K m with
    | error _ => exact hB P
    | ok out =>
      dsimp only
      rcases out with ⟨key, st'⟩
      have hst' : BOk st' := by
        cases hek : isEkSide (tr.st Q)
        · exact st_bRecvCt F K st_decFresh st_decAdd st_decMsg st_encNew
            (tr.st Q) st' m key hek (hB Q) hrecv
        · exact st_bRecvEk F K st_decFresh st_decAdd st_decMsg st_encNew
            (tr.st Q) st' m key hek (hB Q) hrecv
      have hupd : BOk (Function.update tr.st Q st' P) := by
        by_cases hPQ : P = Q
        · subst hPQ; simp only [Function.update_self]; exact hst'
        · simp only [Function.update_of_ne hPQ]; exact hB P
      dsimp only
      split_ifs
      · cases tr.c <;> exact hupd
      · exact hupd

/-- On a `BOk` `.headerReceived` state and a 64-byte tape under `Encaps1Total K`, `States.send`
always succeeds. -/
theorem headerReceived_send_ok {F : ShaCompress} {K : MlKem}
    (hK : Encaps1Total K)
    (hr : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (hbok : BOk (States.headerReceived hr)) (tape : List (BitVec 8)) (htape : 64 ≤ tape.length) :
    ∃ (v : CryptoVerification.LibsignalSpqrV1.V1Send spqrPolyApi (spqrAuthApi F))
      (tape' : List (BitVec 8)),
      (States.headerReceived hr).send K tape = Except.ok (v, tape') := by
  have htake32 : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE := by
    simp [SHARED_SECRET_SIZE]; omega
  let rand : List.Vector (BitVec 8) SHARED_SECRET_SIZE :=
    ⟨tape.take SHARED_SECRET_SIZE, htake32⟩
  have hbv32 : bytesToVector? SHARED_SECRET_SIZE (tape.take SHARED_SECRET_SIZE) = some rand := by
    simp [bytesToVector?, htake32, rand]
  have hhdr64 : hr.uc.hdr.length = 64 := hbok.2.1
  have hisSome : (K.encaps1 hr.uc.hdr rand).isSome := hK hr.uc.hdr rand hhdr64
  obtain ⟨⟨ct1V, esV, ssV⟩, henc1⟩ := Option.isSome_iff_exists.mp hisSome
  have hencaps : encaps1 K hr.uc.hdr tape =
      Except.ok ((ct1V.toList, esV.toList, ssV.toList), tape.drop SHARED_SECRET_SIZE) := by
    simp [encaps1, hbv32, henc1]
  have hhkdf : (spqrAuthApi F).hkdf_to_vec (List.replicate 32 0#8) ssV.toList
      (sckaKeyInfoPrefix ++ u64ToBeBytes hr.uc.epoch) 32 =
      Except.ok (hkdfToVecUnchecked F (List.replicate 32 0#8) ssV.toList
        (sckaKeyInfoPrefix ++ u64ToBeBytes hr.uc.epoch) 32) :=
    hkdfToVec_of_le F (List.replicate 32 0#8) ssV.toList
      (sckaKeyInfoPrefix ++ u64ToBeBytes hr.uc.epoch) (okmLen := 32) (by decide)
  have hct1_len : ct1V.toList.length = 960 := ct1V.2
  obtain ⟨e0, henc0, hwf0⟩ := st_encNew ct1V.toList (by rw [hct1_len]) (by rw [hct1_len]; decide)
  have henc : expectEncodeBytes spqrPolyApi "v1/chunked/send_ct.rs:131" ct1V.toList =
      Except.ok e0 := by
    simp [expectEncodeBytes, spqrPolyApi, henc0, Except.mapError, Bind.bind, Except.bind,
      liftM, monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic]
  obtain ⟨e1, c1, hnc0, _⟩ := st_encNext ct1V.toList.length e0 hwf0 (by rw [hct1_len]; decide)
  have hnc : spqrPolyApi.next_chunk e0 = Except.ok (e1, c1) := by
    simp [spqrPolyApi, hnc0, Except.mapError]
  dsimp only [States.send,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1]
  rw [hencaps]
  dsimp only [Bind.bind, Except.bind]
  rw [hhkdf]
  dsimp only [Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift,
    CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, spqrAuthApi]
  rw [henc]
  dsimp only [Bind.bind, Except.bind]
  rw [hnc]
  exact ⟨_, _, rfl⟩

/-! ## 3. Single-session supermartingale potential (`pFail`, `sessExtra`, `sessPot`) -/

/-- Conditional SPQR V1 ML-KEM failure probability for a fixed 64-byte keygen seed `s` over
uniform 32-byte encapsulation randomness `m`. -/
@[expose] noncomputable def pFail (K : MlKem) (s : Seed) : ℝ≥0∞ :=
  𝒟[do let m ← ($ᵗ EncRand : ProbComp EncRand); pure (K.honestExchangeFails s m)] {true}

/-- Pending failure potential of a `KemFailTrackState`: `1` once `cand` has latched, `pFail K s`
while an epoch holds a fresh unconsumed keygen seed `.seed s`, and `0` otherwise. -/
@[expose] noncomputable def sessExtra {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackState F) : ℝ≥0∞ :=
  match tr.cand with
  | some _ => 1
  | none =>
    match tr.c with
    | .seed s => pFail K s
    | _ => 0

/-- Remaining-budget single-session potential `sessExtra K tr + rem * δ`. -/
@[expose] noncomputable def sessPot {F : ShaCompress} (K : MlKem) (δ : ℝ≥0∞)
    (tr : KemFailTrackState F) (rem : ℕ) : ℝ≥0∞ :=
  sessExtra K tr + (rem : ℝ≥0∞) * δ

theorem sessExtra_init (F : ShaCompress) (K : MlKem) (k : BitVec 256) :
    sessExtra K (initKemFailTrack F k) = 0 := rfl

theorem sessExtra_of_cand_isSome {F : ShaCompress} (K : MlKem) {tr : KemFailTrackState F}
    (h : tr.cand.isSome = true) : sessExtra K tr = 1 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  simp [sessExtra, hp]

theorem pFail_eq_prEvent (K : MlKem) (s : Seed) :
    pFail K s = Pr{let m ← ($ᵗ EncRand : ProbComp EncRand)}[K.honestExchangeFails s m = true] := by
  unfold pFail
  rw [← prEvent_eq_evalDist_singleton, prEvent_bind_pure]

theorem expVal_pFail_coinEquiv_le {K : MlKem} {δ : ℝ≥0∞} (hSpqr : K.CorrectWith δ) :
    expVal ($ᵗ BitVec 512 : ProbComp (BitVec 512)) (fun coins => pFail K (coinEquiv coins)) ≤ δ := by
  let : MeasurableSpace (BitVec 512) := ⊤
  let : MeasurableSpace Seed := ⊤
  change ∫⁻ coins, pFail K (coinEquiv coins) ∂𝒟[($ᵗ BitVec 512 : ProbComp (BitVec 512))] ≤ δ
  have hmap :
      ∫⁻ coins, pFail K (coinEquiv coins) ∂𝒟[($ᵗ BitVec 512 : ProbComp (BitVec 512))] =
        ∫⁻ s, pFail K s ∂𝒟[($ᵗ Seed : ProbComp Seed)] := by
    have hD : 𝒟[coinEquiv <$> ($ᵗ BitVec 512 : ProbComp (BitVec 512))] =
        𝒟[($ᵗ Seed : ProbComp Seed)] := evalDistEq_map_coinEquiv.evalDist_eq
    rw [← hD, evalDist_map]
    · exact (MeasureTheory.lintegral_map (Measurable.of_discrete) (Measurable.of_discrete)).symm
    · exact Measurable.of_discrete
  rw [hmap]
  have hEq :
      (∫⁻ s, pFail K s ∂𝒟[($ᵗ Seed : ProbComp Seed)]) =
        𝒟[do
            let seed ← ($ᵗ Seed : ProbComp Seed)
            let m ← ($ᵗ EncRand : ProbComp EncRand)
            pure (K.honestExchangeFails seed m)] {true} := by
    rw [← prEvent_eq_evalDist_singleton, prEvent_bind_eq_lintegral_of_discrete]
    refine lintegral_congr fun s => ?_
    rw [pFail_eq_prEvent, prEvent_bind_pure]
  rw [hEq]
  exact hSpqr

theorem expVal_indicator_encRandOf_eq_pFail (K : MlKem) (s : Seed) :
    expVal ($ᵗ BitVec 512 : ProbComp (BitVec 512))
        (fun coins => if K.honestExchangeFails s (encRandOf coins) = true then 1 else 0) =
      pFail K s := by
  let : MeasurableSpace (BitVec 512) := ⊤
  let : MeasurableSpace EncRand := ⊤
  change ∫⁻ coins, (if K.honestExchangeFails s (encRandOf coins) = true then (1 : ℝ≥0∞) else 0)
      ∂𝒟[($ᵗ BitVec 512 : ProbComp (BitVec 512))] = pFail K s
  have h1 :
      (∫⁻ coins, (if K.honestExchangeFails s (encRandOf coins) = true then (1 : ℝ≥0∞) else 0)
          ∂𝒟[($ᵗ BitVec 512 : ProbComp (BitVec 512))]) =
        Pr{let coins ← ($ᵗ BitVec 512 : ProbComp (BitVec 512))}[
          K.honestExchangeFails s (encRandOf coins) = true] := by
    have hind : (fun coins : BitVec 512 =>
        if K.honestExchangeFails s (encRandOf coins) = true then (1 : ℝ≥0∞) else 0) =
        {coins : BitVec 512 | K.honestExchangeFails s (encRandOf coins) = true}.indicator
          (1 : BitVec 512 → ℝ≥0∞) := by
      funext coins; by_cases h : K.honestExchangeFails s (encRandOf coins) = true <;> simp [h]
    rw [hind, MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete,
      ← prEvent_eq_evalDist_of_discrete]
  rw [h1, pFail_eq_prEvent]
  have h2 := evalDistEq_map_encRandOf.prEvent_eq (fun m => K.honestExchangeFails s m = true)
  simpa only [prEvent_map] using h2

/-- Key 1-step expectation bound: one uniformly-coined SPQR V1 send attempt increases `sessExtra`
by at most `δ` in expectation. -/
theorem expVal_sessExtra_nextTrack_le {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (tr : KemFailTrackState F) (hB : TrackBOk tr) (Q : Party) :
    expVal ($ᵗ BitVec 512 : ProbComp (BitVec 512)) (fun coins => sessExtra K (nextTrack F K tr Q coins)) ≤
      sessExtra K tr + δ := by
  cases hcand : tr.cand with
  | some p =>
    have hpt : ∀ coins, sessExtra K (nextTrack F K tr Q coins) = 1 := fun coins => by
      have hc : (stepKemFailSend F K tr Q coins).cand = some p := by
        unfold stepKemFailSend
        cases (tr.st Q).send K (coinBytes coins) <;> simp [hcand]
      simp [nextTrack, hc, sessExtra]
    rw [expVal_congr _ hpt, expVal_const]
    simp [sessExtra, hcand]
  | none =>
    cases hc : tr.c with
    | init =>
      have hle : ∀ coins, sessExtra K (nextTrack F K tr Q coins) ≤ pFail K (coinEquiv coins) := by
        intro coins
        have hcand' : (stepKemFailSend F K tr Q coins).cand = none := by
          unfold stepKemFailSend
          cases (tr.st Q).send K (coinBytes coins) <;> simp [hcand, hc]
        have hnt : nextTrack F K tr Q coins = stepKemFailSend F K tr Q coins := by
          simp [nextTrack, hcand']
        rw [hnt]
        unfold sessExtra
        rw [hcand']
        unfold stepKemFailSend
        cases (tr.st Q).send K (coinBytes coins) with
        | error _ => simp [hc]
        | ok val =>
          simp only [hc]
          cases hstQ : tr.st Q with
          | keysUnsampled ku =>
            rw [nextCoins_init_coin F coins (.keysUnsampled ku) ⟨ku, rfl⟩]
          | _ => simp [nextCoins]
      calc expVal ($ᵗ BitVec 512) (fun coins => sessExtra K (nextTrack F K tr Q coins))
          ≤ expVal ($ᵗ BitVec 512) (fun coins => pFail K (coinEquiv coins)) := expVal_mono _ hle
        _ ≤ δ := expVal_pFail_coinEquiv_le hSpqr
        _ = sessExtra K tr + δ := by simp [sessExtra, hcand, hc]
    | both s r =>
      have hpt : ∀ coins, sessExtra K (nextTrack F K tr Q coins) = 0 := fun coins => by
        have hcand' : (stepKemFailSend F K tr Q coins).cand = none := by
          unfold stepKemFailSend
          cases (tr.st Q).send K (coinBytes coins) <;> simp [hcand, hc]
        have hnt : nextTrack F K tr Q coins = stepKemFailSend F K tr Q coins := by
          simp [nextTrack, hcand']
        rw [hnt]
        unfold sessExtra
        rw [hcand']
        unfold stepKemFailSend
        cases (tr.st Q).send K (coinBytes coins) <;> simp [hc, nextCoins]
      rw [expVal_congr _ hpt, expVal_const]
      exact bot_le
    | seed s =>
      by_cases hdraw : (ekSide tr.e != kemBraidParty Q) = true ∧ ∃ hr, tr.st Q = .headerReceived hr
      · rcases hdraw with ⟨hek, hr, hstQ⟩
        have hbok_hr : BOk (States.headerReceived hr) := by rw [← hstQ]; exact hB Q
        have hpt : ∀ coins, sessExtra K (nextTrack F K tr Q coins) =
            if K.honestExchangeFails s (encRandOf coins) = true then 1 else 0 := by
          intro coins
          obtain ⟨out, tape', hsend⟩ :=
            headerReceived_send_ok hK hr hbok_hr (coinBytes coins) (by rw [coinBytes_length])
          rw [← hstQ] at hsend
          by_cases hf : K.honestExchangeFails s (encRandOf coins) = true
          · have hcand' : (stepKemFailSend F K tr Q coins).cand = some (s, encRandOf coins) := by
              unfold stepKemFailSend
              rw [hsend]; simp [hcand, hek, hc, hstQ, hf]
            simp [nextTrack, hcand', sessExtra, hf]
          · have hcand' : (stepKemFailSend F K tr Q coins).cand = none := by
              unfold stepKemFailSend
              rw [hsend]; simp [hcand, hek, hc, hstQ, hf]
            have hnt : nextTrack F K tr Q coins = stepKemFailSend F K tr Q coins := by
              simp [nextTrack, hcand']
            rw [hnt]
            unfold sessExtra
            rw [hcand']
            unfold stepKemFailSend
            rw [hsend]
            simp [hc, hstQ, hf,
              nextCoins_seed_coin F s coins (.headerReceived hr) ⟨hr, rfl⟩]
        rw [expVal_congr _ hpt, expVal_indicator_encRandOf_eq_pFail K s]
        simp [sessExtra, hcand, hc]
      · have hle : ∀ coins, sessExtra K (nextTrack F K tr Q coins) ≤ pFail K s := by
          intro coins
          have hcand' : (stepKemFailSend F K tr Q coins).cand = none := by
            unfold stepKemFailSend
            cases (tr.st Q).send K (coinBytes coins) <;>
              · simp only [hcand, hc]
                by_cases hek : (ekSide tr.e != kemBraidParty Q) = true
                · simp only [hek, ↓reduceIte]
                  cases hstQ : tr.st Q with
                  | headerReceived hr => exact absurd ⟨hek, hr, hstQ⟩ hdraw
                  | _ => rfl
                · simp [hek]
          have hnt : nextTrack F K tr Q coins = stepKemFailSend F K tr Q coins := by
            simp [nextTrack, hcand']
          rw [hnt]
          unfold sessExtra
          rw [hcand']
          unfold stepKemFailSend
          cases (tr.st Q).send K (coinBytes coins) with
          | error _ => simp [hc]
          | ok val =>
            simp only [hc]
            cases hstQ : tr.st Q with
            | headerReceived hr =>
              rw [nextCoins_seed_coin F s coins (.headerReceived hr) ⟨hr, rfl⟩]
              exact bot_le
            | _ => simp [nextCoins]
        calc expVal ($ᵗ BitVec 512) (fun coins => sessExtra K (nextTrack F K tr Q coins))
            ≤ expVal ($ᵗ BitVec 512) (fun _ => pFail K s) := expVal_mono _ hle
          _ = pFail K s := expVal_const _ _
          _ ≤ sessExtra K tr + δ := by simp [sessExtra, hcand, hc]

/-- `stepKemFailDeliver` never increases `sessExtra` (it preserves `cand` and only ever resets
`.both → .init`, both of which have `sessExtra = 0`). -/
theorem sessExtra_stepKemFailDeliver_le {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (j : ℕ) :
    sessExtra K (stepKemFailDeliver F K tr Q j) ≤ sessExtra K tr := by
  unfold stepKemFailDeliver
  cases hget : tr.sentB[j]? with
  | none => exact le_rfl
  | some p =>
    rcases p with ⟨m, _⟩
    dsimp only
    cases hrecv : (tr.st Q).recv K m with
    | error _ => exact le_rfl
    | ok out =>
      dsimp only
      split_ifs
      · cases hc : tr.c with
        | init => simp [sessExtra, hc]
        | seed s => simp [sessExtra, hc]
        | both s r => cases hcand : tr.cand <;> simp [sessExtra, hc, hcand]
      · cases hcand : tr.cand <;> cases hc : tr.c <;> simp [sessExtra, hcand, hc]

/-! ## 4. Single-session supermartingale bound on `gameRTrackHalted` -/

private theorem sessPot_le_succ {F : ShaCompress} (K : MlKem) (δ : ℝ≥0∞)
    (tr : KemFailTrackState F) (rem : ℕ) :
    sessPot K δ tr rem ≤ sessPot K δ tr (rem + 1) := by
  unfold sessPot; push_cast; ring_nf; exact le_add_right le_rfl

set_option linter.constructorNameAsVariable false in
private theorem step_transmitRTrackHalted_supermartingale
    {Key St Msg RCoins C : Type}
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (m : Msg)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party))
    (hB : TrackBOk tr) (rem : ℕ) :
    (∀ z ∈ support (((transmitRTrackHalted F K sm Δ qep cfg (P, m, none)).run gs).run (tr, hw)),
        TrackBOk z.2.1) ∧
    expVal (((transmitRTrackHalted F K sm Δ qep cfg (P, m, none)).run gs).run (tr, hw))
        (fun z => sessPot K δ z.2.1 rem) ≤
      sessPot K δ tr (rem + 1) := by
  unfold transmitRTrackHalted
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs P <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  · refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
    rw [expVal_pure]; exact sessPot_le_succ K δ tr rem
  · cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    · have hlift : ∀ (c : ProbComp (BitVec 512 × Bool)) (s : KemFailSessionTrack F C),
          (liftM c : StateT (KemFailSessionTrack F C) ProbComp (BitVec 512 × Bool)).run s =
            (c >>= fun x => pure (x, s)) := fun _ _ => rfl
      simp only [samIfNec, StateT.run_bind, StateT.run_lift, hlift, bind_assoc, pure_bind]
      cases gs.epMgmt Δ qep P false with
      | none =>
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
          rcases hz with ⟨_, _, hz⟩
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hB
        · rw [expVal_bind]
          simp_rw [StateT.run_pure, expVal_pure]
          rw [expVal_const]
          exact sessPot_le_succ K δ tr rem
      | some s₁ =>
        have hEq : ∀ coins,
            ((do
              let (tr0, honestWires) ← StateT.lift get
              let tr' := stepKemFailSend F K tr0 P coins
              if tr'.cand.isSome then
                StateT.lift (set ({ tr0 with cand := tr'.cand }, honestWires))
                return none
              else
                let out := sm.send (s₁.st P) m coins
                set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)
                StateT.lift (set (tr', (out.2, P) :: honestWires))
                return some out.2 :
              StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C)).run gs).run (tr, hw) =
            (if (stepKemFailSend F K tr P coins).cand.isSome = true then
              pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
            else
              pure ((some (sm.send (s₁.st P) m coins).2,
                s₁.record Δ P (sm.send (s₁.st P) m coins).1
                  ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (sm.send (s₁.st P) m coins).2⟩ false),
                (stepKemFailSend F K tr P coins,
                  ((sm.send (s₁.st P) m coins).2, P) :: hw))) := fun coins => by
          cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
            simp [hc, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set]
        simp_rw [hEq]
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
          rcases hz with ⟨coins, _, hz⟩
          cases hcand : (stepKemFailSend F K tr P coins).cand.isSome with
          | true =>
            simp only [hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hB
          | false =>
            simp only [hcand, Bool.false_eq_true, ↓reduceIte, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz; exact trackBOk_stepKemFailSend hB P coins
        · rw [expVal_bind]
          have hpt : ∀ coins,
              expVal
                (if (stepKemFailSend F K tr P coins).cand.isSome = true then
                  pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
                else
                  pure ((some (sm.send (s₁.st P) m coins).2,
                    s₁.record Δ P (sm.send (s₁.st P) m coins).1
                      ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (sm.send (s₁.st P) m coins).2⟩ false),
                    (stepKemFailSend F K tr P coins,
                      ((sm.send (s₁.st P) m coins).2, P) :: hw)))
                (fun z => sessPot K δ z.2.1 rem) =
              sessExtra K (nextTrack F K tr P coins) + (rem : ℝ≥0∞) * δ := fun coins => by
            cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
              simp [hc, expVal_pure, sessPot, nextTrack]
          rw [expVal_congr _ hpt, expVal_add_const]
          have h1 := expVal_sessExtra_nextTrack_le (δ := δ) hK hSpqr tr hB P
          calc expVal ($ᵗ BitVec 512) (fun coins => sessExtra K (nextTrack F K tr P coins)) + (rem : ℝ≥0∞) * δ
              ≤ (sessExtra K tr + δ) + (rem : ℝ≥0∞) * δ := add_le_add h1 le_rfl
            _ = sessPot K δ tr (rem + 1) := by unfold sessPot; push_cast; ring
    · refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
      rw [expVal_pure]; exact sessPot_le_succ K δ tr rem

set_option linter.constructorNameAsVariable false in
private theorem step_challRTrackHalted_supermartingale
    {Key St Msg RCoins C : Type}
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (m₀ m₁ : Msg)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party))
    (hB : TrackBOk tr) (rem : ℕ) :
    (∀ z ∈ support (((challRTrackHalted F K sm Δ qep cfg (P, m₀, m₁, none)).run gs).run (tr, hw)),
        TrackBOk z.2.1) ∧
    expVal (((challRTrackHalted F K sm Δ qep cfg (P, m₀, m₁, none)).run gs).run (tr, hw))
        (fun z => sessPot K δ z.2.1 rem) ≤
      sessPot K δ tr (rem + 1) := by
  unfold challRTrackHalted
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs P <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  · refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
    rw [expVal_pure]; exact sessPot_le_succ K δ tr rem
  · cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    · have hlift : ∀ (c : ProbComp (BitVec 512 × Bool)) (s : KemFailSessionTrack F C),
          (liftM c : StateT (KemFailSessionTrack F C) ProbComp (BitVec 512 × Bool)).run s =
            (c >>= fun x => pure (x, s)) := fun _ _ => rfl
      simp only [samIfNec, StateT.run_bind, StateT.run_lift, hlift, bind_assoc, pure_bind]
      cases gs.epMgmt Δ qep P false with
      | none =>
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
          rcases hz with ⟨_, _, hz⟩
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hB
        · rw [expVal_bind]
          simp_rw [StateT.run_pure, expVal_pure]
          rw [expVal_const]
          exact sessPot_le_succ K δ tr rem
      | some s₁ =>
        dsimp only
        cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · have hEq : ∀ coins,
              ((do
                let (tr0, honestWires) ← StateT.lift get
                let tr' := stepKemFailSend F K tr0 P coins
                if tr'.cand.isSome then
                  StateT.lift (set ({ tr0 with cand := tr'.cand }, honestWires))
                  return none
                else
                  let m := (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀)
                  let out := sm.send (s₁.st P) m coins
                  set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
                  StateT.lift (set (tr', (out.2, P) :: honestWires))
                  return some out.2 :
                StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C)).run gs).run (tr, hw) =
              (if (stepKemFailSend F K tr P coins).cand.isSome = true then
                pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
              else
                let m := (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀)
                let out := sm.send (s₁.st P) m coins
                pure ((some out.2,
                  s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true),
                  (stepKemFailSend F K tr P coins, (out.2, P) :: hw))) := fun coins => by
            cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
              simp [hc, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set]
          simp_rw [hEq]
          refine ⟨fun z hz => ?_, ?_⟩
          · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
            rcases hz with ⟨coins, _, hz⟩
            cases hcand : (stepKemFailSend F K tr P coins).cand.isSome with
            | true =>
              simp only [hcand, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact hB
            | false =>
              simp only [hcand, Bool.false_eq_true, ↓reduceIte, support_pure,
                Set.mem_singleton_iff] at hz
              subst hz; exact trackBOk_stepKemFailSend hB P coins
          · rw [expVal_bind]
            have hpt : ∀ coins,
                expVal
                  (if (stepKemFailSend F K tr P coins).cand.isSome = true then
                    pure ((none, gs), ({ tr with cand := (stepKemFailSend F K tr P coins).cand }, hw))
                  else
                    let m := (cfg.base.challMsg (s₁.epoch P)).getD (if gs.b then m₁ else m₀)
                    let out := sm.send (s₁.st P) m coins
                    pure ((some out.2,
                      s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true),
                      (stepKemFailSend F K tr P coins, (out.2, P) :: hw)))
                  (fun z => sessPot K δ z.2.1 rem) =
                sessExtra K (nextTrack F K tr P coins) + (rem : ℝ≥0∞) * δ := fun coins => by
              cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
                simp [hc, expVal_pure, sessPot, nextTrack]
            rw [expVal_congr _ hpt, expVal_add_const]
            have h1 := expVal_sessExtra_nextTrack_le (δ := δ) hK hSpqr tr hB P
            calc expVal ($ᵗ BitVec 512) (fun coins => sessExtra K (nextTrack F K tr P coins)) + (rem : ℝ≥0∞) * δ
                ≤ (sessExtra K tr + δ) + (rem : ℝ≥0∞) * δ := add_le_add h1 le_rfl
              _ = sessPot K δ tr (rem + 1) := by unfold sessPot; push_cast; ring
        · refine ⟨fun z hz => ?_, ?_⟩
          · simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
            rcases hz with ⟨_, _, hz⟩
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hB
          · rw [expVal_bind]
            simp_rw [StateT.run_pure, expVal_pure]
            rw [expVal_const]
            exact sessPot_le_succ K δ tr rem
    · refine ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hB, ?_⟩
      rw [expVal_pure]; exact sessPot_le_succ K δ tr rem

private theorem step_deliverRTrackHalted_supermartingale
    {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (cfg : ConfigR St Msg C) (Q : Party) (w : C)
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party))
    (hB : TrackBOk tr) (rem : ℕ) :
    (∀ z ∈ support (((deliverRTrackHalted F K sm cfg (Q, w)).run gs).run (tr, hw)),
        TrackBOk z.2.1) ∧
    expVal (((deliverRTrackHalted F K sm cfg (Q, w)).run gs).run (tr, hw))
        (fun z => sessPot K δ z.2.1 rem) ≤
      sessPot K δ tr (rem + 1) := by
  have hliftS : ∀ (x : StateT (GameState St Msg C) ProbComp (Option (RecvResult Msg)))
      (s : GameState St Msg C) (t : KemFailSessionTrack F C),
      ((liftStateT (n := StateT (KemFailSessionTrack F C) ProbComp) x).run s).run t =
        (x.run s >>= fun a => pure (a, t)) := fun _ _ _ => rfl
  have hmod : ∀ (f : KemFailSessionTrack F C → KemFailSessionTrack F C) (t : KemFailSessionTrack F C),
      (modify f : StateT (KemFailSessionTrack F C) ProbComp PUnit).run t = pure ((), f t) :=
    fun _ _ => rfl
  let nextSt (res : Option (RecvResult Msg)) : KemFailSessionTrack F C :=
    match res, hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
    | some (.accepted _ _ _), some j => (stepKemFailDeliver F K tr Q j, hw)
    | _, _ => (tr, hw)
  have hRun :
      (((deliverRTrackHalted F K sm cfg (Q, w)).run gs).run (tr, hw)) =
      ((deliverR sm cfg (Q, w)).run gs >>= fun a => pure (a, nextSt a.1)) := by
    unfold deliverRTrackHalted
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, hliftS, pure_bind, bind_assoc]
    congr 1; funext ⟨res, gs'⟩
    dsimp only [nextSt]
    cases res with
    | none => simp
    | some rr =>
      cases rr with
      | rejected => simp
      | accepted _ _ _ =>
        cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
        | none => simp
        | some j => simp [StateT.run_lift, hmod]
  have hPair : ∀ (res : Option (RecvResult Msg)),
      TrackBOk (nextSt res).1 ∧ sessPot K δ (nextSt res).1 rem ≤ sessPot K δ tr (rem + 1) := fun res => by
    dsimp only [nextSt]
    cases res with
    | none => exact ⟨hB, sessPot_le_succ K δ tr rem⟩
    | some rr =>
      cases rr with
      | rejected => exact ⟨hB, sessPot_le_succ K δ tr rem⟩
      | accepted _ _ _ =>
        cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
        | none => exact ⟨hB, sessPot_le_succ K δ tr rem⟩
        | some j =>
          refine ⟨trackBOk_stepKemFailDeliver hB Q j, ?_⟩
          have h1 := sessExtra_stepKemFailDeliver_le K tr Q j
          exact (add_le_add h1 le_rfl).trans (sessPot_le_succ K δ tr rem)
  rw [hRun]
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨res, gs'⟩, _, rfl⟩
    exact (hPair res).1
  · rw [expVal_bind]
    simp_rw [expVal_pure]
    calc expVal ((deliverR sm cfg (Q, w)).run gs) _
        ≤ expVal ((deliverR sm cfg (Q, w)).run gs) (fun _ => sessPot K δ tr (rem + 1)) :=
          expVal_mono _ fun ⟨res, _⟩ => (hPair res).2
      _ = sessPot K δ tr (rem + 1) := expVal_const _ _

private theorem step_oracleImplRTrackHalted_supermartingale
    {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg (BitVec 512) C).Domain)
    (hq : smSpecChoosesCoins q = false)
    (gs : GameState St Msg C) (stTrack : KemFailSessionTrack F C) (hB : TrackBOk stTrack.1)
    (rem : ℕ) :
    (∀ z ∈ support (((oracleImplRTrackHalted F K sm Δ qep cfg q).run gs).run stTrack),
        TrackBOk z.2.1) ∧
    expVal (((oracleImplRTrackHalted F K sm Δ qep cfg q).run gs).run stTrack)
        (fun z => sessPot K δ z.2.1 rem) ≤
      sessPot K δ stTrack.1 (rem + 1) := by
  rcases stTrack with ⟨tr, hw⟩
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · have hr : r = none := by
      cases r with
      | none => rfl
      | some _ => simp [smSpecChoosesCoins] at hq
    subst hr
    exact step_transmitRTrackHalted_supermartingale hK hSpqr sm Δ qep cfg P m gs tr hw hB rem
  · have hr : r = none := by
      cases r with
      | none => rfl
      | some _ => simp [smSpecChoosesCoins] at hq
    subst hr
    exact step_challRTrackHalted_supermartingale hK hSpqr sm Δ qep cfg P m₀ m₁ gs tr hw hB rem
  · exact step_deliverRTrackHalted_supermartingale sm cfg Q w gs tr hw hB rem
  · have hrun : (((liftStateT (n := StateT (KemFailSessionTrack F C) ProbComp)
        (injectR sm Δ qep cfg (Q, w))).run gs).run (tr, hw)) =
        ((injectR sm Δ qep cfg (Q, w)).run gs >>= fun a => pure (a, (tr, hw))) := rfl
    change (∀ z ∈ support (((liftStateT (n := StateT (KemFailSessionTrack F C) ProbComp)
        (injectR sm Δ qep cfg (Q, w))).run gs).run (tr, hw)), TrackBOk z.2.1) ∧
      expVal (((liftStateT (n := StateT (KemFailSessionTrack F C) ProbComp)
        (injectR sm Δ qep cfg (Q, w))).run gs).run (tr, hw)) (fun z => sessPot K δ z.2.1 rem) ≤
        sessPot K δ tr (rem + 1)
    rw [hrun]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact hB
    · rw [expVal_bind]; simp_rw [expVal_pure]; rw [expVal_const]
      exact sessPot_le_succ K δ tr rem
  · have hrun : (((liftStateT (n := StateT (KemFailSessionTrack F C) ProbComp)
        (corrR cfg P)).run gs).run (tr, hw)) =
        ((corrR cfg P).run gs >>= fun a => pure (a, (tr, hw))) := rfl
    change (∀ z ∈ support (((liftStateT (n := StateT (KemFailSessionTrack F C) ProbComp)
        (corrR cfg P)).run gs).run (tr, hw)), TrackBOk z.2.1) ∧
      expVal (((liftStateT (n := StateT (KemFailSessionTrack F C) ProbComp)
        (corrR cfg P)).run gs).run (tr, hw)) (fun z => sessPot K δ z.2.1 rem) ≤
        sessPot K δ tr (rem + 1)
    rw [hrun]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact hB
    · rw [expVal_bind]; simp_rw [expVal_pure]; rw [expVal_const]
      exact sessPot_le_succ K δ tr rem

private theorem expVal_sessExtra_simulateQ_le
    {Key St Msg RCoins C α : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    {F : ShaCompress} {K : MlKem} {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (oa : OracleComp (unifSpec + spec St Msg (BitVec 512) C) α)
    {q : ℕ}
    (hMQ : oa.IsQueryBoundP (· matches .inr _) q)
    (hHC : oa.IsQueryBoundP (fun t => smChoosesCoins (St := St) t = true) 0)
    (gs : GameState St Msg C) (stTrack : KemFailSessionTrack F C) (hB : TrackBOk stTrack.1) :
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
      oracleImplRTrackHalted F K sm Δ qep cfg
    expVal (((simulateQ impl oa).run gs).run stTrack) (fun z => sessExtra K z.2.1) ≤
      sessPot K δ stTrack.1 q := by
  intro impl
  induction oa using OracleComp.inductionOn generalizing q gs stTrack with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, expVal_pure]
    unfold sessPot; exact le_add_right le_rfl
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hMQ hHC
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind]
    have ht_no : smChoosesCoins (St := St) t = false := by
      rcases hHC.1 with hnot | hpos
      · exact Bool.eq_false_iff.mpr hnot
      · exact absurd hpos (by omega)
    have hHC_cont : ∀ u, (cont u).IsQueryBoundP (fun x => smChoosesCoins (St := St) x = true) 0 := fun u => by
      simpa [ht_no] using hHC.2 u
    cases t with
    | inl u =>
      have hMQ_cont : ∀ v, (cont v).IsQueryBoundP (· matches .inr _) q := fun v => by
        simpa using hMQ.2 v
      have hrun_u :
          ((impl (.inl u)).run gs).run stTrack =
            ((query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>=
              fun v => pure ((v, gs), stTrack)) := rfl
      rw [hrun_u, bind_assoc]
      simp only [pure_bind]
      rw [expVal_bind]
      calc expVal (query (spec := unifSpec) u : ProbComp (Fin (u + 1))) _
          ≤ expVal (query (spec := unifSpec) u : ProbComp (Fin (u + 1)))
              (fun _ => sessPot K δ stTrack.1 q) :=
            expVal_mono _ fun v => ih v (hMQ_cont v) (hHC_cont v) gs stTrack hB
        _ = sessPot K δ stTrack.1 q := expVal_const _ _
    | inr sq =>
      have hq_pos : 0 < q := hMQ.1.resolve_left (by simp)
      obtain ⟨rem, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq_pos)
      have hMQ_cont : ∀ v, (cont v).IsQueryBoundP (· matches .inr _) rem := fun v => by
        simpa using hMQ.2 v
      have hsq_no : smSpecChoosesCoins (St := St) sq = false := ht_no
      have hStep := step_oracleImplRTrackHalted_supermartingale hK hSpqr sm Δ qep cfg sq hsq_no
        gs stTrack hB rem
      rw [expVal_bind]
      calc expVal (((oracleImplRTrackHalted F K sm Δ qep cfg sq).run gs).run stTrack) _
          ≤ expVal (((oracleImplRTrackHalted F K sm Δ qep cfg sq).run gs).run stTrack)
              (fun z => sessPot K δ z.2.1 rem) :=
            expVal_mono_of_support _ fun z hz =>
              ih z.1.1 (hMQ_cont z.1.1) (hHC_cont z.1.1) z.1.2 z.2 (hStep.1 z hz)
        _ ≤ sessPot K δ stTrack.1 (rem + 1) := hStep.2

/-- Under `MakesAtMostQueries A q`, `SMHonestSendCoins A`, `Encaps1Total K`, and `K.CorrectWith δ`,
the SPQR V1 ML-KEM halt event in `gameRTrackHalted` has probability at most `q * δ`. -/
theorem prEvent_gameRTrackHalted_cand_le {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg (BitVec 512) C) {q : ℕ}
    (hMQ : MakesAtMostQueries A q) (hHC : SMHonestSendCoins A) :
    Pr{let z ← gameRTrackHalted pqrOf F K sm Δ qep cfg A}[z.2.1.cand.isSome = true] ≤
      (q : ℝ≥0∞) * δ := by
  unfold gameRTrackHalted
  rw [prEvent_bind_eq_expVal]
  calc expVal ($ᵗ Bool : ProbComp Bool) _
      ≤ expVal ($ᵗ Bool : ProbComp Bool) (fun _ => (q : ℝ≥0∞) * δ) := by
        refine expVal_mono _ fun b => ?_
        rw [prEvent_bind_eq_expVal]
        calc expVal ($ᵗ Key : ProbComp Key) _
            ≤ expVal ($ᵗ Key : ProbComp Key) (fun _ => (q : ℝ≥0∞) * δ) := by
              refine expVal_mono _ fun k => ?_
              rw [prEvent_bind_pure]
              let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
                  (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
                oracleImplRTrackHalted F K sm Δ qep cfg
              have hmarkov :
                  Pr{let z ← ((simulateQ impl A).run (initState sm.sendPart k b)).run
                      (initKemFailTrack F (pqrOf k), [])}[z.2.1.cand.isSome = true] ≤
                    expVal (((simulateQ impl A).run (initState sm.sendPart k b)).run
                      (initKemFailTrack F (pqrOf k), [])) (fun z => sessExtra K z.2.1) :=
                prEvent_le_expVal _ _ _ fun z hc => by rw [sessExtra_of_cand_isSome K hc]
              refine hmarkov.trans ?_
              have hMQ' : A.IsQueryBoundP (· matches .inr _) q := by
                unfold MakesAtMostQueries at hMQ
                convert hMQ using 2
                rename_i x; cases x <;> rfl
              have hsup := expVal_sessExtra_simulateQ_le hK hSpqr sm Δ qep cfg A hMQ' hHC
                (initState sm.sendPart k b) (initKemFailTrack F (pqrOf k), [])
                (trackBOk_init F (pqrOf k))
              exact hsup.trans (le_of_eq (by simp [sessPot, sessExtra_init]))
          _ = (q : ℝ≥0∞) * δ := expVal_const _ _
    _ = (q : ℝ≥0∞) * δ := expVal_const _ _

/-! ## 5. Direct coupling `SM.gameR` ↔ `gameRTrackHalted` (no `KemFailBad`) -/

private def transmitRGhostTrack {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Option (BitVec 512)) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  fun ⟨P, m, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      let (tr, honestWires) ← StateT.lift get
      let tr' := stepKemFailSend F K tr P coins
      let out := sm.send (s₁.st P) m coins
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)
      StateT.lift (set (tr', (out.2, P) :: honestWires))
      return some out.2

private def challRGhostTrack {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg × Option (BitVec 512)) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then return none
      let (tr, honestWires) ← StateT.lift get
      let tr' := stepKemFailSend F K tr P coins
      let m := (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
      let out := sm.send (s₁.st P) m coins
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
      StateT.lift (set (tr', (out.2, P) :: honestWires))
      return some out.2

private def oracleImplRGhostTrack {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (spec St Msg (BitVec 512) C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  transmitRGhostTrack F K sm Δ qep cfg + challRGhostTrack F K sm Δ qep cfg +
    deliverRTrackHalted F K sm cfg +
    ((fun q => liftStateT (injectR sm Δ qep cfg q)) :
      QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
        (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp))) +
    ((fun P => liftStateT (corrR cfg P)) :
      QueryImpl (Party →ₒ Option St)
        (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)))

private def gameRGhostTrack {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) :
    ProbComp (Bool × KemFailSessionTrack F C) := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let k ← ($ᵗ Key : ProbComp Key)
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRGhostTrack F K sm Δ qep cfg
  let ((b', s), stTrack) ←
    ((simulateQ impl A).run (initState sm.sendPart k b)).run (initKemFailTrack F (pqrOf k), [])
  return (b == b' || s.win, stTrack)

private def DropSt {σ α : Type} (m₁ : StateT σ ProbComp α) (m₂ : ProbComp α) : Prop :=
  ∀ s : σ, Prod.fst <$> m₁.run s = m₂

private def DropSt1 {σ ρ α : Type}
    (m₁ : StateT ρ (StateT σ ProbComp) α) (m₂ : StateT ρ ProbComp α) : Prop :=
  ∀ r, DropSt (m₁.run r) (m₂.run r)

private theorem dropSt_pure {σ α : Type} (a : α) :
    DropSt (σ := σ) (pure a) (pure a) := fun _ => by simp

private theorem dropSt_liftM {σ α : Type} (c : ProbComp α) :
    DropSt (σ := σ) (liftM c) c := fun s => by
  change Prod.fst <$> (c >>= fun a => pure (a, s)) = c
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem dropSt_bind {σ α β : Type}
    {m₁ : StateT σ ProbComp α} {m₂ : ProbComp α}
    {k₁ : α → StateT σ ProbComp β} {k₂ : α → ProbComp β}
    (hm : DropSt m₁ m₂) (hk : ∀ a, DropSt (k₁ a) (k₂ a)) :
    DropSt (m₁ >>= k₁) (m₂ >>= k₂) := fun s => by
  calc Prod.fst <$> (m₁ >>= k₁).run s
      = m₁.run s >>= fun x => Prod.fst <$> (k₁ x.1).run x.2 := by
          simp [StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]
    _ = m₁.run s >>= fun x => k₂ x.1 := by congr 1; funext x; exact hk x.1 x.2
    _ = (Prod.fst <$> m₁.run s) >>= k₂ := by simp [map_eq_bind_pure_comp, bind_assoc]
    _ = m₂ >>= k₂ := by rw [hm s]

private theorem dropSt1_pure {σ ρ α : Type} (a : α) :
    DropSt1 (σ := σ) (ρ := ρ) (pure a) (pure a) := fun r => dropSt_pure (a, r)

private theorem dropSt1_lift {σ ρ α : Type}
    {m₁ : StateT σ ProbComp α} {m₂ : ProbComp α} (hm : DropSt m₁ m₂) :
    DropSt1 (ρ := ρ) (StateT.lift m₁) (StateT.lift m₂) := fun r => by
  simp only [StateT.run_lift]; exact dropSt_bind hm fun a => dropSt_pure (a, r)

private theorem dropSt1_liftStateT {σ ρ α : Type} (x : StateT ρ ProbComp α) :
    DropSt1 (σ := σ) (liftStateT x) x := fun r => dropSt_liftM (x r)

private theorem dropSt1_bind {σ ρ α β : Type}
    {m₁ : StateT ρ (StateT σ ProbComp) α} {m₂ : StateT ρ ProbComp α}
    {k₁ : α → StateT ρ (StateT σ ProbComp) β} {k₂ : α → StateT ρ ProbComp β}
    (hm : DropSt1 m₁ m₂) (hk : ∀ a, DropSt1 (k₁ a) (k₂ a)) :
    DropSt1 (m₁ >>= k₁) (m₂ >>= k₂) := fun r => by
  simp only [StateT.run_bind]; exact dropSt_bind (hm r) fun x => hk x.1 x.2

private theorem dropSt1_simulateQ {ι σ ρ : Type} {ospec : OracleSpec ι}
    (impl₁ : QueryImpl ospec (StateT ρ (StateT σ ProbComp)))
    (impl₂ : QueryImpl ospec (StateT ρ ProbComp))
    (himpl : ∀ t, DropSt1 (impl₁ t) (impl₂ t)) {α : Type} (oa : OracleComp ospec α) :
    DropSt1 (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact dropSt1_pure a
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact dropSt1_bind (himpl t) ih

private theorem dropSt1_oracleImplRGhostTrack {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : (spec St Msg (BitVec 512) C).Domain) :
    DropSt1 (oracleImplRGhostTrack F K sm Δ qep cfg q) (oracleImplR sm Δ qep cfg q) := by
  have hliftM : ∀ {σ α : Type} (c : ProbComp α) (s : σ),
      (liftM c : StateT σ ProbComp α).run s = (c >>= fun a => pure (a, s)) := fun _ _ => rfl
  have hliftS : ∀ {σ τ α : Type} (x : StateT σ ProbComp α) (s : σ) (t : τ),
      ((liftStateT (n := StateT τ ProbComp) x).run s).run t =
        (x.run s >>= fun a => pure (a, t)) := fun _ _ _ => rfl
  have hmod : ∀ (f : KemFailSessionTrack F C → KemFailSessionTrack F C) (t : KemFailSessionTrack F C),
      (modify f : StateT (KemFailSessionTrack F C) ProbComp PUnit).run t = pure ((), f t) :=
    fun _ _ => rfl
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · intro s₀ ⟨tr, hw⟩
    change Prod.fst <$> ((transmitRGhostTrack F K sm Δ qep cfg (P, m, r)).run s₀).run (tr, hw) =
      (transmitR sm Δ qep cfg (P, m, r)).run s₀
    unfold transmitRGhostTrack transmitR transmitImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK s₀ P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, StateT.run_pure, map_pure]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases s₀.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
    simp only [StateT.run_bind, StateT.run_lift, hliftM, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    congr 1; funext ⟨coins, bad⟩
    cases s₀.epMgmt Δ qep P bad with
    | none => simp
    | some s₁ =>
      simp [SMSchemeR.sendPart, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
        StateT.run_map]
  · intro s₀ ⟨tr, hw⟩
    change Prod.fst <$> ((challRGhostTrack F K sm Δ qep cfg (P, m₀, m₁, r)).run s₀).run (tr, hw) =
      (challR sm Δ qep cfg (P, m₀, m₁, r)).run s₀
    unfold challRGhostTrack challR challImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK s₀ P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, StateT.run_pure, map_pure]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases s₀.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
    simp only [StateT.run_bind, StateT.run_lift, hliftM, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    congr 1; funext ⟨coins, bad⟩
    cases s₀.epMgmt Δ qep P bad with
    | none => simp
    | some s₁ =>
      dsimp only
      cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
        simp [SMSchemeR.sendPart, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
          StateT.run_map]
  · intro s₀ ⟨tr, hw⟩
    change Prod.fst <$> ((deliverRTrackHalted F K sm cfg (Q, w)).run s₀).run (tr, hw) =
      (deliverR sm cfg (Q, w)).run s₀
    unfold deliverRTrackHalted
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, hliftS, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_def]
    conv_rhs => rw [← bind_pure ((deliverR sm cfg (Q, w)).run s₀)]
    congr 1; funext ⟨res, gs'⟩
    cases res with
    | none => simp
    | some rr =>
      cases rr with
      | rejected => simp
      | accepted _ _ _ =>
        cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
        | none => simp
        | some j =>
          simp only [StateT.run_bind, StateT.run_lift, hmod, StateT.run_pure, pure_bind]
  · exact dropSt1_liftStateT _
  · exact dropSt1_liftStateT _

private theorem fst_gameRGhostTrack {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) :
    Prod.fst <$> gameRGhostTrack pqrOf F K sm Δ qep cfg A = gameR sm Δ qep cfg A := by
  unfold gameRGhostTrack gameR runR
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  congr 1; funext b; congr 1; funext k
  let implG := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRGhostTrack F K sm Δ qep cfg
  let implR := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) ProbComp) +
    oracleImplR sm Δ qep cfg
  have himpl : ∀ t, DropSt1 (implG t) (implR t) := by
    rintro (u | q)
    · exact dropSt1_lift (dropSt_liftM _)
    · exact dropSt1_oracleImplRGhostTrack F K sm Δ qep cfg q
  have heq := dropSt1_simulateQ implG implR himpl A (initState sm.sendPart k b)
    (initKemFailTrack F (pqrOf k), [])
  change ((((simulateQ implG A).run (initState sm.sendPart k b)).run
      (initKemFailTrack F (pqrOf k), [])) >>= fun x => pure (b == x.1.1 || x.1.2.win)) =
    ((simulateQ implR A).run (initState sm.sendPart k b) >>= fun x => pure (b == x.1 || x.2.win))
  rw [← heq]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private structure AgreeGood {σ α : Type} (good : σ → Prop)
    (m₁ m₂ : StateT σ ProbComp α) : Prop where
  pres₁ : ∀ s, ¬ good s → ∀ z ∈ support (m₁.run s), ¬ good z.2
  pres₂ : ∀ s, ¬ good s → ∀ z ∈ support (m₂.run s), ¬ good z.2
  agree : ∀ s, good s → ∀ p : α × σ → Prop,
    Pr{let z ← m₁.run s}[p z ∧ good z.2] = Pr{let z ← m₂.run s}[p z ∧ good z.2]

private def AgreeGood1 {σ τ α : Type} (good : σ → Prop)
    (m₁ m₂ : StateT τ (StateT σ ProbComp) α) : Prop :=
  ∀ t, AgreeGood good (m₁.run t) (m₂.run t)

private theorem agreeGood_pure {σ α : Type} (good : σ → Prop) (a : α) :
    AgreeGood good (pure a : StateT σ ProbComp α) (pure a) where
  pres₁ _ hb _ hz := by simp at hz; rcases hz with ⟨_, rfl⟩; exact hb
  pres₂ _ hb _ hz := by simp at hz; rcases hz with ⟨_, rfl⟩; exact hb
  agree _ _ _ := rfl

private theorem agreeGood_liftM {σ α : Type} (good : σ → Prop) (c : ProbComp α) :
    AgreeGood good (liftM c : StateT σ ProbComp α) (liftM c) where
  pres₁ s hb z hz := by
    change z ∈ support (c >>= fun a => pure (a, s)) at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact hb
  pres₂ s hb z hz := by
    change z ∈ support (c >>= fun a => pure (a, s)) at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact hb
  agree _ _ _ := rfl

private theorem agreeGood_bind {σ α β : Type} {good : σ → Prop}
    {m₁ m₂ : StateT σ ProbComp α} {k₁ k₂ : α → StateT σ ProbComp β}
    (hm : AgreeGood good m₁ m₂) (hk : ∀ a, AgreeGood good (k₁ a) (k₂ a)) :
    AgreeGood good (m₁ >>= k₁) (m₂ >>= k₂) where
  pres₁ s hb z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩; exact (hk x.1).pres₁ x.2 (hm.pres₁ s hb x hx) z hz
  pres₂ s hb z hz := by
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hz⟩; exact (hk x.1).pres₂ x.2 (hm.pres₂ s hb x hx) z hz
  agree s hg p := by
    simp only [StateT.run_bind]
    let : MeasurableSpace (α × σ) := ⊤
    let G : Set (α × σ) := {x | good x.2}
    let F (k : α → StateT σ ProbComp β) (x : α × σ) : ℝ≥0∞ :=
      Pr{let z ← (k x.1).run x.2}[p z ∧ good z.2]
    have hFG : G.indicator (F k₁) = G.indicator (F k₂) := funext fun x => by
      by_cases hx : x ∈ G
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact (hk x.1).agree x.2 hx p
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    have hae : ∀ (c : ProbComp (α × σ)) (k : α → StateT σ ProbComp β),
        (∀ x : α × σ, ¬ good x.2 → ∀ z ∈ support ((k x.1).run x.2), ¬ good z.2) →
        ∀ᵐ x ∂𝒟[c], F k x = G.indicator (F k) x := fun c k hpres => by
      rw [MeasureTheory.ae_iff]
      have hsub : {x : α × σ | ¬ F k x = G.indicator (F k) x} ⊆ ∅ := by
        intro x hne
        change ¬ F k x = G.indicator (F k) x at hne
        by_cases hgx : good x.2
        · exact hne (Set.indicator_of_mem (s := G) hgx (F k)).symm
        · have hxG : x ∉ G := hgx
          rw [Set.indicator_of_notMem hxG] at hne
          exact hne (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨_, hgz⟩ =>
            hpres x hgx z hz hgz)
      exact MeasureTheory.measure_mono_null hsub (by simp)
    have hrestrict : (𝒟[m₁.run s]).restrict G = (𝒟[m₂.run s]).restrict G :=
      Measure.ext fun A hA => by
        have hAG : A ∩ G = {z | z ∈ A ∧ good z.2} := rfl
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hAG,
          ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
        exact hm.agree s hg (fun z => z ∈ A)
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    change ∫⁻ x, F k₁ x ∂𝒟[m₁.run s] = ∫⁻ x, F k₂ x ∂𝒟[m₂.run s]
    calc ∫⁻ x, F k₁ x ∂𝒟[m₁.run s]
        = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₁.run s] := by
            rw [← hFG]; exact MeasureTheory.lintegral_congr_ae (hae _ _ fun x => (hk x.1).pres₁ x.2)
      _ = ∫⁻ x, F k₂ x ∂((𝒟[m₁.run s]).restrict G) := lintegral_indicator MeasurableSet.of_discrete _
      _ = ∫⁻ x, F k₂ x ∂((𝒟[m₂.run s]).restrict G) := by rw [hrestrict]
      _ = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₂.run s] :=
            (lintegral_indicator MeasurableSet.of_discrete _).symm
      _ = ∫⁻ x, F k₂ x ∂𝒟[m₂.run s] :=
            (MeasureTheory.lintegral_congr_ae (hae _ _ fun x => (hk x.1).pres₂ x.2)).symm

private theorem agreeGood1_pure {σ τ α : Type} (good : σ → Prop) (a : α) :
    AgreeGood1 good (pure a : StateT τ (StateT σ ProbComp) α) (pure a) :=
  fun t => agreeGood_pure good (a, t)

private theorem agreeGood1_get {σ τ : Type} (good : σ → Prop) :
    AgreeGood1 good (get : StateT τ (StateT σ ProbComp) τ) get :=
  fun t => agreeGood_pure good (t, t)

private theorem agreeGood1_lift {σ τ α : Type} {good : σ → Prop}
    {m₁ m₂ : StateT σ ProbComp α} (hm : AgreeGood good m₁ m₂) :
    AgreeGood1 good (StateT.lift m₁ : StateT τ (StateT σ ProbComp) α) (StateT.lift m₂) :=
  fun t => by simp only [StateT.run_lift]; exact agreeGood_bind hm fun a => agreeGood_pure good (a, t)

private theorem agreeGood1_liftStateT {σ τ α : Type} (good : σ → Prop)
    (x : StateT τ ProbComp α) :
    AgreeGood1 good (liftStateT x : StateT τ (StateT σ ProbComp) α) (liftStateT x) :=
  fun t => agreeGood_liftM good (x t)

private theorem agreeGood1_bind {σ τ α β : Type} {good : σ → Prop}
    {m₁ m₂ : StateT τ (StateT σ ProbComp) α} {k₁ k₂ : α → StateT τ (StateT σ ProbComp) β}
    (hm : AgreeGood1 good m₁ m₂) (hk : ∀ a, AgreeGood1 good (k₁ a) (k₂ a)) :
    AgreeGood1 good (m₁ >>= k₁) (m₂ >>= k₂) :=
  fun t => by simp only [StateT.run_bind]; exact agreeGood_bind (hm t) fun x => hk x.1 x.2

private theorem agreeGood1_simulateQ {ι σ τ : Type} {ospec : OracleSpec ι} {good : σ → Prop}
    (impl₁ impl₂ : QueryImpl ospec (StateT τ (StateT σ ProbComp)))
    (himpl : ∀ q, AgreeGood1 good (impl₁ q) (impl₂ q)) {α : Type} (oa : OracleComp ospec α) :
    AgreeGood1 good (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact agreeGood1_pure good a
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact agreeGood1_bind (himpl q) ih

private theorem stepKemFailSend_cand_ne_none_of_ne_none {F : ShaCompress} (K : MlKem)
    {tr : KemFailTrackState F} (h : tr.cand ≠ none) (Q : Party) (r : BitVec 512) :
    (stepKemFailSend F K tr Q r).cand ≠ none := by
  cases hc : tr.cand with
  | none => exact absurd hc h
  | some p =>
    unfold stepKemFailSend
    cases (tr.st Q).send K (coinBytes r) <;> simp [hc]

private theorem agreeGood1_send_step {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ : ℕ) (P : Party) (s₁ : GameState St Msg C) (m : Msg) (coins : BitVec 512) (isChal : Bool) :
    AgreeGood1 (fun st : KemFailSessionTrack F C => st.1.cand = none)
      (do
        let (tr, honestWires) ← StateT.lift get
        let tr' := stepKemFailSend F K tr P coins
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChal)
        StateT.lift (set (tr', (out.2, P) :: honestWires))
        return some out.2 :
        StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C))
      (do
        let (tr, honestWires) ← StateT.lift get
        let tr' := stepKemFailSend F K tr P coins
        if tr'.cand.isSome then
          StateT.lift (set ({ tr with cand := tr'.cand }, honestWires))
          return none
        else
          let out := sm.send (s₁.st P) m coins
          set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChal)
          StateT.lift (set (tr', (out.2, P) :: honestWires))
          return some out.2 :
        StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) (Option C)) := by
  intro s₀
  refine
    { pres₁ := fun ⟨tr, hw⟩ hb z hz => by
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
          StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact stepKemFailSend_cand_ne_none_of_ne_none K hb P coins
      pres₂ := fun ⟨tr, hw⟩ hb z hz => by
        have hne := stepKemFailSend_cand_ne_none_of_ne_none K hb P coins
        have his : (stepKemFailSend F K tr P coins).cand.isSome = true :=
          Option.isSome_iff_ne_none.mpr hne
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
          StateT.run_pure, pure_bind, his, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hne
      agree := fun ⟨tr, hw⟩ _ p => by
        cases hc : (stepKemFailSend F K tr P coins).cand.isSome with
        | false =>
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
            StateT.run_pure, pure_bind, hc, Bool.false_eq_true, ↓reduceIte]
        | true =>
          have hne : (stepKemFailSend F K tr P coins).cand ≠ none :=
            Option.isSome_iff_ne_none.mp hc
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
            StateT.run_pure, pure_bind, hc, ↓reduceIte]
          rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by
              simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hne h.2),
            prEvent_eq_zero_of_forall_mem_support _ _ (fun _ hz h => by
              simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hne h.2)] }

private theorem agreeGood1_oracleImplRGhostTrack {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : (spec St Msg (BitVec 512) C).Domain) :
    AgreeGood1 (fun st : KemFailSessionTrack F C => st.1.cand = none)
      (oracleImplRGhostTrack F K sm Δ qep cfg q)
      (oracleImplRTrackHalted F K sm Δ qep cfg q) := by
  let good : KemFailSessionTrack F C → Prop := fun st => st.1.cand = none
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change AgreeGood1 good (transmitRGhostTrack F K sm Δ qep cfg (P, m, r))
      (transmitRTrackHalted F K sm Δ qep cfg (P, m, r))
    unfold transmitRGhostTrack transmitRTrackHalted
    refine agreeGood1_bind (agreeGood1_get good) fun s => ?_
    cases cfg.sendOK s P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact agreeGood1_pure good _
    · cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine agreeGood1_bind (agreeGood1_lift (agreeGood_liftM good _)) fun ⟨coins, bad⟩ => ?_
        cases s.epMgmt Δ qep P bad with
        | none => exact agreeGood1_pure good _
        | some s₁ => exact agreeGood1_send_step F K sm Δ P s₁ m coins false
      · exact agreeGood1_pure good _
  · change AgreeGood1 good (challRGhostTrack F K sm Δ qep cfg (P, m₀, m₁, r))
      (challRTrackHalted F K sm Δ qep cfg (P, m₀, m₁, r))
    unfold challRGhostTrack challRTrackHalted
    refine agreeGood1_bind (agreeGood1_get good) fun s => ?_
    cases cfg.sendOK s P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact agreeGood1_pure good _
    · cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine agreeGood1_bind (agreeGood1_lift (agreeGood_liftM good _)) fun ⟨coins, bad⟩ => ?_
        cases s.epMgmt Δ qep P bad with
        | none => exact agreeGood1_pure good _
        | some s₁ =>
          dsimp only
          cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact agreeGood1_send_step F K sm Δ P s₁ _ coins true
          · exact agreeGood1_pure good _
      · exact agreeGood1_pure good _
  · change AgreeGood1 good (deliverRTrackHalted F K sm cfg (Q, w))
      (deliverRTrackHalted F K sm cfg (Q, w))
    unfold deliverRTrackHalted
    refine agreeGood1_bind (agreeGood1_lift
        { pres₁ := fun _ hb _ hz => by simp [StateT.run_get] at hz; rcases hz with ⟨_, rfl⟩; exact hb
          pres₂ := fun _ hb _ hz => by simp [StateT.run_get] at hz; rcases hz with ⟨_, rfl⟩; exact hb
          agree := fun _ _ _ => rfl }) fun ⟨_, honestWires⟩ => ?_
    refine agreeGood1_bind (agreeGood1_liftStateT good _) fun res => ?_
    cases res with
    | none => exact agreeGood1_bind (agreeGood1_pure good ()) fun _ => agreeGood1_pure good _
    | some rr =>
      cases rr with
      | rejected => exact agreeGood1_bind (agreeGood1_pure good ()) fun _ => agreeGood1_pure good _
      | accepted _ _ _ =>
        cases honestWires.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
        | none => exact agreeGood1_bind (agreeGood1_pure good ()) fun _ => agreeGood1_pure good _
        | some j =>
          refine agreeGood1_bind (agreeGood1_lift ?_) fun _ => agreeGood1_pure good _
          exact
            { pres₁ := fun ⟨tr, hw⟩ hb z hz => by
                change z ∈ support (pure ((), (stepKemFailDeliver F K tr Q j, hw))) at hz
                simp only [support_pure, Set.mem_singleton_iff] at hz
                subst hz
                simpa [good, KemFailTrackBridge.stepKemFailDeliver_cand] using hb
              pres₂ := fun ⟨tr, hw⟩ hb z hz => by
                change z ∈ support (pure ((), (stepKemFailDeliver F K tr Q j, hw))) at hz
                simp only [support_pure, Set.mem_singleton_iff] at hz
                subst hz
                simpa [good, KemFailTrackBridge.stepKemFailDeliver_cand] using hb
              agree := fun _ _ _ => rfl }
  · exact agreeGood1_liftStateT good _
  · exact agreeGood1_liftStateT good _

private theorem gameRTrackHalted_good_eq_ghostTrack {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C)
    (p : Bool → Prop) :
    Pr{let z ← gameRTrackHalted pqrOf F K sm Δ qep cfg A}[p z.1 ∧ z.2.1.cand = none] =
      Pr{let z ← gameRGhostTrack pqrOf F K sm Δ qep cfg A}[p z.1 ∧ z.2.1.cand = none] := by
  unfold gameRTrackHalted gameRGhostTrack
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace Key := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr fun b => ?_
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr fun k => ?_
  let good : KemFailSessionTrack F C → Prop := fun st => st.1.cand = none
  let implG := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRGhostTrack F K sm Δ qep cfg
  let implH := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRTrackHalted F K sm Δ qep cfg
  have hAgree : AgreeGood good
      (do let (b', s) ← (simulateQ implG A).run (initState sm.sendPart k b); return (b == b' || s.win))
      (do let (b', s) ← (simulateQ implH A).run (initState sm.sendPart k b); return (b == b' || s.win)) := by
    refine agreeGood_bind (agreeGood1_simulateQ implG implH ?_ A (initState sm.sendPart k b))
      fun ⟨b', s⟩ => agreeGood_pure good (b == b' || s.win)
    rintro (u | q)
    · exact agreeGood1_lift (agreeGood_liftM good _)
    · exact agreeGood1_oracleImplRGhostTrack F K sm Δ qep cfg q
  have hEq := hAgree.agree (initKemFailTrack F (pqrOf k), []) rfl (fun z => p z.1)
  symm
  simpa only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind] using hEq

/-- Direct coupling: `boolDist (gameR ...) (Prod.fst <$> gameRTrackHalted ...) ≤ Pr[cand.isSome]`. -/
theorem boolDist_gameR_trackHalted_le {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) :
    (𝒟[gameR sm Δ qep cfg A]).boolDist (𝒟[Prod.fst <$> gameRTrackHalted pqrOf F K sm Δ qep cfg A]) ≤
      Pr{let z ← gameRTrackHalted pqrOf F K sm Δ qep cfg A}[z.2.1.cand.isSome = true] := by
  rw [Measure.boolDist_comm]
  refine boolDist_fst_le_prEvent_of_good_le
    (gameRTrackHalted pqrOf F K sm Δ qep cfg A) (gameR sm Δ qep cfg A)
    (fun z => z.2.1.cand.isSome = true) fun b => ?_
  have hnot : ∀ z : Bool × KemFailSessionTrack F C,
      (z.1 = b ∧ ¬ z.2.1.cand.isSome = true) ↔ (z.1 = b ∧ z.2.1.cand = none) := fun z => by
    cases z.2.1.cand <;> simp
  rw [prEvent_congr _ _ _ hnot,
    gameRTrackHalted_good_eq_ghostTrack pqrOf F K sm Δ qep cfg A (fun x => x = b),
    ← fst_gameRGhostTrack pqrOf F K sm Δ qep cfg A, prEvent_map]
  exact prEvent_mono _ _ _ fun _ hz => hz.1

/-- **Single-session honest-send-coins ML-KEM failure bound (`SM.gameR` → `gameRTrackHalted`):**
eliminates `sessionKemFailProb` completely in favor of `2 * q * δ_spqr`. -/
theorem boolBias_gameR_le_trackHalted_add_two_mul_q_mul_delta
    {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg (BitVec 512) C) {q : ℕ}
    (hMQ : MakesAtMostQueries A q) (hHC : SMHonestSendCoins A) :
    𝒟[gameR sm Δ qep cfg A].boolBias ≤
      𝒟[Prod.fst <$> gameRTrackHalted pqrOf F K sm Δ qep cfg A].boolBias +
        2 * ((q : ℝ≥0∞) * δ) := by
  have hdist := (boolDist_gameR_trackHalted_le pqrOf F K sm Δ qep cfg A).trans
    (prEvent_gameRTrackHalted_cand_le pqrOf F K hK hSpqr sm Δ qep cfg A hMQ hHC)
  exact boolBias_le_add_two_mul_of_boolDist_le _ _ _ hdist

/-- **Mixed-parameter single-session honest-send-coins ML-KEM failure bound:**
drops `sessionKemFailProb` on `oa`-mixed `SM.gameR` sessions in favor of `2 * (q * δ)`. -/
theorem boolBias_session_le_trackHalted_add_two_mul_q_mul_delta
    {Pt : Type} [DecidableEq Pt] (C : Crypto) (K : MlKem) {δ : ℝ≥0∞}
    (hK : Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (ℓ : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep q : ℕ)
    {α : Type} (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hMQ : ∀ o ∈ support oa, MakesAtMostQueries (A o) q)
    (hHC : ∀ o ∈ support oa, SMHonestSendCoins (A o)) :
    𝒟[oa >>= fun o =>
        gameR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
            ℓ (s o))
          3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      𝒟[oa >>= fun o =>
          Prod.fst <$> gameRTrackHalted (fun k : SampledSessionKey => k.2.2) C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias +
        2 * ((q : ℝ≥0∞) * δ) := by
  let expH := oa >>= fun o =>
    gameRTrackHalted (fun k : SampledSessionKey => k.2.2) C.F K
      (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
        ℓ (s o))
      3 qep (configRefuseEarlyBobCorr decT encT) (A o)
  let expR := oa >>= fun o =>
    gameR
      (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
        ℓ (s o))
      3 qep (configRefuseEarlyBobCorr decT encT) (A o)
  have hfst : Prod.fst <$> expH =
      (oa >>= fun o =>
        Prod.fst <$> gameRTrackHalted (fun k : SampledSessionKey => k.2.2) C.F K
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
            ℓ (s o))
          3 qep (configRefuseEarlyBobCorr decT encT) (A o)) := by
    simp [expH, map_eq_bind_pure_comp, bind_assoc]
  have hbad : Pr{let z ← expH}[z.2.1.cand.isSome = true] ≤ (q : ℝ≥0∞) * δ := by
    dsimp only [expH]
    rw [prEvent_bind_eq_expVal]
    calc expVal oa _
        ≤ expVal oa (fun _ => (q : ℝ≥0∞) * δ) :=
          expVal_mono_of_support oa fun o ho =>
            prEvent_gameRTrackHalted_cand_le (fun k : SampledSessionKey => k.2.2) C.F K hK hSpqr _
              3 qep _ (A o) (hMQ o ho) (hHC o ho)
      _ = (q : ℝ≥0∞) * δ := expVal_const _ _
  have hdist : (𝒟[expR]).boolDist (𝒟[Prod.fst <$> expH]) ≤ (q : ℝ≥0∞) * δ := by
    rw [Measure.boolDist_comm]
    refine (boolDist_fst_le_prEvent_of_good_le expH expR (fun z => z.2.1.cand.isSome = true)
      fun b => ?_).trans hbad
    dsimp only [expH, expR]
    rw [prEvent_bind_eq_expVal, prEvent_bind_eq_expVal]
    refine expVal_mono oa fun o => ?_
    have hnot : ∀ z : Bool × KemFailSessionTrack C.F Bytes,
        (z.1 = b ∧ ¬ z.2.1.cand.isSome = true) ↔ (z.1 = b ∧ z.2.1.cand = none) := fun z => by
      cases z.2.1.cand <;> simp
    rw [prEvent_congr _ _ _ hnot,
      gameRTrackHalted_good_eq_ghostTrack _ C.F K _ 3 qep _ (A o) (fun x => x = b),
      ← fst_gameRGhostTrack _ C.F K _ 3 qep _ (A o), prEvent_map]
    exact prEvent_mono _ _ _ fun _ hz => hz.1
  rw [← hfst]
  exact boolBias_le_add_two_mul_of_boolDist_le _ _ _ hdist

end Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound
