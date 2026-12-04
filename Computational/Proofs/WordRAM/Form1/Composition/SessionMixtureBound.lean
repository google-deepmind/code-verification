/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound  -- proof-setup: allow-public-import HaltedModelRAMLink appears in public signatures
public import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse  -- proof-setup: allow-public-import hiddenSaltMixAvgG/sessionAdvantageMixAvgG appear in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit

/-!
# Mixture-Averaged Session & Halted Composition Bounds (`SessionMixtureBound`, SC5)

Untrusted, proofs only. Bridges the mixture-averaged `DeliverForge` (`hiddenSaltMixAvgG` /
`sessionAdvantageMixAvgG`) bound from `AbstractBoundCollapse` to `gameRTrackHalted` and
`HaltedModelRAMLink`, shared 1:1 between SC5 (`modelSecureAbstract_of_haltedLink`) and SC6
(`cliElfSecureAbstract_of_cliLink`):

1. **`hiddenSaltMixAvgG_congr`** & **`sessionAdvantageMixAvgG_congr`**:
   Class-restricted distributional congruence of `hiddenSaltMixAvgG` and `sessionAdvantageMixAvgG`
   under `SessCongr` / `SessAgree` / `SessPres`.
2. **`boolBias_gameRTrackHalted_session_mixAvg_le`**:
   Bounds `𝒟[oa >>= gameRTrackHalted …].boolBias` by `sessionAdvantageMixAvgG` on `dslMaps` of
   `v1SessionRedsHaltedClamped` (with `prefixAdvAvg oa` and `fsAeadAuthMixtureCompBoundG` inside
   every leaf advantage).
3. **`haltedModelMixAvgBound_of_ramLink`**:
   Counterpart of `HaltedModelBound.haltedModelBound_of_ramLink` emitting
   `sessionAdvantageMixAvgG` on `(D_sess …).toMaps` ready for
   `AbstractBoundCollapse.sessionAdvantageMixAvgG_le_of_preds`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec AllGameQueriesFit RAMWidthOK)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh dummyKey lWire)
open _root_.CryptoGames.SM (Adversary MakesAtMostQueries)
open _root_.CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes ComposedAdvantage DhKerUniform Encaps1Total
  ModelAdversaryPerInstanceBounded SessionMaps SessAdv bhE2ECostBudget
  composedSpec configRefuseEarlyBobCorr
  keyIndReductionBudget modelAdvRun modelIface paramsIdsWithSpqr prefixPrfAvg prefixPrgAvg
  sessionSchemeFixedSpk spkSwapHybridCount stageOneAsProbComp v1SessionRedsHaltedClamped)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix (
  boolBias_gameRTrackHalted_session_mixAvg_dsl_le
  boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le sessionAdvantageMixAvg
  sessionAdvantageMixAvgMW)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.E2E.RAM (ModelPrimArgs ModelRAMFamily SessionRAMFamily kindAdv kindWireN
  modelRAMTime modelRAMTimeByKind prefixStage1 prefixStage2 sessionRAMTimeMax)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (cliE2EExpWithKiCoinLogged)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (allGameQueriesFit_kindAdv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound (HaltedModelRAMLink
  composedAdvantage_le_sessionTracked_add_kemFail sessionTracked_bias_le_redsHalted
  targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (hiddenSaltMixAvgG
  sessionAdvantageMixAvgG sessionAdvantageMixAvgGMW)
open Computational.Proofs.WordRAM.Session.Assembly (SessionRAMLinkW)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq Classes SessAgree SessAgreeW SessCongr
  SessCongrW SessPres WFits ckaAdvantage_prefixAdvAvg_congr_advEq fig8MixShortAuthV1G_congr
  fig8MixShortAuthV1G_congrW fig8MixShortPrivV1G_congr fig8MixShortPrivV1G_congrW
  fsAeadAuthMixtureCompBoundG_congr fsAeadAuthMixtureCompBoundG_congrW
  prfAdvantage_prefixPrfAvg_congr_advEq prgAdvantage_prefixPrgAvg_congr_prgEq
  prngAdvantage_prefixAdvAvg_congr_advEq wireGameFit)

/-! ## 1. Class-restricted congruence of `hiddenSaltMixAvgG` and `sessionAdvantageMixAvgG` -/

section Congruence

variable {Pt : Type} {ℓ : ℕ} {K : Classes Pt ℓ} {qep q : ℕ}
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

end Congruence

section CongruenceW

variable {Pt : Type} {ℓ : ℕ} {WF : WFits Pt ℓ} {K : Classes Pt ℓ} {qep q : ℕ}
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- `WF`-indexed class-restricted distributional congruence of `hiddenSaltMixAvgG` in the
`SessionMaps` family (`w = 64` compatible). -/
theorem hiddenSaltMixAvgG_congrW {α : Type} (Z : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes)
    (hWire : ∀ t y, wireGameFit (lWire Z protoSignalCodec ℓ) t y → WF.wire t y)
    (δ : ℝ≥0∞) (oa : ProbComp α)
    (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o))
    (hK : ∀ o ∈ support oa, K.sess (A o)) :
    hiddenSaltMixAvgG Z Dh encPt qep q δ oa M A =
      hiddenSaltMixAvgG Z Dh encPt qep q δ oa M' A := by
  unfold hiddenSaltMixAvgG
  dsimp only
  have hc := fun o (ho : o ∈ support oa) =>
    (hAg o ho).dfChain (hCg o ho) (hP o ho) (hK o ho)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun t ht => ?_)
      (Finset.sum_congr rfl fun t ht => ?_))
      (Finset.sum_congr rfl fun tL htL => Finset.sum_congr rfl fun par _ => ?_)) rfl) rfl
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
      (Finset.sum_congr rfl fun j hj => ?_)) rfl
    · exact ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
        ((hCg o ho).B_cka2 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_cka2 t ht _ (hc o ho).2)
    · exact prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
        ((hCg o ho).B_prng2 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_prng2 t ht _ (hc o ho).2)
    · have hj' : j < q := Finset.mem_range.mp hj
      exact fsAeadAuthMixtureCompBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire oa _ _
        _ _ (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
        (fun stage la o ho =>
          ((hCg o ho).B_fs2 t ht j hj' stage la (hc o ho).2 (hc o ho).1).trans
            ((hAg o ho).B_fs2 t ht j hj' stage la _ (hc o ho).2))
        (fun stage la o ho => (hP o ho).B_fs2 t ht j hj' stage la _ (hc o ho).2)
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
      (Finset.sum_congr rfl fun j hj => ?_)) rfl
    · exact ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
        ((hCg o ho).B_cka3 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_cka3 t ht _ (hc o ho).2)
    · exact prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
        ((hCg o ho).B_prng3 t ht (hc o ho).2 (hc o ho).1).trans ((hAg o ho).B_prng3 t ht _ (hc o ho).2)
    · have hj' : j < q := Finset.mem_range.mp hj
      exact fsAeadAuthMixtureCompBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire oa _ _
        _ _ (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
        (fun stage la o ho =>
          ((hCg o ho).B_fs3 t ht j hj' stage la (hc o ho).2 (hc o ho).1).trans
            ((hAg o ho).B_fs3 t ht j hj' stage la _ (hc o ho).2))
        (fun stage la o ho => (hP o ho).B_fs3 t ht j hj' stage la _ (hc o ho).2)
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t ht => ?_)) rfl
    · exact ckaAdvantage_prefixAdvAvg_congr_advEq _ _ _ oa _ _ fun o ho =>
        ((hCg o ho).B_cka_u tL htL par (hc o ho).2 (hc o ho).1).trans
          ((hAg o ho).B_cka_u tL htL par _ (hc o ho).2)
    · refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj => ?_)
      · exact prngAdvantage_prefixAdvAvg_congr_advEq _ oa _ _ fun o ho =>
          ((hCg o ho).B_prng_u tL htL par t ht (hc o ho).2 (hc o ho).1).trans
            ((hAg o ho).B_prng_u tL htL par t ht _ (hc o ho).2)
      · have hj' : j < q := Finset.mem_range.mp hj
        exact fsAeadAuthMixtureCompBoundG_congrW (WF := WF) (K := K) Z protoSignalCodec hWire oa _ _
          _ _ (fun o ho => (hCg o ho).fs) (fun o ho => (hAg o ho).fs) (fun o ho => (hP o ho).fs)
          (fun stage la o ho =>
            ((hCg o ho).B_fs_u tL htL par t ht j hj' stage la (hc o ho).2 (hc o ho).1).trans
              ((hAg o ho).B_fs_u tL htL par t ht j hj' stage la _ (hc o ho).2))
          (fun stage la o ho => (hP o ho).B_fs_u tL htL par t ht j hj' stage la _ (hc o ho).2)

/-- **`WF`-indexed class-restricted distributional congruence of `sessionAdvantageMixAvgG`** in the
`SessionMaps` family (`w = 64` compatible counterpart of `MapsCongr.sessionAdvantageBoundG_congrW`). -/
theorem sessionAdvantageMixAvgG_congrW {α : Type} (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes)
    (hWire : ∀ t y, wireGameFit (lWire C protoSignalCodec ℓ) t y → WF.wire t y)
    (δ : ℝ≥0∞) (oa : ProbComp α)
    (s : α → BitVec 256) (M M' : α → SessionMaps Pt ℓ) (A : α → SessAdv ℓ)
    (hCg : ∀ o ∈ support oa, SessCongrW WF K qep q (M o))
    (hAg : ∀ o ∈ support oa, SessAgreeW WF K qep q (M o) (M' o))
    (hP : ∀ o ∈ support oa, SessPres K qep q (M' o))
    (hR : ∀ X, K.sess X → K.sess (refuseCorrB0 X))
    (hK : ∀ o ∈ support oa, K.sess (A o)) :
    sessionAdvantageMixAvgG C Dh encPt qep q δ oa s M A =
      sessionAdvantageMixAvgG C Dh encPt qep q δ oa s M' A := by
  have hK' : ∀ o ∈ support oa, K.sess ((fun o => refuseCorrB0 (A o)) o) :=
    fun o ho => hR _ (hK o ho)
  have hU : ∀ o ∈ support oa,
      AdvEq ((M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))
        ((M' o).spk.spkLeakRedU (fun x => (M' o).spk.spkLeakRed x (A o))) := fun o ho =>
    ((hCg o ho).spkLeakRedU fun x => (hAg o ho).spkLeakRed x _ (hK o ho)).trans
      ((hAg o ho).spkLeakRedU _ ((hP o ho).spkLeakRed _ (hK o ho)))
  unfold sessionAdvantageMixAvgG
  rw [fig8MixShortAuthV1G_congrW C Dh encPt hWire oa M M' _ hCg hAg hP hK',
    fig8MixShortPrivV1G_congrW C Dh encPt hWire oa M M' _ hCg hAg hP hK',
    hiddenSaltMixAvgG_congrW C Dh encPt hWire δ oa M M' _ hCg hAg hP hK',
    prgAdvantage_prefixPrgAvg_congr_prgEq _ oa
      (fun o => (M o).epoch0Red (refuseCorrB0 (A o)))
      (fun o => (M' o).epoch0Red (refuseCorrB0 (A o)))
      (fun o ho => (hAg o ho).epoch0Red _ (hK' o ho)),
    prgAdvantage_prefixPrgAvg_congr_prgEq _ oa
      (fun o => (M o).uniformStartRed (refuseCorrB0 (A o)))
      (fun o => (M' o).uniformStartRed (refuseCorrB0 (A o)))
      (fun o ho => (hAg o ho).uniformStartRed _ (hK' o ho)),
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa
      (fun o => (M o).spk.spkLeakRed (s o) (A o))
      (fun o => (M' o).spk.spkLeakRed (s o) (A o))
      (fun o ho => (hAg o ho).spkLeakRed _ _ (hK o ho)),
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa
      (fun o => (M o).spk.spkLeakRedU (fun x => (M o).spk.spkLeakRed x (A o)))
      (fun o => (M' o).spk.spkLeakRedU (fun x => (M' o).spk.spkLeakRed x (A o))) hU]
  refine congrArg₂ (· + ·) rfl (congrArg (2 * ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j hj => ?_)) rfl) rfl) rfl) rfl))
  have hj' : j < spkSwapHybridCount := Finset.mem_range.mp hj
  rw [prgAdvantage_prefixPrgAvg_congr_prgEq _ oa
      (fun o => (M o).spk.hop2PrgRedK j (s o) (A o))
      (fun o => (M' o).spk.hop2PrgRedK j (s o) (A o))
      (fun o ho => (hAg o ho).hop2PrgRedK j hj' _ _ (hK o ho)),
    prfAdvantage_prefixPrfAvg_congr_advEq _ oa
      (fun o => (M o).spk.hop2PrfRedK j (s o) (A o))
      (fun o => (M' o).spk.hop2PrfRedK j (s o) (A o))
      (fun o ho => (hAg o ho).hop2PrfRedK j hj' _ _ (hK o ho))]

end CongruenceW

/-! ## 2. Mixture-averaged `gameRTrackHalted` bound into `sessionAdvantageMixAvgG` -/

private theorem sessionAdvantageMixAvg_eq_G {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {α : Type} (D : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    sessionAdvantageMixAvg ℓ D C K Dh encPt encT decT qep q δ oa ida idb s A =
      sessionAdvantageMixAvgG C Dh encPt qep q δ oa s
        (fun o => dslMaps q (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q)) A :=
  rfl

/-- Tracker-halted single-session 5-hop mixture bias bound into `sessionAdvantageMixAvgG` on
`dslMaps` of `v1SessionRedsHaltedClamped ℓ` (consumable by both SC5 L3 and SC6 Main). -/
theorem boolBias_gameRTrackHalted_session_mixAvg_le
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt)
    (hK : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x)
    (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hker : DhKerUniform Dh)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q) :
    𝒟[oa >>= fun o =>
        Prod.fst <$>
          gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvgG C Dh encPt qep q δ oa s
        (fun o => dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
        A := by
  rw [← sessionAdvantageMixAvg_eq_G]
  exact boolBias_gameRTrackHalted_session_mixAvg_dsl_le ℓ C K Dh encPt encT decT
    hK hD hℓ hDh hX hdec hdum hz hker qep q hq32 δ hδ oa ida idb s A hA

private theorem sessionAdvantageMixAvgMW_eq_GMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {α : Type}
    (D : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    sessionAdvantageMixAvgMW ℓ D C K Dh encPt encT decT qep q δ oa ida idb s A =
      sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ oa ida idb s
        (fun o => dslMaps q (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q)) A :=
  rfl

/-- Multi-wire tracker-halted single-session 5-hop mixture bias bound into
`sessionAdvantageMixAvgGMW` on `dslMaps` of `v1SessionRedsHaltedClamped ℓ` (hoists the 8-byte
HMAC-SHA256 forgery floor out of the per-slot FS-AEAD sum; consumable by both L3 and Main). -/
theorem boolBias_gameRTrackHalted_session_mixAvg_mw_le
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt)
    (hK : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x)
    (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes) (hX : X25519RealizesDh C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0) (hker : DhKerUniform Dh)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q) :
    𝒟[oa >>= fun o =>
        Prod.fst <$>
          gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvgGMW C Dh encPt encT qep q δ oa ida idb s
        (fun o => dslMaps q
          (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
        A := by
  rw [← sessionAdvantageMixAvgMW_eq_GMW]
  exact boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le ℓ C K Dh encPt encT decT
    hK hD hℓ hDh hX hdec hdum hz hker qep q hq32 δ hδ oa ida idb s A hA

/-! ## 3. Mixture-averaged Form-1 halted multi-session composition bound -/

end Computational.Proofs.WordRAM.Form1.Composition.SessionMixtureBound
