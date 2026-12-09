/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession -- proof-setup: allow-public-import v1SessionRedsHaltedClamped/SessionCostedReductionFamily appear in public signatures
public import Computational.Proofs.E2E.MultiWireFig8Mix -- proof-setup: allow-public-import fig8MixShortAuthV1MW/fig8MixShortPrivV1MW/fsAeadAuthMixtureCompBoundMW appear in public signatures
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.E2E.HaltedSpkSession
import Computational.Proofs.E2E.HaltedSessionChain
import Computational.Proofs.E2E.RefuseCorrB0Core
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHeadline
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHaltedCouple
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHaltedEvict

/-!
# Multi-Wire Mixture-Averaged Tracker-Halted Session Bound (`HeadlineSessionMix`, SC5)

Untrusted, proofs only. Proves `boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le`, placing
`prefixAdvAvg oa` and `fsAeadAuthMixtureCompBoundMW` inside every `DeliverForge` leaf advantage.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (lintegral_add_left lintegral_const lintegral_mono)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement (eps0IdealUnit hiddenSaltGameTrackHalted)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.Ratchet (expandPRG extractPRF rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh configR1OnCurve dummyKey lFig8
  libsignalSessionScheme ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg spuriousStepTerm)
open _root_.CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open _root_.CryptoGames.SM.Construction.DeliverForge (challSimDF'Paper
  forgeGuessedAdvantageCellPaper sameHdrScheme)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (macForgeryTerm)
open CryptoVerification.E2E (Bytes DhKerUniform Encaps1Total SessionCostedReductionFamily
  SessionCostedReductions boolBias_mixRTrackHalted_le_v1
  ckaAdvantage_prefixAdvAvg_congr_of_support configRefuseEarlyBobCorr epoch0ChainForgeryTerm
  evalDist_mixGameRTrackHalted_min_eq evalSpkLeakRed evalSpkLeakRedU evalSpkSwapPrfHybrid
  evalSpkSwapPrgHybrid forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
  forgeStage2CellBucketSumPaper hop2CreateCollTerm idsOf paramsIdsWithSpqr paramsV1 prefixAdvAvg
  prefixPrfAvg prefixPrgAvg prgAdvantage_prefixPrgAvg_congr_of_support
  prngAdvantage_prefixAdvAvg_congr_of_support refineConst refuseCorrB0_eq sessionSchemeFixedSpk
  sessionSchemeU simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw
  spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw spkLeakRedU spkSwapCreationPointHitTerm
  spkSwapHiddenScalarGuessTerm spkSwapHybridCount spkSwapSpuriousStepTerm
  uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw v1SessionReds v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw v1SessionRedsHaltedRaw_eq
  v1SessionRedsPaper v1SessionRedsPaper_challSimDF_eval v1SessionRedsPaper_fig8
  v1SessionRedsPaper_fs v1SessionReds_fig8 v1SessionReds_fs)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.E2E.RefuseCorrB0 (refuseCorrB0_queries)
open CryptoVerification.E2E.Signed (evalDist_bind_apply_lintegral
  prfAdvantage_prfAvg_congr_of_support' prgAdvantage_prgAvg_congr_of_support')
open Computational.Proofs.E2E.MultiWireSessionBridge (fsAeadAuthMixtureCompBoundMW)
open Computational.Proofs.E2E.MultiWireFig8Mix (boolBias_mixFig8_of_simFig8_le_fig8MixShortV1MW
  evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1MW fig8MixShortAuthV1MW
  fig8MixShortAuthV1MW_clampSessionCostedReductions_eq fig8MixShortAuthV1MW_congr_of_support
  fig8MixShortAuthV1MW_mono_qep fig8MixShortPrivV1MW
  fig8MixShortPrivV1MW_clampSessionCostedReductions_eq fig8MixShortPrivV1MW_congr_of_support
  fig8MixShortPrivV1MW_mono_qep forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv_mw
  fsAuthMixCompMW_congr_support)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions clampSessionCostedReductions_B_cka_of_lt
  clampSessionCostedReductions_B_cka_u_of_mem clampSessionCostedReductions_B_fs_of_lt
  clampSessionCostedReductions_B_fs_u_of_mem clampSessionCostedReductions_B_prng_of_lt
  clampSessionCostedReductions_B_prng_u_of_mem clampSessionCostedReductions_epoch0Red
  clampSessionCostedReductions_spk clampSessionCostedReductions_uniformStartRed
  refineConst_mono_qep spuriousStepTerm_mono_qep)
open Computational.Proofs.SpecLemmas.Session.StatementComposed (admissibleLastLeakGuesses_mono)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  libsignalSessionPqrOf sampledSessionPqrOf)
open Computational.Proofs.E2E.HaltedSpkDefs (hop2PrfRedKTrackHalted hop2PrgRedKTrackHalted
  spkLeakRedTrackHalted)
open Computational.Proofs.E2E.HaltedSpkSession (boolBias_mixSpkTrackHaltedWithSpqr_le_of_support)
open Computational.Proofs.E2E.HaltedSessionChain (boolBias_mixUTrackHaltedWithSpqr_le
  epoch0DistinguisherTrackHalted eps0EventTrackHalted evalDist_mixEps0TrackHalted_le_v1
  pqrOfSessionU uniformStartDistinguisherTrackHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (libsignalToModularSchemeSimHalted
  simCNoneWinEventHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
  (forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
  simDeliverForgeRedProgHalted simDeliverForgeRedProgHalted_guardedSMDFShort
  simDeliverForgeRedProgHalted_makesAtMostQueriesDF simDeliverForgeRedProgHalted_sendAtomicShortDF)
open Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHaltedCouple
  (evalDist_simulateQ_firstNEHalted'_le_sum_cells)
open Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHaltedEvict
  (hiddenSaltTermTrackHalted_le_add_spuriousStepTerm_v1_refuseCorrB0_lazy')

local instance instInhabitedOfZeroHeadlineSessionMix {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩

private abbrev SMAdv (ℓ : ℕ) :=
  _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512)
    Bytes

/-! ## 1. Multi-Wire Mixture-Averaged Session Bound (`M3` Hoisting) -/

/-- Multi-wire counterpart of `hiddenSaltMixAvg` using `fsAeadAuthMixtureCompBoundMW`
(tight `2 * macForgeryTerm` in B1/B2 and `2 * fsAeadAuthMixtureCompBoundMW + 4 * macForgeryTerm`
in U). -/
@[expose] noncomputable def hiddenSaltMixAvgMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let dfAdv := fun o => (R o).simDeliverForge.eval (fun _ => A o) ()
  let challAdvDF := fun o => (R o).challSimDF.eval (fun _ => dfAdv o) ()
  (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 2)
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
        _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
        2 * macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 3)
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
        _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
        2 * macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka_u tL par).eval (fun _ => challAdvDF o) ()) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (_root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) +
            (∑ j ∈ Finset.range q,
              2 * fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
                (fun stage la o =>
                  ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())))) +
        4 * macForgeryTerm Z q)) +
    spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- Multi-wire counterpart of `uniformStartMixAvgBound`. -/
@[expose] noncomputable def uniformStartMixAvgBoundMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  2 * fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
        (fun o => refuseCorrB0 (A o))
    + fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
        (fun o => refuseCorrB0 (A o))
    + 2 * refineConst Z Dh encPt q qep δ
    + 2 * ((rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prefixPrgAvg oa fun o => fun rc =>
            (R o).epoch0Red.eval (fun _ => refuseCorrB0 (A o)) rc)
        + q * eps0IdealUnit Z.F)
    + 2 * hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R
        (fun o => refuseCorrB0 (A o))
    + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
        (prefixPrgAvg oa fun o => fun rc =>
          (R o).uniformStartRed.eval (fun _ => refuseCorrB0 (A o)) rc)

/-- Multi-wire counterpart of `sessionAdvantageMixAvg`. -/
@[expose] noncomputable def sessionAdvantageMixAvgMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let R := fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  let Rspk := fun o => (R o).spk
  uniformStartMixAvgBoundMW C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R A
    + 2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          evalSpkLeakRed (Rspk o).spkLeakRed (s o) (A o)))
    + 2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          evalSpkLeakRedU (Rspk o).spkLeakRedU
            (fun x => evalSpkLeakRed (Rspk o).spkLeakRed x (A o))))
    + 2 * (epoch0ChainForgeryTerm C.F q
        + (∑ j ∈ Finset.range spkSwapHybridCount,
            ((expandPRG C.F).prgAdvantage
                (prefixPrgAvg oa (fun o =>
                  evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o)))
              + (extractPRF C.F encPt).prfAdvantage
                (prefixPrfAvg oa (fun o =>
                  evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o)))))
        + hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
          spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

private theorem hiddenSaltMixAvgMW_congr_of_support
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → SMAdv ℓ) (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₁ =
      hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₂ := by
  have hCell : ∀ (t : ℕ) (tL : Option ℕ),
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval
            (fun _ => (R o).challSimDF.eval (fun _ => (R o).simDeliverForge.eval (fun _ => A₁ o) ()) ()) ()) +
        _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval
            (fun _ => (R o).challSimDF.eval (fun _ => (R o).simDeliverForge.eval (fun _ => A₁ o) ()) ()) ()) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval
              (fun _ => (R o).challSimDF.eval (fun _ => (R o).simDeliverForge.eval (fun _ => A₁ o) ()) ()) ())) +
        2 * macForgeryTerm Z q) =
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval
            (fun _ => (R o).challSimDF.eval (fun _ => (R o).simDeliverForge.eval (fun _ => A₂ o) ()) ()) ()) +
        _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval
            (fun _ => (R o).challSimDF.eval (fun _ => (R o).simDeliverForge.eval (fun _ => A₂ o) ()) ()) ()) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval
              (fun _ => (R o).challSimDF.eval (fun _ => (R o).simDeliverForge.eval (fun _ => A₂ o) ()) ()) ())) +
        2 * macForgeryTerm Z q) := fun t tL => by
    refine congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (ckaAdvantage_prefixAdvAvg_congr_of_support _ _ _ oa _ _ fun o ho => by rw [hA o ho])
      (prngAdvantage_prefixAdvAvg_congr_of_support _ oa _ _ fun o ho => by rw [hA o ho]))
      (Finset.sum_congr rfl fun j _ =>
        fsAuthMixCompMW_congr_support Z ℓ oa _ _ _ _ fun _ _ o ho => by rw [hA o ho]))
  unfold hiddenSaltMixAvgMW; dsimp only
  refine congrArg (· + _) (congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => hCell t (some (t - 2)))
    (Finset.sum_congr rfl fun t _ => hCell t (some (t - 3))))
    (Finset.sum_congr rfl fun tL _ => Finset.sum_congr rfl fun par _ =>
      congrArg (· + _) (congrArg₂ (· + ·)
        (ckaAdvantage_prefixAdvAvg_congr_of_support _ _ _ oa _ _ fun o ho => by rw [hA o ho])
        (Finset.sum_congr rfl fun t _ => congrArg₂ (· + ·)
          (prngAdvantage_prefixAdvAvg_congr_of_support _ oa _ _ fun o ho => by rw [hA o ho])
          (Finset.sum_congr rfl fun j _ => congrArg (2 * ·)
            (fsAuthMixCompMW_congr_support Z ℓ oa _ _ _ _ fun _ _ o ho => by rw [hA o ho])))))))

private theorem uniformStartMixAvgBoundMW_congr_of_support
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → SMAdv ℓ) (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    uniformStartMixAvgBoundMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₁ =
      uniformStartMixAvgBoundMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₂ := by
  have hRef : ∀ o ∈ support oa, refuseCorrB0 (A₁ o) = refuseCorrB0 (A₂ o) :=
    fun o ho => by rw [hA o ho]
  unfold uniformStartMixAvgBoundMW
  rw [fig8MixShortAuthV1MW_congr_of_support Z K ℓ Dh encPt encT decT lam qep q oa ida idb R _ _ hRef,
    fig8MixShortPrivV1MW_congr_of_support Z K ℓ Dh encPt encT decT lam qep q oa ida idb R _ _ hRef,
    prgAdvantage_prefixPrgAvg_congr_of_support (rootKdfAsPrg Z.F (encPt lam)) oa
      (fun o rc => (R o).epoch0Red.eval (fun _ => refuseCorrB0 (A₁ o)) rc)
      (fun o rc => (R o).epoch0Red.eval (fun _ => refuseCorrB0 (A₂ o)) rc)
      (fun o ho => by rw [hA o ho]),
    hiddenSaltMixAvgMW_congr_of_support Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R _ _ hRef,
    prgAdvantage_prefixPrgAvg_congr_of_support (rootKdfAsPrg Z.F (encPt lam)) oa
      (fun o rc => (R o).uniformStartRed.eval (fun _ => refuseCorrB0 (A₁ o)) rc)
      (fun o rc => (R o).uniformStartRed.eval (fun _ => refuseCorrB0 (A₂ o)) rc)
      (fun o ho => by rw [hA o ho])]

private theorem hiddenSaltMixAvgMW_clamp_eq
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {qep qep_c : ℕ} (hqep : qep ≤ qep_c) (q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SMAdv ℓ) :
    hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb
        (fun o => clampSessionCostedReductions qep_c (R o)) A =
      hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A := by
  have hsub := admissibleLastLeakGuesses_mono 4 (t₁ := (qep + 1) + 1) (t₂ := (qep_c + 1) + 1)
    (by omega)
  have hIco : ∀ tL, Finset.Ico (healEpoch tL) ((qep + 1) + 2) ⊆
      Finset.Ico (healEpoch tL) ((qep_c + 1) + 2) :=
    fun _ => Finset.Ico_subset_Ico_right (by omega)
  unfold hiddenSaltMixAvgMW; dsimp only
  refine congrArg (· + _) (congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_))
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t < (qep_c + 1) + 2 := by have := (Finset.mem_Ico.mp ht).2; omega
    simp only [clampSessionCostedReductions_B_cka_of_lt qep_c _ hlt,
      clampSessionCostedReductions_B_prng_of_lt qep_c _ hlt,
      clampSessionCostedReductions_B_fs_of_lt qep_c _ hlt]; rfl
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t < (qep_c + 1) + 2 := by have := (Finset.mem_Ico.mp ht).2; omega
    simp only [clampSessionCostedReductions_B_cka_of_lt qep_c _ hlt,
      clampSessionCostedReductions_B_prng_of_lt qep_c _ hlt,
      clampSessionCostedReductions_B_fs_of_lt qep_c _ hlt]; rfl
  · refine Finset.sum_congr rfl fun tL htL => Finset.sum_congr rfl fun par _ =>
      congrArg (· + _) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t ht => ?_))
    · simp only [clampSessionCostedReductions_B_cka_u_of_mem qep_c _ (hsub htL)]; rfl
    · simp only [clampSessionCostedReductions_B_prng_u_of_mem qep_c _ (hsub htL) (hIco _ ht),
        clampSessionCostedReductions_B_fs_u_of_mem qep_c _ (hsub htL) (hIco _ ht)]; rfl

private theorem hiddenSaltMixAvgMW_mono_qep
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : MlKem) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂) (q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → SMAdv ℓ) :
    hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep₁ q δ oa ida idb R A ≤
      hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep₂ q δ oa ida idb R A := by
  have hsub := admissibleLastLeakGuesses_mono 4 (t₁ := (qep₁ + 1) + 1) (t₂ := (qep₂ + 1) + 1)
    (by omega)
  have hIco : ∀ a, Finset.Ico a ((qep₁ + 1) + 2) ⊆ Finset.Ico a ((qep₂ + 1) + 2) :=
    fun _ => Finset.Ico_subset_Ico_right (by omega)
  unfold hiddenSaltMixAvgMW; dsimp only
  refine add_le_add (add_le_add (add_le_add (add_le_add
    (Finset.sum_le_sum_of_subset (hIco 2)) (Finset.sum_le_sum_of_subset (hIco 3))) ?_)
    (spuriousStepTerm_mono_qep Z.F encPt Dh q hqep)) ?_
  · exact (Finset.sum_le_sum fun tL _ => Finset.sum_le_sum fun par _ =>
      add_le_add (add_le_add le_rfl (Finset.sum_le_sum_of_subset (hIco _))) le_rfl).trans
        (Finset.sum_le_sum_of_subset hsub)
  · have : (qep₁ : ℝ≥0∞) ≤ qep₂ := Nat.cast_le.mpr hqep; gcongr

private theorem sessionAdvantageMixAvgMW_min_le_clamp
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256) (A : α → SMAdv ℓ) :
    sessionAdvantageMixAvgMW ℓ D C K Dh encPt encT decT (min qep (q + 4)) q δ oa ida idb s A ≤
      sessionAdvantageMixAvgMW ℓ (clampSessionCostedReductionFamily ℓ D)
        C K Dh encPt encT decT qep q δ oa ida idb s A := by
  by_cases hqep : qep ≤ q + 4
  · rw [Nat.min_eq_left hqep]
    unfold sessionAdvantageMixAvgMW; dsimp only
    simp only [clampSessionCostedReductionFamily_of_le ℓ D C K _ _ Dh encPt encT decT _ hqep]
    exact le_rfl
  · have hgt : q + 4 < qep := Nat.lt_of_not_ge hqep
    rw [Nat.min_eq_right (Nat.le_of_lt hgt)]
    let D' : SessionCostedReductionFamily Pt ℓ :=
      fun C' K' idA' idB' Dh' encPt' encT' decT' lam' _ q' =>
        clampSessionCostedReductions (q' + 4) (D C' K' idA' idB' Dh' encPt' encT' decT' lam' (q' + 4) q')
    have hle :
        sessionAdvantageMixAvgMW ℓ D' C K Dh encPt encT decT (q + 4) q δ oa ida idb s A ≤
          sessionAdvantageMixAvgMW ℓ D' C K Dh encPt encT decT qep q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvgMW uniformStartMixAvgBoundMW; dsimp only [D']
      have hauth := fig8MixShortAuthV1MW_mono_qep C K ℓ Dh encPt encT decT (0 : Pt)
        (Nat.le_of_lt hgt) q oa ida idb (fun o => D' C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
        (fun o => refuseCorrB0 (A o))
      have hpriv := fig8MixShortPrivV1MW_mono_qep C K ℓ Dh encPt encT decT (0 : Pt)
        (Nat.le_of_lt hgt) q oa ida idb (fun o => D' C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
        (fun o => refuseCorrB0 (A o))
      have href := refineConst_mono_qep C Dh encPt q δ (Nat.le_of_lt hgt)
      have hhs := hiddenSaltMixAvgMW_mono_qep C K ℓ Dh encPt encT decT (0 : Pt) (Nat.le_of_lt hgt)
        q δ oa ida idb (fun o => D' C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
        (fun o => refuseCorrB0 (A o))
      gcongr
    have heqL :
        sessionAdvantageMixAvgMW ℓ D' C K Dh encPt encT decT (q + 4) q δ oa ida idb s A =
          sessionAdvantageMixAvgMW ℓ D C K Dh encPt encT decT (q + 4) q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvgMW uniformStartMixAvgBoundMW; dsimp only [D']
      simp only [clampSessionCostedReductions_spk, clampSessionCostedReductions_epoch0Red,
        clampSessionCostedReductions_uniformStartRed]
      rw [fig8MixShortAuthV1MW_clampSessionCostedReductions_eq C K ℓ Dh encPt encT decT (0 : Pt)
            le_rfl q oa ida idb (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _,
        fig8MixShortPrivV1MW_clampSessionCostedReductions_eq C K ℓ Dh encPt encT decT (0 : Pt)
            le_rfl q oa ida idb (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _,
        hiddenSaltMixAvgMW_clamp_eq C K ℓ Dh encPt encT decT (0 : Pt) le_rfl q δ oa ida idb
            (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _]
    have heqR :
        sessionAdvantageMixAvgMW ℓ D' C K Dh encPt encT decT qep q δ oa ida idb s A =
          sessionAdvantageMixAvgMW ℓ (clampSessionCostedReductionFamily ℓ D)
            C K Dh encPt encT decT qep q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvgMW; dsimp only [D']
      simp only [clampSessionCostedReductionFamily_of_gt ℓ D C K _ _ Dh encPt encT decT _ hgt]
    rw [← heqL, ← heqR]; exact hle

private theorem hiddenSaltTrackHalted_mix_v1SessionRedsHaltedRaw_le_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (hK_tot : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x)
    (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (B : α → SMAdv ℓ)
    (hqB : ∀ o, MakesAtMostQueries (B o) q) :
    𝒟[oa >>= fun o =>
        hiddenSaltGameTrackHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
          (idsOf (ida o) (idb o)) 0 qep (refuseCorrB0 (B o))] {true} ≤
      hiddenSaltMixAvgMW C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb
        (fun o => v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
        (fun o => refuseCorrB0 (B o)) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let R := fun o => v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  let dfAdv := fun o => (R o).simDeliverForge.eval (fun _ => refuseCorrB0 (B o)) ()
  have hqR : ∀ o, MakesAtMostQueries (refuseCorrB0 (B o)) q := fun o => by
    rw [refuseCorrB0_eq]; exact refuseCorrB0_queries (B o) q (hqB o)
  have hsim : ∀ o, (R o).simDeliverForge =
      simDeliverForgeRedProgHalted (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q :=
    fun _ => by dsimp only [R]; rw [v1SessionRedsHaltedRaw_eq]
  have hq_df := fun o =>
    (hsim o).symm ▸ simDeliverForgeRedProgHalted_makesAtMostQueriesDF C K (ida o) (idb o)
      Dh encPt encT decT 0 qep q (refuseCorrB0 (B o)) (hqR o)
  have hpt : ∀ o,
      𝒟[hiddenSaltGameTrackHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
          (idsOf (ida o) (idb o)) 0 qep (refuseCorrB0 (B o))] {true} ≤
        forgeStage2CellBucketSumPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          qep sameHdrScheme (challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)) +
        spuriousStepTerm C.F encPt Dh q qep + (qep + 1) * (qep + 2) * δ := fun o => by
    have hcell_eq : ∀ tL t,
        forgeGuessedAdvantageCellPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          (qep + 1) sameHdrScheme tL t
          (challSimDF'Paper (2 + 1) (qep + 1)
            (_root_.CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForgeTrackHalted
              (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep
              (B o).refuseCorrB0)) =
        forgeGuessedAdvantageCellPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          (qep + 1) sameHdrScheme tL t (challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)) := fun tL t => by
      dsimp only [dfAdv]; rw [hsim o, ← refuseCorrB0_eq]
      exact (forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
        hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q tL t _ (hqR o) hq32).symm
    have hsum_stage2 :
        forgeStage2CellBucketSumPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          qep sameHdrScheme
          (challSimDF'Paper (2 + 1) (qep + 1)
            (_root_.CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForgeTrackHalted
              (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep
              (B o).refuseCorrB0)) ≤
        forgeStage2CellBucketSumPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          qep sameHdrScheme (challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)) := by
      unfold forgeStage2CellBucketSumPaper
      refine add_le_add (add_le_add ?_ ?_) ?_
      · refine Finset.sum_le_sum fun t ht => le_of_eq ?_
        have ht2 := (Finset.mem_Ico.mp ht).1
        have hc := hcell_eq (some (t - 2)) t
        simpa only [forgeGuessedAdvantageCellPaper, ht2, and_self, ↓reduceIte] using hc
      · refine Finset.sum_le_sum fun t ht => le_of_eq ?_
        have ht3 := (Finset.mem_Ico.mp ht).1
        have hne : ¬(2 ≤ t ∧ (some (t - 3) : Option ℕ) = some (t - 2)) := by
          rintro ⟨_, hEq⟩; have := Option.some.inj hEq; omega
        have hc := hcell_eq (some (t - 3)) t
        simpa only [forgeGuessedAdvantageCellPaper, hne, ht3, and_self, ↓reduceIte] using hc
      · refine Finset.sum_le_sum fun tL _ => Finset.sum_le_sum fun par _ => le_of_eq ?_
        dsimp only [dfAdv]; rw [hsim o, ← refuseCorrB0_eq]
        exact (forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
          hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q tL par _ (hqR o) hq32).symm
    have hlazy := hiddenSaltTermTrackHalted_le_add_spuriousStepTerm_v1_refuseCorrB0_lazy'
      C K hK_tot (ida o) (idb o) Dh encPt encT decT 0 qep q hℓ hDh hX hdec hinj hdum hz hD hq32
      _ δ hδ (B o) (hqB o) (fun InvPQ _ hInv_top =>
        (evalDist_simulateQ_firstNEHalted'_le_sum_cells (paramsV1 C K (ida o) (idb o)) K rfl
          InvPQ hInv_top ℓ Dh hDh encPt encT decT (idsOf (ida o) (idb o)) ⟨rfl, rfl⟩
          hX hinj hdec 0 qep q (B o).refuseCorrB0).trans hsum_stage2)
    rwa [← refuseCorrB0_eq] at hlazy
  rw [evalDist_bind_apply_lintegral]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
    lintegral_const, lintegral_const, evalDist_apply_univ_eq_one, mul_one, mul_one]
  have hmain := forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv_mw
    C K hD hℓ Dh hDh encPt encT decT hinj hdum oa ida idb (0 : Pt) qep q hq32 dfAdv hq_df
    (fun o => by
      dsimp only [dfAdv]; rw [hsim o]
      exact simDeliverForgeRedProgHalted_sendAtomicShortDF hℓ C K (ida o) (idb o) Dh encPt encT
        decT 0 qep q _ (hqR o))
    (fun o => by
      dsimp only [dfAdv]; rw [hsim o]
      exact simDeliverForgeRedProgHalted_guardedSMDFShort hℓ C K (ida o) (idb o) Dh encPt encT
        decT 0 qep q _ (hqR o))
  refine (add_le_add (add_le_add hmain le_rfl) le_rfl).trans_eq ?_
  have hchall : ∀ o, challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o) =
      (v1SessionRedsPaper ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).challSimDF.eval (fun _ => dfAdv o) () :=
    fun o => (v1SessionRedsPaper_challSimDF_eval ℓ hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q
      (dfAdv o) (hq_df o)).symm
  unfold hiddenSaltMixAvgMW; dsimp only [R, dfAdv] at hchall ⊢
  simp only [v1SessionRedsHaltedRaw_eq] at hchall ⊢
  simp only [hchall]

/-- Multi-wire counterpart of `boolBias_gameRTrackHalted_session_mixAvg_dsl_le`: replaces per-slot
`wireOtccaAdvantage` sums with single multi-instance `multiWireOtccaAdvantage` per lookahead mode
(`M3` hoisting). -/
theorem boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le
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
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, MakesAtMostQueries (A o) q) :
    𝒟[oa >>= fun o =>
        Prod.fst <$>
          gameRTrackHalted sampledSessionPqrOf C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvgMW ℓ (v1SessionRedsHaltedClamped (Pt := Pt) ℓ)
        C K Dh encPt encT decT qep q δ oa ida idb s A := by
  let spqr := spqrV1SessionUniformCoins C.F K
  let adm := ratchetKeyAdmissible protoSignalCodec decT encT
  have hinj : Function.Injective encT := fun x y h =>
    Option.some.inj (by rw [← hdec x, ← hdec y, h])
  have hℓ31 : ℓ < 2 ^ 31 := by omega
  have h_clamp := evalDist_mixGameRTrackHalted_min_eq sampledSessionPqrOf C.F K
    (fun o => paramsIdsWithSpqr C spqr (ida o) (idb o)) (fun _ => rfl)
    ℓ 3 qep q s (configRefuseEarlyBobCorr decT encT) oa A hA
  rw [h_clamp]
  set qep_c := min qep (q + 4) with hqep_c
  clear_value qep_c
  let R := fun o => v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q
  have hSpkChain := boolBias_mixSpkTrackHaltedWithSpqr_le_of_support C K hℓ31 Dh hDh encPt encT decT
    hX hdec hz qep_c q oa ida idb s A (fun o x P₁ P₂ => hker (s o) x P₁ P₂) hA
  have hSpkEq :
      (extractPRF C.F encPt).prfAdvantage
          (prefixPrfAvg oa fun o => spkLeakRedTrackHalted K
            (paramsIdsWithSpqr C spqr (ida o) (idb o)) Dh encPt encT decT qep_c (s o) (A o)) =
        (extractPRF C.F encPt).prfAdvantage
          (prefixPrfAvg oa fun o => evalSpkLeakRed (R o).spk.spkLeakRed (s o) (A o)) :=
    (prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _ fun o ho =>
      (spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT
        0 qep_c q hℓ hdec (A o) (hA o ho)).1 (s o)).symm
  have hSpkUEq :
      (extractPRF C.F encPt).prfAdvantage
          (prefixPrfAvg oa fun o => spkLeakRedU (spkLeakRedTrackHalted K)
            (paramsIdsWithSpqr C spqr (ida o) (idb o)) Dh encPt encT decT qep_c (A o)) =
        (extractPRF C.F encPt).prfAdvantage
          (prefixPrfAvg oa fun o => evalSpkLeakRedU (R o).spk.spkLeakRedU
            (fun x => evalSpkLeakRed (R o).spk.spkLeakRed x (A o))) :=
    (prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _ fun o ho =>
      (spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT
        0 qep_c q hℓ hdec (A o) (hA o ho)).2.1).symm
  have hHop2Eq :
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((expandPRG C.F).prgAdvantage (prefixPrgAvg oa fun o =>
            hop2PrgRedKTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ Dh encPt encT
              decT qep_c (s o) j (A o)) +
          (extractPRF C.F encPt).prfAdvantage (prefixPrfAvg oa fun o =>
            hop2PrfRedKTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ Dh encT
              decT qep_c (s o) j (A o)))) =
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((expandPRG C.F).prgAdvantage (prefixPrgAvg oa fun o =>
            evalSpkSwapPrgHybrid ((R o).spk.hop2PrgRedK j) (s o) (A o)) +
          (extractPRF C.F encPt).prfAdvantage (prefixPrfAvg oa fun o =>
            evalSpkSwapPrfHybrid ((R o).spk.hop2PrfRedK j) (s o) (A o)))) := by
    refine Finset.sum_congr rfl fun j hj => congrArg₂ (· + ·) ?_ ?_
    · exact (prgAdvantage_prgAvg_congr_of_support' (expandPRG C.F) oa _ _ fun o ho =>
        (spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT
          0 qep_c q hℓ hdec (A o) (hA o ho)).2.2.1 (s o) j (Finset.mem_range.mp hj)).symm
    · exact (prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _ fun o ho =>
        (spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT
          0 qep_c q hℓ hdec (A o) (hA o ho)).2.2.2 (s o) j (Finset.mem_range.mp hj)).symm
  have hU_bound :
      𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
          (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ)
          3 qep_c (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
        uniformStartMixAvgBoundMW C K ℓ Dh encPt encT decT 0 qep_c q δ oa ida idb R A := by
    obtain ⟨A', hsup, hq'⟩ : ∃ A' : α → SMAdv ℓ,
        (∀ o ∈ support oa, A' o = A o) ∧ (∀ o, MakesAtMostQueries (A' o) q) := by
      classical
      refine ⟨fun o => if o ∈ support oa then A o else (pure false : OracleComp _ Bool),
        fun o ho => by simp [ho], fun o => ?_⟩
      dsimp only; split_ifs with ho
      · exact hA o ho
      · unfold MakesAtMostQueries; simp
    let AR' := fun o => refuseCorrB0 (A' o)
    have hqR : ∀ o, MakesAtMostQueries (AR' o) q := fun o => by
      dsimp only [AR']; rw [refuseCorrB0_eq]; exact refuseCorrB0_queries (A' o) q (hq' o)
    have hUE := fun o => uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K
      (ida o) (idb o) Dh encPt encT decT (0 : Pt) qep_c q hℓ (AR' o) (hqR o)
    have hSim := fun o => simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K
      (ida o) (idb o) Dh encPt encT decT (0 : Pt) qep_c q
    have hfig8 : ∀ o, (R o).fig8 =
        (v1SessionReds ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).fig8 := fun o => by
      dsimp only [R]; rw [v1SessionRedsHaltedRaw_eq]
      exact (v1SessionRedsPaper_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans
        (v1SessionReds_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm
    have hfs : ∀ o, (R o).fs =
        (v1SessionReds ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).fs := fun o => by
      dsimp only [R]; rw [v1SessionRedsHaltedRaw_eq]
      exact (v1SessionRedsPaper_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans
        (v1SessionReds_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm
    have hU := boolBias_mixUTrackHaltedWithSpqr_le C K spqr encPt (0 : Pt) encT decT qep_c
      oa ida idb A'
    have hRefEq : ∀ o, (A' o).refuseCorrB0 = AR' o := fun o => (refuseCorrB0_eq (A' o)).symm
    simp_rw [hRefEq] at hU
    have hUsEq : (CryptoVerification.E2E.Signed.prgAvg oa fun o =>
          uniformStartDistinguisherTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ
            (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) qep_c (AR' o)) =
        prefixPrgAvg oa fun o rc => (R o).uniformStartRed.eval (fun _ => AR' o) rc :=
      funext fun rc => congrArg (oa >>= ·) (funext fun o => (hUE o rc).1.symm)
    rw [hUsEq] at hU
    have hR := boolBias_mixRTrackHalted_le_v1 C K hK hℓ Dh hDh encPt encT decT
      hX hdec hD hinj hdum hz (0 : Pt) qep_c q hq32 δ hδ oa ida idb AR' hqR
    have h1 := boolBias_mixFig8_of_simFig8_le_fig8MixShortV1MW C K hD hℓ Dh hDh encPt encT decT
      hinj hdum (0 : Pt) qep_c q (by omega) oa ida idb R
      (fun o B => libsignalToModularSchemeSimHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt
        encT decT (idsOf (ida o) (idb o)) 0 qep_c B)
      (fun o B => simCNoneWinEventHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
        (idsOf (ida o) (idb o)) 0 qep_c B)
      AR' hqR hSim hfig8 hfs
    have h2 := evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1MW C K hD hℓ Dh hDh encPt encT decT
      hinj hdum (0 : Pt) qep_c q (by omega) oa ida idb R
      (fun o B => libsignalToModularSchemeSimHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt
        encT decT (idsOf (ida o) (idb o)) 0 qep_c B)
      (fun o B => simCNoneWinEventHalted (paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
        (idsOf (ida o) (idb o)) 0 qep_c B)
      AR' hqR hSim hfig8 hfs
    have h3 := evalDist_mixEps0TrackHalted_le_v1 C K hℓ Dh encPt encT decT hX hdec hinj hdum
      (0 : Pt) qep_c q oa ida idb AR' hqR
    have hEps0Eq : (CryptoVerification.E2E.Signed.prgAvg oa fun o =>
          epoch0DistinguisherTrackHalted (paramsV1 C K (ida o) (idb o)) K ℓ adm qep_c (AR' o)) =
        prefixPrgAvg oa fun o rc => (R o).epoch0Red.eval (fun _ => AR' o) rc :=
      funext fun rc => congrArg (oa >>= ·) (funext fun o => (hUE o rc).2.symm)
    rw [hEps0Eq] at h3
    have h4 := hiddenSaltTrackHalted_mix_v1SessionRedsHaltedRaw_le_mw ℓ C K hK hD hℓ Dh hDh
      encPt encT decT hX hdec hinj hdum hz qep_c q hq32 δ hδ oa ida idb A' hq'
    have hle : 𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
          (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ)
          3 qep_c (configRefuseEarlyBobCorr decT encT) (A' o)].boolBias ≤
        uniformStartMixAvgBoundMW C K ℓ Dh encPt encT decT 0 qep_c q δ oa ida idb R A' := by
      refine hU.trans ((add_le_add hR le_rfl).trans ?_)
      rw [mul_add, mul_add, mul_add]
      refine (add_le_add (add_le_add h1 (add_le_add le_rfl (add_le_add
        (add_le_add h2 (mul_le_mul_right h3 2)) (mul_le_mul_right h4 2)))) le_rfl).trans_eq ?_
      unfold uniformStartMixAvgBoundMW; ring
    have hg : 𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
          (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ)
          3 qep_c (configRefuseEarlyBobCorr decT encT) (A' o)] =
        𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOfSessionU C.F K
          (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ)
          3 qep_c (configRefuseEarlyBobCorr decT encT) (A o)] :=
      OracleComp.evalDist_bind_congr_of_support oa _ _ fun o ho => by rw [hsup o ho]
    rwa [hg, uniformStartMixAvgBoundMW_congr_of_support C K ℓ Dh encPt encT decT 0 qep_c q δ
      oa ida idb R _ _ hsup] at hle
  have hStep : 𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ (s o))
        3 qep_c (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvgMW ℓ (v1SessionRedsHaltedRaw (Pt := Pt) ℓ)
        C K Dh encPt encT decT qep_c q δ oa ida idb s A := by
    dsimp only [E2E.HaltedSpkDefs.hop2TermAvgTrackHaltedWithSpqr] at hSpkChain
    erw [hSpkEq, hSpkUEq, hHop2Eq] at hSpkChain
    exact hSpkChain.trans (add_le_add (add_le_add (add_le_add hU_bound le_rfl) le_rfl) le_rfl)
  refine hStep.trans ?_
  rw [hqep_c, v1SessionRedsHaltedClamped_eq]
  exact sessionAdvantageMixAvgMW_min_le_clamp ℓ (v1SessionRedsHaltedRaw ℓ)
    C K Dh encPt encT decT qep q δ oa ida idb s A

end Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix
