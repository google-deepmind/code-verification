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
# Mixture-Averaged Tracker-Halted Session Bound (`HeadlineSessionMix`, SC5)

Untrusted, proofs only. Proves `boolBias_gameRTrackHalted_session_mixAvg_dsl_le`, placing
`prefixAdvAvg oa` and `fsAeadAuthMixtureCompBound` inside every `DeliverForge` leaf advantage.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (lintegral_add_left lintegral_const lintegral_mono)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.LibsignalSM (Fig8Adv)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement (eps0IdealUnit)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.Ratchet (extractPRF rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart X25519RealizesDh
  configR1OnCurve dummyKey lChainPRG lFig8 lSaltPRF32 lWire libsignalSessionScheme
  ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg spuriousStepTerm)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv FsCostedReds evalTwoStage1 multiSlotAdvAuthCosted
  pubToADCosted)
open CryptoVerification.LibsignalSession.HeadlineV1 (GuardedSMDFShort SendMsgsOkDF)
open CryptoVerification.E2E (Bytes DhKerUniform Encaps1Total
  SessionCostedReductionFamily SessionCostedReductions SimFig8CostedEvalAgreesGen
  SpkCostedEvalAgreesGen UniformEpoch0CostedEvalAgreesGen
  boolBias_mixFig8_of_simFig8_le_fig8MixShortV1 boolBias_mixRTrackHalted_le_v1
  ckaAdvantage_prefixAdvAvg_congr_of_support configRefuseEarlyBobCorr epoch0ChainForgeryTerm
  evalDist_mixGameRTrackHalted_min_eq evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1
  evalSpkLeakRed evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid fig8MixShortAuthV1
  fig8MixShortAuthV1_congr_of_support fig8MixShortPrivV1 fig8MixShortPrivV1_congr_of_support
  forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
  forgeStage2CellBucketSumPaper forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv
  fsAeadAuthMixtureCompBound hop2CreateCollTerm idsOf paramsIdsWithSpqr prefixAdvAvg prefixPrfAvg
  prefixPrgAvg prfAdvantage_prefixPrfAvg_congr_of_support
  prgAdvantage_prefixPrgAvg_congr_of_support prngAdvantage_prefixAdvAvg_congr_of_support
  refuseCorrB0_eq sessionSchemeFixedSpk sessionSchemeU
  simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw
  spkSwapCreationPointHitTerm spkSwapHiddenScalarGuessTerm spkSwapHybridCount
  spkSwapSpuriousStepTerm uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw v1SessionReds
  v1SessionRedsHaltedClamped v1SessionRedsHaltedRaw v1SessionRedsPaper
  v1SessionRedsPaper_challSimDF_eval v1SessionRedsPaper_fig8 v1SessionRedsPaper_fs
  v1SessionReds_fig8 v1SessionReds_fs wireOtccaAdvantage_prefixWireAvg_congr_of_support)

local instance instInhabitedOfZeroHeadlineSessionMix {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩

private abbrev SMAdv (ℓ : ℕ) :=
  _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes

/-! ## 1. Mixture-averaged `hiddenSaltMixAvg` and `sessionAdvantageMixAvg` -/

/-- Mixture-averaged `DeliverForge` (`hiddenSalt`) bound over `SessionCostedReductions`, placing
`prefixAdvAvg oa` and `fsAeadAuthMixtureCompBound` inside each leaf advantage (matching
`AbstractBoundCollapse.hiddenSaltMixAvgG` on `dslMaps` by `rfl`). -/
@[expose] noncomputable def hiddenSaltMixAvg {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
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
          fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 3)
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
        _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka_u tL par).eval (fun _ => challAdvDF o) ()) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (_root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) +
            (∑ j ∈ Finset.range q,
              fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
                (fun stage la o =>
                  ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())))) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- Mixture-averaged `uniformStartMixtureBound` replacing `hiddenSaltMixtureBound` with
`hiddenSaltMixAvg`. -/
@[expose] noncomputable def uniformStartMixAvgBound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  2 * fig8MixShortAuthV1 Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
    + fig8MixShortPrivV1 Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
    + 2 * CryptoVerification.E2E.refineConst Z Dh encPt q qep δ
    + 2 * ((rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prefixPrgAvg oa fun o => fun rc =>
            (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)) rc)
        + q * eps0IdealUnit Z.F)
    + 2 * hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
    + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
        (prefixPrgAvg oa fun o => fun rc =>
          (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)) rc)

/-- Mixture-averaged `sessionAdvantageBound` replacing `hiddenSaltMixtureBound` with
`hiddenSaltMixAvg` (matching `AbstractBoundCollapse.sessionAdvantageMixAvgG` on `dslMaps` by
`rfl`). -/
@[expose] noncomputable def sessionAdvantageMixAvg {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let R := fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  let Rspk := fun o => (R o).spk
  uniformStartMixAvgBound C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R A
    + 2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          evalSpkLeakRed (Rspk o).spkLeakRed (s o) (A o)))
    + 2 * (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          CryptoVerification.E2E.evalSpkLeakRedU (Rspk o).spkLeakRedU
            (fun x => evalSpkLeakRed (Rspk o).spkLeakRed x (A o))))
    + 2 * (epoch0ChainForgeryTerm C.F q
        + (∑ j ∈ Finset.range spkSwapHybridCount,
            ((_root_.CryptoGames.Ratchet.expandPRG C.F).prgAdvantage
                (prefixPrgAvg oa (fun o =>
                  evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o)))
              + (extractPRF C.F encPt).prfAdvantage
                (prefixPrfAvg oa (fun o =>
                  evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o)))))
        + hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
          spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

/-! ## 2. Congruence, monotonicity, and opaque-family composition helpers -/

section Helpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
variable (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
variable (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
variable (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
variable (oa : ProbComp α) (ida idb : α → IdentityKey)

omit [Zero Pt] [SampleableType Pt] in
private theorem fsAuthMixComp_congr_support_hs {idOf : α → Party → IdentityKey} (qR : ℕ)
    (R : ∀ o, FsCostedReds Z protoSignalCodec ℓ encT (idOf o))
    (A₁ A₂ : Bool → Bool → α → FsAdv Pt ℓ) (hA : ∀ stage la, ∀ o ∈ support oa, A₁ stage la o = A₂ stage la o) :
    fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR R A₁ =
      fsAeadAuthMixtureCompBound Z protoSignalCodec ℓ oa qR R A₂ := by
  unfold fsAeadAuthMixtureCompBound
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only; set m := _root_.CryptoGames.FSAEAD.Thm5.slotToHybridHopIndex qR j
  set la := _root_.CryptoGames.FSAEAD.Thm5.isLookaheadHop m
  rw [prgAdvantage_prefixPrgAvg_congr_of_support (lChainPRG Z.F (m / 2)) oa _ _ (fun o ho => by rw [hA false la o ho]),
    prfAdvantage_prefixPrfAvg_congr_of_support (lSaltPRF32 Z.F) oa _ _ (fun o ho => by rw [hA false la o ho]),
    wireOtccaAdvantage_prefixWireAvg_congr_of_support (lWire Z protoSignalCodec ℓ) oa _ _ (fun o ho => by rw [hA true la o ho])]

private theorem hiddenSaltMixAvg_congr_of_support
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → SMAdv ℓ) (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₁ =
      hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₂ := by
  unfold hiddenSaltMixAvg; dsimp only
  refine congrArg (· + _) (congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_))
  · refine Finset.sum_congr rfl fun t _ => congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (ckaAdvantage_prefixAdvAvg_congr_of_support _ _ _ oa _ _ fun o ho => by rw [hA o ho])
      (prngAdvantage_prefixAdvAvg_congr_of_support _ oa _ _ fun o ho => by rw [hA o ho]))
      (Finset.sum_congr rfl fun _ _ => fsAuthMixComp_congr_support_hs Z ℓ encT oa _ (fun o => (R o).fs) _ _ fun _ _ o ho => by rw [hA o ho]))
  · refine Finset.sum_congr rfl fun t _ => congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (ckaAdvantage_prefixAdvAvg_congr_of_support _ _ _ oa _ _ fun o ho => by rw [hA o ho])
      (prngAdvantage_prefixAdvAvg_congr_of_support _ oa _ _ fun o ho => by rw [hA o ho]))
      (Finset.sum_congr rfl fun _ _ => fsAuthMixComp_congr_support_hs Z ℓ encT oa _ (fun o => (R o).fs) _ _ fun _ _ o ho => by rw [hA o ho]))
  · refine Finset.sum_congr rfl fun tL _ => Finset.sum_congr rfl fun par _ =>
      congrArg (· + _) (congrArg₂ (· + ·)
        (ckaAdvantage_prefixAdvAvg_congr_of_support _ _ _ oa _ _ fun o ho => by rw [hA o ho])
        (Finset.sum_congr rfl fun _ _ => congrArg₂ (· + ·)
          (prngAdvantage_prefixAdvAvg_congr_of_support _ oa _ _ fun o ho => by rw [hA o ho])
          (Finset.sum_congr rfl fun _ _ => fsAuthMixComp_congr_support_hs Z ℓ encT oa _ (fun o => (R o).fs) _ _ fun _ _ o ho => by rw [hA o ho])))

private theorem uniformStartMixAvgBound_congr_of_support
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → SMAdv ℓ) (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    uniformStartMixAvgBound Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₁ =
      uniformStartMixAvgBound Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₂ := by
  unfold uniformStartMixAvgBound
  have he := prgAdvantage_prefixPrgAvg_congr_of_support (rootKdfAsPrg Z.F (encPt lam)) oa
    (fun o rc => (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o)) rc)
    (fun o rc => (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o)) rc)
    (fun o ho => by rw [hA o ho])
  have hu := prgAdvantage_prefixPrgAvg_congr_of_support (rootKdfAsPrg Z.F (encPt lam)) oa
    (fun o rc => (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o)) rc)
    (fun o rc => (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o)) rc)
    (fun o ho => by rw [hA o ho])
  rw [fig8MixShortAuthV1_congr_of_support Z K ℓ Dh encPt encT decT lam qep q oa ida idb R _ _ (fun o ho => by rw [hA o ho]),
    fig8MixShortPrivV1_congr_of_support Z K ℓ Dh encPt encT decT lam qep q oa ida idb R _ _ (fun o ho => by rw [hA o ho]),
    he, hiddenSaltMixAvg_congr_of_support Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R _ _ (fun o ho => by rw [hA o ho]), hu]

private theorem hiddenSaltMixAvg_congr_reds
    (R₁ R₂ : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam) (A : α → SMAdv ℓ)
    (hfs : ∀ o, (R₁ o).fs = (R₂ o).fs) (hsimDF : ∀ o, (R₁ o).simDeliverForge = (R₂ o).simDeliverForge)
    (hchallDF : ∀ o, (R₁ o).challSimDF = (R₂ o).challSimDF)
    (hbCka : ∀ o {t}, t < (qep + 1) + 2 → ∀ tL, (R₁ o).B_cka tL t = (R₂ o).B_cka tL t)
    (hbPrng : ∀ o {t}, t < (qep + 1) + 2 → ∀ tL, (R₁ o).B_prng tL t = (R₂ o).B_prng tL t)
    (hbFs : ∀ o {t}, t < (qep + 1) + 2 → ∀ stage la j tL, (R₁ o).B_fs stage la j tL t = (R₂ o).B_fs stage la j tL t)
    (hbCkaU : ∀ o {tL}, tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1) → ∀ par, (R₁ o).B_cka_u tL par = (R₂ o).B_cka_u tL par)
    (hbPrngU : ∀ o {tL}, tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1) → ∀ {t}, t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2) → ∀ par, (R₁ o).B_prng_u tL par t = (R₂ o).B_prng_u tL par t)
    (hbFsU : ∀ o {tL}, tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1) → ∀ {t}, t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2) → ∀ stage la j par, (R₁ o).B_fs_u stage la j tL par t = (R₂ o).B_fs_u stage la j tL par t) :
    hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R₁ A =
      hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R₂ A := by
  unfold hiddenSaltMixAvg; dsimp only
  refine congrArg (· + _) (congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_))
  · refine Finset.sum_congr rfl fun t ht => ?_; have hlt := (Finset.mem_Ico.mp ht).2
    simp only [hfs, hsimDF, hchallDF, fun o tL => hbCka o hlt tL, fun o tL => hbPrng o hlt tL, fun o stage la j tL => hbFs o hlt stage la j tL]
  · refine Finset.sum_congr rfl fun t ht => ?_; have hlt := (Finset.mem_Ico.mp ht).2
    simp only [hfs, hsimDF, hchallDF, fun o tL => hbCka o hlt tL, fun o tL => hbPrng o hlt tL, fun o stage la j tL => hbFs o hlt stage la j tL]
  · refine Finset.sum_congr rfl fun tL htL => Finset.sum_congr rfl fun par _ =>
      congrArg (· + _) (congrArg₂ (· + ·) (by simp only [hsimDF, hchallDF, fun o => hbCkaU o htL par])
        (Finset.sum_congr rfl fun t ht => by simp only [hfs, hsimDF, hchallDF, fun o => hbPrngU o htL ht par, fun o stage la j => hbFsU o htL ht stage la j par]))

private theorem hiddenSaltMixAvg_clamp_eq {qep₁ qep_c : ℕ} (hqep : qep₁ ≤ qep_c)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam) (A : α → SMAdv ℓ) :
    hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep₁ q δ oa ida idb
        (fun o => Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions qep_c (R o)) A =
      hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep₁ q δ oa ida idb R A := by
  have hsub := Computational.Proofs.SpecLemmas.Session.StatementComposed.admissibleLastLeakGuesses_mono
    4 (t₁ := (qep₁ + 1) + 1) (t₂ := (qep_c + 1) + 1) (by omega)
  have hIco : ∀ tL, Finset.Ico (healEpoch tL) ((qep₁ + 1) + 2) ⊆ Finset.Ico (healEpoch tL) ((qep_c + 1) + 2) :=
    fun _ => Finset.Ico_subset_Ico_right (by omega)
  exact hiddenSaltMixAvg_congr_reds Z K ℓ Dh encPt encT decT lam qep₁ q δ oa ida idb _ R A
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun o _ ht tL => Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_cka_of_lt qep_c (R o) (by omega) tL)
    (fun o _ ht tL => Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_prng_of_lt qep_c (R o) (by omega) tL)
    (fun o _ ht stage la j tL => Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_fs_of_lt qep_c (R o) (by omega) stage la j tL)
    (fun o _ htL par => Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_cka_u_of_mem qep_c (R o) (hsub htL) par)
    (fun o _ htL _ ht par => Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_prng_u_of_mem qep_c (R o) (hsub htL) (hIco _ ht) par)
    (fun o _ htL _ ht stage la j par => Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_fs_u_of_mem qep_c (R o) (hsub htL) (hIco _ ht) stage la j par)

private theorem hiddenSaltMixAvg_mono_qep {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam) (A : α → SMAdv ℓ) :
    hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep₁ q δ oa ida idb R A ≤
      hiddenSaltMixAvg Z K ℓ Dh encPt encT decT lam qep₂ q δ oa ida idb R A := by
  unfold hiddenSaltMixAvg; dsimp only
  have hsub := Computational.Proofs.SpecLemmas.Session.StatementComposed.admissibleLastLeakGuesses_mono
    4 (t₁ := (qep₁ + 1) + 1) (t₂ := (qep₂ + 1) + 1) (by omega)
  have hsp := Computational.Proofs.SessionCostedHalt.spuriousStepTerm_mono_qep Z.F encPt Dh q hqep
  have hqepR : (qep₁ : ℝ≥0∞) ≤ (qep₂ : ℝ≥0∞) := Nat.cast_le.mpr hqep
  refine add_le_add (add_le_add (add_le_add (add_le_add
    (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega)))
    (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))))
    ((Finset.sum_le_sum fun tL _ => Finset.sum_le_sum fun _ _ =>
      add_le_add (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega)))) le_rfl).trans
      (Finset.sum_le_sum_of_subset hsub))) hsp) (by gcongr)

private theorem sessionAdvantageMixAvg_min_le_clamp (D : SessionCostedReductionFamily Pt ℓ) (s : α → BitVec 256) (A : α → SMAdv ℓ) :
    sessionAdvantageMixAvg ℓ D Z K Dh encPt encT decT (min qep (q + 4)) q δ oa ida idb s A ≤
      sessionAdvantageMixAvg ℓ (Computational.Proofs.SessionCostedHalt.clampSessionCostedReductionFamily ℓ D)
        Z K Dh encPt encT decT qep q δ oa ida idb s A := by
  by_cases hqep : qep ≤ q + 4
  · rw [Nat.min_eq_left hqep]; unfold sessionAdvantageMixAvg; dsimp only
    simp only [Computational.Proofs.SessionCostedHalt.clampSessionCostedReductionFamily_of_le ℓ D Z K _ _ Dh encPt encT decT _ hqep]
    exact le_rfl
  · have hgt : q + 4 < qep := Nat.lt_of_not_ge hqep; rw [Nat.min_eq_right (Nat.le_of_lt hgt)]
    let D' : SessionCostedReductionFamily Pt ℓ := fun C' K' idA' idB' Dh' encPt' encT' decT' lam' _ q' =>
      Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions (q' + 4) (D C' K' idA' idB' Dh' encPt' encT' decT' lam' (q' + 4) q')
    have hle : sessionAdvantageMixAvg ℓ D' Z K Dh encPt encT decT (q + 4) q δ oa ida idb s A ≤
        sessionAdvantageMixAvg ℓ D' Z K Dh encPt encT decT qep q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvg uniformStartMixAvgBound; dsimp only [D']
      have hauth := Computational.Proofs.SessionCostedHalt.fig8MixShortAuthV1_mono_qep Z K ℓ Dh encPt encT decT (0 : Pt) (Nat.le_of_lt hgt) q oa ida idb (fun o => D' Z K (ida o) (idb o) Dh encPt encT decT 0 qep q) (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
      have hpriv := Computational.Proofs.SessionCostedHalt.fig8MixShortPrivV1_mono_qep Z K ℓ Dh encPt encT decT (0 : Pt) (Nat.le_of_lt hgt) q oa ida idb (fun o => D' Z K (ida o) (idb o) Dh encPt encT decT 0 qep q) (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
      have href := Computational.Proofs.SessionCostedHalt.refineConst_mono_qep Z Dh encPt q δ (Nat.le_of_lt hgt)
      have hhs := hiddenSaltMixAvg_mono_qep Z K ℓ Dh encPt encT decT (0 : Pt) q δ oa ida idb (Nat.le_of_lt hgt) (fun o => D' Z K (ida o) (idb o) Dh encPt encT decT 0 qep q) (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
      gcongr
    have heqL : sessionAdvantageMixAvg ℓ D' Z K Dh encPt encT decT (q + 4) q δ oa ida idb s A =
        sessionAdvantageMixAvg ℓ D Z K Dh encPt encT decT (q + 4) q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvg uniformStartMixAvgBound; dsimp only [D']
      simp only [Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_spk,
        Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_epoch0Red,
        Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_uniformStartRed]
      rw [Computational.Proofs.SessionCostedHalt.fig8MixShortAuthV1_clampSessionCostedReductions_eq Z K ℓ Dh encPt encT decT (0 : Pt) le_rfl q oa ida idb (fun o => D Z K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _,
        Computational.Proofs.SessionCostedHalt.fig8MixShortPrivV1_clampSessionCostedReductions_eq Z K ℓ Dh encPt encT decT (0 : Pt) le_rfl q oa ida idb (fun o => D Z K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _,
        hiddenSaltMixAvg_clamp_eq Z K ℓ Dh encPt encT decT (0 : Pt) q δ oa ida idb le_rfl (fun o => D Z K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _]
    have heqR : sessionAdvantageMixAvg ℓ D' Z K Dh encPt encT decT qep q δ oa ida idb s A =
        sessionAdvantageMixAvg ℓ (Computational.Proofs.SessionCostedHalt.clampSessionCostedReductionFamily ℓ D) Z K Dh encPt encT decT qep q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvg; dsimp only [D']
      simp only [Computational.Proofs.SessionCostedHalt.clampSessionCostedReductionFamily_of_gt ℓ D Z K _ _ Dh encPt encT decT _ hgt]
    rwa [heqL, heqR] at hle

private theorem boolBias_mixSpkGen_le_sessionAdvantageMixAvg
    (hD : ∀ k x, Z.D k (Z.E k x) = x) (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes)
    (hdec : ∀ T, decT (encT T) = some T) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (D : SessionCostedReductionFamily Pt ℓ) (s : α → BitVec 256)
    (gameFixedSpk gameU gameR : α → SMAdv ℓ → ProbComp Bool)
    (spkLeakT : α → BitVec 256 → SMAdv ℓ → _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (spkLeakUT : α → SMAdv ℓ → _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (hop2PrgT : α → BitVec 256 → ℕ → SMAdv ℓ → _root_.PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (hop2PrfT : α → BitVec 256 → ℕ → SMAdv ℓ → _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (uniformStartT epoch0T : α → SMAdv ℓ → (_root_.CryptoGames.Ratchet.RootKey × BitVec 256) → ProbComp Bool)
    (simT : α → SMAdv ℓ → Fig8Adv Pt ℓ) (winT eps0Game hidGame : α → SMAdv ℓ → ProbComp Bool)
    (A : α → SMAdv ℓ) (hq : ∀ o ∈ support oa, _root_.CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hSpkChain : 𝒟[oa >>= fun o => gameFixedSpk o (A o)].boolBias ≤
      𝒟[oa >>= fun o => gameU o (A o)].boolBias +
        2 * (extractPRF Z.F encPt).prfAdvantage (prefixPrfAvg oa (fun o => spkLeakT o (s o) (A o))) +
        2 * (extractPRF Z.F encPt).prfAdvantage (prefixPrfAvg oa (fun o => spkLeakUT o (A o))) +
        2 * (epoch0ChainForgeryTerm Z.F q +
          (∑ j ∈ Finset.range spkSwapHybridCount,
            ((_root_.CryptoGames.Ratchet.expandPRG Z.F).prgAdvantage (prefixPrgAvg oa (fun o => hop2PrgT o (s o) j (A o))) +
              (extractPRF Z.F encPt).prfAdvantage (prefixPrfAvg oa (fun o => hop2PrfT o (s o) j (A o))))) +
          hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm Z.F q +
          spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q))
    (hspk : ∀ o ∈ support oa, SpkCostedEvalAgreesGen Z K ℓ Dh encPt encT decT 0 q (spkLeakT o) (spkLeakUT o) (hop2PrgT o) (hop2PrfT o) (D Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).spk)
    (hUR : ∀ B : α → SMAdv ℓ, (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => gameU o (B o)].boolBias ≤
        𝒟[oa >>= fun o => gameR o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))].boolBias +
          2 * (rootKdfAsPrg Z.F (encPt 0)).prgAdvantage (prefixPrgAvg oa fun o rc => uniformStartT o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) rc))
    (hRSim : ∀ B : α → SMAdv ℓ, (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => gameR o (B o)].boolBias ≤
        𝒟[oa >>= fun o => _root_.CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0) 3 (qep + 1) _root_.CryptoGames.SM.Config.h1 (simT o (B o))].boolBias +
          2 * (CryptoVerification.E2E.refineConst Z Dh encPt q qep δ +
            (𝒟[oa >>= fun o => winT o (B o)] {true} + 𝒟[oa >>= fun o => eps0Game o (B o)] {true} + 𝒟[oa >>= fun o => hidGame o (B o)] {true})))
    (hEps0 : ∀ B : α → SMAdv ℓ, (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => eps0Game o (B o)] {true} ≤ (rootKdfAsPrg Z.F (encPt 0)).prgAdvantage (prefixPrgAvg oa fun o rc => epoch0T o (B o) rc) + q * eps0IdealUnit Z.F)
    (hHid : ∀ B : α → SMAdv ℓ, (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => hidGame o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))] {true} ≤
        hiddenSaltMixAvg Z K ℓ Dh encPt encT decT 0 qep q δ oa ida idb (fun o => D Z K (ida o) (idb o) Dh encPt encT decT 0 qep q) (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)))
    (hUE : ∀ o, UniformEpoch0CostedEvalAgreesGen Z K (ida o) (idb o) ℓ Dh encPt encT decT 0 q (uniformStartT o) (epoch0T o) (D Z K (ida o) (idb o) Dh encPt encT decT 0 qep q))
    (hSim : ∀ o, SimFig8CostedEvalAgreesGen Z K (ida o) (idb o) ℓ Dh encPt encT decT 0 qep q (simT o) (winT o) (D Z K (ida o) (idb o) Dh encPt encT decT 0 qep q))
    (hfig8 : ∀ o, (D Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).fig8 = (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).fig8)
    (hfs : ∀ o, (D Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).fs = (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).fs) :
    𝒟[oa >>= fun o => gameFixedSpk o (A o)].boolBias ≤
      sessionAdvantageMixAvg ℓ D Z K Dh encPt encT decT qep q δ oa ida idb s A := by
  let _ : MeasurableSpace α := ⊤
  let R := fun o => D Z K (ida o) (idb o) Dh encPt encT decT 0 qep q
  have hU : 𝒟[oa >>= fun o => gameU o (A o)].boolBias ≤ uniformStartMixAvgBound Z K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R A := by
    classical
    let A' : α → SMAdv ℓ := fun o => if o ∈ support oa then A o else
      (pure false : OracleComp (unifSpec + _root_.CryptoGames.SM.spec (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) Bool)
    have hsup : ∀ o ∈ support oa, A' o = A o := fun o ho => by dsimp only [A']; rw [ite_eq_left ho]
    have hq' : ∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (A' o) q := fun o => by
      dsimp only [A']; split_ifs with ho; exact hq o ho; unfold _root_.CryptoGames.SM.MakesAtMostQueries; simp
    have hqR : ∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) q := fun o => by
      rw [refuseCorrB0_eq]; exact CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0_queries (A' o) q (hq' o)
    have hU0 := hUR A' hq'
    rw [show (prefixPrgAvg oa fun o rc => uniformStartT o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) rc) =
        prefixPrgAvg oa fun o rc => (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) rc by
      funext rc; unfold prefixPrgAvg; congr 1; funext o; exact ((hUE o hℓ _ (hqR o) rc).1).symm] at hU0
    have hR := hRSim (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) hqR
    have h1 := boolBias_mixFig8_of_simFig8_le_fig8MixShortV1 Z K hD hℓ Dh hDh encPt encT decT hinj hdum (0 : Pt) qep q (by omega) oa ida idb R simT winT _ hqR hSim hfig8 hfs
    have h2 := evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1 Z K hD hℓ Dh hDh encPt encT decT hinj hdum (0 : Pt) qep q (by omega) oa ida idb R simT winT _ hqR hSim hfig8 hfs
    have h3 := hEps0 (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) hqR
    rw [show (prefixPrgAvg oa fun o rc => epoch0T o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) rc) =
        prefixPrgAvg oa fun o rc => (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) rc by
      funext rc; unfold prefixPrgAvg; congr 1; funext o; exact ((hUE o hℓ _ (hqR o) rc).2).symm] at h3
    have hle : 𝒟[oa >>= fun o => gameU o (A' o)].boolBias ≤ uniformStartMixAvgBound Z K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R A' := by
      refine hU0.trans ((add_le_add hR le_rfl).trans ?_); rw [mul_add, mul_add, mul_add]
      refine (add_le_add (add_le_add h1 (add_le_add le_rfl (add_le_add (add_le_add h2 (mul_le_mul_right h3 2)) (mul_le_mul_right (hHid A' hq') 2)))) le_rfl).trans_eq ?_
      unfold uniformStartMixAvgBound; ring
    rw [OracleComp.evalDist_bind_congr_of_support oa _ _ (fun o ho => by rw [hsup o ho]),
      uniformStartMixAvgBound_congr_of_support Z K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R _ _ hsup] at hle
    exact hle
  have heq : sessionAdvantageMixAvg ℓ D Z K Dh encPt encT decT qep q δ oa ida idb s A =
      uniformStartMixAvgBound Z K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R A +
        2 * (extractPRF Z.F encPt).prfAdvantage (prefixPrfAvg oa (fun o => spkLeakT o (s o) (A o))) +
        2 * (extractPRF Z.F encPt).prfAdvantage (prefixPrfAvg oa (fun o => spkLeakUT o (A o))) +
        2 * (epoch0ChainForgeryTerm Z.F q +
          (∑ j ∈ Finset.range spkSwapHybridCount,
            ((_root_.CryptoGames.Ratchet.expandPRG Z.F).prgAdvantage (prefixPrgAvg oa (fun o => hop2PrgT o (s o) j (A o))) +
              (extractPRF Z.F encPt).prfAdvantage (prefixPrfAvg oa (fun o => hop2PrfT o (s o) j (A o))))) +
          hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm Z.F q +
          spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q) := by
    unfold sessionAdvantageMixAvg; dsimp only
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (congrArg (2 * ·) (CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF Z.F encPt) oa _ _ (fun o ho => (hspk o ho hℓ hdec (A o) (hq o ho)).1 (s o)))))
      (congrArg (2 * ·) (CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF Z.F encPt) oa _ _ (fun o ho => (hspk o ho hℓ hdec (A o) (hq o ho)).2.1))))
      (congrArg (2 * ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
        (Finset.sum_congr rfl fun j hj => congrArg₂ (· + ·)
          (CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' (_root_.CryptoGames.Ratchet.expandPRG Z.F) oa _ _ (fun o ho => (hspk o ho hℓ hdec (A o) (hq o ho)).2.2.1 (s o) j (Finset.mem_range.mp hj)))
          (CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF Z.F encPt) oa _ _ (fun o ho => (hspk o ho hℓ hdec (A o) (hq o ho)).2.2.2 (s o) j (Finset.mem_range.mp hj)))))
        rfl) rfl) rfl) rfl))
  exact (hSpkChain.trans (add_le_add (add_le_add (add_le_add hU le_rfl) le_rfl) le_rfl)).trans_eq heq.symm

private theorem hiddenSaltTermTrackHalted_mix_le_hiddenSaltMixAvg_of_dfReds
    (hK_tot : Encaps1Total K) (hD : ∀ k x, Z.D k (Z.E k x) = x) (hℓ : ℓ < 10 ^ 6) (hDh : Dh.Commutes)
    (hX : X25519RealizesDh Z Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT 0)
    (B : α → SMAdv ℓ) (hqB : ∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q)
    (hq_df : ∀ o, _root_.CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF
      ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()) q)
    (hsh_df : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × _root_.CryptoGames.CBC.Plain ℓ =>
      Computational.Proofs.ReductionDsl.Fig8Atomic.atomicShortPubB m.1)
      ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()))
    (hg_df : ∀ o, GuardedSMDFShort ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()))
    (hcell_le : ∀ o, ∀ t < (qep + 1) + 2, ∀ tL,
      _root_.CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0) (qep + 1)
        _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (_root_.CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForgeTrackHalted
            (CryptoVerification.E2E.paramsV1 Z K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)))) ≤
      _root_.CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0) (qep + 1)
        _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ())))
    (hbucket_le : ∀ o, ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
      _root_.CryptoGames.SM.Construction.DeliverForge.forgeBucketAdvantagePaper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0) 1 (qep + 1)
        _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL par
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (_root_.CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForgeTrackHalted
            (CryptoVerification.E2E.paramsV1 Z K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)))) ≤
      _root_.CryptoGames.SM.Construction.DeliverForge.forgeBucketAdvantagePaper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0) 1 (qep + 1)
        _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL par
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ())))
    (hchall : ∀ o, _root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
      ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()) =
      (R o).challSimDF.eval (fun _ => (R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()) ())
    (hfs : ∀ o, (v1SessionRedsPaper (Pt := Pt) ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).fs = (R o).fs)
    (hbCka : ∀ o tL t, (v1SessionRedsPaper (Pt := Pt) ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_cka tL t = (R o).B_cka tL t)
    (hbPrng : ∀ o tL t, (v1SessionRedsPaper (Pt := Pt) ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_prng tL t = (R o).B_prng tL t)
    (hbFs : ∀ o stage la j tL t, (v1SessionRedsPaper (Pt := Pt) ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_fs stage la j tL t = (R o).B_fs stage la j tL t)
    (hbCkaU : ∀ o tL par, (v1SessionRedsPaper (Pt := Pt) ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_cka_u tL par = (R o).B_cka_u tL par)
    (hbPrngU : ∀ o tL par t, (v1SessionRedsPaper (Pt := Pt) ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_prng_u tL par t = (R o).B_prng_u tL par t)
    (hbFsU : ∀ o stage la j tL par t, (v1SessionRedsPaper (Pt := Pt) ℓ Z K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_fs_u stage la j tL par t = (R o).B_fs_u stage la j tL par t) :
    𝒟[oa >>= fun o => _root_.CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted
        (CryptoVerification.E2E.paramsV1 Z K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep
        (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))] {true} ≤
      hiddenSaltMixAvg Z K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let dfAdv := fun o => (R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()
  have hpt : ∀ o, 𝒟[_root_.CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted
      (CryptoVerification.E2E.paramsV1 Z K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep
      (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))] {true} ≤
      forgeStage2CellBucketSumPaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
        qep _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)) +
      spuriousStepTerm Z.F encPt Dh q qep + (qep + 1) * (qep + 2) * δ := fun o => by
    have hsum_stage2 : forgeStage2CellBucketSumPaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0) qep
        _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (_root_.CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForgeTrackHalted (CryptoVerification.E2E.paramsV1 Z K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep (B o).refuseCorrB0)) ≤
        forgeStage2CellBucketSumPaper (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0) qep
        _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)) := by
      unfold forgeStage2CellBucketSumPaper
      refine add_le_add (add_le_add (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum fun t ht => ?_))
        (Finset.sum_le_sum fun tL htL => Finset.sum_le_sum fun par _ => by rw [← refuseCorrB0_eq]; exact hbucket_le o tL htL par)
      · obtain ⟨ht2, hlt⟩ := Finset.mem_Ico.mp ht; have hc := hcell_le o t hlt (some (t - 2))
        simp only [_root_.CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper, ht2, and_self, ↓reduceIte] at hc
        rwa [← refuseCorrB0_eq]
      · obtain ⟨ht3, hlt⟩ := Finset.mem_Ico.mp ht
        have hne : ¬(2 ≤ t ∧ (some (t - 3) : Option ℕ) = some (t - 2)) := by rintro ⟨_, hEq⟩; have := Option.some.inj hEq; omega
        have hc := hcell_le o t hlt (some (t - 3))
        simp only [_root_.CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper, hne, ht3, and_self, ↓reduceIte] at hc
        rwa [← refuseCorrB0_eq]
    have hlazy := Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHaltedEvict.hiddenSaltTermTrackHalted_le_add_spuriousStepTerm_v1_refuseCorrB0_lazy'
      Z K hK_tot (ida o) (idb o) Dh encPt encT decT 0 qep q hℓ hDh hX hdec hinj hdum hz hD hq32 _ δ hδ (B o) (hqB o)
      (fun InvPQ _ hInv_top => (Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHaltedCouple.evalDist_simulateQ_firstNEHalted'_le_sum_cells
        (CryptoVerification.E2E.paramsV1 Z K (ida o) (idb o)) K rfl InvPQ hInv_top ℓ Dh hDh encPt encT decT (idsOf (ida o) (idb o)) ⟨rfl, rfl⟩
        hX hinj hdec 0 qep q (B o).refuseCorrB0).trans hsum_stage2)
    rwa [← refuseCorrB0_eq] at hlazy
  rw [CryptoVerification.E2E.Signed.evalDist_bind_apply_lintegral]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
    lintegral_const, lintegral_const, evalDist_apply_univ_eq_one, mul_one, mul_one]
  refine (add_le_add (add_le_add (forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv
    Z K hD hℓ Dh hDh encPt encT decT hinj hdum oa ida idb (0 : Pt) qep q hq32 dfAdv hq_df hsh_df hg_df) le_rfl) le_rfl).trans_eq ?_
  unfold hiddenSaltMixAvg; dsimp only
  refine congrArg (· + _) (congrArg (· + _) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_))
  · exact Finset.sum_congr rfl fun _ _ => by simp only [dfAdv, hchall, hfs, hbCka, hbPrng, hbFs]
  · exact Finset.sum_congr rfl fun _ _ => by simp only [dfAdv, hchall, hfs, hbCka, hbPrng, hbFs]
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (· + _) (congrArg₂ (· + ·) (by simp only [dfAdv, hchall, hbCkaU])
        (Finset.sum_congr rfl fun _ _ => by simp only [dfAdv, hchall, hfs, hbPrngU, hbFsU]))

end Helpers

/-! ## 3. Main tracker-halted mixture session bound -/

/-- Mixture-averaged (`hiddenSaltMixAvg` / `sessionAdvantageMixAvg`) counterpart of
`HeadlineSession.boolBias_gameRTrackHalted_session_le`: places `prefixAdvAvg oa` and
`fsAeadAuthMixtureCompBound` inside every `DeliverForge` (`B_cka`, `B_prng`, `B_fs`, `B_*_u`)
leaf advantage rather than integrating `o ~ oa` outside. -/
theorem boolBias_gameRTrackHalted_session_mixAvg_dsl_le
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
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
    (hA : ∀ o ∈ support oa, _root_.CryptoGames.SM.MakesAtMostQueries (A o) q) :
    𝒟[oa >>= fun o =>
        Prod.fst <$>
          Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
            Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf
            C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C
                (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvg ℓ (v1SessionRedsHaltedClamped (Pt := Pt) ℓ)
        C K Dh encPt encT decT qep q δ oa ida idb s A := by
  let spqr := CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K
  let adm := ratchetKeyAdmissible protoSignalCodec decT encT
  have hinj : Function.Injective encT := fun x y h => Option.some.inj (by rw [← hdec x, ← hdec y, h])
  have hℓ31 : ℓ < 2 ^ 31 := by omega
  rw [evalDist_mixGameRTrackHalted_min_eq
    Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf
    C.F K (fun o => paramsIdsWithSpqr C spqr (ida o) (idb o)) (fun _ => rfl)
    ℓ 3 qep q s (configRefuseEarlyBobCorr decT encT) oa A hA]
  set qep_c := min qep (q + 4) with hqep_c; clear_value qep_c
  refine (boolBias_mixSpkGen_le_sessionAdvantageMixAvg
    C K ℓ Dh encPt encT decT qep_c q δ oa ida idb hD hℓ hDh hdec hinj hdum hq32
    (v1SessionRedsHaltedRaw ℓ) s
    (fun o B => Prod.fst <$> Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf C.F K
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ (s o)) 3 qep_c (configRefuseEarlyBobCorr decT encT) B)
    (fun o B => Prod.fst <$> Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
      Computational.Proofs.E2E.HaltedSessionChain.pqrOfSessionU C.F K
      (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ) 3 qep_c (configRefuseEarlyBobCorr decT encT) B)
    (fun o B => Prod.fst <$> Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.libsignalSessionPqrOf C.F K
      (libsignalSessionScheme (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) ℓ encPt 0) 3 qep_c (configR1OnCurve adm) B)
    (fun o s' B => Computational.Proofs.E2E.HaltedSpkDefs.spkLeakRedTrackHalted K (paramsIdsWithSpqr C spqr (ida o) (idb o)) Dh encPt encT decT qep_c s' B)
    (fun o B => CryptoVerification.E2E.spkLeakRedU (Computational.Proofs.E2E.HaltedSpkDefs.spkLeakRedTrackHalted K) (paramsIdsWithSpqr C spqr (ida o) (idb o)) Dh encPt encT decT qep_c B)
    (fun o s' j B => Computational.Proofs.E2E.HaltedSpkDefs.hop2PrgRedKTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ Dh encPt encT decT qep_c s' j B)
    (fun o s' j B => Computational.Proofs.E2E.HaltedSpkDefs.hop2PrfRedKTrackHalted (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ Dh encT decT qep_c s' j B)
    (fun o B rc => Computational.Proofs.E2E.HaltedSessionChain.uniformStartDistinguisherTrackHalted (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ (configR1OnCurve adm) qep_c B rc)
    (fun o B rc => Computational.Proofs.E2E.HaltedSessionChain.epoch0DistinguisherTrackHalted (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ adm qep_c B rc)
    (fun o B => Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.libsignalToModularSchemeSimHalted (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c B)
    (fun o B => Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simCNoneWinEventHalted (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c B)
    (fun o B => Computational.Proofs.E2E.HaltedSessionChain.eps0EventTrackHalted (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ encPt (0 : Pt) adm qep_c B)
    (fun o B => _root_.CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT (idsOf (ida o) (idb o)) 0 qep_c B)
    A hA
    (Computational.Proofs.E2E.HaltedSpkSession.boolBias_mixSpkTrackHaltedWithSpqr_le_of_support C K hℓ31 Dh hDh encPt encT decT hX hdec hz qep_c q oa ida idb s A (fun o x P₁ P₂ => hker (s o) x P₁ P₂) hA)
    (fun o _ => spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q)
    (fun B _ => (Computational.Proofs.E2E.HaltedSessionChain.boolBias_mixUTrackHaltedWithSpqr_le C K spqr encPt (0 : Pt) encT decT qep_c oa ida idb B).trans_eq (by simp_rw [fun o => (refuseCorrB0_eq (B o)).symm]; rfl))
    (fun B hB => boolBias_mixRTrackHalted_le_v1 C K hK hℓ Dh hDh encPt encT decT hX hdec hD hinj hdum hz (0 : Pt) qep_c q hq32 δ hδ oa ida idb B hB)
    (fun B hB => Computational.Proofs.E2E.HaltedSessionChain.evalDist_mixEps0TrackHalted_le_v1 C K hℓ Dh encPt encT decT hX hdec hinj hdum (0 : Pt) qep_c q oa ida idb B hB)
    (fun B hB => by
      have hqR : ∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) q :=
        fun o => by rw [refuseCorrB0_eq]; exact CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0_queries (B o) q (hB o)
      have hsim : ∀ o, (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).simDeliverForge =
          Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q :=
        fun _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]
      exact hiddenSaltTermTrackHalted_mix_le_hiddenSaltMixAvg_of_dfReds C K ℓ Dh encPt encT decT qep_c q δ oa ida idb
        hK hD hℓ hDh hX hdec hinj hdum hz hq32 hδ (fun o => v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q) B hB
        (fun o => by rw [hsim o]; exact Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_makesAtMostQueriesDF C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q _ (hqR o))
        (fun o => by rw [hsim o]; exact Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_sendAtomicShortDF hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q _ (hqR o))
        (fun o => by rw [hsim o]; exact Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_guardedSMDFShort hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q _ (hqR o))
        (fun o t _ tL => by rw [hsim o]; exact le_of_eq (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q tL t _ (hqR o) hq32).symm)
        (fun o tL _ par => by rw [hsim o]; exact le_of_eq (forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q tL par _ (hqR o) hq32).symm)
        (fun o => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]; exact (v1SessionRedsPaper_challSimDF_eval ℓ hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q _ (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_makesAtMostQueriesDF C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q _ (hqR o))).symm)
        (fun _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
        (fun _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
        (fun _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
        (fun _ _ _ _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
        (fun _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
        (fun _ _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
        (fun _ _ _ _ _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]))
    (fun o => uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT (0 : Pt) qep_c q)
    (fun o => simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT (0 : Pt) qep_c q)
    (fun o => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]; exact (v1SessionRedsPaper_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans (v1SessionReds_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm)
    (fun o => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]; exact (v1SessionRedsPaper_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans (v1SessionReds_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm)).trans ?_
  rw [hqep_c, CryptoVerification.E2E.v1SessionRedsHaltedClamped_eq]
  exact sessionAdvantageMixAvg_min_le_clamp C K ℓ Dh encPt encT decT qep q δ oa ida idb (v1SessionRedsHaltedRaw ℓ) s A

/-! ## 4. Multi-Wire Mixture-Averaged Session Bound (`M3` Hoisting) -/

/-- Multi-wire counterpart of `hiddenSaltMixAvg` using `fsAeadAuthMixtureCompBoundMW`
(tight `2 * macForgeryTerm` in B1/B2 and `2 * fsAeadAuthMixtureCompBoundMW + 4 * macForgeryTerm`
in U). -/
@[expose] noncomputable def hiddenSaltMixAvgMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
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
          Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
            Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
        2 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 3)
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
        _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) +
        (∑ j ∈ Finset.range q,
          Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
            Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
        2 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka_u tL par).eval (fun _ => challAdvDF o) ()) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (_root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) +
            (∑ j ∈ Finset.range q,
              2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
                Z protoSignalCodec ℓ oa qR (fun o => (R o).fs)
                (fun stage la o =>
                  ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())))) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
    spuriousStepTerm Z.F encPt Dh q qep +
    (qep + 1) * (qep + 2) * δ

/-- Multi-wire counterpart of `uniformStartMixAvgBound`. -/
@[expose] noncomputable def uniformStartMixAvgBoundMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  2 * Computational.Proofs.E2E.MultiWireFig8Mix.fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
    + Computational.Proofs.E2E.MultiWireFig8Mix.fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
    + 2 * CryptoVerification.E2E.refineConst Z Dh encPt q qep δ
    + 2 * ((rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prefixPrgAvg oa fun o => fun rc =>
            (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)) rc)
        + q * eps0IdealUnit Z.F)
    + 2 * hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
    + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
        (prefixPrgAvg oa fun o => fun rc =>
          (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o)) rc)

/-- Multi-wire counterpart of `sessionAdvantageMixAvg`. -/
@[expose] noncomputable def sessionAdvantageMixAvgMW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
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
          CryptoVerification.E2E.evalSpkLeakRedU (Rspk o).spkLeakRedU
            (fun x => evalSpkLeakRed (Rspk o).spkLeakRed x (A o))))
    + 2 * (epoch0ChainForgeryTerm C.F q
        + (∑ j ∈ Finset.range spkSwapHybridCount,
            ((_root_.CryptoGames.Ratchet.expandPRG C.F).prgAdvantage
                (prefixPrgAvg oa (fun o =>
                  evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o)))
              + (extractPRF C.F encPt).prfAdvantage
                (prefixPrfAvg oa (fun o =>
                  evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o)))))
        + hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q +
          spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q)

private theorem hiddenSaltMixAvgMW_congr_of_support
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₁ =
      hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₂ := by
  unfold hiddenSaltMixAvgMW
  dsimp only
  refine congrArg (· + _) (congrArg (· + _)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_))
  · refine Finset.sum_congr rfl fun t _ => ?_
    refine congrArg (· + 2 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    · exact ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch (some (t - 2))) oa
        _ _ fun o ho => by rw [hA o ho]
    · exact prngAdvantage_prefixAdvAvg_congr_of_support (rootPRNG Z.F encPt) oa
        _ _ fun o ho => by rw [hA o ho]
    · exact Finset.sum_congr rfl fun j _ =>
        Computational.Proofs.E2E.MultiWireFig8Mix.fsAuthMixCompMW_congr_support Z ℓ oa
          (min (2 * q) (q + 2)) (fun o => (R o).fs) _ _ fun _ _ o ho => by rw [hA o ho]
  · refine Finset.sum_congr rfl fun t _ => ?_
    refine congrArg (· + 2 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    · exact ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch (some (t - 3))) oa
        _ _ fun o ho => by rw [hA o ho]
    · exact prngAdvantage_prefixAdvAvg_congr_of_support (rootPRNG Z.F encPt) oa
        _ _ fun o ho => by rw [hA o ho]
    · exact Finset.sum_congr rfl fun j _ =>
        Computational.Proofs.E2E.MultiWireFig8Mix.fsAuthMixCompMW_congr_support Z ℓ oa
          (min (2 * q) (q + 2)) (fun o => (R o).fs) _ _ fun _ _ o ho => by rw [hA o ho]
  · refine Finset.sum_congr rfl fun tL _ => Finset.sum_congr rfl fun par _ => ?_
    refine congrArg (· + 4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)
      (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t _ => ?_))
    · exact ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch tL) oa
        _ _ fun o ho => by rw [hA o ho]
    · refine congrArg₂ (· + ·) ?_ ?_
      · exact prngAdvantage_prefixAdvAvg_congr_of_support (rootPRNG Z.F encPt) oa
          _ _ fun o ho => by rw [hA o ho]
      · exact Finset.sum_congr rfl fun j _ =>
          congrArg (2 * ·)
            (Computational.Proofs.E2E.MultiWireFig8Mix.fsAuthMixCompMW_congr_support Z ℓ oa
              (min (2 * q) (q + 2)) (fun o => (R o).fs) _ _ fun _ _ o ho => by rw [hA o ho])

private theorem uniformStartMixAvgBoundMW_congr_of_support
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    uniformStartMixAvgBoundMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₁ =
      uniformStartMixAvgBoundMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A₂ := by
  have ha := Computational.Proofs.E2E.MultiWireFig8Mix.fig8MixShortAuthV1MW_congr_of_support
    Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
    (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o))
    (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o))
    (fun o ho => by rw [hA o ho])
  have hp := Computational.Proofs.E2E.MultiWireFig8Mix.fig8MixShortPrivV1MW_congr_of_support
    Z K ℓ Dh encPt encT decT lam qep q oa ida idb R
    (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o))
    (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o))
    (fun o ho => by rw [hA o ho])
  have he := prgAdvantage_prefixPrgAvg_congr_of_support (rootKdfAsPrg Z.F (encPt lam)) oa
    (fun o rc => (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o)) rc)
    (fun o rc => (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o)) rc)
    (fun o ho => by rw [hA o ho])
  have hh := hiddenSaltMixAvgMW_congr_of_support Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R
    (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o))
    (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o))
    (fun o ho => by rw [hA o ho])
  have hu := prgAdvantage_prefixPrgAvg_congr_of_support (rootKdfAsPrg Z.F (encPt lam)) oa
    (fun o rc => (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₁ o)) rc)
    (fun o rc => (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A₂ o)) rc)
    (fun o ho => by rw [hA o ho])
  unfold uniformStartMixAvgBoundMW
  rw [ha, hp, he, hh, hu]

private theorem hiddenSaltMixAvgMW_congr_reds
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R₁ R₂ : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (hfs : ∀ o, (R₁ o).fs = (R₂ o).fs)
    (hsimDF : ∀ o, (R₁ o).simDeliverForge = (R₂ o).simDeliverForge)
    (hchallDF : ∀ o, (R₁ o).challSimDF = (R₂ o).challSimDF)
    (hbCka : ∀ o {t : ℕ}, t < (qep + 1) + 2 → ∀ tL, (R₁ o).B_cka tL t = (R₂ o).B_cka tL t)
    (hbPrng : ∀ o {t : ℕ}, t < (qep + 1) + 2 → ∀ tL, (R₁ o).B_prng tL t = (R₂ o).B_prng tL t)
    (hbFs : ∀ o {t : ℕ}, t < (qep + 1) + 2 → ∀ stage la j tL,
      (R₁ o).B_fs stage la j tL t = (R₂ o).B_fs stage la j tL t)
    (hbCkaU : ∀ o {tL : Option ℕ}, tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1) →
      ∀ par, (R₁ o).B_cka_u tL par = (R₂ o).B_cka_u tL par)
    (hbPrngU : ∀ o {tL : Option ℕ}, tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1) →
      ∀ {t : ℕ}, t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2) → ∀ par,
      (R₁ o).B_prng_u tL par t = (R₂ o).B_prng_u tL par t)
    (hbFsU : ∀ o {tL : Option ℕ}, tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1) →
      ∀ {t : ℕ}, t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2) → ∀ stage la j par,
      (R₁ o).B_fs_u stage la j tL par t = (R₂ o).B_fs_u stage la j tL par t) :
    hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R₁ A =
      hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R₂ A := by
  unfold hiddenSaltMixAvgMW
  dsimp only
  refine congrArg (· + _) (congrArg (· + _)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_))
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t < (qep + 1) + 2 := (Finset.mem_Ico.mp ht).2
    simp only [hfs, hsimDF, hchallDF, fun o tL => hbCka o hlt tL,
      fun o tL => hbPrng o hlt tL, fun o stage la j tL => hbFs o hlt stage la j tL]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hlt : t < (qep + 1) + 2 := (Finset.mem_Ico.mp ht).2
    simp only [hfs, hsimDF, hchallDF, fun o tL => hbCka o hlt tL,
      fun o tL => hbPrng o hlt tL, fun o stage la j tL => hbFs o hlt stage la j tL]
  · refine Finset.sum_congr rfl fun tL htL => Finset.sum_congr rfl fun par _ => ?_
    refine congrArg (· + _) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t ht => ?_))
    · simp only [hsimDF, hchallDF, fun o => hbCkaU o htL par]
    · simp only [hfs, hsimDF, hchallDF, fun o => hbPrngU o htL ht par,
        fun o stage la j => hbFsU o htL ht stage la j par]

private theorem hiddenSaltMixAvgMW_clampSessionCostedReductions_eq
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep qep_c : ℕ} (hqep : qep ≤ qep_c)
    (q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) :
    hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb
        (fun o => Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions qep_c (R o)) A =
      hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A := by
  have hsub :=
    Computational.Proofs.SpecLemmas.Session.StatementComposed.admissibleLastLeakGuesses_mono
      4 (t₁ := (qep + 1) + 1) (t₂ := (qep_c + 1) + 1) (by omega)
  have hIco : ∀ tL, Finset.Ico (healEpoch tL) ((qep + 1) + 2) ⊆
      Finset.Ico (healEpoch tL) ((qep_c + 1) + 2) :=
    fun _ => Finset.Ico_subset_Ico_right (by omega)
  exact hiddenSaltMixAvgMW_congr_reds Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb _ R A
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun o _ ht tL =>
      Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_cka_of_lt qep_c (R o) (by omega) tL)
    (fun o _ ht tL =>
      Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_prng_of_lt qep_c (R o) (by omega) tL)
    (fun o _ ht stage la j tL =>
      Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_fs_of_lt qep_c (R o) (by omega)
        stage la j tL)
    (fun o _ htL par =>
      Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_cka_u_of_mem qep_c (R o) (hsub htL) par)
    (fun o _ htL _ ht par =>
      Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_prng_u_of_mem qep_c (R o) (hsub htL)
        (hIco _ ht) par)
    (fun o _ htL _ ht stage la j par =>
      Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_B_fs_u_of_mem qep_c (R o) (hsub htL)
        (hIco _ ht) stage la j par)

private theorem hiddenSaltMixAvgMW_mono_qep
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂)
    (q : ℕ) (δ : ℝ≥0∞) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) :
    hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep₁ q δ oa ida idb R A ≤
      hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep₂ q δ oa ida idb R A := by
  unfold hiddenSaltMixAvgMW
  dsimp only
  have h1 := Finset.sum_le_sum_of_subset
    (f := fun t =>
      let tL : Option ℕ := some (t - 2)
      _root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o =>
            ((R o).B_cka tL t).eval (fun _ => (R o).challSimDF.eval
              (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ()) +
        _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o =>
            ((R o).B_prng tL t).eval (fun _ => (R o).challSimDF.eval
              (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ()) +
        (∑ j ∈ Finset.range q,
          Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
            Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval
              (fun _ => (R o).challSimDF.eval
                (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ())) +
        2 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)
    (Finset.Ico_subset_Ico_right (a := 2) (by omega : (qep₁ + 1) + 2 ≤ (qep₂ + 1) + 2))
  have h2 := Finset.sum_le_sum_of_subset
    (f := fun t =>
      let tL : Option ℕ := some (t - 3)
      _root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o =>
            ((R o).B_cka tL t).eval (fun _ => (R o).challSimDF.eval
              (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ()) +
        _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o =>
            ((R o).B_prng tL t).eval (fun _ => (R o).challSimDF.eval
              (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ()) +
        (∑ j ∈ Finset.range q,
          Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
            Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval
              (fun _ => (R o).challSimDF.eval
                (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ())) +
        2 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)
    (Finset.Ico_subset_Ico_right (a := 3) (by omega : (qep₁ + 1) + 2 ≤ (qep₂ + 1) + 2))
  have hsub :=
    Computational.Proofs.SpecLemmas.Session.StatementComposed.admissibleLastLeakGuesses_mono
      4 (t₁ := (qep₁ + 1) + 1) (t₂ := (qep₂ + 1) + 1) (by omega)
  let termU (qep : ℕ) (tL : Option ℕ) : ℝ≥0∞ :=
    ∑ par ∈ ({false, true} : Finset Bool),
      (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka_u tL par).eval
            (fun _ => (R o).challSimDF.eval
              (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ()) +
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          (_root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => ((R o).B_prng_u tL par t).eval
                (fun _ => (R o).challSimDF.eval
                  (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ()) +
            (∑ j ∈ Finset.range q,
              2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
                Z protoSignalCodec ℓ oa (min (2 * q) (q + 2)) (fun o => (R o).fs)
                (fun stage la o => ((R o).B_fs_u stage la j tL par t).eval
                  (fun _ => (R o).challSimDF.eval
                    (fun _ => (R o).simDeliverForge.eval (fun _ => A o) ()) ()) ())))) +
        4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)
  have h3 : ∑ tL ∈ admissibleLastLeakGuesses 4 ((qep₁ + 1) + 1), termU qep₁ tL ≤
      ∑ tL ∈ admissibleLastLeakGuesses 4 ((qep₂ + 1) + 1), termU qep₂ tL :=
    (Finset.sum_le_sum fun tL _ => Finset.sum_le_sum fun par _ =>
      add_le_add
        (add_le_add le_rfl (Finset.sum_le_sum_of_subset
          (Finset.Ico_subset_Ico_right (a := healEpoch tL)
            (by omega : (qep₁ + 1) + 2 ≤ (qep₂ + 1) + 2))))
        le_rfl).trans (Finset.sum_le_sum_of_subset hsub)
  have hsp := Computational.Proofs.SessionCostedHalt.spuriousStepTerm_mono_qep Z.F encPt Dh q hqep
  have hqepR : (qep₁ : ℝ≥0∞) ≤ (qep₂ : ℝ≥0∞) := Nat.cast_le.mpr hqep
  exact add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) hsp) (by gcongr)

private theorem sessionAdvantageMixAvgMW_min_le_clamp
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) :
    sessionAdvantageMixAvgMW ℓ D C K Dh encPt encT decT (min qep (q + 4)) q δ oa ida idb s A ≤
      sessionAdvantageMixAvgMW ℓ
        (Computational.Proofs.SessionCostedHalt.clampSessionCostedReductionFamily ℓ D)
        C K Dh encPt encT decT qep q δ oa ida idb s A := by
  by_cases hqep : qep ≤ q + 4
  · rw [Nat.min_eq_left hqep]
    unfold sessionAdvantageMixAvgMW
    dsimp only
    simp only [Computational.Proofs.SessionCostedHalt.clampSessionCostedReductionFamily_of_le
      ℓ D C K _ _ Dh encPt encT decT _ hqep]
    exact le_rfl
  · have hgt : q + 4 < qep := Nat.lt_of_not_ge hqep
    rw [Nat.min_eq_right (Nat.le_of_lt hgt)]
    let D' : SessionCostedReductionFamily Pt ℓ :=
      fun C' K' idA' idB' Dh' encPt' encT' decT' lam' _ q' =>
        Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions (q' + 4)
          (D C' K' idA' idB' Dh' encPt' encT' decT' lam' (q' + 4) q')
    have hle :
        sessionAdvantageMixAvgMW ℓ D' C K Dh encPt encT decT (q + 4) q δ oa ida idb s A ≤
          sessionAdvantageMixAvgMW ℓ D' C K Dh encPt encT decT qep q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvgMW uniformStartMixAvgBoundMW
      dsimp only [D']
      have hauth := Computational.Proofs.E2E.MultiWireFig8Mix.fig8MixShortAuthV1MW_mono_qep
        C K ℓ Dh encPt encT decT (0 : Pt) (Nat.le_of_lt hgt) q oa ida idb
        (fun o => D' C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
      have hpriv := Computational.Proofs.E2E.MultiWireFig8Mix.fig8MixShortPrivV1MW_mono_qep
        C K ℓ Dh encPt encT decT (0 : Pt) (Nat.le_of_lt hgt) q oa ida idb
        (fun o => D' C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
      have href := Computational.Proofs.SessionCostedHalt.refineConst_mono_qep
        C Dh encPt q δ (Nat.le_of_lt hgt)
      have hhs := hiddenSaltMixAvgMW_mono_qep
        C K ℓ Dh encPt encT decT (0 : Pt) (Nat.le_of_lt hgt) q δ oa ida idb
        (fun o => D' C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A o))
      gcongr
    have heqL :
        sessionAdvantageMixAvgMW ℓ D' C K Dh encPt encT decT (q + 4) q δ oa ida idb s A =
          sessionAdvantageMixAvgMW ℓ D C K Dh encPt encT decT (q + 4) q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvgMW uniformStartMixAvgBoundMW
      dsimp only [D']
      simp only [Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_spk,
        Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_epoch0Red,
        Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions_uniformStartRed]
      rw [Computational.Proofs.E2E.MultiWireFig8Mix.fig8MixShortAuthV1MW_clampSessionCostedReductions_eq
          C K ℓ Dh encPt encT decT (0 : Pt) le_rfl q oa ida idb
          (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _,
        Computational.Proofs.E2E.MultiWireFig8Mix.fig8MixShortPrivV1MW_clampSessionCostedReductions_eq
          C K ℓ Dh encPt encT decT (0 : Pt) le_rfl q oa ida idb
          (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _,
        hiddenSaltMixAvgMW_clampSessionCostedReductions_eq
          C K ℓ Dh encPt encT decT (0 : Pt) le_rfl q δ oa ida idb
          (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 (q + 4) q) _]
    have heqR :
        sessionAdvantageMixAvgMW ℓ D' C K Dh encPt encT decT qep q δ oa ida idb s A =
          sessionAdvantageMixAvgMW ℓ
            (Computational.Proofs.SessionCostedHalt.clampSessionCostedReductionFamily ℓ D)
            C K Dh encPt encT decT qep q δ oa ida idb s A := by
      unfold sessionAdvantageMixAvgMW
      dsimp only [D']
      simp only [Computational.Proofs.SessionCostedHalt.clampSessionCostedReductionFamily_of_gt
        ℓ D C K _ _ Dh encPt encT decT _ hgt]
    rw [← heqL, ← heqR]
    exact hle

private theorem sessBoundMixAvgMW_eq_gen
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (spkLeakT : α → BitVec 256 →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (spkLeakUT : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (hop2PrgT : α → BitVec 256 → ℕ →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      _root_.PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (hop2PrfT : α → BitVec 256 → ℕ →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (hdec : ∀ T, decT (encT T) = some T)
    (hq : ∀ o ∈ support oa, _root_.CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hspk : ∀ o ∈ support oa,
      SpkCostedEvalAgreesGen C K ℓ Dh encPt encT decT 0 q
        (spkLeakT o) (spkLeakUT o) (hop2PrgT o) (hop2PrfT o)
        (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q).spk) :
    sessionAdvantageMixAvgMW ℓ D C K Dh encPt encT decT qep q δ oa ida idb s A =
      uniformStartMixAvgBoundMW C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb
          (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q) A
        + 2 * (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa (fun o => spkLeakT o (s o) (A o)))
        + 2 * (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa (fun o => spkLeakUT o (A o)))
        + 2 * (epoch0ChainForgeryTerm C.F q
            + (∑ j ∈ Finset.range spkSwapHybridCount,
                ((_root_.CryptoGames.Ratchet.expandPRG C.F).prgAdvantage
                    (prefixPrgAvg oa (fun o => hop2PrgT o (s o) j (A o)))
                  + (extractPRF C.F encPt).prfAdvantage
                    (prefixPrfAvg oa (fun o => hop2PrfT o (s o) j (A o)))))
            + hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q
            + spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q) := by
  set R := fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q
  set Rspk := fun o => (R o).spk
  have hl1 :
      (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => evalSpkLeakRed (Rspk o).spkLeakRed (s o) (A o))) =
      (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => spkLeakT o (s o) (A o))) :=
    CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
      fun o ho => (hspk o ho hℓ hdec (A o) (hq o ho)).1 (s o)
  have hl2 :
      (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o =>
          CryptoVerification.E2E.evalSpkLeakRedU (Rspk o).spkLeakRedU
            (fun x => evalSpkLeakRed (Rspk o).spkLeakRed x (A o)))) =
      (extractPRF C.F encPt).prfAdvantage
        (prefixPrfAvg oa (fun o => spkLeakUT o (A o))) :=
    CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
      fun o ho => (hspk o ho hℓ hdec (A o) (hq o ho)).2.1
  have hsum :
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((_root_.CryptoGames.Ratchet.expandPRG C.F).prgAdvantage
            (prefixPrgAvg oa (fun o =>
              evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o)))
          + (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa (fun o =>
              evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o))))) =
      (∑ j ∈ Finset.range spkSwapHybridCount,
        ((_root_.CryptoGames.Ratchet.expandPRG C.F).prgAdvantage
            (prefixPrgAvg oa (fun o => hop2PrgT o (s o) j (A o)))
          + (extractPRF C.F encPt).prfAdvantage
            (prefixPrfAvg oa (fun o => hop2PrfT o (s o) j (A o))))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < spkSwapHybridCount := Finset.mem_range.mp hj
    have hprg :
        (_root_.CryptoGames.Ratchet.expandPRG C.F).prgAdvantage
          (prefixPrgAvg oa (fun o =>
            evalSpkSwapPrgHybrid ((Rspk o).hop2PrgRedK j) (s o) (A o))) =
        (_root_.CryptoGames.Ratchet.expandPRG C.F).prgAdvantage
          (prefixPrgAvg oa (fun o => hop2PrgT o (s o) j (A o))) :=
      CryptoVerification.E2E.Signed.prgAdvantage_prgAvg_congr_of_support' (_root_.CryptoGames.Ratchet.expandPRG C.F) oa _ _
        fun o ho => (hspk o ho hℓ hdec (A o) (hq o ho)).2.2.1 (s o) j hj_lt
    have hprf :
        (extractPRF C.F encPt).prfAdvantage
          (prefixPrfAvg oa (fun o =>
            evalSpkSwapPrfHybrid ((Rspk o).hop2PrfRedK j) (s o) (A o))) =
        (extractPRF C.F encPt).prfAdvantage
          (prefixPrfAvg oa (fun o => hop2PrfT o (s o) j (A o))) :=
      CryptoVerification.E2E.Signed.prfAdvantage_prfAvg_congr_of_support' (extractPRF C.F encPt) oa _ _
        fun o ho => (hspk o ho hℓ hdec (A o) (hq o ho)).2.2.2 (s o) j hj_lt
    rw [hprg, hprf]
  unfold sessionAdvantageMixAvgMW
  dsimp only at hl1 hl2 hsum ⊢
  rw [hl1, hl2, hsum]

private theorem boolBias_mixUGen_le_uniformStartMixAvgBoundMW
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x)
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (lam : Pt) (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (gameU gameR : α →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes → ProbComp Bool)
    (uniformStartT epoch0T : α →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      (_root_.CryptoGames.Ratchet.RootKey × BitVec 256) → ProbComp Bool)
    (simT : α →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes → Fig8Adv Pt ℓ)
    (winT eps0Game hidGame : α →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes → ProbComp Bool)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (hq : ∀ o ∈ support oa, _root_.CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hUR : ∀ B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
      (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => gameU o (B o)].boolBias ≤
        𝒟[oa >>= fun o => gameR o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))].boolBias
          + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
              (prefixPrgAvg oa fun o rc => uniformStartT o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) rc))
    (hRSim : ∀ B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
      (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => gameR o (B o)].boolBias ≤
        𝒟[oa >>= fun o => _root_.CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
            (idsOf (ida o) (idb o)) 25000 lam) 3 (qep + 1) _root_.CryptoGames.SM.Config.h1 (simT o (B o))].boolBias
          + 2 * (CryptoVerification.E2E.refineConst Z Dh encPt q qep δ +
            (𝒟[oa >>= fun o => winT o (B o)] {true} +
             𝒟[oa >>= fun o => eps0Game o (B o)] {true} +
             𝒟[oa >>= fun o => hidGame o (B o)] {true})))
    (hEps0 : ∀ B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
      (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => eps0Game o (B o)] {true} ≤
        (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prefixPrgAvg oa fun o rc => epoch0T o (B o) rc) + q * eps0IdealUnit Z.F)
    (hHid : ∀ B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
      (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => hidGame o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))] {true} ≤
        hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R
          (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)))
    (hUE : ∀ o, UniformEpoch0CostedEvalAgreesGen Z K (ida o) (idb o) ℓ Dh encPt encT decT lam q
      (uniformStartT o) (epoch0T o) (R o))
    (hSim : ∀ o, SimFig8CostedEvalAgreesGen Z K (ida o) (idb o) ℓ Dh encPt encT decT lam qep q
      (simT o) (winT o) (R o))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs) :
    𝒟[oa >>= fun o => gameU o (A o)].boolBias ≤
      uniformStartMixAvgBoundMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A := by
  let _ : MeasurableSpace α := ⊤
  obtain ⟨A', hsup, hq'⟩ :
      ∃ A' : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
        (∀ o ∈ support oa, A' o = A o) ∧ (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (A' o) q) := by
    classical
    refine ⟨fun o => if o ∈ support oa then A o
      else (pure false : OracleComp (unifSpec + _root_.CryptoGames.SM.spec (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes) Bool),
      fun o ho => ?_, fun o => ?_⟩
    · dsimp only; split_ifs; rfl
    · dsimp only
      split_ifs with ho
      · exact hq o ho
      · unfold _root_.CryptoGames.SM.MakesAtMostQueries; simp
  have hqR : ∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) q := fun o => by
    rw [refuseCorrB0_eq]
    exact CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0_queries (A' o) q (hq' o)
  have hU := hUR A' hq'
  have hUsEq :
      (prefixPrgAvg oa fun o rc => uniformStartT o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) rc) =
      (prefixPrgAvg oa fun o rc =>
        (R o).uniformStartRed.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) rc) := by
    funext rc
    unfold prefixPrgAvg
    congr 1; funext o
    exact ((hUE o hℓ (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) (hqR o) rc).1).symm
  rw [hUsEq] at hU
  have hR := hRSim (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) hqR
  have h1 := Computational.Proofs.E2E.MultiWireFig8Mix.boolBias_mixFig8_of_simFig8_le_fig8MixShortV1MW
    Z K hD hℓ Dh hDh encPt encT decT hinj hdum lam qep q (by omega) oa ida idb R simT winT
    (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) hqR hSim hfig8 hfs
  have h2 := Computational.Proofs.E2E.MultiWireFig8Mix.evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1MW
    Z K hD hℓ Dh hDh encPt encT decT hinj hdum lam qep q (by omega) oa ida idb R simT winT
    (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) hqR hSim hfig8 hfs
  have h3 := hEps0 (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) hqR
  have hEps0Eq :
      (prefixPrgAvg oa fun o rc => epoch0T o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) rc) =
      (prefixPrgAvg oa fun o rc =>
        (R o).epoch0Red.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) rc) := by
    funext rc
    unfold prefixPrgAvg
    congr 1; funext o
    exact ((hUE o hℓ (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (A' o)) (hqR o) rc).2).symm
  rw [hEps0Eq] at h3
  have h4 := hHid A' hq'
  have hle :
      𝒟[oa >>= fun o => gameU o (A' o)].boolBias ≤
        uniformStartMixAvgBoundMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R A' := by
    refine hU.trans ((add_le_add hR le_rfl).trans ?_)
    rw [mul_add, mul_add, mul_add]
    refine (add_le_add (add_le_add h1 (add_le_add le_rfl (add_le_add
      (add_le_add h2 (mul_le_mul_right h3 2)) (mul_le_mul_right h4 2)))) le_rfl).trans_eq ?_
    unfold uniformStartMixAvgBoundMW
    ring
  have hg :
      𝒟[oa >>= fun o => gameU o (A' o)] =
      𝒟[oa >>= fun o => gameU o (A o)] :=
    OracleComp.evalDist_bind_congr_of_support oa _ _ fun o ho => by rw [hsup o ho]
  rw [hg, uniformStartMixAvgBoundMW_congr_of_support Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R
    _ _ hsup] at hle
  exact hle

private theorem boolBias_mixSpkGen_le_sessionAdvantageMixAvgMW
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) (D : SessionCostedReductionFamily Pt ℓ)
    (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hdec : ∀ T, decT (encT T) = some T)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (gameFixedSpk gameU gameR : α →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes → ProbComp Bool)
    (spkLeakT : α → BitVec 256 →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (spkLeakUT : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (hop2PrgT : α → BitVec 256 → ℕ →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      _root_.PRGScheme.PRGAdversary (BitVec 256 × BitVec 256))
    (hop2PrfT : α → BitVec 256 → ℕ →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      _root_.CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256))
    (uniformStartT epoch0T : α →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes →
      (_root_.CryptoGames.Ratchet.RootKey × BitVec 256) → ProbComp Bool)
    (simT : α →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes → Fig8Adv Pt ℓ)
    (winT eps0Game hidGame : α →
      _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes → ProbComp Bool)
    (A : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (hq : ∀ o ∈ support oa, _root_.CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hSpkChain :
      𝒟[oa >>= fun o => gameFixedSpk o (A o)].boolBias ≤
        𝒟[oa >>= fun o => gameU o (A o)].boolBias
          + 2 * (extractPRF C.F encPt).prfAdvantage
              (prefixPrfAvg oa (fun o => spkLeakT o (s o) (A o)))
          + 2 * (extractPRF C.F encPt).prfAdvantage
              (prefixPrfAvg oa (fun o => spkLeakUT o (A o)))
          + 2 * (epoch0ChainForgeryTerm C.F q
              + (∑ j ∈ Finset.range spkSwapHybridCount,
                  ((_root_.CryptoGames.Ratchet.expandPRG C.F).prgAdvantage
                      (prefixPrgAvg oa (fun o => hop2PrgT o (s o) j (A o)))
                    + (extractPRF C.F encPt).prfAdvantage
                      (prefixPrfAvg oa (fun o => hop2PrfT o (s o) j (A o)))))
              + hop2CreateCollTerm Dh q + spkSwapSpuriousStepTerm C.F q
              + spkSwapCreationPointHitTerm Dh q + spkSwapHiddenScalarGuessTerm Dh q))
    (hspk : ∀ o ∈ support oa,
      SpkCostedEvalAgreesGen C K ℓ Dh encPt encT decT 0 q
        (spkLeakT o) (spkLeakUT o) (hop2PrgT o) (hop2PrfT o)
        (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q).spk)
    (hUR : ∀ B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
      (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => gameU o (B o)].boolBias ≤
        𝒟[oa >>= fun o => gameR o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))].boolBias
          + 2 * (rootKdfAsPrg C.F (encPt 0)).prgAdvantage
              (prefixPrgAvg oa fun o rc => uniformStartT o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) rc))
    (hRSim : ∀ B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
      (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => gameR o (B o)].boolBias ≤
        𝒟[oa >>= fun o => _root_.CryptoGames.SM.game (lFig8 Dh encPt C protoSignalCodec ℓ encT
            (idsOf (ida o) (idb o)) 25000 0) 3 (qep + 1) _root_.CryptoGames.SM.Config.h1 (simT o (B o))].boolBias
          + 2 * (CryptoVerification.E2E.refineConst C Dh encPt q qep δ +
            (𝒟[oa >>= fun o => winT o (B o)] {true} +
             𝒟[oa >>= fun o => eps0Game o (B o)] {true} +
             𝒟[oa >>= fun o => hidGame o (B o)] {true})))
    (hEps0 : ∀ B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
      (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => eps0Game o (B o)] {true} ≤
        (rootKdfAsPrg C.F (encPt 0)).prgAdvantage
          (prefixPrgAvg oa fun o rc => epoch0T o (B o) rc) + q * eps0IdealUnit C.F)
    (hHid : ∀ B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes,
      (∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) →
      𝒟[oa >>= fun o => hidGame o (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))] {true} ≤
        hiddenSaltMixAvgMW C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb
          (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
          (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)))
    (hUE : ∀ o, UniformEpoch0CostedEvalAgreesGen C K (ida o) (idb o) ℓ Dh encPt encT decT 0 q
      (uniformStartT o) (epoch0T o) (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
    (hSim : ∀ o, SimFig8CostedEvalAgreesGen C K (ida o) (idb o) ℓ Dh encPt encT decT 0 qep q
      (simT o) (winT o) (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q))
    (hfig8 : ∀ o, (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q).fig8 =
      (v1SessionReds ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).fig8)
    (hfs : ∀ o, (D C K (ida o) (idb o) Dh encPt encT decT 0 qep q).fs =
      (v1SessionReds ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).fs) :
    𝒟[oa >>= fun o => gameFixedSpk o (A o)].boolBias ≤
      sessionAdvantageMixAvgMW ℓ D C K Dh encPt encT decT qep q δ oa ida idb s A := by
  have hU := boolBias_mixUGen_le_uniformStartMixAvgBoundMW C K hD hℓ Dh hDh encPt encT decT hinj
    hdum (0 : Pt) qep q hq32 δ oa ida idb
    (fun o => D C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
    gameU gameR uniformStartT epoch0T simT winT eps0Game hidGame A hq
    hUR hRSim hEps0 hHid hUE hSim hfig8 hfs
  have heq := sessBoundMixAvgMW_eq_gen ℓ hℓ D C K Dh encPt encT decT qep q δ oa ida idb s A
    spkLeakT spkLeakUT hop2PrgT hop2PrfT hdec hq hspk
  exact (hSpkChain.trans (add_le_add (add_le_add (add_le_add hU le_rfl) le_rfl) le_rfl)).trans_eq
    heq.symm

private theorem forgeStage2BoundMW_eq_hiddenSaltMixAvgMW
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R_p R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (chall : α → _root_.CryptoGames.SM.Construction.DeliverForge.AdversaryCompDF _
      (LibsignalMsgPublicPart × _root_.CryptoGames.CBC.Plain ℓ) (BitVec 256) _ Bool)
    (hchall : chall =
      fun o => (R o).challSimDF.eval (fun _ => (R o).simDeliverForge.eval (fun _ => B o) ()) ())
    (hfs : ∀ o, (R_p o).fs = (R o).fs)
    (hbCka : ∀ o tL t, (R_p o).B_cka tL t = (R o).B_cka tL t)
    (hbPrng : ∀ o tL t, (R_p o).B_prng tL t = (R o).B_prng tL t)
    (hbFs : ∀ o stage la j tL t, (R_p o).B_fs stage la j tL t = (R o).B_fs stage la j tL t)
    (hbCkaU : ∀ o tL par, (R_p o).B_cka_u tL par = (R o).B_cka_u tL par)
    (hbPrngU : ∀ o tL par t, (R_p o).B_prng_u tL par t = (R o).B_prng_u tL par t)
    (hbFsU : ∀ o stage la j tL par t,
      (R_p o).B_fs_u stage la j tL par t = (R o).B_fs_u stage la j tL par t) :
    ((∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
        let tL : Option ℕ := some (t - 2)
        (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R_p o).B_cka tL t).eval (fun _ => chall o) ()) +
          _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => ((R_p o).B_prng tL t).eval (fun _ => chall o) ()) +
          (∑ j ∈ Finset.range q,
            Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
              Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
              (fun o => (R_p o).fs)
              (fun stage la o => ((R_p o).B_fs stage la j tL t).eval (fun _ => chall o) ())) +
          2 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
      (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
        let tL : Option ℕ := some (t - 3)
        (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R_p o).B_cka tL t).eval (fun _ => chall o) ()) +
          _root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => ((R_p o).B_prng tL t).eval (fun _ => chall o) ()) +
          (∑ j ∈ Finset.range q,
            Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
              Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
              (fun o => (R_p o).fs)
              (fun stage la o => ((R_p o).B_fs stage la j tL t).eval (fun _ => chall o) ())) +
          2 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
      (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
        (_root_.CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R_p o).B_cka_u tL par).eval (fun _ => chall o) ()) +
          (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (_root_.CryptoGames.PRFPRNG.advantage (rootPRNG Z.F encPt)
                (prefixAdvAvg oa fun o => ((R_p o).B_prng_u tL par t).eval (fun _ => chall o) ()) +
              (∑ j ∈ Finset.range q,
                2 * Computational.Proofs.E2E.MultiWireSessionBridge.fsAeadAuthMixtureCompBoundMW
                  Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
                  (fun o => (R_p o).fs)
                  (fun stage la o =>
                    ((R_p o).B_fs_u stage la j tL par t).eval (fun _ => chall o) ())))) +
          4 * CryptoVerification.LibsignalSession.macForgeryTerm Z q)) +
      spuriousStepTerm Z.F encPt Dh q qep +
      (qep + 1) * (qep + 2) * δ) =
      hiddenSaltMixAvgMW Z K ℓ Dh encPt encT decT lam qep q δ oa ida idb R B := by
  subst hchall
  unfold hiddenSaltMixAvgMW
  dsimp only
  refine congrArg (· + _) (congrArg (· + _)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_))
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hfs, hbCka, hbPrng, hbFs]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hfs, hbCka, hbPrng, hbFs]
  · refine Finset.sum_congr rfl fun tL _ => Finset.sum_congr rfl fun par _ => ?_
    refine congrArg (· + _) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t _ => ?_))
    · simp only [hbCkaU]
    · simp only [hfs, hbPrngU, hbFsU]

private theorem hiddenSaltTermTrackHalted_mix_le_hiddenSaltMixAvgMW_of_dfReds
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hK_tot : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x)
    (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ C K (ida o) (idb o) Dh encPt encT decT 0)
    (B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (hqB : ∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q)
    (hq_df : ∀ o, _root_.CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF
      ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()) q)
    (hsh_df : ∀ o, SendMsgsOkDF
      (fun m : LibsignalMsgPublicPart × _root_.CryptoGames.CBC.Plain ℓ =>
        Computational.Proofs.ReductionDsl.Fig8Atomic.atomicShortPubB m.1)
      ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()))
    (hg_df : ∀ o, GuardedSMDFShort
      ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()))
    (hcell_le : ∀ o, ∀ t < (qep + 1) + 2, ∀ tL,
      _root_.CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper
        (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
        (qep + 1) _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (_root_.CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForgeTrackHalted
            (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT
            decT (idsOf (ida o) (idb o)) 0 qep (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)))) ≤
      _root_.CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper
        (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
        (qep + 1) _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ())))
    (hbucket_le : ∀ o, ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
      _root_.CryptoGames.SM.Construction.DeliverForge.forgeBucketAdvantagePaper
        (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
        1 (qep + 1) _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL par
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (_root_.CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForgeTrackHalted
            (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT
            decT (idsOf (ida o) (idb o)) 0 qep (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)))) ≤
      _root_.CryptoGames.SM.Construction.DeliverForge.forgeBucketAdvantagePaper
        (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
        1 (qep + 1) _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL par
        (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ())))
    (hchall : ∀ o,
      _root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
        ((R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()) =
      (R o).challSimDF.eval
        (fun _ => (R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()) ())
    (hfs : ∀ o,
      (v1SessionRedsPaper (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).fs =
      (R o).fs)
    (hbCka : ∀ o tL t,
      (v1SessionRedsPaper (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_cka tL t =
      (R o).B_cka tL t)
    (hbPrng : ∀ o tL t,
      (v1SessionRedsPaper (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_prng tL t =
      (R o).B_prng tL t)
    (hbFs : ∀ o stage la j tL t,
      (v1SessionRedsPaper (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_fs stage la j tL t =
      (R o).B_fs stage la j tL t)
    (hbCkaU : ∀ o tL par,
      (v1SessionRedsPaper (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_cka_u tL par =
      (R o).B_cka_u tL par)
    (hbPrngU : ∀ o tL par t,
      (v1SessionRedsPaper (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_prng_u tL par t =
      (R o).B_prng_u tL par t)
    (hbFsU : ∀ o stage la j tL par t,
      (v1SessionRedsPaper (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).B_fs_u stage la j tL par t =
      (R o).B_fs_u stage la j tL par t) :
    𝒟[oa >>= fun o =>
        _root_.CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted
          (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
          (idsOf (ida o) (idb o)) 0 qep (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))] {true} ≤
      hiddenSaltMixAvgMW C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb R
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let dfAdv := fun o => (R o).simDeliverForge.eval (fun _ => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) ()
  have hpt : ∀ o,
      𝒟[_root_.CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted
          (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
          (idsOf (ida o) (idb o)) 0 qep (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))] {true} ≤
        forgeStage2CellBucketSumPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          qep _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme
          (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)) +
        spuriousStepTerm C.F encPt Dh q qep +
        (qep + 1) * (qep + 2) * δ := fun o => by
    have hsum_stage2 :
        forgeStage2CellBucketSumPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          qep _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme
          (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
            (_root_.CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForgeTrackHalted
              (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh
              encPt encT decT (idsOf (ida o) (idb o)) 0 qep (B o).refuseCorrB0)) ≤
        forgeStage2CellBucketSumPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          qep _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme
          (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)) := by
      unfold forgeStage2CellBucketSumPaper
      refine add_le_add (add_le_add ?_ ?_) ?_
      · refine Finset.sum_le_sum fun t ht => ?_
        have ht2 := (Finset.mem_Ico.mp ht).1
        have hlt := (Finset.mem_Ico.mp ht).2
        have hc := hcell_le o t hlt (some (t - 2))
        simp only [_root_.CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper, ht2, and_self, ↓reduceIte] at hc
        rw [← refuseCorrB0_eq]
        exact hc
      · refine Finset.sum_le_sum fun t ht => ?_
        have ht3 := (Finset.mem_Ico.mp ht).1
        have hlt := (Finset.mem_Ico.mp ht).2
        have hne : ¬(2 ≤ t ∧ (some (t - 3) : Option ℕ) = some (t - 2)) := by
          rintro ⟨_, hEq⟩; have := Option.some.inj hEq; omega
        have hc := hcell_le o t hlt (some (t - 3))
        simp only [_root_.CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper, hne, ht3, and_self, ↓reduceIte] at hc
        rw [← refuseCorrB0_eq]
        exact hc
      · refine Finset.sum_le_sum fun tL htL => Finset.sum_le_sum fun par _ => ?_
        rw [← refuseCorrB0_eq]
        exact hbucket_le o tL htL par
    have hlazy :=
      Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHaltedEvict.hiddenSaltTermTrackHalted_le_add_spuriousStepTerm_v1_refuseCorrB0_lazy'
        C K hK_tot (ida o) (idb o) Dh encPt encT decT 0 qep q hℓ hDh hX hdec hinj hdum hz hD hq32
        (forgeStage2CellBucketSumPaper
          (lFig8 Dh encPt C protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 0)
          qep _root_.CryptoGames.SM.Construction.DeliverForge.sameHdrScheme
          (_root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)))
        δ hδ (B o) (hqB o) (fun InvPQ _ hInv_top =>
          (Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEHaltedCouple.evalDist_simulateQ_firstNEHalted'_le_sum_cells
            (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K rfl
            InvPQ hInv_top ℓ Dh hDh encPt encT decT (idsOf (ida o) (idb o)) ⟨rfl, rfl⟩
            hX hinj hdec 0 qep q (B o).refuseCorrB0).trans hsum_stage2)
    rw [← refuseCorrB0_eq] at hlazy
    exact hlazy
  rw [CryptoVerification.E2E.Signed.evalDist_bind_apply_lintegral]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
    lintegral_const, lintegral_const, evalDist_apply_univ_eq_one, mul_one, mul_one]
  have hmain := Computational.Proofs.E2E.MultiWireFig8Mix.forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv_mw
    C K hD hℓ Dh hDh encPt encT decT hinj hdum oa ida idb (0 : Pt) qep q hq32
    dfAdv hq_df hsh_df hg_df
  refine (add_le_add (add_le_add hmain le_rfl) le_rfl).trans_eq ?_
  exact forgeStage2BoundMW_eq_hiddenSaltMixAvgMW C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb
    (fun o => v1SessionRedsPaper (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
    R (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))
    (fun o => _root_.CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o))
    (funext hchall) hfs hbCka hbPrng hbFs hbCkaU hbPrngU hbFsU

private theorem hiddenSaltTrackHalted_mix_v1SessionRedsHaltedRaw_le_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hK_tot : Encaps1Total K) (hD : ∀ k x, C.D k (C.E k x) = x)
    (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (hz : ∀ x, Dh.dh x 0 = 0)
    (qep q : ℕ) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (B : α → _root_.CryptoGames.SM.Adversary (GhostState Bytes) (_root_.CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes)
    (hqB : ∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (B o) q) :
    𝒟[oa >>= fun o =>
        _root_.CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted
          (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
          (idsOf (ida o) (idb o)) 0 qep (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o))] {true} ≤
      hiddenSaltMixAvgMW C K ℓ Dh encPt encT decT 0 qep q δ oa ida idb
        (fun o => v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
        (fun o => CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) := by
  have hqR : ∀ o, _root_.CryptoGames.SM.MakesAtMostQueries (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) q := fun o => by
    rw [refuseCorrB0_eq]
    exact CryptoVerification.E2E.RefuseCorrB0.refuseCorrB0_queries (B o) q (hqB o)
  have hsim : ∀ o, (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q).simDeliverForge =
      Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q :=
    fun _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]
  exact hiddenSaltTermTrackHalted_mix_le_hiddenSaltMixAvgMW_of_dfReds
    ℓ C K hK_tot hD hℓ Dh hDh encPt encT decT hX hdec hinj hdum hz qep q hq32 δ hδ oa ida idb
    (fun o => v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q)
    B hqB
    (fun o => by
      rw [hsim o]
      exact Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_makesAtMostQueriesDF
        C K (ida o) (idb o) Dh encPt encT decT 0 qep q (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) (hqR o))
    (fun o => by
      rw [hsim o]
      exact Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_sendAtomicShortDF
        hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q _ (hqR o))
    (fun o => by
      rw [hsim o]
      exact Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_guardedSMDFShort
        hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q _ (hqR o))
    (fun o t _ tL => by
      rw [hsim o]
      exact le_of_eq
        (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
          hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q tL t _ (hqR o) hq32).symm)
    (fun o tL _ par => by
      rw [hsim o]
      exact le_of_eq
        (forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
          hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q tL par _ (hqR o) hq32).symm)
    (fun o => by
      rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]
      exact (v1SessionRedsPaper_challSimDF_eval ℓ hℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep q
        _ (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted_makesAtMostQueriesDF
          C K (ida o) (idb o) Dh encPt encT decT 0 qep q (CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o)) (hqR o))).symm)
    (fun _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
    (fun _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
    (fun _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
    (fun _ _ _ _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
    (fun _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
    (fun _ _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])
    (fun _ _ _ _ _ _ _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq])

/-- Multi-wire counterpart of `boolBias_gameRTrackHalted_session_mixAvg_dsl_le`: replaces per-slot
`wireOtccaAdvantage` sums with single multi-instance `multiWireOtccaAdvantage` per lookahead mode
(`M3` hoisting). -/
theorem boolBias_gameRTrackHalted_session_mixAvg_mw_dsl_le
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (ℓ : ℕ) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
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
    (hA : ∀ o ∈ support oa, _root_.CryptoGames.SM.MakesAtMostQueries (A o) q) :
    𝒟[oa >>= fun o =>
        Prod.fst <$>
          Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
            Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf
            C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C
                (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) (ida o) (idb o))
              ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)].boolBias ≤
      sessionAdvantageMixAvgMW ℓ (v1SessionRedsHaltedClamped (Pt := Pt) ℓ)
        C K Dh encPt encT decT qep q δ oa ida idb s A := by
  let spqr := CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K
  let adm := ratchetKeyAdmissible protoSignalCodec decT encT
  have hinj : Function.Injective encT := fun x y h =>
    Option.some.inj (by rw [← hdec x, ← hdec y, h])
  have hℓ31 : ℓ < 2 ^ 31 := by omega
  have h_clamp :
      𝒟[oa >>= fun o =>
        Prod.fst <$>
          Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
            Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf
            C.F K
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ (s o))
            3 qep (configRefuseEarlyBobCorr decT encT) (A o)] =
      𝒟[oa >>= fun o =>
        Prod.fst <$>
          Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
            Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf
            C.F K
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ (s o))
            3 (min qep (q + 4)) (configRefuseEarlyBobCorr decT encT) (A o)] :=
    evalDist_mixGameRTrackHalted_min_eq
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf
      C.F K (fun o => paramsIdsWithSpqr C spqr (ida o) (idb o)) (fun _ => rfl)
      ℓ 3 qep q s (configRefuseEarlyBobCorr decT encT) oa A hA
  rw [h_clamp]
  set qep_c := min qep (q + 4) with hqep_c
  clear_value qep_c
  refine (boolBias_mixSpkGen_le_sessionAdvantageMixAvgMW
    ℓ hℓ (v1SessionRedsHaltedRaw ℓ) C K hD Dh hDh encPt encT decT hdec hinj hdum
    qep_c q hq32 δ oa ida idb s
    (fun o B =>
      Prod.fst <$>
        Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
          Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf
          C.F K
          (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ (s o))
          3 qep_c (configRefuseEarlyBobCorr decT encT) B)
    (fun o B =>
      Prod.fst <$>
        Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
          Computational.Proofs.E2E.HaltedSessionChain.pqrOfSessionU
          C.F K
          (sessionSchemeU (paramsIdsWithSpqr C spqr (ida o) (idb o)) ℓ)
          3 qep_c (configRefuseEarlyBobCorr decT encT) B)
    (fun o B =>
      Prod.fst <$>
        Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
          Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.libsignalSessionPqrOf
          C.F K
          (libsignalSessionScheme (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) ℓ encPt 0)
          3 qep_c (configR1OnCurve adm) B)
    (fun o s' B =>
      Computational.Proofs.E2E.HaltedSpkDefs.spkLeakRedTrackHalted K
        (paramsIdsWithSpqr C spqr (ida o) (idb o)) Dh encPt encT decT qep_c s' B)
    (fun o B =>
      CryptoVerification.E2E.spkLeakRedU
        (Computational.Proofs.E2E.HaltedSpkDefs.spkLeakRedTrackHalted K)
        (paramsIdsWithSpqr C spqr (ida o) (idb o)) Dh encPt encT decT qep_c B)
    (fun o s' j B =>
      Computational.Proofs.E2E.HaltedSpkDefs.hop2PrgRedKTrackHalted
        (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ Dh encPt encT decT qep_c s' j B)
    (fun o s' j B =>
      Computational.Proofs.E2E.HaltedSpkDefs.hop2PrfRedKTrackHalted
        (paramsIdsWithSpqr C spqr (ida o) (idb o)) K ℓ Dh encT decT qep_c s' j B)
    (fun o B rc =>
      Computational.Proofs.E2E.HaltedSessionChain.uniformStartDistinguisherTrackHalted
        (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ (configR1OnCurve adm) qep_c B rc)
    (fun o B rc =>
      Computational.Proofs.E2E.HaltedSessionChain.epoch0DistinguisherTrackHalted
        (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ adm qep_c B rc)
    (fun o B =>
      Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.libsignalToModularSchemeSimHalted
        (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
        (idsOf (ida o) (idb o)) 0 qep_c B)
    (fun o B =>
      Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simCNoneWinEventHalted
        (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
        (idsOf (ida o) (idb o)) 0 qep_c B)
    (fun o B =>
      Computational.Proofs.E2E.HaltedSessionChain.eps0EventTrackHalted
        (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ encPt (0 : Pt) adm qep_c B)
    (fun o B =>
      _root_.CryptoGames.LibsignalSM.Proofs.Refinement.hiddenSaltGameTrackHalted
        (CryptoVerification.E2E.paramsV1 C K (ida o) (idb o)) K ℓ Dh encPt encT decT
        (idsOf (ida o) (idb o)) 0 qep_c B)
    A hA
    (Computational.Proofs.E2E.HaltedSpkSession.boolBias_mixSpkTrackHaltedWithSpqr_le_of_support
      C K hℓ31 Dh hDh encPt encT decT hX hdec hz qep_c q oa ida idb s A
      (fun o x P₁ P₂ => hker (s o) x P₁ P₂) hA)
    (fun o _ =>
      spkCostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt encT decT
        0 qep_c q)
    (fun B _ => by
      have href : ∀ o, (B o).refuseCorrB0 = CryptoVerification.E2E.RefuseB0.refuseCorrB0 (B o) :=
        fun o => (refuseCorrB0_eq (B o)).symm
      refine (Computational.Proofs.E2E.HaltedSessionChain.boolBias_mixUTrackHaltedWithSpqr_le
        C K spqr encPt (0 : Pt) encT decT qep_c oa ida idb B).trans_eq ?_
      simp_rw [href]
      rfl)
    (fun B hB =>
      boolBias_mixRTrackHalted_le_v1 C K hK hℓ Dh hDh encPt encT decT
        hX hdec hD hinj hdum hz (0 : Pt) qep_c q hq32 δ hδ oa ida idb B hB)
    (fun B hB =>
      Computational.Proofs.E2E.HaltedSessionChain.evalDist_mixEps0TrackHalted_le_v1
        C K hℓ Dh encPt encT decT hX hdec hinj hdum (0 : Pt) qep_c q oa ida idb B hB)
    (fun B hB =>
      hiddenSaltTrackHalted_mix_v1SessionRedsHaltedRaw_le_mw ℓ C K hK hD hℓ Dh hDh encPt encT
        decT hX hdec hinj hdum hz qep_c q hq32 δ hδ oa ida idb B hB)
    (fun o =>
      uniformEpoch0CostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt
        encT decT (0 : Pt) qep_c q)
    (fun o =>
      simFig8CostedEvalAgreesGen_v1SessionRedsHaltedRaw ℓ C K (ida o) (idb o) Dh encPt
        encT decT (0 : Pt) qep_c q)
    (fun o => by
      rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]
      exact (v1SessionRedsPaper_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans
        (v1SessionReds_fig8 ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm)
    (fun o => by
      rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]
      exact (v1SessionRedsPaper_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).trans
        (v1SessionReds_fs ℓ C K (ida o) (idb o) Dh encPt encT decT 0 qep_c q).symm)).trans ?_
  rw [hqep_c, CryptoVerification.E2E.v1SessionRedsHaltedClamped_eq]
  exact sessionAdvantageMixAvgMW_min_le_clamp ℓ (v1SessionRedsHaltedRaw ℓ)
    C K Dh encPt encT decT qep q δ oa ida idb s A

end Computational.Proofs.WordRAM.Form1.Composition.HeadlineSessionMix
