/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.MultiWireSessionBridge -- proof-setup: allow-public-import re-exports fsAeadMixtureBoundMW and fsAeadAuthMixtureCompBoundMW
public import Computational.Proofs.E2E.HeadlineComposed -- proof-setup: allow-public-import re-exports SimFig8CostedEvalAgreesGen and SessionCostedReductions
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds -- proof-setup: allow-public-import re-exports v1SessionRedsPaper and forgeStage2CellBucketSumPaper
public import Computational.Proofs.SessionCostedHalt -- proof-setup: allow-public-import re-exports clampSessionCostedReductions
import Computational.Proofs.SessionCostedDFStage2Auth
import Computational.Proofs.SessionCostedDFStage2Priv
import Computational.Proofs.E2E.Fig8Stage2MixHelpers
import Computational.Proofs.E2E.SignedFig8
import Computational.Proofs.E2E.SignedThm8
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket
import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim
import Computational.Proofs.HeadlineV1.Stage2BucketCKASwap
import Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap
import Computational.Proofs.WordRAM.Form1.Composition.SessionMixPRNG
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.BucketCKAEval
import Computational.Proofs.SessionCostedFig8.BucketCKASwap
import Computational.Proofs.SessionCostedFig8.BucketPRNGSwap
import Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
import Computational.Proofs.SessionCostedFig8.RedFSUniSafePost
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.CryptoGames.CKA.DHProof
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PrivRedQueries
import Computational.Proofs.CryptoGames.SM.BlankedPrivRed
import Computational.Proofs.CryptoGames.SM.BucketAuthBridge
import Computational.Proofs.CryptoGames.SM.Theorem1
import Computational.Proofs.CryptoGames.SM.Theorem6Libsignal
import Computational.Proofs.CryptoGames.SM.Theorem8.Stage2Bucket
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedPRNG3
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperBucketPRNG
import Computational.Proofs.CryptoGames.SM.Theorem12
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.SpecLemmas.Session.StatementComposed

/-!
# Multi-Wire Figure-8 & DeliverForge Stage-2 Mixture Bounds (`M3` Hoisting)

Untrusted, proofs only. Defines `fig8MixShortAuthV1MW` and `fig8MixShortPrivV1MW` using the
multi-instance wire OT-CCA bounds (`fsAeadAuthMixtureCompBoundMW`, `fsAeadMixtureBoundMW`), proves
their congruence/clamping/monotonicity lemmas, and exports the Stage-2 Figure-8 and `DeliverForge`
mixture bounds consumed by `HeadlineSessionMix`:
- `boolBias_mixFig8_of_simFig8_le_fig8MixShortV1MW`
- `evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1MW`
- `forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv_mw`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.MultiWireFig8Mix

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open _root_.CryptoGames (Party PRFPRNG)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme dhScheme_correct)
open _root_.CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open _root_.CryptoGames.LibsignalSM (Fig8Adv lBlank)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart dummyKey lChainPRG lFS lFig8 lSaltPRF32 lWire)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsAdv FsCostedReds evalTwoStage1 fsCostedRedsInst
  macForgeryTerm multiSlotAdvAuthCosted multiSlotAdvCosted pubToADCosted
  signalEncodeFits32_proto signalRoundTripShort_proto)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (GuardedSMDFShort SendMsgsOkDF
  challSimDF'Paper_guardedSMDFShort challSimDF'Paper_queries challSimDF'Paper_sendOk)
open _root_.CryptoVerification.E2E (Bytes SessionCostedReductions SimFig8CostedEvalAgreesGen
  ckaAdvantage_prefixAdvAvg_congr_of_support forgeStage2CellBucketSumPaper idsOf prefixAdvAvg
  prefixPrfAvg prefixPrgAvg prfAdvantage_prefixPrfAvg_congr_of_support
  prgAdvantage_prefixPrgAvg_congr_of_support prngAdvantage_prefixAdvAvg_congr_of_support
  v1SessionReds v1SessionRedsPaper)
open _root_.CryptoVerification.E2E.Signed (advAvg ckaBranch_avg prngBranch_avg)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB dhSchemeFb fsAtomicB)
open Computational.Proofs.E2E.MultiWireSessionBridge (fsAeadAuthMixtureCompBoundMW
  fsAeadMixtureBoundMW fsAeadMixtureBoundMW_inst_eq idsPairOf lFS_bound_mix_mw
  multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support)
open Computational.Proofs.E2E.Fig8Stage2MixHelpers (FsOkAtomic cka_boolDist_mix_eq_advantage
  evalDist_bind_apply_le_sum prng_boolDist_mix_eq_advantage)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductions
  clampSessionCostedReductions_fig8_challSim clampSessionCostedReductions_fig8_privRedB_of_lt
  clampSessionCostedReductions_fig8_redCKAAuth_of_mem
  clampSessionCostedReductions_fig8_redCKAPrivU_of_lt
  clampSessionCostedReductions_fig8_redCKAPriv_of_lt
  clampSessionCostedReductions_fig8_redFSAuth_of_mem
  clampSessionCostedReductions_fig8_redFSPrivCoin_of_lt
  clampSessionCostedReductions_fig8_redFSPriv_of_lt
  clampSessionCostedReductions_fig8_redPRNGAuth_of_mem
  clampSessionCostedReductions_fig8_redPRNGPriv_of_lt clampSessionCostedReductions_fs
  clampSessionCostedReductions_simFig8)
open Computational.Proofs.SpecLemmas.Session.StatementComposed (admissibleLastLeakGuesses_mono)

local instance instInhabitedOfZeroMWFig8 {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩

/-! ## 1. Multi-Wire Figure-8 Mixture Bounds (`fig8MixShortAuthV1MW`, `fig8MixShortPrivV1MW`) -/

/-- Multi-wire counterpart of `fig8MixShortAuthV1` (using `fsAeadAuthMixtureCompBoundMW` without
the per-slot wire sum or wasted factor of `2`). -/
@[expose] noncomputable def fig8MixShortAuthV1MW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv := fun o => (R o).simFig8.eval (fun _ => A o) ()
  let challAdv := fun o => (R o).fig8.challSim.eval (fun _ => simAdv o) ()
  2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
    (CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o => ((R o).fig8.redCKAAuth tL).eval (fun _ => challAdv o) ()) +
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGAuth tL t).eval (fun _ => challAdv o) ()) +
          ∑ j ∈ Finset.range (q + 1),
            fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
              (fun o => (R o).fs)
              (fun stage la o => ((R o).fig8.redFSAuth stage la j tL t).eval (fun _ => challAdv o) ()))) +
      8 * macForgeryTerm Z q)

/-- Multi-wire counterpart of `fig8MixShortPrivV1` (using `fsAeadMixtureBoundMW`). -/
@[expose] noncomputable def fig8MixShortPrivV1MW {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) : ℝ≥0∞ :=
  let qR := min (2 * q) (q + 2)
  let simAdv := fun o => (R o).simFig8.eval (fun _ => A o) ()
  2 * ∑ i ∈ Finset.range ((qep + 1) + 1),
    let privAdv := fun o => ((R o).fig8.privRedB i).eval (fun _ => simAdv o) ()
    ((∑ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
        (2 * CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
              (prefixAdvAvg oa fun o => ((R o).fig8.redCKAPriv tL i).eval (fun _ => privAdv o) ()) +
          2 * CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
              (prefixAdvAvg oa fun o => ((R o).fig8.redCKAPrivU tL i).eval (fun _ => privAdv o) ()) +
          2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
              (prefixAdvAvg oa fun o => ((R o).fig8.redPRNGPriv tL i).eval (fun _ => privAdv o) ()))) +
      fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
        (fun o => ((R o).fig8.redFSPriv i).eval (fun _ => privAdv o) ()) +
      2 * fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa qR q (fun o => (R o).fs)
        (fun o => ((R o).fig8.redFSPrivCoin i).eval (fun _ => privAdv o) ()))

/-! ## 2. Congruence, Clamping, and Monotonicity Helpers -/

theorem fsAuthMixCompMW_congr_support {Pt α : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR : ℕ)
    (R : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idOf o))
    (A₁ A₂ : Bool → Bool → α → FsAdv Pt ℓ)
    (hA : ∀ stage la, ∀ o ∈ support oa, A₁ stage la o = A₂ stage la o) :
    fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR R A₁ =
      fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR R A₂ := by
  unfold fsAeadAuthMixtureCompBoundMW
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (congrArg₂ (· + ·) ?_ ?_)
  · dsimp only
    set m := CryptoGames.FSAEAD.Thm5.slotToHybridHopIndex qR j
    set la := CryptoGames.FSAEAD.Thm5.isLookaheadHop m
    have h1 := prgAdvantage_prefixPrgAvg_congr_of_support (lChainPRG C.F (m / 2)) oa
      (fun o mt => evalTwoStage1 ((R o).prgRedAuth m) qR false
        (fun _ => pubToADCosted (R o) (A₁ false la o)) mt)
      (fun o mt => evalTwoStage1 ((R o).prgRedAuth m) qR false
        (fun _ => pubToADCosted (R o) (A₂ false la o)) mt)
      (fun o ho => by rw [hA false la o ho])
    have h2 := prfAdvantage_prefixPrfAvg_congr_of_support (lSaltPRF32 C.F) oa
      (fun o => (R o).lSaltRed.eval (fun _ => ((R o).slotSaltRed m).eval
        (fun _ => multiSlotAdvAuthCosted qR (R o) la (A₁ false la o)) ()) ())
      (fun o => (R o).lSaltRed.eval (fun _ => ((R o).slotSaltRed m).eval
        (fun _ => multiSlotAdvAuthCosted qR (R o) la (A₂ false la o)) ()) ())
      (fun o ho => by rw [hA false la o ho])
    rw [h1, h2]
  · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support C protoSignalCodec ℓ encT oa
      _ _ fun o ho => by rw [hA true false o ho]
  · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support C protoSignalCodec ℓ encT oa
      _ _ fun o ho => by rw [hA true true o ho]

theorem fsPrivMixMW_congr_support {Pt α : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) {encT : Pt → PublicKey} (oa : ProbComp α)
    {idOf : α → Party → IdentityKey} (qR qd : ℕ)
    (R : ∀ o, FsCostedReds C protoSignalCodec ℓ encT (idOf o))
    (A₁ A₂ : α → FsAdv Pt ℓ)
    (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    fsAeadMixtureBoundMW C protoSignalCodec ℓ oa qR qd R A₁ =
      fsAeadMixtureBoundMW C protoSignalCodec ℓ oa qR qd R A₂ := by
  unfold fsAeadMixtureBoundMW
  refine congrArg (· + 4 * ((qd : ℝ≥0∞) * CryptoGames.Ratchet.LibsignalInst.macForgeryProb C.F))
    (congrArg (2 * ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (congrArg₂ (· + ·) ?_ ?_)))
  · dsimp only
    set m := CryptoGames.FSAEAD.Thm5.slotToHybridHopIndex qR j
    set la := CryptoGames.FSAEAD.Thm5.isLookaheadHop m
    have h1 := prgAdvantage_prefixPrgAvg_congr_of_support (lChainPRG C.F (m / 2)) oa
      (fun o mt => evalTwoStage1 ((R o).prgRedZero m) qR false
        (fun _ => pubToADCosted (R o) (A₁ o)) mt)
      (fun o mt => evalTwoStage1 ((R o).prgRedZero m) qR false
        (fun _ => pubToADCosted (R o) (A₂ o)) mt)
      (fun o ho => by rw [hA o ho])
    have h2 := prfAdvantage_prefixPrfAvg_congr_of_support (lSaltPRF32 C.F) oa
      (fun o => (R o).lSaltRed.eval (fun _ => ((R o).slotSaltRed m).eval
        (fun _ => multiSlotAdvCosted qR (R o) la (A₁ o)) ()) ())
      (fun o => (R o).lSaltRed.eval (fun _ => ((R o).slotSaltRed m).eval
        (fun _ => multiSlotAdvCosted qR (R o) la (A₂ o)) ()) ())
      (fun o ho => by rw [hA o ho])
    rw [CryptoVerification.E2E.fsChainPrgMixtureTerm, CryptoVerification.E2E.fsChainPrgMixtureTerm,
      h1, h2]
  · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support C protoSignalCodec ℓ encT oa
      _ _ fun o ho => by rw [hA o ho]
  · exact multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support C protoSignalCodec ℓ encT oa
      _ _ fun o ho => by rw [hA o ho]

theorem fig8MixShortAuthV1MW_congr_of_support
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A₁ =
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A₂ := by
  unfold fig8MixShortAuthV1MW
  dsimp only
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun tL _ => ?_)
  refine congrArg (· + 8 * macForgeryTerm Z q) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t _ => ?_))
  · exact ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch tL) oa
      _ _ fun o ho => by rw [hA o ho]
  · refine congrArg₂ (· + ·) (congrArg (2 * ·) ?_) (Finset.sum_congr rfl fun j _ => ?_)
    · exact prngAdvantage_prefixAdvAvg_congr_of_support (rootPRNG Z.F encPt) oa
        _ _ fun o ho => by rw [hA o ho]
    · exact fsAuthMixCompMW_congr_support Z ℓ oa (min (2 * q) (q + 2))
        (fun o => (R o).fs) _ _ fun _ _ o ho => by rw [hA o ho]

theorem fig8MixShortPrivV1MW_congr_of_support
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A₁ A₂ : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : ∀ o ∈ support oa, A₁ o = A₂ o) :
    fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A₁ =
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A₂ := by
  unfold fig8MixShortPrivV1MW
  dsimp only
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun tL _ => ?_) ?_) (congrArg (2 * ·) ?_)
  · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (2 * ·) ?_) (congrArg (2 * ·) ?_))
      (congrArg (2 * ·) ?_)
    · exact ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch tL) oa
        _ _ fun o ho => by rw [hA o ho]
    · exact ckaAdvantage_prefixAdvAvg_congr_of_support (dhScheme Dh) 1 (healEpoch tL) oa
        _ _ fun o ho => by rw [hA o ho]
    · exact prngAdvantage_prefixAdvAvg_congr_of_support (rootPRNG Z.F encPt) oa
        _ _ fun o ho => by rw [hA o ho]
  · exact fsPrivMixMW_congr_support Z ℓ oa (min (2 * q) (q + 2)) q
      (fun o => (R o).fs) _ _ fun o ho => by rw [hA o ho]
  · exact fsPrivMixMW_congr_support Z ℓ oa (min (2 * q) (q + 2)) q
      (fun o => (R o).fs) _ _ fun o ho => by rw [hA o ho]

theorem fig8MixShortAuthV1MW_mono_qep
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂) (q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep₁ q oa ida idb R A ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep₂ q oa ida idb R A := by
  unfold fig8MixShortAuthV1MW
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hsub := admissibleLastLeakGuesses_mono (2 + 1)
    (t₁ := (qep₁ + 1) + 1) (t₂ := (qep₂ + 1) + 1) (by omega)
  refine (Finset.sum_le_sum fun tL _ => add_le_add (add_le_add le_rfl
    (Finset.sum_le_sum_of_subset
      (Finset.Ico_subset_Ico_right (a := healEpoch tL) (by omega)))) le_rfl).trans
    (Finset.sum_le_sum_of_subset hsub)

theorem fig8MixShortPrivV1MW_mono_qep
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep₁ qep₂ : ℕ} (hqep : qep₁ ≤ qep₂) (q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep₁ q oa ida idb R A ≤
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep₂ q oa ida idb R A := by
  unfold fig8MixShortPrivV1MW
  dsimp only
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) zero_le

theorem fig8MixShortAuthV1MW_clampSessionCostedReductions_eq
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep qep_c : ℕ} (hqep : qep ≤ qep_c) (q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb
        (fun o => clampSessionCostedReductions qep_c (R o)) A =
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  have hsub := admissibleLastLeakGuesses_mono (2 + 1)
    (t₁ := (qep + 1) + 1) (t₂ := (qep_c + 1) + 1) (by omega)
  have hIco : ∀ tL, Finset.Ico (healEpoch tL) ((qep + 1) + 2) ⊆
      Finset.Ico (healEpoch tL) ((qep_c + 1) + 2) :=
    fun _ => Finset.Ico_subset_Ico_right (by omega)
  unfold fig8MixShortAuthV1MW
  dsimp only
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun tL htL => ?_)
  have htL_c := hsub htL
  refine congrArg (· + 8 * macForgeryTerm Z q) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t ht => ?_))
  · simp only [clampSessionCostedReductions_simFig8, clampSessionCostedReductions_fig8_challSim,
      clampSessionCostedReductions_fig8_redCKAAuth_of_mem qep_c _ htL_c]
  · have ht_c := hIco tL ht
    simp only [clampSessionCostedReductions_fs, clampSessionCostedReductions_simFig8,
      clampSessionCostedReductions_fig8_challSim,
      clampSessionCostedReductions_fig8_redPRNGAuth_of_mem qep_c _ htL_c ht_c,
      clampSessionCostedReductions_fig8_redFSAuth_of_mem qep_c _ htL_c ht_c]

theorem fig8MixShortPrivV1MW_clampSessionCostedReductions_eq
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {qep qep_c : ℕ} (hqep : qep ≤ qep_c) (q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb
        (fun o => clampSessionCostedReductions qep_c (R o)) A =
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  unfold fig8MixShortPrivV1MW
  dsimp only
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun i hi => ?_)
  have hi_c : i < (qep_c + 1) + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
  simp only [clampSessionCostedReductions_fs, clampSessionCostedReductions_simFig8,
    clampSessionCostedReductions_fig8_privRedB_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redCKAPriv_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redCKAPrivU_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redPRNGPriv_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redFSPriv_of_lt qep_c _ hi_c,
    clampSessionCostedReductions_fig8_redFSPrivCoin_of_lt qep_c _ hi_c]

/-! ## 3. Multi-Wire Figure-8 Stage-2 Privacy & Authentication Bounds -/

private theorem fsMixBias_le_fsAeadMixtureBoundMW_of_fsOk {Pt α : Type} [DecidableEq Pt]
    (Z : Crypto) (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (qR qd : ℕ)
    (hqR32 : qR + 25002 < 2 ^ 32)
    (Rfs : ∀ o, FsCostedReds Z protoSignalCodec ℓ encT (idOf o))
    (hRfs : ∀ o, Rfs o = fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR)
    (B_cost B_sem : α → FsAdv Pt ℓ)
    (hEq : (oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_cost o)) =ᵈ
      (oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_sem o)))
    (hOk : ∀ o, FsOkAtomic ℓ qR qd (B_cost o)) :
    𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) (B_sem o)].boolBias ≤
      fsAeadMixtureBoundMW Z protoSignalCodec ℓ oa qR qd Rfs B_cost := by
  rw [← hEq.evalDist_eq,
    show Rfs = (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) qR) from funext hRfs,
    fsAeadMixtureBoundMW_inst_eq Z ℓ encT oa idOf qR qd hℓ hinj B_cost
      (fun o => (hOk o).1.1) (fun o => (hOk o).2)]
  exact lFS_bound_mix_mw Z hD protoSignalCodec signalRoundTripShort_proto
    signalEncodeFits32_proto ℓ (by omega) encT hinj hdum oa idOf 25000 le_rfl
    B_cost qR qd (fun o => (hOk o).1.1) (fun o => (hOk o).1.2.1) hqR32
    (fun o => (hOk o).1.2.2.1) (fun o => (hOk o).1.2.2.2.1)
    (fun o => (hOk o).1.2.2.2.2.1) (fun o => (hOk o).1.2.2.2.2.2)

private theorem fig8MixPriv_le_fig8MixShortPrivV1MW_of_fig8Eval
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hFs : ∀ o, (R o).fs =
      fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) (min (2 * q) (q + 2)))
    (heqSim : ∀ o ∈ support oa,
      CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
        ((R o).simFig8.eval (fun _ => A o) ()))
    (hCKAPriv : ∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o =>
          ((R o).fig8.redCKAPriv tL i).eval
            (fun _ => ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()) =
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o =>
          CryptoGames.SM.Construction.redCKAPriv (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL i
            (CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) ((R o).simFig8.eval (fun _ => A o) ()))))
    (hCKAPrivU : ∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o =>
          ((R o).fig8.redCKAPrivU tL i).eval
            (fun _ => ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()) =
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o =>
          CryptoGames.SM.Construction.redCKAPrivU (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL i
            (CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) ((R o).simFig8.eval (fun _ => A o) ()))))
    (hPRNGPriv : ∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (prefixAdvAvg oa fun o =>
          ((R o).fig8.redPRNGPriv tL i).eval
            (fun _ => ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()) =
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (prefixAdvAvg oa fun o =>
          CryptoGames.SM.Construction.redPRNGPriv (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL i
            (CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) ((R o).simFig8.eval (fun _ => A o) ()))))
    (hFSPrivEq : ∀ i < (qep + 1) + 1,
      (oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000)
        (((R o).fig8.redFSPriv i).eval
          (fun _ => ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ())) =ᵈ
      (oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000)
        (CryptoGames.SM.Construction.redFSPrivUni (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) i
          (CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) ((R o).simFig8.eval (fun _ => A o) ())))))
    (hFSPrivOk : ∀ i < (qep + 1) + 1, ∀ o,
      FsOkAtomic ℓ (min (2 * q) (q + 2)) q
        (((R o).fig8.redFSPriv i).eval
          (fun _ => ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()))
    (hFSPrivCoinEq : ∀ i < (qep + 1) + 1,
      (oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000)
        (((R o).fig8.redFSPrivCoin i).eval
          (fun _ => ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ())) =ᵈ
      (oa >>= fun o => CryptoGames.FSAEAD.game (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000)
        (CryptoGames.SM.Construction.redFSPrivUniCoin (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) i
          (CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) ((R o).simFig8.eval (fun _ => A o) ())))))
    (hFSPrivCoinOk : ∀ i < (qep + 1) + 1, ∀ o,
      FsOkAtomic ℓ (min (2 * q) (q + 2)) q
        (((R o).fig8.redFSPrivCoin i).eval
          (fun _ => ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ())) :
    𝒟[oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) (2 + 1) (qep + 1) CryptoGames.SM.Config.h2
        ((R o).simFig8.eval (fun _ => A o) ())].boolBias ≤
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  have hqR32 : min (2 * q) (q + 2) + 25002 < 2 ^ 32 := by omega
  have h18 := CryptoGames.SM.lemma18_h2_blank_mix_stage2
    (fun o => lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
    (2 + 1) (qep + 1) (by omega) oa (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (lBlank ℓ)
    (fun _ _ h => congrArg (·, default) h)
    (fun o => (R o).simFig8.eval (fun _ => A o) ()) heqSim
  refine h18.trans ?_
  unfold fig8MixShortPrivV1MW
  dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) zero_le
  have hi' : i < (qep + 1) + 1 := Finset.mem_range.mp hi
  have h12 := CryptoGames.SM.Construction.theorem12_stage2_mix
    (dhScheme Dh) (rootPRNG Z.F encPt) lam 1 (qep + 1) (dhScheme_correct Dh hDh) oa
    (fun o => lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) i
    (fun o => CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) ((R o).simFig8.eval (fun _ => A o) ()))
  refine h12.trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine le_of_eq (Finset.sum_congr rfl fun tL htL => ?_)
    rw [cka_boolDist_mix_eq_advantage, cka_boolDist_mix_eq_advantage,
      prng_boolDist_mix_eq_advantage,
      ← hCKAPriv i hi' tL htL, ← hCKAPrivU i hi' tL htL, ← hPRNGPriv i hi' tL htL]
  · exact fsMixBias_le_fsAeadMixtureBoundMW_of_fsOk Z hD hℓ encT hinj hdum oa
      (fun o => idsOf (ida o) (idb o)) (min (2 * q) (q + 2)) q hqR32
      (fun o => (R o).fs) hFs _ _ (hFSPrivEq i hi') (hFSPrivOk i hi')
  · exact mul_le_mul_of_nonneg_left
      (fsMixBias_le_fsAeadMixtureBoundMW_of_fsOk Z hD hℓ encT hinj hdum oa
        (fun o => idsOf (ida o) (idb o)) (min (2 * q) (q + 2)) q hqR32
        (fun o => (R o).fs) hFs _ _ (hFSPrivCoinEq i hi') (hFSPrivCoinOk i hi'))
      zero_le

private theorem fig8MixAuth_le_fig8MixShortAuthV1MW_of_fig8Eval
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    {ℓ : ℕ} (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (h9 : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1), ∀ o,
      CryptoGames.SM.BucketAuthBridge.bucketAuthAdvantage
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
        (2 + 1) (qep + 1) tL
        (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ())) ≤
      𝒟[CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) false
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redCKAAuthBucket
          (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL
          (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ())))] {true})
    (hCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o =>
          ((R o).fig8.redCKAAuth tL).eval
            (fun _ => (R o).fig8.challSim.eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()) =
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (prefixAdvAvg oa fun o =>
          Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redCKAAuthBucket
            (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL
            (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ()))))
    (hPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (prefixAdvAvg oa fun o =>
          Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redPRNGAuthBucketHybrid
            (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL t
            (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ()))) ≤
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (prefixAdvAvg oa fun o =>
          ((R o).fig8.redPRNGAuth tL t).eval
            (fun _ => (R o).fig8.challSim.eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()))
    (hFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      𝒟[oa >>= fun o =>
          Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.localAuthBucketMainPar
            (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL false
            (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ()))] {true} +
        𝒟[oa >>= fun o =>
          Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.localAuthBucketMainPar
            (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL true
            (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ()))] {true} +
        𝒟[oa >>= fun o =>
          Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.localAuthBucketForgedHdrPar
            (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL false
            (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ()))] {true} +
        𝒟[oa >>= fun o =>
          Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.localAuthBucketForgedHdrPar
            (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL true
            (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ()))] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        ∑ j ∈ Finset.range (q + 1),
          fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
            (fun o => (R o).fs)
            (fun stage la o =>
              ((R o).fig8.redFSAuth stage la j tL t).eval
                (fun _ => (R o).fig8.challSim.eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ())) +
        8 * macForgeryTerm Z q) :
    2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      𝒟[oa >>= fun o =>
        CryptoGames.SM.BucketAuthBridge.bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
          (2 + 1) (qep + 1) tL
          (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ()))] {true} ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  unfold fig8MixShortAuthV1MW
  dsimp only
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tL htL => ?_) zero_le
  set B : α → Fig8Adv Pt ℓ := fun o =>
    CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) ((R o).simFig8.eval (fun _ => A o) ())
  have hHop1 :
      𝒟[oa >>= fun o =>
          CryptoGames.SM.BucketAuthBridge.bucketAuthGame
            (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
            (2 + 1) (qep + 1) tL (B o)] {true} ≤
        𝒟[oa >>= fun o =>
          CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) false
            (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redCKAAuthBucket
              (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL (B o))] {true} :=
    CryptoGames.SM.Construction.AuthL11.evalDist_bind_mono oa _ _ fun o _ => h9 tL htL o
  set pT := 𝒟[oa >>= fun o =>
    CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) true
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redCKAAuthBucket
        (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL (B o))]
  set pF := 𝒟[oa >>= fun o =>
    CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) false
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redCKAAuthBucket
        (dhScheme Dh) (rootPRNG Z.F encPt)
        (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL (B o))]
  have hSplitCKA : pF {true} ≤ pT.boolDist pF + pT {true} := by
    rw [Measure.boolDist_comm, add_comm]
    exact Measure.apply_true_le_add_boolDist pF pT
  have hCKAEq :
      pT.boolDist pF =
        CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o =>
            ((R o).fig8.redCKAAuth tL).eval
              (fun _ => (R o).fig8.challSim.eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()) := by
    rw [cka_boolDist_mix_eq_advantage, ← hCKAAuth tL htL]
  have hHop2 := Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.cka_branch_true_redCKAAuthBucket_mix_le_sum_two_mul_prng_add_par
    (dhScheme Dh) (rootPRNG Z.F encPt) lam 1 (qep + 1) (dhScheme_correct Dh hDh) oa
    (fun o => lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) tL htL B
  have hPRNGSum :
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        2 * (𝒟[oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) true
              (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redPRNGAuthBucketHybrid
                (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL t (B o))].boolDist
          𝒟[oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) false
              (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redPRNGAuthBucketHybrid
                (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000) lam 1 (qep + 1) tL t (B o))])) ≤
      ∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o =>
            ((R o).fig8.redPRNGAuth tL t).eval
              (fun _ => (R o).fig8.challSim.eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()) := by
    refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ zero_le
    rw [prng_boolDist_mix_eq_advantage]
    exact hPRNGAuth tL htL t ht
  have hHop23 :
      pT {true} ≤
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (2 * PRFPRNG.advantage (rootPRNG Z.F encPt)
                (prefixAdvAvg oa fun o =>
                  ((R o).fig8.redPRNGAuth tL t).eval
                    (fun _ => (R o).fig8.challSim.eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()) +
              ∑ j ∈ Finset.range (q + 1),
                fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa (min (2 * q) (q + 2))
                  (fun o => (R o).fs)
                  (fun stage la o =>
                    ((R o).fig8.redFSAuth stage la j tL t).eval
                      (fun _ => (R o).fig8.challSim.eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) ()) ()))) +
          8 * macForgeryTerm Z q := by
    have hReassoc : ∀ s a b c d : ℝ≥0∞, s + a + b + c + d = s + (a + b + c + d) :=
      fun _ _ _ _ _ => by ac_rfl
    rw [hReassoc] at hHop2
    refine hHop2.trans ?_
    refine (add_le_add hPRNGSum (hFSAuth tL htL)).trans_eq ?_
    rw [← add_assoc, ← Finset.sum_add_distrib]
  calc
    𝒟[oa >>= fun o => CryptoGames.SM.BucketAuthBridge.bucketAuthGame
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
        (2 + 1) (qep + 1) tL (B o)] {true}
      ≤ pF {true} := hHop1
    _ ≤ pT.boolDist pF + pT {true} := hSplitCKA
    _ ≤ _ := by
      rw [hCKAEq]
      refine (add_le_add le_rfl hHop23).trans (le_of_eq ?_)
      rw [← add_assoc]

theorem fig8MixAuth_of_simFig8_le_fig8MixShortAuthV1MW
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hqSim : ∀ o, CryptoGames.SM.MakesAtMostQueries ((R o).simFig8.eval (fun _ => A o) ()) q)
    (hshSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hgSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort ((R o).simFig8.eval (fun _ => A o) ()))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs) :
    letI : MeasurableSpace α := ⊤
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
    (hDh : Dh.Commutes) →
    2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      𝒟[oa >>= fun o =>
        CryptoGames.SM.BucketAuthBridge.bucketAuthGame
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
          (2 + 1) (qep + 1) tL
          (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o))] {true} ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  intro simAdv hDh
  let _ : MeasurableSpace α := ⊤
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  let B0 : ℕ := (q + 1) * (maxForwardJumps + 1)
  let B : α → Fig8Adv Pt ℓ := fun o => CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o)
  have hChallField : ∀ o, (R o).fig8.challSim =
      (Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst Dh encPt Z protoSignalCodec ℓ
        encT (idOf o) lam (qep + 1) q).challSim := fun o => by rw [hfig8 o]; rfl
  have hCKAField : ∀ o, (R o).fig8.redCKAAuth =
      (Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst Dh encPt Z protoSignalCodec ℓ
        encT (idOf o) lam (qep + 1) q).redCKAAuth := fun o => by rw [hfig8 o]; rfl
  have hFsInst : ∀ o, (R o).fs =
      fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) (min (2 * q) (q + 2)) :=
    fun o => by rw [hfs o]; rfl
  have hChallEq : ∀ o,
      (R o).fig8.challSim.eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) () = B o := fun o => by
    rw [hChallField o]
    exact Computational.Proofs.SessionCostedFig8.BundlesEval.fig8RedsInst_challSim_eval
      Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q (simAdv o) (hqSim o)
  have hqB : ∀ o, CryptoGames.SM.MakesAtMostQueries (B o) q := fun o =>
    CryptoGames.SM.Thm1.challSim_queries (2 + 1) (qep + 1) (simAdv o) q (hqSim o)
  have heqB : ∀ o, CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (B o) :=
    fun o => CryptoGames.LibsignalSM.Proofs.RestrictedReds.challSim_equalPub (2 + 1) (qep + 1)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (simAdv o)
  have hshB0 : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.SessionShort.challSim_sendOk (2 + 1) (qep + 1)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (simAdv o) (hshSim o)
  have hshB : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr
      (by rintro (_ | ((((_ | _) | _) | _) | _)) <;> rfl) (hshB0 o)
  have hgB : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort (B o) := fun o =>
    CryptoGames.LibsignalSM.Proofs.SessionShort.challSim_guardedSMShort (2 + 1) (qep + 1) (simAdv o) (hgSim o)
  refine fig8MixAuth_le_fig8MixShortAuthV1MW_of_fig8Eval
    Z K Dh hDh encPt encT decT lam qep q oa ida idb R A ?_ ?_ ?_ ?_
  · intro tL _ o
    exact CryptoGames.SM.Construction.lemma9_bucket_at (dhScheme Dh) (rootPRNG Z.F encPt)
      (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1)
      (dhScheme_correct Dh hDh) tL (B o)
  · intro tL _
    simp only [hChallEq]
    change CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (advAvg oa _) =
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (advAvg oa _)
    simp only [hCKAField]
    rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.ckaAdvantage_advAvg_congr
      (dhScheme Dh) 1 (healEpoch tL) oa fun o =>
        Computational.Proofs.SessionCostedFig8.BundlesEval.fig8RedsInst_redCKAAuth_coinSimEquiv
          Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q tL (B o)]
    rw [CryptoGames.CKA.advantage_eq_boolDist, CryptoGames.CKA.advantage_eq_boolDist,
      ckaBranch_avg, ckaBranch_avg, ckaBranch_avg, ckaBranch_avg]
    have hBr : ∀ b,
        (oa >>= fun o => CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) b
          ((CryptoGames.SM.Construction.redCKAAuthBucketProg (q + 1) B0 1 (qep + 1)
              maxForwardJumps tL :
            ReductionDsl.CostedReduction
              (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt Z Dh encPt encT
                (idOf o) lam B0)
              (CryptoGames.CKA.ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
                (BitVec 256) (BitVec 256) (BitVec 256)
                (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
                (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
                ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
              _ _ .unit .unit .bool .bool).eval (fun _ => B o) ())) =
        (oa >>= fun o => CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) b
          (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth.redCKAAuthBucket
            (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
            lam 1 (qep + 1) tL (B o))) :=
      fun b => bind_congr fun o => by
        rw [Computational.Proofs.SessionCostedFig8.BucketCKAEval.redCKAAuthBucketProg_eval_atomic
          Dh encPt Z ℓ encT (idOf o) lam (qep + 1) q tL (B o) (hqB o),
          ← CryptoVerification.LibsignalSession.Fig8SchemeBridge.ckaBranch_dhSchemeFb_eq]
        exact Computational.Proofs.SessionCostedFig8.BucketCKASwap.ckaBranch_redCKAAuthBucket_atomic_eq
          Dh (rootPRNG Z.F encPt) Z ℓ encT (idOf o) lam B0 q 1 (healEpoch tL) (qep + 1) tL b
          (Nat.le_refl _) (B o) q (hqB o) (Nat.le_refl q) (hshB0 o)
    rw [hBr true, hBr false]; rfl
  · intro tL _ t _
    simp only [hChallEq]
    refine le_of_eq ?_
    symm
    change PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _) =
      PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _)
    have hPRNGCoin : ∀ o,
        Computational.Proofs.ReductionDsl.PureAuxMacroLift.CoinSimEquiv _
          (((R o).fig8.redPRNGAuth tL t).eval (fun _ => B o) ())
          ((Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg
              (q + 1) B0 1 (qep + 1) maxForwardJumps tL t :
            ReductionDsl.CostedReduction
              (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt Z Dh encPt encT
                (idOf o) lam B0)
              (PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
                (BitVec 256) (BitVec 256) (BitVec 256)
                (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
                (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
                ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
              _ _ .unit .unit .bool .bool).eval (fun _ => B o) ()) := fun o => by
      rw [hfig8 o]
      exact Computational.Proofs.SessionCostedFig8.BundlesEval.compilePrngAtomic_coinSimEquiv
        ℓ Pt Z Dh encPt encT (idOf o) lam hℓ B0 _ (B o)
    rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.prngAdvantage_advAvg_congr
      (rootPRNG Z.F encPt) oa hPRNGCoin]
    rw [PRFPRNG.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist,
      prngBranch_avg, prngBranch_avg, prngBranch_avg, prngBranch_avg]
    have hBr : ∀ b,
        (oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) b
          ((Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg
              (q + 1) B0 1 (qep + 1) maxForwardJumps tL t :
            ReductionDsl.CostedReduction
              (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt Z Dh encPt encT
                (idOf o) lam B0)
              (PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
                (BitVec 256) (BitVec 256) (BitVec 256)
                (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
                (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
                ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
              _ _ .unit .unit .bool .bool).eval (fun _ => B o) ())) =
        (oa >>= fun o => PRFPRNG.branch (rootPRNG Z.F encPt) b
          (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybrid
            (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
            lam 1 (qep + 1) tL t (B o))) :=
      fun b => bind_congr fun o => by
        rw [Computational.Proofs.SessionCostedFig8.BucketPRNGSwap.redPRNGAuthBucketHybridProg_branch_eval_atomic
          Dh encPt Z ℓ encT (idOf o) lam (qep + 1) q tL t (B o) (hqB o) b,
          Computational.Proofs.SessionCostedFig8.BucketPRNGSwap.redPRNGAuthBucketHybrid_atomic_eq
            Dh (rootPRNG Z.F encPt) Z ℓ encT (idOf o) lam B0 q 1 (qep + 1) tL t
            (Nat.le_refl _) (B o) q (hqB o) (Nat.le_refl q) (hshB0 o)]
    rw [hBr true, hBr false]; rfl
  · intro tL _
    exact Computational.Proofs.SessionCostedDFStage2Auth.localAuthBucketMix_par_le_sum_fsAeadAuthMixtureCompBoundMW
      Z hD hℓ Dh hDh encPt encT hinj hdum oa idOf lam (qep + 1) q hq32
      (fun o => (R o).fs) hFsInst tL B hqB heqB hshB hgB
      (fun stage la j t o =>
        ((R o).fig8.redFSAuth stage la j tL t).eval
          (fun _ => (R o).fig8.challSim.eval (fun _ => simAdv o) ()) ())
      (fun j t _ _ _ stage la o => by
        rw [hChallEq o, hfig8 o]
        rfl)

theorem fig8MixPriv_of_simFig8_le_fig8MixShortPrivV1MW
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hqSim : ∀ o, CryptoGames.SM.MakesAtMostQueries ((R o).simFig8.eval (fun _ => A o) ()) q)
    (hshSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((R o).simFig8.eval (fun _ => A o) ()))
    (hgSim : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort ((R o).simFig8.eval (fun _ => A o) ()))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs) :
    letI : MeasurableSpace α := ⊤
    let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
    (hDh : Dh.Commutes) →
    (∀ o ∈ support oa,
      CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (simAdv o)) →
    𝒟[oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) (2 + 1) (qep + 1) CryptoGames.SM.Config.h2 (simAdv o)].boolBias ≤
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  intro simAdv hDh heqSim
  let _ : MeasurableSpace α := ⊤
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  let Rfig8 : ∀ o, CryptoVerification.LibsignalSession.Fig8CostedReds Dh encPt Z protoSignalCodec ℓ
      encT (idOf o) lam :=
    fun o => Computational.Proofs.SessionCostedFig8.Bundles.fig8RedsInst Dh encPt Z
      protoSignalCodec ℓ encT (idOf o) lam (qep + 1) q
  have hPrivBField : ∀ o, (R o).fig8.privRedB = (Rfig8 o).privRedB := fun o => by rw [hfig8 o]; rfl
  have hCKAPrivField : ∀ o, (R o).fig8.redCKAPriv = (Rfig8 o).redCKAPriv := fun o => by rw [hfig8 o]; rfl
  have hCKAPrivUField : ∀ o, (R o).fig8.redCKAPrivU = (Rfig8 o).redCKAPrivU := fun o => by rw [hfig8 o]; rfl
  have hPRNGPrivField : ∀ o, (R o).fig8.redPRNGPriv = (Rfig8 o).redPRNGPriv := fun o => by rw [hfig8 o]; rfl
  have hFSPrivField : ∀ o, (R o).fig8.redFSPriv = (Rfig8 o).redFSPriv := fun o => by rw [hfig8 o]; rfl
  have hFSPrivCoinField : ∀ o, (R o).fig8.redFSPrivCoin = (Rfig8 o).redFSPrivCoin := fun o => by rw [hfig8 o]; rfl
  have hFsInst : ∀ o, (R o).fs =
      fsCostedRedsInst Z protoSignalCodec ℓ encT (idOf o) (min (2 * q) (q + 2)) :=
    fun o => by rw [hfs o]; rfl
  let privAdv : ℕ → α → Fig8Adv Pt ℓ := fun i o =>
    CryptoGames.SM.ThmB.privRedB (2 + 1) (qep + 1) i (lBlank ℓ) ((R o).simFig8.eval (fun _ => A o) ())
  have hPrivEq : ∀ i o,
      ((R o).fig8.privRedB i).eval (fun _ => (R o).simFig8.eval (fun _ => A o) ()) () = privAdv i o :=
    fun i o => by
      rw [hPrivBField o]
      exact Computational.Proofs.SessionCostedFig8.BundlesEval.fig8RedsInst_privRedB_eval
        Dh encPt Z protoSignalCodec ℓ hℓ encT (idOf o) lam (qep + 1) q i (simAdv o) (hqSim o)
  have hqPriv : ∀ i o, CryptoGames.SM.MakesAtMostQueries (privAdv i o) q := fun i o =>
    CryptoGames.LibsignalSM.Proofs.PrivRedQueries.privRedB_queries
      (2 + 1) (qep + 1) i (lBlank ℓ) (simAdv o) q (hqSim o)
  have hshPriv : ∀ i o, CryptoGames.LibsignalSM.Proofs.SessionShort.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (privAdv i o) :=
    fun i o =>
      CryptoGames.LibsignalSM.Proofs.SessionShort.privRedB_sendOk (2 + 1) (qep + 1) i
        (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
        (lBlank ℓ) (fun _ => rfl) (simAdv o) (hshSim o)
  refine fig8MixPriv_le_fig8MixShortPrivV1MW_of_fig8Eval
    Z K hD hℓ Dh hDh encPt encT decT hinj hdum lam qep q hq32 oa ida idb R A hFsInst heqSim
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _ tL _
    simp only [hPrivEq i, hCKAPrivField]
    change CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (advAvg oa _) =
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (advAvg oa _)
    exact CryptoVerification.LibsignalSession.fig8RedsInst_redCKAPriv_advAvg_advantage
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT oa idOf lam (qep + 1) q (healEpoch tL) tL i
      (privAdv i) (hqPriv i) (hshPriv i)
  · intro i _ tL _
    simp only [hPrivEq i, hCKAPrivUField]
    change CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (advAvg oa _) =
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL) (advAvg oa _)
    exact Computational.Proofs.SessionCostedDFStage2Priv.fig8RedsInst_redCKAPrivU_semantic_advAvg_advantage
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT oa idOf lam (qep + 1) q (healEpoch tL) tL i
      (privAdv i) (hqPriv i) (hshPriv i)
  · intro i _ tL _
    simp only [hPrivEq i, hPRNGPrivField]
    change PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _) =
      PRFPRNG.advantage (rootPRNG Z.F encPt) (advAvg oa _)
    exact CryptoVerification.LibsignalSession.fig8RedsInst_redPRNGPriv_advAvg_advantage
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT oa idOf lam (qep + 1) q tL i
      (privAdv i) (hqPriv i) (hshPriv i)
  · intro i _
    refine EvalDistEq.rfl.bind fun o => ?_
    rw [hPrivEq i o, hFSPrivField o]
    exact Computational.Proofs.SessionCostedDFStage2Priv.fig8RedsInst_redFSPriv_semantic_game_evalDistEq
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
      (privAdv i o) (hqPriv i o) (hshPriv i o)
  · intro i _ o
    rw [hFSPrivField o, hPrivBField o]
    exact (Computational.Proofs.SessionCostedFig8.RedFSUniSafePost.fig8RedsInst_priv_fsOk_min_and_encAtomicShort
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
      (simAdv o) (hqSim o) (hshSim o) (hgSim o)).1
  · intro i _
    refine EvalDistEq.rfl.bind fun o => ?_
    rw [hPrivEq i o, hFSPrivCoinField o]
    exact Computational.Proofs.SessionCostedDFStage2Priv.fig8RedsInst_redFSPrivCoin_semantic_game_evalDistEq
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
      (privAdv i o) (hqPriv i o) (hshPriv i o)
  · intro i _ o
    rw [hFSPrivCoinField o, hPrivBField o]
    exact (Computational.Proofs.SessionCostedFig8.RedFSUniSafePost.fig8RedsInst_priv_fsOk_min_and_encAtomicShort
      Dh encPt Z protoSignalCodec rfl ℓ hℓ encT (idOf o) lam (qep + 1) q i
      (simAdv o) (hqSim o) (hshSim o) (hgSim o)).2

theorem boolBias_mixFig8_of_simFig8_le_fig8MixShortV1MW
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (simT : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes → Fig8Adv Pt ℓ)
    (winT : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes → ProbComp Bool)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : ∀ o, CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hSim : ∀ o, SimFig8CostedEvalAgreesGen Z K (ida o) (idb o) ℓ Dh encPt encT decT lam qep q
      (simT o) (winT o) (R o))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs) :
    𝒟[oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) 3 (qep + 1) CryptoGames.SM.Config.h1 (simT o (A o))].boolBias ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A +
      fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  let _ : MeasurableSpace α := ⊤
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
  have hS := fun o => hSim o hℓ (A o) (hq o)
  have hGame :
      (oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) 3 (qep + 1) CryptoGames.SM.Config.h1 (simT o (A o))) =
      (oa >>= fun o => CryptoGames.SM.game (lFig8 Dh encPt Z protoSignalCodec ℓ encT
        (idsOf (ida o) (idb o)) 25000 lam) 3 (qep + 1) CryptoGames.SM.Config.h1 (simAdv o)) :=
    bind_congr fun o => (hS o).2.2.2.2.1.symm
  rw [hGame]
  have h17 := CryptoGames.SM.BucketAuthBridge.lemma17_bucket_mix
    (fun o => lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
    (2 + 1) (qep + 1) (by omega) oa simAdv
  calc _ ≤ _ := h17
    _ ≤ fig8MixShortPrivV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A +
        fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A :=
      add_le_add
        (fig8MixPriv_of_simFig8_le_fig8MixShortPrivV1MW Z K hD hℓ Dh encPt encT decT hinj hdum lam qep q
          hq32 oa ida idb R A (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1)
          hfig8 hfs hDh (fun o _ => (hS o).2.1))
        (fig8MixAuth_of_simFig8_le_fig8MixShortAuthV1MW Z K hD hℓ Dh encPt encT decT hinj hdum lam qep q
          hq32 oa ida idb R A (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1)
          hfig8 hfs hDh)
    _ = _ := add_comm _ _

theorem evalDist_mixWin_of_simFig8_le_fig8MixShortAuthV1MW
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (hD : ∀ k x, Z.D k (Z.E k x) = x) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt)
    (hDh : Dh.Commutes) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt)
    (qep q : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (R : ∀ o, SessionCostedReductions Pt ℓ Z K (ida o) (idb o) Dh encPt encT decT lam)
    (simT : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes → Fig8Adv Pt ℓ)
    (winT : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes → ProbComp Bool)
    (A : α → CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : ∀ o, CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hSim : ∀ o, SimFig8CostedEvalAgreesGen Z K (ida o) (idb o) ℓ Dh encPt encT decT lam qep q
      (simT o) (winT o) (R o))
    (hfig8 : ∀ o, (R o).fig8 =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fig8)
    (hfs : ∀ o, (R o).fs =
      (v1SessionReds ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q).fs) :
    2 * 𝒟[oa >>= fun o => winT o (A o)] {true} ≤
      fig8MixShortAuthV1MW Z K ℓ Dh encPt encT decT lam qep q oa ida idb R A := by
  let _ : MeasurableSpace α := ⊤
  let simAdv : α → Fig8Adv Pt ℓ := fun o => (R o).simFig8.eval (fun _ => A o) ()
  have hS := fun o => hSim o hℓ (A o) (hq o)
  have hWin :
      𝒟[oa >>= fun o => winT o (A o)] {true} ≤
        ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
          𝒟[oa >>= fun o =>
            CryptoGames.SM.BucketAuthBridge.bucketAuthGame
              (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
              (2 + 1) (qep + 1) tL
              (CryptoGames.SM.Thm1.challSim (2 + 1) (qep + 1) (simAdv o))] {true} :=
    evalDist_bind_apply_le_sum oa _ _ _ fun o => by
      rw [(hS o).2.2.2.2.2]
      exact CryptoGames.SM.BucketAuthBridge.run_win_prob_le_bucketAuth
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
        (2 + 1) (qep + 1) (by omega) (simAdv o)
  exact (mul_le_mul_right hWin 2).trans
    (fig8MixAuth_of_simFig8_le_fig8MixShortAuthV1MW Z K hD hℓ Dh encPt encT decT hinj hdum lam qep q
      hq32 oa ida idb R A (fun o => (hS o).1) (fun o => (hS o).2.2.1) (fun o => (hS o).2.2.2.1)
      hfig8 hfs hDh)

/-! ## 4. Multi-Wire `DeliverForge` Stage-2 Mixture Bound -/

private theorem compileCkaDFAtomic_shiftedPaperGen_mix_adv
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (lam : Pt)
    (Δgame tStarGame Δcka qep q l tStarH tStar : ℕ)
    (A : α → CryptoGames.SM.Construction.DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (hqA : ∀ o, CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF (A o) q)
    (hshA : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    CryptoGames.CKA.advantage (dhScheme Dh) Δgame tStarGame
      (advAvg oa fun o =>
        (Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt C Dh encPt encT (idOf o) lam B0
          (CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep maxForwardJumps
            l tStarH tStar)).eval (fun _ => A o) ()) =
    CryptoGames.CKA.advantage (dhScheme Dh) Δgame tStarGame
      (advAvg oa fun o =>
        Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen
          (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
          lam Δcka qep l tStarH tStar (A o)) := by
  intro B0
  have hDhEq : ∀ B, CryptoGames.CKA.advantage (dhScheme Dh) Δgame tStarGame B =
      CryptoGames.CKA.advantage (dhSchemeFb Dh) Δgame tStarGame B := fun B => by
    rw [CryptoGames.CKA.advantage_eq_boolDist, CryptoGames.CKA.advantage_eq_boolDist,
      CryptoVerification.LibsignalSession.Fig8SchemeBridge.ckaBranch_dhSchemeFb_eq,
      CryptoVerification.LibsignalSession.Fig8SchemeBridge.ckaBranch_dhSchemeFb_eq]
  rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.ckaAdvantage_advAvg_congr (dhScheme Dh)
      Δgame tStarGame oa
      (fun o => Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.compileCkaDFAtomic_shiftedPaperGen_coinSimEquiv
        Dh encPt C ℓ hℓ encT (idOf o) lam Δcka qep q l tStarH tStar (A o) (hqA o)),
    hDhEq, CryptoGames.CKA.advantage_eq_boolDist, CryptoGames.CKA.advantage_eq_boolDist,
    ckaBranch_avg, ckaBranch_avg, ckaBranch_avg, ckaBranch_avg]
  have hBr : ∀ b : Bool,
      (oa >>= fun o => CryptoGames.CKA.branch (dhSchemeFb Dh) Δgame tStarGame b
        (Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen
          (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT (idOf o) B0)
          lam Δcka qep l tStarH tStar (A o))) =
      (oa >>= fun o => CryptoGames.CKA.branch (dhScheme Dh) Δgame tStarGame b
        (Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen
          (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
          lam Δcka qep l tStarH tStar (A o))) := fun b => by
    refine bind_congr fun o => ?_
    exact Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.ckaBranch_authSimDFShiftedPaperGen_atomic_eq
      Dh encPt C ℓ encT (idOf o) lam B0 q Δgame tStarGame Δcka qep l tStarH tStar b
      (Nat.le_refl _) (A o) q (hqA o) (Nat.le_refl q) (hshA o)
  rw [hBr true, hBr false]

private theorem compilePrngDFAtomic_shiftedPaperGen_mix_adv
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (lam : Pt)
    (Δcka qep q l t : ℕ) (useSafeCh : Bool)
    (A : α → CryptoGames.SM.Construction.DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (hqA : ∀ o, CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF (A o) q)
    (hshA : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    PRFPRNG.advantage (rootPRNG C.F encPt)
      (advAvg oa fun o =>
        (Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt C Dh encPt encT (idOf o) lam B0
          (CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep maxForwardJumps
            l t useSafeCh)).eval (fun _ => A o) ()) =
    PRFPRNG.advantage (rootPRNG C.F encPt)
      (advAvg oa fun o =>
        CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka qep l t useSafeCh (A o)) := by
  intro B0
  rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.prngAdvantage_advAvg_congr (rootPRNG C.F encPt) oa
      (fun o => Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.compilePrngDFAtomic_shiftedPaperGen_coinSimEquiv
        Dh encPt C ℓ hℓ encT (idOf o) lam Δcka qep q l t useSafeCh (A o)),
    PRFPRNG.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist,
    prngBranch_avg, prngBranch_avg, prngBranch_avg, prngBranch_avg]
  have hBr : ∀ b : Bool,
      (oa >>= fun o => PRFPRNG.branch (rootPRNG C.F encPt) b
        ((CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka qep maxForwardJumps
            l t useSafeCh :
          ReductionDsl.CostedReduction
            (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idOf o) lam B0)
            (PRFPRNG.prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
              (BitVec 256) (BitVec 256) (BitVec 256)
              (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
              (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
              ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
            _ _ .unit .unit .bool .bool).eval (fun _ => A o) ())) =
      (oa >>= fun o => PRFPRNG.branch (rootPRNG C.F encPt) b
        (CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam Δcka qep l t useSafeCh (A o))) := fun b => by
    refine bind_congr fun o => ?_
    have hms : maxForwardJumps = (fsAtomicB C ℓ encT (idOf o) B0).maxSkip := rfl
    rw [hms, Computational.Proofs.WordRAM.Form1.Composition.SessionMixPRNG.redPRNGAuthDFShiftedPaperProg_branch_eval_vr
        (dhSchemeFb Dh) (rootPRNG C.F encPt) (fsAtomicB C ℓ encT (idOf o) B0)
        (q + 1) B0 q Δcka qep l t useSafeCh
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (Computational.Proofs.SessionCostedFig8.BundlesEval.hooksPRNG_vrInv_fsAtomicB
          Dh encPt C ℓ encT (idOf o) B0 ⟨useSafeCh, some (l - 1), t⟩)
        (CryptoGames.SM.Engine.RSReach.init
          ((Computational.Proofs.ReductionDsl.Fig8Atomic.aeadAtomic C ℓ encT (idOf o)).movePubPartToAD
            (CryptoGames.Ratchet.LibsignalInst.lPubOf protoSignalCodec))
          (lChainPRG C.F) maxForwardJumps)
        (fun _ _ _ _ _ _ hVR hrec =>
          (Computational.Proofs.SessionCostedFig8.BundlesEval.fsAtomicB_receive_rsReach
            C ℓ encT (idOf o) B0 q hVR hrec).1)
        (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q))
        (A o) q (hqA o) (Nat.le_refl q) b]
    exact congrArg (PRFPRNG.branch (rootPRNG C.F encPt) b)
      (Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redPRNGAuthDFShiftedPaperGen_atomic_eq
        Dh encPt C ℓ encT (idOf o) lam B0 q Δcka qep l t useSafeCh (Nat.le_refl _)
        (A o) q (hqA o) (Nat.le_refl q) (hshA o))
  rw [hBr true, hBr false]

private theorem evalDist_bind_true_mono_mw {α : Type}
    (oa : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ o, 𝒟[f o] {true} ≤ 𝒟[g o] {true}) :
    𝒟[oa >>= f] {true} ≤ 𝒟[oa >>= g] {true} := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  exact lintegral_mono h

private theorem hB1_mix_hops12_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (Z : Crypto) {ℓ : ℕ} (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (lam : Pt)
    (qep t : ℕ) (ht2 : 2 ≤ t)
    (dfAdv : α → CryptoGames.SM.Construction.DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)) :
    let challAdvDF : α → _ := fun o => CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)
    (∫⁻ o, CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageShiftedDir2Paper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
        (qep + 1) CryptoGames.SM.Construction.DeliverForge.sameHdrScheme (t - 1) t (challAdvDF o) ∂𝒟[oa]) ≤
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 2)))
        (advAvg oa fun o =>
          CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFShiftedDir2Paper (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) t (challAdvDF o)) +
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (advAvg oa fun o =>
          CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedDir2Paper (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) t (challAdvDF o)) +
      𝒟[oa >>= fun o =>
          CryptoGames.SM.Construction.DeliverForge.localAuthDFShiftedDir2Paper (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 0 (qep + 1) (t - 1)
            (some ((t - 1) - 1)) t (challAdvDF o)] {true} := by
  intro challAdvDF
  let cka := dhScheme Dh
  let prng := rootPRNG Z.F encPt
  let fs := fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000
  have hc : cka.Correct := dhScheme_correct Dh hDh
  have hl1 : 1 ≤ t - 1 := by omega
  have ht_eq : (t - 1) + 1 = t := by omega
  have hheal : healEpoch (some (t - 2)) = (t - 1) + 1 := by simp only [healEpoch]; omega
  rw [CryptoGames.CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist,
    ckaBranch_avg, ckaBranch_avg, prngBranch_avg, prngBranch_avg]
  set cT := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka 1 (healEpoch (some (t - 2))) true
    (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFShiftedDir2Paper cka prng (fs o) lam (qep + 1) (t - 1) t (challAdvDF o))]
  set cF := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka 1 (healEpoch (some (t - 2))) false
    (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFShiftedDir2Paper cka prng (fs o) lam (qep + 1) (t - 1) t (challAdvDF o))]
  set pT := 𝒟[oa >>= fun o => PRFPRNG.branch prng true
    (CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedDir2Paper cka prng (fs o) lam (qep + 1) (t - 1) t (challAdvDF o))]
  set pF := 𝒟[oa >>= fun o => PRFPRNG.branch prng false
    (CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedDir2Paper cka prng (fs o) lam (qep + 1) (t - 1) t (challAdvDF o))]
  have h9 :
      (∫⁻ o, CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageShiftedDir2Paper
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
          (qep + 1) CryptoGames.SM.Construction.DeliverForge.sameHdrScheme (t - 1) t (challAdvDF o) ∂𝒟[oa]) ≤ cF {true} := by
    dsimp only [cF]
    rw [evalDist_bind_of_discrete,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    refine lintegral_mono fun o => ?_
    rw [hheal, ← ht_eq]
    exact CryptoGames.SM.Construction.DeliverForge.lemma9_df_shifted_dir2_paper cka prng (fs o) lam (qep + 1) (t - 1) hc hl1
      (challAdvDF o) (CryptoGames.SM.Construction.DeliverForge.noBadCoinsDF_challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o))
  have h10 : cT {true} ≤ pF {true} := by
    dsimp only [cT, pF]
    refine evalDist_bind_true_mono_mw oa _ _ fun o => ?_
    rw [hheal]
    exact CryptoGames.SM.Construction.DeliverForge.lemma10_df_shifted_dir2_paper cka prng (fs o) lam (qep + 1) (t - 1) t hl1 (challAdvDF o)
  have h11 : pT {true} ≤
      𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFShiftedDir2Paper cka prng (fs o) lam 0 (qep + 1) (t - 1)
        (some ((t - 1) - 1)) t (challAdvDF o)] {true} :=
    evalDist_bind_true_mono_mw oa _ _ fun o =>
      CryptoGames.SM.Construction.DeliverForge.branch_redPRNGAuthDFShiftedDir2Paper_le_localAuthDFShiftedDir2Paper
        cka prng (fs o) lam (qep + 1) (t - 1) t (challAdvDF o)
  have hc' : cF {true} ≤ cT {true} + cT.boolDist cF := by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist _ _
  have hp' : pF {true} ≤ pT {true} + pT.boolDist pF := by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist _ _
  calc _ ≤ cF {true} := h9
    _ ≤ cT {true} + cT.boolDist cF := hc'
    _ ≤ (pT {true} + pT.boolDist pF) + cT.boolDist cF := add_le_add (h10.trans hp') le_rfl
    _ ≤ (𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFShiftedDir2Paper cka prng (fs o) lam 0 (qep + 1) (t - 1)
            (some ((t - 1) - 1)) t (challAdvDF o)] {true} + pT.boolDist pF) + cT.boolDist cF :=
        add_le_add (add_le_add h11 le_rfl) le_rfl
    _ = _ := by ac_rfl

private theorem hB2_mix_hops12_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (Z : Crypto) {ℓ : ℕ} (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (lam : Pt)
    (qep t : ℕ) (ht3 : 3 ≤ t)
    (dfAdv : α → CryptoGames.SM.Construction.DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)) :
    let challAdvDF : α → _ := fun o => CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)
    (∫⁻ o, CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageShiftedPaper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
        (2 + 1) (qep + 1) CryptoGames.SM.Construction.DeliverForge.sameHdrScheme (t - 2) t (challAdvDF o) ∂𝒟[oa]) ≤
      CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 3)))
        (advAvg oa fun o =>
          CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2) t (challAdvDF o)) +
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (advAvg oa fun o =>
          CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2) t (challAdvDF o)) +
      𝒟[oa >>= fun o =>
          CryptoGames.SM.Construction.DeliverForge.localAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2)
            (some ((t - 2) - 1)) t (challAdvDF o)] {true} := by
  intro challAdvDF
  let cka := dhScheme Dh
  let prng := rootPRNG Z.F encPt
  let fs := fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000
  have hc : cka.Correct := dhScheme_correct Dh hDh
  have hl1 : 1 ≤ t - 2 := by omega
  have hheal : healEpoch (some (t - 3)) = (t - 2) + 1 := by simp only [healEpoch]; omega
  rw [CryptoGames.CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist,
    ckaBranch_avg, ckaBranch_avg, prngBranch_avg, prngBranch_avg]
  set cT := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka 1 (healEpoch (some (t - 3))) true
    (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFShiftedPaper cka prng (fs o) lam 1 (qep + 1) (t - 2) t (challAdvDF o))]
  set cF := 𝒟[oa >>= fun o => CryptoGames.CKA.branch cka 1 (healEpoch (some (t - 3))) false
    (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFShiftedPaper cka prng (fs o) lam 1 (qep + 1) (t - 2) t (challAdvDF o))]
  set pT := 𝒟[oa >>= fun o => PRFPRNG.branch prng true
    (CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaper cka prng (fs o) lam 1 (qep + 1) (t - 2) t (challAdvDF o))]
  set pF := 𝒟[oa >>= fun o => PRFPRNG.branch prng false
    (CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaper cka prng (fs o) lam 1 (qep + 1) (t - 2) t (challAdvDF o))]
  have h9 :
      (∫⁻ o, CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageShiftedPaper
          (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
          (2 + 1) (qep + 1) CryptoGames.SM.Construction.DeliverForge.sameHdrScheme (t - 2) t (challAdvDF o) ∂𝒟[oa]) ≤ cF {true} := by
    dsimp only [cF]
    rw [evalDist_bind_of_discrete,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    refine lintegral_mono fun o => ?_
    rw [hheal]
    exact CryptoGames.SM.Construction.DeliverForge.lemma9_df_shifted_paper cka prng (fs o) lam (qep + 1) (t - 2) t hc hl1
      (challAdvDF o) (CryptoGames.SM.Construction.DeliverForge.noBadCoinsDF_challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o))
  have h10 : cT {true} ≤ pF {true} := by
    dsimp only [cT, pF]
    refine evalDist_bind_true_mono_mw oa _ _ fun o => ?_
    rw [hheal]
    exact CryptoGames.SM.Construction.DeliverForge.lemma10_df_shifted_paper cka prng (fs o) lam 1 (qep + 1) (t - 2) t hl1 (challAdvDF o)
  have h11 : pT {true} ≤
      𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFShiftedPaper cka prng (fs o) lam 1 (qep + 1) (t - 2)
        (some ((t - 2) - 1)) t (challAdvDF o)] {true} :=
    evalDist_bind_true_mono_mw oa _ _ fun o =>
      CryptoGames.SM.Construction.DeliverForge.branch_redPRNGAuthDFShiftedPaper_le_localAuthDFShiftedPaper
        cka prng (fs o) lam 1 (qep + 1) (t - 2) t (challAdvDF o)
  have hc' : cF {true} ≤ cT {true} + cT.boolDist cF := by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist _ _
  have hp' : pF {true} ≤ pT {true} + pT.boolDist pF := by
    rw [Measure.boolDist_comm]; exact Measure.apply_true_le_add_boolDist _ _
  calc _ ≤ cF {true} := h9
    _ ≤ cT {true} + cT.boolDist cF := hc'
    _ ≤ (pT {true} + pT.boolDist pF) + cT.boolDist cF := add_le_add (h10.trans hp') le_rfl
    _ ≤ (𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFShiftedPaper cka prng (fs o) lam 1 (qep + 1) (t - 2)
            (some ((t - 2) - 1)) t (challAdvDF o)] {true} + pT.boolDist pF) + cT.boolDist cF :=
        add_le_add (add_le_add h11 le_rfl) le_rfl
    _ = _ := by ac_rfl

private theorem cka_branch_true_redCKAAuthDFPaperBucket_mix_le_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (Z : Crypto) {ℓ : ℕ} (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (lam : Pt)
    (qep : ℕ) (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ (qep + 1) + 1)
    (A : α → CryptoGames.SM.Construction.DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)) :
    𝒟[oa >>= fun o =>
        CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) true
          (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par (A o))] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (advAvg oa fun o =>
            CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFPaperBucketPacked (dhScheme Dh) (rootPRNG Z.F encPt)
              (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par t (A o))) +
      (𝒟[oa >>= fun o =>
          CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) true tL par (A o)] {true} +
        𝒟[oa >>= fun o =>
          CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) false tL par (A o)] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let cka := dhScheme Dh
  let prng := rootPRNG Z.F encPt
  let fs := fun o => lFS Z protoSignalCodec ℓ encT (idOf o) 25000
  let N := qep + 1
  have hc : cka.Correct := dhScheme_correct Dh hDh
  let B_main : ℕ → _ := fun t => advAvg oa fun o =>
    CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFPaperBucketMain cka prng (fs o) lam 1 N tL par t (A o)
  let B_forged : ℕ → _ := fun t => advAvg oa fun o =>
    CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFPaperBucketForgedHdr cka prng (fs o) lam 1 N tL par t (A o)
  let L_main : ℕ → ℝ≥0∞ := fun t =>
    𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par (some t) (A o)] {true}
  have hSplit :
      𝒟[oa >>= fun o => CryptoGames.CKA.branch cka 1 (healEpoch tL) true
          (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket cka prng (fs o) lam 1 N tL par (A o))] {true} ≤
        𝒟[PRFPRNG.branch prng false (B_main (healEpoch tL))] {true} +
          𝒟[PRFPRNG.branch prng false (B_forged (healEpoch tL))] {true} := by
    rw [prngBranch_avg, prngBranch_avg,
      evalDist_bind_of_discrete, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      ← lintegral_add_left Measurable.of_discrete]
    exact lintegral_mono fun o =>
      CryptoGames.SM.Construction.DeliverForge.cka_branch_true_redCKAAuthDFPaperBucket_le_main_add_forgedHdr
        cka prng (fs o) lam 1 N hc tL par (A o)
  set a := healEpoch tL
  set k := (N + 1) - a
  have hak : a + k = N + 1 := Nat.add_sub_of_le htH
  have hak1 : a + k + 1 = N + 2 := by omega
  have hMain :
      𝒟[PRFPRNG.branch prng false (B_main a)] {true} ≤
        (∑ t ∈ Finset.Ico a (N + 1), PRFPRNG.advantage prng (B_main t)) +
          𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMode cka prng (fs o) lam 1 N true tL par (A o)] {true} := by
    have hStep : ∀ t, a ≤ t → t < a + k →
        𝒟[PRFPRNG.branch prng true (B_main t)] {true} ≤
          L_main t + 𝒟[PRFPRNG.branch prng false (B_main (t + 1))] {true} := by
      intro t ht1 ht2
      dsimp only [B_main, L_main]
      rw [prngBranch_avg, prngBranch_avg,
        evalDist_bind_of_discrete, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        ← lintegral_add_left Measurable.of_discrete]
      exact lintegral_mono fun o =>
        CryptoGames.SM.Construction.DeliverForge.T1_step cka prng (fs o) lam 1 N tL par t ht1 (by omega) (A o)
    have hTel := CryptoGames.SM.Construction.DeliverForge.T1_telescope prng B_main L_main a k hStep
    rw [hak1, hak] at hTel
    have hTop :
        𝒟[PRFPRNG.branch prng true (B_main (N + 1))] {true} ≤
          L_main (N + 1) +
            𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par none (A o)] {true} := by
      dsimp only [B_main, L_main]
      rw [prngBranch_avg,
        evalDist_bind_of_discrete, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        ← lintegral_add_left Measurable.of_discrete]
      exact lintegral_mono fun o =>
        CryptoGames.SM.Construction.DeliverForge.T1_top cka prng (fs o) lam 1 N tL par htH (A o)
    have hSumLc :
        (∑ t ∈ Finset.Ico a (N + 1), L_main t) +
          (L_main (N + 1) +
            𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par none (A o)] {true}) ≤
          𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMain cka prng (fs o) lam 1 N tL par (A o)] {true} := by
      rw [← add_assoc, ← Finset.sum_Ico_succ_top htH]
      have hSumInt :
          (∑ t ∈ Finset.Ico a (N + 2), L_main t) =
            ∫⁻ o, (∑ t ∈ Finset.Ico a (N + 2),
              𝒟[CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMainLcEq cka prng (fs o) lam 1 N tL par (some t) (A o)] {true}) ∂𝒟[oa] := by
        dsimp only [L_main]
        simp_rw [evalDist_bind_of_discrete,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
        exact (lintegral_finsetSum _ fun _ _ => Measurable.of_discrete).symm
      rw [hSumInt, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        ← lintegral_add_left Measurable.of_discrete]
      exact lintegral_mono fun o =>
        CryptoGames.SM.Construction.DeliverForge.T1_sum_lcEq_add_none_le cka prng (fs o) lam 1 N tL par a (N + 2) (A o)
    have hMainTop :
        (∑ t ∈ Finset.Ico a (N + 2), PRFPRNG.advantage prng (B_main t)) =
          ∑ t ∈ Finset.Ico a (N + 1), PRFPRNG.advantage prng (B_main t) := by
      have heq : N + 2 = (N + 1) + 1 := by omega
      rw [heq, Finset.sum_Ico_succ_top htH,
        CryptoVerification.E2E.Stage2BucketPRNGPackedBridge.prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _
          (fun o => CryptoGames.SM.Construction.DeliverForge.prng_advantage_redPRNGAuthDFPaperBucketMain_top_eq_zero
            cka prng (fs o) lam 1 N tL par (A o)),
        add_zero]
    rw [hMainTop] at hTel
    change _ ≤ _ + 𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMain cka prng (fs o) lam 1 N tL par (A o)] {true}
    calc _ ≤ _ := hTel.trans (add_le_add le_rfl hTop)
      _ = _ := add_assoc _ _ _
      _ ≤ _ := add_le_add le_rfl hSumLc
  have hForged :
      𝒟[PRFPRNG.branch prng false (B_forged a)] {true} ≤
        (∑ t ∈ Finset.Ico a (N + 2), PRFPRNG.advantage prng (B_forged t)) +
          𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMode cka prng (fs o) lam 1 N false tL par (A o)] {true} := by
    have hTel := CryptoGames.SM.Construction.DeliverForge.prng_ico_telescope prng B_forged a k
      (fun t ht1 ht2 => by
        dsimp only [B_forged]
        rw [prngBranch_avg, prngBranch_avg]
        exact evalDist_bind_true_mono_mw oa _ _ fun o =>
          CryptoGames.SM.Construction.DeliverForge.prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_le_succ_false
            cka prng (fs o) lam 1 N tL par t ht1 (by omega) (A o))
    rw [hak1, hak] at hTel
    have hTop :
        𝒟[PRFPRNG.branch prng true (B_forged (N + 1))] {true} ≤
          𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketForgedHdr cka prng (fs o) lam 1 N tL par (A o)] {true} := by
      dsimp only [B_forged]
      rw [prngBranch_avg]
      exact evalDist_bind_true_mono_mw oa _ _ fun o =>
        CryptoGames.SM.Construction.DeliverForge.prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_top_le_local
          cka prng (fs o) lam 1 N tL par htH (A o)
    exact hTel.trans (add_le_add le_rfl hTop)
  have hPack := CryptoGames.SM.Construction.DeliverForge.sum_ico_forged_add_main_eq_bucketSlotPacked (by omega : 4 ≤ 3 + 1) tL par N
    (fun t0 => PRFPRNG.advantage prng (B_forged t0))
    (fun t0 => PRFPRNG.advantage prng (B_main t0))
    (fun t0 _ hInact => CryptoVerification.E2E.Stage2BucketPRNGPackedBridge.prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _
      fun o => CryptoGames.SM.Construction.DeliverForge.prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive
        cka prng (fs o) lam 1 N tL par t0 hInact (A o))
    (fun t0 _ hInact => CryptoVerification.E2E.Stage2BucketPRNGPackedBridge.prng_advantage_advAvg_eq_zero_of_forall_zero prng oa _
      fun o => CryptoGames.SM.Construction.DeliverForge.prng_advantage_redPRNGAuthDFPaperBucketMain_eq_zero_of_inactive
        cka prng (fs o) lam 1 N tL par t0 hInact (A o))
  have hPackEq :
      (∑ t ∈ Finset.Ico a (N + 2),
        if CryptoGames.SM.Construction.DeliverForge.bucketSlotIsMain (3 + 1) tL par t then
          PRFPRNG.advantage prng (B_main (CryptoGames.SM.Construction.DeliverForge.bucketSlotEpoch (3 + 1) tL par t))
        else
          PRFPRNG.advantage prng (B_forged (CryptoGames.SM.Construction.DeliverForge.bucketSlotEpoch (3 + 1) tL par t))) =
      ∑ t ∈ Finset.Ico a (N + 2),
        PRFPRNG.advantage prng
          (advAvg oa fun o =>
            CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFPaperBucketPacked cka prng (fs o) lam 1 N tL par t (A o)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFPaperBucketPacked CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFPaperBucketSplit
    split_ifs <;> rfl
  rw [hPackEq] at hPack
  calc _ ≤ _ := hSplit
    _ ≤ _ := add_le_add hMain hForged
    _ = ((∑ t0 ∈ Finset.Ico a (N + 2), PRFPRNG.advantage prng (B_forged t0)) +
          (∑ t0 ∈ Finset.Ico a (N + 1), PRFPRNG.advantage prng (B_main t0))) +
        (𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMode cka prng (fs o) lam 1 N true tL par (A o)] {true} +
          𝒟[oa >>= fun o => CryptoGames.SM.Construction.DeliverForge.localAuthDFPaperBucketMode cka prng (fs o) lam 1 N false tL par (A o)] {true}) := by
        ac_rfl
    _ = _ := by rw [hPack]

/-- Multi-wire counterpart of `forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv`:
bounds `∫⁻ o, forgeStage2CellBucketSumPaper ... ∂𝒟[oa]` with `fsAeadAuthMixtureCompBoundMW`
(tight `2 * macForgeryTerm` in B1/B2 and `2 * fsAeadAuthMixtureCompBoundMW + 4 * macForgeryTerm`
in U). -/
theorem forgeStage2CellBucketSumPaper_mix_le_v1SessionRedsPaper_dfAdv_mw
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (Z : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (hD : ∀ k x, Z.D k (Z.E k x) = x)
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (lam : Pt) (qep q : ℕ)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (dfAdv : α → CryptoGames.SM.Construction.DeliverForge.AdversaryDF (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq_df : ∀ o, CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF (dfAdv o) q)
    (hsh_df : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (dfAdv o))
    (hg_df : ∀ o, GuardedSMDFShort (dfAdv o)) :
    let qR := min (2 * q) (q + 2)
    let R := fun o => v1SessionRedsPaper ℓ Z K (ida o) (idb o) Dh encPt encT decT lam qep q
    let challAdvDF := fun o => CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1) (dfAdv o)
    (∫⁻ o, forgeStage2CellBucketSumPaper
        (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) 25000 lam)
        qep CryptoGames.SM.Construction.DeliverForge.sameHdrScheme (challAdvDF o) ∂𝒟[oa]) ≤
    (∑ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      let tL : Option ℕ := some (t - 2)
      (CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
          (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
        PRFPRNG.advantage (rootPRNG Z.F encPt)
          (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) +
        (∑ j ∈ Finset.range q,
          fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
            (fun o => (R o).fs)
            (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
        2 * macForgeryTerm Z q)) +
      (∑ t ∈ Finset.Ico 3 ((qep + 1) + 2),
        let tL : Option ℕ := some (t - 3)
        (CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R o).B_cka tL t).eval (fun _ => challAdvDF o) ()) +
          PRFPRNG.advantage (rootPRNG Z.F encPt)
            (prefixAdvAvg oa fun o => ((R o).B_prng tL t).eval (fun _ => challAdvDF o) ()) +
          (∑ j ∈ Finset.range q,
            fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
              (fun o => (R o).fs)
              (fun stage la o => ((R o).B_fs stage la j tL t).eval (fun _ => challAdvDF o) ())) +
          2 * macForgeryTerm Z q)) +
      (∑ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∑ par ∈ ({false, true} : Finset Bool),
        (CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (prefixAdvAvg oa fun o => ((R o).B_cka_u tL par).eval (fun _ => challAdvDF o) ()) +
          (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
            (PRFPRNG.advantage (rootPRNG Z.F encPt)
                (prefixAdvAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) +
              (∑ j ∈ Finset.range q,
                2 * fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
                  (fun o => (R o).fs)
                  (fun stage la o => ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())))) +
          4 * macForgeryTerm Z q)) := by
  intro qR R challAdvDF
  let idOf : α → Party → IdentityKey := fun o => idsOf (ida o) (idb o)
  have hq32' : 2 * q + 25002 < 2 ^ 32 := by omega
  have hq_ch : ∀ o, CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF (challAdvDF o) q :=
    fun o => challSimDF'Paper_queries (2 + 1) (qep + 1) (dfAdv o) (hq_df o)
  have hsh_ch : ∀ o, SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (challAdvDF o) :=
    fun o => challSimDF'Paper_sendOk (2 + 1) (qep + 1) _ (dfAdv o) (hsh_df o)
  have hg_ch : ∀ o, GuardedSMDFShort (challAdvDF o) :=
    fun o => challSimDF'Paper_guardedSMDFShort (2 + 1) (qep + 1) (dfAdv o) (hg_df o)
  have hRfs : (fun o => (R o).fs) = (fun o => fsCostedRedsInst Z protoSignalCodec ℓ encT (idsOf (ida o) (idb o)) qR) := rfl
  unfold forgeStage2CellBucketSumPaper
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
    lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete),
    lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete),
    lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum fun t ht => ?_)) ?_
  · dsimp only []
    have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
    have h12 := hB1_mix_hops12_mw Z Dh hDh encPt encT oa idOf lam qep t ht2 dfAdv
    have hcka_prog : ∀ o, ((R o).B_cka (some (t - 2)) t) =
        Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam
          ((q + 1) * (maxForwardJumps + 1))
          (CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
            0 (qep + 1) maxForwardJumps (t - 1) 0 t) := fun o => by
      simp only [R, idOf, v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redCKAAuthDFCasePaperAtomicProg,
        ht2, and_self, ↓reduceIte]
    have hprng_prog : ∀ o, ((R o).B_prng (some (t - 2)) t) =
        Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam
          ((q + 1) * (maxForwardJumps + 1))
          (CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
            0 (qep + 1) maxForwardJumps (t - 1) t false) := fun o => by
      simp only [R, idOf, v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redPRNGAuthDFCasePaperAtomicProg,
        ht2, and_self, ↓reduceIte]
    have hcka := compileCkaDFAtomic_shiftedPaperGen_mix_adv Dh encPt Z ℓ hℓ encT oa idOf lam
      1 (healEpoch (some (t - 2))) 0 (qep + 1) q (t - 1) 0 t challAdvDF hq_ch hsh_ch
    have hprng := compilePrngDFAtomic_shiftedPaperGen_mix_adv Dh encPt Z ℓ hℓ encT oa idOf lam
      0 (qep + 1) q (t - 1) t false challAdvDF hq_ch hsh_ch
    have hcka_gen : ∀ o,
        Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen
          (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
          lam 0 (qep + 1) (t - 1) 0 t (challAdvDF o) =
        CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFShiftedDir2Paper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) t (challAdvDF o) :=
      fun o => Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen_zero
        (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
        lam (qep + 1) (t - 1) t (challAdvDF o)
    have hprng_gen : ∀ o,
        CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 0 (qep + 1) (t - 1) t false (challAdvDF o) =
        CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedDir2Paper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam (qep + 1) (t - 1) t (challAdvDF o) :=
      fun o => CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaperGen_false
        (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
        lam (qep + 1) (t - 1) t (challAdvDF o)
    simp_rw [hcka_gen] at hcka
    simp_rw [hprng_gen] at hprng
    have hfs := Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B1.localAuthDFShiftedDir2Paper_mix_le_casePaperAtomic_sum_min_mw
      ℓ Z Dh hD encPt encT hinj hdum oa ida idb lam hℓ q qep t hq32' ht challAdvDF hq_ch hsh_ch hg_ch
    change _ ≤ CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 2)))
        (advAvg oa fun o => ((R o).B_cka (some (t - 2)) t).eval (fun _ => challAdvDF o) ()) +
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (advAvg oa fun o => ((R o).B_prng (some (t - 2)) t).eval (fun _ => challAdvDF o) ()) + _ + _
    simp_rw [hcka_prog, hprng_prog]
    rw [hcka, hprng, hRfs]
    exact h12.trans ((add_le_add le_rfl hfs).trans (le_of_eq (add_assoc _ _ _).symm))
  · dsimp only []
    have ht3 : 3 ≤ t := (Finset.mem_Ico.mp ht).1
    have hne2 : ¬ (2 ≤ t ∧ (some (t - 3) : Option ℕ) = some (t - 2)) := by
      rintro ⟨_, hEq⟩; have := Option.some.inj hEq; omega
    have h12 := hB2_mix_hops12_mw Z Dh hDh encPt encT oa idOf lam qep t ht3 dfAdv
    have hcka_prog : ∀ o, ((R o).B_cka (some (t - 3)) t) =
        Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam
          ((q + 1) * (maxForwardJumps + 1))
          (CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
            1 (qep + 1) maxForwardJumps (t - 2) t t) := fun o => by
      simp only [R, idOf, v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redCKAAuthDFCasePaperAtomicProg,
        hne2, ht3, and_self, ↓reduceIte]
    have hprng_prog : ∀ o, ((R o).B_prng (some (t - 3)) t) =
        Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic ℓ Pt Z Dh encPt encT (idOf o) lam
          ((q + 1) * (maxForwardJumps + 1))
          (CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1))
            1 (qep + 1) maxForwardJumps (t - 2) t true) := fun o => by
      simp only [R, idOf, v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redPRNGAuthDFCasePaperAtomicProg,
        hne2, ht3, and_self, ↓reduceIte]
    have hcka := compileCkaDFAtomic_shiftedPaperGen_mix_adv Dh encPt Z ℓ hℓ encT oa idOf lam
      1 (healEpoch (some (t - 3))) 1 (qep + 1) q (t - 2) t t challAdvDF hq_ch hsh_ch
    have hprng := compilePrngDFAtomic_shiftedPaperGen_mix_adv Dh encPt Z ℓ hℓ encT oa idOf lam
      1 (qep + 1) q (t - 2) t true challAdvDF hq_ch hsh_ch
    have hcka_gen : ∀ o,
        Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen
          (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
          lam 1 (qep + 1) (t - 2) t t (challAdvDF o) =
        CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2) t (challAdvDF o) :=
      fun o => Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapShifted.redCKAAuthDFShiftedPaperGen_one
        (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
        lam (qep + 1) (t - 2) t (challAdvDF o)
    have hprng_gen : ∀ o,
        CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaperGen (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 (qep + 1) (t - 2) t true (challAdvDF o) =
        CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaper (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) (t - 2) t (challAdvDF o) :=
      fun o => CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFShiftedPaperGen_true
        (dhScheme Dh) (rootPRNG Z.F encPt) (lFS Z protoSignalCodec ℓ encT (idOf o) maxForwardJumps)
        lam 1 (qep + 1) (t - 2) t (challAdvDF o)
    simp_rw [hcka_gen] at hcka
    simp_rw [hprng_gen] at hprng
    have hfs := Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3B2.localAuthDFShiftedPaper_mix_le_casePaperAtomic_sum_min_mw
      ℓ Z Dh hD encPt encT hinj hdum oa ida idb lam hℓ q qep t hq32' ht challAdvDF hq_ch hsh_ch hg_ch
    change _ ≤ CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch (some (t - 3)))
        (advAvg oa fun o => ((R o).B_cka (some (t - 3)) t).eval (fun _ => challAdvDF o) ()) +
      PRFPRNG.advantage (rootPRNG Z.F encPt)
        (advAvg oa fun o => ((R o).B_prng (some (t - 3)) t).eval (fun _ => challAdvDF o) ()) + _ + _
    simp_rw [hcka_prog, hprng_prog]
    rw [hcka, hprng, hRfs]
    exact h12.trans ((add_le_add le_rfl hfs).trans (le_of_eq (add_assoc _ _ _).symm))
  · refine Finset.sum_le_sum fun tL htL => ?_
    rw [lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
    refine Finset.sum_le_sum fun par _hpar => ?_
    have hc : (dhScheme Dh).Correct := dhScheme_correct Dh hDh
    have h9_mix :
        (∫⁻ o, CryptoGames.SM.Construction.DeliverForge.forgeBucketAdvantagePaper
            (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
            1 (qep + 1) CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL par (challAdvDF o) ∂𝒟[oa]) ≤
          CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
            (advAvg oa fun o =>
              CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par (challAdvDF o)) +
          𝒟[oa >>= fun o =>
              CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) true
                (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt)
                  (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par (challAdvDF o))] {true} := by
      have h9 :
          (∫⁻ o, CryptoGames.SM.Construction.DeliverForge.forgeBucketAdvantagePaper
              (lFig8 Dh encPt Z protoSignalCodec ℓ encT (idOf o) 25000 lam)
              1 (qep + 1) CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL par (challAdvDF o) ∂𝒟[oa]) ≤
            𝒟[CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) false
                (advAvg oa fun o =>
                  CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt)
                    (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par (challAdvDF o))] {true} := by
        rw [ckaBranch_avg, evalDist_bind_of_discrete,
          Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
        exact lintegral_mono fun o =>
          CryptoGames.SM.Construction.DeliverForge.lemma9_df_paper_bucket (dhScheme Dh) (rootPRNG Z.F encPt)
            (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) hc Nat.one_pos tL par (challAdvDF o)
      refine h9.trans ?_
      set D_b := advAvg oa fun o =>
        CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG Z.F encPt)
          (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par (challAdvDF o)
      have hb := Measure.apply_true_le_add_boolDist
        𝒟[CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) false D_b]
        𝒟[CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) true D_b]
      rw [Measure.boolDist_comm, ← CryptoGames.CKA.advantage_eq_boolDist,
        add_comm (𝒟[CryptoGames.CKA.branch (dhScheme Dh) 1 (healEpoch tL) true D_b] {true})] at hb
      simpa only [D_b, ckaBranch_avg] using hb
    have hcka_u := Computational.Proofs.HeadlineV1.Stage2BucketCKASwap.compileCkaDFAtomic_paperBucket_mix_advantage
      Dh encPt Z ℓ hℓ encT oa idOf lam (healEpoch tL) (qep + 1) q tL par challAdvDF hq_ch hsh_ch
    have htH : healEpoch tL ≤ (qep + 1) + 1 :=
      Computational.Proofs.HeadlineV1.Stage2BucketPRNGSwap.admissibleLastLeakGuesses_four_healEpoch_le htL
    have hprng := cka_branch_true_redCKAAuthDFPaperBucket_mix_le_mw
      Z Dh hDh encPt encT oa idOf lam qep tL par htH challAdvDF
    have hprng_sum :
        (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          PRFPRNG.advantage (rootPRNG Z.F encPt)
            (advAvg oa fun o =>
              CryptoGames.SM.Construction.DeliverForge.redPRNGAuthDFPaperBucketPacked (dhScheme Dh) (rootPRNG Z.F encPt)
                (lFS Z protoSignalCodec ℓ encT (idOf o) 25000) lam 1 (qep + 1) tL par t (challAdvDF o))) ≤
        ∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
          PRFPRNG.advantage (rootPRNG Z.F encPt)
            (advAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) :=
      Finset.sum_le_sum fun t _ht =>
        CryptoVerification.E2E.Stage2BucketPRNGPackedBridge.compilePrngDFAtomic_paperBucketPacked_mix_le_advantage_nereds
          Dh encPt Z ℓ hℓ encT oa idOf lam (qep + 1) q tL par t challAdvDF hq_ch hsh_ch
    have hfs := Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNERedsHop3Bucket.localAuthDFPaperBucket_mix_main_add_forgedHdr_le_B_fs_u_sum_min_mw
      ℓ Z Dh hDh hD encPt encT hinj hdum oa ida idb lam hℓ q qep hq32' tL htL par challAdvDF hq_ch hsh_ch hg_ch
    change _ ≤ CryptoGames.CKA.advantage (dhScheme Dh) 1 (healEpoch tL)
        (advAvg oa fun o => ((R o).B_cka_u tL par).eval (fun _ => challAdvDF o) ()) +
      (∑ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (PRFPRNG.advantage (rootPRNG Z.F encPt)
            (advAvg oa fun o => ((R o).B_prng_u tL par t).eval (fun _ => challAdvDF o) ()) +
          (∑ j ∈ Finset.range q,
            2 * fsAeadAuthMixtureCompBoundMW Z protoSignalCodec ℓ oa qR
              (fun o => (R o).fs)
              (fun stage la o => ((R o).B_fs_u stage la j tL par t).eval (fun _ => challAdvDF o) ())))) +
      4 * macForgeryTerm Z q
    rw [hRfs]
    refine h9_mix.trans ?_
    rw [add_assoc]
    refine add_le_add (le_of_eq hcka_u.symm) ?_
    refine hprng.trans ?_
    refine (add_le_add hprng_sum hfs).trans ?_
    rw [← add_assoc, ← Finset.sum_add_distrib]
    exact le_rfl

end Computational.Proofs.E2E.MultiWireFig8Mix
