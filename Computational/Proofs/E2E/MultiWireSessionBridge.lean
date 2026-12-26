/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.MultiWireDefs
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import re-exports MultiSessFsAdv/TwoModeMultiSessBounds/RouterAdvCompat
public import Computational.Proofs.SessionCostedFs -- proof-setup: allow-public-import re-exports FsCostedReds/fsCostedRedsInst
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MultiWireHop
import Computational.Proofs.E2E.SignedFSStages
import Computational.Proofs.E2E.SignedFSBound
import Computational.Proofs.E2E.SignedThm5Gen
import Computational.Proofs.E2E.SessionAuthHybrid
import Computational.Proofs.E2E.SessionAuthFSMix
import Computational.Proofs.E2E.SessionAuthMac
import Computational.Proofs.E2E.SessionAuthWire
import Computational.Proofs.E2E.SessionAuthQueries
import Computational.Proofs.E2E.SessionAuthWireQueries
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.FSAEADBound
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.SignedPubToAD
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.ReductionDsl.FSAEAD.HybridRedBase
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicSoundness
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.SessionCostedFig8.BucketFSAuthZeroQueries

/-!
# Multi-Instance Wire OT-CCA Game-Level Bridges (`M3` Hoisting)

Replaces the `N`-term per-slot `wireOtccaAdvantage` sums in `SignedFSBound` (FS-AEAD privacy) and
`SessionAuthBridge` (multi-session FS-AEAD authentication) with a single `multiWireOtccaAdvantage`
call per lookahead mode (`la ∈ {false, true}`) via `MultiWireHop.wire_mix_multi`, and drops the
unnecessary outer factor of `2` on `SessionAuthBridge` (`Pr[false] + Pr[true]` directly bounded by
`∑ j < M, fsAeadAuthMixtureCompBoundMW + 2 * (qd * macForgeryProb)`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.MultiWireSessionBridge

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open _root_.CryptoGames (Party AEADScheme MACScheme WireAEAD)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.FSAEAD (MakesAtMostQueries EqualPubChallenges
  AllQueriesInOneADClass EncMsgsOk EncADsOk)
open _root_.CryptoGames.FSAEAD.Thm5 (IndexedOtccaSpec hp isLookaheadHop slotCount
  slotToHybridHopIndex multiOffRange multiOtBranch multiSlotOtccaReduction sum_range_hopIdx
  slotLift slotRedImpl isQueryBoundP_liftProb slotRedImpl_isQueryBoundP hInit DG multiImplWith
  otOpsWith SpecialOps)
open _root_.CryptoGames.SM.Construction (Header)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  LibsignalCiphertextWithSalt32 MultiSlotIdsSpec LibsignalMultiWireOracleSpec Salt32
  lPubOf lChainPRG lAead lAeadR lIdeal lSaltPRF32 lSaltRed slotSaltRed lWire lFS
  prependIdsSlot lMultiWireRedOfIds dummyKey lCls GuardedOTDecShort GuardedFSInjectShort
  slotSaltImpl slotSaltImplNF SaltSlotSt macForgeryProb)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec
  maxForwardJumps SignalRoundTripShort SignalEncodeFits32 rustLenBound)
open _root_.CryptoGames.LibsignalSM.Proofs.SaltHopKeyed (slotLiftK)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.E2E (prefixAdvAvg prefixPrgAvg prefixPrfAvg fsChainPrgMixtureTerm)
open _root_.CryptoVerification.E2E.Signed (prfAvg)
open _root_.CryptoVerification.E2E.Signed.FSMix (fsAp fsB fsPrgMix salt_mix mac_mix)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift lazyInit sessOffRange
  onAnySess onSess)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsInit fsImpl)
open _root_.CryptoVerification.E2E.Signed.SessionHybrid (boolDist_two_chains_le salt_session_step
  mac_mix_keyed)
open _root_.CryptoVerification.E2E.Signed.SessionFSMix (fsHyb fsHyb_zero fsHyb_step_le
  fsHyb_succ_eq fsHyb_of_offRange lSaltD lSaltPre)
open _root_.CryptoVerification.E2E.Signed.SessionMac (lSessionSlotKey lMacAdv
  lAllSlot_slotSaltImpl_mix_eq lAllSlot_slotSaltImplNF_mix_eq)
open _root_.CryptoVerification.E2E.Signed.SessionWire (fsWireHyb fsWireHyb_zero
  fsWireHyb_slot_eq fsWireHyb_step_le_zero fsWireHyb_of_offRange lWireE)
open _root_.CryptoVerification.E2E.Signed.SessionQueries (lMacAdv_dec fsInjQ)
open _root_.CryptoVerification.E2E.Signed.SessionWireQueries (shortOk GuardedMultiInjectShort
  fsEncBadAD fsOutsideClass lMacAdv_encADsOk lMacAdv_guardedOTDecShort
  lWireE_allQueriesInOneADClass lWireE_encADsOk_of_any)
open _root_.CryptoVerification.LibsignalSession (LCt FsAdv FsCostedReds fsCostedRedsInst
  fsSlotCount evalTwoStage1 pubToAD pubToADCosted multiSlotAdv multiSlotAdvCosted
  multiSlotAdvAuthCosted fsAuthPrgMix fsAuthSWMix signalRoundTripShort_proto
  signalEncodeFits32_proto hopIdx_le multiSlotAdv_clamped_eq multiSlotAdvAuth_clamped_eq
  slotSaltRed_clamped_eq lSaltRed_clamped_eq saltRedComposed_inst_coinSimEquiv
  saltRedAuthComposed_inst_coinSimEquiv fsPrgMixWith_inst_eq fsAuthPrgMixWith_inst_eq)
open Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MultiWireHop (idsFn
  multiWireOtccaAdvantage_eq_boolDist multiWireImpl lMultiWireRedOfIdsImpl lMultiWireRedOfIds_eq
  lMultiWireRedOfIds_isQueryBoundP wire_mix_multi)
open Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out (advBit hRunOut multiRunOut
  cumulativeChainPrgReductionOut multiSlotOtccaReductionOut)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (atomicShortB ValidCoinSim CoinSimEquiv
  compCoinImpl simulateQ_compCoinImpl_run prgAdvantage_congr prfAdvantage_congr)
open Computational.Proofs.ReductionDsl.FsAtomicSoundness (multiSlotAdvAuth
  multiSlotAdvCosted_inst_coinSimEquiv multiSlotAdvAuthCosted_inst_coinSimEquiv)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff MultiSessFsAdv
  TwoModeMultiSessBounds RouterAdvCompat)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthZeroQueries
  (fsAuthPrgMix_eq_zero_of_zero_queries fsAuthSWMix_eq_zero_of_zero_queries)

/-! ## 1. Identity Pair & `CoinSimEquiv` / Zero-Query Congruence Helpers -/

/-- Extract `(idA, idB)` from a party-indexed identity-key map. -/
@[expose] def idsPairOf (idOf : Party → IdentityKey) : IdentityKey × IdentityKey :=
  (idOf .A, idOf .B)

private theorem idsFn_idsPairOf (idOf : Party → IdentityKey) : idsFn (idsPairOf idOf) = idOf := by
  funext p; cases p <;> rfl

private theorem evalDistEq_simulateQ_liftM_mw {κ : Type} {H : OracleSpec.{0, 0} κ}
    {σ : Type} (impl : QueryImpl (unifSpec + H) (StateT σ ProbComp))
    (himpl : ValidCoinSim (fun n => query (spec := unifSpec + H) (.inl n)) impl)
    {α : Type} (p : ProbComp α) :
    ∀ (s : σ),
      (simulateQ impl (liftM p : OracleComp (unifSpec + H) α)).run s =ᵈ
        (p >>= fun a => pure (a, s)) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro s; simp
  | query_bind n k ih =>
    intro s
    change (simulateQ impl
        ((query (spec := unifSpec + H) (.inl n)) >>= fun u =>
          (liftM (k u) : OracleComp (unifSpec + H) α))).run s =ᵈ _
    rw [simulateQ_bind, StateT.run_bind]
    refine ((himpl.coin_eq n s).bind fun z => ih z.1 z.2).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl

theorem coinSimEquiv_prefixAdvAvg_of_support {κ α β : Type} {H : OracleSpec.{0, 0} κ}
    (oa : ProbComp α) (D₁ D₂ : α → OracleComp (unifSpec + H) β)
    (hD : ∀ o ∈ support oa,
      CoinSimEquiv (fun n => query (spec := unifSpec + H) (.inl n)) (D₁ o) (D₂ o)) :
    CoinSimEquiv (fun n => query (spec := unifSpec + H) (.inl n))
      (prefixAdvAvg oa D₁) (prefixAdvAvg oa D₂) := ⟨by
  intro σ impl himpl s
  unfold prefixAdvAvg
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  have hL : ((simulateQ impl (liftM oa : OracleComp (unifSpec + H) α)).run s >>=
      fun z => (simulateQ impl (D₁ z.1)).run z.2) =ᵈ
      (oa >>= fun o => (simulateQ impl (D₁ o)).run s) := by
    refine ((evalDistEq_simulateQ_liftM_mw impl himpl oa s).bind fun _ => EvalDistEq.rfl).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  have hR : ((simulateQ impl (liftM oa : OracleComp (unifSpec + H) α)).run s >>=
      fun z => (simulateQ impl (D₂ z.1)).run z.2) =ᵈ
      (oa >>= fun o => (simulateQ impl (D₂ o)).run s) := by
    refine ((evalDistEq_simulateQ_liftM_mw impl himpl oa s).bind fun _ => EvalDistEq.rfl).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl
  have hM : (oa >>= fun o => (simulateQ impl (D₁ o)).run s) =ᵈ
      (oa >>= fun o => (simulateQ impl (D₂ o)).run s) :=
    evalDistEq_bind_right_of_mem_support oa fun o ho => (hD o ho).run_eq impl himpl s
  exact hL.trans (hM.trans hR.symm)⟩

private theorem coinSimEquiv_simulateQ_run_mw {κ ι σ₁ α : Type}
    {H₁ : OracleSpec.{0, 0} κ} {H₂ : OracleSpec.{0, 0} ι}
    (c₂ : (n : ℕ) → OracleComp H₂ (Fin (n + 1)))
    (step : QueryImpl (unifSpec + H₁) (StateT σ₁ (OracleComp H₂)))
    (hstep_coin : ∀ n s₁, (step (.inl n)).run s₁ = (c₂ n >>= fun u => pure (u, s₁)))
    {p₁ p₂ : OracleComp (unifSpec + H₁) α}
    (hp : CoinSimEquiv (fun n => query (spec := unifSpec + H₁) (.inl n)) p₁ p₂)
    (s₁ : σ₁) :
    CoinSimEquiv c₂ ((simulateQ step p₁).run s₁) ((simulateQ step p₂).run s₁) := ⟨by
  intro σ₂ impl himpl s₂
  have hcomp : ValidCoinSim (fun n => query (spec := unifSpec + H₁) (.inl n))
      (compCoinImpl step impl) := ⟨by
    intro n ⟨s₁', s₂'⟩
    rw [simulateQ_HasQuery_query]
    change (do
      let z ← (simulateQ impl ((step (.inl n)).run s₁')).run s₂'
      pure (z.1.1, (z.1.2, z.2))) =ᵈ
      ((query (m := ProbComp) (spec := unifSpec) n) >>= fun u => pure (u, (s₁', s₂')))
    rw [hstep_coin n s₁', simulateQ_bind, StateT.run_bind]
    refine (((himpl.coin_eq n s₂').bind fun w => by
      simp only [simulateQ_pure, StateT.run_pure]
      exact EvalDistEq.rfl).bind fun _ => EvalDistEq.rfl).trans ?_
    simp only [bind_assoc, pure_bind]
    exact EvalDistEq.rfl⟩
  rw [simulateQ_compCoinImpl_run step impl p₁ s₁ s₂,
    simulateQ_compCoinImpl_run step impl p₂ s₁ s₂]
  exact (hp.run_eq (compCoinImpl step impl) hcomp (s₁, s₂)).map _⟩

private theorem cumulativeChainPrgReductionOut_evalDistEq
    {CK MK AD M C : Type} [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip j : ℕ)
    (F : Bool → CryptoGames.FSAEAD.Thm5.HState CK MK AD M C → Bool)
    {B₁ B₂ : CryptoGames.FSAEAD.RatchetAdversary CK MK AD M C}
    (hB : CoinSimEquiv (fun n => query (spec := unifSpec +
      CryptoVerification.E2E.Signed.SessionFS.fsSpec CK MK AD M C) (.inl n)) B₁ B₂)
    (mt : CK × MK) :
    cumulativeChainPrgReductionOut ideal ae G maxSkip j F B₁ mt =ᵈ
      cumulativeChainPrgReductionOut ideal ae G maxSkip j F B₂ mt := by
  unfold cumulativeChainPrgReductionOut hRunOut
  rw [← _root_.CryptoGames.FSAEAD.Thm5.Costed.multiImplWith_zero_none ideal ae G maxSkip
    (hp (j / 2) 0 (isLookaheadHop j)) (DG G) rfl]
  refine EvalDistEq.rfl.bind fun b => ?_
  have hrun := (coinSimEquiv_simulateQ_run_mw
    (fun n => query (spec := unifSpec) n)
    (multiImplWith ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j))
      0 (DG G) (none : Option (SpecialOps AD M C ProbComp)))
    (fun n s => by
      rw [_root_.CryptoGames.FSAEAD.Thm5.Costed.multiImplWith_inl_run]
      simp [map_eq_bind_pure_comp])
    hB (hInit b (.mat (j / 2) mt))).evalDistEq_unifSpec
  exact hrun.bind fun _ => EvalDistEq.rfl

private theorem multiSlotOtccaReductionOut_coinSimEquiv
    {CK MK AD M C : Type} [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip N : ℕ) (la : Bool)
    (F : Bool → CryptoGames.FSAEAD.Thm5.HState CK MK AD M C → Bool)
    {B₁ B₂ : CryptoGames.FSAEAD.RatchetAdversary CK MK AD M C}
    (hB : CoinSimEquiv (fun n => query (spec := unifSpec +
      CryptoVerification.E2E.Signed.SessionFS.fsSpec CK MK AD M C) (.inl n)) B₁ B₂) :
    CoinSimEquiv (fun n => query (spec := IndexedOtccaSpec AD M C) (.inl n))
      (multiSlotOtccaReductionOut ideal ae G maxSkip N la F B₁)
      (multiSlotOtccaReductionOut ideal ae G maxSkip N la F B₂) := by
  unfold multiSlotOtccaReductionOut multiRunOut
  refine coinSimEquiv_prefixAdvAvg_of_support ($ᵗ Bool) _ _ fun b _ => ?_
  refine (coinSimEquiv_simulateQ_run_mw
    (fun n => query (spec := IndexedOtccaSpec AD M C) (.inl n))
    (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) (some (otOpsWith ideal)))
    (fun n s => by
      rw [_root_.CryptoGames.FSAEAD.Thm5.Costed.multiImplWith_inl_run]
      rfl)
    hB (hInit b .unknown)).bind fun _ => CoinSimEquiv.refl _

theorem prependIdsSlot_coinSimEquiv {Pt : Type} {ℓ : ℕ} (ids : IdentityKey × IdentityKey)
    {B₁ B₂ : AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32}
    (hB : CoinSimEquiv (fun n => query (spec := IndexedOtccaSpec
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (.inl n))
      B₁ B₂) :
    CoinSimEquiv (fun n => query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ) (.inl n))
      (prependIdsSlot ids B₁) (prependIdsSlot ids B₂) := by
  let step : QueryImpl (IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
        LibsignalCiphertextWithSalt32)
      (StateT Unit (OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ))) := QueryImpl.mk fun q =>
    match q with
    | .inl n => StateT.lift (query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ) (.inl n))
    | .inr (.inl qEnc) => StateT.lift (query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ)
        (.inr (.inl (qEnc, ids))))
    | .inr (.inr qDec) => StateT.lift (query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ)
        (.inr (.inr (qDec, ids))))
  have hrun : ∀ B, prependIdsSlot ids B = Prod.fst <$> (simulateQ step B).run () := by
    intro B
    unfold prependIdsSlot
    induction B using OracleComp.inductionOn with
    | pure a => rfl
    | query_bind t k ih =>
      rcases t with n | qEnc | qDec <;>
        · simp only [simulateQ_bind, simulateQ_spec_query, step, StateT.run_bind, StateT.run_lift,
            map_bind]
          exact bind_congr fun u => ih u
  rw [hrun B₁, hrun B₂]
  exact (coinSimEquiv_simulateQ_run_mw
    (fun n => query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ) (.inl n)) step
    (fun n _ => by simp [step, StateT.run_lift, map_eq_bind_pure_comp]) hB ()).map Prod.fst

theorem lMultiWireRedOfIds_coinSimEquiv {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    {B₁ B₂ : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool}
    (hB : CoinSimEquiv (fun n => query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ) (.inl n)) B₁ B₂) :
    CoinSimEquiv (fun n => query (spec := LibsignalMultiWireOracleSpec ℓ) (.inl n))
      (lMultiWireRedOfIds C codec ℓ encT B₁) (lMultiWireRedOfIds C codec ℓ encT B₂) := by
  rw [lMultiWireRedOfIds_eq, lMultiWireRedOfIds_eq, StateT.run'_eq, StateT.run'_eq]
  exact (coinSimEquiv_simulateQ_run_mw
    (fun n => query (spec := LibsignalMultiWireOracleSpec ℓ) (.inl n))
    (lMultiWireRedOfIdsImpl C codec ℓ encT)
    (fun n s => by simp [lMultiWireRedOfIdsImpl, StateT.run_lift, map_eq_bind_pure_comp]) hB
    (fun _ => none)).map Prod.fst

theorem multiWireOtccaAdvantage_congr {K AD H M M' C T : Type}
    [SampleableType K] [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T)
    {A₁ A₂ : WireAEAD.MultiWireAdversary AD H M M' T}
    (h : CoinSimEquiv (fun n => query (spec := unifSpec + WireAEAD.multiWireSpec AD H M M' T) (.inl n))
      A₁ A₂) :
    ae.multiWireOtccaAdvantage A₁ = ae.multiWireOtccaAdvantage A₂ := by
  unfold WireAEAD.multiWireOtccaAdvantage WireAEAD.multiWireOtccaGame WireAEAD.multiWireBranch
  have hg : (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let b' ← (simulateQ (multiWireImpl ae) A₁).run' { b }
        return (b == b')) =ᵈ
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let b' ← (simulateQ (multiWireImpl ae) A₂).run' { b }
        return (b == b')) := by
    refine EvalDistEq.rfl.bind fun b => ?_
    have himpl : ValidCoinSim
        (fun n => query (spec := unifSpec + WireAEAD.multiWireSpec AD H M M' T) (.inl n))
        (multiWireImpl ae) := ⟨fun n s => by
      simp [multiWireImpl, QueryImpl.liftTarget, map_eq_bind_pure_comp]⟩
    have hrun := h.run_eq (multiWireImpl ae) himpl { b }
    simp only [StateT.run'_eq, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    exact hrun.bind fun _ => EvalDistEq.rfl
  exact congrArg Measure.boolBias hg.evalDist_eq

theorem multiWireOtccaAdvantage_prefixAdvAvg_congr_of_support {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (D₁ D₂ : α → OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool)
    (hD : ∀ o ∈ support oa, D₁ o = D₂ o) :
    (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT (prefixAdvAvg oa D₁)) =
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT (prefixAdvAvg oa D₂)) :=
  multiWireOtccaAdvantage_congr (lWire C codec ℓ)
    (lMultiWireRedOfIds_coinSimEquiv C codec ℓ encT
      (coinSimEquiv_prefixAdvAvg_of_support oa D₁ D₂ fun o ho => CoinSimEquiv.of_eq (hD o ho)))

private theorem slotSaltRed_coinSimEquiv {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N k : ℕ)
    {B₁ B₂ : AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32}
    (hB : CoinSimEquiv (fun n => query (spec := IndexedOtccaSpec
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (.inl n))
      B₁ B₂) :
    CoinSimEquiv (fun n => query (spec := IndexedOtccaSpec
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (.inl n))
      (slotSaltRed C codec ℓ encT idOf N k B₁) (slotSaltRed C codec ℓ encT idOf N k B₂) := by
  unfold slotSaltRed
  refine (CoinSimEquiv.refl _).bind fun K₀ => (CoinSimEquiv.refl _).bind fun ks => ?_
  exact (coinSimEquiv_simulateQ_run_mw
    (fun n => query (spec := IndexedOtccaSpec
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (.inl n))
    (slotRedImpl (CryptoGames.FSAEAD.Thm5.otImpl (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf))
      (slotSaltImpl C codec ℓ encT idOf false) k)
    (fun _ _ => by simp [slotRedImpl, StateT.run_lift, map_eq_bind_pure_comp])
    hB (CryptoGames.FSAEAD.Thm5.initOStM false K₀ ks, fun _ => {})).map Prod.fst

private theorem lSaltRed_coinSimEquiv {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {B₁ B₂ : AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32}
    (hB : CoinSimEquiv (fun n => query (spec := IndexedOtccaSpec
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (.inl n))
      B₁ B₂) :
    CoinSimEquiv (fun n => query (spec := unifSpec + MACScheme.prfSpec Salt32
      CryptoGames.HKDF.DerivedMessageKeys) (.inl n))
      (lSaltRed C codec ℓ encT idOf B₁) (lSaltRed C codec ℓ encT idOf B₂) := by
  unfold lSaltRed
  refine (CoinSimEquiv.refl _).bind fun b => ?_
  simp only [StateT.run']
  exact ((coinSimEquiv_simulateQ_run_mw _ _ (fun _ _ => rfl) hB none).map Prod.fst).bind
    fun _ => CoinSimEquiv.refl _

private theorem pubToAD_encADsOk_mw {Pt : Type} [DecidableEq Pt] (ℓ : ℕ) (A : FsAdv Pt ℓ)
    (hshort : EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) A) :
    EncADsOk (fun ap : Header Pt × LibsignalMsgPublicPart => atomicShortB ap.2)
      (pubToAD protoSignalCodec A) :=
  CryptoGames.LibsignalSM.Proofs.ProstPubToAD.pubRed_encADsOk
    atomicShortB (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2) A hshort

private lemma multiSlotAdv_otEncADsOk_mw {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) (la : Bool) (A : FsAdv Pt ℓ)
    (hshort : EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) A) :
    AEADScheme.OTEncADsOk
      (fun ia : ℕ × (Header Pt × LibsignalMsgPublicPart) => atomicShortB ia.2.2)
      (multiSlotAdv C protoSignalCodec ℓ encT idOf qR la A) :=
  CryptoGames.LibsignalSM.Proofs.ProstFSAEADBound.multiRedWith_otEncADsOk
    (fun ap : Header Pt × LibsignalMsgPublicPart => atomicShortB ap.2)
    (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la
    (pubToAD protoSignalCodec A) (pubToAD_encADsOk_mw ℓ A hshort)

private lemma slotSaltRed_otEncADsOk_mw {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N k : ℕ)
    (B : AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt)
    (hB : AEADScheme.OTEncADsOk
      (fun ia : ℕ × (Header Pt × LibsignalMsgPublicPart) => atomicShortB ia.2.2) B) :
    AEADScheme.OTEncADsOk
      (fun ia : ℕ × (Header Pt × LibsignalMsgPublicPart) => atomicShortB ia.2.2)
      (slotSaltRed C protoSignalCodec ℓ encT idOf N k B) := by
  unfold slotSaltRed AEADScheme.OTEncADsOk
  have hQu : ∀ u, ¬(AEADScheme.otEncBad (M := Plain ℓ) (C := LCt)
      (fun ia : ℕ × (Header Pt × LibsignalMsgPublicPart) => atomicShortB ia.2.2) (.inl u) = true) :=
    fun u => by simp [AEADScheme.otEncBad]
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind (isQueryBoundP_liftProb hQu _) fun _ _ => ?_
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind (isQueryBoundP_liftProb hQu _) fun _ _ => ?_
  exact (isQueryBoundP_map_iff _ _ _).mpr (slotRedImpl_isQueryBoundP _ _ k hQu B _ hB)

private lemma multiSlotAdvAuth_otEncADsOk_mw {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qR : ℕ) (la : Bool) (A : FsAdv Pt ℓ)
    (hshort : EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) A) :
    AEADScheme.OTEncADsOk
      (fun ia : ℕ × (Header Pt × LibsignalMsgPublicPart) => atomicShortB ia.2.2)
      (multiSlotAdvAuth C protoSignalCodec ℓ encT idOf qR la A) := by
  have hbase := multiSlotAdv_otEncADsOk_mw C ℓ encT idOf qR la A hshort
  unfold AEADScheme.OTEncADsOk at hbase ⊢
  let P : OracleComp _ Bool := multiSlotAdvAuth C protoSignalCodec ℓ encT idOf qR la A
  let Q : OracleComp _ Bool := multiSlotAdv C protoSignalCodec ℓ encT idOf qR la A
  have hmap : ((fun _ : Bool => ()) <$> P) = ((fun _ : Bool => ()) <$> Q) := by
    dsimp only [P, Q]
    unfold multiSlotAdvAuth multiSlotAdv multiSlotOtccaReductionOut multiSlotOtccaReduction
      Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out.multiRunOut
      CryptoGames.FSAEAD.Thm5.multiRunWith
    simp only [map_bind, map_pure]
  have hm := (isQueryBoundP_map_iff Q (fun _ : Bool => ()) _).mpr hbase
  rw [← hmap] at hm
  exact (isQueryBoundP_map_iff P (fun _ : Bool => ()) _).mp hm

/-! ## 2. Multi-Wire FS-AEAD Privacy Bound (`lFS_bound_mix_mw`, `lFS_bound_mix_costed_mw`) -/

/-- Combined salt-PRF, MAC-forgery, and single multi-instance wire OT-CCA bound on `multiOtBranch`
mixtures (replaces the `N`-term per-slot wire sum in `SignedFSStages.multiOtBranch_mix_le`). -/
theorem multiOtBranch_mix_le_mw {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey)
    (B : α → AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32)
    (hrt : SignalRoundTripShort codec) (hfit : SignalEncodeFits32 codec)
    (hℓ : ℓ + 16 < 2 ^ 31 + 16) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    {N qd : ℕ} (hN : N ≤ 2 ^ 32)
    (hoff : ∀ o, (B o).IsQueryBoundP (fun t => multiOffRange N t = true) 0)
    (hqd : ∀ o, AEADScheme.MakesAtMostDecQueries (B o) qd)
    (hcls : ∀ o, AEADScheme.OTAllQueriesInOneADClass lCls (B o))
    (hshort : ∀ o, AEADScheme.OTEncADsOk
      (fun a : ℕ × (Header Pt × LibsignalMsgPublicPart) => a.2.2.shortB) (B o))
    (hdec : ∀ o, GuardedOTDecShort (B o)) :
    𝒟[oa >>= fun o => multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
        true N (B o)].boolDist
      𝒟[oa >>= fun o => multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
        false N (B o)] ≤
      (∑ k ∈ Finset.range N,
        2 * (lSaltPRF32 C.F).prfAdvantage
          (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
            (slotSaltRed C codec ℓ encT (idOf o) N k (B o)))) +
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o => prependIdsSlot (idsPairOf (idOf o)) (B o))) +
      (qd : ℝ≥0∞) * macForgeryProb C.F := by
  have hℓ_rust : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
  rw [Measure.boolDist_comm]
  have h2 := salt_mix C codec ℓ encT oa idOf B N hoff
  have h3 := mac_mix C codec ℓ encT oa idOf B hfit hℓ hqd hshort hdec
  have h4 := wire_mix_multi C codec ℓ encT oa (fun o => idOf o .A) (fun o => idOf o .B) B
    hrt hℓ_rust hinj hdum hN hoff hcls hshort
  have hid : ∀ o, idsFn (idOf o .A, idOf o .B) = idOf o := fun o => idsFn_idsPairOf (idOf o)
  simp only [hid] at h4
  refine ((Measure.boolDist_triangle _ _ _).trans (add_le_add h2
    ((Measure.boolDist_triangle _ _ _).trans (add_le_add h3 h4)))).trans (le_of_eq ?_)
  dsimp only [prefixAdvAvg, idsPairOf]
  ring

/-- Mixture-averaged salt-PRF term at hybrid hop `m` (without the per-slot wire term). -/
@[expose] noncomputable def fsSaltMix {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip q : ℕ)
    (A : α → FsAdv Pt ℓ) (m : ℕ) : ℝ≥0∞ :=
  2 * (lSaltPRF32 C.F).prfAdvantage
    (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
      (slotSaltRed C codec ℓ encT (idOf o) (if isLookaheadHop m then q + (maxSkip + 1) else q)
        (m / 2) (fsB C codec ℓ encT (idOf o) maxSkip q (isLookaheadHop m) (A o))))

/-- Multi-wire averaged FS-AEAD privacy short bound over a prefix distribution `oa`. -/
@[expose] noncomputable def fsShortBoundMixMW {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip q qd : ℕ)
    (A : α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ((∑ j ∈ Finset.range (slotCount maxSkip q),
          (fsPrgMix C codec ℓ encT oa idOf maxSkip A (slotToHybridHopIndex q j) +
            fsSaltMix C codec ℓ encT oa idOf maxSkip q A (slotToHybridHopIndex q j))) +
        ((lWire C codec ℓ).multiWireOtccaAdvantage
            (lMultiWireRedOfIds C codec ℓ encT
              (prefixAdvAvg oa fun o =>
                prependIdsSlot (idsPairOf (idOf o)) (fsB C codec ℓ encT (idOf o) maxSkip q false (A o)))) +
          (lWire C codec ℓ).multiWireOtccaAdvantage
            (lMultiWireRedOfIds C codec ℓ encT
              (prefixAdvAvg oa fun o =>
                prependIdsSlot (idsPairOf (idOf o)) (fsB C codec ℓ encT (idOf o) maxSkip q true (A o)))))) +
    4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

/-- Multi-wire analogue of `SignedFSBound.lFS_bound_mix`. -/
theorem lFS_bound_mix_mw {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (hD : ∀ k x, C.D k (C.E k x) = x)
    (codec : SignalMessageProtoCodec) (hrt : SignalRoundTripShort codec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip : ℕ) (hms : maxSkip ≤ 25000)
    (A : α → FsAdv Pt ℓ) (q qd : ℕ)
    (hq : ∀ o, MakesAtMostQueries (A o) q)
    (hqd : ∀ o, CryptoGames.FSAEAD.MakesAtMostDecQueries (A o) qd)
    (hq32 : q + 25002 < 2 ^ 32)
    (heq : ∀ o, EqualPubChallenges (A o))
    (hcls : ∀ o, AllQueriesInOneADClass (fun h : Header Pt => h.1) (A o))
    (hshort : ∀ o, EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) (A o))
    (hinj_short : ∀ o, GuardedFSInjectShort (A o)) :
    𝒟[oa >>= fun o => CryptoGames.FSAEAD.game (lFS C codec ℓ encT (idOf o) maxSkip) (A o)].boolBias ≤
      fsShortBoundMixMW C codec ℓ encT oa idOf maxSkip q qd A := by
  have hℓ_rust : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
  have hred := fun o => CryptoGames.LibsignalSM.Proofs.ProstPubToAD.pubMsg_red_on
    (lAead C codec ℓ encT (idOf o)) (lPubOf codec) LibsignalMsgPublicPart.shortB
    (CryptoGames.LibsignalSM.Proofs.ProstMsgAeadCorrect.lPubOf_enc_short_proof C codec hrt ℓ hℓ_rust
      encT (idOf o))
    (lChainPRG C.F) maxSkip (fun h : Header Pt => h.1) (A o) q (hq o) (heq o) (hcls o) (hshort o)
  have hq' : ∀ o, MakesAtMostQueries (fsAp codec (A o)) q := fun o => (hred o).1
  have hA' : ∀ o, EncADsOk (fun ap : Header Pt × LibsignalMsgPublicPart => ap.2.shortB)
      (fsAp codec (A o)) := fun o => (hred o).2.2.1
  have hinj_A' : ∀ o, GuardedFSInjectShort (fsAp codec (A o)) := fun o =>
    CryptoGames.LibsignalSM.Proofs.ProstFSAEADBound.pubRed_guardedFSInjectShort _ (A o) (hinj_short o)
  have hqd' : ∀ o, CryptoGames.FSAEAD.MakesAtMostDecQueries (fsAp codec (A o)) qd := fun o =>
    CryptoGames.LibsignalSM.Proofs.IndexRestrictions.pubRed_makesAtMostDecQueries _ (A o) (hqd o)
  have hcls' : ∀ o, AllQueriesInOneADClass (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1)
      (fsAp codec (A o)) := fun o =>
    CryptoGames.LibsignalSM.Proofs.IndexRestrictions.pubRed_adClassConst (fun h : Header Pt => h.1) _
      (A o) (hcls o)
  have hgame : ∀ o, 𝒟[CryptoGames.FSAEAD.game (lFS C codec ℓ encT (idOf o) maxSkip) (A o)] =
      𝒟[CryptoGames.FSAEAD.game
        (CryptoGames.FSAEAD.fromAEADPRG (lAeadR C codec ℓ encT (idOf o)) (lChainPRG C.F) maxSkip)
        (fsAp codec (A o))] := fun o =>
    congrArg evalDist (CryptoGames.LibsignalSM.Proofs.SignedPubToAD.game_pubMsg_eq_on
      (lAead C codec ℓ encT (idOf o)) (lPubOf codec) (lChainPRG C.F) maxSkip
      LibsignalMsgPublicPart.shortB
      (CryptoGames.LibsignalSM.Proofs.ProstMsgAeadCorrect.lPubOf_enc_short_proof C codec hrt ℓ hℓ_rust
        encT (idOf o))
      (A o) (heq o) (hshort o))
  rw [evalDist_bind_congr oa _ _ hgame]
  have hthm5 := CryptoVerification.E2E.Signed.Thm5Mix.theorem5_mix_multi
    (lIdeal C codec ℓ encT) (lChainPRG C.F) maxSkip oa
    (fun o => lAeadR C codec ℓ encT (idOf o)) (fun o => fsAp codec (A o))
    (fun ap : Header Pt × LibsignalMsgPublicPart => ap.2.shortB)
    (fun o => CryptoGames.LibsignalSM.Proofs.ProstMsgAeadCorrect.lAeadR_correctOn_short_proof
      C hD codec hrt ℓ hℓ_rust encT (idOf o))
    q hq' hA'
  have hchain : ∀ la : Bool,
      𝒟[oa >>= fun o => multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o)) true
          (if la then q + (maxSkip + 1) else q) (fsB C codec ℓ encT (idOf o) maxSkip q la (A o))].boolDist
        𝒟[oa >>= fun o => multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o)) false
          (if la then q + (maxSkip + 1) else q) (fsB C codec ℓ encT (idOf o) maxSkip q la (A o))] ≤
      (∑ k ∈ Finset.range (if la then q + (maxSkip + 1) else q),
        fsSaltMix C codec ℓ encT oa idOf maxSkip q A (2 * k + la.toNat)) +
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (idsPairOf (idOf o)) (fsB C codec ℓ encT (idOf o) maxSkip q la (A o)))) +
      (qd : ℝ≥0∞) * macForgeryProb C.F := by
    intro la
    have hN : (if la then q + (maxSkip + 1) else q) ≤ 2 ^ 32 := by cases la <;> simp <;> omega
    refine (multiOtBranch_mix_le_mw C codec ℓ encT oa idOf
      (fun o => fsB C codec ℓ encT (idOf o) maxSkip q la (A o)) hrt hfit hℓ hinj hdum hN
      (fun o => CryptoGames.FSAEAD.Thm5.multiRedWith_offRange _ _ _ _ _ la (fsAp codec (A o)))
      (fun o => CryptoGames.LibsignalSM.Proofs.ProstFSAEADBound.multiRedWith_makesAtMostDecQueries
        _ _ _ _ _ la (fsAp codec (A o)) (hqd' o))
      (fun o => CryptoGames.LibsignalSM.Proofs.ProstFSAEADBound.multiRedWith_otADClassConst
        (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1) _ _ _ _ _ la (fsAp codec (A o))
        (hcls' o))
      (fun o => CryptoGames.LibsignalSM.Proofs.ProstFSAEADBound.multiRedWith_otEncADsOk
        (fun ap : Header Pt × LibsignalMsgPublicPart => ap.2.shortB) _ _ _ _ _ la (fsAp codec (A o))
        (hA' o))
      (fun o => CryptoGames.LibsignalSM.Proofs.ProstFSAEADBound.multiRedWith_guardedOTDecShort
        C codec hfit ℓ hℓ encT (idOf o) maxSkip _ la (fsAp codec (A o)) (hA' o) (hinj_A' o))).trans
      (le_of_eq ?_)
    refine congrArg (· + _ + (qd : ℝ≥0∞) * macForgeryProb C.F) (Finset.sum_congr rfl fun k _ => ?_)
    have hdiv : (2 * k + la.toNat) / 2 = k := by
      cases la <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have hla : isLookaheadHop (2 * k + la.toNat) = la := by
      cases la <;> simp [isLookaheadHop, Nat.add_mod]
    unfold fsSaltMix
    rw [hdiv, hla]
  have hF := hchain false
  have hT := hchain true
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, add_zero] at hF hT
  refine hthm5.trans ?_
  have hsplitS := sum_range_hopIdx (fsSaltMix C codec ℓ encT oa idOf maxSkip q A) maxSkip q
  unfold fsShortBoundMixMW
  rw [Finset.sum_add_distrib, hsplitS]
  calc _ ≤ 2 * ∑ j ∈ Finset.range (slotCount maxSkip q),
          fsPrgMix C codec ℓ encT oa idOf maxSkip A (slotToHybridHopIndex q j) +
        2 * (((∑ k ∈ Finset.range q, fsSaltMix C codec ℓ encT oa idOf maxSkip q A (2 * k)) +
            (lWire C codec ℓ).multiWireOtccaAdvantage
              (lMultiWireRedOfIds C codec ℓ encT
                (prefixAdvAvg oa fun o =>
                  prependIdsSlot (idsPairOf (idOf o)) (fsB C codec ℓ encT (idOf o) maxSkip q false (A o)))) +
            (qd : ℝ≥0∞) * macForgeryProb C.F) +
          ((∑ k ∈ Finset.range (q + (maxSkip + 1)),
              fsSaltMix C codec ℓ encT oa idOf maxSkip q A (2 * k + 1)) +
            (lWire C codec ℓ).multiWireOtccaAdvantage
              (lMultiWireRedOfIds C codec ℓ encT
                (prefixAdvAvg oa fun o =>
                  prependIdsSlot (idsPairOf (idOf o)) (fsB C codec ℓ encT (idOf o) maxSkip q true (A o)))) +
            (qd : ℝ≥0∞) * macForgeryProb C.F)) := by
        unfold fsPrgMix
        gcongr
        · exact hF
        · exact hT
    _ = _ := by ring

/-- Costed multi-wire mixture-averaged FS-AEAD privacy bound (`2 * ((∑ k, prg + 2*salt) +
multiWire(false) + multiWire(true)) + 4 * qd * macForgeryProb`). -/
@[expose] noncomputable def fsAeadMixtureBoundMW {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) {encT : Pt → PublicKey}
    (oa : ProbComp α) {idOf : α → Party → IdentityKey} (q qd : ℕ)
    (R : ∀ o, FsCostedReds C codec ℓ encT (idOf o))
    (A : α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  2 * ((∑ j ∈ Finset.range (fsSlotCount q),
        let m := slotToHybridHopIndex q j
        let la := isLookaheadHop m
        (fsChainPrgMixtureTerm C oa q R A m +
          2 * (lSaltPRF32 C.F).prfAdvantage
            (prefixPrfAvg oa fun o =>
              (R o).lSaltRed.eval
                (fun _ => ((R o).slotSaltRed m).eval
                  (fun _ => multiSlotAdvCosted q (R o) la (A o)) ()) ()))) +
      ((lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (idsPairOf (idOf o)) (multiSlotAdvCosted q (R o) false (A o)))) +
        (lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (idsPairOf (idOf o)) (multiSlotAdvCosted q (R o) true (A o)))))) +
    4 * ((qd : ℝ≥0∞) * macForgeryProb C.F)

theorem fsAeadMixtureBoundMW_inst_eq {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (oa : ProbComp α)
    (idOf : α → Party → IdentityKey) (qR qd : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hinj : Function.Injective encT) (A : α → FsAdv Pt ℓ)
    (hA : ∀ o, MakesAtMostQueries (A o) qR)
    (hshort : ∀ o, EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (A o)) :
    fsAeadMixtureBoundMW C protoSignalCodec ℓ oa qR qd
        (fun o => fsCostedRedsInst C protoSignalCodec ℓ encT (idOf o) qR) A =
      fsShortBoundMixMW C protoSignalCodec ℓ encT oa idOf 25000 qR qd A := by
  unfold fsAeadMixtureBoundMW fsShortBoundMixMW
  have hslot : fsSlotCount qR = slotCount 25000 qR := rfl
  rw [← hslot]
  refine congrArg (· + 4 * ((qd : ℝ≥0∞) * macForgeryProb C.F))
    (congrArg (2 * ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_)
      (congrArg₂ (· + ·) ?_ ?_)))
  · have hj := hopIdx_le qR k (Finset.mem_range.mp hk)
    dsimp only
    rw [fsPrgMixWith_inst_eq C protoSignalCodec ℓ encT oa idOf qR _ hℓ hj hinj A hA hshort]
    refine congrArg (_ + ·) (congrArg (2 * ·) ?_)
    unfold CryptoVerification.E2E.prefixPrfAvg CryptoVerification.E2E.Signed.prfAvg
    refine prfAdvantage_congr (lSaltPRF32 C.F) ((CoinSimEquiv.refl _).bind fun o => ?_)
    refine (saltRedComposed_inst_coinSimEquiv C protoSignalCodec ℓ encT (idOf o) qR _
      hℓ hj hinj (A o) (hA o)).trans (CoinSimEquiv.of_eq ?_)
    have hM_ok := multiSlotAdv_otEncADsOk_mw C ℓ encT (idOf o) qR
      (isLookaheadHop (slotToHybridHopIndex qR k)) (A o) (hshort o)
    rw [multiSlotAdv_clamped_eq C ℓ encT (idOf o) qR _ (A o) (hshort o),
      slotSaltRed_clamped_eq C ℓ encT (idOf o) _ _ _ hM_ok,
      lSaltRed_clamped_eq C ℓ encT (idOf o) _
        (slotSaltRed_otEncADsOk_mw C ℓ encT (idOf o) _ _ _ hM_ok)]
    rfl
  · refine multiWireOtccaAdvantage_congr (lWire C protoSignalCodec ℓ)
      (lMultiWireRedOfIds_coinSimEquiv C protoSignalCodec ℓ encT
        (coinSimEquiv_prefixAdvAvg_of_support oa _ _ fun o _ =>
          prependIdsSlot_coinSimEquiv (idsPairOf (idOf o))
            ((multiSlotAdvCosted_inst_coinSimEquiv C protoSignalCodec ℓ encT (idOf o) qR false
              hℓ hinj (A o) (hA o)).trans
              (CoinSimEquiv.of_eq (multiSlotAdv_clamped_eq C ℓ encT (idOf o) qR false (A o)
                (hshort o))))))
  · refine multiWireOtccaAdvantage_congr (lWire C protoSignalCodec ℓ)
      (lMultiWireRedOfIds_coinSimEquiv C protoSignalCodec ℓ encT
        (coinSimEquiv_prefixAdvAvg_of_support oa _ _ fun o _ =>
          prependIdsSlot_coinSimEquiv (idsPairOf (idOf o))
            ((multiSlotAdvCosted_inst_coinSimEquiv C protoSignalCodec ℓ encT (idOf o) qR true
              hℓ hinj (A o) (hA o)).trans
              (CoinSimEquiv.of_eq (multiSlotAdv_clamped_eq C ℓ encT (idOf o) qR true (A o)
                (hshort o))))))

/-! ## 3. Multi-Wire Multi-Session Authentication Bridge (No Wasted `2 *`) -/

/-- Multi-wire session step (`wire_mix_multi` replacing the `N`-slot sum of `wire_session_step`). -/
theorem wire_session_step_mw {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey)
    (hrt : SignalRoundTripShort codec) (hℓ : ℓ + 16 < rustLenBound)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) {N : ℕ} (hN : N ≤ 2 ^ 32)
    (E : α → AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32)
    (hoff : ∀ o, (E o).IsQueryBoundP (fun t => multiOffRange N t = true) 0)
    (hcls : ∀ o, AEADScheme.OTAllQueriesInOneADClass lCls (E o))
    (hshort : ∀ o, AEADScheme.OTEncADsOk
      (fun a : ℕ × (Header Pt × LibsignalMsgPublicPart) => a.2.2.shortB) (E o))
    (HL HR : ProbComp Bool) (post : ℝ≥0∞)
    (hL : 𝒟[HL] = 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (slotLift (slotSaltImplNF C codec ℓ
      encT (idOf o) false)) (E o)).run (fun _ => {})])
    (hR : 𝒟[oa >>= fun o => multiOtBranch (lIdeal C codec ℓ encT)
      (lAeadR C codec ℓ encT (idOf o)) true N (E o)].boolDist 𝒟[HR] ≤ post) :
    𝒟[HL].boolDist 𝒟[HR] ≤
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o => prependIdsSlot (idsPairOf (idOf o)) (E o))) + post := by
  rw [hL]
  have hw := wire_mix_multi C codec ℓ encT oa (fun o => idOf o .A) (fun o => idOf o .B) E
    hrt hℓ hinj hdum hN hoff hcls hshort
  have hid : ∀ o, idsFn (idOf o .A, idOf o .B) = idOf o := fun o => idsFn_idsPairOf (idOf o)
  simp only [hid] at hw
  exact (Measure.boolDist_triangle _ _ _).trans (add_le_add hw hR)

/-- Multi-wire analogue of `SessionHybrid.sessionHybrid_mix_le`. -/
theorem sessionHybrid_mix_le_mw {Pt : Type} [DecidableEq Pt] {α κ : Type} [DecidableEq κ]
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey)
    (hrt : SignalRoundTripShort codec) (hfit : SignalEncodeFits32 codec)
    (hℓ : ℓ + 16 < 2 ^ 31 + 16) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (q : ℕ) (Hs Hw : ℕ → ProbComp Bool)
    (Ns : ℕ → ℕ)
    (D : ℕ → α → AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32)
    (hoffD : ∀ j o, (D j o).IsQueryBoundP (fun t => multiOffRange (Ns j) t = true) 0)
    (pre : ℕ → ℝ≥0∞)
    (hDL : ∀ j < q, 𝒟[Hs j].boolDist 𝒟[oa >>= fun o => multiOtBranch (lIdeal C codec ℓ encT)
      (lAeadR C codec ℓ encT (idOf o)) false (Ns j) (D j o)] ≤ pre j)
    (hDR : ∀ j < q, 𝒟[Hs (j + 1)] = 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ
      (slotLift (slotSaltImpl C codec ℓ encT (idOf o) false)) (D j o)).run (fun _ => {})])
    (sk : α → ℕ × (Header Pt × LibsignalMsgPublicPart) → κ)
    (A : α → AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32)
    {qd : ℕ} (hqdA : ∀ o, AEADScheme.MakesAtMostDecQueries (A o) qd)
    (hshortA : ∀ o, AEADScheme.OTEncADsOk
      (fun a : ℕ × (Header Pt × LibsignalMsgPublicPart) => a.2.2.shortB) (A o))
    (hdecA : ∀ o, GuardedOTDecShort (A o))
    (hAL : 𝒟[Hs q] = 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (slotLiftK (sk o)
      (slotSaltImpl C codec ℓ encT (idOf o) false)) (A o)).run (fun _ => {})])
    (hAR : 𝒟[Hw 0] = 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (slotLiftK (sk o)
      (slotSaltImplNF C codec ℓ encT (idOf o) false)) (A o)).run (fun _ => {})])
    (Nw : ℕ → ℕ) (hNw : ∀ j, Nw j ≤ 2 ^ 32)
    (E : ℕ → α → AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32)
    (hoffE : ∀ j o, (E j o).IsQueryBoundP (fun t => multiOffRange (Nw j) t = true) 0)
    (hclsE : ∀ j o, AEADScheme.OTAllQueriesInOneADClass lCls (E j o))
    (hshortE : ∀ j o, AEADScheme.OTEncADsOk
      (fun a : ℕ × (Header Pt × LibsignalMsgPublicPart) => a.2.2.shortB) (E j o))
    (post : ℕ → ℝ≥0∞)
    (hEL : ∀ j < q, 𝒟[Hw j] = 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ
      (slotLift (slotSaltImplNF C codec ℓ encT (idOf o) false)) (E j o)).run (fun _ => {})])
    (hER : ∀ j < q, 𝒟[oa >>= fun o => multiOtBranch (lIdeal C codec ℓ encT)
      (lAeadR C codec ℓ encT (idOf o)) true (Nw j) (E j o)].boolDist 𝒟[Hw (j + 1)] ≤ post j) :
    𝒟[Hs 0].boolDist 𝒟[Hw q] ≤
      (∑ j ∈ Finset.range q,
        (pre j + ∑ k ∈ Finset.range (Ns j), 2 * (lSaltPRF32 C.F).prfAdvantage
          (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
            (slotSaltRed C codec ℓ encT (idOf o) (Ns j) k (D j o))))) +
      (qd : ℝ≥0∞) * macForgeryProb C.F +
      ∑ j ∈ Finset.range q,
        ((lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o => prependIdsSlot (idsPairOf (idOf o)) (E j o))) + post j) := by
  have hℓ_rust : ℓ + 16 < rustLenBound := by unfold rustLenBound; omega
  refine boolDist_two_chains_le Hs Hw q _ _ _ (fun j hj => ?_) ?_ (fun j hj => ?_)
  · exact salt_session_step C codec ℓ encT oa idOf (Ns j) (D j) (hoffD j) (Hs j) (Hs (j + 1))
      (pre j) (hDL j hj) (hDR j hj)
  · rw [hAL, hAR]
    exact mac_mix_keyed C codec ℓ encT hfit hℓ oa idOf sk A hqdA hshortA hdecA
  · exact wire_session_step_mw C codec ℓ encT oa idOf hrt hℓ_rust hinj hdum (hNw j) (E j) (hoffE j)
      (hclsE j) (hshortE j) (Hw j) (Hw (j + 1)) (post j) (hEL j hj) (hER j hj)

/-- Multi-wire analogue of `SessionWireQueries.sessionHybrid_fs_real_to_ideal_mix_le_of_adv`. -/
theorem sessionHybrid_fs_real_to_ideal_mix_le_of_adv_mw {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip N : ℕ) (la : Bool)
    (Adv : α → MultiSessFsAdv Pt ℓ)
    (hrt : SignalRoundTripShort codec) (hfit : SignalEncodeFits32 codec)
    (hℓ : ℓ + 16 < 2 ^ 31 + 16) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (hN : N ≤ 2 ^ 32) (q : ℕ)
    (hoffAdv : ∀ o, (Adv o).IsQueryBoundP (fun t => sessOffRange q t = true) 0)
    {qd : ℕ}
    (hqdAdv : ∀ o, (Adv o).IsQueryBoundP (fun t => onAnySess fsInjQ t = true) qd)
    (hshortAdv : ∀ o, (Adv o).IsQueryBoundP (fun t => onAnySess (fsEncBadAD shortOk) t = true) 0)
    (hdecAdv : ∀ o, GuardedMultiInjectShort (Adv o))
    (hclsAdv : ∀ j o, ∃ k₀, (Adv o).IsQueryBoundP
      (fun t => onSess (fsOutsideClass
        (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1) k₀) j t = true) 0) :
    𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
        (lazyInit fsInit (fsImpl (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
          (lChainPRG C.F) maxSkip (hp 0 0 la)))) (Adv o)).run (fun _ => none)].boolDist
      𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
        (lazyInit fsInit (fsImpl (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
          (lChainPRG C.F) maxSkip (hp N N la)))) (Adv o)).run (fun _ => none)] ≤
      (∑ j ∈ Finset.range q,
        (lSaltPre C codec ℓ encT oa idOf maxSkip N la Adv j +
          ∑ k ∈ Finset.range N, 2 * (lSaltPRF32 C.F).prfAdvantage
            (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
              (slotSaltRed C codec ℓ encT (idOf o) N k
                (lSaltD C codec ℓ encT idOf maxSkip N la Adv j o))))) +
      (qd : ℝ≥0∞) * macForgeryProb C.F +
      ∑ j ∈ Finset.range q,
        (lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (idsPairOf (idOf o))
                (lWireE C codec ℓ encT idOf maxSkip N la Adv (hp N N la) j o))) := by
  let Hs := fsHyb (lIdeal C codec ℓ encT) (lChainPRG C.F) maxSkip oa
    (fun o => lAeadR C codec ℓ encT (idOf o)) N la
    (fun o => slotSaltImpl C codec ℓ encT (idOf o) false)
    (fun _ => pure fun _ => ({} : SaltSlotSt Pt)) Adv
  let Hw := fsWireHyb (lIdeal C codec ℓ encT) (lChainPRG C.F) maxSkip oa
    (fun o => lAeadR C codec ℓ encT (idOf o)) N la
    (fun o => slotSaltImplNF C codec ℓ encT (idOf o) false)
    (fun _ => pure fun _ => ({} : SaltSlotSt Pt)) Adv (hp N N la)
  rw [← fsHyb_zero (lIdeal C codec ℓ encT) (lChainPRG C.F) maxSkip oa
      (fun o => lAeadR C codec ℓ encT (idOf o)) N la
      (fun o => slotSaltImpl C codec ℓ encT (idOf o) false)
      (fun _ => pure fun _ => ({} : SaltSlotSt Pt)) Adv,
    ← fsWireHyb_of_offRange (lIdeal C codec ℓ encT) (lChainPRG C.F) maxSkip oa
      (fun o => lAeadR C codec ℓ encT (idOf o)) N la
      (fun o => slotSaltImplNF C codec ℓ encT (idOf o) false)
      (fun _ => pure fun _ => ({} : SaltSlotSt Pt)) Adv (hp N N la) q hoffAdv]
  have h := sessionHybrid_mix_le_mw C codec ℓ encT oa idOf hrt hfit hℓ hinj hdum q Hs Hw
    (fun _ => N) (lSaltD C codec ℓ encT idOf maxSkip N la Adv)
    (fun j o => CryptoVerification.E2E.Signed.SessionFSMix.multiSlotOtccaReductionOut_offRange
      _ _ _ _ N la advBit _)
    (lSaltPre C codec ℓ encT oa idOf maxSkip N la Adv)
    (fun j _ => fsHyb_step_le _ _ _ oa _ N la _ _ Adv j)
    (fun j _ => (fsHyb_succ_eq _ _ _ oa _ N la _ _ Adv j).trans (by simp only [pure_bind]))
    (fun _ => lSessionSlotKey) (lMacAdv C codec ℓ encT idOf maxSkip N la Adv)
    (fun o => lMacAdv_dec C codec ℓ encT idOf maxSkip N la Adv hqdAdv o)
    (fun o => lMacAdv_encADsOk C codec ℓ encT idOf maxSkip N la Adv o (hshortAdv o))
    (fun o => lMacAdv_guardedOTDecShort C codec ℓ encT idOf maxSkip N la Adv hfit hℓ o
      (hshortAdv o) (hdecAdv o))
    ((fsHyb_of_offRange _ _ _ oa _ N la _ _ Adv q hoffAdv).trans
      (congrArg evalDist (lAllSlot_slotSaltImpl_mix_eq C codec ℓ encT oa idOf maxSkip N la Adv false)))
    ((fsWireHyb_zero _ _ _ oa _ N la _ _ Adv (hp N N la)).trans
      (congrArg evalDist (lAllSlot_slotSaltImplNF_mix_eq C codec ℓ encT oa idOf maxSkip N la Adv false)))
    (fun _ => N) (fun _ => hN)
    (lWireE C codec ℓ encT idOf maxSkip N la Adv (hp N N la))
    (fun j o => CryptoVerification.E2E.Signed.SessionFSMix.multiSlotOtccaReductionOut_offRange
      _ _ _ _ N la advBit _)
    (fun j o => lWireE_allQueriesInOneADClass C codec ℓ encT idOf maxSkip N la Adv (hp N N la)
      j o (hclsAdv j o))
    (fun j o => lWireE_encADsOk_of_any C codec ℓ encT idOf maxSkip N la Adv (hp N N la)
      j o (hshortAdv o))
    (fun _ => 0)
    (fun j _ => (fsWireHyb_slot_eq _ _ _ oa _ N la _ _ Adv (hp N N la) j).trans
      (by simp only [pure_bind]))
    (fun j _ => fsWireHyb_step_le_zero _ _ _ oa _ N la _ _ Adv j)
  simpa only [add_zero] using h

/-- Direct-output salt-PRF term at hybrid hop `m` (without the per-slot wire term). -/
@[expose] noncomputable def fsAuthSaltMix {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip qR : ℕ)
    (Afalse : α → FsAdv Pt ℓ) (m : ℕ) : ℝ≥0∞ :=
  2 * (lSaltPRF32 C.F).prfAdvantage
    (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
      (slotSaltRed C codec ℓ encT (idOf o)
        (if isLookaheadHop m then qR + (maxSkip + 1) else qR) (m / 2)
        (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
          (lChainPRG C.F) maxSkip (if isLookaheadHop m then qR + (maxSkip + 1) else qR)
          (isLookaheadHop m) advBit (pubToAD codec (Afalse o)))))

/-- Multi-wire direct-output per-session authentication bound (NO outer factor of `2`!). -/
@[expose] noncomputable def fsAuthCompBoundMixMW {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip qR : ℕ)
    (A : Bool → Bool → α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  (∑ s ∈ Finset.range (slotCount maxSkip qR),
      let m := slotToHybridHopIndex qR s
      let la := isLookaheadHop m
      (fsAuthPrgMix C codec ℓ encT oa idOf maxSkip (A false la) m +
        fsAuthSaltMix C codec ℓ encT oa idOf maxSkip qR (A false la) m)) +
    ((lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (idsPairOf (idOf o))
              (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
                (lChainPRG C.F) maxSkip qR false advBit (pubToAD codec (A true false o))))) +
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (idsPairOf (idOf o))
              (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
                (lChainPRG C.F) maxSkip (qR + (maxSkip + 1)) true advBit
                (pubToAD codec (A true true o))))))

private theorem mode_session_salt_sum_eq {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip qR : ℕ)
    (Adv : Bool → α → MultiSessFsAdv Pt ℓ)
    (A : Bool → Bool → ℕ → α → FsAdv Pt ℓ)
    {M : ℕ} (hcompat : RouterAdvCompat C codec ℓ encT oa idOf maxSkip qR M Adv A)
    (la : Bool) {j : ℕ} (hj : j < M) :
    let N := authHopCutoff maxSkip qR la
    lSaltPre C codec ℓ encT oa idOf maxSkip N la (Adv la) j +
      ∑ k ∈ Finset.range N, 2 * (lSaltPRF32 C.F).prfAdvantage
        (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
          (slotSaltRed C codec ℓ encT (idOf o) N k
            (lSaltD C codec ℓ encT idOf maxSkip N la (Adv la) j o))) =
      ∑ k ∈ Finset.range N,
        (fsAuthPrgMix C codec ℓ encT oa idOf maxSkip
          (fun o => A false (isLookaheadHop (2 * k + la.toNat)) j o) (2 * k + la.toNat) +
          fsAuthSaltMix C codec ℓ encT oa idOf maxSkip qR
            (fun o => A false (isLookaheadHop (2 * k + la.toNat)) j o) (2 * k + la.toNat)) := by
  dsimp only [lSaltPre]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdiv : (2 * k + la.toNat) / 2 = k := by
    cases la <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hla : isLookaheadHop (2 * k + la.toNat) = la := by
    cases la <;> simp [isLookaheadHop, Nat.add_mod]
  have hcut_eq : (if la then qR + (maxSkip + 1) else qR) = authHopCutoff maxSkip qR la := rfl
  unfold fsAuthPrgMix fsAuthSaltMix
  rw [hla, hdiv]
  dsimp only
  rw [hcut_eq]
  refine congrArg₂ (· + ·) ?_ (congrArg (2 * ·) ?_)
  · refine prgAdvantage_congr (lChainPRG C.F k) fun mt => ?_
    exact evalDistEq_bind_right_of_mem_support oa fun o ho =>
      cumulativeChainPrgReductionOut_evalDistEq
        (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
        (lChainPRG C.F) maxSkip (2 * k + la.toNat) advBit
        (hcompat.saltCompat la j hj o ho).symm mt
  · exact prfAdvantage_congr (lSaltPRF32 C.F)
      (coinSimEquiv_prefixAdvAvg_of_support oa _ _ fun o ho =>
        lSaltRed_coinSimEquiv C codec ℓ encT (idOf o)
          (slotSaltRed_coinSimEquiv C codec ℓ encT (idOf o) (authHopCutoff maxSkip qR la) k
            (multiSlotOtccaReductionOut_coinSimEquiv
              (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
              (lChainPRG C.F) maxSkip (authHopCutoff maxSkip qR la) la advBit
              (hcompat.saltCompat la j hj o ho).symm)))

private theorem mode_session_wire_eq {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip qR : ℕ)
    (Adv : Bool → α → MultiSessFsAdv Pt ℓ)
    (A : Bool → Bool → ℕ → α → FsAdv Pt ℓ)
    {M : ℕ} (hcompat : RouterAdvCompat C codec ℓ encT oa idOf maxSkip qR M Adv A)
    (la : Bool) {j : ℕ} (hj : j < M) :
    let N := authHopCutoff maxSkip qR la
    (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (idsPairOf (idOf o))
              (lWireE C codec ℓ encT idOf maxSkip N la (Adv la) (hp N N la) j o))) =
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (idsPairOf (idOf o))
              (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
                (lChainPRG C.F) maxSkip N la advBit (pubToAD codec (A true la j o))))) :=
  multiWireOtccaAdvantage_congr (lWire C codec ℓ)
    (lMultiWireRedOfIds_coinSimEquiv C codec ℓ encT
      (coinSimEquiv_prefixAdvAvg_of_support oa _ _ fun o ho =>
        prependIdsSlot_coinSimEquiv (idsPairOf (idOf o))
          (multiSlotOtccaReductionOut_coinSimEquiv
            (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
            (lChainPRG C.F) maxSkip (authHopCutoff maxSkip qR la) la advBit
            (hcompat.wireCompat la j hj o ho).symm)))

/-- **Two-mode multi-session FS-AEAD hybrid bound into `fsAuthCompBoundMixMW` (NO wasted `2 *`):**
`Pr[false] + Pr[true] ≤ (∑ j < M, fsAuthCompBoundMixMW … (A · · j ·)) + 2 * (qd * macForgeryProb)`. -/
theorem sessionHybrid_two_modes_le_sum_fsAuthCompBoundMixMW
    {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip qR M qd : ℕ)
    (Adv : Bool → α → MultiSessFsAdv Pt ℓ)
    (A : Bool → Bool → ℕ → α → FsAdv Pt ℓ)
    (hrt : SignalRoundTripShort codec) (hfit : SignalEncodeFits32 codec)
    (hℓ : ℓ + 16 < 2 ^ 31 + 16) (hinj : Function.Injective encT)
    (hdum : ∀ T, encT T ≠ dummyKey)
    (hcut : qR + (maxSkip + 1) ≤ 2 ^ 32)
    (hbds : TwoModeMultiSessBounds maxSkip qR M qd Adv)
    (hcompat : RouterAdvCompat C codec ℓ encT oa idOf maxSkip qR M Adv A)
    (hendFalse : 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
      (lazyInit fsInit (fsImpl (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
        (lChainPRG C.F) maxSkip (hp qR qR false)))) (Adv false o)).run (fun _ => none)] {true} = 0)
    (hendTrue : 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
      (lazyInit fsInit (fsImpl (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
        (lChainPRG C.F) maxSkip (hp (qR + (maxSkip + 1)) (qR + (maxSkip + 1)) true))))
      (Adv true o)).run (fun _ => none)] {true} = 0) :
    𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
          (lazyInit fsInit (fsImpl (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
            (lChainPRG C.F) maxSkip (hp 0 0 false)))) (Adv false o)).run (fun _ => none)] {true} +
        𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
          (lazyInit fsInit (fsImpl (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
            (lChainPRG C.F) maxSkip (hp 0 0 true)))) (Adv true o)).run (fun _ => none)] {true} ≤
      (∑ j ∈ Finset.range M,
        fsAuthCompBoundMixMW C codec ℓ encT oa idOf maxSkip qR (fun stage la o => A stage la j o)) +
      2 * ((qd : ℝ≥0∞) * macForgeryProb C.F) := by
  have hqR32 : qR ≤ 2 ^ 32 := by omega
  have hFalse := sessionHybrid_fs_real_to_ideal_mix_le_of_adv_mw C codec ℓ encT oa idOf maxSkip
    qR false (Adv false) hrt hfit hℓ hinj hdum hqR32 M (hbds.offRange false)
    (hbds.decBound false) (hbds.shortAD false) (hbds.guardedShort false)
    (hbds.oneADClass false)
  have hTrue := sessionHybrid_fs_real_to_ideal_mix_le_of_adv_mw C codec ℓ encT oa idOf maxSkip
    (qR + (maxSkip + 1)) true (Adv true) hrt hfit hℓ hinj hdum hcut M (hbds.offRange true)
    (hbds.decBound true) (hbds.shortAD true) (hbds.guardedShort true)
    (hbds.oneADClass true)
  rw [Measure.boolDist, hendFalse, ENNReal.absDiff_zero_right] at hFalse
  rw [Measure.boolDist, hendTrue, ENNReal.absDiff_zero_right] at hTrue
  have hSaltF :
      (∑ j ∈ Finset.range M,
        (lSaltPre C codec ℓ encT oa idOf maxSkip qR false (Adv false) j +
          ∑ k ∈ Finset.range qR, 2 * (lSaltPRF32 C.F).prfAdvantage
            (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
              (slotSaltRed C codec ℓ encT (idOf o) qR k
                (lSaltD C codec ℓ encT idOf maxSkip qR false (Adv false) j o))))) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range qR,
        (fsAuthPrgMix C codec ℓ encT oa idOf maxSkip
          (fun o => A false (isLookaheadHop (2 * k)) j o) (2 * k) +
          fsAuthSaltMix C codec ℓ encT oa idOf maxSkip qR
            (fun o => A false (isLookaheadHop (2 * k)) j o) (2 * k)) :=
    Finset.sum_congr rfl fun j hj => by
      simpa [authHopCutoff] using mode_session_salt_sum_eq C codec ℓ encT oa idOf maxSkip qR Adv A
        hcompat false (Finset.mem_range.mp hj)
  have hSaltT :
      (∑ j ∈ Finset.range M,
        (lSaltPre C codec ℓ encT oa idOf maxSkip (qR + (maxSkip + 1)) true (Adv true) j +
          ∑ k ∈ Finset.range (qR + (maxSkip + 1)), 2 * (lSaltPRF32 C.F).prfAdvantage
            (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
              (slotSaltRed C codec ℓ encT (idOf o) (qR + (maxSkip + 1)) k
                (lSaltD C codec ℓ encT idOf maxSkip (qR + (maxSkip + 1)) true (Adv true) j o))))) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (qR + (maxSkip + 1)),
        (fsAuthPrgMix C codec ℓ encT oa idOf maxSkip
          (fun o => A false (isLookaheadHop (2 * k + 1)) j o) (2 * k + 1) +
          fsAuthSaltMix C codec ℓ encT oa idOf maxSkip qR
            (fun o => A false (isLookaheadHop (2 * k + 1)) j o) (2 * k + 1)) :=
    Finset.sum_congr rfl fun j hj => by
      simpa [authHopCutoff] using mode_session_salt_sum_eq C codec ℓ encT oa idOf maxSkip qR Adv A
        hcompat true (Finset.mem_range.mp hj)
  have hWireF :
      (∑ j ∈ Finset.range M,
        (lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (idsPairOf (idOf o))
                (lWireE C codec ℓ encT idOf maxSkip qR false (Adv false) (hp qR qR false) j o)))) =
      ∑ j ∈ Finset.range M,
        (lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (idsPairOf (idOf o))
                (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
                  (lChainPRG C.F) maxSkip qR false advBit (pubToAD codec (A true false j o))))) :=
    Finset.sum_congr rfl fun j hj => by
      simpa [authHopCutoff] using mode_session_wire_eq C codec ℓ encT oa idOf maxSkip qR Adv A
        hcompat false (Finset.mem_range.mp hj)
  have hWireT :
      (∑ j ∈ Finset.range M,
        (lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (idsPairOf (idOf o))
                (lWireE C codec ℓ encT idOf maxSkip (qR + (maxSkip + 1)) true (Adv true)
                  (hp (qR + (maxSkip + 1)) (qR + (maxSkip + 1)) true) j o)))) =
      ∑ j ∈ Finset.range M,
        (lWire C codec ℓ).multiWireOtccaAdvantage
          (lMultiWireRedOfIds C codec ℓ encT
            (prefixAdvAvg oa fun o =>
              prependIdsSlot (idsPairOf (idOf o))
                (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
                  (lChainPRG C.F) maxSkip (qR + (maxSkip + 1)) true advBit
                  (pubToAD codec (A true true j o))))) :=
    Finset.sum_congr rfl fun j hj => by
      simpa [authHopCutoff] using mode_session_wire_eq C codec ℓ encT oa idOf maxSkip qR Adv A
        hcompat true (Finset.mem_range.mp hj)
  rw [hSaltF, hWireF] at hFalse
  rw [hSaltT, hWireT] at hTrue
  have hCombineSalt :
      (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range qR,
        (fsAuthPrgMix C codec ℓ encT oa idOf maxSkip
          (fun o => A false (isLookaheadHop (2 * k)) j o) (2 * k) +
          fsAuthSaltMix C codec ℓ encT oa idOf maxSkip qR
            (fun o => A false (isLookaheadHop (2 * k)) j o) (2 * k))) +
      (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (qR + (maxSkip + 1)),
        (fsAuthPrgMix C codec ℓ encT oa idOf maxSkip
          (fun o => A false (isLookaheadHop (2 * k + 1)) j o) (2 * k + 1) +
          fsAuthSaltMix C codec ℓ encT oa idOf maxSkip qR
            (fun o => A false (isLookaheadHop (2 * k + 1)) j o) (2 * k + 1))) =
      ∑ j ∈ Finset.range M, ∑ s ∈ Finset.range (slotCount maxSkip qR),
        (fsAuthPrgMix C codec ℓ encT oa idOf maxSkip
          (fun o => A false (isLookaheadHop (slotToHybridHopIndex qR s)) j o)
          (slotToHybridHopIndex qR s) +
          fsAuthSaltMix C codec ℓ encT oa idOf maxSkip qR
            (fun o => A false (isLookaheadHop (slotToHybridHopIndex qR s)) j o)
            (slotToHybridHopIndex qR s)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (sum_range_hopIdx
      (fun m => fsAuthPrgMix C codec ℓ encT oa idOf maxSkip
          (fun o => A false (isLookaheadHop m) j o) m +
        fsAuthSaltMix C codec ℓ encT oa idOf maxSkip qR
          (fun o => A false (isLookaheadHop m) j o) m) maxSkip qR).symm
  refine (add_le_add hFalse hTrue).trans (le_of_eq ?_)
  unfold fsAuthCompBoundMixMW
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hCombineSalt]
  ring

/-- Costed multi-wire direct-output per-session authentication bound (NO outer factor of `2`!). -/
@[expose] noncomputable def fsAeadAuthMixtureCompBoundMW {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) {encT : Pt → PublicKey}
    (oa : ProbComp α) {idOf : α → Party → IdentityKey} (qR : ℕ)
    (R : ∀ o, FsCostedReds C codec ℓ encT (idOf o))
    (A : Bool → Bool → α → FsAdv Pt ℓ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (fsSlotCount qR),
    let m := slotToHybridHopIndex qR j
    let la := isLookaheadHop m
    ((lChainPRG C.F (m / 2)).prgAdvantage
        (prefixPrgAvg oa fun o =>
          fun mt =>
            evalTwoStage1 ((R o).prgRedAuth m) qR false
              (fun _ => pubToADCosted (R o) (A false la o)) mt) +
      2 * (lSaltPRF32 C.F).prfAdvantage
        (prefixPrfAvg oa fun o =>
          (R o).lSaltRed.eval
            (fun _ => ((R o).slotSaltRed m).eval
              (fun _ => multiSlotAdvAuthCosted qR (R o) la (A false la o)) ()) ()))) +
    ((lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (idsPairOf (idOf o)) (multiSlotAdvAuthCosted qR (R o) false (A true false o)))) +
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (idsPairOf (idOf o)) (multiSlotAdvAuthCosted qR (R o) true (A true true o)))))

theorem fsAeadAuthMixtureCompBoundMW_inst_eq {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (oa : ProbComp α)
    (idOf : α → Party → IdentityKey) (qR : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hinj : Function.Injective encT) (A : Bool → Bool → α → FsAdv Pt ℓ)
    (hA : ∀ stage la o, MakesAtMostQueries (A stage la o) qR)
    (hshort : ∀ stage la o,
      EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (A stage la o)) :
    fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR
        (fun o => fsCostedRedsInst C protoSignalCodec ℓ encT (idOf o) qR) A =
      fsAuthCompBoundMixMW C protoSignalCodec ℓ encT oa idOf 25000 qR A := by
  unfold fsAeadAuthMixtureCompBoundMW fsAuthCompBoundMixMW
  have hslot : fsSlotCount qR = slotCount 25000 qR := rfl
  rw [← hslot]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_) (congrArg₂ (· + ·) ?_ ?_)
  · have hj := hopIdx_le qR k (Finset.mem_range.mp hk)
    dsimp only
    rw [fsAuthPrgMixWith_inst_eq C protoSignalCodec ℓ encT oa idOf qR _ hℓ hj hinj _
      (hA false _) (hshort false _)]
    refine congrArg (_ + ·) (congrArg (2 * ·) ?_)
    unfold CryptoVerification.E2E.prefixPrfAvg CryptoVerification.E2E.Signed.prfAvg
    refine prfAdvantage_congr (lSaltPRF32 C.F) ((CoinSimEquiv.refl _).bind fun o => ?_)
    refine (saltRedAuthComposed_inst_coinSimEquiv C protoSignalCodec ℓ encT (idOf o) qR _
      hℓ hj hinj (A false _ o) (hA false _ o)).trans (CoinSimEquiv.of_eq ?_)
    let m := slotToHybridHopIndex qR k
    let la := isLookaheadHop m
    have hM_ok := multiSlotAdvAuth_otEncADsOk_mw C ℓ encT (idOf o) qR la
      (A false la o) (hshort false la o)
    rw [multiSlotAdvAuth_clamped_eq C ℓ encT (idOf o) qR la (A false la o) (hshort false la o),
      slotSaltRed_clamped_eq C ℓ encT (idOf o) _ (m / 2) _ hM_ok,
      lSaltRed_clamped_eq C ℓ encT (idOf o) _
        (slotSaltRed_otEncADsOk_mw C ℓ encT (idOf o) _ (m / 2) _ hM_ok)]
    rfl
  · refine multiWireOtccaAdvantage_congr (lWire C protoSignalCodec ℓ)
      (lMultiWireRedOfIds_coinSimEquiv C protoSignalCodec ℓ encT
        (coinSimEquiv_prefixAdvAvg_of_support oa _ _ fun o _ =>
          prependIdsSlot_coinSimEquiv (idsPairOf (idOf o))
            ((multiSlotAdvAuthCosted_inst_coinSimEquiv C protoSignalCodec ℓ encT (idOf o) qR false
              hℓ hinj (A true false o) (hA true false o)).trans
              (CoinSimEquiv.of_eq (multiSlotAdvAuth_clamped_eq C ℓ encT (idOf o) qR false
                (A true false o) (hshort true false o))))))
  · refine multiWireOtccaAdvantage_congr (lWire C protoSignalCodec ℓ)
      (lMultiWireRedOfIds_coinSimEquiv C protoSignalCodec ℓ encT
        (coinSimEquiv_prefixAdvAvg_of_support oa _ _ fun o _ =>
          prependIdsSlot_coinSimEquiv (idsPairOf (idOf o))
            ((multiSlotAdvAuthCosted_inst_coinSimEquiv C protoSignalCodec ℓ encT (idOf o) qR true
              hℓ hinj (A true true o) (hA true true o)).trans
              (CoinSimEquiv.of_eq (multiSlotAdvAuth_clamped_eq C ℓ encT (idOf o) qR true
                (A true true o) (hshort true true o))))))

/-- **Costed multi-wire two-mode multi-session FS-AEAD hybrid bound (NO wasted `2 *`):**
`Pr[false] + Pr[true] ≤ (∑ j < M, fsAeadAuthMixtureCompBoundMW … (A · · j ·)) +
2 * (qd * macForgeryProb)`. -/
theorem sessionHybrid_two_modes_le_sum_fsAeadAuthMixtureCompBoundMW
    {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (idOf : α → Party → IdentityKey) (qR M qd : ℕ)
    (Adv : Bool → α → MultiSessFsAdv Pt ℓ)
    (A : Bool → Bool → ℕ → α → FsAdv Pt ℓ)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (hcut : qR + (25000 + 1) ≤ 2 ^ 32)
    (hbds : TwoModeMultiSessBounds 25000 qR M qd Adv)
    (hcompat : RouterAdvCompat C protoSignalCodec ℓ encT oa idOf 25000 qR M Adv A)
    (hA : ∀ j < M, ∀ stage la o, MakesAtMostQueries (A stage la j o) qR)
    (hshort : ∀ j < M, ∀ stage la o,
      EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (A stage la j o))
    (hendFalse : 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
      (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT (idOf o))
        (lChainPRG C.F) 25000 (hp qR qR false)))) (Adv false o)).run (fun _ => none)] {true} = 0)
    (hendTrue : 𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
      (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT (idOf o))
        (lChainPRG C.F) 25000 (hp (qR + (25000 + 1)) (qR + (25000 + 1)) true))))
      (Adv true o)).run (fun _ => none)] {true} = 0) :
    𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
          (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
            (lAeadR C protoSignalCodec ℓ encT (idOf o))
            (lChainPRG C.F) 25000 (hp 0 0 false)))) (Adv false o)).run (fun _ => none)] {true} +
        𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (sessLift
          (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
            (lAeadR C protoSignalCodec ℓ encT (idOf o))
            (lChainPRG C.F) 25000 (hp 0 0 true)))) (Adv true o)).run (fun _ => none)] {true} ≤
      (∑ j ∈ Finset.range M,
        fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR
          (fun o => fsCostedRedsInst C protoSignalCodec ℓ encT (idOf o) qR)
          (fun stage la o => A stage la j o)) +
      2 * ((qd : ℝ≥0∞) * macForgeryProb C.F) := by
  refine (sessionHybrid_two_modes_le_sum_fsAuthCompBoundMixMW C protoSignalCodec ℓ encT oa idOf
    25000 qR M qd Adv A signalRoundTripShort_proto signalEncodeFits32_proto (by omega) hinj hdum
    hcut hbds hcompat hendFalse hendTrue).trans
    (le_of_eq (congrArg (· + 2 * ((qd : ℝ≥0∞) * macForgeryProb C.F)) ?_))
  exact Finset.sum_congr rfl fun j hj =>
    (fsAeadAuthMixtureCompBoundMW_inst_eq C ℓ encT oa idOf qR hℓ hinj
      (fun stage la o => A stage la j o)
      (hA j (Finset.mem_range.mp hj))
      (hshort j (Finset.mem_range.mp hj))).symm

/-! ## 4. Zero-Query Vanishing for Inactive Slots (`fsAeadAuthMixtureCompBoundMW`) -/

private theorem fst_simulateQ_multiWireImpl_eq_of_no_inr {K AD H M M' C T : Type}
    [SampleableType K] [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T)
    (A : WireAEAD.MultiWireAdversary AD H M M' T)
    (h0 : A.IsQueryBoundP (fun q => q.isRight = true) 0) :
    ∀ s₁ s₂,
      Prod.fst <$> (simulateQ (multiWireImpl ae) A).run s₁ =
        Prod.fst <$> (simulateQ (multiWireImpl ae) A).run s₂ := by
  induction A using OracleComp.inductionOn with
  | pure a => intro s₁ s₂; simp
  | query_bind t k ih =>
    intro s₁ s₂
    rw [isQueryBoundP_query_bind_iff] at h0
    rcases t with n | q
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at h0
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, multiWireImpl,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, bind_assoc, pure_bind, map_bind]
      exact bind_congr fun u => ih u (h0.2 u) s₁ s₂
    · simp at h0

theorem multiWireOtccaAdvantage_no_inr_eq_zero {K AD H M M' C T : Type}
    [SampleableType K] [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T)
    (A : WireAEAD.MultiWireAdversary AD H M M' T)
    (h0 : A.IsQueryBoundP (fun q => q.isRight = true) 0) :
    ae.multiWireOtccaAdvantage A = 0 := by
  rw [multiWireOtccaAdvantage_eq_boolDist]
  have heq : ae.multiWireBranch true A = ae.multiWireBranch false A := by
    unfold WireAEAD.multiWireBranch
    simp only [StateT.run'_eq]
    exact fst_simulateQ_multiWireImpl_eq_of_no_inr ae A h0 { b := true } { b := false }
  rw [heq]
  exact Measure.boolDist_self _

private theorem isQueryBoundP_no_inr_simulateQ_run_mw {ι₁ ι₂ σ α : Type}
    {H₁ : OracleSpec.{0, 0} ι₁} {H₂ : OracleSpec.{0, 0} ι₂}
    (impl : QueryImpl (unifSpec + H₁) (StateT σ (OracleComp (unifSpec + H₂))))
    (hcoin : ∀ n s, (impl (.inl n)).run s =
      (fun u => (u, s)) <$> query (spec := unifSpec + H₂) (.inl n))
    {oa : OracleComp (unifSpec + H₁) α}
    (h0 : oa.IsQueryBoundP (fun q => q.isRight = true) 0) :
    ∀ s, ((simulateQ impl oa).run s).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s; simp [isQueryBoundP_pure]
  | query_bind t k ih =>
    intro s
    rw [isQueryBoundP_query_bind_iff] at h0
    rcases t with n | q
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at h0
      rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, hcoin n s,
        map_eq_bind_pure_comp, bind_assoc]
      change ((liftM (OracleSpec.query (spec := unifSpec + H₂) (.inl n))) >>=
        fun u => (simulateQ impl (k u)).run s).IsQueryBoundP (fun q => q.isRight = true) 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun u => ih u (h0.2 u) s⟩
    · simp at h0

private theorem isQueryBoundP_no_inr_liftM_mw {ι α : Type} {H : OracleSpec.{0, 0} ι}
    (p : ProbComp α) :
    (liftM p : OracleComp (unifSpec + H) α).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [isQueryBoundP_pure]
  | query_bind n k ih =>
    change ((liftM (OracleSpec.query (spec := unifSpec + H) (.inl n))) >>=
      fun u => (liftM (k u) : OracleComp (unifSpec + H) α)).IsQueryBoundP
      (fun q => q.isRight = true) 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => ih u⟩

private theorem prependIdsSlot_no_inr {Pt : Type} {ℓ : ℕ} (ids : IdentityKey × IdentityKey)
    {B : AEADScheme.OTCCAAdversary (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ)
      LibsignalCiphertextWithSalt32}
    (h0 : B.IsQueryBoundP (fun q => q.isRight = true) 0) :
    (prependIdsSlot ids B).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  unfold prependIdsSlot
  induction B using OracleComp.inductionOn with
  | pure a => simp [isQueryBoundP_pure]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    rcases t with n | q
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at h0
      rw [simulateQ_bind, simulateQ_spec_query]
      change IsQueryBoundP
        (bind (m := OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ))
          (liftM (OracleSpec.query (spec := unifSpec + MultiSlotIdsSpec Pt ℓ) (.inl n)))
          (fun u => simulateQ _ (k u))) (fun q => q.isRight = true) 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun u => ih u (h0.2 u)⟩
    · simp at h0

private theorem multiSlotOtccaReductionOut_no_inr_mw {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (maxSkip N : ℕ) (la : Bool)
    (A : FsAdv Pt ℓ) (h0 : MakesAtMostQueries A 0) :
    (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)
      (lChainPRG C.F) maxSkip N la advBit (pubToAD codec A)).IsQueryBoundP
      (fun q => q.isRight = true) 0 := by
  have hPub0 : (pubToAD codec A).IsQueryBoundP (fun q => q.isRight = true) 0 := by
    unfold pubToAD CryptoGames.FSAEAD.pubRed
    rw [StateT.run'_eq]
    refine (isQueryBoundP_map_iff _ _ _).mpr
      (isQueryBoundP_no_inr_simulateQ_run_mw _ ?_
        (h0.of_imp fun x hx => by rcases x with _ | _ <;> exact hx) false)
    intro n s; simp [CryptoGames.FSAEAD.pubRedImpl, StateT.run_lift, map_eq_bind_pure_comp]
  unfold multiSlotOtccaReductionOut Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out.multiRunOut
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind (isQueryBoundP_no_inr_liftM_mw ($ᵗ Bool)) fun b _ => ?_
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind (isQueryBoundP_no_inr_simulateQ_run_mw _ ?_ hPub0
    (CryptoGames.FSAEAD.Thm5.hInit b .unknown)) fun _ _ => by simp [isQueryBoundP_pure]
  intro n s
  simp [CryptoGames.FSAEAD.Thm5.multiImplWith, QueryImpl.liftTarget, map_eq_bind_pure_comp]
  rfl

/-- `fsAeadAuthMixtureCompBoundMW` on `fsCostedRedsInst` vanishes whenever `A stage la o` makes
`0` `FSAEAD` queries (discharges inactive slots in 4-branch Fig. 8 authentication buckets). -/
theorem fsAeadAuthMixtureCompBoundMW_inst_eq_zero_of_zero_queries
    {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (oa : ProbComp α)
    (idOf : α → Party → IdentityKey) (qR : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (A : Bool → Bool → α → FsAdv Pt ℓ)
    (h0 : ∀ stage la o, MakesAtMostQueries (A stage la o) 0) :
    fsAeadAuthMixtureCompBoundMW C protoSignalCodec ℓ oa qR
      (fun o => fsCostedRedsInst C protoSignalCodec ℓ encT (idOf o) qR) A = 0 := by
  have hAqR : ∀ stage la o, MakesAtMostQueries (A stage la o) qR :=
    fun stage la o => (h0 stage la o).mono (Nat.zero_le qR)
  have hshort : ∀ stage la o,
      EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) (A stage la o) := by
    intro stage la o
    unfold EncMsgsOk
    refine (h0 stage la o).of_imp fun t ht => ?_
    cases t with
    | inl _ => simp [CryptoGames.FSAEAD.encBadMsg] at ht
    | inr _ => rfl
  rw [fsAeadAuthMixtureCompBoundMW_inst_eq C ℓ encT oa idOf qR hℓ hinj A hAqR hshort]
  unfold fsAuthCompBoundMixMW
  have hSum0 : ∑ s ∈ Finset.range (slotCount 25000 qR),
      (let m := slotToHybridHopIndex qR s
       let la := isLookaheadHop m
       fsAuthPrgMix C protoSignalCodec ℓ encT oa idOf 25000 (A false la) m +
         fsAuthSaltMix C protoSignalCodec ℓ encT oa idOf 25000 qR (A false la) m) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    dsimp only
    let m := slotToHybridHopIndex qR s
    let la := isLookaheadHop m
    have hP0 := fsAuthPrgMix_eq_zero_of_zero_queries C protoSignalCodec ℓ encT oa idOf 25000 m
      (A false la) (h0 false la)
    have hSW0 := fsAuthSWMix_eq_zero_of_zero_queries C protoSignalCodec ℓ encT oa idOf 25000 qR m
      (A false la) (A true la) (h0 false la) (h0 true la)
    unfold fsAuthSWMix at hSW0
    have hS0 : fsAuthSaltMix C protoSignalCodec ℓ encT oa idOf 25000 qR (A false la) m = 0 :=
      (add_eq_zero.mp hSW0).1
    exact add_eq_zero.mpr ⟨hP0, hS0⟩
  have hW0 : ∀ la : Bool,
      (lWire C protoSignalCodec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT
          (prefixAdvAvg oa fun o =>
            prependIdsSlot (idsPairOf (idOf o))
              (multiSlotOtccaReductionOut (lIdeal C protoSignalCodec ℓ encT)
                (lAeadR C protoSignalCodec ℓ encT (idOf o)) (lChainPRG C.F) 25000
                (if la then qR + (25000 + 1) else qR) la advBit
                (pubToAD protoSignalCodec (A true la o))))) = 0 := by
    intro la
    refine multiWireOtccaAdvantage_no_inr_eq_zero _ _
      (lMultiWireRedOfIds_isQueryBoundP C protoSignalCodec ℓ encT _ 0 ?_)
    unfold prefixAdvAvg
    rw [← Nat.zero_add 0]
    exact isQueryBoundP_bind (isQueryBoundP_no_inr_liftM_mw oa) fun o _ =>
      prependIdsSlot_no_inr (idsPairOf (idOf o))
        (multiSlotOtccaReductionOut_no_inr_mw C protoSignalCodec ℓ encT (idOf o) 25000 _ la
          (A true la o) (h0 true la o))
  rw [hSum0, zero_add]
  have hWF := hW0 false
  have hWT := hW0 true
  simp only [Bool.false_eq_true, ↓reduceIte] at hWF hWT
  rw [hWF, hWT, add_zero]

end Computational.Proofs.E2E.MultiWireSessionBridge
