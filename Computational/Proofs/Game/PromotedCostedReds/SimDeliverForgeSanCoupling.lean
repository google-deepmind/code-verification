/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp2
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA -- proof-setup: allow-public-import
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECouple3
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECell -- proof-setup: allow-public-import

/-!
# Sanitized-to-Unclamped Coupling for `SimDeliverForge`

Couples `simDeliverForgeClampSanQ` (and `simDeliverForgeProgOfStep.eval`) at `B = 2 ^ 32` to
`Refinement.simDeliverForge` inside `forgeGuessedAdvantageCellPaper` and
`forgeBucketAdvantagePaper`.-/

public section

set_option autoImplicit false

open ReductionDsl (Comp GhostStT atomicSessionOps e2eSessionCodec fig8SmIfaceDF handlerImpl smQT smRT)

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling

open OracleSpec OracleComp
open _root_.ReductionDsl (Comp handlerImpl atomicSessionOps e2eSessionCodec
  GhostStT fig8SmIfaceDF smQT smRT)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet.LibsignalInst (lFig8)
open _root_.CryptoGames.Ratchet.LibsignalSim (SimCStateBounded simDeliverForgeClamp)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes idsOf paramsV1
  forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClamp_eq)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
  (runBaseDFCellTPaper forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (SanSnapExtra sanSnapExtra_init)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (dfFullT dfFullDec simDeliverForgeOracleSan simDeliverForgeOracleSanQ
   simDeliverForgeClampSan simDeliverForgeClampSanQ
   simDeliverForgeProgOfStep simDeliverForgeProgOfStep_eval_san
   simDeliverForgeProgOfStep_eval_sanQ)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
  (sanSnapExtra_step_df)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
  (runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSan_eq)

theorem idsOf_eq_paramsV1_id (C : Crypto) (K : MlKem) (idA idB : IdentityKey) :
    idsOf idA idB =
      fun R => if R == CryptoGames.Party.A then (paramsV1 C K idA idB).idA else (paramsV1 C K idA idB).idB := by
  funext R; cases R <;> rfl

theorem simDeliverForgeProgOfStep_eval_sanQ_snap {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
      [dfFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (dfFullT ℓ Pt)))
    (hstep : ∀ t (s_raw : (dfFullT ℓ Pt).denote),
      SimCStateBounded q (dfFullDec s_raw).1 → (dfFullDec s_raw).2.length ≤ q →
      SanSnapExtra C K (dfFullDec s_raw).1 →
      (Prod.map id (dfFullDec (ℓ := ℓ) (Pt := Pt)) <$>
        ((handlerImpl (C := e2eSessionCodec ℓ Pt) step (.inr t)).run s_raw)) =
      ((simDeliverForgeOracleSanQ (paramsV1 C K idA idB) Dh encPt encT decT lam qep q
        (.inr t)).run (dfFullDec s_raw)))
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    (simDeliverForgeProgOfStep C K Dh encPt encT decT lam step).eval (fun _ => A) () =
      simDeliverForgeClampSanQ (paramsV1 C K idA idB) ℓ Dh encPt encT decT lam qep q A :=
  simDeliverForgeProgOfStep_eval_sanQ C K idA idB Dh encPt encT decT lam qep q hℓ
    (SanSnapExtra C K) (sanSnapExtra_init C K idA idB)
    (sanSnapExtra_step_df C K idA idB Dh encPt encT decT lam qep
      (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q)) step hstep A hq

theorem forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
    {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep T Kc Bsk : ℕ) (tL : Option ℕ) (t : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == CryptoGames.Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper fig (qep + 1)
        CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSan P ℓ Dh encPt encT decT lam qep (2 ^ 32) T Kc Bsk A)) =
      CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper fig (qep + 1)
        CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForge
            P ℓ Dh encPt encT decT idOf lam qep A)) := by
  dsimp only []
  rw [forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper,
    runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
      P Dh encPt encT decT lam qep (2 ^ 32) T Kc Bsk tL t idOf hid A q hq hT hKc hBsk,
    ← forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper]
  exact forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClamp_eq
    P Dh encPt encT decT lam qep tL t idOf hid A q hq hq32

theorem forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSanQ_eq
    {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == CryptoGames.Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper fig (qep + 1)
        CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSanQ P ℓ Dh encPt encT decT lam qep q A)) =
      CryptoGames.SM.Construction.DeliverForge.forgeGuessedAdvantageCellPaper fig (qep + 1)
        CryptoGames.SM.Construction.DeliverForge.sameHdrScheme tL t
        (CryptoGames.SM.Construction.DeliverForge.challSimDF'Paper (2 + 1) (qep + 1)
          (CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForge
            P ℓ Dh encPt encT decT idOf lam qep A)) :=
  forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
    P Dh encPt encT decT lam qep (50000 * q) (25001 * q + 25000) (25000 * q)
    tL t idOf hid A q hq (by omega) le_rfl le_rfl hq32

/-! ## Bucket advantage coupling -/

open _root_.ReductionDsl (isGameQuery)
open _root_.CryptoGames (SMScheme)
open _root_.CryptoGames.Ratchet (RootKey)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8St SimFig8C GhostChain SimState
  initSim pushChain deliverForgeSemHook inReceiveOnlyEpoch mkPub
  simParseRecvC onAcceptPure onAnswerPure scPostSendPure evalCKClamp semDrawSendCoins semSendHook
  semFwdAnswerHook semResyncHook semFwdEvictHook semFwdHook semRecvHook semCorrHookDedup
  semHandleHookDedup simDeliverForgeOracleDedup makesAtMostQueries_iff_isGameQuery stateT_lift_run)
open _root_.CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.SM (GameState Config RecvResult partyEnc noBobSendInEpoch0
  noAliceCorrWhileAliceBelowEpoch10 authLosingConditionsAvoided initState)
open _root_.CryptoGames.SM.Thm1 (Mirror)
open _root_.CryptoGames.SM.Construction.DeliverForge (sameHdrScheme challSimDF'Paper specDF
  AdversaryDF AdversaryCompDF simImplDF'Paper simOraclesDF'Paper simTransmitDF'Paper
  simChallDF'Paper simDeliverDF simInjectDF simCorrDFPaper simDeliverForgeDF simCoinsDF
  transmitQueryDF challQueryDF deliverQueryDF injectQueryDF corrQueryDF deliverForgeQuery
  corrImplPaper deliverForgeBaseImpl oracleImplPaper oracleImplBaseDFPaper fullImplBaseDFPaper
  withWinEpDF bucketAuthCfg fullImplBaseDFPaperBucket forgeGameBucketPaper)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement (sameWireFig8)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (cellShift fullImplBaseDFCellTPaper
  fullImplBaseDFCellTPaper_of_not_B1 fullImplBaseDFShiftedPaper_zero_eq_fullImplBaseDFPaper)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame (KeptInv keptInv_unknown keptInv_ofSt
  keptInv_send keptInv_recv fig8PartyInv_receive lFig8_receive_vS_and_idx GameSanInv
  gameSanInv_init gameSanInv_transmitImpl gameSanInv_deliverImpl gameSanInv_injectImpl)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (simParseRecvC_tryFrom_and_idx
  evalCKClamp_index_le simulateQ_runner_eq_of_inv SanInv SanRunner
  semSendHook_sanInv_gen semRecvHook_sanInv_gen semCorrHookDedup_sanInv_gen)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
  (simDeliverForgeOracleSan_inr_inl_eq simDeliverForgeOracleSan_inr_inr_eq_of_support
   run'_simulateQ_simDeliverForgeOracleDedup_eq_public)

abbrev BucketState (Pt : Type) (ℓ : ℕ) :=
  Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) ×
    (GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) × Option ℕ)

section BucketDefs
variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
  (qep : ℕ) (tL : Option ℕ) (par : Bool)

@[expose] def bucketImplDF : QueryImpl
    (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
    (StateT (BucketState Pt ℓ) ProbComp) := fun q s => do
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
  let ((a, mir'), gsw') ←
    (simulateQ (fullImplBaseDFPaperBucket fig 1 (qep + 1) sameHdrScheme tL par)
      ((simImplDF'Paper (2 + 1) (qep + 1) q).run s.1)).run s.2
  return (a, (mir', gsw'))

theorem bucketImplDF_run
    (q : (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Domain)
    (mir : Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt))
    (gsw : GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) × Option ℕ) :
    (bucketImplDF P Dh encPt encT lam qep tL par q).run (mir, gsw) =
      (do
        let fig := lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
        let ((a, mir'), gsw') ←
          (simulateQ (fullImplBaseDFPaperBucket fig 1 (qep + 1) sameHdrScheme tL par)
            ((simImplDF'Paper (2 + 1) (qep + 1) q).run mir)).run gsw
        return (a, (mir', gsw'))) := rfl

@[expose] def runBucketDF {α : Type}
    (oa : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)
    (ms₀ : BucketState Pt ℓ) : ProbComp (α × BucketState Pt ℓ) :=
  (simulateQ (bucketImplDF P Dh encPt encT lam qep tL par) oa).run ms₀

theorem runBucketDF_bind {α β : Type}
    (x : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)
    (f : α → AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) β)
    (s₀ : BucketState Pt ℓ) :
    runBucketDF P Dh encPt encT lam qep tL par (x >>= f) s₀ =
      (runBucketDF P Dh encPt encT lam qep tL par x s₀ >>= fun ⟨a, s'⟩ =>
        runBucketDF P Dh encPt encT lam qep tL par (f a) s') := by
  dsimp only [runBucketDF]; rw [simulateQ_bind, StateT.run_bind]

theorem bucketImplDF_inl (n : unifSpec.Domain) (s : BucketState Pt ℓ) :
    bucketImplDF P Dh encPt encT lam qep tL par (.inl n) s =
      (query (spec := unifSpec) n >>= fun r => pure (r, s)) := by
  rcases s with ⟨mir, gs, w⟩
  unfold bucketImplDF simImplDF'Paper simCoinsDF fullImplBaseDFPaperBucket withWinEpDF fullImplBaseDFPaper
  cases gs.win <;> simp

theorem bucketImplDF_liftM_probComp {α : Type} (p : ProbComp α) (s₀ : BucketState Pt ℓ) :
    (simulateQ (bucketImplDF P Dh encPt encT lam qep tL par)
      (liftM p : AdversaryCompDF
        (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)).run s₀ =
      (p >>= fun a => pure (a, s₀)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t mx ih =>
    change (simulateQ (bucketImplDF P Dh encPt encT lam qep tL par)
      (query (spec := unifSpec +
        specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
        (.inl t) >>= fun u => liftM (mx u))).run s₀ =
      ((query (spec := unifSpec) t >>= mx) >>= fun a => pure (a, s₀))
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    change (bucketImplDF P Dh encPt encT lam qep tL par (.inl t) s₀ >>=
      fun ⟨u, s₁⟩ => (simulateQ (bucketImplDF P Dh encPt encT lam qep tL par) (liftM (mx u))).run s₁) = _
    rw [bucketImplDF_inl]; simp only [bind_assoc, pure_bind]; exact bind_congr fun u => ih u

private theorem simulateQ_fullImplBaseDFPaperBucket_simImplDF'Paper_eq_runBucketDF {α : Type}
    (oa : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)
    (mir : Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt))
    (gsw : GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) × Option ℕ) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    (simulateQ (fullImplBaseDFPaperBucket fig 1 (qep + 1) sameHdrScheme tL par)
      ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run mir)).run gsw =
    (runBucketDF P Dh encPt encT lam qep tL par oa (mir, gsw) >>=
      fun ⟨a, mir', gsw'⟩ => pure ((a, mir'), gsw')) := by
  dsimp only [runBucketDF]
  induction oa using OracleComp.inductionOn generalizing mir gsw with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind q u ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, MonadLift.monadLift]
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind, bucketImplDF_run]
    simp only [bind_assoc, pure_bind]; exact bind_congr fun ⟨⟨a, mir'⟩, gsw'⟩ => ih a mir' gsw'

theorem forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF
    (oa : AdversaryDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    forgeGameBucketPaper fig 1 (qep + 1) sameHdrScheme tL par (challSimDF'Paper (2 + 1) (qep + 1) oa) =
    (do
      let k ← ($ᵗ (RootKey × BitVec 256) : ProbComp (RootKey × BitVec 256))
      let b ← ($ᵗ Bool : ProbComp Bool)
      let (_, _, (gs', winEp')) ← runBucketDF P Dh encPt encT lam qep tL par oa
        ({ st := fun _ => (), b := b }, (initState fig k false, none))
      return match winEp' with
        | none => false
        | some tWin => gs'.win && authLosingConditionsAvoided (2 + 1) tL tWin gs') := by
  dsimp only [forgeGameBucketPaper, challSimDF'Paper]; refine bind_congr fun k => ?_
  rw [simulateQ_bind]
  change ((StateT.lift ($ᵗ Bool : ProbComp Bool) >>= fun b =>
    simulateQ _ ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run'
      { st := fun _ => (), b := b })).run _ >>= _) = _
  simp only [StateT.run_bind, stateT_lift_run, StateT.run'_eq, map_eq_bind_pure_comp,
    Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  have hfl : ∀ x : Bool, (!x && x) = false := by intro x; cases x <;> rfl
  simp only [fullImplBaseDFPaperBucket, hfl, Bool.false_eq_true, ↓reduceIte]
  change ((simulateQ (fullImplBaseDFPaperBucket _ 1 (qep + 1) sameHdrScheme tL par)
    ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run { st := fun _ => (), b := b })).run
      (initState _ k false, none) >>= _) = _
  rw [simulateQ_fullImplBaseDFPaperBucket_simImplDF'Paper_eq_runBucketDF]
  simp only [bind_assoc, pure_bind]
  exact bind_congr fun ⟨_, _, _, _⟩ => rfl

end BucketDefs

private theorem mem_support_simulateQ_withWinEpDF {St Msg Coins C S α : Type}
    (ctEpoch : C → ℕ) (hasWin : S → Bool)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins C) (StateT S ProbComp))
    (oa : AdversaryCompDF St Msg Coins C α) (s : S) (w : Option ℕ) {a : α} {s' : S} {w' : Option ℕ}
    (h : (a, (s', w')) ∈ support ((simulateQ (withWinEpDF ctEpoch hasWin impl) oa).run (s, w))) :
    (a, s') ∈ support ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s w with
  | pure a₀ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  | query_bind q u ih =>
    rw [simulateQ_query_bind, StateT.run_bind] at h ⊢
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
      MonadLift.monadLift, withWinEpDF] at h ⊢
    simp only [StateT.run_mk, bind_assoc, pure_bind, mem_support_bind_iff] at h ⊢
    obtain ⟨⟨r, s₁⟩, h1, h2⟩ := h; exact ⟨(r, s₁), h1, ih r s₁ _ h2⟩

theorem fullImplBaseDFPaper_eq_cellT_none_zero
    {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (qep : ℕ) (sameHdr : C → C → Bool) (cfg : Config Msg) :
    fullImplBaseDFPaper sm (2 + 1) (qep + 1) sameHdr cfg =
      fullImplBaseDFCellTPaper sm (qep + 1) none 0 sameHdr cfg := by
  have h1 : ¬(2 ≤ 0 ∧ (none : Option ℕ) = some (0 - 2)) := by simp
  have hshift : cellShift none 0 = 0 := by unfold cellShift; simp
  rw [fullImplBaseDFCellTPaper_of_not_B1 sm (qep + 1) none 0 h1 sameHdr cfg, hshift,
    fullImplBaseDFShiftedPaper_zero_eq_fullImplBaseDFPaper]

theorem runBucketDF_inr_bind_mem_base {PQ PQC Pt β : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (q₀ : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Domain)
    (f : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Range q₀ → β)
    (ms ms' : BucketState Pt ℓ) {b : β}
    (hy : (b, ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
      (query (spec := unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (SimFig8C Pt)) (.inr q₀) >>= fun r => pure (f r)) ms)) :
    ∃ r, b = f r ∧ ((r, ms'.1), ms'.2.1) ∈ support ((simulateQ
      (fullImplBaseDFPaper (lFig8 Dh encPt P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000 lam)
        (2 + 1) (qep + 1) sameHdrScheme (bucketAuthCfg 1 tL par))
      ((simOraclesDF'Paper (2 + 1) (qep + 1) q₀).run ms.1)).run ms.2.1) := by
  rcases ms with ⟨mir, gs, w⟩; rcases ms' with ⟨mir', gs', w'⟩; dsimp only [runBucketDF] at hy
  simp only [query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_bind,
    simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hy
  obtain ⟨⟨r, mir₂, gs₂, w₂⟩, hmem, rfl, rfl, rfl, rfl⟩ := hy; rw [bucketImplDF_run] at hmem
  simp only [simImplDF'Paper, QueryImpl.add_apply_inr, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  obtain ⟨⟨⟨r', mir'⟩, gs', w'⟩, hmem, rfl, rfl, rfl, rfl⟩ := hmem
  exact ⟨r, rfl, mem_support_simulateQ_withWinEpDF _ _ _ _ gs w hmem⟩

private theorem gameSanInv_corrImplPaper {Pt : Type} [DecidableEq Pt] {ℓ q m : ℕ}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {res : Option (Fig8St Pt)} (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((corrImplPaper (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
      (C := Fig8C Pt) Q).run gs)) :
    GameSanInv q m gs' ∧ ∀ fig8st, res = some fig8st → fig8st = gs.st Q := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold corrImplPaper at hmem
  by_cases hw : (gs.win || !(gs.corrAllowedPaper Q)) = true
  · simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ hc => nomatch hc⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_set,
      StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact ⟨⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩, fun _ hc => (Option.some.inj hc).symm⟩

private theorem gameSanInv_deliverForgeBaseImpl {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ q m qep : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {c c' : Fig8C Pt} {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((deliverForgeBaseImpl
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) (2 + 1) (qep + 1) sameHdrScheme cfg (Q, c, c')).run gs)) :
    GameSanInv q m gs' := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold deliverForgeBaseImpl at hmem
  by_cases hw : gs.win = true
  · simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; exact hmem.2 ▸ hInv0
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases htr : gs.inTransit Q.other c with _ | r <;> simp only [htr] at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; exact hmem.2 ▸ hInv0
    · by_cases hcnd : ((gs.inTransit Q.other c').isSome || gs.comp.contains r.pos || !(sameHdrScheme c c')) = true
      · simp only [hcnd, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact hmem.2 ▸ hInv0
      · simp only [hcnd, Bool.false_eq_true, ↓reduceIte] at hmem
        rcases hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c' with
          _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; exact hmem.2 ▸ hInv0
        · by_cases hqep : (decide ((qep + 1) + 1 < t') || t' != r.pos.epoch) = true
          · simp only [hqep, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            exact hmem.2 ▸ hInv0
          · simp only [hqep, Bool.false_eq_true, ↓reduceIte] at hmem
            by_cases htriv : gs.trivial (2 + 1) ⟨Q.other, t', i'⟩ = true
            · simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, rfl⟩; obtain ⟨hvS_eq, _⟩ := lFig8_receive_vS_and_idx hrcv
              have hm1 : m + 1 ≤ q := hInv.hm; refine ⟨hInv0.hm, fun R => ?_, fun R vs hv => ?_⟩
              · dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
                · subst hR; simp only [Function.update_self]; exact (fig8PartyInv_receive (hInv.hparty R) hrcv).mono (by omega)
                · simp only [Function.update_of_ne hR]; exact hInv0.hparty R
              · dsimp only [GameState.accept, GameState.delete] at hv; by_cases hR : R = Q
                · subst hR; simp only [Function.update_self, hvS_eq] at hv; exact hInv0.hvs R vs hv
                · simp only [Function.update_of_ne hR] at hv; exact hInv0.hvs R vs hv
            · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmem
              split_ifs at hmem <;>
                simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem <;>
                (rcases hmem with ⟨_, rfl⟩; exact ⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩)

section BaseBucketHookInv
variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep : ℕ} {tL : Option ℕ} {par : Bool}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

theorem runBucketDF_transmitQueryDF_inv (Q : Party) (msg : LibsignalMsgPublicPart × Plain ℓ)
    (rc : Option (BitVec 256)) (ms ms' : BucketState Pt ℓ) (res : Option (Fig8C Pt))
    (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : (res, ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par (transmitQueryDF Q msg rc) ms)) :
    GameSanInv q m ms'.2.1 ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  have hy' := hy; rw [← bind_pure (transmitQueryDF Q msg rc)] at hy'; dsimp only [transmitQueryDF] at hy'
  obtain ⟨_, rfl, hmem⟩ := runBucketDF_inr_bind_mem_base P Dh encPt encT lam qep tL par _ _ ms ms' hy'
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl] at hmem
  unfold simTransmitDF'Paper transmitQueryDF fullImplBaseDFPaper oracleImplBaseDFPaper oracleImplPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
  have hgs : res = res₁ ∧ ms'.2.1 = gs₁ := by
    rcases res₁ with _ | c
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
      exact ⟨h2.1.1, h2.2⟩
    · rcases hep : ms.1.epMgmt (2 + 1) (qep + 1) Q false with _ | s₁ <;>
        simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure,
          pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;> exact ⟨h2.1.1, h2.2⟩
  rw [hgs.1, hgs.2]; exact gameSanInv_transmitImpl hInv hbase

theorem runBucketDF_challQueryDF_inv (Q : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ)
    (rc : Option (BitVec 256)) (ms ms' : BucketState Pt ℓ) (res : Option (Fig8C Pt))
    (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : (res, ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par (challQueryDF Q m₀ m₁ rc) ms)) :
    GameSanInv q m ms'.2.1 ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  have hy' := hy; rw [← bind_pure (challQueryDF Q m₀ m₁ rc)] at hy'; dsimp only [challQueryDF] at hy'
  obtain ⟨_, rfl, hmem⟩ := runBucketDF_inr_bind_mem_base P Dh encPt encT lam qep tL par _ _ ms ms' hy'
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  unfold simChallDF'Paper transmitQueryDF fullImplBaseDFPaper oracleImplBaseDFPaper oracleImplPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  rcases hep : ms.1.epMgmt (2 + 1) (qep + 1) Q false with _ | s₁ <;> simp only [hep] at hmem
  · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨rfl, -⟩, hms⟩; rw [hms]; exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
  · cases hsc : s₁.safeCh (2 + 1) Q <;> simp only [hsc] at hmem
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨⟨rfl, -⟩, hms⟩; rw [hms]; exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
        query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_bind,
        simulateQ_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, bind_assoc, pure_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
      have hgs : res = res₁ ∧ ms'.2.1 = gs₁ := by
        rcases res₁ with _ | c <;>
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
            support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;> exact ⟨h2.1.1, h2.2⟩
      rw [hgs.1, hgs.2]; exact gameSanInv_transmitImpl hInv hbase

private theorem runBucketDF_onDl_inv [SampleableType PQC] (Q : Party) (c : Fig8C Pt) (ex ex' : List (Fig8C Pt))
    (ms ms' : BucketState Pt ℓ) (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)))
    (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : ((res, ex'), ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onDl Q c ex) ms)) :
    GameSanInv q m ms'.2.1 ∧ ∀ t i pm, res = some (.accepted t i pm) → i = c.2.1 := by
  dsimp only [deliverForgeSemHook, deliverQueryDF] at hy
  obtain ⟨_, hbf, hmem⟩ := runBucketDF_inr_bind_mem_base P Dh encPt encT lam qep tL par _ _ ms ms' hy
  rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  unfold simDeliverDF deliverQueryDF fullImplBaseDFPaper oracleImplBaseDFPaper oracleImplPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem; obtain ⟨hfg', hacc⟩ := gameSanInv_deliverImpl hInv hbase
  have hgs : ms'.2.1 = gs₁ ∧ (∀ t i pm, res = some (.accepted t i pm) →
      ∃ pm', res₁ = some (.accepted t i pm')) := by
    rcases res₁ with _ | (_ | ⟨t', i', pm'⟩)
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
      exact ⟨h2.2, fun _ _ _ hc => by rw [h2.1.1] at hc; cases hc⟩
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
      exact ⟨h2.2, fun _ _ _ hc => by rw [h2.1.1] at hc; cases hc⟩
    · rcases htr : ms.1.inTransit Q.other c with _ | r <;>
        simp only [htr, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure,
          pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;>
        exact ⟨h2.2, fun t i pm hc => by rw [h2.1.1] at hc; cases hc; exact ⟨pm', rfl⟩⟩
  rw [hgs.1]; exact ⟨hfg', fun t i pm hc => by obtain ⟨pm', h1⟩ := hgs.2 t i pm hc; exact hacc t i pm' h1⟩

private theorem runBucketDF_onIj_inv [SampleableType PQC] (Q : Party) (c : Fig8C Pt) (ex ex' : List (Fig8C Pt))
    (ms ms' : BucketState Pt ℓ) (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)))
    (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : ((res, ex'), ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onIj Q c ex) ms)) :
    GameSanInv q m ms'.2.1 ∧ ∀ t i pm, res = some (.accepted t i pm) → i = c.2.1 := by
  dsimp only [deliverForgeSemHook, injectQueryDF] at hy
  obtain ⟨_, hbf, hmem⟩ := runBucketDF_inr_bind_mem_base P Dh encPt encT lam qep tL par _ _ ms ms' hy
  rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  unfold simInjectDF injectQueryDF fullImplBaseDFPaper oracleImplBaseDFPaper oracleImplPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
  have hgs : res = res₁ ∧ ms'.2.1 = gs₁ := by
    rcases res₁ with _ | (_ | ⟨t', i', pm'⟩) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;> exact ⟨h2.1.1, h2.2⟩
  rw [hgs.1, hgs.2]; exact gameSanInv_injectImpl hInv hbase

theorem runBucketDF_onCr_inv [SampleableType PQC] (Q : Party) (ex ex' : List (Fig8C Pt))
    (ms ms' : BucketState Pt ℓ) (res : Option (Fig8St Pt)) (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : ((res, ex'), ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onCr Q ex) ms)) :
    GameSanInv q m ms'.2.1 ∧ ∀ fig8st, res = some fig8st → fig8st = ms.2.1.st Q := by
  dsimp only [deliverForgeSemHook, corrQueryDF] at hy
  obtain ⟨_, hbf, hmem⟩ := runBucketDF_inr_bind_mem_base P Dh encPt encT lam qep tL par _ _ ms ms' hy
  rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  unfold simCorrDFPaper corrQueryDF fullImplBaseDFPaper oracleImplBaseDFPaper oracleImplPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hca : ms.1.corrAllowedPaper Q <;> simp only [hca] at hmem
  · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨rfl, -⟩, hms⟩; rw [hms]; exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
      query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_bind,
      simulateQ_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, bind_assoc, pure_bind,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
    have hgs : res = res₁ ∧ ms'.2.1 = gs₁ := by
      rcases res₁ with _ | st' <;>
        simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, simulateQ_pure, pure_bind, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at h2 <;> exact ⟨h2.1.1, h2.2⟩
    rw [hgs.1, hgs.2]; exact gameSanInv_corrImplPaper hInv hbase

private theorem runBucketDF_onProbe_inv [SampleableType PQC] (Q : Party) (c' : Fig8C Pt)
    (ex ex' : List (Fig8C Pt)) (ms ms' : BucketState Pt ℓ) (hInv : GameSanInv q (m + 1) ms.2.1)
    (hy : (ex', ms') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onProbe Q c' ex) ms)) :
    GameSanInv q m ms'.2.1 := by
  dsimp only [deliverForgeSemHook] at hy
  rcases hfind : ex.find? (fun c => sameWireFig8 c c') with _ | c <;> simp only [hfind] at hy
  · simp only [runBucketDF, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hy; rcases hy with ⟨_, rfl⟩; exact hInv.mono (Nat.le_succ m)
  · dsimp only [deliverForgeQuery] at hy
    obtain ⟨_, -, hmem⟩ := runBucketDF_inr_bind_mem_base P Dh encPt encT lam qep tL par _ _ ms ms' hy
    simp only [simOraclesDF'Paper, QueryImpl.add_apply_inr] at hmem
    unfold simDeliverForgeDF deliverForgeQuery fullImplBaseDFPaper oracleImplBaseDFPaper oracleImplPaper at hmem
    simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inr,
      pure_bind, bind_assoc, mem_support_bind_iff] at hmem
    obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
    have hgs : ms'.2.1 = gs₁ := by
      rcases res₁ with _ | (_ | ⟨t', i', pm'⟩) <;>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;> exact h2.2
    rw [hgs]; exact gameSanInv_deliverForgeBaseImpl hInv hbase

end BaseBucketHookInv

structure DFBucketSanInv {PQ Pt : Type} {ℓ : ℕ} (q m : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ms : BucketState Pt ℓ) : Prop where
  hgame : GameSanInv q m ms.2.1
  hkept : ∀ R : Party, KeptInv (25000 * (q - m)) (sC.kept R)
  hchains : ∀ R : Party, ∀ g ∈ sC.base.chains R, g.last ≤ 25001 * (q - m)
  hhonest : ∀ wc ∈ sC.base.honest, wc.2.2.1 ≤ q - m

theorem DFBucketSanInv.mono {PQ Pt : Type} {ℓ q m₁ m₂ : ℕ}
    {sC : LibsignalToModularSchemeSimState PQ Pt ℓ} {ms : BucketState Pt ℓ}
    (hle : m₁ ≤ m₂) (h : DFBucketSanInv q m₂ sC ms) : DFBucketSanInv q m₁ sC ms :=
  ⟨h.hgame.mono hle, fun R => (h.hkept R).mono (Nat.mul_le_mul_left 25000 (by omega)),
    fun R g hg => (h.hchains R g hg).trans (Nat.mul_le_mul_left 25001 (by omega)),
    fun wc hwc => (h.hhonest wc hwc).trans (by omega)⟩

theorem dfBucketSanInv_init {PQ PQC Pt : Type} [Zero Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (q : ℕ) (k : RootKey × BitVec 256)
    (pqrKey : BitVec 256) (b mirB : Bool) (w₀ : Option ℕ) :
    DFBucketSanInv (PQ := PQ) (Pt := Pt) (ℓ := ℓ) q q
      (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
      ({ st := fun _ => (), b := mirB },
        (initState (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) k b, w₀)) where
  hgame := gameSanInv_init Dh encPt P.C P.codec encT
    (fun R => if R == Party.A then P.idA else P.idB) lam q k b
  hkept _ := by simp only [Nat.sub_self, Nat.mul_zero, initSimC]; exact keptInv_unknown 0
  hchains R g hg := by cases R <;> simp [initSimC, initSim] at hg ⊢; subst hg; rfl
  hhonest _ hwc := nomatch hwc

private theorem DFBucketSanInv.toSanInv {PQ Pt : Type} {ℓ q m : ℕ}
    {sC : LibsignalToModularSchemeSimState PQ Pt ℓ} {ms : BucketState Pt ℓ}
    (h : DFBucketSanInv q m sC ms) : SanInv q m sC ms.2.1 :=
  ⟨h.hgame, h.hkept, h.hchains, h.hhonest⟩

private theorem DFBucketSanInv.ofSanInv {PQ Pt : Type} {ℓ q m : ℕ}
    {sC : LibsignalToModularSchemeSimState PQ Pt ℓ} {ms : BucketState Pt ℓ}
    (h : SanInv q m sC ms.2.1) : DFBucketSanInv q m sC ms :=
  ⟨h.hgame, h.hkept, h.hchains, h.hhonest⟩

section HookSanInv

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC]
  {ℓ q m qep : ℕ} {tL : Option ℕ} {par : Bool}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

private theorem bucketSanRunner :
    SanRunner (St := BucketState Pt ℓ) (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) q
      (bucketImplDF P Dh encPt encT lam qep tL par) (fun ms => ms.2.1) where
  hSamplePqc k st _ hx := by
    simp only [deliverForgeSemHook, simulateQ_bind, StateT.run_bind, bucketImplDF_liftM_probComp,
      bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rq, -, hx⟩ := hx; exact ⟨rq, hx⟩
  hSampleBv256 k st _ hx := by
    simp only [deliverForgeSemHook, simulateQ_bind, StateT.run_bind, bucketImplDF_liftM_probComp,
      bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rc, -, hx⟩ := hx; exact ⟨rc, hx⟩
  hSendCoins hx := by
    dsimp only [deliverForgeSemHook] at hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    exact congrArg Prod.snd hx
  hTr hg hx := by
    dsimp only [deliverForgeSemHook] at hx
    simp only [simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨res, ms'⟩, htr, rfl⟩ := hx
    exact runBucketDF_transmitQueryDF_inv P Dh encPt encT lam _ _ _ _ ms' res hg htr
  hCh hg hx := by
    dsimp only [deliverForgeSemHook] at hx
    simp only [simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨res, ms'⟩, hch, rfl⟩ := hx
    exact runBucketDF_challQueryDF_inv P Dh encPt encT lam _ _ _ _ _ ms' res hg hch
  hDl hg hx := runBucketDF_onDl_inv P Dh encPt encT lam _ _ _ _ _ _ _ hg hx
  hIj hg hx := runBucketDF_onIj_inv P Dh encPt encT lam _ _ _ _ _ _ _ hg hx
  hCr hg hx := runBucketDF_onCr_inv P Dh encPt encT lam _ _ _ _ _ _ hg hx
  hProbe hg hx := runBucketDF_onProbe_inv P Dh encPt encT lam _ _ _ _ _ _ hg hx

private theorem semSendHook_bucket_dfSanInv
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : BucketState Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (hInv : DFBucketSanInv q (m + 1) sC ms) :
    ∀ x ∈ support (runBucketDF P Dh encPt encT lam qep tL par
        (semSendHook P Dh encPt encT lam (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) qep sC ex Q m₀ chal r) ms),
      DFBucketSanInv q m x.1.2.1 x.2 := fun x hx =>
  DFBucketSanInv.ofSanInv (semSendHook_sanInv_gen (bucketSanRunner (q := q) (qep := qep) (tL := tL) (par := par)
    P Dh encPt encT lam) P Dh encPt encT lam sC ex ms Q m₀ chal r hInv.toSanInv x hx)

theorem semRecvHook_bucket_dfSanInv (decT : PublicKey → Option Pt) (B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : BucketState Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool) (hInv : DFBucketSanInv q (m + 1) sC ms) :
    ∀ x ∈ support (runBucketDF P Dh encPt encT lam qep tL par
        (semRecvHook P Dh encPt encT decT lam (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w isDel) ms),
      DFBucketSanInv q m x.1.2.1 x.2 := fun x hx =>
  DFBucketSanInv.ofSanInv (semRecvHook_sanInv_gen (bucketSanRunner (q := q) (qep := qep) (tL := tL) (par := par)
    P Dh encPt encT lam) P Dh encPt encT decT lam sC ex ms Q w isDel hInv.toSanInv x hx)

theorem semCorrHookDedup_bucket_dfSanInv
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : BucketState Pt ℓ)
    (Q : Party) (hInv : DFBucketSanInv q (m + 1) sC ms) :
    ∀ x ∈ support (runBucketDF P Dh encPt encT lam qep tL par
        (semCorrHookDedup P Dh encT (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) sC ex Q) ms),
      DFBucketSanInv q m x.1.2.1 x.2 := fun x hx =>
  DFBucketSanInv.ofSanInv (semCorrHookDedup_sanInv_gen (bucketSanRunner (q := q) (qep := qep) (tL := tL) (par := par)
    P Dh encPt encT lam) P Dh encT sC ex ms Q hInv.toSanInv x hx)

private theorem simDeliverForgeOracleDedup_step_bucket_dfSanInv (decT : PublicKey → Option Pt) (B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : BucketState Pt ℓ)
    (hInv : DFBucketSanInv q (m + 1) sC ms) :
    ∀ x ∈ support (runBucketDF P Dh encPt encT lam qep tL par
        ((simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B (.inr t)).run (sC, ex)) ms),
      DFBucketSanInv q m x.1.2.1 x.2 := by
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact semSendHook_bucket_dfSanInv P Dh encPt encT lam sC ex ms Q m₀ none r hInv
  · exact semSendHook_bucket_dfSanInv P Dh encPt encT lam sC ex ms Q m₀ (some m₁) r hInv
  · have hstep : ((simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B
        (.inr (.inl (.inl (.inr (Q, w)))))).run (sC, ex)) =
      semRecvHook P Dh encPt encT decT lam
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w true := by
      dsimp only [simDeliverForgeOracleDedup, StateT.run, StateT.mk, semHandleHookDedup]
      have hpost : (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onDeliverPost =
          fun _ _ _ ex' => pure ex' := rfl
      rw [hpost]; simp only [pure_bind, Prod.mk.eta, bind_pure]
    rw [hstep]; exact semRecvHook_bucket_dfSanInv P Dh encPt encT lam decT B sC ex ms Q w true hInv
  · exact semRecvHook_bucket_dfSanInv P Dh encPt encT lam decT B sC ex ms Q w false hInv
  · exact semCorrHookDedup_bucket_dfSanInv P Dh encPt encT lam sC ex ms Q hInv

omit [SampleableType PQC] in
theorem simulateQ_runBucketDF_eq_of_inv {St : Type}
    (O₁ O₂ : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)
      (StateT St (AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))))
    (proj : St → LibsignalToModularSchemeSimState PQ Pt ℓ)
    (hinl₁ : ∀ n, O₁ (.inl n) = StateT.lift (query (spec := unifSpec +
      specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (hinl₂ : ∀ n, O₂ (.inl n) = StateT.lift (query (spec := unifSpec +
      specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (hstepEq : ∀ m' t st ms, DFBucketSanInv q (m' + 1) (proj st) ms →
      runBucketDF P Dh encPt encT lam qep tL par ((O₁ (.inr t)).run st) ms =
        runBucketDF P Dh encPt encT lam qep tL par ((O₂ (.inr t)).run st) ms)
    (hstepInv : ∀ m' t st ms, DFBucketSanInv q (m' + 1) (proj st) ms →
      ∀ x ∈ support (runBucketDF P Dh encPt encT lam qep tL par ((O₂ (.inr t)).run st) ms),
        DFBucketSanInv q m' (proj x.1.2) x.2)
    {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m)
    (st : St) (ms : BucketState Pt ℓ) (hInv : DFBucketSanInv q m (proj st) ms) :
    runBucketDF P Dh encPt encT lam qep tL par ((simulateQ O₁ oa).run st) ms =
      runBucketDF P Dh encPt encT lam qep tL par ((simulateQ O₂ oa).run st) ms := by
  exact simulateQ_runner_eq_of_inv (bucketImplDF P Dh encPt encT lam qep tL par) O₁ O₂
    (fun n st ms => by
      rw [hinl₁ n]; simp only [stateT_lift_run, query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, simulateQ_bind, simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]; rw [bucketImplDF_inl]; simp only [bind_assoc, pure_bind]; rfl)
    (fun n st ms => by
      rw [hinl₂ n]; simp only [stateT_lift_run, query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, simulateQ_bind, simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]; rw [bucketImplDF_inl]; simp only [bind_assoc, pure_bind]; rfl)
    (fun m st ms => DFBucketSanInv q m (proj st) ms) hstepEq hstepInv oa m hq st ms hInv

private theorem simulateQ_runBucketDF_simDeliverForgeOracleSan_eq
    (decT : PublicKey → Option Pt) (B T Kc Bsk : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : BucketState Pt ℓ)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (hInv : DFBucketSanInv q m sC ms) :
    runBucketDF P Dh encPt encT lam qep tL par
      ((simulateQ (simDeliverForgeOracleSan P Dh encPt encT decT lam qep B T Kc Bsk) oa).run (sC, ex)) ms =
    runBucketDF P Dh encPt encT lam qep tL par
      ((simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B) oa).run (sC, ex)) ms := by
  refine simulateQ_runBucketDF_eq_of_inv P Dh encPt encT lam _ _ Prod.fst (fun _ => rfl) (fun _ => rfl)
    (fun m' t st ms hInv' => ?_)
    (fun m' t st ms hInv' =>
      simDeliverForgeOracleDedup_step_bucket_dfSanInv P Dh encPt encT lam decT B t st.1 st.2 ms hInv')
    oa m hq (sC, ex) ms hInv
  rcases st with ⟨sC, ex⟩
  have hm1 : m' + 1 ≤ q := hInv'.hgame.hm
  rcases t with t₀ | Q
  · rw [simDeliverForgeOracleSan_inr_inl_eq P Dh encPt encT decT lam qep t₀ (sC, ex)
      (B0 := 25000 * (q - (m' + 1))) (by omega) hInv'.hkept (by omega)
      (fun R g hg => by have := hInv'.hchains R g hg; omega)]
  · refine simDeliverForgeOracleSan_inr_inr_eq_of_support P Dh encPt encT decT lam qep Q
      (sC, ex) (bucketImplDF P Dh encPt encT lam qep tL par) ms
      fun x hx fig8st hres t_ep v hv => ?_
    rcases x with ⟨⟨res, ex'⟩, ms'⟩
    obtain ⟨-, hst_eq⟩ := runBucketDF_onCr_inv P Dh encPt encT lam Q ex ex' ms ms' res hInv'.hgame hx
    rw [hst_eq fig8st hres] at hv; exact ((hInv'.hgame.hparty Q).2 t_ep v hv).mono (by omega)

end HookSanInv

theorem forgeGameBucketPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
    {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) (tL : Option ℕ) (par : Bool)
    (idOf : Party → IdentityKey) (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    forgeGameBucketPaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A)) =
      forgeGameBucketPaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClamp P Dh encPt encT decT lam qep B A)) := by
  subst hid; dsimp only
  have hClamp : simDeliverForgeClamp P Dh encPt encT decT lam qep B A =
      ((liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
        AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) (BitVec 256)) >>=
        fun pqrKey => (simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B) A).run'
          (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), [])) :=
    bind_congr fun pqrKey =>
      (run'_simulateQ_simDeliverForgeOracleDedup_eq_public P Dh encPt encT decT lam qep B A _).symm
  rw [hClamp, forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF,
    forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF]
  refine bind_congr fun k => bind_congr fun b => ?_
  unfold simDeliverForgeClampSan
  simp only [runBucketDF, simulateQ_bind, StateT.run_bind, bucketImplDF_liftM_probComp,
    StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_pure, StateT.run_pure,
    bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  have h1 := simulateQ_runBucketDF_simDeliverForgeOracleSan_eq (q := q) (qep := qep) (tL := tL)
    (par := par) P Dh encPt encT lam decT B T Kc Bsk A q
    ((makesAtMostQueries_iff_isGameQuery A q).mp hq)
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
    ({ st := fun _ => (), b := b }, (initState _ k false, none))
    hT hKc hBsk (dfBucketSanInv_init P Dh encPt encT lam q k pqrKey false b none)
  dsimp only [runBucketDF] at h1; rw [h1]

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling
