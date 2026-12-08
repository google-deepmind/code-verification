/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SessionCostedBase
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Static Cost, Size, Query, and `GRedBounded` Proofs for `SimDeliverForgeHalted`

Proves total query, execution cost, syntactic size, and `GRedBounded` bounds for
`simDeliverForgeRedProgHalted`.-/

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ops Iface Ty Expr Comp Var CostedReduction bits
  reductionSizeBudget isGameQuery atomicSig atomicSessionOps fig8SmIfaceDF e2eSessionCodec
  PlainT BV256 BV512 U32 B smQT lpubT fig8CtT)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (pGet pSet sendsInE)
open _root_.CryptoGames.SM.Construction.DeliverForge (MakesAtMostQueriesDF specDF)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget ratchetCostBudget_pos)
open CryptoVerification.E2E (Bytes paramsV1)
open CryptoVerification.E2E.Costed (gRedBounded_of_bounds)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_mul_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
  (atomicSamplers_sizeHonest atomicSessionOps_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (sessPureOp sessSpqrKemOp atomicDraw256 atomicDraw256_cost atomicDraw256_queries_zero)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (dummyBoolSessionRed_totalQueries dummyBoolSessionRed_totalCost_le
   dummyBoolSessionRed_size_le session_cost_le_ratchetCostBudget)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simMirT simBaseT keptT initSimCE cost_initSimCE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (mWin mEpoch mIdx mSafeChE mEpMgmtE mRecordE mNoBobEpoch0E
   ssMir ssPq ssPn ssUnackA ssHonest ssChains ssAmb ssStopped ssMk
   scBase scKept scSent scSnaps scMk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
  (optBytesLitE mkPubAtomicC mkPubAtomicC_queries toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
  (f8Id f8VS f8Tcur keptSendAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (dfFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
  (dfOrE dfIsSomeE dfNatNeE dfSmRNoneE dfSmRSendSomeE dfIdxPredU32E dfPostSendArgT dfPostSendStateE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvOutT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
  (dfRecvHookC dfRecvHookC_queries dfRecvHookC_cost dfRecvHookC_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeBase
  (two_mul_expr_size_le_atomicExprDescBits two_mul_comp_size_le_atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
  (kemTrackT initKemTrackAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost
  (initKemTrackAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
  (boolEqE trE_e trE_c trE_st trE_sentB trE_sendCtr trE_cand trMk
   ekSideIsAE isKeysUnsampledV1E isHeaderReceivedV1E encRandBvAtomicE
   nextKemCoinsAtomicE stepPostKemSendE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (findRevHonestIdxE kemOnDeliverPostAtomicE findRevHonestIdxE_cost
   findRevHonestIdxE_descBits_le kemOnDeliverPostAtomicE_cost kemOnDeliverPostAtomicE_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
  (honestExchangeFailsPolyC honestExchangeFailsPolyC_queries_zero
   honestExchangeFailsPolyC_cost_le honestExchangeFailsPolyC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (dfHaltedT nextKemCandPolyC stepKemFailSendPolyC dfDrawRqC dfDrawRcOptC
   dfSendHaltedInpT dfSendStepHaltedC wkTop1CompH smRRecvPackEH
   dfSendArgTH dfRecvArgTH classifySmQEH dfStepHaltedC
   simDeliverForgeInitHaltedC simDeliverForgeFinishHaltedC simDeliverForgeRedProgHalted)

private theorem hopAOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    2 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).opSize o ≤
      atomicSessionOpDescBits (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o := by
  rcases o with (((o | (_ | _)) | _) | (_ | _)) | _
  · cases o <;>
      dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops,
        _root_.ReductionDsl.atomicFsOps, _root_.ReductionDsl.atomicPureOps,
        Ops.sum, Sum.elim, _root_.ReductionDsl.AtomicPureOp.opSize,
        atomicSessionOpDescBits, KemFailRedLoopAndCost.atomicPureOpDescBits] <;> omega
  · change 2 * 0 ≤ 8 + 5; omega
  · change 2 * 0 ≤ KemFailRedLoopAndCost.atomicSymOpDescBits _ + 5; omega
  · change 2 * 0 ≤ 8 + 3; omega
  · change 2 * 0 ≤ 8 + 3; omega
  · change 2 * 0 ≤ 8 + 3; omega
  · change 2 * 0 ≤ 8 + 1; omega

set_option linter.unusedSectionVars false

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFIface" => fig8SmIfaceDF ℓ Pt

private theorem hb0_bits : bits 0 = 1 := by decide

private theorem hb1_bits : bits 1 = 1 := by decide

private theorem hb2_bits : bits 2 = 2 := by decide

private theorem nextKemCandPolyC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (nextKemCandPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).queries w ws = 0 := by
  simp [nextKemCandPolyC, Comp.queries, honestExchangeFailsPolyC_queries_zero]

private theorem stepKemFailSendPolyC_queries_zero (q : ℕ) {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (stepKemFailSendPolyC q (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).queries w ws = 0 := by
  simp [stepKemFailSendPolyC, Comp.queries, nextKemCandPolyC_queries_zero]

private theorem dfDrawRqC_queries_zero {Γ : List (Ty ASig)}
    (rE : Expr AOps Γ (.opt BV512)) (w : (fig8SmIfaceDF ℓ Pt).Tag → ℕ) :
    (dfDrawRqC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) rE).queries w (fun _ => 0) = 0 := by
  simp [dfDrawRqC, Comp.queries]

private theorem dfDrawRcOptC_queries_zero {Γ : List (Ty ASig)}
    (rE : Expr AOps Γ (.opt BV512)) (w : (fig8SmIfaceDF ℓ Pt).Tag → ℕ) :
    (dfDrawRcOptC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) rE).queries w (fun _ => 0) = 0 := by
  simp [dfDrawRcOptC, Comp.queries]

private theorem dfSendStepHaltedC_queries (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)}
    (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ PlainT) (chalE : Expr AOps Γ (.opt PlainT))
    (rE : Expr AOps Γ (.opt BV512)) :
    (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      idA idB qep q stHaltedE qE m0E chalE rE).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp only [dfSendStepHaltedC, Comp.queries, dfDrawRqC_queries_zero,
    stepKemFailSendPolyC_queries_zero, dfDrawRcOptC_queries_zero, mkPubAtomicC_queries]
  omega

private theorem dfStepHaltedC_queries (idA idB : IdentityKey) (qep q : ℕ) :
    (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  let Γs : List (Ty ASig) := [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γc : List (Ty ASig) :=
    [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hs := dfSendStepHaltedC_queries (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB qep q (Γ := Γs)
    (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
    (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero))))
  have hr :
      Comp.queries (O := AOps) (I := DFIface) (fun _ => 1) (fun _ => 0)
        (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤ 1 :=
    dfRecvHookC_queries (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
  have hc := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_q
    (Γ := Γc) (.fst (.var (.succ (.succ .zero)))) (.var .zero)
  simp only [dfStepHaltedC, wkTop1CompH, Comp.queries, Comp.renameM_queries] at hs hr hc ⊢
  omega

theorem simDeliverForgeInitHaltedC_queries_zero
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : (fig8SmIfaceDF ℓ Pt).Tag → ℕ) :
    (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam).queries w (fun _ => 0) = 0 := by
  simp [simDeliverForgeInitHaltedC, Comp.queries, atomicDraw256_queries_zero]

theorem simDeliverForgeFinishHaltedC_queries_zero
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : (fig8SmIfaceDF ℓ Pt).Tag → ℕ) :
    (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam).queries w (fun _ => 0) = 0 :=
  rfl

theorem simDeliverForgeRedProgHalted_totalQueries_le
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q := by
  unfold simDeliverForgeRedProgHalted
  split_ifs with hℓ
  · simp only [CostedReduction.totalQueries, simDeliverForgeInitHaltedC_queries_zero,
      simDeliverForgeFinishHaltedC_queries_zero, zero_add, add_zero]
    have hs := dfStepHaltedC_queries (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q
    exact le_trans (Nat.mul_le_mul_left q hs) (by omega)
  · rw [dummyBoolSessionRed_totalQueries]
    exact Nat.zero_le q

theorem simDeliverForgeRedProgHalted_makesAtMostQueriesDF
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    MakesAtMostQueriesDF
      ((simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) q := by
  rw [CryptoGames.Ratchet.LibsignalSim.makesAtMostQueriesDF_iff_isGameQuery]
  have hA' := SessionProgCommon.isQueryBoundP_of_makesAtMostQueries hq
  have h := CostedReduction.queryBound_eval
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q)
    (isGameQuery (G := specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)))
    (fun _ => 1) (fun _ => 0)
    (fun _ _ _ => le_rfl)
    (fun n => by simp [isGameQuery, OracleComp.isQueryBoundP_query_iff])
    (fun _ => A) q (fun _ => hA') ()
  exact h.mono
    (simDeliverForgeRedProgHalted_totalQueries_le C K idA idB Dh encPt encT decT lam qep q)

private theorem stepKemFailSendPolyC_cost_le (q : ℕ) {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512) :
    (stepKemFailSendPolyC q (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).cost ≤
      trE.cost + qBE.cost + rqE.cost + 4 * q + 1160000 := by
  rdsl_ub! using [honestExchangeFailsPolyC_cost_le, SimFig8State.cost_sOpSpqr,
    SimFig8State.cost_sOpPure, List.length_singleton, PNat.val_ofNat]

private theorem dfIdxPredU32E_cost_local {Γ : List (Ty ASig)} (idxE : Expr AOps Γ .nat) :
    (dfIdxPredU32E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idxE).cost ≤ idxE.cost + 50 := by
  rdsl_ub! using [SimFig8State.cost_sOpPure]

private theorem dfDrawRqC_cost {Γ : List (Ty ASig)} (rE : Expr AOps Γ (.opt BV512)) :
    (dfDrawRqC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) rE).cost ≤ rE.cost + 50 := by
  dsimp only [dfDrawRqC, fig8SmIfaceDF, _root_.ReductionDsl.atomicSamplers,
    _root_.ReductionDsl.unifSamplers, _root_.ReductionDsl.AtomicUnifBase.cost,
    Expr.v0, Comp.cost, Expr.cost]
  omega

private theorem dfDrawRcOptC_cost {Γ : List (Ty ASig)} (rE : Expr AOps Γ (.opt BV512)) :
    (dfDrawRcOptC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) rE).cost ≤ rE.cost + 50 := by
  dsimp only [dfDrawRcOptC, fig8SmIfaceDF, _root_.ReductionDsl.atomicSamplers,
    _root_.ReductionDsl.unifSamplers, _root_.ReductionDsl.AtomicUnifBase.cost,
    Expr.v0, Comp.cost, Expr.cost]
  omega

private theorem dfPostSendStateE_cost_local (idA idB : IdentityKey) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfFullT ℓ Pt)) (s1E : Expr AOps Γ (simMirT ℓ Pt))
    (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ PlainT) (isChallE : Expr AOps Γ .bool)
    (pq'E : Expr AOps Γ (B 32)) (pnE : Expr AOps Γ U32)
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (dfPostSendStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB stE s1E qE m0E isChallE pq'E pnE cE).cost ≤
      stE.cost + s1E.cost + qE.cost + m0E.cost + isChallE.cost + pq'E.cost + pnE.cost +
        cE.cost + 700000 := by
  rdsl_ub! using [SimFig8WireSnap.toWireAtomicE_cost, SimFig8State.cost_mRecordE,
    SimFig8Kept.keptSendAtomicE_cost]

private theorem dfSendStepHaltedC_cost (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty ASig)}
    (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ PlainT) (chalE : Expr AOps Γ (.opt PlainT))
    (rE : Expr AOps Γ (.opt BV512)) :
    (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      idA idB qep q stHaltedE qE m0E chalE rE).cost ≤
      stHaltedE.cost + qE.cost + m0E.cost + chalE.cost + rE.cost +
        10000000 + 100 * q + 512 * bits (qep + 1) := by
  have _ : bits qep ≤ bits (qep + 1) := bits_mono (Nat.le_succ qep)
  have hab : ∀ {Δ}, (optBytesLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)
      (paramsV1 C K idA idB).addrAB).cost ≤ 36 + 34 :=
    fun {_} => SimFig8WireSnap.optBytesLitE_cost _ 36
      (SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B)
  rdsl_ub! using [SimFig8State.cost_mNoBobEpoch0E, SimFig8State.cost_mEpMgmtE,
    SimFig8State.cost_mSafeChE, dfDrawRqC_cost, stepKemFailSendPolyC_cost_le, dfDrawRcOptC_cost,
    dfIdxPredU32E_cost_local, SimFig8WireSnap.mkPubAtomicC_cost, hab, dfPostSendStateE_cost_local]

private theorem dfStepHaltedC_cost (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).cost ≤
      199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
  have hrc : Comp.cost (O := AOps) (I := DFIface)
      (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤
      185000000 + 40000000 * q + 512 * bits (qep + 1) :=
    dfRecvHookC_cost (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q hℓ
  have hcc : ∀ {Δ : List (Ty ASig)} (s : Expr AOps Δ _) (q0 : Expr AOps Δ _),
      ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).corrC s q0).cost ≤
        s.cost + q0.cost + 20000000 + 30000000 * q :=
    fun s q0 => (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_c hℓ s q0
  rdsl_ub! using [dfSendStepHaltedC_cost, findRevHonestIdxE_cost, hrc,
    kemOnDeliverPostAtomicE_cost, hcc, Comp.renameM_cost]

theorem simDeliverForgeInitHaltedC_cost_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 5000 := by
  let pqA : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, .unit] (B 32) :=
    sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero))
  let pqB : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, .unit] (B 32) :=
    sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero))
  have hc := cost_initSimCE pqA pqB
  have hcA : pqA.cost = 213 := rfl
  have hcB : pqB.cost = 213 := rfl
  have htr := initKemTrackAtomicE_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := [BV256, .unit]) (.var .zero)
  have hdraw := atomicDraw256_cost (ℓ := ℓ) (Pt := Pt)
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := fig8SmIfaceDF ℓ Pt)
    (Γ := [.unit]) rfl
  dsimp only [simDeliverForgeInitHaltedC]
  generalize initKemTrackAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (.var .zero) = etr at htr ⊢
  dsimp only [Comp.cost, Expr.cost] at htr ⊢
  dsimp only [pqA, pqB] at hc hcA hcB
  rw [hdraw]
  omega

theorem simDeliverForgeFinishHaltedC_cost_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 4 := by
  simp [simDeliverForgeFinishHaltedC, Comp.cost, Expr.cost]

theorem simDeliverForgeRedProgHalted_totalCost_le
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).totalCost q ≤
      ratchetCostBudget q (qep + 1) := by
  unfold simDeliverForgeRedProgHalted
  split_ifs with hℓ
  · have hi := simDeliverForgeInitHaltedC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf := simDeliverForgeFinishHaltedC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hs := dfStepHaltedC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q hℓ
    have hmax : max 1 ((dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).cost + 16) ≤
        199000020 + 100000000 * q + 4096 * bits (qep + 1) := by
      omega
    have htot :
        ({ σ := dfHaltedT ℓ Pt
           init := simDeliverForgeInitHaltedC C K Dh encPt encT decT lam
           handle := dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q
           finish := simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam } :
          CostedReduction _ _ _ (e2eSessionCodec ℓ Pt) _ _ _ _).totalCost q ≤
        5000 + q * (199000020 + 100000000 * q + 4096 * bits (qep + 1)) + 4 := by
      dsimp only [CostedReduction.totalCost]
      have hmul := Nat.mul_le_mul_left q hmax
      omega
    exact htot.trans (session_cost_le_ratchetCostBudget q (qep + 1)
      5000 4 199000020 100000000 4096
      (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact dummyBoolSessionRed_totalCost_le (fig8SmIfaceDF ℓ Pt) rfl .unit q (qep + 1)

private theorem expr_size_le_half_descBits {Γ : List (Ty ASig)} {t : Ty ASig}
    (e : Expr AOps Γ t) :
    e.size ≤ atomicExprDescBits atomicSessionOpDescBits e / 2 := by
  have := two_mul_expr_size_le_atomicExprDescBits atomicSessionOpDescBits e hopAOps; omega

private theorem comp_size_le_half_descBits {Γ : List (Ty ASig)} {t : Ty ASig}
    (c : Comp AOps DFIface Γ t) :
    c.size ≤ atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) c / 2 := by
  have := two_mul_comp_size_le_atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) c hopAOps; omega

private theorem stepKemFailSendPolyC_size_le (q : ℕ) {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512) :
    (stepKemFailSendPolyC q (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).size ≤
      trE.size + qBE.size + rqE.size + bits (q + 1) + 920 := by
  have hop : ∀ (o : _root_.ReductionDsl.AtomicPureOp),
      (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := fun _ => rfl
  have hspqr : ∀ (o : _root_.ReductionDsl.AtomicSpqrKemOp), (AOps).opSize (.inr o) = 0 := fun _ => rfl
  rdsl_ub! using [hop, hspqr, honestExchangeFailsPolyC_size_le, List.length_cons, List.length_nil]

private theorem dfPostSendStateE_size_le_local (idA idB : IdentityKey)
    {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfFullT ℓ Pt)) (s1E : Expr AOps Γ (simMirT ℓ Pt))
    (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ PlainT) (isChallE : Expr AOps Γ .bool)
    (pq'E : Expr AOps Γ (B 32)) (pnE : Expr AOps Γ U32)
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (dfPostSendStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB stE s1E qE m0E isChallE pq'E pnE cE).size ≤
      stE.size + s1E.size + qE.size + m0E.size + isChallE.size + pq'E.size + pnE.size +
        cE.size + 850000 := by
  have hw : ∀ {Δ} (e : Expr AOps Δ _),
      (toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) e).size ≤
        atomicExprDescBits atomicSessionOpDescBits e / 2 + 1000 := fun e => by
    have := expr_size_le_half_descBits (toWireAtomicE (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e)
    have := SimFig8WireSnap.toWireAtomicE_descBits_le (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e; omega
  have hmr : ∀ {Δ} (s : Expr AOps Δ _) (q : Expr AOps Δ _) (r : Expr AOps Δ _) (c : Expr AOps Δ _),
      (mRecordE s q r c).size ≤
        (atomicExprDescBits atomicSessionOpDescBits s + atomicExprDescBits atomicSessionOpDescBits q +
         atomicExprDescBits atomicSessionOpDescBits r + atomicExprDescBits atomicSessionOpDescBits c) / 2 + 2000 :=
    fun s q r c => by
      have := expr_size_le_half_descBits (mRecordE s q r c)
      have := SimFig8State.mRecordE_descBits_le atomicSessionOpDescBits s q r c; omega
  have hks : ∀ {Δ} (k : Expr AOps Δ _),
      (keptSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB k).size ≤
        atomicExprDescBits atomicSessionOpDescBits k / 2 + 825000 := fun k => by
    have := expr_size_le_half_descBits (keptSendAtomicE (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB k)
    have := SimFig8Kept.keptSendAtomicE_descBits_le (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB k; omega
  rdsl_ub! using [hw, hmr, hks]

private theorem dfSendStepHaltedC_size_le (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)}
    (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ PlainT) (chalE : Expr AOps Γ (.opt PlainT))
    (rE : Expr AOps Γ (.opt BV512)) :
    (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      idA idB qep q stHaltedE qE m0E chalE rE).size ≤
      stHaltedE.size + qE.size + m0E.size + chalE.size + rE.size +
        890000 + 8 * bits (q + 1) + 8 * bits (qep + 1) := by
  have _ : bits qep ≤ bits (qep + 1) := bits_mono (Nat.le_succ qep)
  have hmnb : ∀ {Δ} (s : Expr AOps Δ _) (q0 : Expr AOps Δ _),
      (mNoBobEpoch0E s q0).size ≤
        (atomicExprDescBits atomicSessionOpDescBits s + atomicExprDescBits atomicSessionOpDescBits q0) / 2 + 500 :=
    fun s q0 => by
      have := expr_size_le_half_descBits (mNoBobEpoch0E s q0)
      have := SimFig8State.mNoBobEpoch0E_descBits_le atomicSessionOpDescBits s q0; omega
  have hmep : ∀ {Δ} (s : Expr AOps Δ _) (q0 : Expr AOps Δ _) (r0 : Expr AOps Δ _),
      (mEpMgmtE qep s q0 r0).size ≤
        (atomicExprDescBits atomicSessionOpDescBits s + atomicExprDescBits atomicSessionOpDescBits q0 +
         atomicExprDescBits atomicSessionOpDescBits r0) / 2 + 2 * bits qep + 2300 :=
    fun s q0 r0 => by
      have := expr_size_le_half_descBits (mEpMgmtE qep s q0 r0)
      have := SimFig8State.mEpMgmtE_descBits_le atomicSessionOpDescBits qep s q0 r0; omega
  have hmsc : ∀ {Δ} (s : Expr AOps Δ _) (q0 : Expr AOps Δ _),
      (mSafeChE s q0).size ≤
        atomicExprDescBits atomicSessionOpDescBits s + atomicExprDescBits atomicSessionOpDescBits q0 / 2 + 200 :=
    fun s q0 => by
      have := expr_size_le_half_descBits (mSafeChE s q0)
      have := SimFig8State.mSafeChE_descBits_le atomicSessionOpDescBits s q0; omega
  have hpub : ∀ {Δ} (inp : Expr AOps Δ _),
      (mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) DFIface inp).size ≤
        atomicExprDescBits atomicSessionOpDescBits inp / 2 + 13500 := fun inp => by
    have := comp_size_le_half_descBits (mkPubAtomicC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) DFIface inp)
    have := SimFig8WireSnap.mkPubAtomicC_descBits_le (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) DFIface (fun _ => 8) (fun _ => 8) inp; omega
  have hab : ∀ {Δ}, atomicExprDescBits atomicSessionOpDescBits
        (optBytesLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)
          (paramsV1 C K idA idB).addrAB) ≤ 1100 := fun {Δ} =>
    SimFig8WireSnap.optBytesLitE_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ) (paramsV1 C K idA idB).addrAB
      (fun v hv => Nat.le_trans (SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B v hv) (by omega))
  have hop : ∀ (o : _root_.ReductionDsl.AtomicPureOp),
      (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := fun _ => rfl
  rdsl_ub! using [hop, hmnb, hmep, hmsc, stepKemFailSendPolyC_size_le, hpub, hab,
      dfPostSendStateE_size_le_local]

private theorem dfStepHaltedC_size_le (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).size ≤
      2 ^ 21 + 3800 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ : bits (qep + 1) ≤ bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    bits_mono (Nat.le_add_left _ _)
  have _ : bits (q + 1) ≤ bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
    have := ratchetCostBudget_pos q (qep + 1); exact bits_mono (by omega)
  have _ : bits q ≤ bits (q + 1) := bits_mono (Nat.le_succ q)
  have hfnd : ∀ {Δ} (h0 : Expr AOps Δ _) (q0 : Expr AOps Δ _) (w0 : Expr AOps Δ _),
      (findRevHonestIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q h0 q0 w0).size ≤
        (atomicExprDescBits atomicSessionOpDescBits h0 + atomicExprDescBits atomicSessionOpDescBits q0 +
         atomicExprDescBits atomicSessionOpDescBits w0) / 2 + 4 * bits q + 1000 :=
    fun h0 q0 w0 => by
      have := expr_size_le_half_descBits (findRevHonestIdxE (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q h0 q0 w0)
      have := findRevHonestIdxE_descBits_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q h0 q0 w0; omega
  have hr : (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).size ≤
      2 ^ 20 + 2600 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
    have := comp_size_le_half_descBits (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q)
    have := dfRecvHookC_descBits_le (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q hℓ; omega
  have hdel : ∀ {Δ} (a : Expr AOps Δ _) (b : Expr AOps Δ _) (c : Expr AOps Δ _) (d : Expr AOps Δ _),
      (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q a b c d).size ≤
        (atomicExprDescBits atomicSessionOpDescBits a + atomicExprDescBits atomicSessionOpDescBits b +
         atomicExprDescBits atomicSessionOpDescBits c + atomicExprDescBits atomicSessionOpDescBits d) / 2 +
        20 * bits (q + 1) + 20000 :=
    fun a b c d => by
      have := expr_size_le_half_descBits (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q a b c d)
      have := kemOnDeliverPostAtomicE_descBits_le (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q a b c d; omega
  have hcorr : ∀ {Δ} (s : Expr AOps Δ _) (q0 : Expr AOps Δ _),
      ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).corrC s q0).size ≤
        4 * (atomicExprDescBits atomicSessionOpDescBits s + atomicExprDescBits atomicSessionOpDescBits q0) +
        2 ^ 17 + 512 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    fun s q0 => by
      have := comp_size_le_half_descBits ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).corrC s q0)
      have := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_d hℓ s q0; omega
  rdsl_ub! using [dfSendStepHaltedC_size_le, hfnd, hr, hdel, hcorr, Comp.renameM_size]

theorem simDeliverForgeInitHaltedC_size_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).size ≤ 2000 := by
  dsimp only [simDeliverForgeInitHaltedC, atomicDraw256, initSimCE, SimFig8LoopAndCost.initSimMirE,
    SimFig8LoopAndCost.keptUnknownE, initKemTrackAtomicE, KemFailRedInit.initV1BraidStAtomicE,
    SimFig8State.eLet, sessPureOp, sessSpqrKemOp]
  simp only [Comp.size, Expr.size, hb0_bits]
  dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops, _root_.ReductionDsl.atomicFsOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.atomicSpqrKemOps,
    Ops.sum, Sum.elim, _root_.ReductionDsl.AtomicPureOp.opSize,
    List.length_cons, List.length_nil]
  omega

theorem simDeliverForgeFinishHaltedC_size_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).size ≤ 10 := by
  simp [simDeliverForgeFinishHaltedC, Comp.size, Expr.size]

theorem simDeliverForgeRedProgHalted_size_le
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hqep : qep ≤ q + 10) :
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q (qep + 1)) := by
  unfold simDeliverForgeRedProgHalted
  split_ifs with hℓ
  · set B := ratchetCostBudget q (qep + 1)
    have hBpos : 16777216 * (q + 1) ≤ B := ratchetCostBudget_pos q (qep + 1)
    have hsum : B + (qep + 1) ≤ 2 * B := by omega
    have hbits : bits (B + (qep + 1)) ≤ 2 + bits B := by
      have hm1 := bits_mono hsum
      have hm2 := bits_mul_le 2 B
      rw [hb2_bits] at hm2
      exact hm1.trans hm2
    have hi := simDeliverForgeInitHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf := simDeliverForgeFinishHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hs := dfStepHaltedC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q hℓ
    change (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).size ≤
      2 ^ 21 + 3800 * bits (B + (qep + 1)) at hs
    have hred : 2 ^ 21 + 2000 + 10 + 3800 * 2 ≤ reductionSizeBudget := by decide
    dsimp only [CostedReduction.size]
    omega
  · have hd := dummyBoolSessionRed_size_le
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fig8SmIfaceDF ℓ Pt) .unit
    omega

/-- Proves `GRedBounded` for `simDeliverForgeRedProgHalted` under `hqep : qep ≤ q + 10`. -/
theorem simDeliverForgeRedProgHalted_gRedBounded
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1)) :=
  gRedBounded_of_bounds _ (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1))
    (simDeliverForgeRedProgHalted_totalCost_le C K idA idB Dh encPt encT decT lam qep q)
    (simDeliverForgeRedProgHalted_size_le C K idA idB Dh encPt encT decT lam qep q hqep)
    (simDeliverForgeRedProgHalted_totalQueries_le C K idA idB Dh encPt encT decT lam qep q)
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.fig8SmIfaceDF_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)

end

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
