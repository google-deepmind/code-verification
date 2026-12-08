/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeCKA -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECell -- proof-setup: allow-public-import

/-!
# Cell-Game `simulateQ` Coupling for `simDeliverForgeClampSan`

Proves that `simDeliverForgeClampSan` agrees with `simDeliverForgeClamp` inside
`runBaseDFCellTPaper` whenever the adversary makes at most `q` game queries and the truncation
parameters satisfy `25000 * q ≤ T`, `25001 * q + 25000 ≤ Kc`, and `25000 * q ≤ Bsk`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame

open OracleSpec OracleComp
open _root_.ReductionDsl (isGameQuery)
open _root_.CryptoGames (Party SMScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet (RootKey)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lFS lFig8 ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8St SimFig8C GhostChain SimState
  initSim pushChain inReceiveOnlyEpoch mkPub simParseRecvC onAcceptPure onAnswerPure scPostSendPure
  evalCKClamp semDrawSendCoins semSendHook semFwdAnswerHook semResyncHook semFwdEvictHook
  semFwdHook semRecvHook semCorrHookDedup semHandleHookDedup deliverForgeSemHook
  simDeliverForgeOracle simDeliverForgeOracleDedup simDeliverForgeClamp
  makesAtMostQueries_iff_isGameQuery stateT_lift_run)
open _root_.CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.SM (GameState Config Pos RecvResult partyEnc noBobSendInEpoch0
  noAliceCorrWhileAliceBelowEpoch10 initState transmitImpl deliverImpl)
open _root_.CryptoGames.SM.Thm1 (Mirror)
open _root_.CryptoGames.SM.Construction.DeliverForge (sameHdrScheme challSimDF'Paper specDF
  AdversaryDF AdversaryCompDF simImplDF'Paper simOraclesDF'Paper simTransmitDF'Paper
  simChallDF'Paper simDeliverDF simInjectDF simCorrDFPaper simDeliverForgeDF simCoinsDF
  transmitQueryDF challQueryDF deliverQueryDF injectQueryDF corrQueryDF deliverForgeQuery
  corrImplShiftedPaper afterCorrShifted)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params
  SignalMessageProtoCodec)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement (sameWireFig8)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSession.HeadlineV1 (cellDelta cellShift cellTrivialT
  injectImplCellT deliverForgeBaseImplCellT oracleImplCellTPaper oracleImplBaseDFCellTPaper
  fullImplBaseDFCellTPaper runBaseDFCellTPaper)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame (SkippedLenLe KeptInv
  keptInv_unknown keptInv_ofSt keptInv_send keptInv_recv fig8PartyInv_send fig8PartyInv_receive
  lFig8_send_vS_and_idx lFig8_receive_vS_and_idx GameSanInv gameSanInv_init gameSanInv_deliverImpl)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (simParseRecvC_tryFrom_and_idx
  evalCKClamp_index_le simulateQ_runner_eq_of_inv SanInv sanInv_init SanRunner
  semSendHook_sanInv_gen semRecvHook_sanInv_gen semCorrHookDedup_sanInv_gen)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (simDeliverForgeOracleSan
  simDeliverForgeClampSan)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
  (simDeliverForgeOracleSan_inr_inl_eq simDeliverForgeOracleSan_inr_inr_eq_of_support
   run'_simulateQ_simDeliverForgeOracleDedup_eq_public)

abbrev CellState (Pt : Type) (ℓ : ℕ) :=
  Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) ×
    GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)

section CellSetup

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
  (qep : ℕ) (tL : Option ℕ) (tStar : ℕ)

@[expose] def cellImplDF : QueryImpl
    (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
    (StateT (CellState Pt ℓ) ProbComp) := fun q s => do
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB)
    25000 lam
  let ((a, mir'), gs') ←
    (simulateQ (fullImplBaseDFCellTPaper fig (qep + 1) tL tStar sameHdrScheme (Config.auth tStar))
      ((simImplDF'Paper (2 + 1) (qep + 1) q).run s.1)).run s.2
  return (a, (mir', gs'))

theorem cellImplDF_run
    (q : (unifSpec +
      specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Domain)
    (mir : Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt))
    (gs : GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)) :
    (cellImplDF P Dh encPt encT lam qep tL tStar q).run (mir, gs) =
      (do
        let fig := lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
        let ((a, mir'), gs') ←
          (simulateQ
            (fullImplBaseDFCellTPaper fig (qep + 1) tL tStar sameHdrScheme (Config.auth tStar))
            ((simImplDF'Paper (2 + 1) (qep + 1) q).run mir)).run gs
        return (a, (mir', gs'))) := rfl

@[expose] def runCellDF {α : Type}
    (oa : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt) α)
    (ms₀ : CellState Pt ℓ) : ProbComp (α × CellState Pt ℓ) :=
  (simulateQ (cellImplDF P Dh encPt encT lam qep tL tStar) oa).run ms₀

theorem cellImplDF_inl (n : unifSpec.Domain) (s : CellState Pt ℓ) :
    cellImplDF P Dh encPt encT lam qep tL tStar (.inl n) s =
      (query (spec := unifSpec) n >>= fun r => pure (r, s)) := by
  rcases s with ⟨mir, gs⟩; unfold cellImplDF simImplDF'Paper simCoinsDF fullImplBaseDFCellTPaper; simp

theorem cellImplDF_liftM_probComp {α : Type} (p : ProbComp α) (s₀ : CellState Pt ℓ) :
    (simulateQ (cellImplDF P Dh encPt encT lam qep tL tStar)
      (liftM p : AdversaryCompDF
        (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)).run s₀ =
      (p >>= fun a => pure (a, s₀)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t mx ih =>
    change (simulateQ (cellImplDF P Dh encPt encT lam qep tL tStar)
      (query (spec := unifSpec +
        specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
        (.inl t) >>= fun u => liftM (mx u))).run s₀ =
      ((query (spec := unifSpec) t >>= mx) >>= fun a => pure (a, s₀))
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    change (cellImplDF P Dh encPt encT lam qep tL tStar (.inl t) s₀ >>=
      fun ⟨u, s₁⟩ => (simulateQ (cellImplDF P Dh encPt encT lam qep tL tStar)
        (liftM (mx u))).run s₁) = _
    rw [cellImplDF_inl]; simp only [bind_assoc, pure_bind]; exact bind_congr fun u => ih u

private theorem simulateQ_fullImplBaseDFCellTPaper_simImplDF'Paper_eq_runCellDF {α : Type}
    (oa : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt) α)
    (mir : Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt))
    (gs : GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    (simulateQ (fullImplBaseDFCellTPaper fig (qep + 1) tL tStar sameHdrScheme (Config.auth tStar))
      ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run mir)).run gs =
    (runCellDF P Dh encPt encT lam qep tL tStar oa (mir, gs) >>=
      fun ⟨a, mir', gs'⟩ => pure ((a, mir'), gs')) := by
  dsimp only [runCellDF]
  induction oa using OracleComp.inductionOn generalizing mir gs with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind q u ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
      MonadLift.monadLift]
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind, cellImplDF_run]
    simp only [bind_assoc, pure_bind]; exact bind_congr fun ⟨⟨a, mir'⟩, gs'⟩ => ih a mir' gs'

theorem runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF
    (oa : AdversaryDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    runBaseDFCellTPaper fig (qep + 1) tL tStar sameHdrScheme (Config.auth tStar) false
      (challSimDF'Paper (2 + 1) (qep + 1) oa) =
    (do
      let k ← ($ᵗ (RootKey × BitVec 256) : ProbComp (RootKey × BitVec 256))
      let b ← ($ᵗ Bool : ProbComp Bool)
      let (u, _, gs') ← runCellDF P Dh encPt encT lam qep tL tStar oa
        ({ st := fun _ => (), b := b }, initState fig k false)
      return (u, gs')) := by
  dsimp only [runBaseDFCellTPaper, challSimDF'Paper]; refine bind_congr fun k => ?_
  rw [simulateQ_bind]
  change (StateT.lift ($ᵗ Bool : ProbComp Bool) >>= fun b =>
    simulateQ _ ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run'
      { st := fun _ => (), b := b })).run _ = _
  simp only [StateT.run_bind, stateT_lift_run, StateT.run'_eq, map_eq_bind_pure_comp,
    Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  rw [simulateQ_fullImplBaseDFCellTPaper_simImplDF'Paper_eq_runCellDF]
  simp only [bind_assoc, pure_bind]

end CellSetup

private theorem epMgmt_st_eq {St Msg C : Type}
    {gs s₁ : GameState St Msg C} {Δ qep : ℕ} {Q : Party} {bad : Bool}
    (h : gs.epMgmt Δ qep Q bad = some s₁) : s₁.st = gs.st := by
  unfold GameState.epMgmt at h
  split_ifs at h <;> injection h with h <;> subst h <;> rfl

private theorem stateT_liftProb_run {σ α : Type} (p : ProbComp α) (s : σ) :
    (liftM p : StateT σ ProbComp α).run s = (p >>= fun a => pure (a, s)) := rfl

section BaseCellInv

variable {Pt : Type} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
  {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {lam : Pt} {q m qep : ℕ} {tL : Option ℕ} {tStar : ℕ}

private theorem gameSanInv_transmitImpl_delta [DecidableEq Pt] [Zero Pt] {Δ : ℕ}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {msg : LibsignalMsgPublicPart × Plain ℓ} {rc : Option (BitVec 256)}
    {res : Option (Fig8C Pt)} (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((transmitImpl
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) Δ (qep + 1) (Q, msg, rc)).run gs)) :
    GameSanInv q m gs' ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold transmitImpl at hmem
  by_cases hw : gs.win = true
  · simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ hc => nomatch hc⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      stateT_liftProb_run, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
    obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
    rcases hep : gs.epMgmt Δ (qep + 1) Q bad with _ | s₁ <;>
      simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    · rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ hc => nomatch hc⟩
    · rcases hmem with ⟨rfl, rfl⟩
      have hst := epMgmt_st_eq hep; have hm1 : m + 1 ≤ q := hInv.hm
      have hsub : (q - (m + 1)) + 1 = q - m := by omega
      have hvsQ : ∀ vs, (s₁.st Q).vS = some vs → vs.lastIndex ≤ q - (m + 1) := by
        rw [hst]; exact hInv.hvs Q
      have hsend := lFig8_send_vS_and_idx (Dh := Dh) (encPt := encPt) (C := C) (codec := codec)
        (ℓ := ℓ) (encT := encT) (idOf := idOf) (lam := lam) hvsQ msg coins
      refine ⟨{ hm := hInv0.hm, hparty := fun R => ?_, hvs := fun R vs hv => ?_ },
        fun _ hc => Option.some.inj hc ▸ hsend.2.trans_eq hsub⟩
      · dsimp only [GameState.record]; by_cases hR : R = Q
        · subst hR; simp only [Function.update_self]
          exact (fig8PartyInv_send (hst ▸ hInv.hparty R) msg coins).mono
            (Nat.mul_le_mul_left 25000 (by omega))
        · simp only [Function.update_of_ne hR, hst]; exact hInv0.hparty R
      · dsimp only [GameState.record] at hv; by_cases hR : R = Q
        · subst hR; simp only [Function.update_self] at hv; exact (hsend.1 vs hv).trans_eq hsub
        · simp only [Function.update_of_ne hR, hst] at hv; exact hInv0.hvs R vs hv

private theorem gameSanInv_accept_cell [Zero Pt]
    {gs : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {c : Fig8C Pt} {st' : Fig8St Pt} {t i : ℕ}
    {pm : LibsignalMsgPublicPart × Plain ℓ} (pos : Pos) (hInv : GameSanInv q (m + 1) gs)
    (hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c =
      some (st', t, i, pm)) :
    GameSanInv q m (gs.accept Q st' pos) ∧ i = c.2.1 := by
  have hm1 : m + 1 ≤ q := hInv.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  obtain ⟨hvS_eq, hi_eq⟩ := lFig8_receive_vS_and_idx hrcv
  refine ⟨{ hm := hInv0.hm, hparty := fun R => ?_, hvs := fun R vs hv => ?_ }, hi_eq⟩
  · dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self]
      exact (fig8PartyInv_receive (hInv.hparty R) hrcv).mono (by omega)
    · simp only [Function.update_of_ne hR]; exact hInv0.hparty R
  · dsimp only [GameState.accept, GameState.delete] at hv; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self, hvS_eq] at hv; exact hInv0.hvs R vs hv
    · simp only [Function.update_of_ne hR] at hv; exact hInv0.hvs R vs hv

private theorem gameSanInv_injectImplCellT [DecidableEq Pt] [Zero Pt]
    {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {c : Fig8C Pt} {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((injectImplCellT
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) qep tL tStar cfg (Q, c)).run gs)) :
    GameSanInv q m gs' ∧ ∀ t i pm, res = some (.accepted t i pm) → i = c.2.1 := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold injectImplCellT at hmem
  by_cases hw : (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj (cellDelta tL tStar))) = true
  · simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c with
      _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
    · by_cases hqep : qep + 1 < t'
      · simp only [hqep, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
      · simp only [hqep, ↓reduceIte] at hmem
        obtain ⟨hacc, hi_eq⟩ := gameSanInv_accept_cell ⟨Q.other, t', i'⟩ hInv hrcv
        by_cases htriv : cellTrivialT tL tStar gs ⟨Q.other, t', i'⟩ = true
        · simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
            pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨hacc, fun _ _ _ hc => by
            injection hc with hc; injection hc with _ hi _; exact hi.symm.trans hi_eq⟩
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmem
          split_ifs at hmem <;>
            simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem <;>
            (rcases hmem with ⟨rfl, rfl⟩;
             exact ⟨⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩, fun _ _ _ hc => nomatch hc⟩)

private theorem gameSanInv_deliverForgeBaseImplCellT [DecidableEq Pt] [Zero Pt]
    {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {c c' : Fig8C Pt} {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((deliverForgeBaseImplCellT
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) qep tL tStar
      sameHdrScheme cfg (Q, c, c')).run gs)) :
    GameSanInv q m gs' := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold deliverForgeBaseImplCellT at hmem
  by_cases hw : gs.win = true
  · simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hInv0
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases htr : gs.inTransit Q.other c with _ | r <;> simp only [htr] at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩; exact hInv0
    · by_cases hcnd : ((gs.inTransit Q.other c').isSome || gs.comp.contains r.pos ||
          !(sameHdrScheme c c')) = true
      · simp only [hcnd, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; exact hInv0
      · simp only [hcnd, Bool.false_eq_true, ↓reduceIte] at hmem
        rcases hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c' with
          _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩; exact hInv0
        · by_cases hqep : (decide (qep + 1 < t') || t' != r.pos.epoch) = true
          · simp only [hqep, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩; exact hInv0
          · simp only [hqep, Bool.false_eq_true, ↓reduceIte] at hmem
            by_cases htriv : cellTrivialT tL tStar gs ⟨Q.other, t', i'⟩ = true
            · simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
                pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rcases hmem with ⟨_, rfl⟩; exact (gameSanInv_accept_cell ⟨Q.other, t', i'⟩ hInv hrcv).1
            · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmem
              split_ifs at hmem <;>
                simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem <;>
                (rcases hmem with ⟨_, rfl⟩; exact ⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩)

end BaseCellInv

private theorem gameSanInv_corrImplShiftedPaper {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} {q m l : ℕ}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {res : Option (Fig8St Pt)}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support
      ((corrImplShiftedPaper (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (C := Fig8C Pt) l Q).run gs)) :
    GameSanInv q m gs' ∧ ∀ fig8st, res = some fig8st → fig8st = gs.st Q := by
  have hInv0 := hInv.mono (Nat.le_succ m)
  unfold corrImplShiftedPaper at hmem
  by_cases hw : (gs.win || !(gs.corrAllowedPaper Q)) = true
  · simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ hc => nomatch hc⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hst : (afterCorrShifted l gs Q).st = gs.st := by
      unfold afterCorrShifted; split_ifs <;> rfl
    exact ⟨⟨hInv0.hm, fun R => hst ▸ hInv0.hparty R, fun R => hst ▸ hInv0.hvs R⟩,
      fun _ hc => (Option.some.inj hc).symm⟩

section CellHookInv

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC]
  {ℓ q m qep : ℕ} {tL : Option ℕ} {tStar : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

omit [SampleableType PQC] in
private theorem runCellDF_inr_bind_mem {β : Type}
    (q₀ : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt)).Domain)
    (f : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt)).Range q₀ → β)
    (ms ms' : CellState Pt ℓ) {b : β}
    (hy : (b, ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      (query (spec := unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (SimFig8C Pt)) (.inr q₀) >>= fun r => pure (f r)) ms)) :
    ∃ r, b = f r ∧ ((r, ms'.1), ms'.2) ∈ support ((simulateQ
      (fullImplBaseDFCellTPaper (lFig8 Dh encPt P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000 lam)
        (qep + 1) tL tStar sameHdrScheme (Config.auth tStar))
      ((simOraclesDF'Paper (2 + 1) (qep + 1) q₀).run ms.1)).run ms.2) := by
  rcases ms with ⟨mir, gs⟩; rcases ms' with ⟨mir', gs'⟩
  dsimp only [runCellDF] at hy
  simp only [query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_bind,
    simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hy
  obtain ⟨⟨r, mir₂, gs₂⟩, hmem, rfl, rfl, rfl⟩ := hy
  rw [cellImplDF_run] at hmem
  simp only [simImplDF'Paper, QueryImpl.add_apply_inr, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  obtain ⟨⟨⟨r', mir'⟩, gs'⟩, hmem, rfl, rfl, rfl⟩ := hmem
  exact ⟨r, rfl, hmem⟩

theorem runCellDF_onTr_inv (Q : Party) (msg : LibsignalMsgPublicPart × Plain ℓ)
    (rc : Option (BitVec 256)) (ex ex' : List (Fig8C Pt)) (ms ms' : CellState Pt ℓ)
    (res : Option (Fig8C Pt)) (hInv : GameSanInv q (m + 1) ms.2)
    (hy : ((res, ex'), ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onTr Q msg rc ex) ms)) :
    GameSanInv q m ms'.2 ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  dsimp only [deliverForgeSemHook, transmitQueryDF] at hy
  obtain ⟨res₂, hbf, hmem⟩ := runCellDF_inr_bind_mem P Dh encPt encT lam _ _ ms ms' hy
  rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl] at hmem
  unfold simTransmitDF'Paper transmitQueryDF
    fullImplBaseDFCellTPaper oracleImplBaseDFCellTPaper oracleImplCellTPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
  have hgs : res = res₁ ∧ ms'.2 = gs₁ := by
    rcases res₁ with _ | c
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h2; exact ⟨h2.1.1, h2.2⟩
    · rcases hep : ms.1.epMgmt (2 + 1) (qep + 1) Q false with _ | s₁ <;>
        simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure,
          pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;>
        exact ⟨h2.1.1, h2.2⟩
  rw [hgs.1, hgs.2]; exact gameSanInv_transmitImpl_delta hInv hbase

theorem runCellDF_onCh_inv (Q : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ)
    (rc : Option (BitVec 256)) (ex ex' : List (Fig8C Pt)) (ms ms' : CellState Pt ℓ)
    (res : Option (Fig8C Pt)) (hInv : GameSanInv q (m + 1) ms.2)
    (hy : ((res, ex'), ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onCh Q m₀ m₁ rc ex) ms)) :
    GameSanInv q m ms'.2 ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  dsimp only [deliverForgeSemHook, challQueryDF] at hy
  obtain ⟨res₂, hbf, hmem⟩ := runCellDF_inr_bind_mem P Dh encPt encT lam _ _ ms ms' hy
  rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  unfold simChallDF'Paper transmitQueryDF
    fullImplBaseDFCellTPaper oracleImplBaseDFCellTPaper oracleImplCellTPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  rcases hep : ms.1.epMgmt (2 + 1) (qep + 1) Q false with _ | s₁ <;> simp only [hep] at hmem
  · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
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
      have hgs : res = res₁ ∧ ms'.2 = gs₁ := by
        rcases res₁ with _ | c <;>
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
            support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;>
          exact ⟨h2.1.1, h2.2⟩
      rw [hgs.1, hgs.2]; exact gameSanInv_transmitImpl_delta hInv hbase

theorem runCellDF_onDl_inv (Q : Party) (c : Fig8C Pt) (ex ex' : List (Fig8C Pt))
    (ms ms' : CellState Pt ℓ) (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)))
    (hInv : GameSanInv q (m + 1) ms.2)
    (hy : ((res, ex'), ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onDl Q c ex) ms)) :
    GameSanInv q m ms'.2 ∧ ∀ t i pm, res = some (.accepted t i pm) → i = c.2.1 := by
  dsimp only [deliverForgeSemHook, deliverQueryDF] at hy
  obtain ⟨res₂, hbf, hmem⟩ := runCellDF_inr_bind_mem P Dh encPt encT lam _ _ ms ms' hy
  rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  unfold simDeliverDF deliverQueryDF
    fullImplBaseDFCellTPaper oracleImplBaseDFCellTPaper oracleImplCellTPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
  obtain ⟨hfg', hacc⟩ := gameSanInv_deliverImpl hInv hbase
  have hgs : ms'.2 = gs₁ ∧ (∀ t i pm, res = some (.accepted t i pm) →
      ∃ pm', res₁ = some (.accepted t i pm')) := by
    rcases res₁ with _ | (_ | ⟨t', i', pm'⟩)
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h2; exact ⟨h2.2, fun _ _ _ hc => by rw [h2.1.1] at hc; cases hc⟩
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h2; exact ⟨h2.2, fun _ _ _ hc => by rw [h2.1.1] at hc; cases hc⟩
    · rcases htr : ms.1.inTransit Q.other c with _ | r <;>
        simp only [htr, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure,
          pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;>
        exact ⟨h2.2, fun t i pm hc => by rw [h2.1.1] at hc; cases hc; exact ⟨pm', rfl⟩⟩
  rw [hgs.1]; exact ⟨hfg', fun t i pm hc => by obtain ⟨pm', h1⟩ := hgs.2 t i pm hc; exact hacc t i pm' h1⟩

theorem runCellDF_onIj_inv (Q : Party) (c : Fig8C Pt) (ex ex' : List (Fig8C Pt))
    (ms ms' : CellState Pt ℓ) (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)))
    (hInv : GameSanInv q (m + 1) ms.2)
    (hy : ((res, ex'), ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onIj Q c ex) ms)) :
    GameSanInv q m ms'.2 ∧ ∀ t i pm, res = some (.accepted t i pm) → i = c.2.1 := by
  dsimp only [deliverForgeSemHook, injectQueryDF] at hy
  obtain ⟨res₂, hbf, hmem⟩ := runCellDF_inr_bind_mem P Dh encPt encT lam _ _ ms ms' hy
  rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  unfold simInjectDF injectQueryDF
    fullImplBaseDFCellTPaper oracleImplBaseDFCellTPaper oracleImplCellTPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inl,
    QueryImpl.add_apply_inr, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
  have hgs : res = res₁ ∧ ms'.2 = gs₁ := by
    rcases res₁ with _ | (_ | ⟨t', i', pm'⟩) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;>
      exact ⟨h2.1.1, h2.2⟩
  rw [hgs.1, hgs.2]; exact gameSanInv_injectImplCellT hInv hbase

theorem runCellDF_onCr_inv (Q : Party) (ex ex' : List (Fig8C Pt))
    (ms ms' : CellState Pt ℓ) (res : Option (Fig8St Pt)) (hInv : GameSanInv q (m + 1) ms.2)
    (hy : ((res, ex'), ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onCr Q ex) ms)) :
    GameSanInv q m ms'.2 ∧ ∀ fig8st, res = some fig8st → fig8st = ms.2.st Q := by
  dsimp only [deliverForgeSemHook, corrQueryDF] at hy
  obtain ⟨res₂, hbf, hmem⟩ := runCellDF_inr_bind_mem P Dh encPt encT lam _ _ ms ms' hy
  rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  unfold simCorrDFPaper corrQueryDF
    fullImplBaseDFCellTPaper oracleImplBaseDFCellTPaper oracleImplCellTPaper at hmem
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
    have hgs : res = res₁ ∧ ms'.2 = gs₁ := by
      rcases res₁ with _ | st' <;>
        simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;>
        exact ⟨h2.1.1, h2.2⟩
    rw [hgs.1, hgs.2]; exact gameSanInv_corrImplShiftedPaper hInv hbase

theorem runCellDF_onProbe_inv (Q : Party) (c' : Fig8C Pt) (ex ex' : List (Fig8C Pt))
    (ms ms' : CellState Pt ℓ) (hInv : GameSanInv q (m + 1) ms.2)
    (hy : (ex', ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onProbe Q c' ex) ms)) :
    GameSanInv q m ms'.2 := by
  dsimp only [deliverForgeSemHook] at hy
  rcases hfind : ex.find? (fun c => sameWireFig8 c c') with _ | c <;> simp only [hfind] at hy
  · simp only [runCellDF, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hy
    rcases hy with ⟨_, rfl⟩; exact hInv.mono (Nat.le_succ m)
  · dsimp only [deliverForgeQuery] at hy
    obtain ⟨_, -, hmem⟩ := runCellDF_inr_bind_mem P Dh encPt encT lam _ _ ms ms' hy
    simp only [simOraclesDF'Paper, QueryImpl.add_apply_inr] at hmem
    unfold simDeliverForgeDF deliverForgeQuery
      fullImplBaseDFCellTPaper oracleImplBaseDFCellTPaper oracleImplCellTPaper at hmem
    simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inr,
      pure_bind, bind_assoc, mem_support_bind_iff] at hmem
    obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := hmem
    have hgs : ms'.2 = gs₁ := by
      rcases res₁ with _ | (_ | ⟨t', i', pm'⟩) <;>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;>
        exact h2.2
    rw [hgs]; exact gameSanInv_deliverForgeBaseImplCellT hInv hbase

end CellHookInv

section HookSanInv

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC]
  {ℓ q m qep : ℕ} {tL : Option ℕ} {tStar : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

theorem runCellDF_transmitQueryDF_inv (Q : Party) (msg : LibsignalMsgPublicPart × Plain ℓ)
    (rc : Option (BitVec 256)) (ms ms' : CellState Pt ℓ) (res : Option (Fig8C Pt))
    (hInv : GameSanInv q (m + 1) ms.2)
    (hy : (res, ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar (transmitQueryDF Q msg rc) ms)) :
    GameSanInv q m ms'.2 ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  refine runCellDF_onTr_inv (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam Q msg rc []
    (match res with | none => [] | some c => [c]) ms ms' res hInv ?_
  dsimp only [deliverForgeSemHook, runCellDF]
  simp only [simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
  exact ⟨(res, ms'), hy, by cases res <;> rfl⟩

theorem runCellDF_challQueryDF_inv (Q : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ)
    (rc : Option (BitVec 256)) (ms ms' : CellState Pt ℓ) (res : Option (Fig8C Pt))
    (hInv : GameSanInv q (m + 1) ms.2)
    (hy : (res, ms') ∈ support (runCellDF P Dh encPt encT lam qep tL tStar (challQueryDF Q m₀ m₁ rc) ms)) :
    GameSanInv q m ms'.2 ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  refine runCellDF_onCh_inv (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam Q m₀ m₁ rc []
    (match res with | none => [] | some c => [c]) ms ms' res hInv ?_
  dsimp only [deliverForgeSemHook, runCellDF]
  simp only [simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
  exact ⟨(res, ms'), hy, by cases res <;> rfl⟩

theorem cellSanRunner :
    SanRunner (St := CellState Pt ℓ) (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) q
      (cellImplDF P Dh encPt encT lam qep tL tStar) Prod.snd where
  hSamplePqc k st _ hx := by
    simp only [deliverForgeSemHook, simulateQ_bind, StateT.run_bind, cellImplDF_liftM_probComp,
      bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rq, -, hx⟩ := hx; exact ⟨rq, hx⟩
  hSampleBv256 k st _ hx := by
    simp only [deliverForgeSemHook, simulateQ_bind, StateT.run_bind, cellImplDF_liftM_probComp,
      bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rc, -, hx⟩ := hx; exact ⟨rc, hx⟩
  hSendCoins hx := by
    dsimp only [deliverForgeSemHook] at hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    exact congrArg Prod.snd hx
  hTr hg hx := runCellDF_onTr_inv P Dh encPt encT lam _ _ _ _ _ _ _ _ hg hx
  hCh hg hx := runCellDF_onCh_inv P Dh encPt encT lam _ _ _ _ _ _ _ _ _ hg hx
  hDl hg hx := runCellDF_onDl_inv P Dh encPt encT lam _ _ _ _ _ _ _ hg hx
  hIj hg hx := runCellDF_onIj_inv P Dh encPt encT lam _ _ _ _ _ _ _ hg hx
  hCr hg hx := runCellDF_onCr_inv P Dh encPt encT lam _ _ _ _ _ _ hg hx
  hProbe hg hx := runCellDF_onProbe_inv P Dh encPt encT lam _ _ _ _ _ _ hg hx

private theorem simDeliverForgeOracleDedup_step_dfSanInv
    (decT : PublicKey → Option Pt) (B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : CellState Pt ℓ)
    (hInv : SanInv q (m + 1) sC ms.2) :
    ∀ x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
        ((simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B (.inr t)).run (sC, ex)) ms),
      SanInv q m x.1.2.1 x.2.2 := by
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact semSendHook_sanInv_gen (cellSanRunner (q := q) (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam) P Dh encPt encT lam sC ex ms Q m₀ none r hInv
  · exact semSendHook_sanInv_gen (cellSanRunner (q := q) (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam) P Dh encPt encT lam sC ex ms Q m₀ (some m₁) r hInv
  · have hstep : ((simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B
        (.inr (.inl (.inl (.inr (Q, w)))))).run (sC, ex)) =
      semRecvHook P Dh encPt encT decT lam
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w true := by
      dsimp only [simDeliverForgeOracleDedup, StateT.run, StateT.mk, semHandleHookDedup]
      have hpost : (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onDeliverPost =
          fun _ _ _ ex' => pure ex' := rfl
      rw [hpost]; simp only [pure_bind, Prod.mk.eta, bind_pure]
    rw [hstep]
    exact semRecvHook_sanInv_gen (cellSanRunner (q := q) (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam) P Dh encPt encT decT lam sC ex ms Q w true hInv
  · exact semRecvHook_sanInv_gen (cellSanRunner (q := q) (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam) P Dh encPt encT decT lam sC ex ms Q w false hInv
  · exact semCorrHookDedup_sanInv_gen (cellSanRunner (q := q) (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam) P Dh encT sC ex ms Q hInv

omit [SampleableType PQC] in
private theorem simulateQ_runCellDF_eq_of_inv
    (O₁ O₂ : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)
      (StateT (LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt))
        (AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))))
    (hinl₁ : ∀ n, O₁ (.inl n) = StateT.lift (query (spec := unifSpec +
      specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (hinl₂ : ∀ n, O₂ (.inl n) = StateT.lift (query (spec := unifSpec +
      specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (hstepEq : ∀ m' t sC ex ms, SanInv q (m' + 1) sC ms.2 →
      runCellDF P Dh encPt encT lam qep tL tStar ((O₁ (.inr t)).run (sC, ex)) ms =
        runCellDF P Dh encPt encT lam qep tL tStar ((O₂ (.inr t)).run (sC, ex)) ms)
    (hstepInv : ∀ m' t sC ex ms, SanInv q (m' + 1) sC ms.2 →
      ∀ x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar ((O₂ (.inr t)).run (sC, ex)) ms),
        SanInv q m' x.1.2.1 x.2.2)
    {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : CellState Pt ℓ)
    (hInv : SanInv q m sC ms.2) :
    runCellDF P Dh encPt encT lam qep tL tStar ((simulateQ O₁ oa).run (sC, ex)) ms =
      runCellDF P Dh encPt encT lam qep tL tStar ((simulateQ O₂ oa).run (sC, ex)) ms := by
  exact simulateQ_runner_eq_of_inv (cellImplDF P Dh encPt encT lam qep tL tStar) O₁ O₂
    (fun n st ms => by
      rw [hinl₁ n]; simp only [stateT_lift_run, query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, simulateQ_bind, simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]; rw [cellImplDF_inl]; simp only [bind_assoc, pure_bind]; rfl)
    (fun n st ms => by
      rw [hinl₂ n]; simp only [stateT_lift_run, query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, simulateQ_bind, simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]; rw [cellImplDF_inl]; simp only [bind_assoc, pure_bind]; rfl)
    (fun m st ms => SanInv q m st.1 ms.2)
    (fun m' t st ms h => hstepEq m' t st.1 st.2 ms h)
    (fun m' t st ms h => hstepInv m' t st.1 st.2 ms h)
    oa m hq (sC, ex) ms hInv

private theorem simulateQ_runCellDF_simDeliverForgeOracleSan_eq
    (decT : PublicKey → Option Pt) (B T Kc Bsk : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : CellState Pt ℓ)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (hInv : SanInv q m sC ms.2) :
    runCellDF P Dh encPt encT lam qep tL tStar
      ((simulateQ (simDeliverForgeOracleSan P Dh encPt encT decT lam qep B T Kc Bsk) oa).run
        (sC, ex)) ms =
    runCellDF P Dh encPt encT lam qep tL tStar
      ((simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B) oa).run
        (sC, ex)) ms := by
  refine simulateQ_runCellDF_eq_of_inv P Dh encPt encT lam _ _ (fun _ => rfl) (fun _ => rfl)
    (fun m' t sC ex ms hInv' => ?_)
    (fun m' t sC ex ms hInv' =>
      simDeliverForgeOracleDedup_step_dfSanInv P Dh encPt encT lam decT B t sC ex ms hInv')
    oa m hq sC ex ms hInv
  have hm1 : m' + 1 ≤ q := hInv'.hgame.hm
  rcases t with t₀ | Q
  · rw [simDeliverForgeOracleSan_inr_inl_eq P Dh encPt encT decT lam qep t₀ (sC, ex)
      (B0 := 25000 * (q - (m' + 1))) (by omega) hInv'.hkept (by omega)
      (fun R g hg => by have := hInv'.hchains R g hg; omega)]
  · refine simDeliverForgeOracleSan_inr_inr_eq_of_support P Dh encPt encT decT lam qep Q
      (sC, ex) (cellImplDF P Dh encPt encT lam qep tL tStar) ms
      fun x hx fig8st hres t_ep v hv => ?_
    rcases x with ⟨⟨res, ex'⟩, ms'⟩
    obtain ⟨-, hst_eq⟩ := runCellDF_onCr_inv P Dh encPt encT lam Q ex ex' ms ms' res
      hInv'.hgame hx
    rw [hst_eq fig8st hres] at hv
    exact ((hInv'.hgame.hparty Q).2 t_ep v hv).mono (by omega)

end HookSanInv

/-- Sanitized-to-clamped oracle coupling in `runBaseDFCellTPaper` under `25000 * q ≤ T`,
`25001 * q + 25000 ≤ Kc`, and `25000 * q ≤ Bsk`. -/
theorem runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
    {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) (tL : Option ℕ) (t : ℕ)
    (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    runBaseDFCellTPaper fig (qep + 1) tL t
        sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A)) =
      runBaseDFCellTPaper fig (qep + 1) tL t
        sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClamp P Dh encPt encT decT lam qep B A)) := by
  subst hid; dsimp only
  have hClamp : simDeliverForgeClamp P Dh encPt encT decT lam qep B A =
      (do
        let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
          AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
            (BitVec 256))
        let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
        (simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B) A).run' (sC₀, [])) := by
    unfold simDeliverForgeClamp
    exact bind_congr fun pqrKey =>
      (run'_simulateQ_simDeliverForgeOracleDedup_eq_public P Dh encPt encT decT lam qep B A _).symm
  rw [hClamp, runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF,
    runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF]
  refine bind_congr fun k => bind_congr fun b => ?_
  unfold simDeliverForgeClampSan
  simp only [runCellDF, simulateQ_bind, StateT.run_bind, cellImplDF_liftM_probComp,
    StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_pure, StateT.run_pure,
    bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  have h1 := simulateQ_runCellDF_simDeliverForgeOracleSan_eq (q := q) (qep := qep) (tL := tL)
    (tStar := t) P Dh encPt encT lam decT B T Kc Bsk A q
    ((makesAtMostQueries_iff_isGameQuery A q).mp hq)
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
    ({ st := fun _ => (), b := b },
      initState (lFig8 Dh encPt P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) k false)
    hT hKc hBsk (sanInv_init P Dh encPt encT lam q k pqrKey false)
  dsimp only [runCellDF] at h1
  rw [h1]

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
