/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECell -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame

/-!
# Sanitized-to-Dedup Cell-Game Coupling for `SimDeliverForgeHalted`

Defines the intermediate deduplicated-leak oracle `simDeliverForgeOracleDedupTrackHalted` and
proves that `simDeliverForgeClampSanTrackHalted` couples to it inside `runBaseDFCellTPaper`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedSanGame

open OracleSpec OracleComp
open _root_.ReductionDsl (isGameQuery)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet (RootKey)
open _root_.CryptoGames.SM (GameState Pos Config RecvResult partyEnc initState noBobSendInEpoch0
  noAliceCorrWhileAliceBelowEpoch10 transmitImpl deliverImpl)
open _root_.CryptoGames.SM.Thm1 (Mirror)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF AdversaryCompDF specDF simCoinsDF
  simOraclesDF'Paper simImplDF'Paper challSimDF'Paper simTransmitDF'Paper simChallDF'Paper
  simDeliverDF simInjectDF simDeliverForgeDF simCorrDFPaper sameHdrScheme transmitQueryDF
  challQueryDF deliverQueryDF injectQueryDF deliverForgeQuery corrQueryDF
  corrImplShiftedPaper afterCorrShifted)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params SignalMessageProtoCodec)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS lFig8 ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8St SimFig8C SimState GhostChain initSim
  pushChain inReceiveOnlyEpoch simParseRecvC evalCKClamp onAcceptPure onAnswerPure scPostSendPure
  mkPub deliverForgeSemHook semFwdAnswerHook semResyncHook semFwdEvictHook semFwdHook semRecvHook
  semCorrHookDedup semHandleHookDedup simDeliverForgeOracleDedup makesAtMostQueries_iff_isGameQuery
  stateT_lift_run)
open _root_.CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement
  (KemFailTrackState initKemFailTrack stepKemFailSend stepKemFailDeliver sameWireFig8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSession.HeadlineV1 (cellDelta cellTrivialT injectImplCellT
  deliverForgeBaseImplCellT oracleImplCellTPaper oracleImplBaseDFCellTPaper fullImplBaseDFCellTPaper
  runBaseDFCellTPaper)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore (semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame (GameSanInv KeptInv
  gameSanInv_init gameSanInv_deliverImpl keptInv_unknown keptInv_ofSt keptInv_send keptInv_recv
  fig8PartyInv_send fig8PartyInv_receive lFig8_send_vS_and_idx lFig8_receive_vS_and_idx)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (simulateQ_runner_eq_of_inv SanInv sanInv_init semRecvHook_sanInv_gen semCorrHookDedup_sanInv_gen)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
  (runCellDF_transmitQueryDF_inv runCellDF_challQueryDF_inv runCellDF_onCr_inv cellSanRunner)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (simDeliverForgeOracleSan)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
  (simDeliverForgeOracleSan_inr_inl_eq simDeliverForgeOracleSan_inr_inr_eq_of_support)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (semSendTrackHalted simDeliverForgeOracleSanTrackHalted simDeliverForgeClampSanTrackHalted)

/-- Dedup-leak tracker-halted `DeliverForge` semantic oracle (intermediate between
`simDeliverForgeOracleSanTrackHalted` and `simDeliverForgeOracleTrackHalted`). -/
@[expose] def simDeliverForgeOracleDedupTrackHalted {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) :
    QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
      (StateT ((LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) × KemFailTrackState P.C.F)
        (AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)))
  | .inl n => StateT.lift (query (spec := unifSpec + specDF (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n))
  | .inr (.inl (.inl (.inl (.inl (Q, m, r))))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ =>
    semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m none r
  | .inr (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ =>
    semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ (some m₁) r
  | .inr (.inl (.inl (.inr (Q, w)))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let j? := sC.base.honest.reverse.findIdx? (fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
    let (res, s') ← semRecvHook P Dh encPt encT decT lam
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w true
    let tr' := match res, j? with
      | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j
      | _, _ => tr
    return (res, (s', tr'))
  | .inr (.inl (.inr (Q, w))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let (res, s') ← semRecvHook P Dh encPt encT decT lam
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w false
    return (res, (s', tr))
  | .inr (.inr Q) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let (res, s') ← semCorrHookDedup P Dh encT
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) sC ex Q
    return (res, (s', tr))

open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
  (CellState cellImplDF cellImplDF_run runCellDF cellImplDF_inl cellImplDF_liftM_probComp
   runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF)

section HookSanInv

variable {PQ Pt : Type} [DecidableEq Pt] [Zero Pt]
  {ℓ q m qep : ℕ} {tL : Option ℕ} {tStar : ℕ}
  (P : Params PQ (BitVec 512)) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

private theorem runCellDF_drawRq {α : Type} (r : Option (BitVec 512))
    (k : BitVec 512 → AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)
    (ms : CellState Pt ℓ) {x : α × CellState Pt ℓ}
    (hx : x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      ((match r with | some rq => pure rq | none => liftM ($ᵗ (BitVec 512) : ProbComp (BitVec 512))) >>= k) ms)) :
    ∃ rq, x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar (k rq) ms) := by
  cases r with
  | some rq => rw [pure_bind] at hx; exact ⟨rq, hx⟩
  | none =>
    dsimp only [runCellDF] at hx ⊢; simp only [simulateQ_bind, StateT.run_bind,
      cellImplDF_liftM_probComp, bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rq, -, hx⟩ := hx; exact ⟨rq, hx⟩

private theorem runCellDF_drawRc {α : Type} (r : Option (BitVec 512))
    (k : Option (BitVec 256) → AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)
    (ms : CellState Pt ℓ) {x : α × CellState Pt ℓ}
    (hx : x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
      ((match r with | some _ => some <$> (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256))) | none => pure none) >>= k) ms)) :
    ∃ rc, x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar (k rc) ms) := by
  cases r with
  | none => rw [pure_bind] at hx; exact ⟨none, hx⟩
  | some _ =>
    dsimp only [runCellDF] at hx ⊢; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind, simulateQ_bind, StateT.run_bind, cellImplDF_liftM_probComp, mem_support_bind_iff] at hx
    obtain ⟨rc, -, hx⟩ := hx; exact ⟨some rc, hx⟩

private theorem semSendTrackHalted_dfSanInv (K : MlKem)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (ms : CellState Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (hInv : SanInv q (m + 1) sC ms.2) :
    ∀ x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
        (semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ chal r) ms),
      SanInv q m x.1.2.1.1 x.2.2 := by
  rintro ⟨⟨out₁, ⟨sC₁, ex₁⟩, tr₁⟩, ms₁⟩ hx
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  unfold semSendTrackHalted at hx
  by_cases href : (sC.base.stopped || sC.base.mir.win || !noBobSendInEpoch0 sC.base.mir Q) = true
  · simp only [href, ↓reduceIte, runCellDF, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hx; rcases hx with ⟨⟨_, ⟨rfl, _⟩, _⟩, rfl⟩; exact hInv0
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hx
    rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁ <;> simp only [hep] at hx
    · simp only [runCellDF, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hx; rcases hx with ⟨⟨_, ⟨rfl, _⟩, _⟩, rfl⟩; exact hInv0
    · by_cases hch : (chal.isSome && !s₁.safeCh 3 Q) = true
      · simp only [hch, ↓reduceIte, runCellDF, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hx; rcases hx with ⟨⟨_, ⟨rfl, _⟩, _⟩, rfl⟩; exact hInv0
      · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨rq, hx⟩ := runCellDF_drawRq P Dh encPt encT lam r _ ms hx
        by_cases hcand : (stepKemFailSend P.C.F K tr Q rq).cand.isSome = true
        · simp only [hcand, ↓reduceIte, runCellDF, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hx; rcases hx with ⟨⟨_, ⟨rfl, _⟩, _⟩, rfl⟩; exact hInv0
        · simp only [hcand, Bool.false_eq_true, ↓reduceIte] at hx
          obtain ⟨rc, hx⟩ := runCellDF_drawRc P Dh encPt encT lam r _ ms hx
          rcases hmk : mkPub (P := P) sC.base Q rq (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
              BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩ <;> simp only [hmk] at hx
          · simp only [runCellDF, simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq] at hx; rcases hx with ⟨⟨_, ⟨rfl, _⟩, _⟩, rfl⟩; exact hInv0
          · have hpost : ∀ (c : Fig8C Pt), GameSanInv q m ms₁.2 → c.2.1 ≤ q - m →
                sC₁ = scPostSendPure P Dh encPt encT lam sC s₁ Q m₀ chal.isSome pq'
                  (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
                    BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) c → SanInv q m sC₁ ms₁.2 := by
              intro c hg' hc hsC₁; subst hsC₁; refine ⟨hg', ?_, hInv0.hchains, ?_⟩
              · intro R; unfold scPostSendPure; by_cases hR : R = Q
                · subst hR; simp only [Function.update_self]
                  exact (keptInv_send (hInv.hkept R)).mono (Nat.mul_le_mul_left 25000 (by omega))
                · simp only [Function.update_of_ne hR]; exact hInv0.hkept R
              · intro wc hwc; unfold scPostSendPure at hwc; rcases List.mem_cons.mp hwc with rfl | hwc
                · exact hc
                · exact hInv0.hhonest wc hwc
            cases chal with
            | none =>
              simp only [runCellDF, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
              obtain ⟨⟨res, ms'⟩, htr, hEq⟩ := hx
              obtain ⟨hg', hc⟩ := runCellDF_transmitQueryDF_inv P Dh encPt encT lam Q (pub, m₀) rc ms ms' res hInv.hgame htr
              rcases res with _ | c <;> simp only [simulateQ_pure, StateT.run_pure, support_pure,
                Set.mem_singleton_iff, Prod.mk.injEq] at hEq
              · rcases hEq with ⟨⟨_, ⟨rfl, _⟩, _⟩, rfl⟩; exact ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
              · rcases hEq with ⟨⟨_, ⟨hsC₁, _⟩, _⟩, rfl⟩; exact hpost c hg' (hc c rfl) hsC₁
            | some m₁ =>
              simp only [runCellDF, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
              obtain ⟨⟨res, ms'⟩, hch', hEq⟩ := hx
              obtain ⟨hg', hc⟩ := runCellDF_challQueryDF_inv P Dh encPt encT lam Q (pub, m₀) (pub, m₁) rc ms ms' res hInv.hgame hch'
              rcases res with _ | c <;> simp only [simulateQ_pure, StateT.run_pure, support_pure,
                Set.mem_singleton_iff, Prod.mk.injEq] at hEq
              · rcases hEq with ⟨⟨_, ⟨rfl, _⟩, _⟩, rfl⟩; exact ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
              · rcases hEq with ⟨⟨_, ⟨hsC₁, _⟩, _⟩, rfl⟩; exact hpost c hg' (hc c rfl) hsC₁

private theorem simDeliverForgeOracleDedupTrackHalted_step_dfSanInv
    (K : MlKem) (decT : PublicKey → Option Pt) (B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (ms : CellState Pt ℓ) (hInv : SanInv q (m + 1) sC ms.2) :
    ∀ x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar
        ((simDeliverForgeOracleDedupTrackHalted P K Dh encPt encT decT lam qep B (.inr t)).run ((sC, ex), tr)) ms),
      SanInv q m x.1.2.1.1 x.2.2 := by
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact semSendTrackHalted_dfSanInv P Dh encPt encT lam K sC ex tr ms Q m₀ none r hInv
  · exact semSendTrackHalted_dfSanInv P Dh encPt encT lam K sC ex tr ms Q m₀ (some m₁) r hInv
  · rintro ⟨⟨_, ⟨sC₁, ex₁⟩, _⟩, ms₁⟩ hx; unfold runCellDF at hx
    dsimp only [simDeliverForgeOracleDedupTrackHalted] at hx
    simp only [StateT.run_mk, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨⟨_, _, _⟩, _⟩, hrec, ⟨_, ⟨rfl, rfl⟩, _⟩, rfl⟩ := hx
    exact semRecvHook_sanInv_gen (cellSanRunner (q := q) (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam) P Dh encPt encT decT lam sC ex ms Q w true hInv _ hrec
  · rintro ⟨⟨_, ⟨sC₁, ex₁⟩, _⟩, ms₁⟩ hx; unfold runCellDF at hx
    dsimp only [simDeliverForgeOracleDedupTrackHalted] at hx
    simp only [StateT.run_mk, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨⟨_, _, _⟩, _⟩, hrec, ⟨_, ⟨rfl, rfl⟩, _⟩, rfl⟩ := hx
    exact semRecvHook_sanInv_gen (cellSanRunner (q := q) (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam) P Dh encPt encT decT lam sC ex ms Q w false hInv _ hrec
  · rintro ⟨⟨_, ⟨sC₁, ex₁⟩, _⟩, ms₁⟩ hx; unfold runCellDF at hx
    dsimp only [simDeliverForgeOracleDedupTrackHalted] at hx
    simp only [StateT.run_mk, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨⟨_, _, _⟩, _⟩, hcor, ⟨_, ⟨rfl, rfl⟩, _⟩, rfl⟩ := hx
    exact semCorrHookDedup_sanInv_gen (cellSanRunner (q := q) (qep := qep) (tL := tL) (tStar := tStar) P Dh encPt encT lam) P Dh encT sC ex ms Q hInv _ hcor

private theorem simulateQ_runCellDF_trackHalted_eq_of_inv (K : MlKem)
    (O₁ O₂ : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
      (StateT ((LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) × KemFailTrackState P.C.F)
        (AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))))
    (hinl₁ : ∀ n, O₁ (.inl n) = StateT.lift (query (spec := unifSpec + specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (hinl₂ : ∀ n, O₂ (.inl n) = StateT.lift (query (spec := unifSpec + specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (hstepEq : ∀ m' t sC ex tr ms, SanInv q (m' + 1) sC ms.2 →
      runCellDF P Dh encPt encT lam qep tL tStar ((O₁ (.inr t)).run ((sC, ex), tr)) ms =
        runCellDF P Dh encPt encT lam qep tL tStar ((O₂ (.inr t)).run ((sC, ex), tr)) ms)
    (hstepInv : ∀ m' t sC ex tr ms, SanInv q (m' + 1) sC ms.2 →
      ∀ x ∈ support (runCellDF P Dh encPt encT lam qep tL tStar ((O₂ (.inr t)).run ((sC, ex), tr)) ms),
        SanInv q m' x.1.2.1.1 x.2.2) {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (ms : CellState Pt ℓ) (hInv : SanInv q m sC ms.2) :
    runCellDF P Dh encPt encT lam qep tL tStar ((simulateQ O₁ oa).run ((sC, ex), tr)) ms =
      runCellDF P Dh encPt encT lam qep tL tStar ((simulateQ O₂ oa).run ((sC, ex), tr)) ms := by
  let _ := K
  exact simulateQ_runner_eq_of_inv (cellImplDF P Dh encPt encT lam qep tL tStar) O₁ O₂
    (fun n st ms => by
      rw [hinl₁ n]; simp only [stateT_lift_run, query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, simulateQ_bind, simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]; rw [cellImplDF_inl]; simp only [bind_assoc, pure_bind]; rfl)
    (fun n st ms => by
      rw [hinl₂ n]; simp only [stateT_lift_run, query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, simulateQ_bind, simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      dsimp only [StateT.run]; rw [cellImplDF_inl]; simp only [bind_assoc, pure_bind]; rfl)
    (fun m st ms => SanInv q m st.1.1 ms.2)
    (fun m' t st ms h => hstepEq m' t st.1.1 st.1.2 st.2 ms h)
    (fun m' t st ms h => hstepInv m' t st.1.1 st.1.2 st.2 ms h)
    oa m hq ((sC, ex), tr) ms hInv

private theorem simulateQ_runCellDF_simDeliverForgeOracleSanTrackHalted_eq
    (K : MlKem) (decT : PublicKey → Option Pt) (B T Kc Bsk : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (ms : CellState Pt ℓ)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (hInv : SanInv q m sC ms.2) :
    runCellDF P Dh encPt encT lam qep tL tStar
      ((simulateQ (simDeliverForgeOracleSanTrackHalted P K Dh encPt encT decT lam qep B T Kc Bsk) oa).run ((sC, ex), tr)) ms =
    runCellDF P Dh encPt encT lam qep tL tStar
      ((simulateQ (simDeliverForgeOracleDedupTrackHalted P K Dh encPt encT decT lam qep B) oa).run ((sC, ex), tr)) ms := by
  refine simulateQ_runCellDF_trackHalted_eq_of_inv P Dh encPt encT lam K _ _ (fun _ => rfl) (fun _ => rfl)
    (fun m' t sC ex tr ms hInv' => ?_)
    (fun m' t sC ex tr ms hInv' => simDeliverForgeOracleDedupTrackHalted_step_dfSanInv P Dh encPt encT lam K decT B t sC ex tr ms hInv')
    oa m hq sC ex tr ms hInv
  have hm1 : m' + 1 ≤ q := hInv'.hgame.hm
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · have hdl := simDeliverForgeOracleSan_inr_inl_eq P Dh encPt encT decT lam qep (.inl (.inr (Q, w))) (sC, ex)
      (B0 := 25000 * (q - (m' + 1))) (T := T) (Kc := Kc) (Bsk := Bsk) (B := B)
      (by omega) hInv'.hkept (by omega) (fun R g hg => by have := hInv'.hchains R g hg; omega)
    have hpost : (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)).onDeliverPost = fun _ _ _ ex' => pure ex' := rfl
    dsimp only [simDeliverForgeOracleSan, simDeliverForgeOracleDedup, StateT.run, StateT.mk] at hdl
    unfold semHandleHookDedupS semHandleHookDedup at hdl; dsimp only [] at hdl
    rw [hpost] at hdl; simp only [pure_bind, Prod.mk.eta, bind_pure] at hdl
    dsimp only [simDeliverForgeOracleSanTrackHalted, simDeliverForgeOracleDedupTrackHalted, StateT.run, StateT.mk]; rw [hdl]; rfl
  · have hij := simDeliverForgeOracleSan_inr_inl_eq P Dh encPt encT decT lam qep (.inr (Q, w)) (sC, ex)
      (B0 := 25000 * (q - (m' + 1))) (T := T) (Kc := Kc) (Bsk := Bsk) (B := B)
      (by omega) hInv'.hkept (by omega) (fun R g hg => by have := hInv'.hchains R g hg; omega)
    dsimp only [simDeliverForgeOracleSan, simDeliverForgeOracleDedup, semHandleHookDedupS, semHandleHookDedup, StateT.run, StateT.mk] at hij
    dsimp only [simDeliverForgeOracleSanTrackHalted, simDeliverForgeOracleDedupTrackHalted, StateT.run, StateT.mk]; rw [hij]
  · unfold runCellDF
    dsimp only [simDeliverForgeOracleSanTrackHalted, simDeliverForgeOracleDedupTrackHalted]
    simp only [StateT.run_mk]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]; congr 1
    exact simDeliverForgeOracleSan_inr_inr_eq_of_support P Dh encPt encT decT lam qep Q (sC, ex)
      (cellImplDF P Dh encPt encT lam qep tL tStar) ms (T := T) (Kc := Kc) (Bsk := Bsk) (B := B)
      fun x hx fig8st hres t_ep v hv => by
        rcases x with ⟨⟨res, ex'⟩, ms'⟩
        obtain ⟨-, hst_eq⟩ := runCellDF_onCr_inv P Dh encPt encT lam Q ex ex' ms ms' res hInv'.hgame hx
        rw [hst_eq fig8st hres] at hv; exact ((hInv'.hgame.hparty Q).2 t_ep v hv).mono (by omega)

end HookSanInv

@[expose] def simDeliverForgeClampDedupTrackHalted {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) :=
  show AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) Bool from do
    let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
      AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) (BitVec 256))
    let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
    let tr₀ := initKemFailTrack P.C.F pqrKey
    (simulateQ (simDeliverForgeOracleDedupTrackHalted P K Dh encPt encT decT lam qep B) A).run' ((sC₀, []), tr₀)

/-- Sanitized-to-dedup oracle coupling in `runBaseDFCellTPaper` (for any `B`, under
`25000 * q ≤ T`, `25001 * q + 25000 ≤ Kc`, `25000 * q ≤ Bsk`). -/
theorem runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSanTrackHalted_eq_dedup
    {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) (tL : Option ℕ) (t : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSanTrackHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A)) =
      runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampDedupTrackHalted P K Dh encPt encT decT lam qep B A)) := by
  subst hid; dsimp only
  rw [runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF, runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF]
  refine bind_congr fun k => bind_congr fun b => ?_
  unfold simDeliverForgeClampSanTrackHalted simDeliverForgeClampDedupTrackHalted
  simp only [runCellDF, simulateQ_bind, StateT.run_bind, cellImplDF_liftM_probComp,
    StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_pure, StateT.run_pure,
    bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  have h1 := simulateQ_runCellDF_simDeliverForgeOracleSanTrackHalted_eq (q := q) (qep := qep)
    (tL := tL) (tStar := t) P Dh encPt encT lam K decT B T Kc Bsk A q
    ((makesAtMostQueries_iff_isGameQuery A q).mp hq)
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
    (initKemFailTrack P.C.F pqrKey)
    ({ st := fun _ => (), b := b }, initState (lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) k false)
    hT hKc hBsk (sanInv_init P Dh encPt encT lam q k pqrKey false)
  dsimp only [runCellDF] at h1; rw [h1]

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedSanGame
