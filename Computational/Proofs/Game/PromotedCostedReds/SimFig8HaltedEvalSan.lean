/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.HiddenSaltBound -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalStep -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
import Computational.Proofs.HeadlineV1.SendShortC

/-!
# Sanitized Evaluation and Guard Bounds for `simFig8RedProgHalted`

Re-exports `simFig8RedProgHalted_eval_san` and proves the query, public-header, and short-circuit
guard invariants for `simFig8RedProgHalted`.-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalSan

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (RecvResult partyEnc)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C Fig8Comp SimState
  inReceiveOnlyEpoch onAcceptPure onAnswerPure simParseRecvC mkPub)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.LibsignalSession (Params Crypto ShaCompress IdentityKey PublicKey GhostState
  signalWireCodec)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement
  (KemFailTrackState initKemFailTrack)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort (SendMsgsOk GuardedSMShort)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (evalCKS semFwdAnswerHookS semResyncHookS semFwdEvictHookS semFwdHookS
   semRecvHookS semCorrHookTGB semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle
  (simFig8OracleSan)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (fig8IdSemHook lengthsOk_paramsIdsWithSpqr_v1)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
  (semSendHookHalted simFig8OracleSanHalted simFig8ClampSanHalted
   simHaltedT simFig8RedProgHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalStep
  (semSendHookHalted_eq)

abbrev simHaltedEnc {ℓ : ℕ} {Pt : Type} {F : ShaCompress}
    (st : LibsignalToModularSchemeSimState Bytes Pt ℓ × KemFailTrackState F) :
    (simHaltedT ℓ Pt).denote :=
  Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalStep.simHaltedEnc st

private theorem on_ite {α : Type _} (P : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  by_cases hc : c <;> simp [hc, ha, hb]

section QueryInvariants

open _root_.CryptoGames.LibsignalSM.Proofs.QueryBounds
  (FSpec QInr QEq hQu_QInr hQu_QEq isQueryBoundP_congr isQueryBoundP_simulateQ_run_zero)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM
  (QShort hQu_QShort badSendMsg shortB_mkPub)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
  (AtomicLengthsOk atomicLengthsOk_paramsIdsWithSpqr_v1 QAtomicShort hQu_QAtomicShort
   atomicShortPubB_mkPub)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
  (liftProb_isQueryBoundP_zero semRecvHookS_fig8_isQueryBoundP semCorrHookTGB_fig8_isQueryBoundP
   Fig8SafePost semRecvHookS_safePost semCorrHookTGB_safePost)

private theorem semSendHookHalted_fig8_isQueryBoundP {PQ Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep d : ℕ)
    {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p] (hQu : ∀ n, ¬ p (.inl n))
    (st : LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F) (Q : Party)
    (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (hSendQ : ∀ pub rc, (∃ rq pn pq', mkPub (P := P) st.1.base Q rq pn = some (pq', pub)) →
      (match chal with
       | none => p (.inr (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))))
       | some m₁ => p (.inr (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc))))))) → 0 < d) :
    IsQueryBoundP (semSendHookHalted P K Dh encPt encT lam qep st Q m₀ chal r) p d := by
  rcases st with ⟨sC, tr⟩
  rw [semSendHookHalted_eq]
  dsimp only []
  generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = p512
  generalize ($ᵗ BitVec 256 : ProbComp (BitVec 256)) = p256
  split
  · exact isQueryBoundP_pure p _ d
  · rcases sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · exact isQueryBoundP_pure p _ d
    · dsimp only []; split
      · exact isQueryBoundP_pure p _ d
      · have hrq : IsQueryBoundP (match r with
            | some rq => pure rq
            | none => (liftM p512 : Fig8Comp Pt ℓ _)) p 0 := by
          cases r with
          | some _ => exact isQueryBoundP_pure p _ 0
          | none => exact liftProb_isQueryBoundP_zero hQu p512
        rw [← Nat.zero_add d]
        refine isQueryBoundP_bind (p := p) hrq fun rq _ => ?_
        split
        · exact isQueryBoundP_pure p _ d
        · have hrc : IsQueryBoundP (match r with
              | some _ => some <$> (liftM p256 : Fig8Comp Pt ℓ _)
              | none => pure none) p 0 := by
            cases r with
            | none => exact isQueryBoundP_pure p _ 0
            | some _ => simp only [isQueryBoundP_map_iff]; exact liftProb_isQueryBoundP_zero hQu p256
          rw [← Nat.zero_add d]
          refine isQueryBoundP_bind (p := p) hrc fun rc _ => ?_
          let pn := if s₁.epoch Q ≠ sC.base.mir.epoch Q
            then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
          rcases hmk : mkPub (P := P) sC.base Q rq (if s₁.epoch Q ≠ sC.base.mir.epoch Q
              then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
          · exact isQueryBoundP_pure p _ d
          · rw [← Nat.add_zero d]
            cases chal with
            | none =>
              dsimp only [CryptoGames.SM.transmitQuery]
              refine isQueryBoundP_bind (p := p)
                ((isQueryBoundP_query_iff p _ d).2 (hSendQ pub rc ⟨rq, pn, pq', hmk⟩)) fun x _ => ?_
              rcases x with _ | _ <;> exact isQueryBoundP_pure p _ 0
            | some m₁ =>
              dsimp only [CryptoGames.SM.challQuery]
              refine isQueryBoundP_bind (p := p)
                ((isQueryBoundP_query_iff p _ d).2 (hSendQ pub rc ⟨rq, pn, pq', hmk⟩)) fun x _ => ?_
              rcases x with _ | _ <;> exact isQueryBoundP_pure p _ 0

private theorem simFig8OracleSanHalted_step_isQueryBoundP {PQ Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk d : ℕ)
    {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p] (hQu : ∀ n, ¬ p (.inl n))
    (hDl : ∀ Q c, p (.inr (.inl (.inl (.inr (Q, c))))) → 0 < d)
    (hIj : ∀ Q c, p (.inr (.inl (.inr (Q, c)))) → 0 < d)
    (hCr : ∀ Q, p (.inr (.inr Q)) → 0 < d)
    (o : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F)
    (hSendQ : ∀ (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) pub rc,
      (∃ rq pn pq', mkPub (P := P) st.1.base Q rq pn = some (pq', pub)) →
      (match chal with
       | none => p (.inr (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))))
       | some m₁ => p (.inr (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc))))))) → 0 < d) :
    IsQueryBoundP
      ((simFig8OracleSanHalted P K Dh encPt encT decT lam qep B T Kc Bsk (.inr o)).run st) p d := by
  rcases st with ⟨sC, tr⟩
  rcases o with ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    dsimp only [StateT.run, StateT.mk]
    exact semSendHookHalted_fig8_isQueryBoundP P K Dh encPt encT lam qep d hQu (sC, tr) Q m none r
      (hSendQ Q m none)
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    dsimp only [StateT.run, StateT.mk]
    exact semSendHookHalted_fig8_isQueryBoundP P K Dh encPt encT lam qep d hQu (sC, tr) Q m₀ (some m₁) r
      (hSendQ Q m₀ (some m₁))
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]
    rw [bind_map_left, ← Nat.add_zero d]
    refine isQueryBoundP_bind (p := p) ?_ fun _ _ => isQueryBoundP_pure p _ 0
    rw [← Nat.add_zero d]
    refine isQueryBoundP_bind (p := p)
      (semRecvHookS_fig8_isQueryBoundP P Dh encPt encT decT lam T Kc qep B d hDl hIj sC Q w true)
      fun ⟨_, _, _⟩ _ => ?_
    dsimp only [fig8IdSemHook]; rw [pure_bind]; exact isQueryBoundP_pure p _ 0
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
    dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]
    rw [Functor.map_map]; simp only [isQueryBoundP_map_iff]
    exact semRecvHookS_fig8_isQueryBoundP P Dh encPt encT decT lam T Kc qep B d hDl hIj sC Q w false
  · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inr]
    dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]
    rw [Functor.map_map]; simp only [isQueryBoundP_map_iff]
    exact semCorrHookTGB_fig8_isQueryBoundP P Dh encT Bsk d hCr sC Q

private theorem simFig8ClampSanHalted_queries {PQ Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) {q : ℕ}
    {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.SM.MakesAtMostQueries
      (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) q := by
  unfold CryptoGames.SM.MakesAtMostQueries simFig8ClampSanHalted
  refine isQueryBoundP_congr (p := QInr Pt ℓ) (by rintro (_ | _) <;> rfl) ?_
  generalize ($ᵗ BitVec 256 : ProbComp (BitVec 256)) = p256
  rw [← Nat.zero_add q]
  refine isQueryBoundP_bind (p := QInr Pt ℓ)
    (liftProb_isQueryBoundP_zero hQu_QInr p256) fun pqrKey _ => ?_
  have hsim : IsQueryBoundP
      ((simulateQ (simFig8OracleSanHalted P K Dh encPt encT decT lam qep B T Kc Bsk) A).run
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
         initKemFailTrack P.C.F pqrKey)) (QInr Pt ℓ) q := by
    refine IsQueryBoundP.simulateQ_run_of_step hq ?_ ?_ _
    · rintro (n | o) hp st; · cases hp
      · exact simFig8OracleSanHalted_step_isQueryBoundP P K Dh encPt encT decT lam qep B T Kc Bsk 1
          hQu_QInr (fun _ _ _ => Nat.zero_lt_one) (fun _ _ _ => Nat.zero_lt_one)
          (fun _ _ => Nat.zero_lt_one) o st (fun _ _ _ _ _ _ _ => Nat.zero_lt_one)
    · rintro (n | o) hnp ⟨sC, tr⟩
      · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl]
        dsimp only [simFig8OracleSan, StateT.lift, StateT.run, StateT.mk]
        simp only [isQueryBoundP_map_iff]
        rw [← Nat.add_zero 0]
        exact isQueryBoundP_bind (p := QInr Pt ℓ)
          ((isQueryBoundP_query_iff (QInr Pt ℓ) (.inl n) 0).2 fun h => absurd h (hQu_QInr n))
          fun u _ => isQueryBoundP_pure (QInr Pt ℓ) (u, sC) 0
      · exact absurd rfl hnp
  rw [StateT.run'_eq]; simp only [isQueryBoundP_map_iff]; exact hsim

private theorem simFig8ClampSanHalted_zero {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p] (hQu : ∀ n, ¬ p (.inl n))
    (hDl : ∀ Q c, ¬ p (.inr (.inl (.inl (.inr (Q, c))))))
    (hIj : ∀ Q c, ¬ p (.inr (.inl (.inr (Q, c)))))
    (hCr : ∀ Q, ¬ p (.inr (.inr Q)))
    (hSend : ∀ (st : SimState PQ Pt ℓ) Q m₀ chal pub rc,
      (∃ rq pn pq', mkPub (P := P) st Q rq pn = some (pq', pub)) →
      ¬ (match chal with
         | none => p (.inr (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))))
         | some m₁ => p (.inr (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc))))))))
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    IsQueryBoundP (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) p 0 := by
  unfold simFig8ClampSanHalted
  generalize ($ᵗ BitVec 256 : ProbComp (BitVec 256)) = p256
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind (p := p) (liftProb_isQueryBoundP_zero hQu p256) fun pqrKey _ => ?_
  have hsim : IsQueryBoundP
      ((simulateQ (simFig8OracleSanHalted P K Dh encPt encT decT lam qep B T Kc Bsk) A).run
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
         initKemFailTrack P.C.F pqrKey)) p 0 := by
    refine isQueryBoundP_simulateQ_run_zero A (fun t st => ?_) _
    rcases t with (n | o)
    · rcases st with ⟨sC, tr⟩
      unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl]
      dsimp only [simFig8OracleSan, StateT.lift, StateT.run, StateT.mk]
      simp only [isQueryBoundP_map_iff]; rw [← Nat.add_zero 0]
      exact isQueryBoundP_bind (p := p)
        ((isQueryBoundP_query_iff p (.inl n) 0).2 fun h => absurd h (hQu n))
        fun u _ => isQueryBoundP_pure p (u, sC) 0
    · exact simFig8OracleSanHalted_step_isQueryBoundP P K Dh encPt encT decT lam qep B T Kc Bsk 0
        hQu (fun Q c h => absurd h (hDl Q c)) (fun Q c h => absurd h (hIj Q c))
        (fun Q h => absurd h (hCr Q)) o st
        (fun Q m₀ chal pub rc hex h => absurd h (hSend st.1.base Q m₀ chal pub rc hex))
  rw [StateT.run'_eq]; simp only [isQueryBoundP_map_iff]; exact hsim

end QueryInvariants

section GuardedSMShortSan

open _root_.CryptoGames.GuardedSafe (GuardedSafePost)
open _root_.CryptoGames.LibsignalSM.Proofs.QueryBounds (FSpec)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM
  (smRespShort smRecvLong SimShortInv simShortInv_initSim simShortInv_record
   hQu_smRecvLong epMgmt_trans_eq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
  (semRecvHookS_safePost semCorrHookTGB_safePost)

private theorem semSendHookHalted_safePost {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (st : LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F)
    (hs : SimShortInv st.1.base) (Q : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    GuardedSafePost
      (smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
      (smRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
      (fun x => SimShortInv x.2.1.base)
      (semSendHookHalted P K Dh encPt encT lam qep st Q m₀ chal r) := by
  rcases st with ⟨sC, tr⟩
  rw [semSendHookHalted_eq]
  dsimp only []
  generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = p512
  generalize ($ᵗ BitVec 256 : ProbComp (BitVec 256)) = p256
  split
  · exact GuardedSafePost.pure hs
  · rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · exact GuardedSafePost.pure hs
    · have htr₁ : s₁.trans = sC.base.mir.trans := epMgmt_trans_eq hep
      dsimp only []; split
      · exact GuardedSafePost.pure hs
      · have hrq : GuardedSafePost
            (smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
            (smRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
            (fun _ => True)
            (match r with
             | some rq => pure rq
             | none => (liftM p512 : Fig8Comp Pt ℓ _)) := by
          cases r with
          | some _ => exact GuardedSafePost.pure trivial
          | none => exact GuardedSafePost.liftComp_unif hQu_smRecvLong p512
        refine hrq.bind fun rq _ => ?_
        split
        · exact GuardedSafePost.pure hs
        · have hrc : GuardedSafePost
              (smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
              (smRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
              (fun _ => True)
              (match r with
               | some _ => some <$> (liftM p256 : Fig8Comp Pt ℓ _)
               | none => pure none) := by
            cases r with
            | none => exact GuardedSafePost.pure trivial
            | some _ =>
              exact (GuardedSafePost.liftComp_unif hQu_smRecvLong p256).map some fun _ _ => trivial
          refine hrc.bind fun rc _ => ?_
          let pn : BitVec 32 := if s₁.epoch Q ≠ sC.base.mir.epoch Q
            then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
          rcases mkPub (P := P) sC.base Q rq (if s₁.epoch Q ≠ sC.base.mir.epoch Q
              then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
          · exact GuardedSafePost.pure hs
          · cases chal with
            | none =>
              dsimp only [CryptoGames.SM.transmitQuery]
              refine GuardedSafePost.query_bind not_false fun res hres => ?_
              rcases res with _ | c
              · exact GuardedSafePost.pure hs
              · exact GuardedSafePost.pure (simShortInv_record hs htr₁ Q m₀ false pq' pn c (hres c rfl))
            | some m₁ =>
              dsimp only [CryptoGames.SM.challQuery]
              refine GuardedSafePost.query_bind not_false fun res hres => ?_
              rcases res with _ | c
              · exact GuardedSafePost.pure hs
              · exact GuardedSafePost.pure (simShortInv_record hs htr₁ Q m₀ true pq' pn c (hres c rfl))

private theorem simFig8ClampSanHalted_guardedSMShort {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt]
    [Zero Pt] {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    GuardedSMShort (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) := by
  unfold GuardedSMShort simFig8ClampSanHalted
  generalize ($ᵗ BitVec 256 : ProbComp (BitVec 256)) = p256
  refine (GuardedSafePost.liftComp_unif hQu_smRecvLong p256).bind fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  have hsim : GuardedSafePost
      (smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
      (smRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
      (fun r => SimShortInv r.2.1.base)
      ((simulateQ (simFig8OracleSanHalted P K Dh encPt encT decT lam qep B T Kc Bsk) A).run
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
         initKemFailTrack P.C.F pqrKey)) := by
    refine GuardedSafePost.simulateQ_run
      (I := fun st : LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F =>
        SimShortInv st.1.base)
      (GuardedSafePost.true_of_false A) ?_ (simShortInv_initSim _ _)
    rintro (n | o) _ ⟨sC, tr⟩ hs
    · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl]
      dsimp only [simFig8OracleSan, StateT.lift, StateT.run, StateT.mk]
      exact GuardedSafePost.map _ ((GuardedSafePost.query (hQu_smRecvLong n)).bind
        fun _ _ => GuardedSafePost.pure hs) (fun _ hp => ⟨trivial, hp⟩)
    · rcases o with ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
        dsimp only [StateT.run, StateT.mk]
        exact (semSendHookHalted_safePost P K Dh encPt encT lam qep (sC, tr) hs Q m none r).mono
          fun _ hp => ⟨trivial, hp⟩
      · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
        dsimp only [StateT.run, StateT.mk]
        exact (semSendHookHalted_safePost P K Dh encPt encT lam qep (sC, tr) hs Q m₀ (some m₁) r).mono
          fun _ hp => ⟨trivial, hp⟩
      · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
        dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]
        rw [bind_map_left]
        refine GuardedSafePost.bind
          (P := fun r : Option (RecvResult (Plain ℓ)) × (LibsignalToModularSchemeSimState PQ Pt ℓ × Unit) =>
            SimShortInv r.2.1.base) ?_
          fun ⟨_, _, _⟩ hs₂ => GuardedSafePost.pure ⟨trivial, hs₂⟩
        refine (semRecvHookS_safePost P Dh encPt encT decT lam T Kc qep B sC hs Q w true).bind
          fun ⟨_, _, _⟩ hs₁ => ?_
        dsimp only [fig8IdSemHook]; rw [pure_bind]
        exact GuardedSafePost.pure hs₁
      · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
        dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]
        rw [Functor.map_map]
        exact GuardedSafePost.map _
          (semRecvHookS_safePost P Dh encPt encT decT lam T Kc qep B sC hs Q w false)
          (fun _ hp => ⟨trivial, hp⟩)
      · unfold simFig8OracleSanHalted; simp only [QueryImpl.add_apply_inr]
        dsimp only [simFig8OracleSan, semHandleHookDedupS, StateT.run, StateT.mk]
        rw [Functor.map_map]
        exact GuardedSafePost.map _ (semCorrHookTGB_safePost P Dh encT Bsk sC hs Q)
          (fun _ hp => ⟨trivial, hp⟩)
  exact hsim.map (R := fun _ => True) Prod.fst fun _ _ => trivial

end GuardedSMShortSan

section Theorems

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem simFig8RedProgHalted_eval_san (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    (simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) () =
      simFig8ClampSanHalted (paramsV1 C K idA idB) K ℓ Dh encPt encT decT
        lam qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A :=
  Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalStep.simFig8RedProgHalted_eval_san
    hℓ C K idA idB Dh encPt encT decT lam qep q A hq

theorem simFig8RedProgHalted_queries (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.SM.MakesAtMostQueries
      ((simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) q := by
  rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact simFig8ClampSanHalted_queries (paramsV1 C K idA idB) K Dh encPt encT decT lam
    qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) hq

theorem simFig8RedProgHalted_equalPub (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
      ((simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) := by
  rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact simFig8ClampSanHalted_zero (paramsV1 C K idA idB) K Dh encPt encT decT lam
    qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
    CryptoGames.LibsignalSM.Proofs.QueryBounds.hQu_QEq
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ _ _ chal _ _ _ h => by
      cases chal with
      | none => exact nomatch h
      | some _ => simp [CryptoGames.LibsignalSM.Proofs.QueryBounds.QEq,
          CryptoGames.SM.unequalPubChall] at h) A

theorem simFig8RedProgHalted_sendShort (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    SendMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB)
      ((simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) := by
  rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  have hL := lengthsOk_paramsIdsWithSpqr_v1 C K idA idB (ℓ := ℓ) (by omega)
  exact simFig8ClampSanHalted_zero (paramsV1 C K idA idB) K Dh encPt encT decT lam
    qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
    CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM.hQu_QShort
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
    (fun st Q _ chal pub _ ⟨rq, pn, _, hmk⟩ h => by
      have hpub := CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM.shortB_mkPub hL st Q rq pn hmk
      cases chal <;> simp [CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM.QShort,
        CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM.badSendMsg, hpub] at h) A

theorem simFig8RedProgHalted_sendAtomicShort (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    SendMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) := by
  rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  have hL := CryptoVerification.LibsignalSession.HeadlineV1.atomicLengthsOk_paramsIdsWithSpqr_v1
    C K idA idB ℓ hℓ
  exact simFig8ClampSanHalted_zero (paramsV1 C K idA idB) K Dh encPt encT decT lam
    qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
    CryptoVerification.LibsignalSession.HeadlineV1.hQu_QAtomicShort
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
    (fun st Q _ chal pub _ ⟨rq, pn, _, hmk⟩ h => by
      have hpub := CryptoVerification.LibsignalSession.HeadlineV1.atomicShortPubB_mkPub hL st Q rq pn hmk
      cases chal <;> simp [CryptoVerification.LibsignalSession.HeadlineV1.QAtomicShort,
        CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM.badSendMsg, hpub] at h) A

theorem simFig8RedProgHalted_guardedSMShort (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    GuardedSMShort
      ((simFig8RedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) := by
  rw [simFig8RedProgHalted_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact simFig8ClampSanHalted_guardedSMShort (paramsV1 C K idA idB) K Dh encPt encT decT lam
    qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q) A

end Theorems

end Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalSan
