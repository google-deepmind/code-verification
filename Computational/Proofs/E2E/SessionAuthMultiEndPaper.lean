/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiEndBase -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiPot
import Computational.Proofs.E2E.SessionAuthWireEnd
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.SM.GameProofDefs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD
import Computational.Proofs.CryptoGames.SM.Theorem1.Queries
import Computational.Proofs.E2E.RefuseCorrB0Core
import Computational.Proofs.E2E.Relabel.GameEq
import Computational.Proofs.E2E.SpkHop1A
import Computational.Proofs.E2E.SpkHop2A
import Computational.Proofs.HeadlineV1.CouplingV1
import Computational.Proofs.HeadlineV1.SignedRefineC
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.ReductionDsl.PubRed
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAuxSize
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds

/-!
# Multi-Session Ideal-Cutoff (`multiSessEndWinProb = 0`) Proofs for `DeliverForgePaper`

Proves `multiSessEndWinProb_redFSAuthDFPaperMulti_eq_zero` (single-epoch Stage-2). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiEnd

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party AEADScheme)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.SM.Construction (
  redFSAuthDFPaperMulti redFSAuthDFPaperMultiBucket)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff MultiSessPubFsAdv multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_isQueryBoundP_sessQueryAt)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessEndWinProb)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiGen)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (
  fwd lazyInit lazyInit_run_none' lazyInit_run_some'
  sessLift sessLift_inl sessLift_inr sessLiftCore multiSessSpec)
open Computational.Proofs.E2E.SessionAuthMultiPot (
  redFSAuthDFShiftedPaperMultiGen_sess_isQueryBoundP
  redFSAuthDFPaperMulti_sess_isQueryBoundP
  redFSAuthDFPaperMultiBucket_sess_isQueryBoundP)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run query_eq_liftM)
open _root_.CryptoGames.SM.Construction (
  Header Mode FSMultiState FSMultiDFBucketState FSMultiBook
  liftFSMulti liftFSMultiDFBucket lookupMultiF lookupMultiDFBucketF
  regSessMulti regSessOptMulti regSessMultiDFBucket regSessOptMultiDFBucket
  rootFSMulti rootFSMultiDFBucketPaper hooksFSMulti hooksFSMultiDFBucketPaper
  initFSMultiRaw initFSMultiDFBucketPaper runFSMultiDFPaper
  inStage2BucketGen bucketAuthCfgGen postLeakDFBucket)
open _root_.CryptoGames.SM.Engine (
  VP EState Hooks liftH abortE vSend vRecv commitE
  transmitE challE deliverE injectE coinsE authOut)
open _root_.CryptoGames.SM.Construction.DeliverForge (
  deliverForgeE corrEPaper corrEPaperBucket corrEShiftedPaper
  transmitEBucket challEBucket implEDFPaper implEDFShiftedPaperGen
  implEDFPaperBucketRaw implEDFPaperBucket engRunDFPaperBucket withWinEpDF authOutBucket)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  runFSMultiDFShiftedPaper)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec fsInit fsImpl)
open _root_.CryptoVerification.E2E.Signed.SessionWire (
  hpIdeal kind_hpIdeal sessQueryAt allSessions_hp_eq_hpIdeal_main allSessions_hp_eq_hpIdeal_la)
open _root_.CryptoGames.Ratchet.LibsignalInst (
  LibsignalCiphertextWithSalt32 lIdeal lAeadR lChainPRG lPubOf)
open _root_.CryptoGames.FSAEAD.Thm5 (
  HState HSt DG decIdx encIdxWith genUpTo receiveH
  transmitHWith challengeHWith corruptSenderH corruptReceiverH deliverH injectH
  getH getH_run onH modifyH modifyH_run hInit)
open _root_.CryptoGames.FSAEAD.Thm5.Ends (
  mem_support_genUpTo mem_support_encIdx mem_support_senderKey
  mem_support_receiveH_none mem_support_receiveH_some)
open _root_.CryptoGames.SM.Construction.AuthL11 (evalDist_bind_eq_zero)
open _root_.CryptoGames.FSAEAD (ReceiveResult withPub)
open _root_.CryptoGames.FSAEAD.Thm5 (Slot)
open _root_.CryptoGames.SM (Config GameState Pos Record healedBy)
open _root_.CryptoGames.SM.Construction (PartyState mkParties)
open _root_.CryptoGames.SM.Engine (Ctx Policy)

section PaperMultiEndZero

set_option linter.unusedSimpArgs false
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private abbrev PaperVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
    (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)

private abbrev PaperCtx (Pt : Type) (ℓ : ℕ) :=
  Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
    (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev PaperHState (Pt : Type) :=
  FSMultiState Pt (BitVec 256) (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32)

private abbrev PaperEState (Pt : Type) (ℓ : ℕ) :=
  EState (PaperVP Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) (PaperHState Pt)

/-! ## 1. `la = true`: Lookahead Safety (`lfWin = false`) -/

section PaperLaTrue

attribute [local irreducible] PubLaSafe

private theorem implEDFPaper_step_lfWin_la
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (N Δcka qep : ℕ) (mo : Mode) (q_in : _) (es : PaperEState Pt ℓ) (hlf : es.h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
      ((implEDFPaper (hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka mo false true)
        (2 + Δcka) qep maxForwardJumps mo.cfg mo.policy q_in).run es) := by
  let cka := dhScheme Dh; let prng := CryptoGames.Ratchet.rootPRNG C.F encPt
  rcases q_in with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · simp only [implEDFPaper, QueryImpl.add_apply, coinsE]
    exact (stateT_lift_la_safe C ℓ encT idOf N _ es).mono fun _ hp => hp ▸ hlf
  · simp only [implEDFPaper, QueryImpl.add_apply, transmitE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some s₁ =>
        dsimp only; split_ifs
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf
        · rw [StateT.run_bind]
          refine (liftH_la_safe C ℓ encT idOf N _ es (vSend_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
            Δcka mo false s₁ P (s₁.st P) m none r es.h hlf)).bind fun ⟨res, _⟩ hlf₁ => ?_
          cases res <;> simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;>
            exact PubLaSafe.pure hlf₁
  · simp only [implEDFPaper, QueryImpl.add_apply, challE, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases h0 : (es.abort || es.g.win) = true
    · simp only [h0, ↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure hlf
    · simp only [Bool.not_eq_true _ |>.mp h0, Bool.false_eq_true, ↓reduceIte]
      cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some s₁ =>
        dsimp only
        by_cases h1 : (!(s₁.safeCh (2 + Δcka) P) || !((mo.cfg (M := LibsignalMsgPublicPart × Plain ℓ)).challAllowedIn (s₁.epoch P))) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [Bool.not_eq_true _ |>.mp h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : mo.policy.leakDoom es.g s₁ = true
          · simp only [h2, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf
          · simp only [Bool.not_eq_true _ |>.mp h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
            refine (liftH_la_safe C ℓ encT idOf N _ es (vSend_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
              Δcka mo false s₁ P (s₁.st P) _ (some (m₀, m₁)) r es.h hlf)).bind fun ⟨res, _⟩ hlf₁ => ?_
            cases res <;> simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;>
              exact PubLaSafe.pure hlf₁
  · simp only [implEDFPaper, QueryImpl.add_apply, deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some r =>
        rw [StateT.run_bind]
        refine (liftH_la_safe C ℓ encT idOf N _ es (vRecv_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
          Δcka mo false es.g P (es.g.st P) c (some r) es.h hlf)).bind fun ⟨res, _⟩ hlf₁ => ?_
        rcases res with _ | (_ | _)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
        · dsimp only; split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;>
            exact PubLaSafe.pure hlf₁
        · simp only [commitE, liftH_run_eq, hooksFSMulti, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify]
          exact PubLaSafe.pure hlf₁
  · simp only [implEDFPaper, QueryImpl.add_apply, injectE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · rw [StateT.run_bind]
      refine (liftH_la_safe C ℓ encT idOf N _ es (vRecv_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
        Δcka mo false es.g P (es.g.st P) c none es.h hlf)).bind fun ⟨res, _⟩ hlf₁ => ?_
      rcases res with _ | (_ | ⟨_, _, _, _⟩)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
      · dsimp only; split_ifs <;>
          simp only [commitE, liftH_run_eq, hooksFSMulti, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify] <;>
          exact PubLaSafe.pure hlf₁
  · simp only [implEDFPaper, QueryImpl.add_apply, corrEPaper, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf
    · rw [StateT.run_bind]
      refine (liftH_la_safe C ℓ encT idOf N _ es (hooksFSMulti_reveal_la_safe C ℓ encT idOf N cka prng
        Δcka mo false es.g P (es.g.st P) es.h hlf)).bind fun ⟨res, _⟩ hlf₁ => ?_
      cases res <;> simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure] <;>
        exact PubLaSafe.pure hlf₁
  · simp only [implEDFPaper, QueryImpl.add_apply, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some _ =>
        dsimp only; split_ifs
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · rw [StateT.run_bind]
          refine (liftH_la_safe C ℓ encT idOf N _ es (vRecv_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
            Δcka mo false es.g P (es.g.st P) c' none es.h hlf)).bind fun ⟨res, _⟩ hlf₁ => ?_
          rcases res with _ | (_ | ⟨_, _, _, _⟩)
          · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
          · dsimp only; split_ifs <;>
              simp only [commitE, liftH_run_eq, hooksFSMulti, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify] <;>
              exact PubLaSafe.pure hlf₁

private theorem redFSAuthDFPaperMulti_la_true_zero
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (N Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N true
      (redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep true tL t A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hsim : ∀ (oa : OracleComp _ Bool) (es₀ : PaperEState Pt ℓ), es₀.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
        ((simulateQ (implEDFPaper (hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false true)
          (2 + Δcka) qep maxForwardJumps (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy) oa).run es₀) := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ hlf₀; simp only [simulateQ_pure, StateT.run_pure]; exact PubLaSafe.pure hlf₀
    | query_bind q_in _ ih =>
      intro es₀ hlf₀; simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
      exact (implEDFPaper_step_lfWin_la C ℓ Dh encPt encT idOf N Δcka qep ⟨true, tL, t⟩ q_in es₀ hlf₀).bind
        fun ⟨ans, es₁⟩ hlf₁ => ih ans es₁ hlf₁
  have hred : PubLaSafe C ℓ encT idOf N (fun b => b = false)
      (redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep true tL t A) := by
    unfold redFSAuthDFPaperMulti runFSMultiDFPaper; rw [bind_assoc]
    refine (initFSMultiRaw_la_safe C ℓ encT idOf N (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      lam ⟨true, tL, t⟩ false).bind fun es₀ hlf₀ => (hsim A es₀ hlf₀).bind fun _ hlf => ?_
    simp only [↓reduceIte]; exact PubLaSafe.pure hlf
  intro w hw; unfold PubLaSafe at hred; exact (hred (fun _ => false) (fun _ => none) (fun _ _ h => nomatch h) w hw).1

end PaperLaTrue

/-! ## 2. `la = false`: Joint Invariant `MainActiveInv` & Engine Induction -/

private def SessPinOpt {ℓ : ℕ} (t : ℕ) (es : PaperEState Pt ℓ) : Option ℕ → Prop
  | none => ∀ P, (es.g.st P).vR t = none
  | some s₀ =>
    (∀ P v, (es.g.st P).vR t = some v → v = .inr s₀) ∧
    (0 < t → ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some s₀) ∧
      (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).curCkaMsg = some Tc) ∧
      (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.1.2 = some Tc))

private theorem SessPinOpt.congr_cache {ℓ : ℕ} {t : ℕ} {es : PaperEState Pt ℓ} {hs' : PaperHState Pt}
    {sSend : Option ℕ} (h : SessPinOpt t es sSend) (hc : hs'.cache = es.h.cache) :
    SessPinOpt t { es with h := hs' } sSend := by
  cases sSend with | none => exact h | some _ => simpa only [SessPinOpt, hc] using h

private abbrev SessStInv {ℓ : ℕ} (Δcka t : ℕ) (g : PaperCtx Pt ℓ) (st : IdealHSt Pt ℓ) : Prop :=
  st.1.ended = false ∧
  (∀ r_fs ∈ st.1.inTransit, r_fs.ct.1 = r_fs.idx ∧ r_fs.idx ≤ st.1.lastSentIdx) ∧
  (∀ r ∈ g.trans, r.pos.epoch = t → r.pos.idx ≤ st.1.lastSentIdx) ∧
  (healedBy g.tL (2 + Δcka) t = true → st.1.senderCorruptedAt = none ∧
    ∀ r_fs ∈ st.1.inTransit, ∃ m, ⟨⟨Party.senderOf t, t, r_fs.idx⟩, m, (r_fs.ad.1, r_fs.ct)⟩ ∈ g.trans) ∧
  (∀ r ∈ g.trans, r.pos.epoch = t → r.pos ∉ g.comp → st.1.isCompromised r.pos.idx = false ∧
    ∀ r_fs ∈ st.1.inTransit, r_fs.idx = r.pos.idx → (r_fs.ad.1, r_fs.ct) = r.ct)

private abbrev IdleSessInv {ℓ : ℕ} (st : IdealHSt Pt ℓ) : Prop :=
  st.1.ended = false ∧ st.1.senderCorruptedAt = none ∧ st.1.inTransit = [] ∧ st.1.lastSentIdx = 0

private abbrev SafeOrPin {ℓ : ℕ} (Δcka t sIdx : ℕ) (es : PaperEState Pt ℓ) : Prop :=
  healedBy es.g.tL (2 + Δcka) t = true ∨ (∃ P, (es.g.st P).vR t = some (.inr sIdx)) ∨
  (0 < t ∧ (∃ r_hdr ∈ es.g.trans, r_hdr.pos.epoch = t) ∧ ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some sIdx))

private structure MainActiveInv {ℓ : ℕ} (Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop where
  habort : es.abort = false
  hwin : es.g.win = false
  hid : ∀ P, (es.g.st P).id = P
  htcur : ∀ P, (es.g.st P).tcur = es.g.epoch P
  hcache_t : ∀ Tc σc k optIdx, es.h.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx
  hcache_ne : ∀ t' Tc σc k optIdx, t' ≠ t → es.h.cache t' = some (Tc, σc, k, optIdx) → optIdx = none
  hvR_t : ∀ P v, (es.g.st P).vR t = some v → ∃ sIdx, v = .inr sIdx
  hvR_ne : ∀ P t' v, t' ≠ t → (es.g.st P).vR t' = some v → ∃ rs, v = .inl rs
  htrans_wf : ∀ r ∈ es.g.trans, r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ es.g.epoch r.pos.sender ∧ (r.pos.epoch = es.g.epoch r.pos.sender → r.pos.idx ≤ es.g.idx r.pos.sender) ∧
    (r.pos.epoch = t → r.ct.2.1 = r.pos.idx)
  hsess : ∃ sSend : Option ℕ,
    (match sSend with
    | none => es.g.epoch (Party.senderOf t) < t ∧ (∀ P sIdx, (es.g.st P).vS ≠ some (.inr sIdx)) ∧
        (∀ sIdx st, σ sIdx = some st → IdleSessInv st)
    | some s₀ => t ≤ es.g.epoch (Party.senderOf t) ∧
        (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
        (∀ P sIdx, (es.g.st P).vS = some (.inr sIdx) → P = Party.senderOf t ∧ sIdx = s₀ ∧
          ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
            es.g.epoch (Party.senderOf t) = t ∧
            ((σ s₀ = none ∧ es.g.idx (Party.senderOf t) = 0) ∨
              ∃ st, σ s₀ = some st ∧ st.1.lastSentIdx = es.g.idx (Party.senderOf t)))) ∧
        (∀ sIdx st, sIdx ≠ s₀ → σ sIdx = some st → IdleSessInv st) ∧
        (σ s₀ = none → ∀ r ∈ es.g.trans, r.pos.epoch ≠ t) ∧
        (∀ st, σ s₀ = some st → SessStInv Δcka t es.g st)) ∧
    SessPinOpt t es sSend

private theorem MainActiveInv.with_cache {ℓ : ℕ} {Δcka : ℕ} {tL : Option ℕ} {t : ℕ}
    {es : PaperEState Pt ℓ} {σ : ℕ → Option (IdealHSt Pt ℓ)}
    (hact : MainActiveInv Δcka tL t es σ) {hs' : PaperHState Pt} (hc : hs'.cache = es.h.cache) :
    MainActiveInv Δcka tL t { es with h := hs' } σ :=
  { habort := hact.habort, hwin := hact.hwin, hid := hact.hid, htcur := hact.htcur,
    hcache_t := fun _ _ _ _ h => hact.hcache_t _ _ _ _ (hc ▸ h),
    hcache_ne := fun t' _ _ _ _ hne h => hact.hcache_ne t' _ _ _ _ hne (hc ▸ h),
    hvR_t := hact.hvR_t, hvR_ne := hact.hvR_ne, htrans_wf := hact.htrans_wf,
    hsess := let ⟨sSend, hs, hpin⟩ := hact.hsess; ⟨sSend, hs, hpin.congr_cache hc⟩ }

private def MainInv {ℓ : ℕ} (Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  es.abort = true ∨ MainActiveInv Δcka tL t es σ

private theorem authOut_eq_false_of_mainInv {ℓ : ℕ} {Δcka : ℕ} {tL : Option ℕ} {t : ℕ}
    {es : PaperEState Pt ℓ} {σ : ℕ → Option (IdealHSt Pt ℓ)} (hinv : MainInv Δcka tL t es σ) :
    authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy es = false := by
  rcases hinv with hab | hact
  · simp [authOut, hab]
  · simp [authOut, Mode.policy, hact.habort, hact.hwin]

private abbrev FsRecvPost {ℓ : ℕ} (Δcka : ℕ) (tL : Option ℕ) (t sIdx : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) (hdr : Header Pt)
    (e : ℕ × LibsignalCiphertextWithSalt32) (hs₁ : PaperHState Pt)
    (w : ((Option (Option ((RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) ×
      ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × PaperHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  w.1.1.1 = none ∨
  (w.1.1.1 = some none ∧ w.1.1.2.cache = hs₁.cache ∧ ∀ hs', hs'.cache = es.h.cache → MainActiveInv Δcka tL t { es with h := hs' } w.2) ∨
  (∃ i' m' s₀, ∃ (st₀ st' : IdealHSt Pt ℓ),
    w.1.1.1 = some (some (.inr s₀, i', m')) ∧ w.1.1.2.cache = hs₁.cache ∧ sIdx = s₀ ∧ SessPinOpt t es (some s₀) ∧
    t ≤ es.g.epoch (Party.senderOf t) ∧ (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
    (∀ Q idx, (es.g.st Q).vS = some (.inr idx) → Q = Party.senderOf t ∧ idx = s₀ ∧
      ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true → es.g.epoch (Party.senderOf t) = t ∧ st₀.1.lastSentIdx = es.g.idx (Party.senderOf t))) ∧
    (∀ idx st, idx ≠ s₀ → σ idx = some st → IdleSessInv st) ∧ SessStInv Δcka t es.g st₀ ∧
    w.2 = Function.update σ s₀ (some st') ∧ st'.1.ended = false ∧ st'.1.lastSentIdx = st₀.1.lastSentIdx ∧
    st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt ∧ (∀ r_fs ∈ st'.1.inTransit, r_fs ∈ st₀.1.inTransit) ∧
    ((∃ r_fs ∈ st₀.1.inTransit, r_fs.idx = i' ∧ r_fs.ad.1 = hdr ∧ r_fs.ct = e ∧ st'.1.inTransit = st₀.1.inTransit.filter (·.idx != r_fs.idx)) ∨
      (healedBy es.g.tL (2 + Δcka) t = false ∧ ∀ r ∈ es.g.trans, r.pos.epoch = t → r.pos.idx = i' → r.pos ∈ es.g.comp)))

private abbrev FsSendPost {ℓ : ℕ} (Δcka t s₀ : ℕ) (s₁ : PaperCtx Pt ℓ) (hdr : Header Pt)
    (pm : LibsignalMsgPublicPart × Plain ℓ) (hs₁ : PaperHState Pt) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (w : ((Option ((RatchetSenderState (BitVec 256) ⊕ ℕ) × (ℕ × LibsignalCiphertextWithSalt32)) × PaperHState Pt) ×
      (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  w.1.1.1 = none ∨
  ∃ rawCt st₂, let e := (s₁.idx (Party.senderOf t) + 1, rawCt)
    w.1.1.1 = some (.inr s₀, e) ∧ w.1.1.2.cache = hs₁.cache ∧ w.2 = Function.update σ s₀ (some st₂) ∧
    st₂.1.ended = false ∧ st₂.1.lastSentIdx = s₁.idx (Party.senderOf t) + 1 ∧
    (∀ r_fs ∈ st₂.1.inTransit, r_fs.ct.1 = r_fs.idx ∧ r_fs.idx ≤ st₂.1.lastSentIdx) ∧
    ∀ st', let g' := s₁.record (2 + Δcka) (Party.senderOf t) st' ⟨⟨Party.senderOf t, t, s₁.idx (Party.senderOf t) + 1⟩, pm, (hdr, e)⟩ false
      (∀ r ∈ g'.trans, r.pos.epoch = t → r.pos.idx ≤ st₂.1.lastSentIdx) ∧
      (healedBy g'.tL (2 + Δcka) t = true → st₂.1.senderCorruptedAt = none ∧
        ∀ r_fs ∈ st₂.1.inTransit, ∃ m, ⟨⟨Party.senderOf t, t, r_fs.idx⟩, m, (r_fs.ad.1, r_fs.ct)⟩ ∈ g'.trans) ∧
      (∀ r ∈ g'.trans, r.pos.epoch = t → r.pos ∉ g'.comp → st₂.1.isCompromised r.pos.idx = false ∧
        ∀ r_fs ∈ st₂.1.inTransit, r_fs.idx = r.pos.idx → (r_fs.ad.1, r_fs.ct) = r.ct)

private abbrev VRecvPost {ℓ : ℕ} (Δcka : ℕ) (tL : Option ℕ) (t : ℕ) (P : Party)
    (es : PaperEState Pt ℓ) (c : Fig8C Pt) (rec : Option (Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)))
    (w : ((Option (Option (PaperVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × PaperHState Pt) ×
      (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  w.1.1.1 = none ∨
  (w.1.1.1 = some none ∧ MainActiveInv Δcka tL t { es with h := w.1.1.2 } w.2) ∨
  ∃ st' i' m', w.1.1.1 = some (some (st', c.1.1, i', m')) ∧
    (rec = none → c.1.1 = t → (es.g.inTransit P.other c).isSome = false → es.g.trivial (2 + Δcka) ⟨P.other, t, i'⟩ = true) ∧
    (rec = none → (es.g.inTransit P.other c).isSome = false → MainActiveInv Δcka tL t { es with h := w.1.1.2 } w.2) ∧
    (∀ pos : Pos, pos.epoch = c.1.1 →
      (c.1.1 = t → (rec = none ∧ (es.g.inTransit P.other c).isSome = false) ∨
        (∃ r ∈ es.g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c)) →
      MainActiveInv Δcka tL t { es with g := es.g.accept P st' pos, h := w.1.1.2 } w.2)

variable (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)

private theorem initFSMultiRaw_mainInv (lam : Pt) (Δcka : ℕ) (tL : Option ℕ) (t : ℕ) :
    CoinOnly (fun es => MainInv Δcka tL t es (fun _ => none)) C ℓ encT idOf N
      (initFSMultiRaw (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam ⟨true, tL, t⟩ false) := by
  unfold initFSMultiRaw
  refine CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun kr _ =>
    CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ => ?_
  have hrt : CoinOnly (fun p : (BitVec 256 × BitVec 256 × Option Pt) × PaperHState Pt =>
      p.2.cache = (fun _ => none) ∧ p.2.sessions = [] ∧ ((t = 0 ∧ p.1.2.2.isSome = true) ∨ (0 < t ∧ p.1.2.2 = none)))
      C ℓ encT idOf N ((rootFSMulti (CryptoGames.Ratchet.rootPRNG C.F encPt) ⟨true, tL, t⟩ 0 lam
        ((CryptoGames.Ratchet.rootPRNG C.F encPt).init kr)).run {}) := by
    unfold rootFSMulti
    by_cases ht0 : t = 0
    · subst ht0; simp only [Mode.tStar, lt_self_iff_false, ↓reduceIte]; split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ =>
          CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ =>
            by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, rfl, Or.inl ⟨trivial, rfl⟩⟩
      · simp only [StateT.run_bind, lookupMultiF, StateT.run_get, pure_bind, List.lookup_nil, stateT_lift_run, bind_assoc]
        exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ => by
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
          exact CoinOnly.pure ⟨rfl, rfl, Or.inl ⟨trivial, rfl⟩⟩
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      simp only [Mode.tStar, Nat.not_lt_zero, show ¬ (0 = t) by omega, Bool.false_eq_true, ↓reduceIte]; split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ =>
          by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, rfl, Or.inr ⟨hpos, rfl⟩⟩
      · simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, rfl, Or.inr ⟨hpos, rfl⟩⟩
  refine CoinOnly.bind hrt fun ⟨⟨_, _, sid⟩, h₁⟩ ⟨hc₁, hs₁, hsid⟩ => ?_
  dsimp only at hc₁ hs₁ hsid
  rcases hsid with ⟨rfl, hsome⟩ | ⟨hpos, rfl⟩
  · rcases Option.isSome_iff_exists.mp hsome with ⟨ik, rfl⟩
    dsimp only [regSessOptMulti, regSessMulti]
    simp only [StateT.run_map, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_get, hs₁, List.not_mem_nil,
      ↓reduceIte, StateT.run_set, StateT.run_pure, List.length_nil, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
    apply CoinOnly.pure; exact Or.inr
      { habort := rfl, hwin := rfl, hid := fun P => by cases P <;> rfl, htcur := fun P => by cases P <;> rfl,
        hcache_t := fun _ _ _ _ h => by simp [hc₁] at h, hcache_ne := fun _ _ _ _ _ _ h => by simp [hc₁] at h,
        hvR_t := fun P _ hv => by cases P <;> simp [mkParties] at hv; exact ⟨0, hv.symm⟩,
        hvR_ne := fun P _ _ hne hv => by cases P <;> simp [mkParties, hne] at hv,
        htrans_wf := fun _ hr => by simp at hr,
        hsess := ⟨some 0, ⟨le_rfl, fun _ => rfl,
          fun P _ hvS => by cases P <;> simp [mkParties] at hvS; subst hvS; exact ⟨rfl, rfl, fun _ => ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
          fun _ _ _ h => by simp at h, fun _ _ hr => by simp at hr, fun _ h => by simp at h⟩,
          ⟨fun P _ hv => by cases P <;> simp [mkParties] at hv; exact hv.symm, fun h => by omega⟩⟩ }
  · dsimp only [regSessOptMulti]; simp only [StateT.run_pure, pure_bind]
    apply CoinOnly.pure; exact Or.inr
      { habort := rfl, hwin := rfl, hid := fun P => by cases P <;> rfl, htcur := fun P => by cases P <;> rfl,
        hcache_t := fun _ _ _ _ h => by simp [hc₁] at h, hcache_ne := fun _ _ _ _ _ _ h => by simp [hc₁] at h,
        hvR_t := fun P _ hv => by cases P <;> simp [mkParties, Nat.ne_of_gt hpos] at hv,
        hvR_ne := fun P _ _ _ hv => by cases P <;> simp [mkParties] at hv; exact ⟨_, hv.2.symm⟩,
        htrans_wf := fun _ hr => by simp at hr,
        hsess := ⟨none, ⟨hpos, fun P _ => by cases P <;> simp [mkParties], fun _ _ h => by simp at h⟩,
          fun P => by cases P <;> simp [mkParties, Nat.ne_of_gt hpos]⟩ }

private theorem corruptSender_fsRecv_step_mainActiveInv (Δcka : ℕ) (tL : Option ℕ) (t sIdx : ℕ)
    (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : MainActiveInv Δcka tL t es σ) (hnot_heal : healedBy es.g.tL (2 + Δcka) t = false)
    (hsafe_or_pin : SafeOrPin Δcka t sIdx es) {β : Type} (hs : PaperHState Pt)
    (k_cont : Option (RatchetSenderState (BitVec 256)) × PaperHState Pt → OracleComp (PubMultiSpec Pt ℓ) β)
    (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false ((liftFSMulti sIdx CryptoGames.FSAEAD.corruptSenderQuery).run hs >>= k_cont) rc σ)) :
    ∃ ss_out st₁, MainActiveInv Δcka tL t es (Function.update σ sIdx (some st₁)) ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k_cont (some ss_out, hs)) rc (Function.update σ sIdx (some st₁))) := by
  rcases hact.hsess with ⟨none | s₀, hs_inv, hpin⟩
  · rcases hsafe_or_pin with hheal | ⟨P, hvR⟩ | ⟨_, ⟨r_hdr, hr_mem, hr_ep⟩, _⟩
    · rw [hnot_heal] at hheal; cases hheal
    · rw [hpin P] at hvR; cases hvR
    · have hwf := hact.htrans_wf r_hdr hr_mem; have hle := hwf.2.2.1; rw [hwf.2.1, hr_ep] at hle; have := hs_inv.1; omega
  · have hsIdx_eq : sIdx = s₀ := by
      rcases hsafe_or_pin with hheal | ⟨P, hvR⟩ | ⟨hpos, _, _, _, _, hcache⟩
      · rw [hnot_heal] at hheal; cases hheal
      · exact Sum.inr.inj (hpin.1 P (.inr sIdx) hvR)
      · rcases hpin.2 hpos with ⟨_, _, _, hcache', _⟩; rw [hcache] at hcache'
        simp only [Option.some.injEq, Prod.mk.injEq] at hcache'; exact hcache'.2.2.2
    subst hsIdx_eq
    rcases runPubIdeal_liftFSMulti_corruptSender_support C ℓ encT idOf N sIdx hs k_cont rc σ w hw with ⟨u, hu, hwu⟩
    have hcs_body : ∀ (st₀ : IdealHSt Pt ℓ) (v0 : Option (RatchetSenderState (BitVec 256)) × IdealHSt Pt ℓ),
        u = (v0.1, some v0.2) → (σ sIdx = none → st₀.1.lastSentIdx = 0 ∧ ∀ r0 ∈ es.g.trans, r0.pos.epoch ≠ t) →
        (∀ st_ex, σ sIdx = some st_ex → st₀ = st_ex) → SessStInv Δcka t es.g st₀ →
        v0 ∈ support ((corruptSenderH (m := ProbComp) (lChainPRG C.F) (hpIdeal N false) ()).run st₀) →
        ∃ ss_out st₁, MainActiveInv Δcka tL t es (Function.update σ sIdx (some st₁)) ∧
          w ∈ support (runPubIdeal C ℓ encT idOf N false (k_cont (some ss_out, hs)) rc (Function.update σ sIdx (some st₁))) := by
      intro st₀ v0 hu_eq hif_none hif_some hst0 hu_cs
      rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ v0.2 v0.1 hst0.1 hu_cs with
        ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
      rcases Option.isSome_iff_exists.mp hsome_res with ⟨ss_out, hu1⟩
      refine ⟨ss_out, v0.2,
        { habort := hact.habort, hwin := hact.hwin, hid := hact.hid, htcur := hact.htcur,
          hcache_t := hact.hcache_t, hcache_ne := hact.hcache_ne, hvR_t := hact.hvR_t, hvR_ne := hact.hvR_ne,
          htrans_wf := hact.htrans_wf, hsess := ⟨some sIdx, ⟨hs_inv.1, hs_inv.2.1, ?_, ?_, by intro h; simp at h, ?_⟩, hpin⟩ },
        by simpa only [hu_eq, hu1] using hwu⟩
      · intro Q idx hvSQ; rcases hs_inv.2.2.1 Q idx hvSQ with ⟨rfl, rfl, hsendQ⟩
        refine ⟨rfl, rfl, fun hsIn => ?_⟩
        rcases hsendQ hsIn with ⟨hep_t, ⟨hnone, hidx0⟩ | ⟨st_ex, hsome, hls_ex⟩⟩
        · exact ⟨hep_t, Or.inr ⟨v0.2, by simp, hls₁.trans ((hif_none hnone).1.trans hidx0.symm)⟩⟩
        · have hst_eq := hif_some st_ex hsome; subst hst_eq; exact ⟨hep_t, Or.inr ⟨v0.2, by simp, hls₁.trans hls_ex⟩⟩
      · intro idx st hne hst; rw [Function.update_of_ne hne] at hst; exact hs_inv.2.2.2.1 idx st hne hst
      · intro st hst; simp only [Function.update_self, Option.some.injEq] at hst; subst hst
        refine ⟨hend₁, fun r_fs hr_fs => by rw [hit₁] at hr_fs; rw [hls₁]; exact hst0.2.1 r_fs hr_fs,
          fun r0 hr0 hep0 => hls₁ ▸ hst0.2.2.1 r0 hr0 hep0,
          fun hh => Bool.noConfusion (hnot_heal.symm.trans hh), fun r0 hr0 hep0 hnc0 => ?_⟩
        rcases hst0.2.2.2.2 r0 hr0 hep0 hnc0 with ⟨hc_f, hct_m⟩
        have hle_ls := hst0.2.2.1 r0 hr0 hep0
        refine ⟨?_, fun r_fs hr_fs => hct_m r_fs (hit₁ ▸ hr_fs)⟩
        cases hsc0 : st₀.1.senderCorruptedAt with
        | none => simp [HState.isCompromised, hsc₁, hsc0, Nat.not_lt.mpr hle_ls]
        | some j0 => simpa [HState.isCompromised, hsc₁, hsc0] using hc_f
    cases hσ0 : σ sIdx with
    | none =>
      rw [hσ0] at hu; simp only [lazyInit_run_none', fsInit, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hu
      rcases hu with ⟨b, _, v0, hv0, hvu⟩
      exact hcs_body (hInit b .unknown) v0 hvu (fun _ => ⟨rfl, hs_inv.2.2.2.2.1 hσ0⟩)
        (fun _ h => by rw [hσ0] at h; cases h)
        ⟨rfl, by simp [hInit], fun r0 hr0 hep0 => (hs_inv.2.2.2.2.1 hσ0 r0 hr0 hep0).elim,
          fun _ => ⟨rfl, by simp [hInit]⟩, fun r0 hr0 hep0 _ => (hs_inv.2.2.2.2.1 hσ0 r0 hr0 hep0).elim⟩ hv0
    | some st₀ =>
      rw [hσ0, lazyInit_run_some', map_eq_bind_pure_comp, MonadAttach.mem_support_bind] at hu
      rcases hu with ⟨v0, hv0, hvu⟩; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hvu
      exact hcs_body st₀ v0 hvu (fun h => by rw [hσ0] at h; cases h)
        (fun _ h => Option.some.inj (hσ0.symm.trans h)) (hs_inv.2.2.2.2.2 st₀ hσ0) hv0

private theorem fsRecv_inr_step_post (Δcka : ℕ) (tL : Option ℕ) (t sIdx : ℕ) (P : Party)
    (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : MainActiveInv Δcka tL t es σ) (hsafe_or_pin : SafeOrPin Δcka t sIdx es)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (rec : Option (Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))) (hs₁ : PaperHState Pt)
    (w : ((Option (Option ((RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) ×
      ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × PaperHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      (((hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false).fsRecv
        es.g P t (.inr sIdx) hdr e rec).run hs₁) rc σ)) :
    FsRecvPost Δcka tL t sIdx es σ hdr e hs₁ w := by
  have hrej_pres : ∀ (σ_cur : ℕ → Option (IdealHSt Pt ℓ)), MainActiveInv Δcka tL t es σ_cur → ∀ st₀ st',
      (σ_cur sIdx = some st₀ ∨ (σ_cur sIdx = none ∧ ∃ b, st₀ = hInit b .unknown)) →
      st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt → st'.1.lastSentIdx = st₀.1.lastSentIdx →
      st'.1.ended = st₀.1.ended → st'.1.inTransit = st₀.1.inTransit →
      ∀ hs', hs'.cache = es.h.cache → MainActiveInv Δcka tL t { es with h := hs' } (Function.update σ_cur sIdx (some st')) := by
    intro σ_cur hact_cur st₀ st' hst₀ hsc hls hend hit hs' hcache
    refine
      { habort := hact_cur.habort, hwin := hact_cur.hwin, hid := hact_cur.hid, htcur := hact_cur.htcur,
        hcache_t := fun _ _ _ _ hc => hact_cur.hcache_t _ _ _ _ (hcache ▸ hc),
        hcache_ne := fun t' _ _ _ _ hne hc => hact_cur.hcache_ne t' _ _ _ _ hne (hcache ▸ hc),
        hvR_t := hact_cur.hvR_t, hvR_ne := hact_cur.hvR_ne, htrans_wf := hact_cur.htrans_wf, hsess := ?_ }
    rcases hact_cur.hsess with ⟨none | s₀, hs, hpin⟩
    · refine ⟨none, ⟨hs.1, hs.2.1, fun j st hj => ?_⟩, hpin.congr_cache hcache⟩
      by_cases heq : j = sIdx
      · subst heq; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
        rcases hst₀ with hsome | ⟨_, b, rfl⟩
        · rcases hs.2.2 j st₀ hsome with ⟨he, hc, hi, hl⟩; exact ⟨hend.trans he, hsc.trans hc, hit.trans hi, hls.trans hl⟩
        · exact ⟨hend, hsc, hit, hls⟩
      · rw [Function.update_of_ne heq] at hj; exact hs.2.2 j st hj
    · refine ⟨some s₀, ⟨hs.1, hs.2.1, ?_, ?_, ?_, ?_⟩, hpin.congr_cache hcache⟩
      · intro Q idx hvS; rcases hs.2.2.1 Q idx hvS with ⟨hQ, hidx, hsend⟩
        refine ⟨hQ, hidx, fun hsIn => ?_⟩
        rcases hsend hsIn with ⟨hep, ⟨hnone, hidx0⟩ | ⟨st, hsome, hl⟩⟩
        · refine ⟨hep, ?_⟩; by_cases heq : s₀ = sIdx
          · subst heq; rcases hst₀ with hsome | ⟨_, _, rfl⟩
            · rw [hnone] at hsome; cases hsome
            · exact Or.inr ⟨st', by simp, hls.trans hidx0.symm⟩
          · exact Or.inl ⟨by simp [Function.update_of_ne heq, hnone], hidx0⟩
        · refine ⟨hep, ?_⟩; by_cases heq : s₀ = sIdx
          · subst heq; rcases hst₀ with hsome' | ⟨hnone, _⟩
            · rw [hsome] at hsome'; injection hsome' with hst_eq; subst hst_eq; exact Or.inr ⟨st', by simp, hls.trans hl⟩
            · rw [hsome] at hnone; cases hnone
          · exact Or.inr ⟨st, by simp [Function.update_of_ne heq, hsome], hl⟩
      · intro j st hj_ne hj; by_cases heq : j = sIdx
        · subst heq; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
          rcases hst₀ with hsome | ⟨_, _, rfl⟩
          · rcases hs.2.2.2.1 j st₀ hj_ne hsome with ⟨he, hc, hi, hl⟩; exact ⟨hend.trans he, hsc.trans hc, hit.trans hi, hls.trans hl⟩
          · exact ⟨hend, hsc, hit, hls⟩
        · rw [Function.update_of_ne heq] at hj; exact hs.2.2.2.1 j st hj_ne hj
      · intro hnone; by_cases heq : s₀ = sIdx
        · subst heq; simp at hnone
        · rw [Function.update_of_ne heq] at hnone; exact hs.2.2.2.2.1 hnone
      · intro st hst; by_cases heq : s₀ = sIdx
        · subst heq; simp only [Function.update_self, Option.some.injEq] at hst; subst hst
          rcases hst₀ with hsome | ⟨hnone, _, rfl⟩
          · dsimp only [SessStInv]; rw [hsc, hls, hend, hit]; have h5 := hs.2.2.2.2.2 st₀ hsome
            exact ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, fun r hr hep hnc =>
              ⟨by simpa [HState.isCompromised, hsc] using (h5.2.2.2.2 r hr hep hnc).1, (h5.2.2.2.2 r hr hep hnc).2⟩⟩
          · have hno_t := hs.2.2.2.2.1 hnone
            exact ⟨hend, by simp [hit, hInit], fun r hr hep => (hno_t r hr hep).elim,
              fun _ => ⟨hsc, by simp [hit, hInit]⟩, fun r hr hep _ => (hno_t r hr hep).elim⟩
        · rw [Function.update_of_ne heq] at hst; exact hs.2.2.2.2.2 st hst
  have hmust_s₀ : ∀ (σ_cur : ℕ → Option (IdealHSt Pt ℓ)), MainActiveInv Δcka tL t es σ_cur →
      (∀ idx, idx ≠ sIdx → σ_cur idx = σ idx) → ∀ st₀,
      (σ_cur sIdx = some st₀ ∨ (σ_cur sIdx = none ∧ ∃ b, st₀ = hInit b .unknown)) →
      ((∃ r_fs, r_fs ∈ st₀.1.inTransit) ∨ (∃ i', st₀.1.isCompromised i' = true)) →
      ∃ s₀, sIdx = s₀ ∧ SessPinOpt t es (some s₀) ∧ t ≤ es.g.epoch (Party.senderOf t) ∧
        (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
        (∀ Q idx, (es.g.st Q).vS = some (.inr idx) → Q = Party.senderOf t ∧ idx = s₀ ∧
          ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true → es.g.epoch (Party.senderOf t) = t ∧ st₀.1.lastSentIdx = es.g.idx (Party.senderOf t))) ∧
        (∀ idx st, idx ≠ s₀ → σ idx = some st → IdleSessInv st) ∧ SessStInv Δcka t es.g st₀ := by
    intro σ_cur hact_cur hσ_ne st₀ hst₀ hact_ev
    rcases hst₀ with hsome | ⟨_, b, rfl⟩
    · rcases hact_cur.hsess with ⟨none | s₀, hs, hpin⟩
      · rcases hs.2.2 sIdx st₀ hsome with ⟨_, hsc, hit, _⟩
        rcases hact_ev with ⟨_, hr⟩ | ⟨i', hc⟩
        · simp [hit] at hr
        · rw [isCompromised_of_senderCorruptedAt_none st₀.1 hsc i'] at hc; cases hc
      · by_cases heq : sIdx = s₀
        · subst heq
          refine ⟨sIdx, rfl, hpin, hs.1, hs.2.1, fun Q idx hvS => ?_,
            fun idx st hne hst => hs.2.2.2.1 idx st hne ((hσ_ne idx hne).trans hst), hs.2.2.2.2.2 st₀ hsome⟩
          rcases hs.2.2.1 Q idx hvS with ⟨hQ, hidx, hsend⟩
          refine ⟨hQ, hidx, fun hsIn => ?_⟩
          rcases hsend hsIn with ⟨hep, ⟨hnone, _⟩ | ⟨st_s, hst_s, hls_s⟩⟩
          · rw [hsome] at hnone; cases hnone
          · rw [hsome] at hst_s; injection hst_s with hst_eq; subst hst_eq; exact ⟨hep, hls_s⟩
        · rcases hs.2.2.2.1 sIdx st₀ heq hsome with ⟨_, hsc, hit, _⟩
          rcases hact_ev with ⟨_, hr⟩ | ⟨i', hc⟩
          · simp [hit] at hr
          · rw [isCompromised_of_senderCorruptedAt_none st₀.1 hsc i'] at hc; cases hc
    · rcases hact_ev with ⟨_, hr⟩ | ⟨_, hc⟩
      · simp [hInit] at hr
      · simp [hInit, HState.isCompromised] at hc
  have hct_idx_at : ∀ st₀, (σ sIdx = some st₀ ∨ (σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown)) →
      ∀ r_fs ∈ st₀.1.inTransit, r_fs.ct.1 = r_fs.idx := fun st₀ hst₀ => by
    rcases hst₀ with hsome | ⟨_, _, rfl⟩
    · rcases hact.hsess with ⟨none | s₀, hs, _⟩
      · rcases hs.2.2 sIdx st₀ hsome with ⟨_, _, hit, _⟩; simp [hit]
      · by_cases heq : sIdx = s₀
        · subst heq; exact fun r hr => ((hs.2.2.2.2.2 st₀ hsome).2.1 r hr).1
        · rcases hs.2.2.2.1 sIdx st₀ heq hsome with ⟨_, _, hit, _⟩; simp [hit]
    · simp [hInit]
  dsimp only [hooksFSMulti] at hw; rw [StateT.run_bind, StateT.run_get, pure_bind] at hw; dsimp only at hw
  generalize List.find? _ ((hs₁.book sIdx).getD {}).fsTrans = matched at hw
  cases matched with
  | some m0 =>
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_pure, pure_bind, Bool.not_true, Option.isSome_some] at hw
    rcases runPubIdeal_liftFSMulti_deliver_support C ℓ encT idOf N sIdx hdr e hs₁ _ rc σ w hw with ⟨_, hw_none⟩ | ⟨p, _, u, hu, hwu⟩
    · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_none; subst hw_none; exact Or.inl rfl
    · have hdl_body : ∀ (st₀ : IdealHSt Pt ℓ) (v0 : Option (ReceiveResult (Plain ℓ)) × IdealHSt Pt ℓ),
          u = (v0.1, some v0.2) → (σ sIdx = some st₀ ∨ (σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown)) →
          v0 ∈ support ((deliverH (m := ProbComp) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
            (hpIdeal N false) (DG (lChainPRG C.F)) none ((hdr, p), e)).run st₀) → FsRecvPost Δcka tL t sIdx es σ hdr e hs₁ w := by
        intro st₀ v0 hu_eq hst₀ hu_dl; rw [hu_eq] at hwu
        rcases deliverH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((hdr, p), e) st₀ v0.2 v0.1 (hct_idx_at st₀ hst₀) hu_dl with
          ⟨hu1, _⟩ | ⟨r_fs, hr_fs, had, hct, hsc, hls, hend, ⟨hu1, hit⟩ | ⟨mo', hu1, hit_f⟩⟩
        · simp only [hu1, Option.map_none, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu
          subst hwu; exact Or.inl rfl
        · simp only [hu1, Option.map_some, withPub, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu
          subst hwu; exact Or.inr (Or.inl ⟨rfl, rfl, hrej_pres σ hact st₀ v0.2 hst₀ hsc hls hend hit⟩)
        · rcases hmust_s₀ σ hact (fun _ _ => rfl) st₀ hst₀ (Or.inl ⟨r_fs, hr_fs⟩) with ⟨s₀, rfl, hpin₀, hle, heqvS, hvS, hne, h5₀⟩
          simp only [hu1, Option.map_some, withPub, StateT.run_bind, StateT.run_get, pure_bind,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify] at hwu
          have hsub : ∀ r' ∈ v0.2.1.inTransit, r' ∈ st₀.1.inTransit := fun r' hr' => by rw [hit_f, List.mem_filter] at hr'; exact hr'.1
          cases mo' <;> cases rec
          all_goals simp only [Option.map_none, Option.map_some, StateT.run_pure, runPubIdeal, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hwu; subst hwu
          · exact Or.inl rfl
          all_goals exact Or.inr (Or.inr ⟨r_fs.idx, _, sIdx, st₀, v0.2, rfl, rfl, rfl, hpin₀, hle, heqvS, hvS, hne, h5₀,
            rfl, hend.trans h5₀.1, hls, hsc, hsub, Or.inl ⟨r_fs, hr_fs, rfl, congrArg Prod.fst had, hct, hit_f⟩⟩)
      cases hσ0 : σ sIdx with
      | none =>
        rw [hσ0] at hu; simp only [lazyInit_run_none', fsInit, bind_assoc, pure_bind,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hu
        rcases hu with ⟨b, _, v0, hv0, hvu⟩; exact hdl_body (hInit b .unknown) v0 hvu (Or.inr ⟨hσ0, b, rfl⟩) hv0
      | some st₀ =>
        rw [hσ0, lazyInit_run_some', map_eq_bind_pure_comp, MonadAttach.mem_support_bind] at hu
        rcases hu with ⟨v0, hv0, hvu⟩; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hvu
        exact hdl_body st₀ v0 hvu (Or.inl hσ0) hv0
  | none =>
    have hij_tail : ∀ hs_cur (σ_cur : ℕ → Option (IdealHSt Pt ℓ)), hs_cur.cache = hs₁.cache →
        MainActiveInv Δcka tL t es σ_cur → (∀ idx, idx ≠ sIdx → σ_cur idx = σ idx) →
        (∀ v_up, Function.update σ_cur sIdx v_up = Function.update σ sIdx v_up) → ∀ k_ij,
        (∀ idx0 mo0 hs_k, k_ij (some (.accepted idx0 mo0), hs_k) =
          (StateT.run (do
            let s1 : PaperHState Pt ← get; let bk1 := (s1.book sIdx).getD {}
            if false && (none : Option (ℕ × Header Pt × (ℕ × LibsignalCiphertextWithSalt32))).isNone && (!bk1.sCorr) && bk1.fsCount < idx0 then
              modify fun (s : PaperHState Pt) => { s with lfWin := true }; return none
            else
              let drop := ((none : Option (ℕ × Header Pt × (ℕ × LibsignalCiphertextWithSalt32))).map (·.1)).getD idx0
              modify fun (s : PaperHState Pt) => let b := (s.book sIdx).getD {}
                { s with book := Function.update s.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }) }
              match mo0, rec with
              | some m, _ => return some (some (Sum.inr sIdx, idx0, m))
              | none, some r => return some (some (Sum.inr sIdx, idx0, r.msg))
              | none, none => return none) hs_k)) →
        (∀ hs_k, k_ij (none, hs_k) = pure (none, hs_k)) → (∀ hs_k, k_ij (some .rejected, hs_k) = pure (some none, hs_k)) →
        w ∈ support (runPubIdeal C ℓ encT idOf N false ((liftFSMulti sIdx (CryptoGames.FSAEAD.injectQuery hdr e)).run hs_cur >>= k_ij) rc σ_cur) →
        FsRecvPost Δcka tL t sIdx es σ hdr e hs₁ w := by
      intro hs_cur σ_cur hc_cur hact_cur hσ_ne hσ_up k_ij hk_acc hk_none hk_rej hw_ij
      rcases runPubIdeal_liftFSMulti_inject_support C ℓ encT idOf N sIdx hdr e hs_cur k_ij rc σ_cur w hw_ij with
        ⟨_, hw_none⟩ | ⟨p, _, u, hu, hwu⟩
      · cases hrc : rc sIdx <;>
          simp only [hrc, Bool.false_eq_true, ↓reduceIte, hk_none, hk_rej, runPubIdeal, simulateQ_pure, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at hw_none <;> subst hw_none
        · exact Or.inr (Or.inl ⟨rfl, hc_cur, fun hs' hc => hact_cur.with_cache hc⟩)
        · exact Or.inl rfl
      · have hij_body : ∀ (st₀ : IdealHSt Pt ℓ) (v0 : Option (ReceiveResult (Plain ℓ)) × IdealHSt Pt ℓ),
            u = (v0.1, some v0.2) → (σ_cur sIdx = some st₀ ∨ (σ_cur sIdx = none ∧ ∃ b, st₀ = hInit b .unknown)) →
            v0 ∈ support ((injectH (m := ProbComp) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
              (hpIdeal N false) (DG (lChainPRG C.F)) none ((hdr, p), e)).run st₀) → FsRecvPost Δcka tL t sIdx es σ hdr e hs₁ w := by
          intro st₀ v0 hu_eq hst₀ hu_ij; rw [hu_eq] at hwu
          have hspec := injectH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((hdr, p), e) st₀ v0.2 v0.1 hu_ij
          cases hu1 : v0.1 with
          | none =>
            simp only [hu1, Option.map_none, hk_none, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwu
            subst hwu; exact Or.inl rfl
          | some rr =>
            cases rr with
            | rejected =>
              have hit := hspec.2.2.2.2.2 (by intro _ _ h; rw [hu1] at h; simp at h)
              simp only [hu1, Option.map_some, withPub, hk_rej, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwu
              subst hwu; exact Or.inr (Or.inl ⟨rfl, hc_cur, hrej_pres σ_cur hact_cur st₀ v0.2 hst₀ hspec.1 hspec.2.1 hspec.2.2.1 hit⟩)
            | accepted idx0 mo0 =>
              have hcomp := (hspec.2.2.2.2.1 idx0 mo0 hu1).2
              rcases hmust_s₀ σ_cur hact_cur hσ_ne st₀ hst₀ (Or.inr ⟨idx0, hcomp⟩) with ⟨s₀, rfl, hpin₀, hle, heqvS, hvS, hne, h5₀⟩
              have hnot_heal : healedBy es.g.tL (2 + Δcka) t = true → False := fun hh => by
                rw [isCompromised_of_senderCorruptedAt_none st₀.1 (h5₀.2.2.2.1 hh).1 idx0] at hcomp; cases hcomp
              simp only [hu1, Option.map_some, withPub, hk_acc, StateT.run_bind, StateT.run_get,
                pure_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify] at hwu
              cases mo0 <;> cases rec
              all_goals simp only [Option.map_none, Option.map_some, StateT.run_pure, runPubIdeal, simulateQ_pure,
                support_pure, Set.mem_singleton_iff] at hwu; subst hwu
              · exact Or.inl rfl
              all_goals exact Or.inr (Or.inr ⟨idx0, _, sIdx, st₀, v0.2, rfl, hc_cur, rfl, hpin₀, hle, heqvS, hvS, hne,
                h5₀, hσ_up _, hspec.2.2.1.trans h5₀.1, hspec.2.1, hspec.1, hspec.2.2.2.1,
                Or.inr ⟨Bool.eq_false_iff.mpr hnot_heal, fun r hr hep hidx =>
                  Classical.byContradiction fun hnc => Bool.noConfusion ((h5₀.2.2.2.2 r hr hep hnc).1.symm.trans (hidx ▸ hcomp))⟩⟩)
        cases hσ0 : σ_cur sIdx with
        | none =>
          rw [hσ0] at hu; simp only [lazyInit_run_none', fsInit, bind_assoc, pure_bind,
            MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hu
          rcases hu with ⟨b, _, v0, hv0, hvu⟩; exact hij_body (hInit b .unknown) v0 hvu (Or.inr ⟨hσ0, b, rfl⟩) hv0
        | some st₀ =>
          rw [hσ0, lazyInit_run_some', map_eq_bind_pure_comp, MonadAttach.mem_support_bind] at hu
          rcases hu with ⟨v0, hv0, hvu⟩; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hvu
          exact hij_body st₀ v0 hvu (Or.inl hσ0) hv0
    by_cases hguard_cs : (!(healedBy es.g.tL (2 + Δcka) t) && !((hs₁.book sIdx).getD {}).sCorr) = true
    · have hnot_heal : healedBy es.g.tL (2 + Δcka) t = false :=
        Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp hguard_cs).1
      simp only [Option.isNone_none, Bool.true_and, hguard_cs, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hw
      rcases corruptSender_fsRecv_step_mainActiveInv C ℓ encT idOf N Δcka tL t sIdx es rc σ hact hnot_heal hsafe_or_pin hs₁ _ w hw with
        ⟨_, st₁, hact₁, hw_cs⟩
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hw_cs
      refine hij_tail { hs₁ with book := Function.update hs₁.book sIdx (some { ((hs₁.book sIdx).getD {}) with sCorr := true }) }
        (Function.update σ sIdx (some st₁)) rfl hact₁ (fun _ hne => Function.update_of_ne hne _ _) (fun _ => Function.update_idem _ _ _)
        _ (fun _ mo0 _ => by
          simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, pure_bind,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]; cases mo0 <;> cases rec <;> rfl)
        (fun _ => by simp only [StateT.run_pure]) (fun _ => by simp only [StateT.run_pure]) hw_cs
    · simp only [Option.isNone_none, Bool.true_and, Bool.not_eq_true _ |>.mp hguard_cs, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_pure, pure_bind, Bool.not_true, Option.isSome_none] at hw
      refine hij_tail hs₁ σ rfl hact (fun _ _ => rfl) (fun _ => rfl)
        _ (fun _ mo0 _ => by
          simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure, pure_bind,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]; cases mo0 <;> cases rec <;> rfl)
        (fun _ => by simp only [StateT.run_pure]) (fun _ => by simp only [StateT.run_pure]) hw

private theorem lookupMultiF_coinOnly (Ik : Pt) (hs : PaperHState Pt) :
    CoinOnly (fun p => p.2.cache = hs.cache) C ℓ encT idOf N
      ((lookupMultiF (T := Pt) (Sig := BitVec 256) (K := BitVec 256) (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (M := LibsignalMsgPublicPart × Plain ℓ)
        (E := ℕ × LibsignalCiphertextWithSalt32) Ik).run hs) := by
  unfold lookupMultiF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hs.table.lookup Ik with
  | some _ => simp only [StateT.run_pure]; apply CoinOnly.pure; exact rfl
  | none =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ => by
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; apply CoinOnly.pure; exact rfl

private theorem regSessMulti_coinOnly (Ik : Pt) (hs : PaperHState Pt) :
    CoinOnly (fun p => p.2.cache = hs.cache) C ℓ encT idOf N
      ((regSessMulti (T := Pt) (Sig := BitVec 256) (K := BitVec 256) (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (M := LibsignalMsgPublicPart × Plain ℓ)
        (E := ℕ × LibsignalCiphertextWithSalt32) Ik).run hs) := by
  unfold regSessMulti; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure] <;> (apply CoinOnly.pure; exact rfl)

private theorem startSend_coinOnly_spec (Δcka : ℕ) (tL : Option ℕ) (t t_next : ℕ) (P : Party)
    (ctx : _) (γ : _) (σr : BitVec 256) (r : Option (BitVec 256)) (hs : PaperHState Pt) :
    CoinOnly (fun p => ∃ γ' T' σr' ssv, p.1 = some (γ', T', σr', ssv) ∧
      (t_next = t → ∃ s₀ σc k, ssv = .inr s₀ ∧ p.2.cache t = some (T', σc, k, some s₀) ∧
        (∀ Tc σc' k' optIdx, p.2.cache t = some (Tc, σc', k', optIdx) → optIdx = some s₀) ∧
        (∀ t', t' ≠ t → p.2.cache t' = hs.cache t')) ∧
      (t_next ≠ t → (∃ ss, ssv = .inl ss) ∧ p.2.cache t = hs.cache t ∧
        ∀ t' Tc σc k optIdx, t' ≠ t →
          (∀ Tc' σc' k' optIdx', hs.cache t' = some (Tc', σc', k', optIdx') → optIdx' = none) →
          p.2.cache t' = some (Tc, σc, k, optIdx) → optIdx = none)) C ℓ encT idOf N
      (((hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false).startSend
        ctx P t_next γ σr r).run hs) := by
  dsimp only [hooksFSMulti]
  suffices hbody : ∀ (coins : BitVec 256),
      CoinOnly (fun p : Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt × Pt × BitVec 256 × (RatchetSenderState (BitVec 256) ⊕ ℕ)) × PaperHState Pt =>
        ∃ γ' T' σr' ssv, p.1 = some (γ', T', σr', ssv) ∧
        (t_next = t → ∃ s₀ σc k, ssv = .inr s₀ ∧ p.2.cache t = some (T', σc, k, some s₀) ∧
          (∀ Tc σc' k' optIdx, p.2.cache t = some (Tc, σc', k', optIdx) → optIdx = some s₀) ∧
          (∀ t', t' ≠ t → p.2.cache t' = hs.cache t')) ∧
        (t_next ≠ t → (∃ ss, ssv = .inl ss) ∧ p.2.cache t = hs.cache t ∧
          ∀ t' Tc σc k optIdx, t' ≠ t →
            (∀ Tc' σc' k' optIdx', hs.cache t' = some (Tc', σc', k', optIdx') → optIdx' = none) →
            p.2.cache t' = some (Tc, σc, k, optIdx) → optIdx = none)) C ℓ encT idOf N
        ((do
          let c := (dhScheme Dh).send γ coins
          let (σ', k, sid) ← rootFSMulti (CryptoGames.Ratchet.rootPRNG C.F encPt) ⟨true, tL, t⟩ t_next c.2.2 σr
          let optIdx ← regSessOptMulti sid
          modify fun (s : PaperHState Pt) => { s with cache := Function.update s.cache t_next (some (c.2.1, σ', k, optIdx)) }
          let ssv : RatchetSenderState (BitVec 256) ⊕ ℕ := match optIdx with
            | none => .inl ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender k) | some sIdx => .inr sIdx
          return some (c.1, c.2.1, σ', ssv)).run hs) by
    cases r with
    | some c => rw [StateT.run_bind, StateT.run_pure, pure_bind]; exact hbody c
    | none => simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]; exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun coins _ => hbody coins
  intro coins; set c := (dhScheme Dh).send γ coins
  have hrt : CoinOnly (fun p : (BitVec 256 × BitVec 256 × Option Pt) × PaperHState Pt =>
      p.2.cache = hs.cache ∧ ((t_next = t ∧ p.1.2.2.isSome = true) ∨ (t_next ≠ t ∧ p.1.2.2 = none))) C ℓ encT idOf N
      ((rootFSMulti (CryptoGames.Ratchet.rootPRNG C.F encPt) ⟨true, tL, t⟩ t_next c.2.2 σr).run hs) := by
    unfold rootFSMulti
    by_cases heq : t_next = t
    · subst heq; simp only [Mode.tStar, lt_self_iff_false, ↓reduceIte]; split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ => CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ =>
          by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inl ⟨trivial, rfl⟩⟩
      · simp only [StateT.run_bind]
        exact CoinOnly.bind (lookupMultiF_coinOnly C ℓ encT idOf N c.2.2 hs) fun _ hc₁ =>
          by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨hc₁, Or.inl ⟨trivial, rfl⟩⟩
    · by_cases hgt : t < t_next
      · simp only [Mode.tStar, hgt, ↓reduceIte, StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩
      · simp only [Mode.tStar, hgt, heq, Bool.false_eq_true, ↓reduceIte]; split_ifs
        · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
          exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ =>
            by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩
        · simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩
  rw [StateT.run_bind]; refine CoinOnly.bind hrt fun ⟨⟨σ', k, sid⟩, hs₁⟩ ⟨hc₁, hsid⟩ => ?_
  rcases hsid with ⟨rfl, hsome⟩ | ⟨hne, rfl⟩
  · rcases Option.isSome_iff_exists.mp hsome with ⟨Ik, rfl⟩
    simp only [regSessOptMulti, StateT.run_map, map_eq_bind_pure_comp, StateT.run_bind, bind_assoc]
    refine CoinOnly.bind (regSessMulti_coinOnly C ℓ encT idOf N Ik hs₁) fun ⟨s₀, _⟩ hc₂ => ?_
    dsimp only at hc₁ hc₂; simp only [Prod.map, Function.comp_apply, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_pure]
    refine CoinOnly.pure ⟨c.1, c.2.1, σ', .inr s₀, rfl, fun _ => ⟨s₀, σ', k, rfl, by simp,
      fun _ _ _ _ hup => by simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hup; exact hup.2.2.2.symm,
      fun t' ht' => by dsimp only; rw [Function.update_of_ne ht', hc₂, hc₁]⟩, fun h => (h rfl).elim⟩
  · dsimp only at hc₁; simp only [regSessOptMulti, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify]
    refine CoinOnly.pure ⟨c.1, c.2.1, σ', .inl _, rfl, fun h => (hne h).elim,
      fun _ => ⟨⟨_, rfl⟩, by dsimp only; rw [Function.update_of_ne hne.symm, hc₁], fun t' Tc σc k' optIdx _ hprev hup => ?_⟩⟩
    by_cases ht' : t' = t_next
    · subst ht'; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hup; exact hup.2.2.2.symm
    · dsimp only at hup; rw [Function.update_of_ne ht', hc₁] at hup; exact hprev Tc σc k' optIdx hup

private theorem startRecv_coinOnly_spec (Δcka : ℕ) (tL : Option ℕ) (t t_recv : ℕ) (P : Party)
    (ctx : _) (γ : _) (σr : BitVec 256) (Tn : Pt) (hs : PaperHState Pt)
    (hcache_t : ∀ Tc σc k optIdx, hs.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx)
    (hcache_ne : ∀ t' Tc σc k optIdx, t' ≠ t → hs.cache t' = some (Tc, σc, k, optIdx) → optIdx = none) :
    CoinOnly (fun p => p.2.cache = hs.cache ∧ (p.1 = none ∨ p.1 = some none ∨
      ∃ γ' σr' rsv, p.1 = some (some (γ', σr', rsv)) ∧
        (t_recv = t → ∃ sIdx, rsv = .inr sIdx ∧ ∀ σc k s₀, hs.cache t = some (Tn, σc, k, some s₀) → sIdx = s₀) ∧
        (t_recv ≠ t → ∃ rs, rsv = .inl rs))) C ℓ encT idOf N
      (((hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false).startRecv
        ctx P t_recv γ σr Tn).run hs) := by
  have hmiss : (t_recv = t → ∀ σc k s₀, hs.cache t ≠ some (Tn, σc, k, some s₀)) →
      CoinOnly (fun p : Option (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt × BitVec 256 × (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))) × PaperHState Pt =>
        p.2.cache = hs.cache ∧ (p.1 = none ∨ p.1 = some none ∨
          ∃ γ' σr' rsv, p.1 = some (some (γ', σr', rsv)) ∧
            (t_recv = t → ∃ sIdx, rsv = .inr sIdx ∧ ∀ σc k s₀, hs.cache t = some (Tn, σc, k, some s₀) → sIdx = s₀) ∧
            (t_recv ≠ t → ∃ rs, rsv = .inl rs))) C ℓ encT idOf N
        ((if false = true then pure (some none)
          else if (true && decide (t_recv = t)) = true then
            if (tL.isSome && decide (t = ({ auth := true, tL := tL, tStar := t } : Mode).tH)) = true then pure none
            else do
              let _ ← lookupMultiF ((dhScheme Dh).receive γ Tn).2
              let sIdx ← regSessMulti ((dhScheme Dh).receive γ Tn).2
              pure (some (some (((dhScheme Dh).receive γ Tn).1,
                ((CryptoGames.Ratchet.rootPRNG C.F encPt).up σr ((dhScheme Dh).receive γ Tn).2).1, Sum.inr sIdx)))
          else pure (some none) : _root_.CryptoGames.SM.Engine.HM _ (PaperHState Pt) _).run hs) := by
    intro hne_cache; by_cases heq : t_recv = t
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true heq, Bool.and_true]
      split_ifs
      · simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inl rfl⟩
      · simp only [StateT.run_bind]
        set kk := (dhScheme Dh).receive γ Tn
        refine CoinOnly.bind (lookupMultiF_coinOnly C ℓ encT idOf N kk.2 hs) fun ⟨_, hs₁⟩ hc₁ =>
          CoinOnly.bind (regSessMulti_coinOnly C ℓ encT idOf N kk.2 hs₁) fun ⟨sIdx, _⟩ hc₂ =>
            CoinOnly.pure ⟨hc₂.trans hc₁, Or.inr (Or.inr ⟨kk.1, _, .inr sIdx, rfl,
              fun _ => ⟨sIdx, rfl, fun σc k s₀ hct' => absurd hct' (hne_cache heq σc k s₀)⟩, fun h => (h heq).elim⟩)⟩
    · simp only [Bool.false_eq_true, decide_eq_false heq, Bool.and_false, ↓reduceIte, StateT.run_pure]
      exact CoinOnly.pure ⟨rfl, Or.inr (Or.inl rfl)⟩
  dsimp only [hooksFSMulti]; rw [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
  cases hct : hs.cache t_recv with
  | none => exact hmiss fun heq _ _ _ h => by rw [← heq, hct] at h; cases h
  | some quad =>
    rcases quad with ⟨Tc, σc, k, optIdx⟩
    by_cases hT : Tc = Tn
    · simp only [hT, ↓reduceIte, StateT.run_pure]
      refine CoinOnly.pure ⟨rfl, Or.inr (Or.inr ⟨_, σc, _, rfl, fun heq => ?_, fun hne => ?_⟩)⟩
      · subst heq hT; rcases hcache_t Tc σc k optIdx hct with ⟨sIdx, rfl⟩
        exact ⟨sIdx, rfl, fun _ _ _ hct' => by rw [hct] at hct'; simp only [Option.some.injEq, Prod.mk.injEq] at hct'; exact hct'.2.2.2⟩
      · rw [hcache_ne t_recv Tc σc k optIdx hne hct]; exact ⟨_, rfl⟩
    · simp only [hT, ↓reduceIte]
      exact hmiss fun heq _ _ _ hct' => by rw [← heq, hct] at hct'; simp only [Option.some.injEq, Prod.mk.injEq] at hct'; exact hT hct'.1

private theorem fsSend_inr_step_post (Δcka : ℕ) (tL : Option ℕ) (t s₀ : ℕ)
    (s₁ : PaperCtx Pt ℓ) (hdr : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (hs₁ : PaperHState Pt) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hep_s₁ : s₁.epoch (Party.senderOf t) = t)
    (hs₀_pre : (σ s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ t)) ∨
      ∃ st₀, σ s₀ = some st₀ ∧ st₀.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₀)
    (w : ((Option ((RatchetSenderState (BitVec 256) ⊕ ℕ) × (ℕ × LibsignalCiphertextWithSalt32)) × PaperHState Pt) ×
      (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      (((hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false).fsSend
        s₁ (Party.senderOf t) t (.inr s₀) hdr pm none).run hs₁) rc σ)) :
    FsSendPost Δcka t s₀ s₁ hdr pm hs₁ σ w := by
  dsimp only [hooksFSMulti] at hw; rw [StateT.run_bind, StateT.run_get, pure_bind] at hw; dsimp only at hw
  have htr_tail : ∀ hs_mid rc_mid σ_mid, hs_mid.cache = hs₁.cache → (∀ j, j ≠ s₀ → σ_mid j = σ j) →
      ((σ_mid s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ t)) ∨
        ∃ st₁, σ_mid s₀ = some st₁ ∧ st₁.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₁) →
      ∀ k_tr, (∀ e (hs_k : PaperHState Pt), k_tr (some e, hs_k) = pure (some (Sum.inr s₀, e),
        { cache := hs_k.cache, table := hs_k.table, sessions := hs_k.sessions,
          book := Function.update hs_k.book s₀ (some
            { sCorr := ((hs_k.book s₀).getD {}).sCorr,
              fsCount := ((hs_k.book s₀).getD {}).fsCount + 1,
              fsTrans := (((hs_k.book s₀).getD {}).fsCount + 1, hdr, e) :: ((hs_k.book s₀).getD {}).fsTrans }),
          lfWin := hs_k.lfWin })) →
      w ∈ support (runPubIdeal C ℓ encT idOf N false ((liftFSMulti s₀ (CryptoGames.FSAEAD.transmitQuery hdr pm)).run hs_mid >>= k_tr) rc_mid σ_mid) →
      FsSendPost Δcka t s₀ s₁ hdr pm hs₁ σ w := by
    intro hs_mid rc_mid σ_mid hcache_mid hσ_ne hst₁_pre k_tr hk_some hw_tr
    rcases runPubIdeal_liftFSMulti_transmit_support C ℓ encT idOf N s₀ hdr pm hs_mid k_tr rc_mid σ_mid w hw_tr with ⟨u, hu, hwu⟩
    have htr_from : ∀ (st₁ : IdealHSt Pt ℓ) (v0 : Option (ℕ × LibsignalCiphertextWithSalt32) × IdealHSt Pt ℓ),
        u = (v0.1, some v0.2) → st₁.1.lastSentIdx = s₁.idx (Party.senderOf t) → SessStInv Δcka t s₁ st₁ →
        v0 ∈ support ((transmitHWith (m := ProbComp) (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) (hpIdeal N false) (DG (lChainPRG C.F)) none ((hdr, pm.1), pm.2)).run st₁) →
        FsSendPost Δcka t s₀ s₁ hdr pm hs₁ σ w := by
      intro st₁ v0 hu_eq hls₁ hst1 hu_spec; rw [hu_eq] at hwu
      rcases transmitHWith_hpIdeal_false_step_spec _ _ _ N ((hdr, pm.1), pm.2) st₁ v0.2 v0.1 hst1.1 hu_spec with
        ⟨rawCt, hu1, hend₂, hsc₂, hls₂, hit₂⟩
      simp only [hu1, hls₁, hk_some, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu; subst hwu
      have hupd_eq : Function.update σ_mid s₀ (some v0.2) = Function.update σ s₀ (some v0.2) := by
        ext j; by_cases hj : j = s₀ <;> [subst hj; skip] <;> simp [hσ_ne, *]
      refine Or.inr ⟨rawCt, v0.2, rfl, hcache_mid, hupd_eq, hend₂, hls₂.trans (congrArg (· + 1) hls₁), ?_, fun st' => ⟨?_, ?_, ?_⟩⟩
      · intro r_fs hr_fs; rw [hit₂, List.mem_cons] at hr_fs
        rcases hr_fs with rfl | hr_old
        · exact ⟨rfl, by rw [hls₂]⟩
        · rcases hst1.2.1 r_fs hr_old with ⟨h1, h2⟩; exact ⟨h1, by rw [hls₂]; omega⟩
      · intro r hr hep; simp only [GameState.record, List.mem_cons] at hr
        rcases hr with rfl | hr_old
        · rw [hls₂, hls₁]
        · have := hst1.2.2.1 r hr_old hep; rw [hls₂]; omega
      · intro hheal_g'; rcases hst1.2.2.2.1 hheal_g' with ⟨hsc₁, htr₁⟩
        refine ⟨hsc₂.trans hsc₁, fun r_fs hr_fs => ?_⟩; rw [hit₂, List.mem_cons] at hr_fs
        rcases hr_fs with rfl | hr_old
        · exact ⟨pm, by simp [GameState.record, hls₁]⟩
        · rcases htr₁ r_fs hr_old with ⟨m0, hm0⟩; exact ⟨m0, by simp [GameState.record, hm0]⟩
      · intro r hr hep hnc; simp only [GameState.record, List.mem_cons] at hr
        rcases hr with rfl | hr_old
        · have hsafe : s₁.safeCh (2 + Δcka) (Party.senderOf t) = true := by
            by_contra hns; simp only [Bool.not_eq_true] at hns; simp [GameState.record, hns] at hnc
          have hsc₁ := (hst1.2.2.2.1 (by simpa [GameState.safeCh, hep_s₁] using hsafe)).1
          refine ⟨isCompromised_of_senderCorruptedAt_none v0.2.1 (hsc₂.trans hsc₁) _, fun r_fs hr_fs hidx_eq => ?_⟩
          rw [hit₂, List.mem_cons] at hr_fs; rcases hr_fs with rfl | hr_old
          · simp [hls₁]
          · have := (hst1.2.1 r_fs hr_old).2; simp only [hls₁] at this hidx_eq; omega
        · have hnc_s₁ : r.pos ∉ s₁.comp := fun hc => hnc (by simp only [GameState.record]; split_ifs <;> simp [hc])
          rcases hst1.2.2.2.2 r hr_old hep hnc_s₁ with ⟨hc_false, hct_match⟩
          refine ⟨by simpa [HState.isCompromised, hsc₂] using hc_false, fun r_fs hr_fs hidx_eq => ?_⟩
          rw [hit₂, List.mem_cons] at hr_fs; rcases hr_fs with rfl | hr_fs_old
          · have := hst1.2.2.1 r hr_old hep; simp only at hidx_eq; omega
          · exact hct_match r_fs hr_fs_old hidx_eq
    rcases hst₁_pre with ⟨hnone, hidx0, hno_t⟩ | ⟨st₁, hsome, hls1, hst1⟩
    · rw [hnone] at hu; simp only [lazyInit_run_none', fsInit, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hu
      rcases hu with ⟨b, _, v0, hv0, hvu⟩
      exact htr_from (hInit b .unknown) v0 hvu hidx0.symm
        ⟨rfl, by simp [hInit], fun r hr hep => (hno_t r hr hep).elim, fun _ => ⟨rfl, by simp [hInit]⟩,
          fun r hr hep _ => (hno_t r hr hep).elim⟩ hv0
    · rw [hsome, lazyInit_run_some', map_eq_bind_pure_comp, MonadAttach.mem_support_bind] at hu
      rcases hu with ⟨v0, hv0, hvu⟩; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hvu
      exact htr_from st₁ v0 hvu hls1 hst1 hv0
  by_cases hcond : (!(s₁.safeCh (2 + Δcka) (Party.senderOf t)) && !((hs₁.book s₀).getD {}).sCorr) = true
  · have hnot_heal : healedBy s₁.tL (2 + Δcka) t = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; simpa [GameState.safeCh, hep_s₁] using hcond.1
    simp only [hcond, ↓reduceIte, Bool.false_eq_true, StateT.run_bind] at hw
    rcases runPubIdeal_liftFSMulti_corruptSender_support C ℓ encT idOf N s₀ hs₁ _ rc σ w hw with ⟨u, hu, hwu⟩
    have hcs_from : ∀ (st₀ : IdealHSt Pt ℓ) (v0 : Option (RatchetSenderState (BitVec 256)) × IdealHSt Pt ℓ),
        u = (v0.1, some v0.2) → st₀.1.lastSentIdx = s₁.idx (Party.senderOf t) → SessStInv Δcka t s₁ st₀ →
        v0 ∈ support ((corruptSenderH (m := ProbComp) (lChainPRG C.F) (hpIdeal N false) ()).run st₀) →
        FsSendPost Δcka t s₀ s₁ hdr pm hs₁ σ w := by
      intro st₀ v0 hu_eq hls₀ hst0 hu_cs; rw [hu_eq] at hwu
      rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ v0.2 v0.1 hst0.1 hu_cs with
        ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
      rcases Option.isSome_iff_exists.mp hsome_res with ⟨_, hu1⟩
      simp only [hu1, StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwu
      refine htr_tail { hs₁ with book := Function.update hs₁.book s₀ (some { ((hs₁.book s₀).getD {}) with sCorr := true }) }
        rc (Function.update σ s₀ (some v0.2)) rfl (fun j hj => Function.update_of_ne hj _ _) ?_ _
        (fun _ _ => by simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]) hwu
      refine Or.inr ⟨v0.2, Function.update_self _ _ _, hls₁.trans hls₀, hend₁,
        fun r_fs hr_fs => by rw [hit₁] at hr_fs; rw [hls₁]; exact hst0.2.1 r_fs hr_fs,
        fun r hr hep => hls₁ ▸ hst0.2.2.1 r hr hep, fun hheal => Bool.noConfusion (hnot_heal.symm.trans hheal),
        fun r hr hep hnc => ?_⟩
      rcases hst0.2.2.2.2 r hr hep hnc with ⟨hc_f, hct_m⟩; have hle_ls := hst0.2.2.1 r hr hep
      refine ⟨?_, fun r_fs hr_fs => hct_m r_fs (hit₁ ▸ hr_fs)⟩
      cases hsc0 : st₀.1.senderCorruptedAt with
      | none => simp [HState.isCompromised, hsc₁, hsc0, Nat.not_lt.mpr hle_ls]
      | some j0 => simpa [HState.isCompromised, hsc₁, hsc0] using hc_f
    rcases hs₀_pre with ⟨hnone, hidx0, hno_t⟩ | ⟨st₀, hsome, hls0, hst0⟩
    · rw [hnone] at hu; simp only [lazyInit_run_none', fsInit, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hu
      rcases hu with ⟨b, _, v0, hv0, hvu⟩
      exact hcs_from (hInit b .unknown) v0 hvu hidx0.symm
        ⟨rfl, by simp [hInit], fun r hr hep => (hno_t r hr hep).elim, fun _ => ⟨rfl, by simp [hInit]⟩,
          fun r hr hep _ => (hno_t r hr hep).elim⟩ hv0
    · rw [hsome, lazyInit_run_some', map_eq_bind_pure_comp, MonadAttach.mem_support_bind] at hu
      rcases hu with ⟨v0, hv0, hvu⟩; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hvu
      exact hcs_from st₀ v0 hvu hls0 hst0 hv0
  · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_true, StateT.run_bind] at hw
    exact htr_tail hs₁ rc σ rfl (fun _ _ => rfl) hs₀_pre _
      (fun _ _ => by simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]) hw

private theorem vRecv_step_spec (Δcka : ℕ) (tL : Option ℕ) (t : ℕ) (P : Party)
    (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : MainActiveInv Δcka tL t es σ) (c : Fig8C Pt)
    (rec : Option (Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)))
    (hcall : es.g.safeInj (2 + Δcka) = true ∨ ∃ r_hdr ∈ es.g.trans, r_hdr.ct.1 = c.1)
    (w : ((Option (Option (PaperVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × PaperHState Pt) ×
      (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((vRecv (hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false)
        es.g P (es.g.st P) c rec).run es.h) rc σ)) :
    VRecvPost Δcka tL t P es c rec w := by
  unfold vRecv at hw; simp only [StateT.run_bind] at hw
  have hidP := hact.hid P; have htcurP := hact.htcur P
  by_cases hguard : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true
  · simp only [hidP, htcurP, hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact Or.inr (Or.inl ⟨rfl, hact⟩)
  · simp only [hidP, htcurP] at hw
    rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hguard) with ⟨hnot_sends, hnot_gt⟩
    have hle_ep1 : c.1.1 ≤ es.g.epoch P + 1 := Nat.le_of_not_lt (of_decide_eq_false hnot_gt)
    have hP_recv : P = Party.receiverOf c.1.1 ∧ P.other = Party.senderOf c.1.1 := by
      rcases Nat.mod_two_eq_zero_or_one c.1.1 with hmod | hmod <;> cases P <;>
        simp [Party.sendsIn, Party.receiverOf, Party.senderOf, Party.other, hmod] at hnot_sends ⊢
    simp only [hnot_sends, Bool.false_or, hnot_gt, Bool.false_eq_true, ↓reduceIte] at hw
    have htrans_wf_accept : ∀ (st' : PaperVP Pt) (pos : Pos), pos.epoch = c.1.1 →
        ∀ r ∈ (es.g.accept P st' pos).trans, r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
          r.pos.epoch ≤ (es.g.accept P st' pos).epoch r.pos.sender ∧
          (r.pos.epoch = (es.g.accept P st' pos).epoch r.pos.sender → r.pos.idx ≤ (es.g.accept P st' pos).idx r.pos.sender) ∧
          (r.pos.epoch = t → r.ct.2.1 = r.pos.idx) := by
      intro st' pos hpos_ep r hr
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hr
      rcases hact.htrans_wf r hr.1 with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, ?_, ?_, h5⟩
      · by_cases hS : r.pos.sender = P
        · simp only [GameState.accept, GameState.delete, hS, Function.update_self]; rw [hS] at h3; omega
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using h3
      · by_cases hS : r.pos.sender = P
        · intro hmax; simp only [GameState.accept, GameState.delete, hS, Function.update_self] at hmax ⊢
          have hr_sends : P.sendsIn r.pos.epoch = true := by
            rw [← hS, h2]; rcases Nat.mod_two_eq_zero_or_one r.pos.epoch with hm | hm <;> simp [Party.senderOf, Party.sendsIn, hm]
          have : r.pos.epoch ≠ c.1.1 := fun he => by rw [he, hnot_sends] at hr_sends; cases hr_sends
          rw [hS] at h3 h4; exact h4 (by omega)
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using h4
    have hcont : ∀ (s₁ : PaperVP Pt) (hs₁ : PaperHState Pt), hs₁.cache = es.h.cache → s₁.id = P →
        s₁.tcur = max (es.g.epoch P) c.1.1 → s₁.vS = (es.g.st P).vS → (c.1.1 ≤ es.g.epoch P → s₁.curCkaMsg = (es.g.st P).curCkaMsg) →
        (∀ v, s₁.vR t = some v → ∃ sIdx, v = .inr sIdx ∧ SafeOrPin Δcka t sIdx es) →
        (∀ t' v, t' ≠ t → s₁.vR t' = some v → ∃ rs, v = .inl rs) → (c.1.1 ≠ t → s₁.vR t = (es.g.st P).vR t) →
        w ∈ support (runPubIdeal C ℓ encT idOf N false ((match s₁.vR c.1.1 with
          | none => pure (some none)
          | some v => do
            match ← (hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
                (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false).fsRecv es.g P c.1.1 v c.1 c.2 rec with
            | none => pure none | some none => pure (some none)
            | some (some (v', i, m)) => pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))).run hs₁) rc σ) →
        VRecvPost Δcka tL t P es c rec w := by
      intro s₁ hs₁ hcache₁ hid₁ htcur₁ hvS₁ hcur₁ hvR₁_t hvR₁_ne hvR₁_unch hw_fs
      have hunch_hs₁ := hact.with_cache hcache₁
      cases hvRc : s₁.vR c.1.1 with
      | none =>
        simp only [hvRc, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs
        subst hw_fs; exact Or.inr (Or.inl ⟨rfl, hunch_hs₁⟩)
      | some v =>
        by_cases hct_eq : c.1.1 = t
        · rcases hvR₁_t v (hct_eq ▸ hvRc) with ⟨sIdx, rfl, hsafe_or_pin⟩
          simp only [hvRc, StateT.run_bind, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw_fs
          rcases hw_fs with ⟨w_r, hw_r, hfin⟩
          rcases fsRecv_inr_step_post C ℓ Dh encPt encT idOf N Δcka tL t sIdx P es rc σ hact hsafe_or_pin
              c.1 c.2 rec hs₁ w_r (hct_eq ▸ hw_r) with hr_none | ⟨hr_rej, hc_r, hr_inv⟩ |
              ⟨i', m', s₀, st₀, st'_fs, hr_acc, hc_r, rfl, hpin₀, hle_s₀, heqvS_s₀, hvS_s₀, hne_s₀, h5₀, hσ_upd,
               hend', hls', hsc', hsub', hacc_wit⟩
          · simp only [hr_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin; exact Or.inl rfl
          · simp only [hr_rej, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin
            exact Or.inr (Or.inl ⟨rfl, hr_inv w_r.1.1.2 (hc_r.trans hcache₁)⟩)
          · simp only [hr_acc, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin
            have hP_t : P = Party.receiverOf t ∧ P.other = Party.senderOf t := hct_eq ▸ hP_recv
            have hP_ne_send : P ≠ Party.senderOf t := fun hEq => by
              have : P.sendsIn t = true := by rw [hEq]; rcases Nat.mod_two_eq_zero_or_one t with hm | hm <;> simp [Party.senderOf, Party.sendsIn, hm]
              rw [hct_eq, this] at hnot_sends; cases hnot_sends
            have hc_final : w_r.1.1.2.cache = es.h.cache := hc_r.trans hcache₁
            refine Or.inr (Or.inr ⟨_, i', m', rfl, ?_, ?_, ?_⟩)
            · intro _ _ hnot_tr; rw [hP_t.2]; unfold GameState.trivial
              by_cases hcomp_pos : (⟨Party.senderOf t, t, i'⟩ : Pos) ∈ es.g.comp
              · simp [hcomp_pos]
              · rcases hacc_wit with ⟨r_fs₀, hr_fs₀, hidx₀, had₀, hct₀, _⟩ | ⟨hnheal, hall_comp⟩
                · have hnheal : healedBy es.g.tL (2 + Δcka) t = false := by
                    cases hh : healedBy es.g.tL (2 + Δcka) t
                    · rfl
                    · rcases (h5₀.2.2.2.1 hh).2 r_fs₀ hr_fs₀ with ⟨m_c, hm_c⟩; rw [had₀, hct₀] at hm_c
                      have : (es.g.inTransit P.other c).isSome = true := by
                        rw [hP_t.2]; unfold GameState.inTransit; rw [Option.isSome_iff_ne_none]; intro hfn
                        have := List.find?_eq_none.mp hfn _ hm_c; simp at this
                      rw [hnot_tr] at this; cases this
                  have hany : es.g.trans.any (fun r => r.pos == ⟨Party.senderOf t, t, i'⟩) = false :=
                    Bool.eq_false_iff.mpr fun hany_t => by
                      rcases List.any_eq_true.mp hany_t with ⟨r, hr, hpos_beq⟩
                      have hpos_eq : r.pos = ⟨Party.senderOf t, t, i'⟩ := beq_iff_eq.mp hpos_beq
                      have hct_eq_r := (h5₀.2.2.2.2 r hr (by rw [hpos_eq]) (by rw [hpos_eq]; exact hcomp_pos)).2 r_fs₀ hr_fs₀ (by rw [hpos_eq]; exact hidx₀)
                      have hrc : c = r.ct := Prod.ext had₀.symm hct₀.symm |>.trans hct_eq_r
                      have : (es.g.inTransit P.other c).isSome = true := by
                        rw [hP_t.2]; unfold GameState.inTransit; rw [Option.isSome_iff_ne_none]; intro hfn
                        have := List.find?_eq_none.mp hfn r hr; simp [hpos_eq, hrc] at this
                      rw [hnot_tr] at this; cases this
                  simp [hany, hnheal]
                · have hany : es.g.trans.any (fun r => r.pos == ⟨Party.senderOf t, t, i'⟩) = false :=
                    Bool.eq_false_iff.mpr fun hany_t => by
                      rcases List.any_eq_true.mp hany_t with ⟨r, hr, hpos_beq⟩
                      have hpos_eq : r.pos = ⟨Party.senderOf t, t, i'⟩ := beq_iff_eq.mp hpos_beq
                      exact hcomp_pos (hpos_eq ▸ hall_comp r hr (by rw [hpos_eq]) (by rw [hpos_eq]))
                  simp [hany, hnheal]
            · intro _ hnot_tr
              refine
                { habort := hact.habort, hwin := hact.hwin, hid := hact.hid, htcur := hact.htcur,
                  hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hc_final ▸ hc),
                  hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne (hc_final ▸ hc),
                  hvR_t := hact.hvR_t, hvR_ne := hact.hvR_ne, htrans_wf := hact.htrans_wf, hsess := ?_ }
              rw [hσ_upd]
              refine ⟨some sIdx, ⟨hle_s₀, heqvS_s₀, fun Q idx hvS => ?_,
                fun idx st hne hst => by rw [Function.update_of_ne hne] at hst; exact hne_s₀ idx st hne hst,
                by intro h; simp at h, fun st hst => ?_⟩, hpin₀.congr_cache hc_final⟩
              · rcases hvS_s₀ Q idx hvS with ⟨rfl, rfl, hsend⟩
                exact ⟨rfl, rfl, fun hsIn => let ⟨hep_t, hls_s⟩ := hsend hsIn; ⟨hep_t, Or.inr ⟨st'_fs, by simp, hls'.trans hls_s⟩⟩⟩
              · simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                refine ⟨hend', fun r_fs hr_fs => let ⟨h1, h2⟩ := h5₀.2.1 r_fs (hsub' r_fs hr_fs); ⟨h1, hls' ▸ h2⟩,
                  fun r hr hep => hls' ▸ h5₀.2.2.1 r hr hep, fun hheal => ?_,
                  fun r hr hep hnc => let ⟨hc_f, hct_m⟩ := h5₀.2.2.2.2 r hr hep hnc
                    ⟨by simpa [HState.isCompromised, hsc'] using hc_f, fun r_fs hr_fs => hct_m r_fs (hsub' r_fs hr_fs)⟩⟩
                rcases hacc_wit with ⟨r_fs₀, hr_fs₀, _, had₀, hct₀, _⟩ | ⟨hnheal, _⟩
                · rcases (h5₀.2.2.2.1 hheal).2 r_fs₀ hr_fs₀ with ⟨m_c, hm_c⟩; rw [had₀, hct₀] at hm_c
                  have : (es.g.inTransit P.other c).isSome = true := by
                    rw [hP_t.2]; unfold GameState.inTransit; rw [Option.isSome_iff_ne_none]; intro hfn
                    have := List.find?_eq_none.mp hfn _ hm_c; simp at this
                  rw [hnot_tr] at this; cases this
                · rw [hheal] at hnheal; cases hnheal
            · intro pos hpos_ep hcase_t
              refine
                { habort := hact.habort, hwin := hact.hwin,
                  hid := fun Q => by
                    by_cases hQ : Q = P
                    · subst Q; simp [GameState.accept, GameState.delete, hid₁]
                    · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hact.hid Q],
                  htcur := fun Q => by
                    by_cases hQ : Q = P
                    · subst Q; simp [GameState.accept, GameState.delete, htcur₁, hpos_ep]
                    · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hact.htcur Q],
                  hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hc_final ▸ hc),
                  hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne (hc_final ▸ hc),
                  hvR_t := fun Q v0 hv0 => by
                    by_cases hQ : Q = P
                    · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, hct_eq, Option.some.injEq] at hv0; exact ⟨sIdx, hv0.symm⟩
                    · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hact.hvR_t Q v0 hv0,
                  hvR_ne := fun Q t' v0 hne hv0 => by
                    by_cases hQ : Q = P
                    · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, hct_eq, Function.update_of_ne hne] at hv0; exact hvR₁_ne t' v0 hne hv0
                    · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hact.hvR_ne Q t' v0 hne hv0,
                  htrans_wf := htrans_wf_accept _ pos hpos_ep, hsess := ?_ }
              rw [hσ_upd]
              refine ⟨some sIdx, ⟨by simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] using hle_s₀,
                fun hep_acc => by simp only [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] at hep_acc ⊢; exact heqvS_s₀ hep_acc,
                fun Q idx hvS => ?_, fun idx st hne hst => by rw [Function.update_of_ne hne] at hst; exact hne_s₀ idx st hne hst,
                by intro h; simp at h, fun st hst => ?_⟩, ?_⟩
              · have hvS_old : (es.g.st Q).vS = some (.inr idx) := by
                  by_cases hQ : Q = P
                  · subst Q; simpa [GameState.accept, GameState.delete, hvS₁] using hvS
                  · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hvS
                rcases hvS_s₀ Q idx hvS_old with ⟨rfl, rfl, hsend⟩
                refine ⟨rfl, rfl, fun hsIn => ?_⟩
                simp only [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] at hsIn ⊢
                rcases hsend hsIn with ⟨hep_t, hls_s⟩; exact ⟨hep_t, Or.inr ⟨st'_fs, by simp, hls'.trans hls_s⟩⟩
              · simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                refine ⟨hend', fun r_fs hr_fs => let ⟨h1, h2⟩ := h5₀.2.1 r_fs (hsub' r_fs hr_fs); ⟨h1, hls' ▸ h2⟩,
                  fun r hr hep => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hls' ▸ h5₀.2.2.1 r hr.1 hep,
                  fun hheal => ?_, fun r hr hep hnc => ?_⟩
                · have hheal0 : healedBy es.g.tL (2 + Δcka) t = true := hheal
                  rcases h5₀.2.2.2.1 hheal0 with ⟨hsc0, htr0⟩
                  rcases hacc_wit with ⟨r_fs₀, hr_fs₀, _, had₀, hct₀, hit_filt⟩ | ⟨hnheal, _⟩
                  · refine ⟨hsc'.trans hsc0, fun r_fs hr_fs => ?_⟩
                    rw [hit_filt, List.mem_filter, bne_iff_ne] at hr_fs; rcases htr0 r_fs hr_fs.1 with ⟨m0, hm0⟩
                    rcases hcase_t hct_eq with ⟨_, hnot_tr⟩ | ⟨r_rec, hr_rec_mem, _, rfl, hct_rec⟩
                    · rcases htr0 r_fs₀ hr_fs₀ with ⟨m_c, hm_c⟩; rw [had₀, hct₀] at hm_c
                      have : (es.g.inTransit P.other c).isSome = true := by
                        rw [hP_t.2]; unfold GameState.inTransit; rw [Option.isSome_iff_ne_none]; intro hfn
                        have := List.find?_eq_none.mp hfn _ hm_c; simp at this
                      rw [hnot_tr] at this; cases this
                    · have hidx_rec : r_fs₀.idx = r_rec.pos.idx :=
                        (h5₀.2.1 r_fs₀ hr_fs₀).1.symm.trans ((congrArg Prod.fst hct₀).trans
                          ((congrArg (fun x => x.2.1) hct_rec).symm.trans ((hact.htrans_wf r_rec hr_rec_mem).2.2.2.2 (hpos_ep.trans hct_eq))))
                      have hpos_ne : (⟨Party.senderOf t, t, r_fs.idx⟩ : Pos) ≠ r_rec.pos :=
                        fun hp => hr_fs.2 ((congrArg Pos.idx hp).trans hidx_rec.symm)
                      exact ⟨m0, by simp [GameState.accept, GameState.delete, hm0, hpos_ne]⟩
                  · rw [hheal0] at hnheal; cases hnheal
                · simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr
                  have hnc0 : r.pos ∉ es.g.comp := fun hc0 => hnc (by simp [GameState.accept, GameState.delete, hc0, hr.2])
                  rcases h5₀.2.2.2.2 r hr.1 hep hnc0 with ⟨hc_f, hct_m⟩
                  exact ⟨by simpa [HState.isCompromised, hsc'] using hc_f, fun r_fs hr_fs => hct_m r_fs (hsub' r_fs hr_fs)⟩
              · refine ⟨fun Q v0 hv0 => ?_, fun ht_pos => ?_⟩
                · by_cases hQ : Q = P
                  · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, hct_eq, Option.some.injEq] at hv0; exact hv0.symm
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hpin₀.1 Q v0 hv0
                · rcases hpin₀.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  exact ⟨Tc, σc, k, hc_final ▸ hc_Tc,
                    fun hep_acc => by simp only [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] at hep_acc ⊢; exact hcur_Tc hep_acc,
                    fun r hr hep_r => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact htr_Tc r hr.1 hep_r⟩
        · rcases hvR₁_ne c.1.1 v hct_eq hvRc with ⟨rs, rfl⟩
          simp only [hvRc] at hw_fs; dsimp only [hooksFSMulti] at hw_fs
          cases hdec : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs c.1 c.2 with
          | none =>
            simp only [hdec, Option.map_none, StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs
            subst hw_fs; exact Or.inr (Or.inl ⟨rfl, hunch_hs₁⟩)
          | some out =>
            rcases out with ⟨rs', i', m'⟩
            simp only [hdec, Option.map_some, StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs
            subst hw_fs
            refine Or.inr (Or.inr ⟨_, i', m', rfl, fun _ h => (hct_eq h).elim, fun _ _ => hunch_hs₁, fun pos hpos_ep _ => ?_⟩)
            have hpos_ne_t : ∀ r : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt), r.pos.epoch = t → r.pos ≠ pos :=
              fun r hr_ep hp => hct_eq (by rw [← hpos_ep, ← hp, hr_ep])
            refine
              { habort := hact.habort, hwin := hact.hwin,
                hid := fun Q => by
                  by_cases hQ : Q = P
                  · subst Q; simp [GameState.accept, GameState.delete, hid₁]
                  · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hact.hid Q],
                htcur := fun Q => by
                  by_cases hQ : Q = P
                  · subst Q; simp [GameState.accept, GameState.delete, htcur₁, hpos_ep]
                  · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hact.htcur Q],
                hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hcache₁ ▸ hc),
                hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne (hcache₁ ▸ hc),
                hvR_t := fun Q v0 hv0 => by
                  by_cases hQ : Q = P
                  · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, Function.update_of_ne (Ne.symm hct_eq), hvR₁_unch hct_eq] at hv0
                    exact hact.hvR_t P v0 hv0
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hact.hvR_t Q v0 hv0,
                hvR_ne := fun Q t' v0 hne hv0 => by
                  by_cases hQ : Q = P
                  · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self] at hv0
                    by_cases ht' : t' = c.1.1
                    · subst ht'; rw [Function.update_self, Option.some.injEq] at hv0; exact ⟨rs', hv0.symm⟩
                    · rw [Function.update_of_ne ht'] at hv0; exact hvR₁_ne t' v0 hne hv0
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hact.hvR_ne Q t' v0 hne hv0,
                htrans_wf := htrans_wf_accept _ pos hpos_ep, hsess := ?_ }
            rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
            · refine ⟨none, ⟨?_, fun Q idx hvS => ?_, hs.2.2⟩, fun Q => ?_⟩
              · by_cases hS : Party.senderOf t = P
                · simp only [GameState.accept, GameState.delete, hS, Function.update_self]; have := hs.1; rw [hS] at this; omega
                · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hs.1
              · by_cases hQ : Q = P
                · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, hvS₁] at hvS; exact hs.2.1 P idx hvS
                · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hvS; exact hs.2.1 Q idx hvS
              · by_cases hQ : Q = P
                · subst Q; simp [GameState.accept, GameState.delete, Function.update_of_ne (Ne.symm hct_eq), hvR₁_unch hct_eq, hpin P]
                · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hpin Q]
            · refine ⟨some s₀, ⟨?_, ?_, ?_, hs.2.2.2.1,
                fun hnone r hr hep => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hs.2.2.2.2.1 hnone r hr.1 hep,
                fun st hst => ?_⟩, ?_⟩
              · by_cases hS : Party.senderOf t = P
                · simp only [GameState.accept, GameState.delete, hS, Function.update_self]; have := hs.1; rw [hS] at this; omega
                · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hs.1
              · intro hep_acc; by_cases hS : Party.senderOf t = P
                · simp only [GameState.accept, GameState.delete, hS, Function.update_self, hvS₁] at hep_acc ⊢
                  have := hs.1; rw [hS] at this; exact hS ▸ hs.2.1 (hS.symm ▸ by omega)
                · simp only [GameState.accept, GameState.delete, Function.update_of_ne hS] at hep_acc ⊢; exact hs.2.1 hep_acc
              · intro Q idx hvS
                have hvS_old : (es.g.st Q).vS = some (.inr idx) := by
                  by_cases hQ : Q = P
                  · subst Q; simpa [GameState.accept, GameState.delete, hvS₁] using hvS
                  · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hvS
                rcases hs.2.2.1 Q idx hvS_old with ⟨rfl, rfl, hsend⟩
                refine ⟨rfl, rfl, fun hsIn => ?_⟩
                by_cases hS : Party.senderOf t = P
                · simp only [GameState.accept, GameState.delete, hS, hpos_ep, Function.update_self] at hsIn ⊢
                  have hle_ep : c.1.1 ≤ es.g.epoch P := by
                    by_contra hgt
                    have hmax : max (es.g.epoch P) c.1.1 = c.1.1 := by omega
                    rw [hmax, hnot_sends] at hsIn; cases hsIn
                  rw [Nat.max_eq_left hle_ep] at hsIn ⊢; simpa [hS] using hsend (by simpa [hS] using hsIn)
                · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hsend (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hsIn)
              · have h5 := hs.2.2.2.2.2 st hst
                refine ⟨h5.1, h5.2.1, fun r hr hep => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact h5.2.2.1 r hr.1 hep,
                  fun hheal => let ⟨hsc0, htr0⟩ := h5.2.2.2.1 hheal
                    ⟨hsc0, fun r_fs hr_fs => let ⟨m0, hm0⟩ := htr0 r_fs hr_fs
                      ⟨m0, by simp [GameState.accept, GameState.delete, hm0, hpos_ne_t ⟨⟨Party.senderOf t, t, r_fs.idx⟩, m0, (r_fs.ad.1, r_fs.ct)⟩ rfl]⟩⟩,
                  fun r hr hep hnc => by
                    simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr
                    exact h5.2.2.2.2 r hr.1 hep (fun hc0 => hnc (by simp [GameState.accept, GameState.delete, hc0, hr.2]))⟩
              · refine ⟨fun Q v0 hv0 => ?_, fun ht_pos => ?_⟩
                · by_cases hQ : Q = P
                  · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, Function.update_of_ne (Ne.symm hct_eq), hvR₁_unch hct_eq] at hv0
                    exact hpin.1 P v0 hv0
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hpin.1 Q v0 hv0
                · rcases hpin.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  refine ⟨Tc, σc, k, hcache₁ ▸ hc_Tc, fun hep_acc => ?_, fun r hr hep_r => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact htr_Tc r hr.1 hep_r⟩
                  by_cases hS : Party.senderOf t = P
                  · simp only [GameState.accept, GameState.delete, hS, Function.update_self, hpos_ep] at hep_acc ⊢
                    rw [hcur₁ (by omega)]; exact hS ▸ hcur_Tc (hS.symm ▸ by omega)
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hS] at hep_acc ⊢; exact hcur_Tc hep_acc
    by_cases hnext : c.1.1 = es.g.epoch P + 1
    · simp only [hnext, ↓reduceIte] at hw
      cases hc2 : c.1.2 with
      | none =>
        simp only [hc2, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw; exact Or.inr (Or.inl ⟨rfl, hact⟩)
      | some Tn =>
        simp only [hc2, StateT.run_bind, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw
        rcases hw with ⟨w_sr, hw_sr, hw_tail⟩
        rcases startRecv_coinOnly_spec C ℓ Dh encPt encT idOf N Δcka tL t (es.g.epoch P + 1) P
            es.g (es.g.st P).γ (es.g.st P).root Tn es.h hact.hcache_t hact.hcache_ne rc σ w_sr hw_sr with
          ⟨⟨hc_sr, hres_sr⟩, rfl, rfl⟩
        rcases hres_sr with hr_none | hr_snone | ⟨γ', σr', rsv, hr_ok, hr_t, hr_ne⟩
        · simp only [hr_none, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_tail; subst hw_tail; exact Or.inl rfl
        · simp only [hr_snone, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_tail; subst hw_tail
          exact Or.inr (Or.inl ⟨rfl, hact.with_cache hc_sr⟩)
        · simp only [hr_ok, pure_bind] at hw_tail
          refine hcont
            { id := P, root := σr', vS := (es.g.st P).vS, vR := Function.update (es.g.st P).vR (es.g.epoch P + 1) (some rsv),
              γ := γ', curCkaMsg := (es.g.st P).curCkaMsg, tcur := es.g.epoch P + 1 }
            w_sr.1.1.2 hc_sr rfl (by dsimp only; rw [hnext]; omega) rfl (fun hle => absurd hle (by omega)) ?_ ?_
            (fun hne_ct => by simp [Function.update_of_ne (fun h : t = es.g.epoch P + 1 => hne_ct (hnext.trans h.symm))])
            (by dsimp only [runPubIdeal] at hw_tail ⊢; rw [hnext]; simp only [Function.update_self, Function.update_idem] at hw_tail ⊢
                convert hw_tail using 7; congr 1; funext x; rcases x with _ | (_ | ⟨_, _, _⟩) <;> rfl)
          · intro v0 hv0; dsimp only at hv0
            by_cases heq_t : t = es.g.epoch P + 1
            · subst t; simp only [Function.update_self, Option.some.injEq] at hv0; subst v0
              rcases hr_t rfl with ⟨sIdx, rfl, hpin_cache⟩; refine ⟨sIdx, rfl, ?_⟩
              rcases hcall with hsafe | ⟨r_hdr, hr_mem, hr_ct1⟩
              · left; cases htL : es.g.tL with
                | none => rfl
                | some _ => unfold GameState.safeInj healedBy at hsafe; unfold healedBy; rw [htL] at hsafe
                            simp only [decide_eq_true_eq] at hsafe ⊢; cases P <;> simp at hsafe <;> omega
              · have hr_ep : r_hdr.pos.epoch = es.g.epoch P + 1 := (hact.htrans_wf r_hdr hr_mem).1.trans ((congrArg Prod.fst hr_ct1).trans hnext)
                rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
                · have hwf := hact.htrans_wf r_hdr hr_mem; have hle := hwf.2.2.1; rw [hwf.2.1, hr_ep] at hle; have := hs.1; omega
                · rcases hpin.2 (by omega) with ⟨Tc, σc, k, hc_Tc, _, htr_Tc⟩
                  have hTc_eq : Tn = Tc := Option.some.inj (((congrArg Prod.snd hr_ct1).trans hc2).symm.trans (htr_Tc r_hdr hr_mem hr_ep))
                  subst Tn; have hsIdx_eq := hpin_cache σc k s₀ hc_Tc; subst hsIdx_eq
                  exact Or.inr (Or.inr ⟨by omega, ⟨r_hdr, hr_mem, hr_ep⟩, Tc, σc, k, hc_Tc⟩)
            · rw [Function.update_of_ne heq_t] at hv0; rcases hact.hvR_t P v0 hv0 with ⟨sIdx, rfl⟩; exact ⟨sIdx, rfl, Or.inr (Or.inl ⟨P, hv0⟩)⟩
          · intro t' v0 hne_t hv0; dsimp only at hv0
            by_cases heq_t' : t' = es.g.epoch P + 1
            · subst t'; simp only [Function.update_self, Option.some.injEq] at hv0; subst v0; exact hr_ne hne_t
            · rw [Function.update_of_ne heq_t'] at hv0; exact hact.hvR_ne P t' v0 hne_t hv0
    · have hle_cur : c.1.1 ≤ es.g.epoch P := by omega
      simp only [hnext, ↓reduceIte, pure_bind] at hw
      exact hcont (es.g.st P) es.h rfl hidP (htcurP.trans (Nat.max_eq_left hle_cur).symm) rfl (fun _ => rfl)
        (fun v0 hv0 => let ⟨sIdx, heq⟩ := hact.hvR_t P v0 hv0; ⟨sIdx, heq, Or.inr (Or.inl ⟨P, heq ▸ hv0⟩)⟩)
        (hact.hvR_ne P) (fun _ => rfl)
        (by
          suffices hM_eq : (match (es.g.st P).vR c.1.1 with
            | none => pure (some none)
            | some v => do
              match ← (hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
                  (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false).fsRecv es.g P c.1.1 v c.1 c.2 rec with
              | none => pure none | some none => pure (some none)
              | some (some (v', i, m)) => pure (some (some ({ (es.g.st P) with vR := Function.update (es.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)))) = _ by
            exact hM_eq ▸ hw
          cases (es.g.st P).vR c.1.1 with
          | none => rfl | some _ => exact congrArg (Bind.bind _) (funext fun x => by rcases x with _ | (_ | ⟨_, _, _⟩) <;> rfl))

private theorem implEDFPaper_step_mainInv (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (q : (unifSpec + CryptoGames.SM.Construction.DeliverForge.specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)).Domain)
    (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hinv : MainInv Δcka tL t es σ) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((implEDFPaper (hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false)
          (2 + Δcka) qep maxForwardJumps (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy q).run es) rc σ)) :
    MainInv Δcka tL t w.1.1.2 w.2 := by
  have hheal_leak : ∀ {S₀ : Type} (g : GameState S₀ (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (l : ℕ),
      healedBy (g.leak l).tL (2 + Δcka) t = true → healedBy g.tL (2 + Δcka) t = true := fun g l hh => by
    cases htL : g.tL with | none => rfl | some _ => simp only [GameState.leak, CryptoGames.SM.maxOpt, htL, healedBy, decide_eq_true_eq] at hh ⊢; omega
  rcases hinv with habort | hact
  · rcases q with n | (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · simp only [implEDFPaper, QueryImpl.add_apply, coinsE, stateT_lift_run, query_eq_liftM, runPubIdeal, simulateQ_bind,
        simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, pubMultiImpl, StateT.run_bind,
        simulateQ_HasQuery_query, idealSessImpl, sessLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, MonadAttach.mem_support_bind, simulateQ_pure,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw; rcases hw with ⟨_, _, rfl⟩; exact Or.inl habort
    all_goals
      simp only [implEDFPaper, QueryImpl.add_apply, transmitE, challE, deliverE, injectE, corrEPaper, deliverForgeE,
        StateT.run_bind, StateT.run_get, pure_bind, habort, Bool.true_or, ↓reduceIte, StateT.run_pure, runPubIdeal,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inl habort
  · -- Shared post-`vRecv` commit/reject handler for `injectE` and `deliverForgeE`:
    have hForgeTail : ∀ (P : Party) (c_f : Fig8C Pt)
        (hcall : es.g.safeInj (2 + Δcka) = true ∨ ∃ r_hdr ∈ es.g.trans, r_hdr.ct.1 = c_f.1)
        (hnot_tr : (es.g.inTransit P.other c_f).isSome = false)
        (w_vr : _)
        (hw_vr : w_vr ∈ support (runPubIdeal C ℓ encT idOf N false
          ((vRecv (hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false)
            es.g P (es.g.st P) c_f none).run es.h) rc σ))
        (w_out : PaperEState Pt ℓ × (ℕ → Option (IdealHSt Pt ℓ)))
        (h_none : w_vr.1.1.1 = none → w_out.1.abort = true)
        (h_rej : w_vr.1.1.1 = some none → w_out = ({ es with h := w_vr.1.1.2 }, w_vr.2))
        (h_acc : ∀ st' i' m', w_vr.1.1.1 = some (some (st', c_f.1.1, i', m')) →
          w_out = ({ es with h := w_vr.1.1.2 }, w_vr.2) ∨
          (es.g.trivial (2 + Δcka) ⟨P.other, c_f.1.1, i'⟩ = true ∧
            w_out = ({ es with g := es.g.accept P st' ⟨P.other, c_f.1.1, i'⟩, h := w_vr.1.1.2 }, w_vr.2)) ∨
          (es.g.trivial (2 + Δcka) ⟨P.other, c_f.1.1, i'⟩ = false ∧ c_f.1.1 = t)),
        MainInv Δcka tL t w_out.1 w_out.2 := by
      intro P c_f hcall hnot_tr w_vr hw_vr w_out h_none h_rej h_acc
      rcases vRecv_step_spec C ℓ Dh encPt encT idOf N Δcka tL t P es rc σ hact c_f none hcall w_vr hw_vr with
        hvr_none | ⟨hvr_rej, hinv_rej⟩ | ⟨st', i', m', hvr_acc, htriv_t, hnoacc_inv, hacc_inv⟩
      · exact Or.inl (h_none hvr_none)
      · rcases Prod.mk.inj (h_rej hvr_rej) with ⟨h1, h2⟩; rw [h1, h2]; exact Or.inr hinv_rej
      · rcases h_acc st' i' m' hvr_acc with heq | ⟨_, heq⟩ | ⟨htriv_f, ht_eq⟩
        · rcases Prod.mk.inj heq with ⟨h1, h2⟩; rw [h1, h2]; exact Or.inr (hnoacc_inv rfl hnot_tr)
        · rcases Prod.mk.inj heq with ⟨h1, h2⟩; rw [h1, h2]
          exact Or.inr (hacc_inv ⟨P.other, c_f.1.1, i'⟩ rfl fun _ => Or.inl ⟨rfl, hnot_tr⟩)
        · exact (Bool.false_ne_true (htriv_f.symm.trans (ht_eq.symm ▸ htriv_t rfl ht_eq hnot_tr))).elim
    rcases q with n | (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · simp only [implEDFPaper, QueryImpl.add_apply, coinsE, stateT_lift_run, query_eq_liftM, runPubIdeal, simulateQ_bind,
        simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, pubMultiImpl, StateT.run_bind,
        simulateQ_HasQuery_query, idealSessImpl, sessLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, MonadAttach.mem_support_bind, simulateQ_pure,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw; rcases hw with ⟨_, _, rfl⟩; exact Or.inr hact
    · -- `transmitE`
      simp only [implEDFPaper, QueryImpl.add_apply, transmitE, StateT.run_bind, StateT.run_get, pure_bind,
        hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
      cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp only [hep, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
      | some s₁ =>
        simp only [hep] at hw
        split_ifs at hw with hdoom
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inl rfl
        · unfold GameState.epMgmt at hep
          by_cases hsIn1 : P.sendsIn (es.g.epoch P + 1) = true
          · simp only [hsIn1, ↓reduceIte] at hep
            by_cases hqep : qep < es.g.epoch P + 1
            · simp [hqep] at hep
            simp only [hqep, ↓reduceIte] at hep; injection hep with hs₁_def; symm at hs₁_def
            have hs₁_st : s₁.st = es.g.st := by subst hs₁_def; split_ifs <;> rfl
            have hs₁_tr : s₁.trans = es.g.trans := by subst hs₁_def; split_ifs <;> rfl
            have hs₁_cp : s₁.comp = es.g.comp := by subst hs₁_def; split_ifs <;> rfl
            have hs₁_win : s₁.win = false := by subst hs₁_def; split_ifs <;> exact hact.hwin
            have hs₁_epP : s₁.epoch P = es.g.epoch P + 1 := by subst hs₁_def; split_ifs <;> simp [GameState.leak]
            have hs₁_epQ : ∀ Q, Q ≠ P → s₁.epoch Q = es.g.epoch Q := fun Q hQ => by subst hs₁_def; split_ifs <;> simp [GameState.leak, Function.update_of_ne hQ]
            have hs₁_idxP : s₁.idx P = 0 := by subst hs₁_def; split_ifs <;> simp [GameState.leak]
            have hs₁_idxQ : ∀ Q, Q ≠ P → s₁.idx Q = es.g.idx Q := fun Q hQ => by subst hs₁_def; split_ifs <;> simp [GameState.leak, Function.update_of_ne hQ]
            have hs₁_heal : healedBy s₁.tL (2 + Δcka) t = true → healedBy es.g.tL (2 + Δcka) t = true := by
              subst hs₁_def; split_ifs
              · exact hheal_leak es.g (es.g.epoch P + 1)
              · exact id
            rw [StateT.run_bind, liftH_run_eq, runPubIdeal_bind_eq, MonadAttach.mem_support_bind] at hw
            rcases hw with ⟨w_lift, hw_lift, hw_fin⟩
            rw [runPubIdeal_bind_eq, MonadAttach.mem_support_bind] at hw_lift
            rcases hw_lift with ⟨w_v, hw_v, hw_lp⟩
            simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
            dsimp only [vSend] at hw_v; simp only [hs₁_st, hact.hid P, hact.htcur P, hsIn1, ↓reduceIte] at hw_v
            rw [StateT.run_bind, runPubIdeal_bind_eq, MonadAttach.mem_support_bind] at hw_v
            rcases hw_v with ⟨w_ss, hw_ss, hw_fs⟩
            rcases startSend_coinOnly_spec C ℓ Dh encPt encT idOf N Δcka tL t (es.g.epoch P + 1) P s₁ (es.g.st P).γ (es.g.st P).root r es.h rc σ w_ss hw_ss with
              ⟨⟨γ', T', σr', ssv, hss_ok, hss_t, hss_ne⟩, hss_rc, hss_σ⟩
            rw [hss_rc, hss_σ] at hw_fs; simp only [hss_ok, pure_bind] at hw_fs; dsimp only [runPubIdeal] at hw_fs hw_fin
            by_cases heq_t : es.g.epoch P + 1 = t
            · have hP_send : P = Party.senderOf t := by cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn1 heq_t ⊢ <;> (rw [← heq_t]; exact hsIn1)
              rcases hss_t heq_t with ⟨s₀, σc_t, k_t, rfl, hc_t_eq, hc_t, hc_ne⟩
              have ⟨hnone_old, hvR_none_old⟩ : (∀ idx st, σ idx = some st → IdleSessInv st) ∧ (∀ Q, (es.g.st Q).vR t = none) := by
                rcases hact.hsess with ⟨none | s₀', hs, hpin⟩
                · exact ⟨hs.2.2, hpin⟩
                · have := hs.1; rw [← hP_send] at this; omega
              have hno_t_tr : ∀ r0 ∈ s₁.trans, r0.pos.epoch ≠ t := fun r0 hr0 hep0 => by
                rw [hs₁_tr] at hr0; have hwf := hact.htrans_wf r0 hr0; have hle := hwf.2.2.1; rw [hwf.2.1, hep0, ← hP_send] at hle; omega
              have hs₀_pre : (σ s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r0 ∈ s₁.trans, r0.pos.epoch ≠ t)) ∨
                  ∃ st₀, σ s₀ = some st₀ ∧ st₀.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₀ := by
                cases hσ0 : σ s₀ with
                | none => exact Or.inl ⟨rfl, hP_send ▸ hs₁_idxP, hno_t_tr⟩
                | some st₀ =>
                  rcases hnone_old s₀ st₀ hσ0 with ⟨he, hsc, hit, hls⟩
                  exact Or.inr ⟨st₀, rfl, hls.trans (hP_send ▸ hs₁_idxP).symm, he, by simp [hit],
                    fun r0 hr0 hep0 => (hno_t_tr r0 hr0 hep0).elim, fun _ => ⟨hsc, by simp [hit]⟩, fun r0 hr0 hep0 _ => (hno_t_tr r0 hr0 hep0).elim⟩
              simp only [StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hw_fs
              rcases hw_fs with ⟨w_sd, hw_sd, hw_ret⟩
              rcases fsSend_inr_step_post C ℓ Dh encPt encT idOf N Δcka tL t s₀ s₁ (es.g.epoch P + 1, some T') pm w_ss.1.1.2 rc σ
                  (hP_send ▸ hs₁_epP.trans heq_t) hs₀_pre w_sd (by rw [← hP_send, ← heq_t]; exact hw_sd) with
                hsd_none | ⟨rawCt, st₂, hsd_ok, hc_sd, hσ_upd, hend₂, hls₂, hit₂, hrec₂⟩
              · simp only [hsd_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
                simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inl rfl
              · simp only [hsd_ok, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
                simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; subst hP_send; rcases hrec₂ _ with ⟨hrec_idx, hrec_heal, hrec_unc⟩
                refine Or.inr
                  { habort := hact.habort, hwin := hs₁_win,
                    hid := fun Q => by by_cases hQ : Q = Party.senderOf t <;> simp [GameState.record, Function.update_apply, hs₁_st, hact.hid, hQ],
                    htcur := fun Q => by
                      by_cases hQ : Q = Party.senderOf t
                      · simp [GameState.record, Function.update_apply, hQ, hs₁_epP]
                      · simp [GameState.record, Function.update_apply, hQ, hs₁_st, hs₁_epQ Q hQ, hact.htcur],
                    hcache_t := fun _ _ _ _ hc => ⟨s₀, hc_t _ _ _ _ (hc_sd ▸ hc)⟩,
                    hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne ((hc_ne t' hne).symm ▸ hc_sd ▸ hc),
                    hvR_t := fun Q v0 hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hact.hvR_t Q v0 (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                    hvR_ne := fun Q t' v0 hne hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hact.hvR_ne Q t' v0 hne (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                    htrans_wf := fun r0 hr0 => by
                      simp only [GameState.record, List.mem_cons] at hr0
                      rcases hr0 with rfl | hr_old
                      · exact ⟨hs₁_epP, by rw [hs₁_epP, heq_t], by simp [GameState.record], fun _ => by simp [GameState.record], fun _ => rfl⟩
                      · rw [hs₁_tr] at hr_old; rcases hact.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4, h5⟩
                        refine ⟨h1, h2, ?_, ?_, h5⟩
                        · by_cases hS : r0.pos.sender = Party.senderOf t
                          · rw [hS, GameState.record, hs₁_epP]; rw [hS] at h3; omega
                          · simpa [GameState.record, hs₁_epQ _ hS] using h3
                        · by_cases hS : r0.pos.sender = Party.senderOf t
                          · intro hEq; simp only [GameState.record, hS, hs₁_epP] at hEq; rw [hS] at h3; omega
                          · simpa [GameState.record, Function.update_of_ne hS, hs₁_epQ _ hS, hs₁_idxQ _ hS] using h4,
                    hsess := ?_ }
                rw [hσ_upd]
                refine ⟨some s₀, ⟨by simp [GameState.record, hs₁_epP, heq_t], fun _ => by simp [GameState.record],
                  fun Q idx hvS => ?_, fun idx st hne hst => by rw [Function.update_of_ne hne] at hst; exact hnone_old idx st hst,
                  by intro h; simp at h, fun st hst => by
                    simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                    simp only [hs₁_epP, heq_t] at hrec_idx hrec_heal hrec_unc ⊢; exact ⟨hend₂, hit₂, hrec_idx, hrec_heal, hrec_unc⟩⟩,
                  ⟨fun Q v0 hv0 => by by_cases hQ : Q = Party.senderOf t <;> simp [GameState.record, Function.update_apply, hs₁_st, hvR_none_old, hQ] at hv0,
                   fun _ => ⟨T', σc_t, k_t, hc_sd ▸ hc_t_eq, fun _ => by simp [GameState.record], fun r0 hr0 hep0 => by
                     simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                     · rfl
                     · exact (hno_t_tr r0 hr_old hep0).elim⟩⟩⟩
                by_cases hQ : Q = Party.senderOf t
                · subst Q; simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hvS; subst hvS
                  exact ⟨rfl, rfl, fun _ => ⟨hs₁_epP.trans heq_t, Or.inr ⟨st₂, by simp, by simp [GameState.record, hls₂]⟩⟩⟩
                · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS
                  rcases hact.hsess with ⟨none | _, hs, _⟩
                  · exact (hs.2.1 Q idx hvS).elim
                  · have := hs.1; omega
            · rcases hss_ne heq_t with ⟨⟨ss, rfl⟩, hc_t, hc_ne⟩
              dsimp only [hooksFSMulti] at hw_fs
              simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs; subst hw_fs
              simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin
              have hep_ne_t : s₁.epoch P ≠ t := hs₁_epP ▸ heq_t
              refine Or.inr
                { habort := hact.habort, hwin := hs₁_win,
                  hid := fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, Function.update_apply, hs₁_st, hact.hid, hQ],
                  htcur := fun Q => by
                    by_cases hQ : Q = P
                    · simp [GameState.record, Function.update_apply, hQ, hs₁_epP]
                    · simp [GameState.record, Function.update_apply, hQ, hs₁_st, hs₁_epQ Q hQ, hact.htcur],
                  hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hc_t ▸ hc),
                  hcache_ne := fun t' _ _ _ _ hne hc => hc_ne t' _ _ _ _ hne (hact.hcache_ne t' · · · · hne) hc,
                  hvR_t := fun Q v0 hv0 => by by_cases hQ : Q = P <;> exact hact.hvR_t Q v0 (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                  hvR_ne := fun Q t' v0 hne hv0 => by by_cases hQ : Q = P <;> exact hact.hvR_ne Q t' v0 hne (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                  htrans_wf := fun r0 hr0 => by
                    simp only [GameState.record, List.mem_cons] at hr0
                    rcases hr0 with rfl | hr_old
                    · exact ⟨hs₁_epP, by rw [hs₁_epP]; cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn1 ⊢ <;> exact hsIn1,
                        by simp [GameState.record], fun _ => by simp [GameState.record], fun h => (hep_ne_t h).elim⟩
                    · rw [hs₁_tr] at hr_old; rcases hact.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4, h5⟩
                      refine ⟨h1, h2, ?_, ?_, h5⟩
                      · by_cases hS : r0.pos.sender = P
                        · rw [hS, GameState.record, hs₁_epP]; rw [hS] at h3; omega
                        · simpa [GameState.record, hs₁_epQ _ hS] using h3
                      · by_cases hS : r0.pos.sender = P
                        · intro hEq; simp only [GameState.record, hS, hs₁_epP] at hEq; rw [hS] at h3; omega
                        · simpa [GameState.record, Function.update_of_ne hS, hs₁_epQ _ hS, hs₁_idxQ _ hS] using h4,
                  hsess := ?_ }
              rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
              · refine ⟨none, ⟨?_, fun Q idx hvS => ?_, hs.2.2⟩,
                  fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, Function.update_apply, hs₁_st, hQ] <;> exact hpin _⟩
                · by_cases hS : Party.senderOf t = P
                  · simp only [GameState.record, hS, hs₁_epP]; have := hs.1; rw [hS] at this; omega
                  · simpa [GameState.record, hs₁_epQ _ hS] using hs.1
                · by_cases hQ : Q = P
                  · subst Q; simp [GameState.record] at hvS
                  · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS; exact hs.2.1 Q idx hvS
              · refine ⟨some s₀, ⟨?_, ?_, ?_, hs.2.2.2.1,
                  fun hnone r0 hr0 hep0 => by
                    simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                    · exact hep_ne_t hep0
                    · exact hs.2.2.2.2.1 hnone r0 (hs₁_tr ▸ hr_old) hep0,
                  fun st hst => ?_⟩, ?_⟩
                · by_cases hS : Party.senderOf t = P
                  · simp only [GameState.record, hS, hs₁_epP]; have := hs.1; rw [hS] at this; omega
                  · simpa [GameState.record, hs₁_epQ _ hS] using hs.1
                · intro hep_rec; by_cases hS : Party.senderOf t = P
                  · simp only [GameState.record, hS] at hep_rec; exact (hep_ne_t hep_rec).elim
                  · simp only [GameState.record, Function.update_of_ne hS, hs₁_st, hs₁_epQ _ hS] at hep_rec ⊢; exact hs.2.1 hep_rec
                · intro Q idx hvS; by_cases hQ : Q = P
                  · subst Q; simp [GameState.record] at hvS
                  · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS
                    rcases hs.2.2.1 Q idx hvS with ⟨rfl, rfl, hsend⟩
                    exact ⟨rfl, rfl, fun hsIn => by simp only [GameState.record, hs₁_epQ _ hQ, Function.update_of_ne hQ, hs₁_idxQ _ hQ] at hsIn ⊢; exact hsend hsIn⟩
                · have h5 := hs.2.2.2.2.2 st hst
                  refine ⟨h5.1, h5.2.1,
                    fun r0 hr0 hep0 => by
                      simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                      · exact (hep_ne_t hep0).elim
                      · exact h5.2.2.1 r0 (hs₁_tr ▸ hr_old) hep0,
                    fun hh => let ⟨hsc0, htr0⟩ := h5.2.2.2.1 (hs₁_heal hh); ⟨hsc0, fun r_fs hr_fs => let ⟨m0, hm0⟩ := htr0 r_fs hr_fs; ⟨m0, by simp [GameState.record, hs₁_tr, hm0]⟩⟩,
                    fun r0 hr0 hep0 hnc0 => by
                      simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                      · exact (hep_ne_t hep0).elim
                      exact h5.2.2.2.2 r0 (hs₁_tr ▸ hr_old) hep0 (fun hc => hnc0 (by simp only [GameState.record, hs₁_cp]; split_ifs <;> simp [hc]))⟩
                · refine ⟨fun Q v0 hv0 => by by_cases hQ : Q = P <;> exact hpin.1 Q v0 (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                    fun ht_pos => ?_⟩
                  rcases hpin.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  exact ⟨Tc, σc, k, hc_t ▸ hc_Tc, fun hep_rec => by
                    by_cases hS : Party.senderOf t = P
                    · simp only [GameState.record, hS] at hep_rec; exact (hep_ne_t hep_rec).elim
                    · simp only [GameState.record, Function.update_of_ne hS, hs₁_st, hs₁_epQ _ hS] at hep_rec ⊢; exact hcur_Tc hep_rec,
                    fun r0 hr0 hep0 => by
                      simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                      · exact (hep_ne_t hep0).elim
                      · exact htr_Tc r0 (hs₁_tr ▸ hr_old) hep0⟩
          · have hsIn0 : P.sendsIn (es.g.epoch P) = true := by cases P <;> simp [Party.sendsIn] at hsIn1 ⊢ <;> omega
            simp only [hsIn1, Bool.false_eq_true, ↓reduceIte] at hep
            by_cases hqep : qep < es.g.epoch P
            · simp [hqep] at hep
            simp only [hqep, ↓reduceIte] at hep; injection hep with hs₁_eq; subst hs₁_eq
            rw [StateT.run_bind, liftH_run_eq, runPubIdeal_bind_eq, MonadAttach.mem_support_bind] at hw
            rcases hw with ⟨w_lift, hw_lift, hw_fin⟩
            rw [runPubIdeal_bind_eq, MonadAttach.mem_support_bind] at hw_lift
            rcases hw_lift with ⟨w_sd, hw_sd, hw_lp⟩
            simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
            dsimp only [vSend] at hw_sd
            simp only [hact.hid P, hact.htcur P, hsIn1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind] at hw_sd
            dsimp only [runPubIdeal] at hw_sd hw_fin
            by_cases heq_t : es.g.epoch P = t
            · have hP_send : P = Party.senderOf t := by cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn0 heq_t ⊢ <;> (rw [← heq_t]; exact hsIn0)
              subst hP_send
              rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
              · have := hs.1; omega
              · have hvS_eq := hs.2.1 heq_t; rcases (hs.2.2.1 _ s₀ hvS_eq).2.2 hsIn0 with ⟨_, hpre_idx⟩
                simp only [hvS_eq, hact.htcur (Party.senderOf t), StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hw_sd
                rcases hw_sd with ⟨w_fs, hw_fs, hw_ret⟩
                rcases fsSend_inr_step_post C ℓ Dh encPt encT idOf N Δcka tL t s₀ es.g
                    (es.g.epoch (Party.senderOf t), (es.g.st (Party.senderOf t)).curCkaMsg) pm es.h rc σ heq_t
                    (hpre_idx.elim (fun ⟨hn, hi⟩ => Or.inl ⟨hn, hi, hs.2.2.2.2.1 hn⟩)
                      (fun ⟨st₀, hsm, hls0⟩ => Or.inr ⟨st₀, hsm, hls0, hs.2.2.2.2.2 st₀ hsm⟩))
                    w_fs (heq_t ▸ hw_fs) with hsd_none | ⟨rawCt, st₂, hsd_ok, hc_sd, hσ_upd, hend₂, hls₂, hit₂, hrec₂⟩
                · simp only [hsd_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
                  simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin; exact Or.inl rfl
                · simp only [hsd_ok, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
                  simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin; rcases hrec₂ _ with ⟨hrec_idx, hrec_heal, hrec_unc⟩
                  refine Or.inr
                    { habort := hact.habort, hwin := hact.hwin,
                      hid := fun Q => by by_cases hQ : Q = Party.senderOf t <;> [subst Q; skip] <;> simp [GameState.record, hact.hid, *],
                      htcur := fun Q => by by_cases hQ : Q = Party.senderOf t <;> [subst Q; skip] <;> simp [GameState.record, hact.htcur, *],
                      hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hc_sd ▸ hc),
                      hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne (hc_sd ▸ hc),
                      hvR_t := fun Q v0 hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hact.hvR_t Q v0 (by simpa [GameState.record, Function.update_apply, hQ] using hv0),
                      hvR_ne := fun Q t' v0 hne hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hact.hvR_ne Q t' v0 hne (by simpa [GameState.record, Function.update_apply, hQ] using hv0),
                      htrans_wf := fun r0 hr0 => by
                        simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                        · exact ⟨rfl, by rw [heq_t], le_rfl, fun _ => by simp [GameState.record], fun _ => rfl⟩
                        · rcases hact.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4, h5⟩; refine ⟨h1, h2, h3, ?_, h5⟩
                          by_cases hS : r0.pos.sender = Party.senderOf t
                          · intro hEq; have := h4 hEq; rw [hS] at this; simp [GameState.record, hS]; omega
                          · simpa [GameState.record, Function.update_of_ne hS] using h4,
                      hsess := ?_ }
                  rw [hσ_upd]
                  refine ⟨some s₀, ⟨hs.1, fun _ => by simp [GameState.record], fun Q idx hvS => ?_,
                    fun idx st hne hst => by rw [Function.update_of_ne hne] at hst; exact hs.2.2.2.1 idx st hne hst,
                    by intro h; simp at h, fun st hst => by
                      simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                      simpa only [heq_t] using And.intro hend₂ (And.intro hit₂ (And.intro hrec_idx (And.intro hrec_heal hrec_unc)))⟩,
                    ⟨fun Q v0 hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hpin.1 Q v0 (by simpa [GameState.record, Function.update_apply, hQ] using hv0),
                     fun ht_pos => ?_⟩⟩
                  · by_cases hQ : Q = Party.senderOf t
                    · subst Q; simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hvS; subst hvS
                      exact ⟨rfl, rfl, fun _ => ⟨heq_t, Or.inr ⟨st₂, by simp, by simp [GameState.record, hls₂]⟩⟩⟩
                    · simp only [GameState.record, Function.update_of_ne hQ] at hvS; exact ((hs.2.2.1 Q idx hvS).1 |> hQ).elim
                  · rcases hpin.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                    exact ⟨Tc, σc, k, hc_sd ▸ hc_Tc, fun _ => by simpa [GameState.record] using hcur_Tc heq_t,
                      fun r0 hr0 hep0 => by
                        simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                        · exact hcur_Tc heq_t
                        · exact htr_Tc r0 hr_old hep0⟩
            · have hvS_not_inr : ∀ idx, (es.g.st P).vS ≠ some (.inr idx) := fun idx hvS => by
                rcases hact.hsess with ⟨none | _, hs, _⟩
                · exact hs.2.1 P idx hvS
                · rcases hs.2.2.1 P idx hvS with ⟨rfl, rfl, hsend⟩; exact heq_t (hsend hsIn0).1
              have ⟨st', e_out, hsd_ok, hwsd_h, hwsd_σ, hid', htcur', hvR', hvS'⟩ : ∃ st' e_out,
                  w_sd.1.1.1 = some (st', (es.g.epoch P, (es.g.st P).curCkaMsg), e_out) ∧ w_sd.1.1.2 = es.h ∧ w_sd.2 = σ ∧
                  st'.id = P ∧ st'.tcur = es.g.epoch P ∧ st'.vR = (es.g.st P).vR ∧ ∀ idx, st'.vS ≠ some (.inr idx) := by
                cases hvS0 : (es.g.st P).vS with
                | none =>
                  simp only [hvS0, hact.htcur P, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_sd; subst hw_sd
                  exact ⟨es.g.st P, default, rfl, rfl, rfl, hact.hid P, hact.htcur P, rfl, hvS_not_inr⟩
                | some v0 =>
                  cases v0 with
                  | inr idx => exact (hvS_not_inr idx hvS0).elim
                  | inl _ =>
                    dsimp only [hooksFSMulti] at hw_sd
                    simp only [hvS0, hact.htcur P, StateT.run_bind, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_sd
                    subst hw_sd; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩
              rw [hwsd_h, hwsd_σ] at hw_fin
              simp only [hsd_ok, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin
              refine Or.inr
                { habort := hact.habort, hwin := hact.hwin,
                  hid := fun Q => by by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [GameState.record, hid', hact.hid, *],
                  htcur := fun Q => by by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [GameState.record, htcur', hact.htcur, *],
                  hcache_t := hact.hcache_t, hcache_ne := hact.hcache_ne,
                  hvR_t := fun Q v0 hv0 => by by_cases hQ : Q = P <;> exact hact.hvR_t Q v0 (by simpa [GameState.record, Function.update_apply, hvR', hQ] using hv0),
                  hvR_ne := fun Q t' v0 hne hv0 => by by_cases hQ : Q = P <;> exact hact.hvR_ne Q t' v0 hne (by simpa [GameState.record, Function.update_apply, hvR', hQ] using hv0),
                  htrans_wf := fun r0 hr0 => by
                    simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                    · exact ⟨rfl, by cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn0 ⊢ <;> exact hsIn0,
                        by simp [GameState.record], fun _ => by simp [GameState.record], fun h => (heq_t h).elim⟩
                    · rcases hact.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4, h5⟩; refine ⟨h1, h2, h3, ?_, h5⟩
                      by_cases hS : r0.pos.sender = P
                      · intro hEq; simp only [GameState.record, hS, Function.update_self] at hEq ⊢; have := h4 (by simpa [hS] using hEq); rw [hS] at this; omega
                      · simpa [GameState.record, Function.update_of_ne hS] using h4,
                  hsess := ?_ }
              rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
              · refine ⟨none, ⟨hs.1, fun Q idx hvS => ?_, hs.2.2⟩,
                  fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, Function.update_apply, hvR', hQ] <;> exact hpin _⟩
                by_cases hQ : Q = P
                · subst Q; simp only [GameState.record, Function.update_self] at hvS; exact hvS' idx hvS
                · simp only [GameState.record, Function.update_of_ne hQ] at hvS; exact hs.2.1 Q idx hvS
              · refine ⟨some s₀, ⟨hs.1,
                  fun hep_rec => by
                    by_cases hS : Party.senderOf t = P
                    · exact (heq_t (hS ▸ hep_rec)).elim
                    · simp only [GameState.record, Function.update_of_ne hS] at hep_rec ⊢; exact hs.2.1 hep_rec,
                  fun Q idx hvS => ?_, hs.2.2.2.1,
                  fun hnone r0 hr0 hep0 => by
                    simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                    · exact heq_t hep0
                    · exact hs.2.2.2.2.1 hnone r0 hr_old hep0,
                  fun st hst => ?_⟩, ?_⟩
                · by_cases hQ : Q = P
                  · subst Q; simp only [GameState.record, Function.update_self] at hvS; exact (hvS' idx hvS).elim
                  · simp only [GameState.record, Function.update_of_ne hQ] at hvS
                    rcases hs.2.2.1 Q idx hvS with ⟨rfl, rfl, hsend⟩
                    exact ⟨rfl, rfl, fun hsIn => by simpa [GameState.record, Function.update_of_ne hQ] using hsend hsIn⟩
                · have h5 := hs.2.2.2.2.2 st hst
                  refine ⟨h5.1, h5.2.1,
                    fun r0 hr0 hep0 => by
                      simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                      · exact (heq_t hep0).elim
                      · exact h5.2.2.1 r0 hr_old hep0,
                    fun hh => let ⟨hsc0, htr0⟩ := h5.2.2.2.1 hh; ⟨hsc0, fun r_fs hr_fs => let ⟨m0, hm0⟩ := htr0 r_fs hr_fs; ⟨m0, by simp [GameState.record, hm0]⟩⟩,
                    fun r0 hr0 hep0 hnc0 => by
                      simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                      · exact (heq_t hep0).elim
                      exact h5.2.2.2.2 r0 hr_old hep0 (fun hc => hnc0 (by simp only [GameState.record]; split_ifs <;> simp [hc]))⟩
                · refine ⟨fun Q v0 hv0 => by by_cases hQ : Q = P <;> exact hpin.1 Q v0 (by simpa [GameState.record, Function.update_apply, hvR', hQ] using hv0),
                    fun ht_pos => ?_⟩
                  rcases hpin.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  exact ⟨Tc, σc, k, hc_Tc, fun hep_rec => by
                    by_cases hS : Party.senderOf t = P
                    · exact (heq_t (hS ▸ hep_rec)).elim
                    · simp only [GameState.record, Function.update_of_ne hS] at hep_rec ⊢; exact hcur_Tc hep_rec,
                    fun r0 hr0 hep0 => by
                      simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                      · exact (heq_t hep0).elim
                      · exact htr_Tc r0 hr_old hep0⟩
    · -- `challE`
      simp only [implEDFPaper, QueryImpl.add_apply, challE, StateT.run_bind, StateT.run_get, pure_bind,
        hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
      cases h_ep : es.g.epMgmt (2 + Δcka) qep P r.isSome <;>
        simp only [h_ep, Mode.cfg, Config.auth, Bool.not_false, Bool.or_true, ↓reduceIte,
          StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw <;> subst hw <;> exact Or.inr hact
    · -- `deliverE`
      simp only [implEDFPaper, QueryImpl.add_apply, deliverE, StateT.run_bind, StateT.run_get, pure_bind,
        hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
      cases hit_find : es.g.inTransit P.other c with
      | none => simp only [hit_find, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
      | some r_del =>
        have hr_mem := List.mem_of_find?_eq_some hit_find
        have hr_pred := List.find?_some hit_find; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
        have hr_ep : r_del.pos.epoch = c.1.1 := (hact.htrans_wf r_del hr_mem).1.trans (congrArg (fun x => x.1.1) hr_pred.2)
        simp only [hit_find, Mode.cfg, Config.auth, Bool.false_and, StateT.run_bind, liftH_run_eq, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw
        rcases hw with ⟨w_v, ⟨w_vr, hw_vr, hw_lp⟩, hw_fin⟩
        simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
        rcases vRecv_step_spec C ℓ Dh encPt encT idOf N Δcka tL t P es rc σ hact c (some r_del)
            (Or.inr ⟨r_del, hr_mem, congrArg Prod.fst hr_pred.2⟩) w_vr hw_vr with
          hvr_none | ⟨hvr_rej, hinv_rej⟩ | ⟨st', i', m', hvr_acc, _, _, hacc_inv⟩
        · simp only [hvr_none, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
          subst hw_fin; exact Or.inl rfl
        · simp only [hvr_rej, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
          subst hw_fin; exact Or.inr hinv_rej
        · dsimp only [commitE, hooksFSMulti] at hw_fin
          simp only [hvr_acc, StateT.run_bind, liftH_run_eq, StateT.run_pure, pure_bind, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin
          have hidem : { es.g.accept P st' r_del.pos with st := Function.update (es.g.accept P st' r_del.pos).st P st' } =
              es.g.accept P st' r_del.pos := by cases es.g; simp [GameState.accept, Function.update_idem]
          rw [hidem]; exact Or.inr (hacc_inv r_del.pos hr_ep fun _ => Or.inr ⟨r_del, hr_mem, rfl, rfl, hr_pred.2⟩)
    · -- `injectE`
      simp only [implEDFPaper, QueryImpl.add_apply, injectE, StateT.run_bind, StateT.run_get, pure_bind] at hw
      by_cases hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj (2 + Δcka))) = true
      · simp only [hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hw
        have hsafe_inj : es.g.safeInj (2 + Δcka) = true := by
          cases hsi : es.g.safeInj (2 + Δcka)
          · exact (hguard (by simp [hsi])).elim
          · rfl
        have hnot_tr : (es.g.inTransit P.other c).isSome = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.2
        simp only [StateT.run_bind, liftH_run_eq, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw
        rcases hw with ⟨w_v, ⟨w_vr, hw_vr, hw_lp⟩, hw_fin⟩
        simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
        refine hForgeTail P c (Or.inl hsafe_inj) hnot_tr w_vr hw_vr (w.1.1.2, w.2)
          (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
          (fun h => by simp only [h, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
          (fun st' i' m' h => by
            simp only [h] at hw_fin
            by_cases hcap : qep + 1 < c.1.1
            · simp only [hcap, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
            · simp only [hcap, ↓reduceIte] at hw_fin
              by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
              · simp only [htriv, ↓reduceIte] at hw_fin; dsimp only [commitE, hooksFSMulti] at hw_fin
                simp only [StateT.run_bind, liftH_run_eq, StateT.run_pure, pure_bind, StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inr (Or.inl ⟨htriv, by cases es.g; simp [GameState.accept, Function.update_idem]⟩)
              · simp only [Bool.not_eq_true] at htriv; by_cases ht_eq : c.1.1 = t
                · exact Or.inr (Or.inr ⟨htriv, ht_eq⟩)
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte, Mode.cfg, Config.auth, beq_iff_eq, ht_eq,
                    StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl)
    · -- `corrEPaper`
      simp only [implEDFPaper, QueryImpl.add_apply, corrEPaper, StateT.run_bind, StateT.run_get, pure_bind] at hw
      by_cases hguard : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
      · simp only [hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hw
        by_cases hdoom : (({ auth := true, tL := tL, tStar := t } : Mode).policy.leakDoom es.g (es.g.afterCorr P) ||
            ({ auth := true, tL := tL, tStar := t } : Mode).policy.corrDoom es.g P) = true
        · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inl rfl
        · simp only [hdoom, Bool.false_eq_true, ↓reduceIte] at hw; dsimp only [hooksFSMulti] at hw
          simp only [StateT.run_bind, liftH_run_eq, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw
          rcases hw with ⟨w_rv, ⟨w_h, hw_h, hw_lp⟩, hw_fin⟩
          simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
          have hafter_heal : healedBy (es.g.afterCorr P).tL (2 + Δcka) t = true → healedBy es.g.tL (2 + Δcka) t = true :=
            fun hh => hheal_leak _ (max (es.g.epoch .A) (es.g.epoch .B)) hh
          have hNoQueryCorr : MainActiveInv Δcka tL t { es with g := es.g.afterCorr P } σ :=
            { habort := hact.habort, hwin := hact.hwin, hid := hact.hid, htcur := hact.htcur,
              hcache_t := hact.hcache_t, hcache_ne := hact.hcache_ne, hvR_t := hact.hvR_t, hvR_ne := hact.hvR_ne,
              htrans_wf := hact.htrans_wf, hsess := by
                rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
                · exact ⟨none, hs, by simpa [SessPinOpt, GameState.afterCorr, GameState.leak] using hpin⟩
                · refine ⟨some s₀, ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun st hst => ?_⟩,
                    by simpa [SessPinOpt, GameState.afterCorr, GameState.leak] using hpin⟩
                  have h5 := hs.2.2.2.2.2 st hst
                  exact ⟨h5.1, h5.2.1, h5.2.2.1, fun hh => h5.2.2.2.1 (hafter_heal hh),
                    fun r0 hr0 hep0 hnc0 => h5.2.2.2.2 r0 hr0 hep0 (fun hc => hnc0 (by simp [GameState.afterCorr, GameState.leak, hc]))⟩ }
          cases hvSP : (es.g.st P).vS with
          | none =>
            simp only [hvSP, StateT.run_pure, pure_bind] at hw_h
            split at hw_h <;> simp [runPubIdeal] at hw_h <;> subst hw_h
            · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
              subst hw_fin; exact Or.inl rfl
            · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
              subst hw_fin; exact Or.inr hNoQueryCorr
          | some vS0 =>
            cases vS0 with
            | inl _ =>
              simp only [hvSP, StateT.run_pure, pure_bind] at hw_h
              split at hw_h <;> simp [runPubIdeal] at hw_h <;> subst hw_h
              · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inl rfl
              · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inr hNoQueryCorr
            | inr sIdx =>
              rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
              · exact (hs.2.1 P sIdx hvSP).elim
              · rcases hs.2.2.1 P sIdx hvSP with ⟨rfl, rfl, _⟩
                have hnot_heal_after : healedBy (es.g.afterCorr (Party.senderOf t)).tL (2 + Δcka) t = false := by
                  have hle : t ≤ max (es.g.epoch .A) (es.g.epoch .B) := by have := hs.1; cases hP : Party.senderOf t <;> (rw [hP] at this; omega)
                  cases htL : es.g.tL <;> simp [GameState.afterCorr, GameState.leak, _root_.CryptoGames.SM.maxOpt, htL, healedBy] <;> omega
                simp only [hvSP, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hw_h
                rcases runPubIdeal_liftFSMulti_corruptSender_support C ℓ encT idOf N sIdx es.h _ rc σ w_h hw_h with ⟨u, hu, hwu⟩
                have hcs_rev : ∀ (st₀ : IdealHSt Pt ℓ) (v0 : Option (RatchetSenderState (BitVec 256)) × IdealHSt Pt ℓ),
                    u = (v0.1, some v0.2) → (σ sIdx = none → st₀.1.lastSentIdx = 0 ∧ ∀ r0 ∈ es.g.trans, r0.pos.epoch ≠ t) →
                    (∀ st_ex, σ sIdx = some st_ex → st₀ = st_ex) → SessStInv Δcka t es.g st₀ →
                    v0 ∈ support ((corruptSenderH (m := ProbComp) (lChainPRG C.F) (hpIdeal N false) ()).run st₀) →
                    MainInv Δcka tL t w.1.1.2 w.2 := by
                  intro st₀ v0 hu_eq hif_none hif_some hst0 hu_cs; rw [hu_eq] at hwu
                  rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ v0.2 v0.1 hst0.1 hu_cs with
                    ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
                  rcases Option.isSome_iff_exists.mp hsome_res with ⟨_, hu1⟩
                  simp only [hu1, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] at hwu
                  split at hwu <;> simp only [↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu <;> subst hwu
                  · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                    subst hw_fin; exact Or.inl rfl
                  · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                    subst hw_fin
                    refine Or.inr
                      { habort := hact.habort, hwin := hact.hwin, hid := hact.hid, htcur := hact.htcur,
                        hcache_t := hact.hcache_t, hcache_ne := hact.hcache_ne, hvR_t := hact.hvR_t, hvR_ne := hact.hvR_ne,
                        htrans_wf := hact.htrans_wf, hsess := ?_ }
                    refine ⟨some sIdx, ⟨hs.1, hs.2.1, fun Q idx hvSQ => ?_,
                      fun idx st hne hst => by simp only at hst; rw [Function.update_of_ne hne] at hst; exact hs.2.2.2.1 idx st hne hst,
                      by intro h; simp at h, fun st hst => ?_⟩,
                      by simpa [SessPinOpt, GameState.afterCorr, GameState.leak] using hpin⟩
                    · rcases hs.2.2.1 Q idx hvSQ with ⟨rfl, rfl, hsendQ⟩
                      refine ⟨rfl, rfl, fun hsIn => ?_⟩
                      rcases hsendQ hsIn with ⟨hep_t, ⟨hnone, hidx0⟩ | ⟨st_ex, hsome, hls_ex⟩⟩
                      · exact ⟨hep_t, Or.inr ⟨v0.2, by simp, hls₁.trans ((hif_none hnone).1.trans hidx0.symm)⟩⟩
                      · have hst_eq := hif_some st_ex hsome; subst hst_eq; exact ⟨hep_t, Or.inr ⟨v0.2, by simp, hls₁.trans hls_ex⟩⟩
                    · simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                      refine ⟨hend₁, fun r_fs hr_fs => by rw [hit₁] at hr_fs; rw [hls₁]; exact hst0.2.1 r_fs hr_fs,
                        fun r0 hr0 hep0 => hls₁ ▸ hst0.2.2.1 r0 hr0 hep0,
                        (fun hh => by change healedBy (es.g.afterCorr (Party.senderOf t)).tL (2 + Δcka) t = true at hh; rw [hnot_heal_after] at hh; cases hh),
                        fun r0 hr0 hep0 hnc0 => ?_⟩
                      rcases hst0.2.2.2.2 r0 hr0 hep0 (fun hc => hnc0 (by simp [GameState.afterCorr, GameState.leak, hc])) with ⟨hc_f, hct_m⟩
                      have hle_ls := hst0.2.2.1 r0 hr0 hep0
                      refine ⟨?_, fun r_fs hr_fs => hct_m r_fs (hit₁ ▸ hr_fs)⟩
                      cases hsc0 : st₀.1.senderCorruptedAt with
                      | none => simp [HState.isCompromised, hsc₁, hsc0, Nat.not_lt.mpr hle_ls]
                      | some j0 => simpa [HState.isCompromised, hsc₁, hsc0] using hc_f
                cases hσ0 : σ sIdx with
                | none =>
                  rw [hσ0] at hu; simp only [lazyInit_run_none', fsInit, bind_assoc, pure_bind,
                    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hu
                  rcases hu with ⟨b, _, v0, hv0, hvu⟩
                  exact hcs_rev (hInit b .unknown) v0 hvu (fun _ => ⟨rfl, hs.2.2.2.2.1 hσ0⟩)
                    (fun _ h => by rw [hσ0] at h; cases h)
                    ⟨rfl, by simp [hInit], fun r0 hr0 hep0 => (hs.2.2.2.2.1 hσ0 r0 hr0 hep0).elim,
                      fun _ => ⟨rfl, by simp [hInit]⟩, fun r0 hr0 hep0 _ => (hs.2.2.2.2.1 hσ0 r0 hr0 hep0).elim⟩ hv0
                | some st₀ =>
                  rw [hσ0, lazyInit_run_some', map_eq_bind_pure_comp, MonadAttach.mem_support_bind] at hu
                  rcases hu with ⟨v0, hv0, hvu⟩; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hvu
                  exact hcs_rev st₀ v0 hvu (fun h => by rw [hσ0] at h; cases h)
                    (fun _ h => Option.some.inj (hσ0.symm.trans h)) (hs.2.2.2.2.2 st₀ hσ0) hv0
    · -- `deliverForgeE`
      simp only [implEDFPaper, QueryImpl.add_apply, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind,
        hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
      cases hit_c : es.g.inTransit P.other c with
      | none => simp only [hit_c, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
      | some r_ref =>
        simp only [hit_c] at hw
        by_cases hguard : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r_ref.pos || c.1 != c'.1) = true
        · simp only [hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hw
          have hr_ref_mem := List.mem_of_find?_eq_some hit_c
          have hr_ref_pred := List.find?_some hit_c; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_ref_pred
          have hc_hdr_eq : c.1 = c'.1 := by by_contra hne; exact hguard (by simp [hne])
          have hnot_tr' : (es.g.inTransit P.other c').isSome = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.1
          simp only [StateT.run_bind, liftH_run_eq, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw
          rcases hw with ⟨w_v, ⟨w_vr, hw_vr, hw_lp⟩, hw_fin⟩
          simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
          refine hForgeTail P c' (Or.inr ⟨r_ref, hr_ref_mem, (congrArg Prod.fst hr_ref_pred.2).trans hc_hdr_eq⟩) hnot_tr' w_vr hw_vr (w.1.1.2, w.2)
            (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun h => by simp only [h, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun st' i' m' h => by
              simp only [h] at hw_fin
              by_cases hcap : (decide (qep + 1 < c'.1.1) || c'.1.1 != r_ref.pos.epoch) = true
              · simp only [hcap, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
              · simp only [Bool.not_eq_true] at hcap; simp only [hcap, Bool.false_eq_true, ↓reduceIte] at hw_fin
                by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, c'.1.1, i'⟩ = true
                · simp only [htriv, ↓reduceIte] at hw_fin; dsimp only [commitE, hooksFSMulti] at hw_fin
                  simp only [StateT.run_bind, liftH_run_eq, StateT.run_pure, pure_bind, StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin; exact Or.inr (Or.inl ⟨htriv, by cases es.g; simp [GameState.accept, Function.update_idem]⟩)
                · simp only [Bool.not_eq_true] at htriv; by_cases ht_eq : c'.1.1 = t
                  · exact Or.inr (Or.inr ⟨htriv, ht_eq⟩)
                  · simp only [htriv, Bool.false_eq_true, ↓reduceIte, Mode.cfg, Config.auth, beq_iff_eq, ht_eq,
                      StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl)

private theorem redFSAuthDFPaperMulti_la_false_zero (lam : Pt) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N false
      (redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep false tL t A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hsim : ∀ (m : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (es : PaperEState Pt ℓ) rc σ, MainInv Δcka tL t es σ →
      ∀ u ∈ support (runPubIdeal C ℓ encT idOf N false
        ((simulateQ (implEDFPaper (hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
              (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka ⟨true, tL, t⟩ false false)
            (2 + Δcka) qep maxForwardJumps (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy) m).run es) rc σ),
        MainInv Δcka tL t u.1.1.2 u.2 := by
    intro m; induction m using OracleComp.inductionOn with
    | pure _ => intro _ _ _ hinv u hu; simp only [simulateQ_pure, StateT.run_pure, runPubIdeal, support_pure, Set.mem_singleton_iff] at hu; subst hu; exact hinv
    | query_bind q k ih =>
      intro es rc σ hinv u hu
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind] at hu
      rcases runPubIdeal_bind_support_false _ _ rc σ hu with ⟨z, hz, hu'⟩
      exact ih z.1.1.1 z.1.1.2 z.1.2 z.2 (implEDFPaper_step_mainInv C ℓ Dh encPt encT idOf N Δcka qep tL t q es rc σ hinv z hz) u hu'
  intro w hw; unfold redFSAuthDFPaperMulti runFSMultiDFPaper at hw
  have hms : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip = maxForwardJumps := rfl
  rw [hms, bind_assoc] at hw
  rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw with ⟨z₀, hz₀, hw₁⟩
  have ⟨hinv₀, hrc₀, hσ₀⟩ := initFSMultiRaw_mainInv C ℓ Dh encPt encT idOf N lam Δcka tL t (fun _ => false) (fun _ => none) z₀ hz₀
  rw [hrc₀, hσ₀] at hw₁
  rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw₁ with ⟨z₁, hz₁, hw₂⟩
  have hinv₁ := hsim A z₀.1.1 (fun _ => false) (fun _ => none) hinv₀ z₁ hz₁
  simp only [Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₂
  subst hw₂; exact authOut_eq_false_of_mainInv hinv₁

end PaperMultiEndZero

section MultiSessEndZero

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- Ideal-cutoff (`hp cut cut la`) zero-output theorem for `redFSAuthDFPaperMulti`. -/
theorem multiSessEndWinProb_redFSAuthDFPaperMulti_eq_zero
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qR Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (hqR : 2 * q ≤ qR) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la' tL t A))
      la = 0 := by
  refine multiSessEndWinProb_eq_zero_of_hpIdeal C ℓ encT idOf q qR
    (fun la' => redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la' tL t A) la (fun la' s => ?_) hqR ?_
  · convert redFSAuthDFPaperMulti_sess_isQueryBoundP (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam q Δcka qep tL t la' A hq s using 2
    rename_i x; rcases x with _ | ⟨_, _⟩ <;> rfl
  · refine multiSessPubToAD_support_of_runPubIdeal C ℓ encT idOf (authHopCutoff maxForwardJumps qR la) la _ ?_
    cases la with
    | false => exact redFSAuthDFPaperMulti_la_false_zero C ℓ Dh encPt encT idOf (authHopCutoff maxForwardJumps qR false) lam Δcka qep tL t A
    | true => exact redFSAuthDFPaperMulti_la_true_zero C ℓ Dh encPt encT idOf lam (authHopCutoff maxForwardJumps qR true) Δcka qep tL t A

end MultiSessEndZero

end

end Computational.Proofs.E2E.SessionAuthMultiEnd
