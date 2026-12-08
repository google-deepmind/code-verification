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
import Computational.Proofs.E2E.SessionAuthWireEnd
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD
import Computational.Proofs.CryptoGames.SM.Theorem1.Queries
import Computational.Proofs.E2E.SpkHop2A
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow

/-!
# Multi-Session Ideal-Cutoff (`multiSessEndWinProb = 0`) Base Helpers

Shared ideal-cutoff (`hpIdeal N la`) step lemmas, `PubLaSafe` / `CoinOnly` combinators,
`liftFSMulti` / `liftFSMultiDFBucket` support bridges, and `hooksFSMulti` `la = true` safety
used across `SessionAuthMultiEnd`, `SessionAuthMultiEndPaper`, and `SessionAuthMultiEndBucket*`.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiEnd

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party AEADScheme)
open _root_.CryptoGames.FSAEAD (ReceiveResult RatchetSenderState RatchetReceiverState withPub)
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
  mem_support_genUpTo mem_support_decIdx mem_support_encIdx mem_support_senderKey
  mem_support_receiveH_none mem_support_receiveH_some)
open _root_.CryptoGames.SM.Construction.AuthL11 (evalDist_bind_eq_zero)

theorem decIdx_hpIdeal_none {CK MK AD M C : Type}
    [DecidableEq AD] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (N : ℕ) (la : Bool) (i : ℕ) (a : AD) (e : C)
    (s : HSt CK MK AD M C) (hc : s.1.isCompromised i = false) :
    (decIdx ae (hpIdeal N la) (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp))
      none i a e).run s = pure (none, s) := by
  have hk : _root_.CryptoGames.FSAEAD.Thm5.kind (hpIdeal N la)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) s.1 i = .ideal := by
    simp [_root_.CryptoGames.FSAEAD.Thm5.kind, hpIdeal, hc]
  simp [decIdx, getH, onH, hk]

theorem isCompromised_of_senderCorruptedAt_none {CK MK AD M C : Type}
    (st : HState CK MK AD M C) (h : st.senderCorruptedAt = none) (i : ℕ) :
    st.isCompromised i = false := by
  simp [HState.isCompromised, h]

theorem genUpTo_preserves_meta {CK MK AD M C : Type} [SampleableType MK] [SampleableType CK]
    (G : ℕ → _root_.PRGScheme CK (CK × MK)) (P : _root_.CryptoGames.FSAEAD.Thm5.Params) (i : ℕ)
    (s s' : HSt CK MK AD M C) (u : Unit)
    (hmem : (u, s') ∈ support (StateT.run (m := ProbComp) (genUpTo G P (DG G) i) s)) :
    s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧ s'.1.lastSentIdx = s.1.lastSentIdx ∧
    s'.1.ended = s.1.ended ∧ s'.1.inTransit = s.1.inTransit := by
  rcases mem_support_genUpTo G hmem with ⟨_, hks⟩; rw [hks]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem receiveH_preserves_senderCorruptedAt {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK))
    (maxSkip : ℕ) (P : _root_.CryptoGames.FSAEAD.Thm5.Params)
    (hint : Option M) (a : AD) (c : ℕ × C) (s s' : HSt CK MK AD M C) {r : Option (ℕ × M)}
    (hmem : (r, s') ∈ support ((receiveH ae G maxSkip P (DG G)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) hint a c).run s)) :
    s'.1.senderCorruptedAt = s.1.senderCorruptedAt := by
  rcases c with ⟨i, e⟩; unfold receiveH at hmem
  simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  split at hmem
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨m?, s₁⟩, hd, hm⟩; rw [(mem_support_decIdx ae hd).1] at hm
    cases m? <;> simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.ext_iff] at hm <;> rw [hm.2.1]
  · split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem; rw [hmem.2.1]
    · split at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem; rw [hmem.2.1]
      · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨_, s₁⟩, hg, hmem⟩; rcases mem_support_genUpTo G hg with ⟨_, hks⟩
        rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨m?, s₂⟩, hd, hm⟩; rw [(mem_support_decIdx ae hd).1] at hm
        cases m? <;> simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.ext_iff] at hm <;> rw [hm.2.1, hks]

theorem receiveH_hpIdeal_props {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK))
    (maxSkip N : ℕ) (la : Bool) (hint : Option M) (a : AD) (c : ℕ × C)
    (s s' : HSt CK MK AD M C) {r : Option (ℕ × M)}
    (hmem : (r, s') ∈ support ((receiveH ae G maxSkip (hpIdeal N la) (DG G)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) hint a c).run s)) :
    s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧ s'.1.lastSentIdx = s.1.lastSentIdx ∧
    s'.1.ended = s.1.ended ∧ s'.1.inTransit = s.1.inTransit ∧
    (∀ i' m', r = some (i', m') →
      i' = c.1 ∧ (hint = none → s.1.isCompromised i' = true ∧ ∃ c₀, s.1.senderCorruptedAt = some c₀ ∧ c₀ < i') ∧
      (∀ m₀, hint = some m₀ → m' = m₀)) := by
  rcases c with ⟨i, e⟩; unfold receiveH at hmem
  simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  have hdec_acc : ∀ s₀ m₁ (s₁ : HSt CK MK AD M C), s₀.1.senderCorruptedAt = s.1.senderCorruptedAt →
      (some m₁, s₁) ∈ support ((decIdx (m := ProbComp) ae (hpIdeal N la) none hint i a e).run s₀) →
      (hint = none → s.1.isCompromised i = true ∧ ∃ c₀, s.1.senderCorruptedAt = some c₀ ∧ c₀ < i) ∧
      (∀ m₀, hint = some m₀ → m₁ = m₀) := by
    intro s₀ m₁ s₁ hsc hd; refine ⟨fun hhint => ?_, fun m₀ hhint => ?_⟩
    · subst hhint
      cases hc : s.1.isCompromised i with
      | false =>
        have hc₀ : s₀.1.isCompromised i = false := by simpa [HState.isCompromised, hsc] using hc
        rw [decIdx_hpIdeal_none ae N la i a e s₀ hc₀, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hd
        exact nomatch hd.1
      | true =>
        cases hsc' : s.1.senderCorruptedAt with
        | none => simp [HState.isCompromised, hsc'] at hc
        | some c₀ => simp only [HState.isCompromised, hsc', decide_eq_true_eq] at hc; exact ⟨rfl, c₀, rfl, hc⟩
    · subst hhint; simp only [decIdx, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
        Option.some.injEq] at hd; exact hd.1
  split at hmem
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨m?, s₁⟩, hd, hm⟩; have hs₁ := (mem_support_decIdx ae hd).1
    cases m? with
    | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hm
      rcases hm with ⟨rfl, hs'1, _⟩; rw [hs'1, hs₁]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
    | some msg =>
      simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hm
      rcases hm with ⟨hr, hs'1, _⟩
      refine ⟨by rw [hs'1, hs₁], by rw [hs'1, hs₁], by rw [hs'1, hs₁], by rw [hs'1, hs₁], fun i' m' hEq => ?_⟩
      rw [hr] at hEq; rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, rfl⟩
      exact ⟨rfl, hdec_acc s msg s₁ rfl hd⟩
  · split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨rfl, hs'1, _⟩; rw [hs'1]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
    · split at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rcases hmem with ⟨rfl, hs'1, _⟩; rw [hs'1]; exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
      · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨_, s₁⟩, hg, hmem⟩
        rcases genUpTo_preserves_meta G (hpIdeal N la) i s s₁ _ hg with ⟨h1, h2, h3, h4⟩
        rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨m?, s₂⟩, hd, hm⟩; have hs₂ := (mem_support_decIdx ae hd).1
        cases m? with
        | none =>
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hm
          rcases hm with ⟨rfl, hs'1, _⟩; rw [hs'1, hs₂]; exact ⟨h1, h2, h3, h4, fun _ _ h => nomatch h⟩
        | some msg =>
          simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hm
          rcases hm with ⟨hr, hs'1, _⟩
          refine ⟨by rw [hs'1, hs₂, h1], by rw [hs'1, hs₂, h2], by rw [hs'1, hs₂, h3], by rw [hs'1, hs₂, h4], fun i' m' hEq => ?_⟩
          rw [hr] at hEq; rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, rfl⟩
          exact ⟨rfl, hdec_acc s₁ msg s₂ h1 hd⟩

theorem injectH_hpIdeal_uncorr_not_accepted {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK))
    (maxSkip N : ℕ) (la : Bool) (q : AD × (ℕ × C))
    (s s' : HSt CK MK AD M C) (hcorr : s.1.senderCorruptedAt = none)
    {res : Option (ReceiveResult M)}
    (hmem : (res, s') ∈ support ((injectH ae G maxSkip (hpIdeal N la) (DG G)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) q).run s)) :
    s'.1.senderCorruptedAt = none ∧ ∀ i mo', res ≠ some (.accepted i mo') := by
  unfold injectH at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  split at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rcases hmem with ⟨rfl, hs'1, _⟩; exact ⟨by rw [hs'1, hcorr], fun _ _ h => nomatch h⟩
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨r, s₁⟩, hr₁, hr₂⟩
    rcases receiveH_hpIdeal_props ae G maxSkip N la none q.1 q.2 s s₁ hr₁ with ⟨hcorr₁, _, _, _, hacc⟩
    cases r with
    | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hr₂
      rcases hr₂ with ⟨rfl, hs'1, _⟩; exact ⟨by rw [hs'1, hcorr₁, hcorr], fun _ _ h => nomatch h⟩
    | some im =>
      rcases (hacc im.1 im.2 rfl).2.1 rfl with ⟨_, c₀, hc₀, _⟩; rw [hcorr] at hc₀; exact nomatch hc₀

theorem fsImpl_hpIdeal_true_step {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip N : ℕ) (q : (fsSpec CK MK AD M C).Domain)
    (s s' : HSt CK MK AD M C) (hcorr : s.1.senderCorruptedAt = none)
    {r : (fsSpec CK MK AD M C).Range q}
    (hmem : (r, s') ∈ support ((fsImpl ideal ae G maxSkip (hpIdeal N true) q).run s)) :
    s'.1.senderCorruptedAt = none := by
  unfold fsImpl _root_.CryptoGames.FSAEAD.Thm5.oraclesWith at hmem
  rcases q with ((((q_tr | q_ch) | q_cs) | q_cr) | q_dl) | q_ij
  · change (r, s') ∈ support ((transmitHWith ideal ae G (hpIdeal N true) (DG G) none q_tr).run s) at hmem
    unfold transmitHWith at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem; rw [hmem.2.1, hcorr]
    · simp only [StateT.run_bind, MonadAttach.mem_support_bind, modifyH_run, pure_bind,
        StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨⟨_, s₁⟩, h₁, ⟨_, s₂⟩, h₂, _, hs'1, _⟩
      rcases mem_support_genUpTo G h₁ with ⟨_, hks⟩; rw [hs'1, mem_support_encIdx ideal ae h₂, hks, hcorr]
  · change (r, s') ∈ support ((challengeHWith ideal ae G (hpIdeal N true) (DG G) none q_ch).run s) at hmem
    unfold challengeHWith at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem; rw [hmem.2.1, hcorr]
    · simp only [StateT.run_bind, MonadAttach.mem_support_bind, modifyH_run, pure_bind,
        StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨⟨_, s₁⟩, h₁, ⟨_, s₂⟩, h₂, _, hs'1, _⟩
      rcases mem_support_genUpTo G h₁ with ⟨_, hks⟩; rw [hs'1, mem_support_encIdx ideal ae h₂, hks, hcorr]
  · change (r, s') ∈ support ((corruptSenderH G (hpIdeal N true) q_cs).run s) at hmem
    unfold corruptSenderH at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem; rw [hmem.2.1, hcorr]
    · simp only [_root_.CryptoVerification.E2E.Signed.SessionWire.hpIdeal_la, ↓reduceIte,
        StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
  · change (r, s') ∈ support ((corruptReceiverH G (hpIdeal N true) q_cr).run s) at hmem
    unfold corruptReceiverH at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem; rw [hmem.2.1, hcorr]
    · simp only [_root_.CryptoVerification.E2E.Signed.SessionWire.hpIdeal_la, ↓reduceIte,
        StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
  · change (r, s') ∈ support ((deliverH ae G maxSkip (hpIdeal N true) (DG G) none q_dl).run s) at hmem
    unfold deliverH at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem; rw [hmem.2.1, hcorr]
    · cases hfind : s.1.inTransit.find? (fun rec => rec.ad == q_dl.1 && rec.ct == q_dl.2) with
      | none => simp only [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem; rw [hmem.2.1, hcorr]
      | some rec =>
        simp only [hfind, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨ro, s₁⟩, hr₁, hr₂⟩
        have hcorr₁ := receiveH_preserves_senderCorruptedAt ae G maxSkip (hpIdeal N true) (some rec.msg) q_dl.1 q_dl.2 s s₁ hr₁
        cases ro <;> simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.ext_iff, HState.removeFromTransit] at hr₂ <;> (rw [hr₂.2.1]; exact hcorr₁.trans hcorr)
  · change (r, s') ∈ support ((injectH ae G maxSkip (hpIdeal N true) (DG G) none q_ij).run s) at hmem
    exact (injectH_hpIdeal_uncorr_not_accepted ae G maxSkip N true q_ij s s' hcorr hmem).1

theorem injectH_hpIdeal_false_step_spec {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK)) (maxSkip N : ℕ)
    (q : AD × (ℕ × C)) (s s' : HSt CK MK AD M C) (res : Option (ReceiveResult M))
    (hmem : (res, s') ∈ support (StateT.run (m := ProbComp) (injectH ae G maxSkip (hpIdeal N false) (DG G) none q) s)) :
    s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧ s'.1.lastSentIdx = s.1.lastSentIdx ∧
    s'.1.ended = s.1.ended ∧ (∀ r' ∈ s'.1.inTransit, r' ∈ s.1.inTransit) ∧
    (∀ i' mo', res = some (.accepted i' mo') → i' = q.2.1 ∧ s.1.isCompromised i' = true) ∧
    ((∀ i' mo', res ≠ some (.accepted i' mo')) → s'.1.inTransit = s.1.inTransit) := by
  unfold injectH at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, fun _ h => h, fun _ _ h => (by cases h), fun _ => rfl⟩
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨ro, s₁⟩, hro, hs'⟩
    rcases receiveH_hpIdeal_props ae G maxSkip N false none q.1 q.2 s s₁ hro with ⟨h1, h2, h3, h4, hacc⟩
    cases ro with
    | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hs'
      rcases hs' with ⟨rfl, rfl⟩; exact ⟨h1, h2, h3, fun _ h => h4 ▸ h, fun _ _ h => (by cases h), fun _ => h4⟩
    | some im =>
      rcases hacc im.1 im.2 rfl with ⟨him1, him2, _⟩
      simp only [hpIdeal, Bool.false_and, Bool.or_false, StateT.run_bind, modifyH_run,
        StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq, HState.removeFromTransit] at hs'
      rcases hs' with ⟨_, rfl, rfl, rfl⟩
      refine ⟨h1, h2, h3, fun r' hr' => h4 ▸ (List.mem_filter.mp hr').1, fun i₀ _ ha => ?_, fun hn => (hn im.1 (some im.2) rfl).elim⟩
      rcases Option.some.inj ha with ha'; injection ha' with hi₀ _; exact ⟨hi₀ ▸ him1, hi₀ ▸ (him2 rfl).1⟩

theorem deliverH_hpIdeal_false_step_spec {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK)) (maxSkip N : ℕ)
    (q : AD × (ℕ × C)) (s s' : HSt CK MK AD M C) (res : Option (ReceiveResult M))
    (hct_idx : ∀ r ∈ s.1.inTransit, r.ct.1 = r.idx)
    (hmem : (res, s') ∈ support (StateT.run (m := ProbComp) (deliverH ae G maxSkip (hpIdeal N false) (DG G) none q) s)) :
    (res = none ∧ s' = s) ∨
    ∃ r_fs ∈ s.1.inTransit,
      r_fs.ad = q.1 ∧ r_fs.ct = q.2 ∧ s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧
      s'.1.lastSentIdx = s.1.lastSentIdx ∧ s'.1.ended = s.1.ended ∧
      ((res = some .rejected ∧ s'.1.inTransit = s.1.inTransit) ∨
       (∃ mo', res = some (.accepted r_fs.idx mo') ∧
         s'.1.inTransit = s.1.inTransit.filter (·.idx != r_fs.idx))) := by
  unfold deliverH at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; exact Or.inl hmem
  · cases hfind : s.1.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) with
    | none => simp only [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; exact Or.inl hmem
    | some r_fs =>
      have hr_mem := List.mem_of_find?_eq_some hfind
      have hr_pred := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hr_pred
      simp only [hfind, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
      rcases hmem with ⟨⟨ro, s₁⟩, hro, hs'⟩
      have hidx_eq : q.2.1 = r_fs.idx := by rw [← hr_pred.2, hct_idx r_fs hr_mem]
      rcases receiveH_hpIdeal_props ae G maxSkip N false (some r_fs.msg) q.1 q.2 s s₁ hro with ⟨h1, h2, h3, h4, hacc⟩
      refine Or.inr ⟨r_fs, hr_mem, hr_pred.1, hr_pred.2, ?_⟩
      cases ro with
      | none =>
        simp only [StateT.run_bind, modifyH_run, StateT.run_pure, MonadAttach.mem_support_bind,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hs'
        rcases hs' with ⟨_, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3, Or.inl ⟨rfl, h4⟩⟩
      | some im =>
        have hi := (hacc im.1 im.2 rfl).1.trans hidx_eq
        simp only [StateT.run_bind, modifyH_run, StateT.run_pure, MonadAttach.mem_support_bind,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq, HState.removeFromTransit] at hs'
        rcases hs' with ⟨_, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3, Or.inr ⟨_, by rw [hi], by rw [hi, h4]⟩⟩

theorem transmitHWith_hpIdeal_false_step_spec {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → _root_.PRGScheme CK (CK × MK)) (N : ℕ)
    (q : AD × M) (s s' : HSt CK MK AD M C) (res : Option (ℕ × C)) (hend : s.1.ended = false)
    (hmem : (res, s') ∈ support (StateT.run (m := ProbComp) (transmitHWith ideal ae G (hpIdeal N false) (DG G) none q) s)) :
    ∃ rawCt, res = some (s.1.lastSentIdx + 1, rawCt) ∧ s'.1.ended = false ∧
      s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧ s'.1.lastSentIdx = s.1.lastSentIdx + 1 ∧
      s'.1.inTransit = ⟨s.1.lastSentIdx + 1, q.1, q.2, (s.1.lastSentIdx + 1, rawCt)⟩ :: s.1.inTransit := by
  unfold transmitHWith at hmem
  simp only [StateT.run_bind, getH_run, pure_bind, hend, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hmem
  rcases hmem with ⟨⟨_, s₁⟩, hgen, ⟨rawCt, s₂⟩, henc, hfin⟩
  rcases genUpTo_preserves_meta G (hpIdeal N false) (s.1.lastSentIdx + 1) s s₁ _ hgen with ⟨h1, _, h3, h4⟩
  rcases mem_support_encIdx ideal ae henc with rfl
  simp only [modifyH_run, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
  rcases hfin with ⟨_, rfl, rfl, rfl⟩
  exact ⟨rawCt, rfl, h3.trans hend, h1, rfl, by rw [h4]⟩

theorem corruptSenderH_hpIdeal_false_step_spec {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (G : ℕ → _root_.PRGScheme CK (CK × MK)) (N : ℕ)
    (s s' : HSt CK MK AD M C) (res : Option (RatchetSenderState CK)) (hend : s.1.ended = false)
    (hmem : (res, s') ∈ support (StateT.run (m := ProbComp) (corruptSenderH G (hpIdeal N false) ()) s)) :
    res.isSome = true ∧ s'.1.ended = false ∧
    s'.1.senderCorruptedAt = some (s.1.senderCorruptedAt.getD s.1.lastSentIdx) ∧
    s'.1.lastSentIdx = s.1.lastSentIdx ∧ s'.1.inTransit = s.1.inTransit := by
  unfold corruptSenderH at hmem
  simp only [StateT.run_bind, getH_run, pure_bind, hend, hpIdeal, Bool.false_eq_true, ↓reduceIte,
    MonadAttach.mem_support_bind] at hmem
  rcases hmem with ⟨⟨_, s₁⟩, hsk, hfin⟩
  have hsk_pres : s₁.1 = s.1 := mem_support_senderKey G hsk
  simp only [modifyH_run, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
  rcases hfin with ⟨_, rfl, rfl, rfl⟩; simp [hsk_pres, hend]

theorem transmitHWith_hpIdeal_main_props {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (N : ℕ) (q : AD × M) (s s' : HSt CK MK AD M C) {r : Option (ℕ × C)}
    (hmem : (r, s') ∈ support ((transmitHWith ideal ae G (hpIdeal N false) (DG G)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) q).run s)) :
    s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧
    ((r = none ∧ s'.1.lastSentIdx = s.1.lastSentIdx) ∨
      (∃ e, r = some e ∧ e.1 = s.1.lastSentIdx + 1 ∧ s'.1.lastSentIdx = s.1.lastSentIdx + 1)) := by
  cases hend : s.1.ended with
  | true =>
    unfold transmitHWith at hmem
    simp only [StateT.run_bind, getH_run, pure_bind, hend, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rcases hmem with ⟨rfl, hs'1, _⟩; rw [hs'1]; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | false =>
    rcases transmitHWith_hpIdeal_false_step_spec ideal ae G N q s s' r hend hmem with ⟨rawCt, hr, _, hsc, hls, _⟩
    exact ⟨hsc, Or.inr ⟨(s.1.lastSentIdx + 1, rawCt), hr, rfl, hls⟩⟩

theorem corruptSenderH_hpIdeal_main_props {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (G : ℕ → PRGScheme CK (CK × MK)) (N : ℕ) (u : Unit) (s s' : HSt CK MK AD M C)
    {r : Option (RatchetSenderState CK)}
    (hmem : (r, s') ∈ support ((corruptSenderH G (hpIdeal N false) u : StateT (HSt CK MK AD M C) ProbComp _).run s)) :
    s'.1.lastSentIdx = s.1.lastSentIdx ∧
    ((r = none ∧ s'.1.senderCorruptedAt = s.1.senderCorruptedAt) ∨
      (∃ ss, r = some ss ∧ s'.1.senderCorruptedAt = some (s.1.senderCorruptedAt.getD s.1.lastSentIdx))) := by
  cases u; cases hend : s.1.ended with
  | true =>
    unfold corruptSenderH at hmem
    simp only [StateT.run_bind, getH_run, pure_bind, hend, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rcases hmem with ⟨rfl, hs'1, _⟩; rw [hs'1]; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | false =>
    rcases corruptSenderH_hpIdeal_false_step_spec G N s s' r hend hmem with ⟨hsome, _, hsc, hls, _⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨ss, rfl⟩; exact ⟨hls, Or.inr ⟨ss, rfl, hsc⟩⟩

theorem deliverH_hpIdeal_main_props {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK))
    (maxSkip N : ℕ) (q : AD × (ℕ × C)) (s s' : HSt CK MK AD M C) {r : Option (ReceiveResult M)}
    (hmem : (r, s') ∈ support ((deliverH ae G maxSkip (hpIdeal N false) (DG G)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) q).run s)) :
    s'.1.lastSentIdx = s.1.lastSentIdx ∧ s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧
    (∀ i' mo', r = some (.accepted i' mo') → i' = q.2.1) := by
  unfold deliverH at hmem; simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  split at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rcases hmem with ⟨rfl, hs'1, _⟩; rw [hs'1]; exact ⟨rfl, rfl, fun _ _ h => nomatch h⟩
  · cases hfind : s.1.inTransit.find? (fun rec => rec.ad == q.1 && rec.ct == q.2) with
    | none =>
      simp only [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨rfl, hs'1, _⟩; rw [hs'1]; exact ⟨rfl, rfl, fun _ _ h => nomatch h⟩
    | some rec =>
      simp only [hfind, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
      rcases hmem with ⟨⟨ro, s₁⟩, hr₁, hr₂⟩
      rcases receiveH_hpIdeal_props ae G maxSkip N false (some rec.msg) q.1 q.2 s s₁ hr₁ with ⟨hcorr₁, hlast₁, _, _, hacc₁⟩
      cases ro with
      | none =>
        simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.ext_iff] at hr₂
        rcases hr₂ with ⟨rfl, hs'1, _⟩; rw [hs'1]; exact ⟨hlast₁, hcorr₁, fun _ _ h => nomatch h⟩
      | some im =>
        simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.ext_iff, HState.removeFromTransit] at hr₂
        rcases hr₂ with ⟨hr, hs'1, _⟩
        refine ⟨by rw [hs'1, hlast₁], by rw [hs'1, hcorr₁], fun i' mo' hEq => ?_⟩
        rw [hr] at hEq; rcases Option.some.inj hEq with hEq'; injection hEq' with hi' _
        exact hi' ▸ (hacc₁ im.1 im.2 rfl).1

theorem injectH_hpIdeal_main_props {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK))
    (maxSkip N : ℕ) (q : AD × (ℕ × C)) (s s' : HSt CK MK AD M C) {r : Option (ReceiveResult M)}
    (hmem : (r, s') ∈ support ((injectH ae G maxSkip (hpIdeal N false) (DG G)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) q).run s)) :
    s'.1.lastSentIdx = s.1.lastSentIdx ∧ s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧
    (∀ i' mo', r = some (.accepted i' mo') → i' = q.2.1 ∧ ∃ c₀, s.1.senderCorruptedAt = some c₀ ∧ c₀ < i') := by
  rcases injectH_hpIdeal_false_step_spec ae G maxSkip N q s s' r hmem with ⟨h1, h2, _, _, hacc, _⟩
  refine ⟨h2, h1, fun i' mo' hEq => ?_⟩
  rcases hacc i' mo' hEq with ⟨hi', hcomp⟩
  cases hsc : s.1.senderCorruptedAt with
  | none => simp [HState.isCompromised, hsc] at hcomp
  | some c₀ => simp only [HState.isCompromised, hsc, decide_eq_true_eq] at hcomp; exact ⟨hi', c₀, rfl, hcomp⟩

theorem evalDist_fst_eq_zero_of_support_false {β : Type} {m : ProbComp (Bool × β)}
    (h : ∀ z ∈ support m, z.1 = false) : 𝒟[Prod.fst <$> m] {true} = 0 := by
  rw [map_eq_bind_pure_comp]
  exact evalDist_bind_eq_zero m (fun z => pure z.1) fun z hz => by simp [h z hz]

theorem multiSessEndWinProb_eq_zero_of_hpIdeal_gen {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B qR : ℕ) (AdvPub : Bool → MultiSessPubFsAdv Pt ℓ) (la : Bool)
    (hqb : ∀ la' s, (AdvPub la').IsQueryBoundP (fun t => sessQueryAt s t = true) B)
    (hqR : B ≤ qR)
    (hsupp : ∀ z ∈ support
      ((simulateQ (sessLift (lazyInit fsInit (fsImpl
          (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) maxForwardJumps (hpIdeal (authHopCutoff maxForwardJumps qR la) la))))
        (multiSessPubToAD protoSignalCodec (AdvPub la))).run (fun _ => none)), z.1 = false) :
    multiSessEndWinProb C ℓ encT idOf qR (fun la' => multiSessPubToAD protoSignalCodec (AdvPub la')) la = 0 := by
  unfold multiSessEndWinProb; dsimp only
  have hqbAd : ∀ s, (multiSessPubToAD protoSignalCodec (AdvPub la)).IsQueryBoundP (fun t => sessQueryAt s t = true) B :=
    fun s => multiSessPubToAD_isQueryBoundP_sessQueryAt protoSignalCodec (AdvPub la) s B (hqb la s)
  cases la with
  | false =>
    rw [(allSessions_hp_eq_hpIdeal_main (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) maxForwardJumps (multiSessPubToAD protoSignalCodec (AdvPub false)) (fun _ => B) hqbAd
      (fun _ => by simpa [authHopCutoff] using hqR)).1]
    exact evalDist_fst_eq_zero_of_support_false hsupp
  | true =>
    rw [(allSessions_hp_eq_hpIdeal_la (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) maxForwardJumps (multiSessPubToAD protoSignalCodec (AdvPub true)) (fun _ => B) hqbAd
      (fun _ => by simp only [authHopCutoff, ↓reduceIte]; omega)).1]
    exact evalDist_fst_eq_zero_of_support_false hsupp

theorem multiSessEndWinProb_eq_zero_of_hpIdeal {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (q qR : ℕ) (AdvPub : Bool → MultiSessPubFsAdv Pt ℓ) (la : Bool)
    (hqb : ∀ la' s, (AdvPub la').IsQueryBoundP (fun t => sessQueryAt s t = true) (2 * q))
    (hqR : 2 * q ≤ qR)
    (hsupp : ∀ z ∈ support
      ((simulateQ (sessLift (lazyInit fsInit (fsImpl
          (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) maxForwardJumps (hpIdeal (authHopCutoff maxForwardJumps qR la) la))))
        (multiSessPubToAD protoSignalCodec (AdvPub la))).run (fun _ => none)), z.1 = false) :
    multiSessEndWinProb C ℓ encT idOf qR (fun la' => multiSessPubToAD protoSignalCodec (AdvPub la')) la = 0 :=
  multiSessEndWinProb_eq_zero_of_hpIdeal_gen C ℓ encT idOf (2 * q) qR AdvPub la hqb hqR hsupp

section IdealPubRunner

abbrev IdealHSt (Pt : Type) (ℓ : ℕ) :=
  HSt (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32

abbrev PubMultiSpec (Pt : Type) (ℓ : ℕ) :=
  unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256) (Header Pt)
    (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32)

@[expose] def pubMultiTag {Pt : Type} {ℓ : ℕ} (s : ℕ) : QueryImpl
    (unifSpec + fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
    (OracleComp (unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)))
  | .inl n => query (spec := unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)) (.inl n)
  | .inr q => query (spec := unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)) (.inr ⟨s, q⟩)

@[expose] def pubMultiImpl {Pt : Type} {ℓ : ℕ} : QueryImpl (PubMultiSpec Pt ℓ)
    (StateT (ℕ → Bool) (OracleComp (unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32))))
  | .inl n => StateT.lift (query (spec := unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)) (.inl n))
  | .inr ⟨s, q⟩ => StateT.mk fun st => do
      let r ← simulateQ (pubMultiTag s)
        ((_root_.CryptoGames.FSAEAD.pubRedImpl
          (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
          (AD := Header Pt) (M := Plain ℓ)
          (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2) (.inr q)).run (st s))
      return (r.1, Function.update st s r.2)

abbrev idealSessImpl {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) :=
  sessLift (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hpIdeal N la)))

abbrev idealLazyImpl {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) :=
  lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hpIdeal N la))

abbrev runPubIdeal {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) {α : Type}
    (x : OracleComp (PubMultiSpec Pt ℓ) α) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    ProbComp ((α × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))) :=
  (simulateQ (idealSessImpl C ℓ encT idOf N la) ((simulateQ pubMultiImpl x).run rc)).run σ

theorem runPubIdeal_bind_eq {Pt α β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool)
    (x : OracleComp (PubMultiSpec Pt ℓ) α) (f : α → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    runPubIdeal C ℓ encT idOf N la (x >>= f) rc σ =
    (runPubIdeal C ℓ encT idOf N la x rc σ >>= fun v => runPubIdeal C ℓ encT idOf N la (f v.1.1) v.1.2 v.2) := by
  simp [runPubIdeal, simulateQ_bind, StateT.run_bind]

theorem runPubIdeal_bind_support_false {Pt α β : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    (x : OracleComp (PubMultiSpec Pt ℓ) α) (f : α → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false (x >>= f) rc σ)) :
    ∃ z ∈ support (runPubIdeal C ℓ encT idOf N false x rc σ),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (f z.1.1) z.1.2 z.2) := by
  simpa only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] using hw

theorem multiSessPubToAD_support_of_runPubIdeal {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (N : ℕ) (la : Bool) (AdvPub : MultiSessPubFsAdv Pt ℓ)
    (h : ∀ w ∈ support (runPubIdeal C ℓ encT idOf N la AdvPub (fun _ => false) (fun _ => none)), w.1.1 = false) :
    ∀ z ∈ support ((simulateQ (idealSessImpl C ℓ encT idOf N la)
        (multiSessPubToAD protoSignalCodec AdvPub)).run (fun _ => none)), z.1 = false := by
  intro z hz
  change z ∈ support ((simulateQ (idealSessImpl C ℓ encT idOf N la)
    ((simulateQ pubMultiImpl AdvPub).run' (fun _ => false))).run (fun _ => none)) at hz
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, map_eq_bind_pure_comp, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩; simp only [Function.comp, support_pure, Set.mem_singleton_iff] at hzw; subst hzw; exact h w hw

@[expose] def LaRouterInv {Pt : Type} {ℓ : ℕ} (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  ∀ s st, σ s = some st → st.1.senderCorruptedAt = none

@[expose] def PubLaSafe {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    {α : Type} (P : α → Prop) (x : OracleComp (PubMultiSpec Pt ℓ) α) : Prop :=
  ∀ rc σ, LaRouterInv σ → ∀ z ∈ support (runPubIdeal C ℓ encT idOf N true x rc σ), P z.1.1 ∧ LaRouterInv z.2

theorem PubLaSafe.pure {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {α : Type} {P : α → Prop} {a : α} (ha : P a) : PubLaSafe C ℓ encT idOf N P (pure a) := by
  intro rc σ hσ z hz
  simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz; exact ⟨ha, hσ⟩

theorem PubLaSafe.mono {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {α : Type} {P Q : α → Prop} {x : OracleComp (PubMultiSpec Pt ℓ) α}
    (hx : PubLaSafe C ℓ encT idOf N P x) (hPQ : ∀ a, P a → Q a) : PubLaSafe C ℓ encT idOf N Q x :=
  fun rc σ hσ z hz => ⟨hPQ z.1.1 (hx rc σ hσ z hz).1, (hx rc σ hσ z hz).2⟩

theorem PubLaSafe.bind {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {α β : Type} {P : α → Prop} {Q : β → Prop}
    {x : OracleComp (PubMultiSpec Pt ℓ) α} {f : α → OracleComp (PubMultiSpec Pt ℓ) β}
    (hx : PubLaSafe C ℓ encT idOf N P x) (hf : ∀ a, P a → PubLaSafe C ℓ encT idOf N Q (f a)) :
    PubLaSafe C ℓ encT idOf N Q (x >>= f) := by
  intro rc σ hσ z hz
  simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩; rcases hx rc σ hσ w hw with ⟨hwa, hwσ⟩; exact hf w.1.1 hwa w.1.2 w.2 hwσ z hzw

theorem idealLazyImpl_support_cases {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool)
    (q : (fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32).Domain)
    (o : Option (IdealHSt Pt ℓ))
    {w : (fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32).Range q × Option (IdealHSt Pt ℓ)}
    (hw : w ∈ support ((idealLazyImpl C ℓ encT idOf N la q).run o)) :
    ∃ st₀ st', w.2 = some st' ∧
      ((o = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ o = some st₀) ∧
      (w.1, st') ∈ support ((fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) maxForwardJumps (hpIdeal N la) q).run st₀) := by
  cases o with
  | none =>
    simp only [idealLazyImpl, lazyInit_run_none', fsInit, bind_assoc, pure_bind,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hw
    rcases hw with ⟨b, _, u, hu, rfl⟩; exact ⟨hInit b .unknown, u.2, rfl, Or.inl ⟨rfl, b, rfl⟩, hu⟩
  | some st₀ =>
    rw [idealLazyImpl, lazyInit_run_some', map_eq_bind_pure_comp, MonadAttach.mem_support_bind] at hw
    rcases hw with ⟨u, hu, hwu⟩; rw [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hwu; subst hwu
    exact ⟨st₀, u.2, rfl, Or.inr rfl, hu⟩

theorem lazyInit_hpIdeal_true_step {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N s₀ : ℕ)
    (q : (fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart)
      (Plain ℓ) LibsignalCiphertextWithSalt32).Domain)
    (σ : ℕ → Option (IdealHSt Pt ℓ)) (hσ : LaRouterInv σ)
    {w : (fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart)
      (Plain ℓ) LibsignalCiphertextWithSalt32).Range q × Option (IdealHSt Pt ℓ)}
    (hw : w ∈ support ((idealLazyImpl C ℓ encT idOf N true q).run (σ s₀))) :
    LaRouterInv (Function.update σ s₀ w.2) := by
  rcases idealLazyImpl_support_cases C ℓ encT idOf N true q (σ s₀) hw with ⟨st₀, st', hw2, hst₀, hu⟩
  intro s st hst; by_cases hss : s = s₀
  · subst hss; rw [Function.update_self, hw2] at hst; injection hst with heq; subst heq
    have hcorr₀ : st₀.1.senderCorruptedAt = none :=
      hst₀.elim (fun ⟨_, _, h⟩ => by subst h; rfl) (hσ s st₀)
    exact fsImpl_hpIdeal_true_step _ _ _ maxForwardJumps N q st₀ st' hcorr₀ hu
  · rw [Function.update_of_ne hss] at hst; exact hσ s st hst

theorem lift_inr_query_eq {ι₁ ι₂ : Type} {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂} (q₀ : s₂.Domain) :
    (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₂.Range q₀)) =
      liftM (OracleSpec.query (spec := s₁ + s₂) (Sum.inr q₀)) := rfl

theorem lift_inl_query_eq {ι₁ ι₂ : Type} {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂} (q₀ : s₁.Domain) :
    (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₁.Range q₀)) =
      query (spec := s₁ + s₂) (Sum.inl q₀) := by rw [query_eq_liftM]; rfl

theorem liftFSMulti_run_query_eq {Pt Sig K I : Type} {ℓ : ℕ} (sIdx : ℕ)
    (q₀ : (fsSpec (BitVec 256) (BitVec 256) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32).Domain)
    (h : FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32)) :
    ((liftFSMulti (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
      (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32)
      sIdx (liftM (OracleSpec.query q₀))).run h) =
    (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)) := by
  rw [lift_inr_query_eq]; simp [liftFSMulti, StateT.run_lift]

theorem liftFSMultiDFBucket_run_query_eq {Pt Sig K I : Type} {ℓ : ℕ} (sIdx : ℕ)
    (q₀ : (fsSpec (BitVec 256) (BitVec 256) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32).Domain)
    (h : FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32)) :
    ((liftFSMultiDFBucket (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
      (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32)
      sIdx (liftM (OracleSpec.query q₀))).run h) =
    (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)) := by
  rw [lift_inr_query_eq]; simp [liftFSMultiDFBucket, StateT.run_lift]

theorem run_idealSessImpl_pubMultiTag_inr {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) (s₀ : ℕ)
    (q : (fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32).Domain)
    (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    (simulateQ (idealSessImpl C ℓ encT idOf N la) (pubMultiTag s₀ (.inr q))).run σ =
    ((fun r => (r.1, Function.update σ s₀ r.2)) <$> (idealLazyImpl C ℓ encT idOf N la q).run (σ s₀)) := by
  dsimp only [pubMultiTag, idealSessImpl, idealLazyImpl]
  erw [query_eq_liftM, OracleSpec.query_def, simulateQ_query]
  change ((sessLift (idealLazyImpl C ℓ encT idOf N la) (Sum.inr ⟨s₀, q⟩)).run σ >>= pure ∘ fun a => (a.1, a.2)) = _
  simp [idealLazyImpl, sessLift_inr, sessLiftCore, map_eq_bind_pure_comp]

theorem runPubIdeal_query_inr_eq {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) (sIdx : ℕ)
    (q₀ : (fsSpec (BitVec 256) (BitVec 256) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32).Domain)
    {HS : Type} (hs : HS) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    runPubIdeal C ℓ encT idOf N la (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, hs)) rc σ =
    (((simulateQ (idealSessImpl C ℓ encT idOf N la) (simulateQ (pubMultiTag sIdx)
        ((_root_.CryptoGames.FSAEAD.pubRedImpl
          (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
          (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
          (.inr q₀)).run (rc sIdx)))).run σ) >>= fun v =>
      pure (((v.1.1, hs), Function.update rc sIdx v.1.2), v.2)) := by
  unfold runPubIdeal; rw [query_eq_liftM, simulateQ_query_bind]
  dsimp only [pubMultiImpl, OracleQuery.input_query, OracleQuery.cont_query]
  simp [StateT.run_mk, map_eq_bind_pure_comp]

theorem pubTag_tr_eq {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) (s₀ : ℕ)
    (hdr : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ) (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    ((simulateQ (idealSessImpl C ℓ encT idOf N la) (simulateQ (pubMultiTag s₀)
      ((_root_.CryptoGames.FSAEAD.pubRedImpl
        (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
        (.inr (.inl (.inl (.inl (.inl (.inl (hdr, pm)))))))).run b))).run σ) =
    (((idealLazyImpl C ℓ encT idOf N la (.inl (.inl (.inl (.inl (.inl ((hdr, pm.1), pm.2))))))).run (σ s₀)) >>= fun w =>
      pure ((w.1, b), Function.update σ s₀ w.2)) := by
  simp [_root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.transmitQuery, StateT.run_lift, map_eq_bind_pure_comp]
  erw [run_idealSessImpl_pubMultiTag_inr]; simp [map_eq_bind_pure_comp]

theorem pubTag_ch_eq {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) (s₀ : ℕ)
    (hdr : Header Pt) (pm₀ pm₁ : LibsignalMsgPublicPart × Plain ℓ) (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    ((simulateQ (idealSessImpl C ℓ encT idOf N la) (simulateQ (pubMultiTag s₀)
      ((_root_.CryptoGames.FSAEAD.pubRedImpl
        (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
        (.inr (.inl (.inl (.inl (.inl (.inr (hdr, pm₀, pm₁)))))))).run b))).run σ) =
    (((idealLazyImpl C ℓ encT idOf N la (.inl (.inl (.inl (.inl (.inr ((hdr, pm₀.1), pm₀.2, pm₁.2))))))).run (σ s₀)) >>= fun w =>
      pure ((w.1, b), Function.update σ s₀ w.2)) := by
  simp [_root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.challengeQuery, StateT.run_lift, map_eq_bind_pure_comp]
  erw [run_idealSessImpl_pubMultiTag_inr]; simp [map_eq_bind_pure_comp]

theorem pubTag_cs_eq {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) (s₀ : ℕ)
    (u : Unit) (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    ((simulateQ (idealSessImpl C ℓ encT idOf N la) (simulateQ (pubMultiTag s₀)
      ((_root_.CryptoGames.FSAEAD.pubRedImpl
        (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
        (.inr (.inl (.inl (.inl (.inr u)))))).run b))).run σ) =
    (((idealLazyImpl C ℓ encT idOf N la (.inl (.inl (.inl (.inr ()))))).run (σ s₀)) >>= fun w =>
      pure ((w.1, b), Function.update σ s₀ w.2)) := by
  simp [_root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.corruptSenderQuery, StateT.run_lift, map_eq_bind_pure_comp]
  erw [run_idealSessImpl_pubMultiTag_inr]; simp [map_eq_bind_pure_comp]

theorem pubTag_cr_eq {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) (s₀ : ℕ)
    (u : Unit) (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    ((simulateQ (idealSessImpl C ℓ encT idOf N la) (simulateQ (pubMultiTag s₀)
      ((_root_.CryptoGames.FSAEAD.pubRedImpl
        (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
        (.inr (.inl (.inl (.inr u))))).run b))).run σ) =
    (((idealLazyImpl C ℓ encT idOf N la (.inl (.inl (.inr ())))).run (σ s₀)) >>= fun w =>
      pure ((w.1, if w.1.isSome then true else b), Function.update σ s₀ w.2)) := by
  simp [_root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.corruptReceiverQuery,
    StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp]
  erw [run_idealSessImpl_pubMultiTag_inr]; simp [map_eq_bind_pure_comp]
  refine bind_congr fun ⟨w₁, w₂⟩ => ?_; change Option _ at w₁; cases w₁ <;> simp [StateT.run_set]

theorem pubTag_dl_eq {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) (s₀ : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32) (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    ((simulateQ (idealSessImpl C ℓ encT idOf N la) (simulateQ (pubMultiTag s₀)
      ((_root_.CryptoGames.FSAEAD.pubRedImpl
        (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
        (.inr (.inl (.inr (hdr, e))))).run b))).run σ) =
    match lPubOf protoSignalCodec e.2 with
    | none => pure ((none, b), σ)
    | some p => (((idealLazyImpl C ℓ encT idOf N la (.inl (.inr ((hdr, p), e)))).run (σ s₀)) >>= fun w =>
        pure ((w.1.map (withPub p), b), Function.update σ s₀ w.2)) := by
  cases hpub : lPubOf protoSignalCodec e.2
  · simp [_root_.CryptoGames.FSAEAD.pubRedImpl, hpub]
  · simp [_root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.deliverQuery, hpub, StateT.run_lift, map_eq_bind_pure_comp]
    erw [run_idealSessImpl_pubMultiTag_inr]; simp [map_eq_bind_pure_comp]

theorem pubTag_ij_eq {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) (s₀ : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32) (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    ((simulateQ (idealSessImpl C ℓ encT idOf N la) (simulateQ (pubMultiTag s₀)
      ((_root_.CryptoGames.FSAEAD.pubRedImpl
        (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
        (.inr (.inr (hdr, e)))).run b))).run σ) =
    match lPubOf protoSignalCodec e.2 with
    | none => pure (((if b then none else some .rejected), b), σ)
    | some p => (((idealLazyImpl C ℓ encT idOf N la (.inr ((hdr, p), e))).run (σ s₀)) >>= fun w =>
        pure ((w.1.map (withPub p), b), Function.update σ s₀ w.2)) := by
  cases hpub : lPubOf protoSignalCodec e.2
  · simp [_root_.CryptoGames.FSAEAD.pubRedImpl, hpub, StateT.run_map, StateT.run_get]
  · simp [_root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.injectQuery, hpub, StateT.run_lift, map_eq_bind_pure_comp]
    erw [run_idealSessImpl_pubMultiTag_inr]; simp [map_eq_bind_pure_comp]

theorem pubStep_la_preserves {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N s₀ : ℕ)
    (q : (fsSpec (BitVec 256) (BitVec 256) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32).Domain)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (hσ : LaRouterInv σ)
    {v : ((fsSpec (BitVec 256) (BitVec 256) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32).Range q × Bool) ×
      (ℕ → Option (IdealHSt Pt ℓ))}
    (hv : v ∈ support ((simulateQ (idealSessImpl C ℓ encT idOf N true) (simulateQ (pubMultiTag s₀)
      ((_root_.CryptoGames.FSAEAD.pubRedImpl
        (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (M := Plain ℓ) (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
        (.inr q)).run b))).run σ)) :
    LaRouterInv v.2 := by
  have hstep : ∀ {q'} {f : _ → _}
      (h : v ∈ support (((idealLazyImpl C ℓ encT idOf N true q').run (σ s₀)) >>= fun w => pure (f w, Function.update σ s₀ w.2))),
      LaRouterInv v.2 := fun {q'} {_} h => by
    rw [MonadAttach.mem_support_bind] at h; rcases h with ⟨w, hw, hvw⟩
    rw [support_pure, Set.mem_singleton_iff] at hvw; subst hvw
    exact lazyInit_hpIdeal_true_step C ℓ encT idOf N s₀ q' σ hσ hw
  rcases q with ((((⟨hdr, pm⟩ | ⟨hdr, pm₀, pm₁⟩) | u) | u) | ⟨hdr, e⟩) | ⟨hdr, e⟩
  · rw [pubTag_tr_eq] at hv; exact hstep hv
  · rw [pubTag_ch_eq] at hv; exact hstep hv
  · rw [pubTag_cs_eq] at hv; exact hstep hv
  · rw [pubTag_cr_eq] at hv; exact hstep hv
  · rw [pubTag_dl_eq] at hv
    cases hpub : lPubOf protoSignalCodec e.2 with
    | none => rw [hpub, support_pure, Set.mem_singleton_iff] at hv; subst hv; exact hσ
    | some p => rw [hpub] at hv; exact hstep hv
  · rw [pubTag_ij_eq] at hv
    cases hpub : lPubOf protoSignalCodec e.2 with
    | none => rw [hpub, support_pure, Set.mem_singleton_iff] at hv; subst hv; exact hσ
    | some p => rw [hpub] at hv; exact hstep hv

theorem PubLaSafe.any {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    {α : Type} (x : OracleComp (PubMultiSpec Pt ℓ) α) : PubLaSafe C ℓ encT idOf N (fun _ => True) x := by
  induction x using OracleComp.inductionOn with
  | pure a => exact PubLaSafe.pure trivial
  | query_bind t r ih =>
    intro rc σ hσ z hz; rcases t with n | ⟨s₀, q⟩
    · simp only [runPubIdeal, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, pubMultiImpl, StateT.run_bind, stateT_lift_run, simulateQ_HasQuery_query, idealSessImpl,
        sessLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self,
        bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨u, _, hzu⟩; exact ih u rc σ hσ z hzu
    · simp only [runPubIdeal, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, pubMultiImpl, StateT.run_bind, StateT.run_mk, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨v, hv, hzv⟩
      exact ih v.1.1 (Function.update rc s₀ v.1.2) v.2 (pubStep_la_preserves C ℓ encT idOf N s₀ q (rc s₀) σ hσ hv) z hzv

theorem pubQuery_inject_not_accepted_la {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32) {HS : Type} (hs : HS) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2 = hs ∧ ∀ i mo', p.1 ≠ some (.accepted i mo'))
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inr (hdr, e)⟩) >>= fun a => pure (a, hs)) := by
  intro rc σ hσ z hz
  erw [runPubIdeal_query_inr_eq, pubTag_ij_eq] at hz
  cases hpub : lPubOf protoSignalCodec e.2 with
  | none =>
    erw [hpub, pure_bind, support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨⟨rfl, fun _ _ hacc => by cases rc sIdx <;> simp at hacc⟩, hσ⟩
  | some p =>
    erw [hpub, bind_assoc, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨w, hw, hzw⟩; erw [pure_bind, support_pure, Set.mem_singleton_iff] at hzw; subst hzw
    have hσ' := lazyInit_hpIdeal_true_step C ℓ encT idOf N sIdx (.inr ((hdr, p), e)) σ hσ hw
    rcases idealLazyImpl_support_cases C ℓ encT idOf N true (.inr ((hdr, p), e)) (σ sIdx) hw with ⟨st₀, st', _, hst₀, hu⟩
    have hcorr₀ : st₀.1.senderCorruptedAt = none := hst₀.elim (fun ⟨_, _, h⟩ => by subst h; rfl) (hσ sIdx st₀)
    have hnotacc := (injectH_hpIdeal_uncorr_not_accepted _ _ maxForwardJumps N true ((hdr, p), e) st₀ st' hcorr₀ hu).2
    refine ⟨⟨rfl, fun i mo' hacc => ?_⟩, hσ'⟩
    cases hw1 : w.1 with
    | none => simp [hw1] at hacc
    | some rr => cases rr with | rejected => simp [hw1, withPub] at hacc | accepted idx mo0 => exact hnotacc idx mo0 hw1

/-! ## Shared `CoinOnly`, `la = false` Router Queries, & `liftFSMulti*` Support Bridges -/

@[expose] def CoinOnly {Pt α : Type} [DecidableEq Pt] (P : α → Prop)
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (x : OracleComp (PubMultiSpec Pt ℓ) α) : Prop :=
  ∀ rc σ, ∀ z ∈ support (runPubIdeal C ℓ encT idOf N false x rc σ), P z.1.1 ∧ z.1.2 = rc ∧ z.2 = σ

theorem CoinOnly.pure {Pt α : Type} [DecidableEq Pt] {P : α → Prop} {a : α} (ha : P a)
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ} :
    CoinOnly P C ℓ encT idOf N (Pure.pure a) := by
  intro rc σ z hz
  simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz; exact ⟨ha, rfl, rfl⟩

theorem CoinOnly.bind {Pt α β : Type} [DecidableEq Pt] {P : α → Prop} {Q : β → Prop}
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {x : OracleComp (PubMultiSpec Pt ℓ) α} {f : α → OracleComp (PubMultiSpec Pt ℓ) β}
    (hx : CoinOnly P C ℓ encT idOf N x) (hf : ∀ a, P a → CoinOnly Q C ℓ encT idOf N (f a)) :
    CoinOnly Q C ℓ encT idOf N (x >>= f) := by
  intro rc σ z hz
  simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩; rcases hx rc σ w hw with ⟨hp, hrc, hσ⟩
  rcases hf w.1.1 hp w.1.2 w.2 z hzw with ⟨hq, hrc', hσ'⟩
  exact ⟨hq, hrc'.trans hrc, hσ'.trans hσ⟩

theorem CoinOnly.sampleT {Pt T₀ : Type} [DecidableEq Pt] [SampleableType T₀]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) :
    CoinOnly (fun _ : T₀ => True) C ℓ encT idOf N (_root_.CryptoGames.SM.Construction.sampleT T₀) := by
  unfold _root_.CryptoGames.SM.Construction.sampleT; rw [← liftComp_eq_liftM]
  induction ($ᵗ T₀ : ProbComp T₀) using OracleComp.inductionOn with
  | pure a =>
    intro rc σ z hz
    simp only [liftComp_pure, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with rfl; exact ⟨trivial, rfl, rfl⟩
  | query_bind t0 r ih =>
    intro rc σ z hz; rw [liftComp_bind, liftComp_liftM_query, lift_inl_query_eq] at hz
    simp only [runPubIdeal, simulateQ_bind, pubMultiImpl, StateT.run_bind, stateT_lift_run,
      simulateQ_HasQuery_query, idealSessImpl, sessLift_inl, QueryImpl.liftTarget_apply,
      QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨u, _, hzu⟩; exact ih u rc σ z hzu

@[expose] def sessLastIdx {Pt : Type} {ℓ : ℕ} (σ : ℕ → Option (IdealHSt Pt ℓ)) (sIdx : ℕ) : ℕ :=
  match σ sIdx with | none => 0 | some st => st.1.lastSentIdx

@[expose] def sessCorrAt {Pt : Type} {ℓ : ℕ} (σ : ℕ → Option (IdealHSt Pt ℓ)) (sIdx : ℕ) : Option ℕ :=
  match σ sIdx with | none => none | some st => st.1.senderCorruptedAt

theorem pubQuery_transmit_main {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ) {HS : Type} (hs : HS)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {z : (((Option (ℕ × LibsignalCiphertextWithSalt32)) × HS) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hz : z ∈ support (runPubIdeal C ℓ encT idOf N false
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl (hdr, pm)))))⟩) >>= fun a => pure (a, hs)) rc σ)) :
    z.1.1.2 = hs ∧ ∃ st', z.2 = Function.update σ sIdx (some st') ∧
      st'.1.senderCorruptedAt = sessCorrAt σ sIdx ∧
      ((z.1.1.1 = none ∧ st'.1.lastSentIdx = sessLastIdx σ sIdx) ∨
        (∃ e, z.1.1.1 = some e ∧ e.1 = sessLastIdx σ sIdx + 1 ∧ st'.1.lastSentIdx = sessLastIdx σ sIdx + 1)) := by
  rw [runPubIdeal_query_inr_eq, pubTag_tr_eq] at hz; simp only [bind_assoc, pure_bind] at hz
  change z ∈ support _ at hz; rw [mem_support_bind_iff] at hz
  rcases hz with ⟨w, hw, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
  rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hw with ⟨st₀, st', hw2, hst₀, hu⟩
  rcases transmitHWith_hpIdeal_main_props _ _ _ N ((hdr, pm.1), pm.2) st₀ st' hu with ⟨hcorr, hres⟩
  have ⟨hl0, hc0⟩ : st₀.1.lastSentIdx = sessLastIdx σ sIdx ∧ st₀.1.senderCorruptedAt = sessCorrAt σ sIdx := by
    rcases hst₀ with ⟨hnone, _, rfl⟩ | hsome <;> simp [sessLastIdx, sessCorrAt, hInit, *]
  exact ⟨rfl, st', by rw [hw2], hcorr.trans hc0, by simpa only [hl0] using hres⟩

theorem pubQuery_corruptSender_main {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    {HS : Type} (hs : HS) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {z : (((Option (RatchetSenderState (BitVec 256))) × HS) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hz : z ∈ support (runPubIdeal C ℓ encT idOf N false
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inl (.inl (.inr ())))⟩) >>= fun a => pure (a, hs)) rc σ)) :
    z.1.1.2 = hs ∧ ∃ st', z.2 = Function.update σ sIdx (some st') ∧
      st'.1.lastSentIdx = sessLastIdx σ sIdx ∧
      ((z.1.1.1 = none ∧ st'.1.senderCorruptedAt = sessCorrAt σ sIdx) ∨
        (∃ ss, z.1.1.1 = some ss ∧ st'.1.senderCorruptedAt = some ((sessCorrAt σ sIdx).getD (sessLastIdx σ sIdx)))) := by
  rw [runPubIdeal_query_inr_eq, pubTag_cs_eq] at hz; simp only [bind_assoc, pure_bind] at hz
  change z ∈ support _ at hz; rw [mem_support_bind_iff] at hz
  rcases hz with ⟨w, hw, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
  rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hw with ⟨st₀, st', hw2, hst₀, hu⟩
  rcases corruptSenderH_hpIdeal_main_props _ N () st₀ st' hu with ⟨hlast, hres⟩
  have ⟨hl0, hc0⟩ : st₀.1.lastSentIdx = sessLastIdx σ sIdx ∧ st₀.1.senderCorruptedAt = sessCorrAt σ sIdx := by
    rcases hst₀ with ⟨hnone, _, rfl⟩ | hsome <;> simp [sessLastIdx, sessCorrAt, hInit, *]
  exact ⟨rfl, st', by rw [hw2], hlast.trans hl0, by simpa only [hl0, hc0] using hres⟩

theorem pubQuery_deliver_main {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32) {HS : Type} (hs : HS)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {z : (((Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ))) × HS) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hz : z ∈ support (runPubIdeal C ℓ encT idOf N false
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inr (hdr, e))⟩) >>= fun a => pure (a, hs)) rc σ)) :
    z.1.1.2 = hs ∧
    ((z.1.1.1 = none ∧ z.2 = σ) ∨
      (∃ st', z.2 = Function.update σ sIdx (some st') ∧ st'.1.lastSentIdx = sessLastIdx σ sIdx ∧
        st'.1.senderCorruptedAt = sessCorrAt σ sIdx ∧ (∀ i' mo', z.1.1.1 = some (.accepted i' mo') → i' = e.1))) := by
  rw [runPubIdeal_query_inr_eq, pubTag_dl_eq] at hz
  cases hpub : lPubOf protoSignalCodec e.2 with
  | none =>
    simp only [hpub, pure_bind] at hz; change z ∈ support _ at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | some p =>
    simp only [hpub, bind_assoc, pure_bind] at hz; change z ∈ support _ at hz; rw [mem_support_bind_iff] at hz
    rcases hz with ⟨w, hw, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hw with ⟨st₀, st', hw2, hst₀, hu⟩
    rcases deliverH_hpIdeal_main_props _ _ maxForwardJumps N ((hdr, p), e) st₀ st' hu with ⟨hlast, hcorr, hacc⟩
    have ⟨hl0, hc0⟩ : st₀.1.lastSentIdx = sessLastIdx σ sIdx ∧ st₀.1.senderCorruptedAt = sessCorrAt σ sIdx := by
      rcases hst₀ with ⟨hnone, _, rfl⟩ | hsome <;> simp [sessLastIdx, sessCorrAt, hInit, *]
    refine ⟨rfl, Or.inr ⟨st', by rw [hw2], hlast.trans hl0, hcorr.trans hc0, fun i' mo' hEq => ?_⟩⟩
    cases hw1 : w.1 with
    | none => simp [hw1] at hEq
    | some rr =>
      cases rr with
      | rejected => simp [hw1, withPub] at hEq
      | accepted idx mo0 =>
        simp only [hw1, Option.map_some, withPub, Option.some.injEq, ReceiveResult.accepted.injEq] at hEq
        exact hEq.1 ▸ hacc idx mo0 hw1

theorem pubQuery_inject_main {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32) {HS : Type} (hs : HS)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {z : (((Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ))) × HS) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hz : z ∈ support (runPubIdeal C ℓ encT idOf N false
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inr (hdr, e)⟩) >>= fun a => pure (a, hs)) rc σ)) :
    z.1.1.2 = hs ∧
    (((∀ i' mo', z.1.1.1 ≠ some (.accepted i' mo')) ∧ z.2 = σ) ∨
      (∃ st', z.2 = Function.update σ sIdx (some st') ∧ st'.1.lastSentIdx = sessLastIdx σ sIdx ∧
        st'.1.senderCorruptedAt = sessCorrAt σ sIdx ∧
        (∀ i' mo', z.1.1.1 = some (.accepted i' mo') → i' = e.1 ∧ ∃ c₀, sessCorrAt σ sIdx = some c₀ ∧ c₀ < i'))) := by
  rw [runPubIdeal_query_inr_eq, pubTag_ij_eq] at hz
  cases hpub : lPubOf protoSignalCodec e.2 with
  | none =>
    simp only [hpub, pure_bind] at hz; change z ∈ support _ at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨rfl, Or.inl ⟨fun _ _ ha => by cases rc sIdx <;> simp at ha, rfl⟩⟩
  | some p =>
    simp only [hpub, bind_assoc, pure_bind] at hz; change z ∈ support _ at hz; rw [mem_support_bind_iff] at hz
    rcases hz with ⟨w, hw, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hw with ⟨st₀, st', hw2, hst₀, hu⟩
    rcases injectH_hpIdeal_main_props _ _ maxForwardJumps N ((hdr, p), e) st₀ st' hu with ⟨hlast, hcorr, hacc⟩
    have ⟨hl0, hc0⟩ : st₀.1.lastSentIdx = sessLastIdx σ sIdx ∧ st₀.1.senderCorruptedAt = sessCorrAt σ sIdx := by
      rcases hst₀ with ⟨hnone, _, rfl⟩ | hsome <;> simp [sessLastIdx, sessCorrAt, hInit, *]
    refine ⟨rfl, Or.inr ⟨st', by rw [hw2], hlast.trans hl0, hcorr.trans hc0, fun i' mo' hEq => ?_⟩⟩
    cases hw1 : w.1 with
    | none => simp [hw1] at hEq
    | some rr =>
      cases rr with
      | rejected => simp [hw1, withPub] at hEq
      | accepted idx mo0 =>
        simp only [hw1, Option.map_some, withPub, Option.some.injEq, ReceiveResult.accepted.injEq] at hEq
        rcases hacc idx mo0 hw1 with ⟨hidx, c₀, hc₀, hlt⟩
        exact ⟨hEq.1 ▸ hidx, c₀, hc0 ▸ hc₀, hEq.1 ▸ hlt⟩

private theorem runPubIdeal_query_bind_tr {Pt HS β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ) (hs : HS)
    (k : Option (ℕ × LibsignalCiphertextWithSalt32) × HS → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl (hdr, pm)))))⟩) >>= fun a => pure (a, hs)) >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inl (.inl ((hdr, pm.1), pm.2))))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) := by
  rcases runPubIdeal_bind_support_false _ k rc σ hw with ⟨z, hz, hwz⟩
  erw [runPubIdeal_query_inr_eq, pubTag_tr_eq] at hz
  simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  rcases hz with ⟨u, hu, rfl⟩
  exact ⟨u, hu, by simpa only [Function.update_idem, Function.update_eq_self] using hwz⟩

private theorem runPubIdeal_query_bind_cs {Pt HS β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ) (hs : HS)
    (k : Option (RatchetSenderState (BitVec 256)) × HS → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inl (.inl (.inr ())))⟩) >>= fun a => pure (a, hs)) >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inr ()))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) := by
  rcases runPubIdeal_bind_support_false _ k rc σ hw with ⟨z, hz, hwz⟩
  erw [runPubIdeal_query_inr_eq, pubTag_cs_eq] at hz
  simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  rcases hz with ⟨u, hu, rfl⟩
  exact ⟨u, hu, by simpa only [Function.update_idem, Function.update_eq_self] using hwz⟩

private theorem runPubIdeal_query_bind_dl {Pt HS β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32) (hs : HS)
    (k : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)) × HS → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inr (hdr, e))⟩) >>= fun a => pure (a, hs)) >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧ w ∈ support (runPubIdeal C ℓ encT idOf N false (k (none, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inr ((hdr, p), e)))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) := by
  rcases runPubIdeal_bind_support_false _ k rc σ hw with ⟨z, hz, hwz⟩
  erw [runPubIdeal_query_inr_eq, pubTag_dl_eq] at hz
  cases hp : lPubOf protoSignalCodec e.2 with
  | none => erw [hp] at hz; simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl ⟨rfl, by simpa only [Function.update_eq_self] using hwz⟩
  | some p =>
    erw [hp] at hz; simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨u, hu, rfl⟩; exact Or.inr ⟨p, rfl, u, hu, by simpa only [Function.update_idem, Function.update_eq_self] using hwz⟩

private theorem runPubIdeal_query_bind_ij {Pt HS β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32) (hs : HS)
    (k : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)) × HS → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inr (hdr, e)⟩) >>= fun a => pure (a, hs)) >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (if rc sIdx then none else some .rejected, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inr ((hdr, p), e))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) := by
  rcases runPubIdeal_bind_support_false _ k rc σ hw with ⟨z, hz, hwz⟩
  erw [runPubIdeal_query_inr_eq, pubTag_ij_eq] at hz
  cases hp : lPubOf protoSignalCodec e.2 with
  | none => erw [hp] at hz; simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl ⟨rfl, by simpa only [Function.update_eq_self] using hwz⟩
  | some p =>
    erw [hp] at hz; simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨u, hu, rfl⟩; exact Or.inr ⟨p, rfl, u, hu, by simpa only [Function.update_idem, Function.update_eq_self] using hwz⟩

theorem runPubIdeal_liftFSMulti_transmit_support {Pt Sig K I β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (hs : FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32))
    (k : Option (ℕ × LibsignalCiphertextWithSalt32) × FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32) → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.transmitQuery hdr pm)).run hs >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inl (.inl ((hdr, pm.1), pm.2))))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_tr C ℓ encT idOf N sIdx hdr pm hs k rc σ (by erw [← liftFSMulti_run_query_eq]; exact hw)

theorem runPubIdeal_liftFSMulti_corruptSender_support {Pt Sig K I β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hs : FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32))
    (k : Option (RatchetSenderState (BitVec 256)) × FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32) → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx _root_.CryptoGames.FSAEAD.corruptSenderQuery).run hs >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inr ()))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_cs C ℓ encT idOf N sIdx hs k rc σ (by erw [← liftFSMulti_run_query_eq]; exact hw)

theorem runPubIdeal_liftFSMulti_deliver_support {Pt Sig K I β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (hs : FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32))
    (k : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)) × FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32) → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.deliverQuery hdr e)).run hs >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧ w ∈ support (runPubIdeal C ℓ encT idOf N false (k (none, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inr ((hdr, p), e)))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_dl C ℓ encT idOf N sIdx hdr e hs k rc σ (by erw [← liftFSMulti_run_query_eq]; exact hw)

theorem runPubIdeal_liftFSMulti_inject_support {Pt Sig K I β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (hs : FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32))
    (k : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)) × FSMultiState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32) → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.injectQuery hdr e)).run hs >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (if rc sIdx then none else some .rejected, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inr ((hdr, p), e))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_ij C ℓ encT idOf N sIdx hdr e hs k rc σ (by erw [← liftFSMulti_run_query_eq]; exact hw)

theorem runPubIdeal_liftFSMultiDFBucket_transmit_support {Pt Sig K I β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (hs : FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32))
    (k : Option (ℕ × LibsignalCiphertextWithSalt32) × FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32) → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx (_root_.CryptoGames.FSAEAD.transmitQuery hdr pm)).run hs >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inl (.inl ((hdr, pm.1), pm.2))))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_tr C ℓ encT idOf N sIdx hdr pm hs k rc σ (by erw [← liftFSMultiDFBucket_run_query_eq]; exact hw)

theorem runPubIdeal_liftFSMultiDFBucket_corruptSender_support {Pt Sig K I β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hs : FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32))
    (k : Option (RatchetSenderState (BitVec 256)) × FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32) → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx _root_.CryptoGames.FSAEAD.corruptSenderQuery).run hs >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inr ()))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_cs C ℓ encT idOf N sIdx hs k rc σ (by erw [← liftFSMultiDFBucket_run_query_eq]; exact hw)

theorem runPubIdeal_liftFSMultiDFBucket_deliver_support {Pt Sig K I β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (hs : FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32))
    (k : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)) × FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32) → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx (_root_.CryptoGames.FSAEAD.deliverQuery hdr e)).run hs >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧ w ∈ support (runPubIdeal C ℓ encT idOf N false (k (none, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inr ((hdr, p), e)))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_dl C ℓ encT idOf N sIdx hdr e hs k rc σ (by erw [← liftFSMultiDFBucket_run_query_eq]; exact hw)

theorem runPubIdeal_liftFSMultiDFBucket_inject_support {Pt Sig K I β : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (hs : FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32))
    (k : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ)) × FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32) → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx (_root_.CryptoGames.FSAEAD.injectQuery hdr e)).run hs >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (if rc sIdx then none else some .rejected, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inr ((hdr, p), e))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_ij C ℓ encT idOf N sIdx hdr e hs k rc σ (by erw [← liftFSMultiDFBucket_run_query_eq]; exact hw)

/-! ## Shared `hooksFSMulti` Lookahead (`la = true`) Safety -/

section SharedHooksLaSafe

attribute [local irreducible] PubLaSafe

abbrev ShiftedFS (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  lFS C protoSignalCodec ℓ encT idOf maxForwardJumps

abbrev ShiftedHState (Pt RSt I : Type) := FSMultiState Pt RSt (BitVec 256) I (ℕ × LibsignalCiphertextWithSalt32)

abbrev ShiftedEState (Γ Pt RSt I : Type) (ℓ : ℕ) :=
  EState (VP Γ Pt RSt (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))
    (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) (ShiftedHState Pt RSt I)

theorem stateT_lift_la_safe {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    {HS β : Type} (m : OracleComp (PubMultiSpec Pt ℓ) β) (hs : HS) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2 = hs) ((StateT.lift m).run hs) := by
  rw [stateT_lift_run]; exact (PubLaSafe.any C ℓ encT idOf N m).bind fun _ _ => PubLaSafe.pure rfl

theorem liftH_run_eq {ι : Type} {tspec : OracleSpec.{0, 0} ι} {Vγ T VR VSg VRg M E HS α : Type}
    (x : _root_.CryptoGames.SM.Engine.HM tspec HS α) (es : EState (VP Vγ T VR VSg VRg) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

theorem liftH_la_safe {Γ Pt RSt I α : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (x : _root_.CryptoGames.SM.Engine.HM
      (_root_.CryptoGames.SM.Construction.FSMultiSpec (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256)) Pt (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (ShiftedHState Pt RSt I) α)
    (es : ShiftedEState Γ Pt RSt I ℓ)
    (hx : PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) (x.run es.h)) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((liftH x).run es) :=
  hx.bind fun _ hh' => PubLaSafe.pure hh'

theorem lookupMultiF_la_safe {Pt RSt I : Type} [DecidableEq Pt] [DecidableEq I]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (Ik : I) (h : ShiftedHState Pt RSt I) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((lookupMultiF (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32) Ik).run h) := by
  unfold lookupMultiF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.table.lookup Ik with
  | some _ => exact PubLaSafe.pure hlf
  | none =>
    simp only [StateT.run_bind]
    refine (stateT_lift_la_safe C ℓ encT idOf N _ h).bind ?_; rintro ⟨_, _⟩ rfl
    simp only [StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf

theorem regSessMulti_la_safe {Pt RSt I : Type} [DecidableEq Pt] [DecidableEq I]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (Ik : I) (h : ShiftedHState Pt RSt I) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((regSessMulti (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32)
        (Sig := RSt) (K := BitVec 256) Ik).run h) := by
  unfold regSessMulti; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> (simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf)

theorem regSessOptMulti_la_safe {Pt RSt I : Type} [DecidableEq Pt] [DecidableEq I]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (sid : Option I) (h : ShiftedHState Pt RSt I) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((regSessOptMulti (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32)
        (Sig := RSt) (K := BitVec 256) sid).run h) := by
  cases sid with
  | none => exact PubLaSafe.pure hlf
  | some Ik =>
    simp only [regSessOptMulti, map_eq_bind_pure_comp]
    exact (regSessMulti_la_safe C ℓ encT idOf N Ik h hlf).bind fun _ hp => PubLaSafe.pure hp

theorem rootFSMulti_la_safe {Pt KR RSt I : Type} [DecidableEq Pt] [DecidableEq I] [SampleableType I] [SampleableType KR]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (mo : Mode) (t0 : ℕ) (Ik : I) (σr : RSt) (h : ShiftedHState Pt RSt I) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((rootFSMulti (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32) prng mo t0 Ik σr).run h) := by
  unfold rootFSMulti; split_ifs
  · exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind]
    refine (stateT_lift_la_safe C ℓ encT idOf N (_root_.CryptoGames.SM.Construction.sampleT I) h).bind ?_; rintro ⟨_, h⟩ rfl
    refine (stateT_lift_la_safe C ℓ encT idOf N (_root_.CryptoGames.SM.Construction.sampleT (BitVec 256)) h).bind ?_; rintro ⟨_, h⟩ rfl
    exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind]
    exact (lookupMultiF_la_safe C ℓ encT idOf N Ik h hlf).bind fun _ hh₁ => PubLaSafe.pure hh₁
  · simp only [StateT.run_bind]
    refine (stateT_lift_la_safe C ℓ encT idOf N (_root_.CryptoGames.SM.Construction.sampleT I) h).bind ?_; rintro ⟨_, _⟩ rfl
    exact PubLaSafe.pure hlf
  · exact PubLaSafe.pure hlf

theorem initFSMultiRaw_la_safe {KC Γ CCoins Pt I KR RSt : Type}
    [DecidableEq Pt] [DecidableEq I] [SampleableType I] [SampleableType KR] [SampleableType KC]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256)) (lam : I) (mo : Mode) (b : Bool) :
    PubLaSafe C ℓ encT idOf N (fun es => es.h.lfWin = false)
      (initFSMultiRaw cka prng (ShiftedFS Pt C ℓ encT idOf) lam mo b) := by
  unfold initFSMultiRaw
  refine (PubLaSafe.any C ℓ encT idOf N _).bind fun kr _ => (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => ?_
  refine (rootFSMulti_la_safe C ℓ encT idOf N prng mo 0 lam (prng.init kr) {} rfl).bind fun ⟨⟨_, _, sid⟩, h₁⟩ hh₁ => ?_
  exact (regSessOptMulti_la_safe C ℓ encT idOf N sid h₁ hh₁).bind fun _ hh₂ => PubLaSafe.pure hh₂

theorem hooksFSMulti_fsRecv_la_safe {KC Γ CCoins Pt I KR RSt : Type}
    [DecidableEq Pt] [DecidableEq I] [SampleableType I] [SampleableType CCoins]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I) (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (Δcka : ℕ) (mo : Mode) (gMain : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ Pt RSt (RatchetSenderState (BitVec 256) ⊕ ℕ)
      (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 : ℕ) (rsv : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (rec : Option (_root_.CryptoGames.SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (h : ShiftedHState Pt RSt I) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      (((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo gMain true).fsRecv ctx P t0 rsv hdr e rec).run h) := by
  dsimp only [hooksFSMulti]
  cases rsv with
  | inl _ => exact PubLaSafe.pure hlf
  | inr sIdx =>
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    generalize List.find? _ _ = mf
    cases mf with
    | some _ =>
      simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, pure_bind, Bool.not_true, Option.isSome_some]
      erw [liftFSMulti_run_query_eq]
      refine ((PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => PubLaSafe.pure (P := fun p : _ × ShiftedHState Pt RSt I => p.2 = h) rfl).bind ?_
      rintro ⟨res, _⟩ rfl
      rcases res with _ | (_ | ⟨_, mo'⟩)
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify]
        cases mo' <;> cases rec <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
    | none =>
      by_cases hlazy : (!_root_.CryptoGames.SM.healedBy ctx.tL (2 + Δcka) t0 && !((h.book sIdx).getD {}).sCorr) = true
      · simp only [Option.isNone_none, Bool.true_and, hlazy, ↓reduceIte, StateT.run_pure, pure_bind, Bool.not_false]
        exact PubLaSafe.pure hlf
      · simp only [Option.isNone_none, Bool.true_and, Bool.not_eq_true _ |>.mp hlazy, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind, Bool.not_true]
        erw [liftFSMulti_run_query_eq]
        refine (pubQuery_inject_not_accepted_la C ℓ encT idOf N sIdx hdr e h).bind ?_
        rintro ⟨res, _⟩ ⟨rfl, hnotacc⟩
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · exact (hnotacc i mo' rfl).elim

theorem hooksFSMulti_reveal_la_safe {KC Γ CCoins Pt I KR RSt : Type}
    [DecidableEq Pt] [DecidableEq I] [SampleableType I] [SampleableType CCoins]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I) (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (Δcka : ℕ) (mo : Mode) (gMain : Bool) (ctx : _) (P : Party) (vp : _) (h : ShiftedHState Pt RSt I) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      (((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo gMain true).reveal ctx P vp).run h) := by
  dsimp only [hooksFSMulti]
  cases vp.vS with
  | none => simp only [pure_bind]; split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
  | some v => cases v <;> simp only [↓reduceIte, StateT.run_pure, pure_bind] <;>
      (try split_ifs) <;> exact PubLaSafe.pure hlf

theorem vSend_hooksFSMulti_la_safe {KC Γ CCoins Pt I KR RSt : Type}
    [DecidableEq Pt] [DecidableEq I] [SampleableType I] [SampleableType CCoins] [SampleableType KR]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I) (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (Δcka : ℕ) (mo : Mode) (gMain : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ Pt RSt (RatchetSenderState (BitVec 256) ⊕ ℕ)
      (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (vp : VP Γ Pt RSt (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))
    (m : LibsignalMsgPublicPart × Plain ℓ) (pair : Option ((LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ)))
    (r : Option CCoins) (h : ShiftedHState Pt RSt I) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((vSend (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo gMain true) ctx P vp m pair r).run h) := by
  have hstartSend : ∀ t0 γ σr (h₀ : ShiftedHState Pt RSt I), h₀.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
        (((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo gMain true).startSend ctx P t0 γ σr r).run h₀) := by
    intro t0 γ σr h₀ hh₀; dsimp only [hooksFSMulti]
    cases r with
    | some coins =>
      simp only [pure_bind]; rw [StateT.run_bind]
      refine (rootFSMulti_la_safe C ℓ encT idOf N prng mo t0 (cka.send γ coins).2.2 σr h₀ hh₀).bind fun ⟨⟨_, _, sid⟩, h₁⟩ hh₁ => ?_
      rw [StateT.run_bind]
      refine (regSessOptMulti_la_safe C ℓ encT idOf N sid h₁ hh₁).bind fun ⟨_, _⟩ hh₂ => ?_
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hh₂
    | none =>
      rw [StateT.run_bind]
      refine (stateT_lift_la_safe C ℓ encT idOf N _ h₀).bind ?_; rintro ⟨coins, h'⟩ hEq; dsimp only at hEq; subst h'
      rw [StateT.run_bind]
      refine (rootFSMulti_la_safe C ℓ encT idOf N prng mo t0 (cka.send γ coins).2.2 σr h₀ hh₀).bind fun ⟨⟨_, _, sid⟩, h₁⟩ hh₁ => ?_
      rw [StateT.run_bind]
      refine (regSessOptMulti_la_safe C ℓ encT idOf N sid h₁ hh₁).bind fun ⟨_, _⟩ hh₂ => ?_
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hh₂
  have hfsSend : ∀ t0 v hdr (h₁ : ShiftedHState Pt RSt I), h₁.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
        (((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo gMain true).fsSend ctx P t0 v hdr m pair).run h₁) := by
    intro t0 v hdr h₁ hh₁; dsimp only [hooksFSMulti]
    cases v with
    | inl _ => simp only [StateT.run_pure]; exact PubLaSafe.pure hh₁
    | inr sIdx =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hcond : (!(ctx.safeCh (2 + Δcka) P) && !((h₁.book sIdx).getD {}).sCorr) = true
      · simp only [hcond, ↓reduceIte, StateT.run_pure, Bool.not_false]; exact PubLaSafe.pure hh₁
      · simp only [Bool.not_eq_true _ |>.mp hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
        cases pair
        all_goals
          dsimp only; rw [StateT.run_bind]; erw [liftFSMulti_run_query_eq]
          refine ((PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => PubLaSafe.pure (P := fun p : _ × ShiftedHState Pt RSt I => p.2 = h₁) rfl).bind ?_
          rintro ⟨e?, h'⟩ hEq; dsimp only at hEq; subst h'
          cases e? <;> (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hh₁)
  unfold vSend
  by_cases hsIn : vp.id.sendsIn (vp.tcur + 1) = true
  · simp only [hsIn, ↓reduceIte, pure_bind]; rw [StateT.run_bind]
    refine (hstartSend (vp.tcur + 1) vp.γ vp.root h hlf).bind fun ⟨res, h₁⟩ hh₁ => ?_
    cases res with
    | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hh₁
    | some out =>
      rcases out with ⟨_, T', _, ss⟩; dsimp only; rw [StateT.run_bind]
      refine (hfsSend (vp.tcur + 1) ss (vp.tcur + 1, some T') h₁ hh₁).bind fun ⟨res2, _⟩ hh₂ => ?_
      cases res2 <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hh₂)
  · simp only [Bool.not_eq_true _ |>.mp hsIn, Bool.false_eq_true, ↓reduceIte, pure_bind]
    cases vp.vS with
    | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    | some v =>
      dsimp only; rw [StateT.run_bind]
      refine (hfsSend vp.tcur v (vp.tcur, vp.curCkaMsg) h hlf).bind fun ⟨res2, _⟩ hh₂ => ?_
      cases res2 <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hh₂)

theorem vRecv_hooksFSMulti_la_safe {KC Γ CCoins Pt I KR RSt : Type}
    [DecidableEq Pt] [DecidableEq I] [SampleableType I] [SampleableType CCoins]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I) (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (Δcka : ℕ) (mo : Mode) (gMain : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ Pt RSt (RatchetSenderState (BitVec 256) ⊕ ℕ)
      (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (vp : VP Γ Pt RSt (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))
    (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (rec : Option (_root_.CryptoGames.SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (h : ShiftedHState Pt RSt I) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((vRecv (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo gMain true) ctx P vp c rec).run h) := by
  unfold vRecv
  by_cases hbad : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp only [hbad, ↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [Bool.not_eq_true _ |>.mp hbad, Bool.false_eq_true, ↓reduceIte]
    by_cases hc1 : c.1.1 = vp.tcur + 1
    · simp only [hc1, ↓reduceIte]
      cases c.1.2 with
      | none => simp only [pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf
      | some Tn =>
        have hstart : PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
            (((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo gMain true).startRecv
              ctx P (vp.tcur + 1) vp.γ vp.root Tn).run h) := by
          dsimp only [hooksFSMulti]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
          have hfallback : PubLaSafe C ℓ encT idOf N (fun p : _ × ShiftedHState Pt RSt I => p.2.lfWin = false)
              ((if gMain = true then pure (some none)
                else if (mo.auth && decide (vp.tcur + 1 = mo.tStar)) = true then
                  if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then pure none
                  else do
                    let kk := cka.receive vp.γ Tn
                    let _ ← lookupMultiF kk.2
                    let sIdx ← regSessMulti kk.2
                    pure (some (some (kk.1, (prng.up vp.root kk.2).1, (Sum.inr sIdx : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))))
                else pure (some none)).run h) := by
            split_ifs
            · exact PubLaSafe.pure hlf
            · exact PubLaSafe.pure hlf
            · simp only [StateT.run_bind]
              exact (lookupMultiF_la_safe C ℓ encT idOf N _ h hlf).bind fun ⟨_, h₁⟩ hh₁ =>
                (regSessMulti_la_safe C ℓ encT idOf N _ h₁ hh₁).bind fun ⟨_, _⟩ hh₂ => PubLaSafe.pure hh₂
            · exact PubLaSafe.pure hlf
          cases h.cache (vp.tcur + 1) with
          | none => exact hfallback
          | some q => rcases q with ⟨Tc, _, _, _⟩; by_cases hTc : Tc = Tn <;> simp only [hTc, ↓reduceIte]; exact PubLaSafe.pure hlf; exact hfallback
        rw [StateT.run_bind]
        refine hstart.bind fun ⟨res, h₁⟩ hh₁ => ?_
        rcases res with _ | (_ | ⟨_, _, rsv⟩)
        · simp only [pure_bind, StateT.run_pure]; exact PubLaSafe.pure hh₁
        · simp only [pure_bind, StateT.run_pure]; exact PubLaSafe.pure hh₁
        · simp only [pure_bind, Function.update_self]; rw [StateT.run_bind]
          refine (hooksFSMulti_fsRecv_la_safe C ℓ encT idOf N cka prng Δcka mo gMain ctx P _ rsv _ _ rec h₁ hh₁).bind fun ⟨ro, _⟩ hh₂ => ?_
          rcases ro with _ | (_ | _) <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hh₂)
    · simp only [hc1, ↓reduceIte, pure_bind]
      cases vp.vR c.1.1 with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some v =>
        rw [StateT.run_bind]
        refine (hooksFSMulti_fsRecv_la_safe C ℓ encT idOf N cka prng Δcka mo gMain ctx P c.1.1 v c.1 c.2 rec h hlf).bind fun ⟨ro, _⟩ hh₂ => ?_
        rcases ro with _ | (_ | _) <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hh₂)

end SharedHooksLaSafe

end IdealPubRunner

end

end Computational.Proofs.E2E.SessionAuthMultiEnd
