/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiEndBase -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD
import Computational.Proofs.CryptoGames.SM.Theorem1.Queries
import Computational.Proofs.E2E.SpkHop2A
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow

/-!
# `la = true` and `q = 0` Zero-Output Helpers for `DeliverForgePaperMultiBucket`

Proves:
1. `redFSAuthDFPaperMultiBucket_la_true_zero` / `redFSAuthDFPaperMultiBucketMode_la_true_zero`.
2. Re-exports `runPubIdeal_bind_support_false` and `CoinOnly` from `SessionAuthMultiEndBase` and
   proves `redFSAuthDFPaperMultiBucket_la_false_q_zero` / `redFSAuthDFPaperMultiBucketMode_la_false_q_zero`.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiEndBucketLa

public section

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.SM (Record healedBy)
open _root_.CryptoGames.SM.Construction (
  Header FSMultiDFBucketState FSMultiBook
  liftFSMultiDFBucket lookupMultiDFBucketF
  regSessMultiDFBucket regSessOptMultiDFBucket
  rootFSMultiDFBucketPaper hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode
  initFSMultiDFBucketPaper redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketMode
  isHonestHdrFSMultiDFBucket inStage2BucketGen bucketAuthCfgGen postLeakDFBucket)
open _root_.CryptoGames.SM.Construction.DeliverForge (
  AdversaryDF MakesAtMostQueriesDF
  deliverForgeE corrEPaperBucket transmitEBucket challEBucket
  implEDFPaperBucketRaw implEDFPaperBucket implEDFPaperBucketMode
  engRunDFPaperBucket engRunDFPaperBucketMode withWinEpDF withWinEpDFMode authOutBucket)
open _root_.CryptoGames.SM.Engine (
  Ctx VP EState liftH abortE vSend vRecv commitE deliverE injectE coinsE)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (
  LibsignalMsgPublicPart LibsignalCiphertextWithSalt32 lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift_inl)
open Computational.Proofs.E2E.SessionAuthMultiEnd (
  IdealHSt PubMultiSpec pubMultiImpl idealSessImpl runPubIdeal
  PubLaSafe liftFSMultiDFBucket_run_query_eq pubQuery_inject_not_accepted_la)

export Computational.Proofs.E2E.SessionAuthMultiEnd (
  runPubIdeal_bind_support_false CoinOnly CoinOnly.pure CoinOnly.bind CoinOnly.sampleT)

section Helpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private abbrev BucketHS (Pt : Type) :=
  FSMultiDFBucketState Pt (BitVec 256) (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32)

private abbrev BucketES (Pt : Type) (ℓ : ℕ) :=
  EState (VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
    (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))
    (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) (BucketHS Pt)

private theorem pubQuery_bucket_any_eq_hs_la
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N sIdx : ℕ)
    (q₀ : (fsSpec (BitVec 256) (BitVec 256) (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32).Domain)
    {Sig K I : Type} (hs : FSMultiDFBucketState Pt Sig K I (ℕ × LibsignalCiphertextWithSalt32)) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2 = hs)
      ((liftFSMultiDFBucket sIdx (query (spec := unifSpec + fsSpec (BitVec 256) (BitVec 256) (Header Pt)
        (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32) (Sum.inr q₀))).run hs) := by
  erw [liftFSMultiDFBucket_run_query_eq]
  exact PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ => PubLaSafe.pure rfl

private theorem hooksFSMultiDFBucketPaper_fsRecv_lfWin_la
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (L N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 : ℕ) (rsv : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (rec : Option (Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)))
    (hs : BucketHS Pt) (hlf : hs.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      (((hooksFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka Δbucket qep tL par true).fsRecv
        ctx P t0 rsv hdr e rec).run hs) := by
  dsimp only [hooksFSMultiDFBucketPaper]
  rcases rsv with rs | sIdx
  · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    on_goal 2 => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    on_goal 1 =>
      simp only [StateT.run_bind, CryptoGames.FSAEAD.corruptSenderQuery]
      refine PubLaSafe.bind (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs) ?_
      rintro ⟨_ | _, hs'⟩ rfl
      · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]; exact PubLaSafe.pure hlf
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    all_goals
      generalize List.find? _ _ = matched
      cases matched with
      | some _ =>
        simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind, CryptoGames.FSAEAD.deliverQuery]
        refine PubLaSafe.bind (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inr (hdr, e))) _) ?_
        rintro ⟨res, _⟩ rfl
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind,
            Option.isNone_some, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rcases mo' with _ | m
          · rcases rec with _ | r <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, CryptoGames.FSAEAD.injectQuery]
        erw [liftFSMultiDFBucket_run_query_eq]
        refine PubLaSafe.bind (pubQuery_inject_not_accepted_la C ℓ encT idOf N sIdx hdr e _) ?_
        rintro ⟨res, _⟩ ⟨rfl, hnotacc⟩
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · exact (hnotacc i mo' rfl).elim

private theorem rootFSMultiDFBucketPaper_lfWin_la
    (C : Crypto) (ℓ : ℕ) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (N Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hs : BucketHS Pt) (hlf : hs.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((rootFSMultiDFBucketPaper (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (T := Pt)
        (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32)
        (CryptoGames.Ratchet.rootPRNG C.F encPt) Δbucket qep tL par t0 pl ik0 σ0).run hs) := by
  unfold rootFSMultiDFBucketPaper; dsimp only; split_ifs
  · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ =>
      PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ => by simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind, lookupMultiDFBucketF, StateT.run_get, pure_bind]
    cases (hs.fTable t0).lookup ik0 with
    | some _ => simp only [StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf
    | none =>
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      exact PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ => by
        simp only [StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ =>
      PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ => by simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf

private theorem hooksFSMultiDFBucketPaper_nonRecv_lfWin_la
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (L N Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par : Bool) (hs : BucketHS Pt) (hlf : hs.lfWin = false) :
    let hk := hooksFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka Δbucket qep tL par true
    (∀ ctx P t0 γ σr r, PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.startSend ctx P t0 γ σr r).run hs)) ∧
    (∀ ctx P t0 γ σr Tn, PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.startRecv ctx P t0 γ σr Tn).run hs)) ∧
    (∀ ctx P t0 ssv hdr m pair, PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.fsSend ctx P t0 ssv hdr m pair).run hs)) ∧
    (∀ ctx P vp, PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.reveal ctx P vp).run hs)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx P t0 γ σr r; dsimp only [hooksFSMultiDFBucketPaper]
    rcases r with _ | coins
    on_goal 1 =>
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun coins _ => ?_
    on_goal 2 => simp only [StateT.run_bind, pure_bind]
    all_goals
      refine PubLaSafe.bind (rootFSMultiDFBucketPaper_lfWin_la C ℓ encPt encT idOf N Δbucket qep tL par t0
        (postLeakDFBucket tL ctx) ((dhScheme Dh).send γ coins).2.2 σr hs hlf) fun ⟨⟨_, _, sid⟩, _⟩ hlf₂ => ?_
      simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
      cases sid with
      | none => exact PubLaSafe.pure hlf₂
      | some _ => dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]; split_ifs <;> exact PubLaSafe.pure hlf₂
  · intro ctx P t0 γ σr Tn; dsimp only [hooksFSMultiDFBucketPaper]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    rcases hs.cache t0 with _ | ⟨tCached, _, _, _⟩
    on_goal 2 =>
      by_cases heq : tCached = Tn
      · simp only [heq, ↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure hlf
      simp only [heq, ↓reduceIte]
    all_goals
      try dsimp only
      split_ifs <;> try (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
      simp only [StateT.run_bind, lookupMultiDFBucketF, StateT.run_get, pure_bind]
      cases (hs.fTable t0).lookup ((dhScheme Dh).receive γ Tn).2 with
      | some _ => simp only [StateT.run_pure, pure_bind, StateT.run_set]; dsimp only [regSessMultiDFBucket]; split_ifs <;> exact PubLaSafe.pure hlf
      | none =>
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        exact PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ => by
          simp only [StateT.run_modify, pure_bind, StateT.run_pure, StateT.run_set]; dsimp only [regSessMultiDFBucket]; split_ifs <;> exact PubLaSafe.pure hlf
  · intro ctx P t0 ssv hdr m pair; dsimp only [hooksFSMultiDFBucketPaper]
    rcases ssv with _ | sIdx
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split
      on_goal 2 => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      on_goal 1 =>
        simp only [StateT.run_bind, CryptoGames.FSAEAD.corruptSenderQuery]
        refine PubLaSafe.bind (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs) ?_
        rintro ⟨_ | _, _⟩ rfl
        · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]; exact PubLaSafe.pure hlf
        simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      all_goals
        rcases pair with _ | ⟨m₀, m₁⟩
        · simp only [StateT.run_bind, CryptoGames.FSAEAD.transmitQuery]
          refine PubLaSafe.bind (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inl (.inl (hdr, m)))))) _) ?_
          rintro ⟨_ | _, _⟩ rfl <;> (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf)
        · simp only [StateT.run_bind, CryptoGames.FSAEAD.challengeQuery]
          refine PubLaSafe.bind (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inl (.inr (hdr, m₀, m₁)))))) _) ?_
          rintro ⟨_ | _, _⟩ rfl <;> (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf)
  · intro ctx P vp; dsimp only [hooksFSMultiDFBucketPaper]
    rcases vp.vS with _ | (_ | sIdx)
    · simp only [pure_bind]; split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
    · simp only [pure_bind]; split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
    · simp only [StateT.run_bind, CryptoGames.FSAEAD.corruptSenderQuery]
      refine PubLaSafe.bind (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs) ?_
      rintro ⟨o, _⟩ rfl
      rcases o with _ | _
      · simp only [StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]; split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)

private theorem implEDFPaperBucketRaw_step_lfWin_la
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (L N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hk : CryptoGames.SM.Engine.Hooks _ (BucketHS Pt) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32) (BitVec 256)
      (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ))
    (hss_eq : hk.startSend = (hooksFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka Δbucket qep tL par true).startSend)
    (hfs_eq : hk.fsSend = (hooksFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka Δbucket qep tL par true).fsSend)
    (hfr_eq : hk.fsRecv = (hooksFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka Δbucket qep tL par true).fsRecv)
    (hcm_eq : hk.commit = (hooksFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka Δbucket qep tL par true).commit)
    (hsr_lf : ∀ hs, hs.lfWin = false → ∀ ctx P t0 γ0 σ0 tn0,
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.startRecv ctx P t0 γ0 σ0 tn0).run hs))
    (hrv_lf : ∀ hs, hs.lfWin = false → ∀ ctx P vp,
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.reveal ctx P vp).run hs))
    (q_in : _) (es : BucketES Pt ℓ) (hlf : es.h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
      ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) q_in).run es) := by
  have hliftH : ∀ {α : Type} (m : CryptoGames.SM.Engine.HM _ (BucketHS Pt) α) (es₀ : BucketES Pt ℓ),
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) (m.run es₀.h) →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((liftH m).run es₀) := fun _ _ hm =>
    PubLaSafe.bind hm fun ⟨_, _⟩ hh' => PubLaSafe.pure hh'
  have hvSend : ∀ s₁ P vp m pair r (es₀ : BucketES Pt ℓ), es₀.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((liftH (vSend hk s₁ P vp m pair r)).run es₀) := fun s₁ P vp m pair r es₀ hlf₀ => by
    apply hliftH; unfold vSend; dsimp only; split_ifs
    · simp only [StateT.run_bind, pure_bind, hss_eq]
      refine PubLaSafe.bind ((hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par es₀.h hlf₀).1 s₁ P _ _ _ r) fun ⟨o, h₁⟩ hlf₁ => ?_
      rcases o with _ | ⟨_, _, _, ss⟩
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
      · simp only [StateT.run_bind, hfs_eq]
        refine PubLaSafe.bind ((hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par h₁ hlf₁).2.2.1 s₁ P _ ss _ m pair) fun ⟨res, _⟩ hlf₂ => ?_
        rcases res with _ | ⟨_, _⟩ <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₂)
    · simp only [pure_bind]; rcases vp.vS with _ | v
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₀
      · simp only [StateT.run_bind, hfs_eq]
        refine PubLaSafe.bind ((hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par es₀.h hlf₀).2.2.1 s₁ P _ v _ m pair) fun ⟨res, _⟩ hlf₂ => ?_
        rcases res with _ | ⟨_, _⟩ <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₂)
  have hvRecv : ∀ s₁ P vp c rec (es₀ : BucketES Pt ℓ), es₀.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((liftH (vRecv hk s₁ P vp c rec)).run es₀) := fun s₁ P vp c rec es₀ hlf₀ => by
    apply hliftH; unfold vRecv; dsimp only; split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₀
    · split
      · cases c.1.2 with
        | none => simp only [StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf₀
        | some Tn =>
          simp only [StateT.run_bind, pure_bind]
          refine PubLaSafe.bind (hsr_lf es₀.h hlf₀ s₁ P c.1.1 vp.γ vp.root Tn) fun ⟨o, h₁⟩ hlf₁ => ?_
          rcases o with _ | (_ | ⟨_, _, rs⟩) <;> try (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁)
          simp only [Function.update_self, StateT.run_bind, hfr_eq]
          refine PubLaSafe.bind (hooksFSMultiDFBucketPaper_fsRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par s₁ P c.1.1 rs c.1 c.2 rec h₁ hlf₁) fun ⟨res, _⟩ hlf₂ => ?_
          rcases res with _ | (_ | ⟨_, _, _⟩) <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₂)
      · simp only [pure_bind]; rcases vp.vR c.1.1 with _ | v
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₀
        · simp only [StateT.run_bind, hfr_eq]
          refine PubLaSafe.bind (hooksFSMultiDFBucketPaper_fsRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par s₁ P c.1.1 v c.1 c.2 rec es₀.h hlf₀) fun ⟨res, _⟩ hlf₂ => ?_
          rcases res with _ | (_ | ⟨_, _, _⟩) <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₂)
  have hcommit : ∀ s₁ P old new pos (es₀ : BucketES Pt ℓ), es₀.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((commitE hk s₁ P old new pos).run es₀) := fun s₁ P old new pos es₀ hlf₀ => by
    unfold commitE; rw [StateT.run_bind]
    refine PubLaSafe.bind (hliftH _ es₀ (by rw [hcm_eq]; dsimp only [hooksFSMultiDFBucketPaper]; simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₀)) ?_
    rintro ⟨o, _⟩ hlf₁; cases o <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁)
  rcases q_in with n | ((((⟨P, m, r⟩ | q2) | ⟨P, c⟩) | ⟨P, c⟩) | q5) | ⟨P, c, c'⟩
  · change PubLaSafe _ _ _ _ _ _ ((coinsE n).run es); unfold coinsE; rw [StateT.run_lift]
    exact PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ => PubLaSafe.pure hlf
  · change PubLaSafe _ _ _ _ _ _ ((transmitEBucket _ (2 + Δcka) qep (P, m, r)).run es)
    unfold transmitEBucket; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some s₁ =>
        dsimp only; rw [StateT.run_bind]
        refine PubLaSafe.bind (hvSend s₁ P (s₁.st P) m none r es hlf) fun ⟨res, _⟩ hlf₁ => ?_
        cases res <;> simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁
  · change PubLaSafe _ _ _ _ _ _ ((challEBucket q2).run es); unfold challEBucket; simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · change PubLaSafe _ _ _ _ _ _ ((deliverE _ maxForwardJumps (bucketAuthCfgGen Δbucket tL par) (P, c)).run es)
    unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some r =>
        dsimp only; rw [StateT.run_bind]
        refine PubLaSafe.bind (hvRecv es.g P (es.g.st P) c (some r) es hlf) fun ⟨res, es₁⟩ hlf₁ => ?_
        rcases res with _ | (_ | ⟨st', _, _, _⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
        · dsimp only; split <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁
        · dsimp only; rw [StateT.run_bind]
          refine PubLaSafe.bind (hcommit es.g P (es.g.st P) st' r.pos es₁ hlf₁) fun ⟨s1?, _⟩ hlf₂ => ?_
          cases s1? <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₂
  · change PubLaSafe _ _ _ _ _ _ ((injectE _ (2 + Δcka) qep (bucketAuthCfgGen Δbucket tL par) (P, c)).run es)
    unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · rw [StateT.run_bind]
      refine PubLaSafe.bind (hvRecv es.g P (es.g.st P) c none es hlf) fun ⟨res, es₁⟩ hlf₁ => ?_
      rcases res with _ | (_ | ⟨st', t', i', _⟩)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
      · dsimp only; split
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
        · split
          · rw [StateT.run_bind]
            refine PubLaSafe.bind (hcommit es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ es₁ hlf₁) fun ⟨s1?, _⟩ hlf₂ => ?_
            cases s1? <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₂
          · split <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁
  · change PubLaSafe _ _ _ _ _ _ ((corrEPaperBucket _ q5).run es)
    unfold corrEPaperBucket; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · rw [StateT.run_bind]
      refine PubLaSafe.bind (hliftH _ es (hrv_lf es.h hlf es.g q5 (es.g.st q5))) fun ⟨res, _⟩ hlf₁ => ?_
      cases res <;> simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁
  · change PubLaSafe _ _ _ _ _ _ ((deliverForgeE _ (2 + Δcka) qep (bucketAuthCfgGen Δbucket tL par) (P, c, c')).run es)
    unfold deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some _ =>
        dsimp only; split
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · rw [StateT.run_bind]
          refine PubLaSafe.bind (hvRecv es.g P (es.g.st P) c' none es hlf) fun ⟨res, es₁⟩ hlf₁ => ?_
          rcases res with _ | (_ | ⟨st', t', i', _⟩)
          · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
          · dsimp only; split
            · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
            · split
              · rw [StateT.run_bind]
                refine PubLaSafe.bind (hcommit es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ es₁ hlf₁) fun ⟨s1?, _⟩ hlf₂ => ?_
                cases s1? <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₂
              · split <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁

private theorem initFSMultiDFBucketPaper_lfWin_la
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (L N Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((initFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δbucket qep tL par).run {}) := by
  unfold initFSMultiDFBucketPaper; simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
  refine PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun kr _ =>
    PubLaSafe.bind (PubLaSafe.any C ℓ encT idOf N _) fun _ _ =>
      PubLaSafe.bind (rootFSMultiDFBucketPaper_lfWin_la C ℓ encPt encT idOf N Δbucket qep tL par 0 false lam
        ((CryptoGames.Ratchet.rootPRNG C.F encPt).init kr) {} rfl) fun ⟨⟨_, _, sid⟩, _⟩ hlf₁ => ?_
  simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
  cases sid with
  | none => exact PubLaSafe.pure hlf₁
  | some _ => dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]; split_ifs <;> exact PubLaSafe.pure hlf₁

private theorem simulateQ_bucket_lfWin_la (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (impl : QueryImpl (unifSpec + CryptoGames.SM.Construction.DeliverForge.specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (StateT (BucketES Pt ℓ × Option ℕ) (OracleComp (PubMultiSpec Pt ℓ))))
    (hstep : ∀ q st, st.1.h.lfWin = false → PubLaSafe C ℓ encT idOf N (fun p => p.2.1.h.lfWin = false) ((impl q).run st))
    (m : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (st : BucketES Pt ℓ × Option ℕ) (hlf : st.1.h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.1.h.lfWin = false) ((simulateQ impl m).run st) := by
  induction m using OracleComp.inductionOn generalizing st with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]; exact PubLaSafe.pure hlf
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
    exact PubLaSafe.bind (hstep q st hlf) fun ⟨a, st'⟩ hlf' => ih a st' hlf'

theorem redFSAuthDFPaperMultiBucket_la_true_zero
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (L N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N true
      (redFSAuthDFPaperMultiBucket L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep true tL par A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hfull : PubLaSafe C ℓ encT idOf N (fun b => b = false)
      (redFSAuthDFPaperMultiBucket L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep true tL par A) := by
    unfold redFSAuthDFPaperMultiBucket; dsimp only [CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketGen]
    unfold engRunDFPaperBucket
    have hms : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip = maxForwardJumps := rfl
    rw [hms, bind_assoc]
    refine PubLaSafe.bind (initFSMultiDFBucketPaper_lfWin_la C ℓ Dh encPt encT idOf lam L N Δbucket qep tL par) fun ⟨vs, h₁⟩ hlf₁ => ?_
    rcases vs with _ | ⟨vA, vB⟩
    · simp only [pure_bind]; exact PubLaSafe.pure rfl
    · simp only [bind_assoc, pure_bind]
      refine PubLaSafe.bind (simulateQ_bucket_lfWin_la C ℓ encT idOf N _ (fun q st hlf => by
        rcases st with ⟨es, _⟩; unfold implEDFPaperBucket withWinEpDF; simp only [StateT.run_mk]
        exact PubLaSafe.bind (implEDFPaperBucketRaw_step_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par _
          rfl rfl rfl rfl (fun hs h => (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.1)
          (fun hs h => (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.2.2) q es hlf)
          fun ⟨_, _⟩ hlf' => PubLaSafe.pure hlf')
        A ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₁ }, none) hlf₁) ?_
      rintro ⟨_, _⟩ hlf'; simp only [↓reduceIte]; exact PubLaSafe.pure hlf'
  exact fun w hw => (hfull (fun _ => false) (fun _ => none) (fun _ _ h => by simp at h) w hw).1

private theorem bucket_la_false_q_zero_core (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (impl : QueryImpl (unifSpec + CryptoGames.SM.Construction.DeliverForge.specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (StateT (BucketES Pt ℓ × Option ℕ) (OracleComp (PubMultiSpec Pt ℓ))))
    (hCoins : ∀ n (es : BucketES Pt ℓ) rc σ z,
      z ∈ support (runPubIdeal C ℓ encT idOf N false ((impl (.inl n)).run (es, none)) rc σ) →
      z.1.1.2 = (es, none))
    (m : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq0 : MakesAtMostQueriesDF m 0) (es : BucketES Pt ℓ) rc σ z
    (hz : z ∈ support (runPubIdeal C ℓ encT idOf N false ((simulateQ impl m).run (es, none)) rc σ)) :
    z.1.1.2.2 = none := by
  have hq0' : m.IsQueryBoundP (fun x => x.isRight = true) 0 := by
    unfold MakesAtMostQueriesDF at hq0; convert hq0 using 1; funext x; rcases x with _ | _ <;> rfl
  have hsim : ∀ {α : Type} (oa : OracleComp _ α), oa.IsQueryBoundP (fun x => x.isRight = true) 0 →
      ∀ rc σ z, z ∈ support (runPubIdeal C ℓ encT idOf N false ((simulateQ impl oa).run (es, none)) rc σ) → z.1.1.2.2 = none := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ z hz; simp only [simulateQ_pure, StateT.run_pure, runPubIdeal, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    | query_bind t r ih =>
      intro h0 rc σ z hz; rw [isQueryBoundP_query_bind_iff] at h0
      rcases t with n | _
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind] at hz
        rcases runPubIdeal_bind_support_false _ _ rc σ hz with ⟨u, hu, hzu⟩
        rw [hCoins n es rc σ u hu] at hzu; exact ih u.1.1.1 (h0.2 u.1.1.1) u.1.2 u.2 z hzu
      · simp at h0
  exact hsim m hq0' rc σ z hz

theorem redFSAuthDFPaperMultiBucket_la_false_q_zero
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (L N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq0 : MakesAtMostQueriesDF A 0) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N false
      (redFSAuthDFPaperMultiBucket L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep false tL par A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  intro w hw
  unfold redFSAuthDFPaperMultiBucket at hw; dsimp only [CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketGen] at hw
  unfold engRunDFPaperBucket at hw
  have hms : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip = maxForwardJumps := rfl
  rw [hms, bind_assoc] at hw
  rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw with ⟨⟨⟨⟨vs, h₀⟩, rc₀⟩, σ₀⟩, _, hw₁⟩
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [pure_bind, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₁; subst hw₁; rfl
  · simp only [bind_assoc, pure_bind] at hw₁
    rcases runPubIdeal_bind_support_false _ _ rc₀ σ₀ hw₁ with ⟨z₁, hz₁, hw₂⟩
    have hnone := bucket_la_false_q_zero_core C ℓ encT idOf N _ (fun n es rc σ u hu => by
      simp only [implEDFPaperBucket, withWinEpDF, StateT.run_mk] at hu
      change u ∈ support (runPubIdeal C ℓ encT idOf N false ((coinsE n).run es >>= _) rc σ) at hu
      unfold coinsE at hu; rw [StateT.run_lift, bind_assoc] at hu; simp only [pure_bind] at hu
      rcases runPubIdeal_bind_support_false _ _ rc σ hu with ⟨_, _, huv⟩
      have hnw : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
      simp only [hnw, Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at huv
      subst huv; rfl) A hq0 { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₀ } rc₀ σ₀ z₁ hz₁
    simp only [authOutBucket, hnone, Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₂
    subst hw₂; rfl

theorem redFSAuthDFPaperMultiBucketMode_la_true_zero
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (L N Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N true
      (redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep gMain true tL par A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hfull : PubLaSafe C ℓ encT idOf N (fun b => b = false)
      (redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep gMain true tL par A) := by
    unfold redFSAuthDFPaperMultiBucketMode; dsimp only [CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeGen]
    unfold engRunDFPaperBucketMode
    have hms : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip = maxForwardJumps := rfl
    rw [hms, bind_assoc]
    refine PubLaSafe.bind (initFSMultiDFBucketPaper_lfWin_la C ℓ Dh encPt encT idOf lam L N Δbucket qep tL par) fun ⟨vs, h₁⟩ hlf₁ => ?_
    rcases vs with _ | ⟨vA, vB⟩
    · simp only [pure_bind]; exact PubLaSafe.pure rfl
    · simp only [bind_assoc, pure_bind]
      refine PubLaSafe.bind (simulateQ_bucket_lfWin_la C ℓ encT idOf N _ (fun q st hlf => by
        rcases st with ⟨es, _⟩
        have hraw := implEDFPaperBucketRaw_step_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par
          (hooksFSMultiDFBucketPaperMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka Δbucket qep gMain tL par true)
          rfl rfl rfl rfl
          (fun hs h ctx P t0 γ0 σ0 tn0 => by
            dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
            · exact (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.1 ctx P t0 γ0 σ0 tn0
            · simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
              cases hs.cache t0 with
              | none => split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure h)
              | some quad =>
                rcases quad with ⟨Tc, _, _, optIdx⟩; by_cases hT : Tc = tn0
                · subst hT; cases optIdx <;> (simp only [↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure h)
                · simp only [hT, ↓reduceIte]; split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure h))
          (fun hs h ctx P vp => by
            dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
            · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
              · simp only [StateT.run_pure]; exact PubLaSafe.pure h
              · exact (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.2.2 ctx P vp
            · exact (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.2.2 ctx P vp)
          q es hlf
        unfold implEDFPaperBucketMode withWinEpDFMode
        cases gMain <;> (simp only [Bool.false_eq_true, ↓reduceIte, withWinEpDF, StateT.run_mk]; exact PubLaSafe.bind hraw fun ⟨_, _⟩ hlf' => PubLaSafe.pure hlf'))
        A ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₁ }, none) hlf₁) ?_
      rintro ⟨_, _⟩ hlf'; simp only [↓reduceIte]; exact PubLaSafe.pure hlf'
  exact fun w hw => (hfull (fun _ => false) (fun _ => none) (fun _ _ h => by simp at h) w hw).1

theorem redFSAuthDFPaperMultiBucketMode_la_false_q_zero
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (L N Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq0 : MakesAtMostQueriesDF A 0) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N false
      (redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep gMain false tL par A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  intro w hw
  unfold redFSAuthDFPaperMultiBucketMode at hw; dsimp only [CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeGen] at hw
  unfold engRunDFPaperBucketMode at hw
  have hms : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip = maxForwardJumps := rfl
  rw [hms, bind_assoc] at hw
  rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw with ⟨⟨⟨⟨vs, h₀⟩, rc₀⟩, σ₀⟩, _, hw₁⟩
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [pure_bind, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₁; subst hw₁; rfl
  · simp only [bind_assoc, pure_bind] at hw₁
    rcases runPubIdeal_bind_support_false _ _ rc₀ σ₀ hw₁ with ⟨z₁, hz₁, hw₂⟩
    have hnone := bucket_la_false_q_zero_core C ℓ encT idOf N _ (fun n es rc σ u hu => by
      have hnw : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
      cases gMain <;>
        (simp only [implEDFPaperBucketMode, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte, withWinEpDF, StateT.run_mk] at hu
         change u ∈ support (runPubIdeal C ℓ encT idOf N false ((coinsE n).run es >>= _) rc σ) at hu
         unfold coinsE at hu; rw [StateT.run_lift, bind_assoc] at hu; simp only [pure_bind] at hu
         rcases runPubIdeal_bind_support_false _ _ rc σ hu with ⟨_, _, huv⟩
         simp only [hnw, Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at huv
         subst huv; rfl)) A hq0 { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₀ } rc₀ σ₀ z₁ hz₁
    simp only [authOutBucket, hnone, Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₂
    subst hw₂; rfl

end Helpers

end

end Computational.Proofs.E2E.SessionAuthMultiEndBucketLa
