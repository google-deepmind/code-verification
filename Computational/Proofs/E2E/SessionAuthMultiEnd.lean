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
public import Computational.Proofs.E2E.SessionAuthMultiEndPaper -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiEndBucket -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiPot
import Computational.Proofs.E2E.SessionAuthWireEnd
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions

/-!
# Multi-Session Ideal-Cutoff (`multiSessEndWinProb = 0`) Proofs for `DeliverForgePaper`

Proves that at the ideal FS-AEAD hopping endpoint (`Thm5.hp cut cut la`, with
`cut = authHopCutoff maxForwardJumps qR la` and `min (2 * q) (q + 2) ≤ qR`), all three
multi-session Stage-2 `DeliverForgePaper` FS-AEAD reductions output `true` with probability `0`:
1. `multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero` (`B1` and `B2`)
2. `multiSessEndWinProb_redFSAuthDFPaperMulti_eq_zero` (single-epoch Stage-2)
3. `multiSessEndWinProb_redFSAuthDFPaperMultiBucket_eq_zero` (`(tL, par)`-bucket Stage-2, `2 ≤ Δbucket`)-/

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
  redFSAuthDFShiftedPaperMultiGen_sess_isQueryBoundP_min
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
set_option linter.unusedSimpArgs false

private abbrev ShiftedVP (Γ Pt RSt : Type) :=
  VP Γ Pt RSt (RatchetSenderState (BitVec 256) ⊕ ℕ)
    (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)

private abbrev ShiftedCtx (Γ Pt RSt : Type) (ℓ : ℕ) :=
  Ctx Γ Pt RSt (RatchetSenderState (BitVec 256) ⊕ ℕ)
    (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev ShiftedSpec (Γ Pt RSt CCoins : Type) (ℓ : ℕ) :=
  unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
    (PartyState Γ Pt RSt (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (LibsignalMsgPublicPart × Plain ℓ) CCoins (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))

private abbrev ShiftedFSMultiSpec (Pt : Type) (ℓ : ℕ) :=
  _root_.CryptoGames.SM.Construction.FSMultiSpec (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    Pt (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

-- ============================================================================
-- 1. Lookahead (`la = true`) Safety for `implEDFShiftedPaperGen`
-- ============================================================================

section HooksFSMultiLaSafe

attribute [local irreducible] PubLaSafe

variable {KC Γ CCoins Pt I KR RSt : Type}
  [DecidableEq Pt] [DecidableEq I] [SampleableType I] [SampleableType CCoins] [SampleableType KR]
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
  (b1 : Bool) (l : ℕ)
  (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
  (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
  (Δcka qep tStar : ℕ) (mo mo' : Mode)

private theorem implEDFShiftedPaperGen_step_la_safe
    (q : (ShiftedSpec Γ Pt RSt CCoins ℓ).Domain)
    (es : ShiftedEState Γ Pt RSt I ℓ) (hlf : es.h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
      ((implEDFShiftedPaperGen b1 l
        (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo false true)
        (2 + Δcka) qep maxForwardJumps tStar mo'.cfg mo'.policy q).run es) := by
  rcases q with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | q_cr) | ⟨P, c, c'⟩)
  · simp only [implEDFShiftedPaperGen, QueryImpl.add_apply, coinsE]
    exact (stateT_lift_la_safe C ℓ encT idOf N _ es).mono fun _ hp => hp ▸ hlf
  · simp only [implEDFShiftedPaperGen, QueryImpl.add_apply, transmitE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some s₁ =>
        dsimp only; split_ifs
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf
        · rw [StateT.run_bind]
          refine (liftH_la_safe C ℓ encT idOf N _ es (vSend_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
            Δcka mo false s₁ P (s₁.st P) m none r es.h hlf)).bind fun ⟨out, _⟩ hes₁ => ?_
          cases out <;> simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
            exact PubLaSafe.pure hes₁
  · simp only [implEDFShiftedPaperGen, QueryImpl.add_apply, challE, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases h0 : (es.abort || es.g.win) = true
    · simp only [h0, ↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure hlf
    · simp only [Bool.not_eq_true _ |>.mp h0, Bool.false_eq_true, ↓reduceIte]
      cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some s₁ =>
        dsimp only
        by_cases h1 : (!s₁.safeCh (2 + Δcka) P || !(mo'.cfg (M := LibsignalMsgPublicPart × Plain ℓ)).challAllowedIn (s₁.epoch P)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [Bool.not_eq_true _ |>.mp h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : mo'.policy.leakDoom es.g s₁ = true
          · simp only [h2, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf
          · simp only [Bool.not_eq_true _ |>.mp h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
            refine (liftH_la_safe C ℓ encT idOf N _ es (vSend_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
              Δcka mo false s₁ P (s₁.st P) _ (some (m₀, m₁)) r es.h hlf)).bind fun ⟨out, _⟩ hes₁ => ?_
            cases out <;> simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
              exact PubLaSafe.pure hes₁
  · simp only [implEDFShiftedPaperGen, QueryImpl.add_apply, deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some rec =>
        dsimp only; rw [StateT.run_bind]
        refine (liftH_la_safe C ℓ encT idOf N _ es (vRecv_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
          Δcka mo false es.g P (es.g.st P) c (some rec) es.h hlf)).bind fun ⟨ro, _⟩ hes₁ => ?_
        rcases ro with _ | (_ | ⟨_, _, _, _⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hes₁
        · dsimp only; split_ifs <;>
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;> exact PubLaSafe.pure hes₁
        · simp only [commitE, liftH_run_eq, hooksFSMulti, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify]
          exact PubLaSafe.pure hes₁
  · simp only [implEDFShiftedPaperGen, QueryImpl.add_apply]
    cases b1 <;>
      simp only [_root_.CryptoGames.SM.Engine.injectEGen, ↓reduceIte, Bool.false_eq_true,
        _root_.CryptoGames.SM.Construction.DeliverForge.injectEB1, injectE, StateT.run_bind, StateT.run_get, pure_bind]
    all_goals
      split_ifs
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · rw [StateT.run_bind]
        refine (liftH_la_safe C ℓ encT idOf N _ es (vRecv_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
          Δcka mo false es.g P (es.g.st P) c none es.h hlf)).bind fun ⟨ro, _⟩ hes₁ => ?_
        rcases ro with _ | (_ | ⟨_, _, _, _⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hes₁
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hes₁
        · dsimp only; split_ifs <;>
            simp only [commitE, abortE, liftH_run_eq, hooksFSMulti, StateT.run_bind, StateT.run_modify,
              StateT.run_pure, pure_bind] <;> exact PubLaSafe.pure hes₁
  · simp only [implEDFShiftedPaperGen, QueryImpl.add_apply, corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf
    · rw [StateT.run_bind]
      refine (liftH_la_safe C ℓ encT idOf N _ es (hooksFSMulti_reveal_la_safe C ℓ encT idOf N cka prng
        Δcka mo false es.g q_cr (es.g.st q_cr) es.h hlf)).bind fun ⟨stOpt, _⟩ hes₁ => ?_
      cases stOpt <;> simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
        exact PubLaSafe.pure hes₁
  · simp only [implEDFShiftedPaperGen, QueryImpl.add_apply]
    cases b1 <;>
      simp only [_root_.CryptoGames.SM.Engine.deliverForgeEGen, ↓reduceIte, Bool.false_eq_true,
        _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeEB1, deliverForgeE,
        StateT.run_bind, StateT.run_get, pure_bind]
    all_goals
      split_ifs
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · cases es.g.inTransit P.other c with
        | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        | some _ =>
          dsimp only; split_ifs
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
          · rw [StateT.run_bind]
            refine (liftH_la_safe C ℓ encT idOf N _ es (vRecv_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
              Δcka mo false es.g P (es.g.st P) c' none es.h hlf)).bind fun ⟨ro, _⟩ hes₁ => ?_
            rcases ro with _ | (_ | ⟨_, _, _, _⟩)
            · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hes₁
            · simp only [StateT.run_pure]; exact PubLaSafe.pure hes₁
            · dsimp only; split_ifs <;>
                simp only [commitE, abortE, liftH_run_eq, hooksFSMulti, StateT.run_bind, StateT.run_modify,
                  StateT.run_pure, pure_bind] <;> exact PubLaSafe.pure hes₁

private theorem simulateQ_implEDFShiftedPaperGen_la_safe {α : Type}
    (x : OracleComp (ShiftedSpec Γ Pt RSt CCoins ℓ) α)
    (es : ShiftedEState Γ Pt RSt I ℓ) (hlf : es.h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
      ((simulateQ (implEDFShiftedPaperGen b1 l
        (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka mo false true)
        (2 + Δcka) qep maxForwardJumps tStar mo'.cfg mo'.policy) x).run es) := by
  induction x using OracleComp.inductionOn generalizing es with
  | pure a => exact PubLaSafe.pure hlf
  | query_bind q r ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
    exact (implEDFShiftedPaperGen_step_la_safe C ℓ encT idOf N b1 l cka prng Δcka qep tStar mo mo' q es hlf).bind
      fun ⟨ans, es'⟩ hes' => ih ans es' hes'

end HooksFSMultiLaSafe

-- ============================================================================
-- 2. Pure SM Game & Party Invariant Lemmas for `la = false`
-- ============================================================================

section ShiftedMainPureLemmas

private theorem sendsIn_senderOf (t : ℕ) : (Party.senderOf t).sendsIn t = true := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> simp [Party.senderOf, Party.sendsIn, ht]

private theorem sendsIn_receiverOf (t : ℕ) : (Party.receiverOf t).sendsIn t = false := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> simp [Party.receiverOf, Party.senderOf, Party.other, Party.sendsIn, ht]

private theorem eq_senderOf_of_sendsIn {P : Party} {t : ℕ} (h : P.sendsIn t = true) : P = Party.senderOf t := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> cases P <;> simp [Party.sendsIn, Party.senderOf, ht] at h ⊢

private theorem eq_receiverOf_of_sendsIn_false {P : Party} {t : ℕ} (h : P.sendsIn t = false) : P = Party.receiverOf t := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> cases P <;>
    simp [Party.sendsIn, Party.receiverOf, Party.senderOf, Party.other, ht] at h ⊢

private theorem other_receiverOf (t : ℕ) : (Party.receiverOf t).other = Party.senderOf t := by
  unfold Party.receiverOf; cases Party.senderOf t <;> rfl

private theorem sendsIn_succ (P : Party) (n : ℕ) : P.sendsIn (n + 1) = !P.sendsIn n := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    (have : (n + 1) % 2 = 1 - n % 2 := by omega) <;> cases P <;> simp [Party.sendsIn, hn, this]

private theorem sendsIn_add_two (P : Party) (n : ℕ) : P.sendsIn (n + 2) = P.sendsIn n := by
  rw [show n + 2 = (n + 1) + 1 by omega, sendsIn_succ, sendsIn_succ, Bool.not_not]

private theorem le_maxOpt_right (o : Option ℕ) (x : ℕ) : x ≤ _root_.CryptoGames.SM.maxOpt o x := by
  cases o <;> simp [_root_.CryptoGames.SM.maxOpt]

private theorem le_maxOpt_of_some {o : Option ℕ} {a : ℕ} (ho : o = some a) (x : ℕ) :
    a ≤ _root_.CryptoGames.SM.maxOpt o x := by subst ho; simp [_root_.CryptoGames.SM.maxOpt]

private theorem leaks_ok_of_leakDoom_false {St Msg C : Type} {l t : ℕ} {g s₁ : GameState St Msg C}
    (hdoom : Policy.leakDoom ⟨true, some (l - 1), t⟩ g s₁ = false) :
    ∀ lk ∈ s₁.leaks, lk ≤ l - 1 ∨ t ≤ lk := by
  intro lk hlk; unfold Policy.leakDoom at hdoom
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hdoom
  have h := hdoom.1 lk hlk
  simp only [_root_.CryptoGames.SM.ltOpt, Bool.and_eq_true, decide_eq_true_eq] at h; omega

private theorem tL_ge_of_not_healedBy {l t Δcka : ℕ} {tL : Option ℕ} {leaks : List ℕ}
    (hAdm : (l - 1) + (2 + Δcka) ≤ t) (htL_mem : ∀ lk, tL = some lk → lk ∈ leaks)
    (hleaks_ok : ∀ lk ∈ leaks, lk ≤ l - 1 ∨ t ≤ lk) (hnheal : healedBy tL (2 + Δcka) t = false) :
    ∃ lk, tL = some lk ∧ t ≤ lk := by
  cases htL : tL with
  | none => simp [htL, healedBy] at hnheal
  | some lk =>
    simp only [htL, healedBy, decide_eq_false_iff_not] at hnheal
    rcases hleaks_ok lk (htL_mem lk htL) with hle | hge
    · omega
    · exact ⟨lk, rfl, hge⟩

private theorem tL_ge_of_not_safeCh {St Msg C : Type} {Δcka l t : ℕ} {s₁ : GameState St Msg C}
    (hAdm : (l - 1) + (2 + Δcka) ≤ t) (hep : s₁.epoch (Party.senderOf t) = t)
    (htL : ∀ lk, s₁.tL = some lk → lk ∈ s₁.leaks) (hleaks : ∀ lk ∈ s₁.leaks, lk ≤ l - 1 ∨ t ≤ lk)
    (hnsafe : s₁.safeCh (2 + Δcka) (Party.senderOf t) = false) : ∃ lk, s₁.tL = some lk ∧ t ≤ lk :=
  tL_ge_of_not_healedBy hAdm htL hleaks (by simpa [GameState.safeCh, hep] using hnsafe)

private theorem afterCorrShifted_tL_ge_of_epoch_ge {St Msg C : Type} {Δcka l t : ℕ} {g : GameState St Msg C} {P : Party}
    (hAdm : (l - 1) + (2 + Δcka) ≤ t) (hep : t ≤ g.epoch P) :
    ∃ lk, (_root_.CryptoGames.SM.Construction.DeliverForge.afterCorrShifted l g P).tL = some lk ∧ t ≤ lk := by
  unfold _root_.CryptoGames.SM.Construction.DeliverForge.afterCorrShifted
  have hnot_shift : ¬ (max (g.epoch .A) (g.epoch .B) = l ∧ g.epoch P + 1 ≤ l) := fun ⟨_, hle⟩ => by omega
  simp only [hnot_shift, ↓reduceIte, GameState.leak]
  exact ⟨_, rfl, le_trans hep (le_trans (by cases P <;> simp) (le_maxOpt_right g.tL _))⟩

private theorem trivial_true_of_corr_inv {St Msg C : Type} {t c₀ i' Δ₀ : ℕ} {s : GameState St Msg C}
    (hΔ₀ : 2 ≤ Δ₀) (htL : ∃ lk, s.tL = some lk ∧ t ≤ lk)
    (hcomp : ∀ r ∈ s.trans, r.pos.sender = Party.senderOf t → r.pos.epoch = t → c₀ < r.pos.idx → r.pos ∈ s.comp)
    (hlt : c₀ < i') : s.trivial Δ₀ ⟨Party.senderOf t, t, i'⟩ = true := by
  unfold GameState.trivial
  by_cases htr : (s.trans.any (fun r => r.pos == ⟨Party.senderOf t, t, i'⟩)) = true
  · rw [List.any_eq_true] at htr; rcases htr with ⟨r, hr, hpos⟩; rw [beq_iff_eq] at hpos
    have hmem : (⟨Party.senderOf t, t, i'⟩ : Pos) ∈ s.comp := by
      rw [← hpos]; exact hcomp r hr (by rw [hpos]) (by rw [hpos]) (by rw [hpos]; exact hlt)
    simp [hmem]
  · simp only [Bool.not_eq_true] at htr; rcases htL with ⟨lk, hlk, htle⟩
    have hnheal : healedBy s.tL Δ₀ t = false := by rw [hlk]; simp only [healedBy, decide_eq_false_iff_not]; omega
    simp [htr, hnheal]

private theorem healedBy_of_safeInj_two {St Msg C : Type} {l t Δcka : ℕ} {P : Party} {g : GameState St Msg C}
    (hAdm : (l - 1) + (2 + Δcka) ≤ t) (htL_mem : ∀ lk, g.tL = some lk → lk ∈ g.leaks)
    (hleaks_ok : ∀ lk ∈ g.leaks, lk ≤ l - 1 ∨ t ≤ lk) (hep : g.epoch P + 1 = t) (hsafe : g.safeInj 2 = true) :
    healedBy g.tL (2 + Δcka) t = true := by
  unfold GameState.safeInj at hsafe
  cases htL : g.tL with
  | none => simp [healedBy]
  | some lk =>
    rw [htL] at hsafe; simp only [healedBy, decide_eq_true_eq] at hsafe ⊢
    have hmin : min (g.epoch .A) (g.epoch .B) ≤ g.epoch P := by cases P <;> simp
    rcases hleaks_ok lk (htL_mem lk htL) with hle | hge <;> omega

private theorem safeInj_two_of_safeInj_add {St Msg C : Type} {Δcka : ℕ} {g : GameState St Msg C}
    (hsafe : g.safeInj (2 + Δcka) = true) : g.safeInj 2 = true := by
  unfold GameState.safeInj at hsafe ⊢
  cases htL : g.tL with
  | none => simp [healedBy]
  | some lk => rw [htL] at hsafe; simp only [healedBy, decide_eq_true_eq] at hsafe ⊢; omega

end ShiftedMainPureLemmas

-- ============================================================================
-- 3. Main Mode (`la = false`) Joint Invariant `ShiftedSafe` & Engine Induction
-- ============================================================================

section ShiftedMainProof

private def honOpt {Pt RSt I : Type} (t : ℕ) (h : ShiftedHState Pt RSt I) : Option ℕ :=
  match h.cache t with | some (_, _, _, optIdx) => optIdx | none => none

private abbrev CorrInv {Γ Pt RSt I : Type} {ℓ : ℕ} (t : ℕ) (g : ShiftedCtx Γ Pt RSt ℓ)
    (h : ShiftedHState Pt RSt I) (sIdx c₀ : ℕ) : Prop :=
  honOpt t h = some sIdx ∧
  c₀ ≤ ((h.book sIdx).getD {}).fsCount ∧
  (∃ lk, g.tL = some lk ∧ t ≤ lk) ∧
  (∀ r ∈ g.trans, r.pos.sender = Party.senderOf t → r.pos.epoch = t → c₀ < r.pos.idx → r.pos ∈ g.comp)

private structure ShiftedActiveInv {Γ Pt RSt I : Type} {ℓ : ℕ}
    (l t : ℕ) (es : ShiftedEState Γ Pt RSt I ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop where
  abort_false : es.abort = false
  win_false : es.g.win = false
  st_id : ∀ P, (es.g.st P).id = P
  st_tcur : ∀ P, (es.g.st P).tcur = es.g.epoch P
  tL_mem : ∀ lk, es.g.tL = some lk → lk ∈ es.g.leaks
  leaks_ok : ∀ lk ∈ es.g.leaks, lk ≤ l - 1 ∨ t ≤ lk
  trans_hdr : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch ∧ r.pos.epoch ≤ es.g.epoch r.pos.sender
  cache_pre : es.g.epoch (Party.senderOf t) < t → es.h.cache t = none
  cache_t_some : ∀ Tc σc k optIdx, es.h.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx
  cache_other_none : ∀ t0, t0 ≠ t → ∀ Tc σc k optIdx, es.h.cache t0 = some (Tc, σc, k, optIdx) → optIdx = none
  vS_inr : ∀ P sIdx, (es.g.st P).vS = some (.inr sIdx) →
    P = Party.senderOf t ∧ honOpt t es.h = some sIdx ∧ (es.g.epoch P = t ∨ es.g.epoch P = t + 1)
  sender_at_t : es.g.epoch (Party.senderOf t) = t →
    ∃ sIdx, honOpt t es.h = some sIdx ∧ (es.g.st (Party.senderOf t)).vS = some (.inr sIdx) ∧
      es.g.idx (Party.senderOf t) = ((es.h.book sIdx).getD {}).fsCount
  sender_cka_at_t : es.g.epoch (Party.senderOf t) = t →
    ∃ Tc σc k sIdx, es.h.cache t = some (Tc, σc, k, some sIdx) ∧ (es.g.st (Party.senderOf t)).curCkaMsg = some Tc
  trans_t_hdr : ∀ r ∈ es.g.trans, r.pos.sender = Party.senderOf t → r.pos.epoch = t →
    ∃ Tc σc k sIdx, es.h.cache t = some (Tc, σc, k, some sIdx) ∧ r.ct.1 = (t, some Tc)
  vR_target : ∀ P rsv, (es.g.st P).vR t = some rsv → ∃ sIdx, rsv = .inr sIdx ∧ honOpt t es.h = some sIdx
  vR_other : ∀ P t0 rsv, t0 ≠ t → (es.g.st P).vR t0 = some rsv → ∃ rs, rsv = .inl rs
  non_hon_empty : ∀ sIdx, honOpt t es.h ≠ some sIdx →
    ((es.h.book sIdx).getD {}).fsCount = 0 ∧ ((es.h.book sIdx).getD {}).fsTrans = []
  hon_book : ∀ sIdx, honOpt t es.h = some sIdx →
    (∀ cnt hdr e, (cnt, hdr, e) ∈ ((es.h.book sIdx).getD {}).fsTrans →
      cnt = e.1 ∧ ∃ r ∈ es.g.trans, r.pos = ⟨Party.senderOf t, t, cnt⟩ ∧ r.ct = (hdr, e)) ∧
    (∀ r ∈ es.g.trans, r.pos.sender = Party.senderOf t → r.pos.epoch = t →
      r.ct.2.1 = r.pos.idx ∧ r.pos.idx ≤ ((es.h.book sIdx).getD {}).fsCount)
  router_last : ∀ sIdx, sessLastIdx σ sIdx = ((es.h.book sIdx).getD {}).fsCount
  router_corr : ∀ sIdx c₀, sessCorrAt σ sIdx = some c₀ → CorrInv t es.g es.h sIdx c₀

private def ShiftedSafe {Γ Pt RSt I : Type} {ℓ : ℕ}
    (l t : ℕ) (es : ShiftedEState Γ Pt RSt I ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  es.abort = true ∨ ShiftedActiveInv l t es σ

private theorem authOut_eq_false_of_shiftedSafe {Γ Pt RSt I : Type} {ℓ : ℕ}
    (Δcka l t : ℕ) (es : ShiftedEState Γ Pt RSt I ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hs : ShiftedSafe l t es σ) :
    authOut (2 + Δcka) (⟨true, some (l - 1), t⟩ : Mode).policy es = false := by
  rcases hs with hab | hact
  · simp [authOut, hab]
  · simp [authOut, hact.abort_false, hact.win_false]

private theorem authOut_eq_false_of_not_adm {Γ Pt RSt I : Type} {ℓ : ℕ}
    (Δcka l t : ℕ) (hnot : ¬ ((l - 1) + (2 + Δcka) ≤ t)) (es : ShiftedEState Γ Pt RSt I ℓ) :
    authOut (2 + Δcka) (⟨true, some (l - 1), t⟩ : Mode).policy es = false := by
  have hf : _root_.CryptoGames.SM.lastLeakGuessAdmissible (2 + Δcka) (some (l - 1)) t = false := by
    simp [_root_.CryptoGames.SM.lastLeakGuessAdmissible, healedBy, hnot]
  simp [authOut, Mode.policy, _root_.CryptoGames.SM.authLosingConditionsAvoided, hf]

private def PubMainRel {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    {α : Type} (Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop)
    (Post : α → (ℕ → Option (IdealHSt Pt ℓ)) → Prop)
    (x : OracleComp (PubMultiSpec Pt ℓ) α) : Prop :=
  ∀ rc σ, Pre σ → ∀ z ∈ support (runPubIdeal C ℓ encT idOf N false x rc σ), Post z.1.1 z.2

private theorem PubMainRel.pure {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {α : Type} {Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop}
    {Post : α → (ℕ → Option (IdealHSt Pt ℓ)) → Prop} {a : α}
    (ha : ∀ σ, Pre σ → Post a σ) : PubMainRel C ℓ encT idOf N Pre Post (pure a) := by
  intro rc σ hσ z hz
  simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz; exact ha σ hσ

private theorem PubMainRel.bind {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {α β : Type} {Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop}
    {Mid : α → (ℕ → Option (IdealHSt Pt ℓ)) → Prop}
    {Post : β → (ℕ → Option (IdealHSt Pt ℓ)) → Prop}
    {x : OracleComp (PubMultiSpec Pt ℓ) α} {f : α → OracleComp (PubMultiSpec Pt ℓ) β}
    (hx : PubMainRel C ℓ encT idOf N Pre Mid x) (hf : ∀ a, PubMainRel C ℓ encT idOf N (Mid a) Post (f a)) :
    PubMainRel C ℓ encT idOf N Pre Post (x >>= f) := by
  intro rc σ hσ z hz
  simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩; exact hf w.1.1 w.1.2 w.2 (hx rc σ hσ w hw) z hzw

private theorem PubMainRel.sampleT {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    {β : Type} [SampleableType β] {Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop} :
    PubMainRel C ℓ encT idOf N Pre (fun _ σ' => Pre σ') (_root_.CryptoGames.SM.Construction.sampleT β) := by
  unfold _root_.CryptoGames.SM.Construction.sampleT; rw [← liftComp_eq_liftM]
  induction ($ᵗ β : ProbComp β) using OracleComp.inductionOn with
  | pure a =>
    intro rc σ hσ z hz
    simp only [liftComp_pure, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with rfl; exact hσ
  | query_bind t0 r ih =>
    intro rc σ hσ z hz
    rw [liftComp_bind, liftComp_liftM_query, lift_inl_query_eq] at hz
    simp only [runPubIdeal, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      pubMultiImpl, StateT.run_bind, stateT_lift_run, simulateQ_HasQuery_query, idealSessImpl, sessLift_inl,
      QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨u, _, hzu⟩; exact ih u rc σ hσ z hzu

private theorem PubMainRel.stateT_lift_sampleT {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    {HS β : Type} [SampleableType β] (hs : HS) {Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop} :
    PubMainRel C ℓ encT idOf N Pre (fun p σ' => p.2 = hs ∧ Pre σ')
      ((StateT.lift (_root_.CryptoGames.SM.Construction.sampleT β)).run hs) := by
  rw [stateT_lift_run]; exact (PubMainRel.sampleT C ℓ encT idOf N).bind fun _ => PubMainRel.pure fun _ hσ => ⟨rfl, hσ⟩

private theorem PubMainRel.liftH {Γ Pt RSt I α : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (x : _root_.CryptoGames.SM.Engine.HM (ShiftedFSMultiSpec Pt ℓ) (ShiftedHState Pt RSt I) α)
    (es : ShiftedEState Γ Pt RSt I ℓ)
    {Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop} {Post : (α × ShiftedHState Pt RSt I) → (ℕ → Option (IdealHSt Pt ℓ)) → Prop}
    (hx : PubMainRel C ℓ encT idOf N Pre Post (x.run es.h)) :
    PubMainRel C ℓ encT idOf N Pre (fun pes σ' => pes.2 = { es with h := pes.2.h } ∧ Post (pes.1, pes.2.h) σ')
      ((liftH x).run es) := by
  rw [liftH_run_eq]; exact hx.bind fun ⟨_, _⟩ => PubMainRel.pure (Pt := Pt) fun _ hp => ⟨rfl, hp⟩

private theorem liftH_pure_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γv T Sv SSv RSv M E HS α : Type} (a : α)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (liftH (tspec := tspec) (HS := HS) (pure a)).run es = pure (a, es) := by simp [StateT.run_pure]

private theorem router_update_sync {Pt : Type} {ℓ : ℕ} {σ : ℕ → Option (IdealHSt Pt ℓ)} {sIdx : ℕ}
    {st' : IdealHSt Pt ℓ} (hlast : st'.1.lastSentIdx = sessLastIdx σ sIdx)
    (hcorr : st'.1.senderCorruptedAt = sessCorrAt σ sIdx) :
    (∀ s, sessLastIdx (Function.update σ sIdx (some st')) s = sessLastIdx σ s) ∧
    (∀ s, sessCorrAt (Function.update σ sIdx (some st')) s = sessCorrAt σ s) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · by_cases hs : s = sIdx
    · subst s; simpa [sessLastIdx, Function.update_self] using hlast
    · simp [sessLastIdx, Function.update_of_ne hs]
  · by_cases hs : s = sIdx
    · subst s; simpa [sessCorrAt, Function.update_self] using hcorr
    · simp [sessCorrAt, Function.update_of_ne hs]

variable {KC Γ CCoins Pt KR RSt I : Type}
  [DecidableEq Pt] [DecidableEq I] [SampleableType I] [SampleableType CCoins] [SampleableType KR] [SampleableType KC]
  (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)

private theorem lookupMultiF_main_preserves (Ik : I) (h : ShiftedHState Pt RSt I)
    {Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop} :
    PubMainRel C ℓ encT idOf N Pre (fun p σ' => p.2.cache = h.cache ∧ p.2.book = h.book ∧ Pre σ')
      ((lookupMultiF (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32) Ik).run h) := by
  unfold lookupMultiF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.table.lookup Ik with
  | some k => exact PubMainRel.pure fun _ hσ => ⟨rfl, rfl, hσ⟩
  | none =>
    simp only [StateT.run_bind]
    refine (PubMainRel.stateT_lift_sampleT C ℓ encT idOf N h).bind fun ⟨_, h₁⟩ => ?_
    intro rc σ ⟨hh₁, hσ⟩ z hz; dsimp only at hh₁; subst h₁
    simp only [StateT.run_modify, StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure,
      support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, rfl, hσ⟩

private theorem regSessMulti_main_preserves (Ik : I) (h : ShiftedHState Pt RSt I)
    {Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop} :
    PubMainRel C ℓ encT idOf N Pre (fun p σ' => p.2.cache = h.cache ∧ p.2.book = h.book ∧ Pre σ')
      ((regSessMulti (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32)
        (Sig := RSt) (K := BitVec 256) Ik).run h) := by
  unfold regSessMulti; simp only [StateT.run_map, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;>
    exact PubMainRel.pure (Pt := Pt) fun _ hσ => ⟨rfl, rfl, hσ⟩

private theorem rootFSMulti_main_preserves (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (mo : Mode) (t0 : ℕ) (Ik : I) (σr : RSt) (h : ShiftedHState Pt RSt I)
    {Pre : (ℕ → Option (IdealHSt Pt ℓ)) → Prop} :
    PubMainRel C ℓ encT idOf N Pre
      (fun p σ' => p.2.cache = h.cache ∧ p.2.book = h.book ∧
        (t0 = mo.tStar → p.1.2.2.isSome = true) ∧ (t0 ≠ mo.tStar → p.1.2.2 = none) ∧ Pre σ')
      ((rootFSMulti (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32) prng mo t0 Ik σr).run h) := by
  unfold rootFSMulti
  by_cases hgt : mo.tStar < t0
  · simp only [hgt, ↓reduceIte]; exact PubMainRel.pure (Pt := Pt) fun _ hσ => ⟨rfl, rfl, fun _ => by omega, fun _ => rfl, hσ⟩
  · simp only [hgt, ↓reduceIte]
    by_cases heq : t0 = mo.tStar
    · simp only [heq, ↓reduceIte]; split_ifs
      · simp only [StateT.run_bind]
        refine (PubMainRel.stateT_lift_sampleT C ℓ encT idOf N h).bind fun ⟨_, h₁⟩ => ?_
        refine (PubMainRel.stateT_lift_sampleT C ℓ encT idOf N h₁).bind fun ⟨_, h₂⟩ => ?_
        exact PubMainRel.pure (Pt := Pt) fun _ ⟨hh₂, hh₁, hσ⟩ => by
          dsimp only at hh₁ hh₂; subst hh₁ hh₂; exact ⟨rfl, rfl, fun _ => rfl, fun hne => absurd rfl hne, hσ⟩
      · simp only [StateT.run_bind]
        exact (lookupMultiF_main_preserves C ℓ encT idOf N Ik h).bind fun ⟨_, _⟩ =>
          PubMainRel.pure (Pt := Pt) fun _ ⟨hca, hbk, hσ⟩ => ⟨hca, hbk, fun _ => rfl, fun hne => absurd rfl hne, hσ⟩
    · simp only [heq, ↓reduceIte]; split_ifs
      · simp only [StateT.run_bind]
        exact (PubMainRel.stateT_lift_sampleT C ℓ encT idOf N h).bind fun ⟨_, h₁⟩ =>
          PubMainRel.pure (Pt := Pt) fun _ ⟨hh₁, hσ⟩ => by
            dsimp only at hh₁; subst h₁; exact ⟨rfl, rfl, fun h0 => False.elim h0, fun _ => rfl, hσ⟩
      · exact PubMainRel.pure (Pt := Pt) fun _ hσ => ⟨rfl, rfl, fun h0 => False.elim h0, fun _ => rfl, hσ⟩

private theorem initFSMultiRaw_main_safe (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256)) (lam : I) (l t : ℕ) (authH : Bool) (ht2 : 2 ≤ t) :
    PubMainRel C ℓ encT idOf N (fun σ => σ = fun _ => none) (fun es σ' => ShiftedSafe l t es σ')
      (initFSMultiRaw cka prng (ShiftedFS Pt C ℓ encT idOf) lam ⟨authH, some (l - 1), t⟩ false) := by
  unfold initFSMultiRaw
  refine (PubMainRel.sampleT C ℓ encT idOf N).bind fun kr => (PubMainRel.sampleT C ℓ encT idOf N).bind fun _ => ?_
  refine (rootFSMulti_main_preserves C ℓ encT idOf N prng ⟨authH, some (l - 1), t⟩ 0 lam (prng.init kr) {}).bind
    fun ⟨⟨_, _, sid⟩, h₁⟩ => ?_
  intro rc σ ⟨hca₁, hbk₁, _, hsid0, hσ0⟩ z hz; dsimp only at hca₁ hbk₁ hsid0
  have hsid_none : sid = none := hsid0 (by dsimp; omega); subst sid
  simp only [regSessOptMulti, StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure,
    support_pure, Set.mem_singleton_iff] at hz; subst hz; right
  have hhon_none : honOpt t h₁ = none := by simp [honOpt, hca₁]
  refine ⟨rfl, rfl, fun P => by cases P <;> rfl, fun P => by cases P <;> rfl,
    fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ => by simp [hca₁], fun _ _ _ _ h => by simp [hca₁] at h, fun _ _ _ _ _ _ h => by simp [hca₁] at h,
    fun P _ h => by cases P <;> simp [mkParties] at h,
    fun h => by dsimp at h; omega, fun h => by dsimp at h; omega, fun _ h => (nomatch h),
    fun P _ h => by cases P <;> simp [mkParties, show t ≠ 0 by omega] at h,
    fun P t0 _ _ h => by
      cases P
      · simp only [mkParties] at h; split_ifs at h; injection h with hr; exact ⟨_, hr.symm⟩
      · simp [mkParties] at h,
    fun _ _ => by simp [hbk₁], fun _ hh => (by rw [hhon_none] at hh; exact nomatch hh),
    fun _ => (by subst hσ0; simp [sessLastIdx, hbk₁]), fun _ _ hc => (by subst hσ0; simp [sessCorrAt] at hc)⟩

private theorem shiftedActiveInv_of_book_shrink {l t : ℕ} {es : ShiftedEState Γ Pt RSt I ℓ}
    {σ σ' : ℕ → Option (IdealHSt Pt ℓ)} (hact : ShiftedActiveInv l t es σ) (h' : ShiftedHState Pt RSt I)
    (hca : h'.cache = es.h.cache) (hlast : ∀ s, sessLastIdx σ' s = ((h'.book s).getD {}).fsCount)
    (hcnt : ∀ s, ((h'.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount)
    (hcorr : ∀ sIdx c₀, sessCorrAt σ' sIdx = some c₀ → CorrInv t es.g es.h sIdx c₀)
    (hnh : ∀ s, honOpt t es.h ≠ some s → ((h'.book s).getD {}).fsTrans = [])
    (hsub : ∀ s, honOpt t es.h = some s → ∀ cnt hdr₀ e₀,
      (cnt, hdr₀, e₀) ∈ ((h'.book s).getD {}).fsTrans → (cnt, hdr₀, e₀) ∈ ((es.h.book s).getD {}).fsTrans) :
    ShiftedActiveInv l t { es with h := h' } σ' := by
  have hhon_eq : honOpt t h' = honOpt t es.h := by simp [honOpt, hca]
  exact
    { abort_false := hact.abort_false, win_false := hact.win_false, st_id := hact.st_id,
      st_tcur := hact.st_tcur, tL_mem := hact.tL_mem, leaks_ok := hact.leaks_ok, trans_hdr := hact.trans_hdr,
      cache_pre := fun hep => by rw [hca]; exact hact.cache_pre hep,
      cache_t_some := fun _ _ _ _ hc => hact.cache_t_some _ _ _ _ (hca ▸ hc),
      cache_other_none := fun t0 hne _ _ _ _ hc => hact.cache_other_none t0 hne _ _ _ _ (hca ▸ hc),
      vS_inr := fun Q sIdx hv => by rw [hhon_eq]; exact hact.vS_inr Q sIdx hv,
      sender_at_t := fun hep => by
        rcases hact.sender_at_t hep with ⟨sIdx, hh, hv, hi⟩
        exact ⟨sIdx, hhon_eq.trans hh, hv, hi.trans (hcnt sIdx).symm⟩,
      sender_cka_at_t := fun hep => by rw [hca]; exact hact.sender_cka_at_t hep,
      trans_t_hdr := fun r hr hs he => by rw [hca]; exact hact.trans_t_hdr r hr hs he,
      vR_target := fun Q rsv hv => by rw [hhon_eq]; exact hact.vR_target Q rsv hv,
      vR_other := hact.vR_other,
      non_hon_empty := fun sIdx hh => ⟨(hcnt sIdx).trans (hact.non_hon_empty sIdx (hhon_eq ▸ hh)).1, hnh sIdx (hhon_eq ▸ hh)⟩,
      hon_book := fun sIdx hh => by
        have hh₀ := hhon_eq ▸ hh
        exact ⟨fun cnt hdr₀ e₀ hm => (hact.hon_book sIdx hh₀).1 cnt hdr₀ e₀ (hsub sIdx hh₀ cnt hdr₀ e₀ hm),
          fun r hr hs he => let ⟨h1, h2⟩ := (hact.hon_book sIdx hh₀).2 r hr hs he
            ⟨h1, Nat.le_trans h2 (Nat.le_of_eq (hcnt sIdx).symm)⟩⟩,
      router_last := hlast,
      router_corr := fun sIdx c₀ hc => by
        rcases hcorr sIdx c₀ hc with ⟨hh, hle, htL, hcp⟩
        exact ⟨hhon_eq.trans hh, Nat.le_trans hle (Nat.le_of_eq (hcnt sIdx).symm), htL, hcp⟩ }

variable (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
  (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
  (Δcka l t : ℕ) (authH : Bool)

private theorem fsRecv_hooksFSMulti_main_step (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (es : ShiftedEState Γ Pt RSt I ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) (hact : ShiftedActiveInv l t es σ)
    (P : Party) (t0 : ℕ) (rsv : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
    (hdr : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (rec : Option (Record (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (h_sIdx_hon : ∀ sIdx, rsv = .inr sIdx → t0 = t ∧ P = Party.receiverOf t ∧
      (honOpt t es.h = some sIdx ∨ healedBy es.g.tL (2 + Δcka) t = true))
    (h_forged_not_trans : rec = none → (es.g.inTransit P.other (hdr, e)).isSome = false)
    (h₁ : ShiftedHState Pt RSt I) (hca₁ : h₁.cache = es.h.cache) (hbk₁ : h₁.book = es.h.book) :
    PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ)
      (fun p σ' => p.1 ≠ none →
        p.2.cache = es.h.cache ∧
        (∀ sIdx, sessLastIdx σ' sIdx = ((p.2.book sIdx).getD {}).fsCount) ∧
        (∀ sIdx, ((p.2.book sIdx).getD {}).fsCount = ((es.h.book sIdx).getD {}).fsCount) ∧
        (∀ sIdx c₀, sessCorrAt σ' sIdx = some c₀ → CorrInv t es.g es.h sIdx c₀) ∧
        (∀ sIdx, honOpt t es.h ≠ some sIdx → ((p.2.book sIdx).getD {}).fsTrans = []) ∧
        (p.1 = some none → ∀ sIdx, ((p.2.book sIdx).getD {}).fsTrans = ((es.h.book sIdx).getD {}).fsTrans) ∧
        (∀ rsv' i' m', p.1 = some (some (rsv', i', m')) →
          (∀ rs, rsv = .inl rs → ∃ rs', rsv' = .inl rs' ∧ p.2.book = es.h.book) ∧
          (∀ sIdx, rsv = .inr sIdx → rsv' = .inr sIdx ∧ honOpt t es.h = some sIdx ∧ i' = e.1 ∧
            (∀ cnt hdr₀ e₀, (cnt, hdr₀, e₀) ∈ ((p.2.book sIdx).getD {}).fsTrans →
              cnt ≠ i' ∧ (cnt, hdr₀, e₀) ∈ ((es.h.book sIdx).getD {}).fsTrans) ∧
            (∀ sIdx', sIdx' ≠ sIdx → ((p.2.book sIdx').getD {}).fsTrans = ((es.h.book sIdx').getD {}).fsTrans) ∧
            (rec = none → ∃ c₀, sessCorrAt σ' sIdx = some c₀ ∧ c₀ < i'))))
      (((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
        ⟨authH, some (l - 1), t⟩ false false).fsRecv es.g P t0 rsv hdr e rec).run h₁) := by
  dsimp only [hooksFSMulti]
  cases rsv with
  | inl rs =>
    refine PubMainRel.pure (Pt := Pt) fun σ₀ hσ₀ _ => ?_; subst σ₀
    refine ⟨hca₁, fun s => by rw [hbk₁]; exact hact.router_last s, fun _ => by rw [hbk₁], hact.router_corr,
      fun s hh => by rw [hbk₁]; exact (hact.non_hon_empty s hh).2, fun _ _ => by rw [hbk₁],
      fun rsv' i' m' hEq => ⟨fun _ _ => ?_, fun _ h2 => nomatch h2⟩⟩
    cases hfs : (ShiftedFS Pt C ℓ encT idOf).receive rs hdr e with
    | none => simp [hfs] at hEq
    | some o => simp only [hfs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq; exact ⟨o.1, hEq.1.symm, hbk₁⟩
  | inr sIdx =>
    rcases h_sIdx_hon sIdx rfl with ⟨ht0_eq, hPR, hhon_or_heal⟩; subst t0
    intro rc σ₀ hσ₀ z hz hne_none; subst σ₀
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hz; dsimp only at hz
    have hAccGoal : ∀ {h_m : ShiftedHState Pt RSt I} {σ₁ : ℕ → Option (IdealHSt Pt ℓ)} {i' filtKey : ℕ}
        {m_out : LibsignalMsgPublicPart × Plain ℓ}
        (hca_m : h_m.cache = es.h.cache)
        (hcnt_m : ∀ s, ((h_m.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount)
        (htr_m : ∀ s, ((h_m.book s).getD {}).fsTrans = ((es.h.book s).getD {}).fsTrans)
        (hlast_1 : ∀ s, sessLastIdx σ₁ s = ((es.h.book s).getD {}).fsCount)
        (hcorr_1 : ∀ s c₀, sessCorrAt σ₁ s = some c₀ → CorrInv t es.g es.h s c₀)
        (hhon : honOpt t es.h = some sIdx) (hi' : i' = e.1) (hfk : filtKey = i')
        (hforged : rec = none → ∃ c₀, sessCorrAt σ₁ sIdx = some c₀ ∧ c₀ < i'),
        let b_cur := (h_m.book sIdx).getD {}
        let h_upd : ShiftedHState Pt RSt I :=
          { h_m with book := Function.update h_m.book sIdx (some { b_cur with fsTrans := b_cur.fsTrans.filter (·.1 != filtKey) }) }
        h_upd.cache = es.h.cache ∧
        (∀ s, sessLastIdx σ₁ s = ((h_upd.book s).getD {}).fsCount) ∧
        (∀ s, ((h_upd.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount) ∧
        (∀ s c₀, sessCorrAt σ₁ s = some c₀ → CorrInv t es.g es.h s c₀) ∧
        (∀ s, honOpt t es.h ≠ some s → ((h_upd.book s).getD {}).fsTrans = []) ∧
        (some (some ((Sum.inr sIdx : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ), i', m_out)) = some none →
          ∀ s, ((h_upd.book s).getD {}).fsTrans = ((es.h.book s).getD {}).fsTrans) ∧
        (∀ rsv' i₀ m₀, some (some ((Sum.inr sIdx : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ), i', m_out)) = some (some (rsv', i₀, m₀)) →
          (∀ rs, (Sum.inr sIdx : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) = .inl rs →
            ∃ rs', rsv' = .inl rs' ∧ h_upd.book = es.h.book) ∧
          (∀ s, (Sum.inr sIdx : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) = .inr s →
            rsv' = .inr s ∧ honOpt t es.h = some s ∧ i₀ = e.1 ∧
            (∀ cnt hdr₀ e₀, (cnt, hdr₀, e₀) ∈ ((h_upd.book s).getD {}).fsTrans →
              cnt ≠ i₀ ∧ (cnt, hdr₀, e₀) ∈ ((es.h.book s).getD {}).fsTrans) ∧
            (∀ s', s' ≠ s → ((h_upd.book s').getD {}).fsTrans = ((es.h.book s').getD {}).fsTrans) ∧
            (rec = none → ∃ c₀, sessCorrAt σ₁ s = some c₀ ∧ c₀ < i₀))) := by
      intro h_m σ₁ i' filtKey m_out hca_m hcnt_m htr_m hlast_1 hcorr_1 hhon hi' hfk hforged b_cur h_upd
      have hbook_cnt : ∀ s, ((h_upd.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount := fun s => by
        by_cases hs : s = sIdx
        · subst s; simp [h_upd, b_cur, Function.update_self, hcnt_m]
        · simp [h_upd, Function.update_of_ne hs, hcnt_m]
      refine ⟨hca_m, fun s => (hlast_1 s).trans (hbook_cnt s).symm, hbook_cnt, hcorr_1,
        fun s hne => by
          have hs : s ≠ sIdx := fun h => hne (h ▸ hhon)
          simp [h_upd, Function.update_of_ne hs, htr_m, (hact.non_hon_empty s hne).2],
        fun h => (by cases h), fun rsv' i₀ m₀ hEq => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      refine ⟨fun _ h => (nomatch h), fun s hs => ?_⟩; injection hs with hs'; subst hs'
      refine ⟨rfl, hhon, hi', fun cnt hdr₀ e₀ hm => ?_,
        fun s' hs' => by simp [h_upd, Function.update_of_ne hs', htr_m], hforged⟩
      simp only [h_upd, Function.update_self, Option.getD_some, b_cur, htr_m, List.mem_filter, bne_iff_ne] at hm
      exact ⟨hfk ▸ hm.2, hm.1⟩
    generalize hm : List.find? _ ((h₁.book sIdx).getD {}).fsTrans = mf at hz
    cases mf with
    | some x =>
      have hx_mem : x ∈ ((es.h.book sIdx).getD {}).fsTrans ∧ x.2 = (hdr, e) := by
        rw [hbk₁] at hm; exact ⟨List.mem_of_find?_eq_some hm, by simpa [beq_iff_eq] using List.find?_some hm⟩
      have hhon : honOpt t es.h = some sIdx := by
        by_contra hne; rw [(hact.non_hon_empty sIdx hne).2] at hx_mem; exact nomatch hx_mem.1
      have hrec_some : rec ≠ none := fun hnone => by
        have hnot := h_forged_not_trans hnone
        rcases (hact.hon_book sIdx hhon).1 x.1 x.2.1 x.2.2 hx_mem.1 with ⟨_, r, hr, hpos, hct⟩
        have hit : (es.g.inTransit P.other (hdr, e)).isSome = true := by
          unfold GameState.inTransit; rw [List.find?_isSome]
          exact ⟨r, hr, by simp [hPR, other_receiverOf, hpos, hct.trans hx_mem.2]⟩
        rw [hit] at hnot; exact nomatch hnot
      have hx_cnt : x.1 = e.1 :=
        ((hact.hon_book sIdx hhon).1 x.1 x.2.1 x.2.2 hx_mem.1).1.trans (congrArg Prod.fst (congrArg Prod.snd hx_mem.2))
      simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_pure, pure_bind, Bool.not_true, Option.isSome_some, StateT.run_bind, runPubIdeal, simulateQ_bind] at hz
      rw [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨v, hv, hzv⟩
      erw [liftFSMulti_run_query_eq (ℓ := ℓ) sIdx (.inl (.inr (hdr, e))) h₁] at hv
      rcases pubQuery_deliver_main C ℓ encT idOf N sIdx hdr e h₁ rc σ hv with ⟨hhv, hdl⟩
      rcases v with ⟨⟨⟨res, h₁'⟩, rc₁⟩, σ₁⟩; dsimp only at hhv hdl hzv; subst h₁'
      have ⟨hlast_1, hcorr_eq⟩ : (∀ s, sessLastIdx σ₁ s = ((es.h.book s).getD {}).fsCount) ∧
          (∀ s, sessCorrAt σ₁ s = sessCorrAt σ s) := by
        rcases hdl with ⟨_, rfl⟩ | ⟨st', rfl, hlast, hcorr, _⟩
        · exact ⟨hact.router_last, fun _ => rfl⟩
        · exact let ⟨hl, hc⟩ := router_update_sync hlast hcorr; ⟨fun s => (hl s).trans (hact.router_last s), hc⟩
      have hcorr_1 : ∀ s c₀, sessCorrAt σ₁ s = some c₀ → CorrInv t es.g es.h s c₀ :=
        fun s c₀ hc => hact.router_corr s c₀ ((hcorr_eq s).symm.trans hc)
      rcases res with _ | (_ | ⟨i', mo'⟩)
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv
        subst hzv; exact absurd rfl hne_none
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv; subst hzv
        exact ⟨hca₁, fun s => by rw [hbk₁]; exact hlast_1 s, fun _ => by rw [hbk₁], hcorr_1,
          fun s hh => by rw [hbk₁]; exact (hact.non_hon_empty s hh).2, fun _ _ => by rw [hbk₁],
          fun _ _ _ h => (by cases h)⟩
      · have hi' : i' = e.1 := by
          rcases hdl with ⟨hnone, _⟩ | ⟨_, _, _, _, hacc⟩
          · exact nomatch hnone
          · exact hacc i' mo' rfl
        simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Option.map_some, Option.getD_some, StateT.run_modify] at hzv
        cases mo' <;> cases rec
        all_goals
          simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv
          subst hzv; dsimp only
        · exact absurd rfl hne_none
        all_goals
          exact hAccGoal hca₁ (fun _ => by rw [hbk₁]) (fun _ => by rw [hbk₁]) hlast_1 hcorr_1 hhon hi'
            (hx_cnt.trans hi'.symm) (fun h => absurd h hrec_some)
    | none =>
      let rxTail : _root_.CryptoGames.SM.Engine.HM (ShiftedFSMultiSpec Pt ℓ) (ShiftedHState Pt RSt I)
          (Option (Option ((RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) × ℕ × (LibsignalMsgPublicPart × Plain ℓ)))) := do
        match ← liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.injectQuery hdr e) with
        | none => pure none
        | some .rejected => pure (some none)
        | some (.accepted i mo') => do
          let s1 ← get
          if (false && true && !((s1.book sIdx).getD {}).sCorr && decide (((s1.book sIdx).getD {}).fsCount < i)) then do
            modify (fun (s : ShiftedHState Pt RSt I) => ({ s with lfWin := true } : ShiftedHState Pt RSt I)); pure none
          else do
            modify (fun (s : ShiftedHState Pt RSt I) =>
              let b := (s.book sIdx).getD {}
              ({ s with book := Function.update s.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != i) }) } :
                ShiftedHState Pt RSt I))
            match mo', rec with
            | some m, _ => pure (some (some (.inr sIdx, i, m)))
            | none, some r => pure (some (some (.inr sIdx, i, r.msg)))
            | none, none => pure none
      have hAfterOk : ∃ (h_m : ShiftedHState Pt RSt I) (rc_m : ℕ → Bool) (σ_m : ℕ → Option (IdealHSt Pt ℓ)),
          (h_m.cache = es.h.cache ∧
            (∀ s, ((h_m.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount) ∧
            (∀ s, ((h_m.book s).getD {}).fsTrans = ((es.h.book s).getD {}).fsTrans) ∧
            (∀ s, sessLastIdx σ_m s = ((es.h.book s).getD {}).fsCount) ∧
            (∀ s c₀, sessCorrAt σ_m s = some c₀ → CorrInv t es.g es.h s c₀)) ∧
          z ∈ support (runPubIdeal C ℓ encT idOf N false (rxTail.run h_m) rc_m σ_m) := by
        simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          Option.map_none, Option.getD_none] at hz
        by_cases hcond : (!healedBy es.g.tL (2 + Δcka) t && !((h₁.book sIdx).getD {}).sCorr) = true
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_bind, StateT.run_bind] at hz
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          have hhon_s : honOpt t es.h = some sIdx := hhon_or_heal.elim id (fun hh => by rw [hcond.1] at hh; exact nomatch hh)
          have htL_ge := tL_ge_of_not_healedBy hAdm hact.tL_mem hact.leaks_ok hcond.1
          rw [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨v₀, hv₀, hzv₀⟩
          erw [liftFSMulti_run_query_eq (ℓ := ℓ) sIdx (.inl (.inl (.inl (.inr ())))) h₁] at hv₀
          rcases pubQuery_corruptSender_main C ℓ encT idOf N sIdx h₁ rc σ hv₀ with ⟨hhv₀, st', hσ_eq, hlast_st', hcr_cases⟩
          rcases v₀ with ⟨⟨⟨res₀, h_a⟩, rc₁⟩, σ_m⟩; dsimp only at hhv₀ hσ_eq hlast_st' hcr_cases hzv₀; subst h_a σ_m
          cases res₀ with
          | none =>
            simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hzv₀; subst hzv₀; exact absurd rfl hne_none
          | some _ =>
            rcases hcr_cases with ⟨hnone, _⟩ | ⟨_, _, hcorr_st'⟩
            · exact nomatch hnone
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hzv₀
            let b_corr : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) := { ((h₁.book sIdx).getD {}) with sCorr := true }
            let h_corr : ShiftedHState Pt RSt I := { h₁ with book := Function.update h₁.book sIdx (some b_corr) }
            refine ⟨h_corr, rc₁, Function.update σ sIdx (some st'), ⟨hca₁,
              fun s => by by_cases hs : s = sIdx <;> simp [h_corr, b_corr, hbk₁, *],
              fun s => by by_cases hs : s = sIdx <;> simp [h_corr, b_corr, hbk₁, *],
              fun s => by
                by_cases hs : s = sIdx
                · subst s; simp only [sessLastIdx, Function.update_self]; exact hlast_st'.trans (hact.router_last _)
                · simp only [sessLastIdx, Function.update_of_ne hs]; exact hact.router_last _,
              fun s c₀ hc => ?_⟩, ?_⟩
            · by_cases hs : s = sIdx
              · subst s; simp only [sessCorrAt, Function.update_self] at hc; rw [hcorr_st', Option.some.injEq] at hc
                cases hc_old : sessCorrAt σ sIdx with
                | some c_old => rw [hc_old, Option.getD_some] at hc; subst hc; exact hact.router_corr sIdx c_old hc_old
                | none =>
                  rw [hc_old, Option.getD_none, hact.router_last sIdx] at hc; subst hc
                  exact ⟨hhon_s, le_rfl, htL_ge, fun r hr hrs hre hlt =>
                    by have := ((hact.hon_book sIdx hhon_s).2 r hr hrs hre).2; omega⟩
              · simp only [sessCorrAt, Function.update_of_ne hs] at hc; exact hact.router_corr s c₀ hc
            · suffices h_eq : rxTail.run h_corr = _ by dsimp only [runPubIdeal]; rw [h_eq]; exact hzv₀
              dsimp only [rxTail]; rw [StateT.run_bind]; congr 1; funext p
              rcases p.1 with _ | (_ | ⟨i, mo'⟩)
              · rfl
              · rfl
              · cases mo' <;> cases rec <;> rfl
        · simp only [Bool.not_eq_true _ |>.mp hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
            StateT.run_pure, pure_bind] at hz
          refine ⟨h₁, rc, σ, ⟨hca₁, fun _ => by rw [hbk₁], fun _ => by rw [hbk₁], hact.router_last, hact.router_corr⟩, ?_⟩
          suffices h_eq : rxTail = _ by rw [h_eq]; exact hz
          dsimp only [rxTail]; congr 1; funext res
          rcases res with _ | (_ | ⟨i, mo'⟩)
          · rfl
          · rfl
          · cases mo' <;> cases rec <;> rfl
      rcases hAfterOk with ⟨h_m, rc_m, σ_m, ⟨hca_m, hcnt_m, htr_m, hlast_m, hcorr_m⟩, hzv_ok⟩
      dsimp only [rxTail] at hzv_ok; simp only [runPubIdeal, simulateQ_bind, StateT.run_bind] at hzv_ok
      rw [MonadAttach.mem_support_bind] at hzv_ok; rcases hzv_ok with ⟨v, hv, hzv⟩
      erw [liftFSMulti_run_query_eq (ℓ := ℓ) sIdx (.inr (hdr, e)) h_m] at hv
      rcases pubQuery_inject_main C ℓ encT idOf N sIdx hdr e h_m rc_m σ_m hv with ⟨hhv, hij⟩
      rcases v with ⟨⟨⟨res, h₁'⟩, rc₁⟩, σ₁⟩; dsimp only at hhv hij hzv; subst h₁'
      have ⟨hlast_1, hcorr_eq⟩ : (∀ s, sessLastIdx σ₁ s = ((es.h.book s).getD {}).fsCount) ∧
          (∀ s, sessCorrAt σ₁ s = sessCorrAt σ_m s) := by
        rcases hij with ⟨_, rfl⟩ | ⟨st', rfl, hlast, hcorr, _⟩
        · exact ⟨hlast_m, fun _ => rfl⟩
        · exact let ⟨hl, hc⟩ := router_update_sync hlast hcorr; ⟨fun s => (hl s).trans (hlast_m s), hc⟩
      have hcorr_1 : ∀ s c₀, sessCorrAt σ₁ s = some c₀ → CorrInv t es.g es.h s c₀ :=
        fun s c₀ hc => hcorr_m s c₀ ((hcorr_eq s).symm.trans hc)
      rcases res with _ | (_ | ⟨i', mo'⟩)
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv
        subst hzv; exact absurd rfl hne_none
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv; subst hzv
        exact ⟨hca_m, fun s => by rw [hcnt_m]; exact hlast_1 s, hcnt_m, hcorr_1,
          fun s hh => (htr_m s).trans (hact.non_hon_empty s hh).2, fun _ => htr_m, fun _ _ _ h => (by cases h)⟩
      · have ⟨hi'_eq, c₀, hc₀_m, hlt⟩ : i' = e.1 ∧ ∃ c₀, sessCorrAt σ_m sIdx = some c₀ ∧ c₀ < i' := by
          rcases hij with ⟨hnotacc, _⟩ | ⟨_, _, _, _, hacc⟩
          · exact False.elim (hnotacc i' mo' rfl)
          · exact hacc i' mo' rfl
        have hc₀ : sessCorrAt σ₁ sIdx = some c₀ := (hcorr_eq sIdx).trans hc₀_m
        have hhon : honOpt t es.h = some sIdx := (hcorr_m sIdx c₀ hc₀_m).1
        simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Option.map_none, Option.getD_none, StateT.run_modify] at hzv
        cases mo' <;> cases rec
        all_goals
          simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv
          subst hzv; dsimp only
        · exact absurd rfl hne_none
        all_goals
          exact hAccGoal hca_m hcnt_m htr_m hlast_1 hcorr_1 hhon hi'_eq rfl (fun _ => ⟨c₀, hc₀, hlt⟩)

private theorem vRecv_hooksFSMulti_main_step (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (es : ShiftedEState Γ Pt RSt I ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) (hact : ShiftedActiveInv l t es σ)
    (P : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (rec : Option (Record (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (h_rogue_guard : c.1.1 = es.g.epoch P + 1 → c.1.1 = t → P.sendsIn t = false →
      (∃ r ∈ es.g.trans, r.pos.sender = P.other ∧ r.ct.1 = c.1 ∧ r.pos.epoch = t) ∨ es.g.safeInj 2 = true)
    (h_forged_not_trans : rec = none → (es.g.inTransit P.other (c.1, c.2)).isSome = false) :
    PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ)
      (fun p σ' =>
        (p.1 = some none → ShiftedActiveInv l t { es with h := p.2 } σ') ∧
        (∀ st' t' i' m', p.1 = some (some (st', t', i', m')) →
          t' = c.1.1 ∧ P.sendsIn t' = false ∧ t' ≤ es.g.epoch P + 1 ∧
          st'.id = P ∧ st'.tcur = max (es.g.epoch P) t' ∧
          st'.curCkaMsg = (es.g.st P).curCkaMsg ∧ st'.vS = (es.g.st P).vS ∧
          p.2.cache = es.h.cache ∧
          (∀ s, sessLastIdx σ' s = ((p.2.book s).getD {}).fsCount) ∧
          (∀ s, ((p.2.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount) ∧
          (∀ sIdx c₀, sessCorrAt σ' sIdx = some c₀ → CorrInv t es.g es.h sIdx c₀) ∧
          (∀ s, honOpt t es.h ≠ some s → ((p.2.book s).getD {}).fsTrans = []) ∧
          (∀ rsv0, st'.vR t = some rsv0 → ∃ sIdx, rsv0 = .inr sIdx ∧ honOpt t es.h = some sIdx) ∧
          (∀ t0 rsv0, t0 ≠ t → st'.vR t0 = some rsv0 → ∃ rs, rsv0 = .inl rs) ∧
          (∀ sIdx, honOpt t es.h = some sIdx → ∀ cnt hdr₀ e₀,
            (cnt, hdr₀, e₀) ∈ ((p.2.book sIdx).getD {}).fsTrans → (cnt, hdr₀, e₀) ∈ ((es.h.book sIdx).getD {}).fsTrans) ∧
          (t' = t → P = Party.receiverOf t ∧ i' = c.2.1 ∧ (∃ sIdx, honOpt t es.h = some sIdx) ∧
            (∀ sIdx, honOpt t es.h = some sIdx → ∀ cnt hdr₀ e₀,
              (cnt, hdr₀, e₀) ∈ ((p.2.book sIdx).getD {}).fsTrans → cnt ≠ i') ∧
            (rec = none → ∃ sIdx c₀, honOpt t es.h = some sIdx ∧ sessCorrAt σ' sIdx = some c₀ ∧ c₀ < i'))))
      ((vRecv (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
        ⟨authH, some (l - 1), t⟩ false false) es.g P (es.g.st P) c rec).run es.h) := by
  by_cases hbad : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true
  · unfold vRecv; rw [hact.st_id P, hact.st_tcur P]; simp only [hbad, ↓reduceIte, StateT.run_pure]
    refine PubMainRel.pure (Pt := Pt) fun σ₀ hσ₀ => ?_; subst σ₀
    exact ⟨fun _ => shiftedActiveInv_of_book_shrink ℓ hact es.h rfl hact.router_last (fun _ => rfl)
      hact.router_corr (fun s hh => (hact.non_hon_empty s hh).2) (fun _ _ _ _ _ hm => hm), fun _ _ _ _ h => nomatch h⟩
  · have hbad_f : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = false := Bool.not_eq_true _ |>.mp hbad
    let hk := hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false
    let step1 : _root_.CryptoGames.SM.Engine.HM (ShiftedFSMultiSpec Pt ℓ) (ShiftedHState Pt RSt I)
        (Option (Option (ShiftedVP Γ Pt RSt))) :=
      if c.1.1 = es.g.epoch P + 1 then
        match c.1.2 with
        | none => pure (some none)
        | some Tn => do
          match ← hk.startRecv es.g P c.1.1 (es.g.st P).γ (es.g.st P).root Tn with
          | none => pure none | some none => pure (some none)
          | some (some (γ', σ', rs)) =>
            pure (some (some { (es.g.st P) with tcur := c.1.1, γ := γ', root := σ', vR := Function.update (es.g.st P).vR c.1.1 (some rs) }))
      else pure (some (some (es.g.st P)))
    let step2 : Option (Option (ShiftedVP Γ Pt RSt)) →
        _root_.CryptoGames.SM.Engine.HM (ShiftedFSMultiSpec Pt ℓ) (ShiftedHState Pt RSt I)
          (Option (Option (ShiftedVP Γ Pt RSt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ)))) := fun s₁? =>
      match s₁? with
      | none => pure none | some none => pure (some none)
      | some (some s₁) => match s₁.vR c.1.1 with
        | none => pure (some none)
        | some v => do
          match ← hk.fsRecv es.g P c.1.1 v c.1 c.2 rec with
          | none => pure none | some none => pure (some none)
          | some (some (v', i, m)) =>
            pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))
    have hvRecvEq : (vRecv hk es.g P (es.g.st P) c rec).run es.h = (step1.run es.h >>= fun p => (step2 p.1).run p.2) := by
      unfold vRecv; dsimp only [step1, step2]; rw [hact.st_id P, hact.st_tcur P]; simp only [hbad_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hnew : c.1.1 = es.g.epoch P + 1
      · simp only [hnew, ↓reduceIte]
        cases c.1.2 with
        | none => simp [StateT.run_pure, StateT.run_bind, pure_bind]
        | some Tn =>
          simp only [StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc]
          refine bind_congr fun ⟨x, _⟩ => ?_
          rcases x with _ | ⟨_ | ⟨γ', σ', rs⟩⟩
          · simp [StateT.run_pure, pure_bind]
          · simp [StateT.run_pure, pure_bind]
          · simp only [StateT.run_pure, pure_bind, Function.update_self, StateT.run_bind, bind_assoc]
            exact bind_congr fun ⟨y, _⟩ => by rcases y with _ | ⟨_ | ⟨_, _, _⟩⟩ <;> simp [StateT.run_pure]
      · simp only [hnew, ↓reduceIte, StateT.run_pure, pure_bind]
        cases (es.g.st P).vR c.1.1 with
        | none => simp [StateT.run_pure]
        | some v =>
          simp only [StateT.run_bind, bind_assoc]
          exact bind_congr fun ⟨y, _⟩ => by rcases y with _ | ⟨_ | ⟨_, _, _⟩⟩ <;> simp [StateT.run_pure]
    change PubMainRel C ℓ encT idOf N _ _ ((vRecv hk es.g P (es.g.st P) c rec).run es.h); rw [hvRecvEq]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hbad_f; rcases hbad_f with ⟨hnsend, hle_ep⟩
    let Step1Post (p₁ : Option (Option (ShiftedVP Γ Pt RSt)) × ShiftedHState Pt RSt I)
        (σ₁ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
      σ₁ = σ ∧ p₁.2.cache = es.h.cache ∧ p₁.2.book = es.h.book ∧
      ∀ s₁, p₁.1 = some (some s₁) →
        s₁.id = P ∧ s₁.tcur = max (es.g.epoch P) c.1.1 ∧ s₁.curCkaMsg = (es.g.st P).curCkaMsg ∧ s₁.vS = (es.g.st P).vS ∧
        (∀ t0, t0 ≠ c.1.1 → s₁.vR t0 = (es.g.st P).vR t0) ∧
        (c.1.1 = t → ∀ rsv, s₁.vR t = some rsv → ∃ sIdx, rsv = .inr sIdx ∧ (honOpt t es.h = some sIdx ∨ healedBy es.g.tL (2 + Δcka) t = true)) ∧
        (c.1.1 ≠ t → ∀ rsv, s₁.vR c.1.1 = some rsv → ∃ rs, rsv = .inl rs)
    have hStep1 : PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ) Step1Post (step1.run es.h) := by
      dsimp only [step1, hk]; split_ifs with hnew
      · cases hc2 : c.1.2 with
        | none => exact PubMainRel.pure fun _ hσ₀ => ⟨hσ₀, rfl, rfl, fun _ h => nomatch h⟩
        | some Tn =>
          have hRogue : (c.1.1 = t → ∀ Tc σc k sIdx, es.h.cache t = some (Tc, σc, k, some sIdx) → Tc ≠ Tn) →
              PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ) Step1Post
                (do
                  let p ← StateT.run (if false = true then pure (some none)
                    else if (authH && decide (c.1.1 = t)) = true then
                      if ((some (l - 1)).isSome && decide (t = ({ auth := authH, tL := some (l - 1), tStar := t } : Mode).tH)) = true then pure none
                      else do
                        let _ ← lookupMultiF (cka.receive (es.g.st P).γ Tn).2
                        let sIdx ← regSessMulti (cka.receive (es.g.st P).γ Tn).2
                        pure (some (some ((cka.receive (es.g.st P).γ Tn).1, (prng.up (es.g.st P).root (cka.receive (es.g.st P).γ Tn).2).1, Sum.inr sIdx)))
                    else pure (some none) : _root_.CryptoGames.SM.Engine.HM (ShiftedFSMultiSpec Pt ℓ) (ShiftedHState Pt RSt I) _) es.h
                  StateT.run (match p.1 with
                  | none => pure none | some none => pure (some none)
                  | some (some (γ', σ', rs)) =>
                    pure (some (some
                      { (es.g.st P) with
                        tcur := c.1.1
                        γ := γ'
                        root := σ'
                        vR := Function.update (es.g.st P).vR c.1.1 (some rs) }))) p.2) := by
            intro hno_match
            by_cases hct_eq : authH = true ∧ c.1.1 = t
            · rcases hct_eq with ⟨hauth, hct_eq⟩
              simp only [hauth, Bool.false_eq_true, decide_eq_true hct_eq, Bool.and_true, ↓reduceIte]
              split_ifs
              · simp only [StateT.run_pure, pure_bind]; exact PubMainRel.pure fun _ hσ₀ => ⟨hσ₀, rfl, rfl, fun _ h => nomatch h⟩
              · simp only [StateT.run_bind, bind_assoc]
                refine (lookupMultiF_main_preserves C ℓ encT idOf N _ es.h).bind fun ⟨_, h_a⟩ =>
                  (regSessMulti_main_preserves C ℓ encT idOf N _ h_a).bind fun ⟨sIdx, _⟩ => ?_
                simp only [StateT.run_pure, pure_bind]
                refine PubMainRel.pure fun _ ⟨hca_b, hbk_b, hca_a, hbk_a, hσ₀⟩ =>
                  ⟨hσ₀, hca_b.trans hca_a, hbk_b.trans hbk_a, fun s₁ hs₁ => ?_⟩
                injection hs₁ with hs₁'; injection hs₁' with hs₁''; subst hs₁''
                refine ⟨hact.st_id P, by dsimp only; omega, rfl, rfl, fun _ hne => Function.update_of_ne hne _ _,
                  fun ht rsv hrsv => ?_, fun hnt => absurd hct_eq hnt⟩
                simp only [ht, Function.update_self, Option.some.injEq] at hrsv
                refine ⟨sIdx, hrsv.symm, Or.inr ?_⟩
                rcases h_rogue_guard hnew ht (ht ▸ hnsend) with ⟨r, hr_mem, hr_send, hr_ct1, hr_ep⟩ | hsafe2
                · have hPR_t : P = Party.receiverOf t := eq_receiverOf_of_sendsIn_false (ht ▸ hnsend)
                  have hrs_t : r.pos.sender = Party.senderOf t := by rw [hr_send, hPR_t, other_receiverOf]
                  rcases hact.trans_t_hdr r hr_mem hrs_t hr_ep with ⟨Tc, σc, k, sIdx₀, hca_t, hr_hdr⟩
                  have hTn : Tc = Tn := by
                    have h2 := congrArg Prod.snd (hr_ct1.symm.trans hr_hdr); rw [hc2] at h2; exact (Option.some.inj h2).symm
                  exact absurd hTn (hno_match ht Tc σc k sIdx₀ hca_t)
                · exact healedBy_of_safeInj_two hAdm hact.tL_mem hact.leaks_ok (hnew.symm.trans ht) hsafe2
            · have hcond : (authH && decide (c.1.1 = t)) = false := by
                cases hauth : authH
                · simp
                · have hne : c.1.1 ≠ t := fun ht => hct_eq ⟨hauth, ht⟩
                  simp [hne]
              simp only [Bool.false_eq_true, hcond, ↓reduceIte, StateT.run_pure, pure_bind]
              exact PubMainRel.pure fun _ hσ₀ => ⟨hσ₀, rfl, rfl, fun _ h => nomatch h⟩
          dsimp only [hooksFSMulti]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
          cases hca0 : es.h.cache c.1.1 with
          | none =>
            exact hRogue fun ht _ _ _ _ hca_t => by rw [ht, hca_t] at hca0; exact nomatch hca0
          | some q =>
            rcases q with ⟨Tc, σc, k, optIdx⟩
            by_cases hTc : Tc = Tn
            · simp only [hTc, ↓reduceIte, StateT.run_pure, pure_bind]
              refine PubMainRel.pure fun _ hσ₀ => ⟨hσ₀, rfl, rfl, fun s₁ hs₁ => ?_⟩
              injection hs₁ with hs₁'; injection hs₁' with hs₁''; subst hs₁''
              refine ⟨hact.st_id P, by dsimp only; omega, rfl, rfl, fun _ hne => Function.update_of_ne hne _ _,
                fun ht rsv hrsv => ?_, fun hnt rsv hrsv => ?_⟩
              · subst ht; rcases hact.cache_t_some Tc σc k optIdx hca0 with ⟨sIdx, rfl⟩
                simp only [Function.update_self, Option.some.injEq] at hrsv
                exact ⟨sIdx, hrsv.symm, Or.inl (by simp [honOpt, hca0])⟩
              · have hopt := hact.cache_other_none c.1.1 hnt Tc σc k optIdx hca0; subst hopt
                simp only [Function.update_self, Option.some.injEq] at hrsv; exact ⟨_, hrsv.symm⟩
            · simp only [hTc, ↓reduceIte]
              exact hRogue fun ht Tc' σc' k' sIdx' hca_t => by
                rw [ht, hca_t] at hca0; injection hca0 with hq; exact (Prod.mk.inj hq).1 ▸ hTc
      · refine PubMainRel.pure fun _ hσ₀ => ⟨hσ₀, rfl, rfl, fun s₁ hs₁ => ?_⟩
        injection hs₁ with hs₁'; injection hs₁' with hs₁''; subst hs₁''
        exact ⟨hact.st_id P, by rw [hact.st_tcur P]; omega, rfl, rfl, fun _ _ => rfl,
          fun ht rsv hrsv => by subst ht; rcases hact.vR_target P rsv hrsv with ⟨sIdx, rfl, hh⟩; exact ⟨sIdx, rfl, Or.inl hh⟩,
          fun hnt rsv hrsv => hact.vR_other P c.1.1 rsv hnt hrsv⟩
    refine hStep1.bind fun ⟨s₁?, h₁⟩ => ?_; dsimp only [step2, hk]
    rcases s₁? with _ | (_ | s₁)
    · exact PubMainRel.pure fun _ _ => ⟨fun h => (nomatch h), fun _ _ _ _ h => nomatch h⟩
    · refine PubMainRel.pure fun σ₁ ⟨hσ₁, hca₁, hbk₁, _⟩ => ?_; subst σ₁
      exact ⟨fun _ => shiftedActiveInv_of_book_shrink ℓ hact h₁ hca₁ (fun s => by rw [hbk₁]; exact hact.router_last s)
        (fun _ => by rw [hbk₁]) hact.router_corr (fun s hh => by rw [hbk₁]; exact (hact.non_hon_empty s hh).2)
        (fun _ _ _ _ _ hm => by rw [hbk₁] at hm; exact hm), fun _ _ _ _ h => nomatch h⟩
    · intro rc₁ σ₁ ⟨hσ₁, hca₁, hbk₁, hs₁_fn⟩ z₁ hz₁; subst σ₁
      rcases hs₁_fn s₁ rfl with ⟨hid₁, htcur₁, hcur₁, hvS₁, hvR_ne₁, hvR_t₁, hvR_nt₁⟩
      cases hvR : s₁.vR c.1.1 with
      | none =>
        simp only [hvR, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz₁; subst hz₁
        exact ⟨fun _ => shiftedActiveInv_of_book_shrink ℓ hact h₁ hca₁ (fun s => by rw [hbk₁]; exact hact.router_last s)
          (fun _ => by rw [hbk₁]) hact.router_corr (fun s hh => by rw [hbk₁]; exact (hact.non_hon_empty s hh).2)
          (fun _ _ _ _ _ hm => by rw [hbk₁] at hm; exact hm), fun _ _ _ _ h => nomatch h⟩
      | some v =>
        simp only [hvR, StateT.run_bind] at hz₁
        have hv_inr_hon : ∀ sIdx, v = .inr sIdx → c.1.1 = t ∧ P = Party.receiverOf t ∧
            (honOpt t es.h = some sIdx ∨ healedBy es.g.tL (2 + Δcka) t = true) := fun sIdx hv_eq => by
          have hct : c.1.1 = t := by
            by_contra hnt; rcases hvR_nt₁ hnt v hvR with ⟨_, hrs⟩; rw [hv_eq] at hrs; exact nomatch hrs
          rcases hvR_t₁ hct v (hct ▸ hvR) with ⟨sIdx', hv_eq', hdisj⟩
          rw [hv_eq] at hv_eq'; injection hv_eq' with hs_eq; subst hs_eq
          exact ⟨hct, eq_receiverOf_of_sendsIn_false (hct ▸ hnsend), hdisj⟩
        refine (PubMainRel.bind (Post := fun p σ' =>
            (p.1 = some none → ShiftedActiveInv l t { es with h := p.2 } σ') ∧
            ∀ st' t' i' m', p.1 = some (some (st', t', i', m')) →
              t' = c.1.1 ∧ P.sendsIn t' = false ∧ t' ≤ es.g.epoch P + 1 ∧
              st'.id = P ∧ st'.tcur = max (es.g.epoch P) t' ∧ st'.curCkaMsg = (es.g.st P).curCkaMsg ∧ st'.vS = (es.g.st P).vS ∧
              p.2.cache = es.h.cache ∧ (∀ s, sessLastIdx σ' s = ((p.2.book s).getD {}).fsCount) ∧
              (∀ s, ((p.2.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount) ∧
              (∀ sIdx c₀, sessCorrAt σ' sIdx = some c₀ → CorrInv t es.g es.h sIdx c₀) ∧
              (∀ s, honOpt t es.h ≠ some s → ((p.2.book s).getD {}).fsTrans = []) ∧
              (∀ rsv0, st'.vR t = some rsv0 → ∃ sIdx, rsv0 = .inr sIdx ∧ honOpt t es.h = some sIdx) ∧
              (∀ t0 rsv0, t0 ≠ t → st'.vR t0 = some rsv0 → ∃ rs, rsv0 = .inl rs) ∧
              (∀ sIdx, honOpt t es.h = some sIdx → ∀ cnt hdr₀ e₀,
                (cnt, hdr₀, e₀) ∈ ((p.2.book sIdx).getD {}).fsTrans → (cnt, hdr₀, e₀) ∈ ((es.h.book sIdx).getD {}).fsTrans) ∧
              (t' = t → P = Party.receiverOf t ∧ i' = c.2.1 ∧ (∃ sIdx, honOpt t es.h = some sIdx) ∧
                (∀ sIdx, honOpt t es.h = some sIdx → ∀ cnt hdr₀ e₀, (cnt, hdr₀, e₀) ∈ ((p.2.book sIdx).getD {}).fsTrans → cnt ≠ i') ∧
                (rec = none → ∃ sIdx c₀, honOpt t es.h = some sIdx ∧ sessCorrAt σ' sIdx = some c₀ ∧ c₀ < i')))
          (fsRecv_hooksFSMulti_main_step C ℓ encT idOf N cka prng Δcka l t authH hAdm
            es σ hact P c.1.1 v c.1 c.2 rec hv_inr_hon h_forged_not_trans h₁ hca₁ hbk₁)
          fun ⟨ro, h₂⟩ => ?_) rc₁ σ rfl z₁ hz₁
        rcases ro with _ | (_ | ⟨v', i', m'⟩)
        · exact PubMainRel.pure fun _ _ => ⟨fun h => (nomatch h), fun _ _ _ _ h => nomatch h⟩
        · refine PubMainRel.pure fun σ' hpost => ?_
          rcases hpost (by simp) with ⟨hca₂, hlast₂, hcnt₂, hcorr₂, hnh₂, hbk_none, _⟩
          exact ⟨fun _ => shiftedActiveInv_of_book_shrink ℓ hact h₂ hca₂ hlast₂ hcnt₂ hcorr₂ hnh₂
            (fun s _ _ _ _ hm => by rw [hbk_none rfl s] at hm; exact hm), fun _ _ _ _ h => nomatch h⟩
        · refine PubMainRel.pure fun σ' hpost => ?_
          rcases hpost (by simp) with ⟨hca₂, hlast₂, hcnt₂, hcorr₂, hnh₂, _, hacc_fn⟩
          rcases hacc_fn v' i' m' rfl with ⟨hacc_inl, hacc_inr⟩
          refine ⟨fun h => (nomatch h), fun st'' t' i₀ m₀ hEq => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, hnsend, hle_ep, hid₁, htcur₁, hcur₁, hvS₁, hca₂, hlast₂, hcnt₂, hcorr₂, hnh₂,
            fun rsv0 hrsv0 => ?_, fun t0 rsv0 hnt0 hrsv0 => ?_,
            fun sIdx hhon cnt hdr₀ e₀ hm => ?_, fun ht => ?_⟩
          · by_cases hct : c.1.1 = t
            · subst hct; simp only [Function.update_self, Option.some.injEq] at hrsv0; subst hrsv0
              rcases hvR_t₁ rfl v hvR with ⟨sIdx₀, hv_eq, _⟩
              rcases hacc_inr sIdx₀ hv_eq with ⟨hrsv', hhon₀, _⟩; exact ⟨sIdx₀, hrsv', hhon₀⟩
            · simp only [Function.update_of_ne (Ne.symm hct)] at hrsv0
              rw [hvR_ne₁ t (Ne.symm hct)] at hrsv0; exact hact.vR_target P rsv0 hrsv0
          · by_cases hct0 : t0 = c.1.1
            · subst hct0; simp only [Function.update_self, Option.some.injEq] at hrsv0; subst hrsv0
              rcases hvR_nt₁ hnt0 v hvR with ⟨rs₀, hv_eq⟩
              rcases hacc_inl rs₀ hv_eq with ⟨rs', hrsv', _⟩; exact ⟨rs', hrsv'⟩
            · simp only [Function.update_of_ne hct0] at hrsv0
              rw [hvR_ne₁ t0 hct0] at hrsv0; exact hact.vR_other P t0 rsv0 hnt0 hrsv0
          · cases v with
            | inl rs₀ => rcases hacc_inl rs₀ rfl with ⟨_, _, hbk₂⟩; rw [hbk₂] at hm; exact hm
            | inr sIdx₀ =>
              rcases hacc_inr sIdx₀ rfl with ⟨_, _, _, hsub₀, hbk_ne, _⟩
              by_cases hs : sIdx = sIdx₀
              · subst hs; exact (hsub₀ cnt hdr₀ e₀ hm).2
              · rw [hbk_ne sIdx hs] at hm; exact hm
          · rcases hvR_t₁ ht v (ht ▸ hvR) with ⟨sIdx₀, hv_eq, _⟩
            rcases hacc_inr sIdx₀ hv_eq with ⟨_, hhon₀, hi'_eq, hsub₀, _, hforged₀⟩
            refine ⟨eq_receiverOf_of_sendsIn_false (ht ▸ hnsend), hi'_eq, ⟨sIdx₀, hhon₀⟩,
              fun sIdx hhon cnt hdr₀ e₀ hm => ?_, fun hnone => ?_⟩
            · have hs : sIdx = sIdx₀ := Option.some.inj (hhon.symm.trans hhon₀); subst hs; exact (hsub₀ cnt hdr₀ e₀ hm).1
            · rcases hforged₀ hnone with ⟨c₀, hc₀, hlt⟩; exact ⟨sIdx₀, c₀, hhon₀, hc₀, hlt⟩

private theorem accept_main_preserves {es : ShiftedEState Γ Pt RSt I ℓ} {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (hact : ShiftedActiveInv l t es σ) (P : Party) (st' : ShiftedVP Γ Pt RSt) (pos : Pos) (h₂ : ShiftedHState Pt RSt I)
    (hnsend : P.sendsIn pos.epoch = false) (hle_ep : pos.epoch ≤ es.g.epoch P + 1)
    (hid' : st'.id = P) (htcur' : st'.tcur = max (es.g.epoch P) pos.epoch)
    (hcur' : st'.curCkaMsg = (es.g.st P).curCkaMsg) (hvS' : st'.vS = (es.g.st P).vS)
    (hca₂ : h₂.cache = es.h.cache) (hlast₂ : ∀ s, sessLastIdx σ' s = ((h₂.book s).getD {}).fsCount)
    (hcnt₂ : ∀ s, ((h₂.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount)
    (hcorr₂ : ∀ sIdx c₀, sessCorrAt σ' sIdx = some c₀ → CorrInv t es.g es.h sIdx c₀)
    (hnh₂ : ∀ s, honOpt t es.h ≠ some s → ((h₂.book s).getD {}).fsTrans = [])
    (hvR_t' : ∀ rsv0, st'.vR t = some rsv0 → ∃ sIdx, rsv0 = .inr sIdx ∧ honOpt t es.h = some sIdx)
    (hvR_nt' : ∀ t0 rsv0, t0 ≠ t → st'.vR t0 = some rsv0 → ∃ rs, rsv0 = .inl rs)
    (hsub₂ : ∀ sIdx, honOpt t es.h = some sIdx → ∀ cnt hdr₀ e₀,
      (cnt, hdr₀, e₀) ∈ ((h₂.book sIdx).getD {}).fsTrans → (cnt, hdr₀, e₀) ∈ ((es.h.book sIdx).getD {}).fsTrans)
    (hno_pos : pos.epoch = t → ∀ sIdx, honOpt t es.h = some sIdx →
      ∀ cnt hdr₀ e₀, (cnt, hdr₀, e₀) ∈ ((h₂.book sIdx).getD {}).fsTrans → cnt ≠ pos.idx) :
    let s₁ := es.g.accept P st' pos
    ShiftedActiveInv l t { es with g := { s₁ with st := Function.update s₁.st P st' }, h := h₂ } σ' := by
  intro s₁
  have hhon_eq : honOpt t h₂ = honOpt t es.h := by simp [honOpt, hca₂]
  have hep_le : ∀ Q, es.g.epoch Q ≤ s₁.epoch Q := fun Q => by
    by_cases hQP : Q = P <;> simp [s₁, GameState.accept, GameState.delete, *]
  have hsender_ep : s₁.epoch (Party.senderOf t) = t → es.g.epoch (Party.senderOf t) = t := fun hep' => by
    by_cases hSP : Party.senderOf t = P
    · rw [hSP] at hep' ⊢; simp only [s₁, GameState.accept, GameState.delete, Function.update_self] at hep'
      by_cases hlt : es.g.epoch P < t
      · have : pos.epoch = t := by omega
        rw [← hSP, this, sendsIn_senderOf] at hnsend; exact nomatch hnsend
      · omega
    · simpa [s₁, GameState.accept, GameState.delete, Function.update_of_ne hSP] using hep'
  refine
    { abort_false := hact.abort_false, win_false := hact.win_false,
      st_id := fun Q => by by_cases hQP : Q = P <;> simp [s₁, GameState.accept, GameState.delete, hid', hact.st_id Q, *],
      st_tcur := fun Q => by by_cases hQP : Q = P <;> simp [s₁, GameState.accept, GameState.delete, htcur', hact.st_tcur Q, *],
      tL_mem := hact.tL_mem, leaks_ok := hact.leaks_ok,
      trans_hdr := fun r hr => by
        simp only [s₁, GameState.accept, GameState.delete, List.mem_filter] at hr
        exact ⟨(hact.trans_hdr r hr.1).1, le_trans (hact.trans_hdr r hr.1).2 (hep_le _)⟩,
      cache_pre := fun hep' => by rw [hca₂]; exact hact.cache_pre (lt_of_le_of_lt (hep_le _) hep'),
      cache_t_some := fun _ _ _ _ hc => hact.cache_t_some _ _ _ _ (hca₂ ▸ hc),
      cache_other_none := fun t0 hne _ _ _ _ hc => hact.cache_other_none t0 hne _ _ _ _ (hca₂ ▸ hc),
      vS_inr := fun Q sIdx hv => by
        have hv₀ : (es.g.st Q).vS = some (.inr sIdx) := by
          by_cases hQP : Q = P
          · subst hQP; simpa [Function.update_self, hvS'] using hv
          · simpa [s₁, GameState.accept, GameState.delete, Function.update_of_ne hQP] using hv
        rcases hact.vS_inr Q sIdx hv₀ with ⟨hQS, hhon, hepQ⟩
        refine ⟨hQS, hhon_eq.trans hhon, ?_⟩
        by_cases hQP : Q = P
        · subst hQP; simp only [s₁, GameState.accept, GameState.delete, Function.update_self]
          rcases hepQ with hep_t | hep_t1
          · rw [hep_t] at hle_ep ⊢; by_cases hpos : pos.epoch ≤ t <;> [left; right] <;> omega
          · rw [hep_t1] at hle_ep ⊢
            have hne_t2 : pos.epoch ≠ t + 2 := fun h => by rw [h, hQS, sendsIn_add_two, sendsIn_senderOf] at hnsend; exact nomatch hnsend
            right; omega
        · simpa [s₁, GameState.accept, GameState.delete, Function.update_of_ne hQP] using hepQ,
      sender_at_t := fun hep' => by
        rcases hact.sender_at_t (hsender_ep hep') with ⟨sIdx, hhon, hvS₀, hidx₀⟩
        refine ⟨sIdx, hhon_eq.trans hhon, ?_, hidx₀.trans (hcnt₂ sIdx).symm⟩
        by_cases hSP : Party.senderOf t = P
        · subst hSP; simp [s₁, GameState.accept, GameState.delete, Function.update_self, hvS', hvS₀]
        · simp [s₁, GameState.accept, GameState.delete, Function.update_of_ne hSP, hvS₀],
      sender_cka_at_t := fun hep' => by
        rcases hact.sender_cka_at_t (hsender_ep hep') with ⟨Tc, σc, k, sIdx, hca_t, hcur₀⟩
        refine ⟨Tc, σc, k, sIdx, hca₂ ▸ hca_t, ?_⟩
        by_cases hSP : Party.senderOf t = P
        · subst hSP; simp [s₁, GameState.accept, GameState.delete, Function.update_self, hcur', hcur₀]
        · simp [s₁, GameState.accept, GameState.delete, Function.update_of_ne hSP, hcur₀],
      trans_t_hdr := fun r hr hs he => by
        simp only [s₁, GameState.accept, GameState.delete, List.mem_filter] at hr
        rw [hca₂]; exact hact.trans_t_hdr r hr.1 hs he,
      vR_target := fun Q rsv hv => by
        rw [hhon_eq]; by_cases hQP : Q = P
        · subst hQP; simp only [Function.update_self] at hv; exact hvR_t' rsv hv
        · simp only [s₁, GameState.accept, GameState.delete, Function.update_of_ne hQP] at hv; exact hact.vR_target Q rsv hv,
      vR_other := fun Q t0 rsv hnt0 hv => by
        by_cases hQP : Q = P
        · subst hQP; simp only [Function.update_self] at hv; exact hvR_nt' t0 rsv hnt0 hv
        · simp only [s₁, GameState.accept, GameState.delete, Function.update_of_ne hQP] at hv; exact hact.vR_other Q t0 rsv hnt0 hv,
      non_hon_empty := fun sIdx hh => ⟨(hcnt₂ sIdx).trans (hact.non_hon_empty sIdx (hhon_eq ▸ hh)).1, hnh₂ sIdx (hhon_eq ▸ hh)⟩,
      hon_book := fun sIdx hh => by
        have hh₀ := hhon_eq ▸ hh
        refine ⟨fun cnt hdr₀ e₀ hm => ?_, fun r hr hs he => ?_⟩
        · rcases (hact.hon_book sIdx hh₀).1 cnt hdr₀ e₀ (hsub₂ sIdx hh₀ cnt hdr₀ e₀ hm) with ⟨hcnt_eq, r, hr_mem, hr_pos, hr_ct⟩
          refine ⟨hcnt_eq, r, ?_, hr_pos, hr_ct⟩
          simp only [s₁, GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne]
          exact ⟨hr_mem, fun heq => hno_pos (congrArg Pos.epoch (hr_pos.symm.trans heq)).symm sIdx hh₀ cnt hdr₀ e₀ hm
            (congrArg Pos.idx (hr_pos.symm.trans heq))⟩
        · simp only [s₁, GameState.accept, GameState.delete, List.mem_filter] at hr
          rcases (hact.hon_book sIdx hh₀).2 r hr.1 hs he with ⟨h1, h2⟩
          exact ⟨h1, Nat.le_trans h2 (Nat.le_of_eq (hcnt₂ sIdx).symm)⟩,
      router_last := hlast₂,
      router_corr := fun sIdx c₀ hc => by
        rcases hcorr₂ sIdx c₀ hc with ⟨hh, hle, htL, hcp⟩
        refine ⟨hhon_eq.trans hh, Nat.le_trans hle (Nat.le_of_eq (hcnt₂ sIdx).symm), htL, fun r hr hs he hlt => ?_⟩
        simp only [s₁, GameState.accept, GameState.delete, List.mem_filter] at hr ⊢; exact ⟨hcp r hr.1 hs he hlt, hr.2⟩ }

-- Shared second-half helper for `vSend` (`fsSend` + `s₁.record`) in `transmitE`:
private theorem fsSend_and_record_main_safe (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (es : ShiftedEState Γ Pt RSt I ℓ) (s₁ : ShiftedCtx Γ Pt RSt ℓ) (P : Party) (st₁ : ShiftedVP Γ Pt RSt)
    (m : LibsignalMsgPublicPart × Plain ℓ) (h₁ : ShiftedHState Pt RSt I) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hpre : ShiftedActiveInv l t { es with g := { s₁ with st := Function.update s₁.st P st₁ }, h := h₁ } σ)
    (hs₁_send : P.sendsIn (s₁.epoch P) = true) :
    let hdr : Header Pt := (st₁.tcur, st₁.curCkaMsg)
    let step2 : _root_.CryptoGames.SM.Engine.HM (ShiftedFSMultiSpec Pt ℓ) (ShiftedHState Pt RSt I)
        (Option (ShiftedVP Γ Pt RSt × (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))) :=
      match st₁.vS with
      | none => pure (some (st₁, (hdr, default)))
      | some v => do
        match ← (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
            ⟨authH, some (l - 1), t⟩ false false).fsSend s₁ P st₁.tcur v hdr m none with
        | none => pure none
        | some (v', e) => pure (some ({ st₁ with vS := some v' }, (hdr, e)))
    PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ)
      (fun p σ' => match p.1 with
        | none => True
        | some (st', c) => ShiftedActiveInv l t
            { es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false, h := p.2 } σ')
      (step2.run h₁) := by
  intro hdr step2
  have hst₁_id : st₁.id = P := by simpa [Function.update_self] using hpre.st_id P
  have hst₁_tcur : st₁.tcur = s₁.epoch P := by simpa [Function.update_self] using hpre.st_tcur P
  have hNonTarget : ∀ (st' : ShiftedVP Γ Pt RSt) (e_out : ℕ × LibsignalCiphertextWithSalt32),
      s₁.epoch P ≠ t → st'.id = P → st'.tcur = s₁.epoch P → st'.vR = st₁.vR → (∀ sIdx, st'.vS ≠ some (.inr sIdx)) →
      ShiftedActiveInv l t { es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (hdr, e_out)⟩ false, h := h₁ } σ := by
    intro st' e_out hnep hid' htcur' hvR' hnvS'
    refine
      { abort_false := hpre.abort_false, win_false := hpre.win_false,
        st_id := fun Q => by
          by_cases hQP : Q = P
          · subst hQP; simp [GameState.record, Function.update_self, hid']
          · simpa [GameState.record, Function.update_of_ne hQP] using hpre.st_id Q,
        st_tcur := fun Q => by
          by_cases hQP : Q = P
          · subst hQP; simp [GameState.record, Function.update_self, htcur']
          · simpa [GameState.record, Function.update_of_ne hQP] using hpre.st_tcur Q,
        tL_mem := hpre.tL_mem, leaks_ok := hpre.leaks_ok,
        trans_hdr := fun r hr => by
          simp only [GameState.record, List.mem_cons] at hr
          rcases hr with rfl | hr_old
          · exact ⟨hst₁_tcur, le_rfl⟩
          · exact hpre.trans_hdr r hr_old,
        cache_pre := hpre.cache_pre, cache_t_some := hpre.cache_t_some, cache_other_none := hpre.cache_other_none,
        vS_inr := fun Q sIdx hv => by
          by_cases hQP : Q = P
          · subst hQP; simp only [GameState.record, Function.update_self] at hv; exact absurd hv (hnvS' sIdx)
          · simp only [GameState.record, Function.update_of_ne hQP] at hv ⊢
            exact hpre.vS_inr Q sIdx (by simpa [Function.update_of_ne hQP] using hv),
        sender_at_t := fun hep_t => by
          have hPS : P ≠ Party.senderOf t := fun hEq => hnep (hEq ▸ hep_t)
          rcases hpre.sender_at_t hep_t with ⟨sIdx, hh, hv, hi⟩
          exact ⟨sIdx, hh, by simpa [GameState.record, Function.update_of_ne hPS.symm] using hv,
            by simpa [GameState.record, Function.update_of_ne hPS.symm] using hi⟩,
        sender_cka_at_t := fun hep_t => by
          have hPS : P ≠ Party.senderOf t := fun hEq => hnep (hEq ▸ hep_t)
          rcases hpre.sender_cka_at_t hep_t with ⟨Tc, σc, k, sIdx, hca, hcur⟩
          exact ⟨Tc, σc, k, sIdx, hca, by simpa [GameState.record, Function.update_of_ne hPS.symm] using hcur⟩,
        trans_t_hdr := fun r hr hs he => by
          simp only [GameState.record, List.mem_cons] at hr
          rcases hr with rfl | hr_old
          · exact absurd he hnep
          · exact hpre.trans_t_hdr r hr_old hs he,
        vR_target := fun Q rsv hv => by
          by_cases hQP : Q = P
          · subst hQP; simp only [GameState.record, Function.update_self, hvR'] at hv
            exact hpre.vR_target Q rsv (by simpa [Function.update_self] using hv)
          · exact hpre.vR_target Q rsv (by simpa [GameState.record, Function.update_of_ne hQP] using hv),
        vR_other := fun Q t0 rsv hnt0 hv => by
          by_cases hQP : Q = P
          · subst hQP; simp only [GameState.record, Function.update_self, hvR'] at hv
            exact hpre.vR_other Q t0 rsv hnt0 (by simpa [Function.update_self] using hv)
          · exact hpre.vR_other Q t0 rsv hnt0 (by simpa [GameState.record, Function.update_of_ne hQP] using hv),
        non_hon_empty := hpre.non_hon_empty,
        hon_book := fun sIdx hh =>
          ⟨fun cnt hdr₀ e₀ hm => let ⟨h1, r, hr, hpos, hct⟩ := (hpre.hon_book sIdx hh).1 cnt hdr₀ e₀ hm
            ⟨h1, r, List.mem_cons_of_mem _ hr, hpos, hct⟩,
          fun r hr hs he => by
            simp only [GameState.record, List.mem_cons] at hr
            rcases hr with rfl | hr_old
            · exact absurd he hnep
            · exact (hpre.hon_book sIdx hh).2 r hr_old hs he⟩,
        router_last := hpre.router_last,
        router_corr := fun sIdx c₀ hc => by
          rcases hpre.router_corr sIdx c₀ hc with ⟨hh, hle, htL, hcp⟩
          refine ⟨hh, hle, htL, fun r hr hs he hlt => ?_⟩
          simp only [GameState.record, List.mem_cons] at hr
          rcases hr with rfl | hr_old
          · exact absurd he hnep
          · have hmem := hcp r hr_old hs he hlt; simp only [GameState.record]; split_ifs
            · exact hmem
            · exact List.mem_cons_of_mem _ hmem }
  have hnep_of_not_inr : (∀ sIdx, st₁.vS ≠ some (.inr sIdx)) → s₁.epoch P ≠ t := fun hnvS hep_t => by
    have hPS : P = Party.senderOf t := eq_senderOf_of_sendsIn (hep_t ▸ hs₁_send)
    rcases hpre.sender_at_t (hPS ▸ hep_t) with ⟨sIdx, _, hv, _⟩
    simp only [← hPS, Function.update_self] at hv; exact hnvS sIdx hv
  cases hvS : st₁.vS with
  | none =>
    have hnep := hnep_of_not_inr (fun _ h => by rw [hvS] at h; exact nomatch h)
    dsimp only [step2]; rw [hvS]; simp only [StateT.run_pure]
    exact PubMainRel.pure (Pt := Pt) fun σ₀ hσ₀ => by
      subst σ₀; exact hNonTarget st₁ default hnep hst₁_id hst₁_tcur rfl (fun _ h => by rw [hvS] at h; exact nomatch h)
  | some v =>
    cases v with
    | inl ss =>
      have hnep := hnep_of_not_inr (fun _ h => by rw [hvS] at h; exact nomatch h)
      dsimp only [step2, hooksFSMulti]; rw [hvS]; simp only [StateT.run_bind, StateT.run_pure, pure_bind]
      exact PubMainRel.pure (Pt := Pt) fun σ₀ hσ₀ => by
        subst σ₀; exact hNonTarget _ _ hnep hst₁_id hst₁_tcur rfl (fun _ h => nomatch h)
    | inr sIdx =>
      rcases hpre.vS_inr P sIdx (by simpa [Function.update_self] using hvS) with ⟨hPS, hhon, hep_or⟩
      have hep_t : s₁.epoch P = t := hep_or.elim id fun h2 => by
        rw [h2, hPS, sendsIn_succ, sendsIn_senderOf] at hs₁_send; exact Bool.noConfusion hs₁_send
      have hidx_eq : s₁.idx P = ((h₁.book sIdx).getD {}).fsCount := by
        rcases hpre.sender_at_t (hPS ▸ hep_t) with ⟨sIdx', _, hv', hi'⟩
        simp only [← hPS, Function.update_self, hvS, Option.some.injEq, Sum.inr.injEq] at hv'
        subst hv'; exact hPS ▸ hi'
      let okStep : _root_.CryptoGames.SM.Engine.HM (ShiftedFSMultiSpec Pt ℓ) (ShiftedHState Pt RSt I) Bool :=
        if !(s₁.safeCh (2 + Δcka) P) && !((h₁.book sIdx).getD {}).sCorr then
          if false then pure false
          else do
            match ← liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.corruptSenderQuery
                (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
                (AssocData := Header Pt) (Message := LibsignalMsgPublicPart × Plain ℓ)
                (Ciphertext := ℕ × LibsignalCiphertextWithSalt32)) with
            | none => pure false
            | some _ =>
              modify fun s => let b := (s.book sIdx).getD {}
                { s with book := Function.update s.book sIdx (some { b with sCorr := true }) }; pure true
        else pure true
      let kSend : Bool → _root_.CryptoGames.SM.Engine.HM (ShiftedFSMultiSpec Pt ℓ) (ShiftedHState Pt RSt I)
          (Option (ShiftedVP Γ Pt RSt × (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))) := fun ok =>
        if !ok then pure none
        else do
          match ← liftFSMulti sIdx (_root_.CryptoGames.FSAEAD.transmitQuery
              (SenderState := RatchetSenderState (BitVec 256))
              (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) hdr m) with
          | none => pure none
          | some e => do
            modify (fun s : ShiftedHState Pt RSt I =>
              let b := (s.book sIdx).getD {}; let cnt' := b.fsCount + 1
              { s with book := Function.update s.book sIdx (some { b with fsCount := cnt', fsTrans := (cnt', hdr, e) :: b.fsTrans }) })
            pure (some ({ st₁ with vS := some (.inr sIdx) }, (hdr, e)))
      have hSendRunEq : step2.run h₁ = (okStep.run h₁ >>= fun p => (kSend p.1).run p.2) := by
        dsimp only [step2, hooksFSMulti, okStep, kSend]; rw [hvS]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hcond : (!(s₁.safeCh (2 + Δcka) P) && !((h₁.book sIdx).getD {}).sCorr) = true
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc]
          refine bind_congr fun ⟨res, _⟩ => ?_
          cases res with
          | none => simp [Bool.not_false, StateT.run_bind, StateT.run_pure, pure_bind]
          | some _ =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
            exact bind_congr fun ⟨e?, _⟩ => by cases e? <;> simp [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
        · simp only [Bool.not_eq_true _ |>.mp hcond, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
            StateT.run_pure, pure_bind, bind_assoc]
          exact bind_congr fun ⟨e?, _⟩ => by cases e? <;> simp [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
      rw [hSendRunEq]
      have hOkStep : PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ)
          (fun p_m σ_m => p_m.1 = true →
            p_m.2.cache = h₁.cache ∧ (∀ s, s ≠ sIdx → p_m.2.book s = h₁.book s) ∧
            ((p_m.2.book sIdx).getD {}).fsCount = ((h₁.book sIdx).getD {}).fsCount ∧
            ((p_m.2.book sIdx).getD {}).fsTrans = ((h₁.book sIdx).getD {}).fsTrans ∧
            (∀ s, sessLastIdx σ_m s = ((h₁.book s).getD {}).fsCount) ∧
            (∀ s c₀, sessCorrAt σ_m s = some c₀ → CorrInv t s₁ h₁ s c₀)) (okStep.run h₁) := by
        dsimp only [okStep]
        by_cases hcond : (!(s₁.safeCh (2 + Δcka) P) && !((h₁.book sIdx).getD {}).sCorr) = true
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          have htL_ge := tL_ge_of_not_safeCh hAdm (hPS ▸ hep_t) hpre.tL_mem hpre.leaks_ok (hPS ▸ hcond.1)
          intro rc σ₀ hσ₀ z hz; subst σ₀
          simp only [runPubIdeal, simulateQ_bind, StateT.run_bind] at hz; rw [MonadAttach.mem_support_bind] at hz
          rcases hz with ⟨v, hv, hzv⟩
          erw [liftFSMulti_run_query_eq (ℓ := ℓ) sIdx (.inl (.inl (.inl (.inr ())))) h₁] at hv
          rcases pubQuery_corruptSender_main C ℓ encT idOf N sIdx h₁ rc σ hv with ⟨hhv, st', hσ₁_eq, hlast_st', hcr_cases⟩
          rcases v with ⟨⟨⟨res, h₁'⟩, rc₁⟩, σ₁⟩; dsimp only at hhv hσ₁_eq hlast_st' hcr_cases hzv; subst h₁' σ₁
          cases res with
          | none =>
            simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv
            subst hzv; intro hf; exact nomatch hf
          | some _ =>
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv; subst hzv; intro _
            refine ⟨rfl, fun s hs => Function.update_of_ne hs _ _, by simp [Function.update_self], by simp [Function.update_self],
              fun s => by
                by_cases hs : s = sIdx
                · subst s; simp only [sessLastIdx, Function.update_self]; exact hlast_st'.trans (hpre.router_last _)
                · simp only [sessLastIdx, Function.update_of_ne hs]; exact hpre.router_last s,
              fun s c₀ hc => ?_⟩
            rcases hcr_cases with ⟨hnone, _⟩ | ⟨_, _, hcorr_st'⟩
            · exact nomatch hnone
            by_cases hs : s = sIdx
            · subst s; simp only [sessCorrAt, Function.update_self] at hc; rw [hcorr_st', Option.some.injEq] at hc
              cases hc_old : sessCorrAt σ sIdx with
              | some c_old => rw [hc_old, Option.getD_some] at hc; subst hc; exact hpre.router_corr sIdx c_old hc_old
              | none =>
                rw [hc_old, Option.getD_none, hpre.router_last sIdx] at hc; subst hc
                exact ⟨hhon, le_rfl, htL_ge, fun r hr hrs hre hlt => by have := ((hpre.hon_book sIdx hhon).2 r hr hrs hre).2; omega⟩
            · simp only [sessCorrAt, Function.update_of_ne hs] at hc; exact hpre.router_corr s c₀ hc
        · simp only [Bool.not_eq_true _ |>.mp hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
          exact PubMainRel.pure (Pt := Pt) fun σ₀ hσ₀ _ => by subst σ₀; exact ⟨rfl, fun _ _ => rfl, rfl, rfl, hpre.router_last, hpre.router_corr⟩
      refine hOkStep.bind fun ⟨ok, h_m⟩ => ?_; dsimp only [kSend]
      cases ok with
      | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]; exact PubMainRel.pure (Pt := Pt) fun _ _ => trivial
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        intro rc σ_m h_m_fn z hz; rcases h_m_fn trivial with ⟨hca_m, hbk_ne_m, hcnt_m, htr_m, hlast_m, hcorr_m⟩
        simp only [runPubIdeal, simulateQ_bind, StateT.run_bind] at hz; rw [MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨v, hv, hzv⟩
        erw [liftFSMulti_run_query_eq (ℓ := ℓ) sIdx (.inl (.inl (.inl (.inl (.inl (hdr, m)))))) h_m] at hv
        rcases pubQuery_transmit_main C ℓ encT idOf N sIdx hdr m h_m rc σ_m hv with ⟨hhv, st', hσ'_eq, hcorr_st', htr_cases⟩
        rcases v with ⟨⟨⟨e?, h_m'⟩, rc₁⟩, σ'⟩; dsimp only at hhv hσ'_eq hcorr_st' htr_cases hzv; subst h_m' σ'
        cases e? with
        | none => simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv; subst hzv; exact trivial
        | some e =>
          rcases htr_cases with ⟨hnone, _⟩ | ⟨e₀, he₀, he_idx, hlast_st'⟩
          · exact nomatch hnone
          injection he₀ with he₀'; subst he₀'
          have he1_eq : e.1 = ((h₁.book sIdx).getD {}).fsCount + 1 := he_idx.trans (congrArg (· + 1) (hlast_m sIdx))
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv; subst hzv; dsimp only
          let b_cur := (h_m.book sIdx).getD {}; let cnt' := b_cur.fsCount + 1
          let b_new : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
            { b_cur with fsCount := cnt', fsTrans := (cnt', hdr, e) :: b_cur.fsTrans }
          let h_final : ShiftedHState Pt RSt I := { h_m with book := Function.update h_m.book sIdx (some b_new) }
          have hcnt'_eq : cnt' = ((h₁.book sIdx).getD {}).fsCount + 1 := congrArg (· + 1) hcnt_m
          have hhon_final : honOpt t h_final = honOpt t h₁ := by simp [honOpt, h_final, hca_m]
          refine
            { abort_false := hpre.abort_false, win_false := hpre.win_false,
              st_id := fun Q => by
                by_cases hQP : Q = P
                · subst hQP; simp [GameState.record, Function.update_self, hst₁_id]
                · simpa [GameState.record, Function.update_of_ne hQP] using hpre.st_id Q,
              st_tcur := fun Q => by
                by_cases hQP : Q = P
                · subst hQP; simp [GameState.record, Function.update_self, hst₁_tcur]
                · simpa [GameState.record, Function.update_of_ne hQP] using hpre.st_tcur Q,
              tL_mem := hpre.tL_mem, leaks_ok := hpre.leaks_ok,
              trans_hdr := fun r hr => by
                simp only [GameState.record, List.mem_cons] at hr
                rcases hr with rfl | hr_old
                · exact ⟨hst₁_tcur, le_rfl⟩
                · exact hpre.trans_hdr r hr_old,
              cache_pre := fun hep => by dsimp only [h_final]; rw [hca_m]; exact hpre.cache_pre (by simpa [GameState.record] using hep),
              cache_t_some := fun _ _ _ _ hc => hpre.cache_t_some _ _ _ _ (hca_m ▸ hc),
              cache_other_none := fun t0 hne _ _ _ _ hc => hpre.cache_other_none t0 hne _ _ _ _ (hca_m ▸ hc),
              vS_inr := fun Q sIdx' hv => by
                rw [hhon_final]; by_cases hQP : Q = P
                · subst hQP; simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hv
                  subst hv; exact ⟨hPS, hhon, Or.inl hep_t⟩
                · simp only [GameState.record, Function.update_of_ne hQP] at hv ⊢
                  exact hpre.vS_inr Q sIdx' (by simpa [Function.update_of_ne hQP] using hv),
              sender_at_t := fun _ => ⟨sIdx, hhon_final.trans hhon,
                by subst hPS; simp [GameState.record, Function.update_self],
                by rw [← hPS]; dsimp only [h_final, b_new]; simp only [GameState.record, Function.update_self, Option.getD_some]; rw [hcnt_m, hidx_eq]⟩,
              sender_cka_at_t := fun _ => by
                rcases hpre.sender_cka_at_t (hPS ▸ hep_t) with ⟨Tc, σc, k, sIdx₀, hca_t_eq, hcur_eq⟩
                exact ⟨Tc, σc, k, sIdx₀, by simpa [h_final, hca_m] using hca_t_eq,
                  by subst hPS; simpa [GameState.record, Function.update_self] using hcur_eq⟩,
              trans_t_hdr := fun r hr hs he => by
                simp only [GameState.record, List.mem_cons] at hr
                rcases hr with rfl | hr_old
                · rcases hpre.sender_cka_at_t (hPS ▸ hep_t) with ⟨Tc, σc, k, sIdx₀, hca_t_eq, hcur_eq⟩
                  simp only [← hPS, Function.update_self] at hcur_eq
                  exact ⟨Tc, σc, k, sIdx₀, by simpa [h_final, hca_m] using hca_t_eq, by dsimp only [hdr]; rw [hst₁_tcur, hep_t, hcur_eq]⟩
                · rcases hpre.trans_t_hdr r hr_old hs he with ⟨Tc, σc, k, sIdx₀, hca_t_eq, hr_hdr⟩
                  exact ⟨Tc, σc, k, sIdx₀, by simpa [h_final, hca_m] using hca_t_eq, hr_hdr⟩,
              vR_target := fun Q rsv hv => by
                rw [hhon_final]; by_cases hQP : Q = P
                · subst hQP; exact hpre.vR_target Q rsv (by simpa [GameState.record, Function.update_self] using hv)
                · exact hpre.vR_target Q rsv (by simpa [GameState.record, Function.update_of_ne hQP] using hv),
              vR_other := fun Q t0 rsv hnt0 hv => by
                by_cases hQP : Q = P
                · subst hQP; exact hpre.vR_other Q t0 rsv hnt0 (by simpa [GameState.record, Function.update_self] using hv)
                · exact hpre.vR_other Q t0 rsv hnt0 (by simpa [GameState.record, Function.update_of_ne hQP] using hv),
              non_hon_empty := fun s hh => by
                have hs : s ≠ sIdx := fun h => hh (hhon_final.trans (h ▸ hhon))
                simp only [h_final, Function.update_of_ne hs, hbk_ne_m s hs]; exact hpre.non_hon_empty s (hhon_final ▸ hh),
              hon_book := fun s hh => by
                have hs : s = sIdx := (Option.some.inj (hhon.symm.trans (hhon_final.symm.trans hh))).symm; subst s
                refine ⟨fun cnt hdr₀ e₀ hm => ?_, fun r hr hrs hre => ?_⟩
                · simp only [h_final, Function.update_self, Option.getD_some, b_new, List.mem_cons, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl, rfl⟩ | hm_old
                  · exact ⟨hcnt'_eq.trans he1_eq.symm, _, List.mem_cons_self, by dsimp only; rw [hidx_eq, ← hcnt_m, hep_t, hPS], rfl⟩
                  · rw [htr_m] at hm_old; rcases (hpre.hon_book sIdx hhon).1 cnt hdr₀ e₀ hm_old with ⟨h1, r, hr, hpos, hct⟩
                    exact ⟨h1, r, List.mem_cons_of_mem _ hr, hpos, hct⟩
                · simp only [GameState.record, List.mem_cons] at hr; simp only [h_final, Function.update_self, Option.getD_some, b_new]
                  rcases hr with rfl | hr_old
                  · exact ⟨he1_eq.trans (congrArg (· + 1) hidx_eq.symm), by dsimp only; rw [hcnt_m, hidx_eq]⟩
                  · rcases (hpre.hon_book sIdx hhon).2 r hr_old hrs hre with ⟨h1, h2⟩; dsimp only at h2; exact ⟨h1, by have hb : b_cur.fsCount = ((h₁.book sIdx).getD {}).fsCount := hcnt_m; omega⟩,
              router_last := fun s => by
                by_cases hs : s = sIdx
                · subst s; simp only [sessLastIdx, Function.update_self, Option.getD_some, h_final, b_new]
                  rw [hlast_st', hlast_m, hcnt_m]
                · simp only [sessLastIdx, Function.update_of_ne hs, h_final, hbk_ne_m s hs]; exact hlast_m s,
              router_corr := fun s c₀ hc => by
                have hc_m : sessCorrAt σ_m s = some c₀ := by
                  by_cases hs : s = sIdx
                  · subst s; simp only [sessCorrAt, Function.update_self] at hc; rwa [hcorr_st'] at hc
                  · simpa [sessCorrAt, Function.update_of_ne hs] using hc
                rcases hcorr_m s c₀ hc_m with ⟨hh_s, hle_s, ⟨lk, hlk_eq, hlk_ge⟩, hcp_s⟩
                have hs : s = sIdx := (Option.some.inj (hhon.symm.trans hh_s)).symm; subst s
                refine ⟨hhon_final.trans hhon, by simp only [h_final, Function.update_self, Option.getD_some, b_new]; omega,
                  ⟨lk, hlk_eq, hlk_ge⟩, fun r hr hrs hre hlt => ?_⟩
                have hsafe_f : s₁.safeCh (2 + Δcka) P = false := by
                  simp only [GameState.safeCh, hlk_eq, hep_t, healedBy, decide_eq_false_iff_not]; omega
                simp only [GameState.record, List.mem_cons, hsafe_f, Bool.not_false, Bool.or_true, ↓reduceIte] at hr ⊢
                rcases hr with rfl | hr_old
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hcp_s r hr_old hrs hre hlt) }

private theorem transmitE_hooksFSMulti_main_safe (qep : ℕ) (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (q_tr : Party × (LibsignalMsgPublicPart × Plain ℓ) × Option CCoins) (es : ShiftedEState Γ Pt RSt I ℓ) :
    PubMainRel C ℓ encT idOf N (fun σ => ShiftedSafe l t es σ) (fun p σ' => ShiftedSafe l t p.2 σ')
      ((transmitE (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
          ⟨authH, some (l - 1), t⟩ false false) (2 + Δcka) qep (⟨true, some (l - 1), t⟩ : Mode).policy q_tr).run es) := by
  rcases q_tr with ⟨P, m, r⟩; intro rc σ hSafe z hz
  rcases hSafe with hab | hact
  · simp only [transmitE, hab, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl hab
  · simp only [transmitE, hact.abort_false, hact.win_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hsend1 : P.sendsIn (es.g.epoch P + 1) with
    | false =>
      have hsend_cur : P.sendsIn (es.g.epoch P) = true := by
        have hs := sendsIn_succ P (es.g.epoch P); rw [hsend1] at hs; cases h0 : P.sendsIn (es.g.epoch P) <;> simp [h0] at hs ⊢
      simp only [GameState.epMgmt, hsend1, Bool.false_eq_true, ↓reduceIte] at hz
      by_cases hqep : qep < es.g.epoch P
      · simp only [hqep, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact Or.inr hact
      · simp only [hqep, ↓reduceIte, Mode.policy] at hz
        by_cases hdoom : Policy.leakDoom ⟨true, some (l - 1), t⟩ es.g es.g = true
        · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
        · simp only [Bool.not_eq_true _ |>.mp hdoom, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hz
          have hvSend_eq : (vSend (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
              ⟨authH, some (l - 1), t⟩ false false) es.g P (es.g.st P) m none r) =
            (match (es.g.st P).vS with
              | none => pure (some (es.g.st P, (((es.g.st P).tcur, (es.g.st P).curCkaMsg), default)))
              | some v => do
                match ← (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
                    ⟨authH, some (l - 1), t⟩ false false).fsSend es.g P (es.g.st P).tcur v ((es.g.st P).tcur, (es.g.st P).curCkaMsg) m none with
                | none => pure none | some (v', e) => pure (some ({ (es.g.st P) with vS := some v' }, (((es.g.st P).tcur, (es.g.st P).curCkaMsg), e)))) := by
            dsimp only [vSend]
            have hguard : (es.g.st P).id.sendsIn ((es.g.st P).tcur + 1) = false := by rw [hact.st_id P, hact.st_tcur P]; exact hsend1
            simp only [hguard, Bool.false_eq_true, ↓reduceIte, pure_bind]
            cases (es.g.st P).vS with
            | none => rfl
            | some _ => exact congrArg (Bind.bind _) (funext fun x => by rcases x with _ | ⟨_, _⟩ <;> rfl)
          have hStep2 := fsSend_and_record_main_safe C ℓ encT idOf N cka prng Δcka l t authH hAdm es es.g P (es.g.st P) m es.h σ
            (by simpa [Function.update_eq_self] using hact) hsend_cur
          dsimp only at hStep2
          have hLift := PubMainRel.liftH C ℓ encT idOf N (Pre := fun σ₀ => σ₀ = σ)
            (vSend (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false) es.g P (es.g.st P) m none r)
            es (by rw [hvSend_eq]; exact hStep2)
          refine (hLift.bind (Post := fun p σ' => ShiftedSafe l t p.2 σ') fun ⟨out, _⟩ => ?_) rc σ rfl z hz
          rcases out with _ | ⟨_, _⟩
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubMainRel.pure fun _ _ => Or.inl rfl
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact PubMainRel.pure fun _ ⟨hes₁, hInv⟩ => hes₁ ▸ Or.inr hInv
    | true =>
      simp only [GameState.epMgmt, hsend1, ↓reduceIte] at hz
      by_cases hqep : qep < es.g.epoch P + 1
      · simp only [hqep, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact Or.inr hact
      · simp only [hqep, ↓reduceIte, Mode.policy] at hz
        set s_base := if r.isSome && !(es.g.safeCh (2 + Δcka) P) then es.g.leak (es.g.epoch P + 1) else es.g
        set s₁ := { s_base with epoch := Function.update s_base.epoch P (s_base.epoch P + 1), idx := Function.update s_base.idx P 0 }
        have ⟨hsb_win, hsb_st, hsb_ep, hsb_idx, hsb_tr, hsb_cp, hsb_tL, hsb_tL_mono⟩ :
            s_base.win = false ∧ s_base.st = es.g.st ∧ s_base.epoch = es.g.epoch ∧
            s_base.idx = es.g.idx ∧ s_base.trans = es.g.trans ∧ s_base.comp = es.g.comp ∧
            (∀ lk, s_base.tL = some lk → lk ∈ s_base.leaks) ∧
            (∀ lk₀, es.g.tL = some lk₀ → ∃ lk₁, s_base.tL = some lk₁ ∧ lk₀ ≤ lk₁) := by
          dsimp only [s_base]; split_ifs
          · exact ⟨hact.win_false, rfl, rfl, rfl, rfl, rfl, fun lk hlk => by
              simp only [GameState.leak, Option.some.injEq] at hlk; subst hlk; exact List.mem_cons_self,
              fun lk₀ hlk₀ => ⟨_, rfl, le_maxOpt_of_some hlk₀ _⟩⟩
          · exact ⟨hact.win_false, rfl, rfl, rfl, rfl, rfl, hact.tL_mem, fun lk₀ hlk₀ => ⟨lk₀, hlk₀, le_rfl⟩⟩
        by_cases hdoom : (Policy.mk true (some (l - 1)) t).leakDoom es.g s₁ = true
        · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
        · simp only [Bool.not_eq_true] at hdoom
          simp only [hdoom, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hz
          have hs₁_leaks := leaks_ok_of_leakDoom_false hdoom
          have hStep1 : PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ)
              (fun p₁ σ₁ => σ₁ = σ ∧ p₁.2.book = es.h.book ∧
                ∀ γ' T' σr' ss, p₁.1 = some (γ', T', σr', ss) →
                  (∀ t0, t0 ≠ es.g.epoch P + 1 → p₁.2.cache t0 = es.h.cache t0) ∧
                  (es.g.epoch P + 1 = t → ∃ k₀ sIdx, ss = .inr sIdx ∧ p₁.2.cache t = some (T', σr', k₀, some sIdx)) ∧
                  (es.g.epoch P + 1 ≠ t → (∃ ss₀, ss = .inl ss₀) ∧ ∃ k₀, p₁.2.cache (es.g.epoch P + 1) = some (T', σr', k₀, none)))
              (((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false).startSend
                s₁ P (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root r).run es.h) := by
            have hstart_rw : ((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false).startSend
                s₁ P (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root r) =
              ((match r with | some c => pure c | none => StateT.lift (_root_.CryptoGames.SM.Construction.sampleT CCoins)) >>= fun coins => do
                let (σr', k₀, sid) ← rootFSMulti prng ⟨authH, some (l - 1), t⟩ (es.g.epoch P + 1) (cka.send (es.g.st P).γ coins).2.2 (es.g.st P).root
                let optIdx ← regSessOptMulti sid
                modify fun s => { s with cache := Function.update s.cache (es.g.epoch P + 1) (some ((cka.send (es.g.st P).γ coins).2.1, σr', k₀, optIdx)) }
                pure (some ((cka.send (es.g.st P).γ coins).1, (cka.send (es.g.st P).γ coins).2.1, σr',
                  match optIdx with | none => .inl ((ShiftedFS Pt C ℓ encT idOf).initSender k₀) | some sIdx => .inr sIdx))) := by
              cases r <;> rfl
            rw [hstart_rw, StateT.run_bind]
            have hCoins : PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ) (fun (p₀ : CCoins × ShiftedHState Pt RSt I) σ₀ => p₀.2 = es.h ∧ σ₀ = σ)
                ((match r with | some c => (pure c : StateT (ShiftedHState Pt RSt I) _ CCoins) | none => StateT.lift (_root_.CryptoGames.SM.Construction.sampleT CCoins)).run es.h) := by
              cases r with
              | some _ => exact PubMainRel.pure fun _ hσ₀ => ⟨rfl, hσ₀⟩
              | none => exact PubMainRel.stateT_lift_sampleT C ℓ encT idOf N es.h
            refine hCoins.bind fun ⟨coins, h_c⟩ => ?_
            intro rc₀ σ₀ ⟨hh_c, hσ₀⟩ z₀ hz₀; subst hh_c σ₀; simp only [StateT.run_bind] at hz₀
            refine (PubMainRel.bind (Post := fun p σ' =>
                σ' = σ ∧ p.2.book = es.h.book ∧
                ∀ γ' T' σr' ss, p.1 = some (γ', T', σr', ss) →
                  (∀ t0, t0 ≠ es.g.epoch P + 1 → p.2.cache t0 = es.h.cache t0) ∧
                  (es.g.epoch P + 1 = t → ∃ k₀ sIdx, ss = .inr sIdx ∧ p.2.cache t = some (T', σr', k₀, some sIdx)) ∧
                  (es.g.epoch P + 1 ≠ t → (∃ ss₀, ss = .inl ss₀) ∧ ∃ k₀, p.2.cache (es.g.epoch P + 1) = some (T', σr', k₀, none)))
              (rootFSMulti_main_preserves C ℓ encT idOf N prng ⟨authH, some (l - 1), t⟩ (es.g.epoch P + 1)
                (cka.send (es.g.st P).γ coins).2.2 (es.g.st P).root es.h (Pre := fun σ₀ => σ₀ = σ))
              fun ⟨⟨σr', k₀, sid⟩, h_r⟩ => ?_) rc₀ σ rfl z₀ hz₀
            cases sid with
            | none =>
              simp only [regSessOptMulti, pure_bind, StateT.run_modify, StateT.run_pure]
              refine PubMainRel.pure fun _ ⟨hca_r, hbk_r, hsid_t, _, hσ₀⟩ => ⟨hσ₀, hbk_r, fun _ _ _ _ hEq => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨fun _ hne => by simp [Function.update_of_ne hne, hca_r], fun ht => by have := hsid_t ht; simp at this,
                fun _ => ⟨⟨_, rfl⟩, k₀, by simp [Function.update_self]⟩⟩
            | some Ik =>
              simp only [regSessOptMulti, map_eq_bind_pure_comp, bind_assoc, Function.comp, StateT.run_bind]
              refine (regSessMulti_main_preserves C ℓ encT idOf N Ik h_r).bind fun ⟨sIdx, _⟩ => ?_
              simp only [StateT.run_modify, StateT.run_pure, pure_bind]
              refine PubMainRel.pure fun _ ⟨hca_s, hbk_s, hca_r, hbk_r, _, hsid_nt, hσ₀⟩ => ⟨hσ₀, hbk_s.trans hbk_r, fun _ _ _ _ hEq => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨fun _ hne => by simp [Function.update_of_ne hne, hca_s, hca_r],
                fun ht => ⟨k₀, sIdx, rfl, by subst ht; simp [Function.update_self]⟩, fun hnt => absurd (hsid_nt hnt) (by simp)⟩
          have hvSend_unfold : (vSend (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false) s₁ P (s₁.st P) m none r) =
            ((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false).startSend
              s₁ P (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root r >>= fun startOpt =>
              match startOpt with
              | none => pure none
              | some (γ', T', σr', ss) =>
                let st₁ : ShiftedVP Γ Pt RSt := { (s₁.st P) with tcur := es.g.epoch P + 1, γ := γ', curCkaMsg := some T', root := σr', vS := some ss }
                let hdr : Header Pt := (st₁.tcur, st₁.curCkaMsg)
                match st₁.vS with
                | none => pure (some (st₁, (hdr, default)))
                | some v => do
                  match ← (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false).fsSend s₁ P st₁.tcur v hdr m none with
                  | none => pure none | some (v', e) => pure (some ({ st₁ with vS := some v' }, (hdr, e)))) := by
            dsimp only [vSend]
            have hstP : s₁.st P = es.g.st P := hsb_st ▸ rfl
            have htcurP : (s₁.st P).tcur = es.g.epoch P := by rw [hstP, hact.st_tcur P]
            have hguard : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = true := by rw [hstP, hact.st_id P, hact.st_tcur P]; exact hsend1
            simp only [hguard, ↓reduceIte]
            have hstart_eq : (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false).startSend
                s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ (s₁.st P).root r =
              (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false).startSend
                s₁ P (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root r := by rw [hstP, hact.st_tcur P]
            rw [hstart_eq]; refine congrArg _ (funext fun x => ?_)
            rcases x with _ | ⟨_, _, _, _⟩
            · simp only [pure_bind]
            · simp only [pure_bind, htcurP]; exact congrArg (Bind.bind _) (funext fun y => by rcases y with _ | ⟨_, _⟩ <;> rfl)
          have hFullVSend : PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ)
              (fun p σ' => match p.1 with
                | none => True
                | some (st', c) =>
                  ShiftedActiveInv l t { es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false, h := p.2 } σ')
              ((vSend (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false) s₁ P (s₁.st P) m none r).run es.h) := by
            rw [hvSend_unfold, StateT.run_bind]
            refine hStep1.bind fun ⟨startOpt, h₁⟩ => ?_
            rcases startOpt with _ | ⟨γ', T', σr', ss⟩
            · simp only [StateT.run_pure]; exact PubMainRel.pure fun _ _ => trivial
            · intro rc₁ σ₁ ⟨hσ₁, hbk₁, hstart_fn⟩ z₁ hz₁; subst σ₁; dsimp only at hbk₁ hstart_fn
              rcases hstart_fn γ' T' σr' ss rfl with ⟨hca_ne₁, hstart_t, hstart_nt⟩
              let st₁ : ShiftedVP Γ Pt RSt := { (s₁.st P) with tcur := es.g.epoch P + 1, γ := γ', curCkaMsg := some T', root := σr', vS := some ss }
              have hs₁_epP : s₁.epoch P = es.g.epoch P + 1 := by simp [s₁, hsb_ep, Function.update_self]
              have hs₁_epQ : ∀ Q, Q ≠ P → s₁.epoch Q = es.g.epoch Q := fun Q hQP => by simp [s₁, hsb_ep, Function.update_of_ne hQP]
              have hs₁_idxP : s₁.idx P = 0 := by simp [s₁, hsb_idx, Function.update_self]
              have hs₁_idxQ : ∀ Q, Q ≠ P → s₁.idx Q = es.g.idx Q := fun Q hQP => by simp [s₁, hsb_idx, Function.update_of_ne hQP]
              have hhon_before_t : es.g.epoch P + 1 = t → honOpt t es.h = none := fun hep1_t => by
                have hPS := eq_senderOf_of_sendsIn (hep1_t ▸ hsend1)
                simp [honOpt, hact.cache_pre (by rw [← hPS]; omega)]
              have hpre : ShiftedActiveInv l t { es with g := { s₁ with st := Function.update s₁.st P st₁ }, h := h₁ } σ :=
                { abort_false := hact.abort_false, win_false := by simp [s₁, hsb_win],
                  st_id := fun Q => by
                    by_cases hQP : Q = P
                    · subst Q; simp [st₁, s₁, hsb_st, hact.st_id]
                    · simp [s₁, hsb_st, Function.update_of_ne hQP, hact.st_id],
                  st_tcur := fun Q => by
                    by_cases hQP : Q = P
                    · subst Q; simp [st₁, hs₁_epP]
                    · simp only [Function.update_of_ne hQP, hs₁_epQ Q hQP, s₁, hsb_st, hsb_ep]; exact hact.st_tcur Q,
                  tL_mem := hsb_tL, leaks_ok := hs₁_leaks,
                  trans_hdr := fun r₀ hr₀ => by
                    simp only [s₁, hsb_tr] at hr₀; rcases hact.trans_hdr r₀ hr₀ with ⟨h1, h2⟩
                    refine ⟨h1, le_trans h2 ?_⟩
                    by_cases hSP : r₀.pos.sender = P
                    · rw [hSP, hs₁_epP]; rw [hSP] at h2; omega
                    · rw [hs₁_epQ _ hSP],
                  cache_pre := fun hep_lt => by
                    have hne_t : t ≠ es.g.epoch P + 1 := fun heq => by
                      have hPS := eq_senderOf_of_sendsIn (heq ▸ hsend1); rw [← hPS, hs₁_epP] at hep_lt; omega
                    rw [hca_ne₁ t hne_t]; apply hact.cache_pre
                    by_cases hSP : Party.senderOf t = P
                    · rw [hSP, hs₁_epP] at hep_lt; rw [hSP]; omega
                    · rwa [hs₁_epQ _ hSP] at hep_lt,
                  cache_t_some := fun Tc σc k optIdx hc => by
                    by_cases ht_eq : es.g.epoch P + 1 = t
                    · rcases hstart_t ht_eq with ⟨k₀, sIdx, _, hca_t⟩; rw [hca_t] at hc
                      simp only [Option.some.injEq, Prod.mk.injEq] at hc; exact ⟨sIdx, hc.2.2.2.symm⟩
                    · rw [hca_ne₁ t (Ne.symm ht_eq)] at hc; exact hact.cache_t_some Tc σc k optIdx hc,
                  cache_other_none := fun t0 hnt0 Tc σc k optIdx hc => by
                    by_cases ht0_eq : t0 = es.g.epoch P + 1
                    · subst ht0_eq; rcases (hstart_nt hnt0).2 with ⟨k₀, hca_nt⟩; rw [hca_nt] at hc
                      simp only [Option.some.injEq, Prod.mk.injEq] at hc; exact hc.2.2.2.symm
                    · rw [hca_ne₁ t0 ht0_eq] at hc; exact hact.cache_other_none t0 hnt0 Tc σc k optIdx hc,
                  vS_inr := fun Q sIdx hv => by
                    by_cases hQP : Q = P
                    · subst Q; simp only [Function.update_self, st₁, Option.some.injEq] at hv; subst hv
                      have hep1_t : es.g.epoch P + 1 = t := by by_contra hnt; rcases (hstart_nt hnt).1 with ⟨_, hss⟩; exact nomatch hss
                      rcases hstart_t hep1_t with ⟨_, sIdx', hss_eq, hca_t⟩; injection hss_eq with hs_eq; subst hs_eq
                      exact ⟨eq_senderOf_of_sendsIn (hep1_t ▸ hsend1), by simp [honOpt, hca_t], Or.inl (hs₁_epP.trans hep1_t)⟩
                    · simp only [Function.update_of_ne hQP, s₁, hsb_st] at hv
                      rcases hact.vS_inr Q sIdx hv with ⟨hQS, hhon_es, hep_or⟩
                      have hne_t : es.g.epoch P + 1 ≠ t := fun heq => hQP (hQS.trans (eq_senderOf_of_sendsIn (heq ▸ hsend1)).symm)
                      exact ⟨hQS, by rw [honOpt, hca_ne₁ t (Ne.symm hne_t)]; exact hhon_es, by simpa [hs₁_epQ Q hQP] using hep_or⟩,
                  sender_at_t := fun hep_t => by
                    by_cases hPS : P = Party.senderOf t
                    · have hep1_t : es.g.epoch P + 1 = t := by rw [← hs₁_epP, hPS, hep_t]
                      rcases hstart_t hep1_t with ⟨_, sIdx, hss_eq, hca_t⟩
                      have hcnt0 : ((h₁.book sIdx).getD {}).fsCount = 0 := by rw [hbk₁]; exact (hact.non_hon_empty sIdx (by simp [hhon_before_t hep1_t])).1
                      exact ⟨sIdx, by simp [honOpt, hca_t], by simp [← hPS, st₁, hss_eq],
                        by rw [← hPS, hs₁_idxP, hcnt0]⟩
                    · have hep_es : es.g.epoch (Party.senderOf t) = t := by rwa [hs₁_epQ _ (Ne.symm hPS)] at hep_t
                      have hne_t : es.g.epoch P + 1 ≠ t := fun heq => hPS (eq_senderOf_of_sendsIn (heq ▸ hsend1))
                      rcases hact.sender_at_t hep_es with ⟨sIdx, hhon_es, hv_es, hidx_es⟩
                      exact ⟨sIdx, by rw [honOpt, hca_ne₁ t (Ne.symm hne_t)]; exact hhon_es,
                        by simpa [Function.update_of_ne (Ne.symm hPS), s₁, hsb_st] using hv_es,
                        by rw [hs₁_idxQ _ (Ne.symm hPS), hbk₁]; exact hidx_es⟩,
                  sender_cka_at_t := fun hep_t => by
                    by_cases hPS : P = Party.senderOf t
                    · have hep1_t : es.g.epoch P + 1 = t := by rw [← hs₁_epP, hPS, hep_t]
                      rcases hstart_t hep1_t with ⟨k₀, sIdx, _, hca_t⟩
                      exact ⟨T', σr', k₀, sIdx, hca_t, by simp [← hPS, st₁]⟩
                    · have hep_es : es.g.epoch (Party.senderOf t) = t := by rwa [hs₁_epQ _ (Ne.symm hPS)] at hep_t
                      have hne_t : t ≠ es.g.epoch P + 1 := fun heq => hPS (eq_senderOf_of_sendsIn (heq.symm ▸ hsend1))
                      rcases hact.sender_cka_at_t hep_es with ⟨Tc, σc, k₀, sIdx, hca_es, hcur_es⟩
                      exact ⟨Tc, σc, k₀, sIdx, (hca_ne₁ t hne_t).trans hca_es,
                        by simpa [Function.update_of_ne (Ne.symm hPS), s₁, hsb_st] using hcur_es⟩,
                  trans_t_hdr := fun r₀ hr₀ hrs hre => by
                    simp only [s₁, hsb_tr] at hr₀
                    have hle := (hact.trans_hdr r₀ hr₀).2; rw [hrs, hre] at hle
                    have hne_t : t ≠ es.g.epoch P + 1 := fun heq => by
                      have hPS := eq_senderOf_of_sendsIn (heq.symm ▸ hsend1); rw [← hPS] at hle; omega
                    rcases hact.trans_t_hdr r₀ hr₀ hrs hre with ⟨Tc, σc, k₀, sIdx, hca_es, hr_hdr⟩
                    exact ⟨Tc, σc, k₀, sIdx, (hca_ne₁ t hne_t).trans hca_es, hr_hdr⟩,
                  vR_target := fun Q rsv hv => by
                    have hv_es : (es.g.st Q).vR t = some rsv := by
                      by_cases hQP : Q = P
                      · subst Q; simpa [st₁, s₁, hsb_st, Function.update_self] using hv
                      · simpa [s₁, hsb_st, Function.update_of_ne hQP] using hv
                    rcases hact.vR_target Q rsv hv_es with ⟨sIdx, rfl, hhon_es⟩
                    have hne_t : es.g.epoch P + 1 ≠ t := fun heq => by rw [hhon_before_t heq] at hhon_es; exact nomatch hhon_es
                    exact ⟨sIdx, rfl, by rw [honOpt, hca_ne₁ t (Ne.symm hne_t)]; exact hhon_es⟩,
                  vR_other := fun Q t0 rsv hnt0 hv => hact.vR_other Q t0 rsv hnt0 (by
                    by_cases hQP : Q = P
                    · subst Q; simpa [st₁, s₁, hsb_st, Function.update_self] using hv
                    · simpa [s₁, hsb_st, Function.update_of_ne hQP] using hv),
                  non_hon_empty := fun sIdx hh₁ => by
                    rw [hbk₁]; by_cases ht_eq : es.g.epoch P + 1 = t
                    · exact hact.non_hon_empty sIdx (by simp [hhon_before_t ht_eq])
                    · exact hact.non_hon_empty sIdx (by rwa [honOpt, hca_ne₁ t (Ne.symm ht_eq)] at hh₁),
                  hon_book := fun sIdx hh₁ => by
                    by_cases ht_eq : es.g.epoch P + 1 = t
                    · have hPS := eq_senderOf_of_sendsIn (ht_eq ▸ hsend1)
                      have hempty := hact.non_hon_empty sIdx (by simp [hhon_before_t ht_eq])
                      exact ⟨fun _ _ _ hm => (by rw [hbk₁, hempty.2] at hm; exact nomatch hm),
                        fun r₀ hr₀ hrs hre => (by
                          simp only [s₁, hsb_tr] at hr₀; have hle := (hact.trans_hdr r₀ hr₀).2; rw [hrs, ← hPS, hre] at hle; omega)⟩
                    · rw [hbk₁]; simpa [s₁, hsb_tr] using hact.hon_book sIdx (by rwa [honOpt, hca_ne₁ t (Ne.symm ht_eq)] at hh₁),
                  router_last := fun sIdx => by rw [hbk₁]; exact hact.router_last sIdx,
                  router_corr := fun sIdx c₀ hc => by
                    rcases hact.router_corr sIdx c₀ hc with ⟨hh_es, hle_es, ⟨lk₀, hlk₀, htle₀⟩, hcp_es⟩
                    have hne_t : es.g.epoch P + 1 ≠ t := fun heq => by rw [hhon_before_t heq] at hh_es; exact nomatch hh_es
                    rcases hsb_tL_mono lk₀ hlk₀ with ⟨lk₁, hlk₁, hle₀₁⟩
                    exact ⟨by rw [honOpt, hca_ne₁ t (Ne.symm hne_t)]; exact hh_es, hbk₁ ▸ hle_es,
                      ⟨lk₁, hlk₁, le_trans htle₀ hle₀₁⟩, by simpa [s₁, hsb_tr, hsb_cp] using hcp_es⟩ }
              exact fsSend_and_record_main_safe C ℓ encT idOf N cka prng Δcka l t authH hAdm es s₁ P st₁ m h₁ σ
                hpre (hs₁_epP ▸ hsend1) rc₁ σ rfl z₁ hz₁
          refine ((PubMainRel.liftH C ℓ encT idOf N _ es hFullVSend).bind
            (Post := fun p σ' => ShiftedSafe l t p.2 σ') fun ⟨out, _⟩ => ?_) rc σ rfl z hz
          rcases out with _ | ⟨_, _⟩
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubMainRel.pure fun _ _ => Or.inl rfl
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact PubMainRel.pure fun _ ⟨hes₁, hInv⟩ => hes₁ ▸ Or.inr hInv

private theorem challE_hooksFSMulti_main_safe (qep : ℕ)
    (q_ch : Party × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) × Option CCoins)
    (es : ShiftedEState Γ Pt RSt I ℓ) :
    PubMainRel C ℓ encT idOf N (fun σ => ShiftedSafe l t es σ) (fun p σ' => ShiftedSafe l t p.2 σ')
      ((challE (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false)
        (2 + Δcka) qep (⟨true, some (l - 1), t⟩ : Mode).cfg (⟨true, some (l - 1), t⟩ : Mode).policy q_ch).run es) := by
  rcases q_ch with ⟨P, _, _, r⟩; unfold challE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hguard : (es.abort || es.g.win) = true
  · simp only [hguard, ↓reduceIte, StateT.run_pure]; exact PubMainRel.pure fun _ h => h
  · simp only [Bool.not_eq_true _ |>.mp hguard, Bool.false_eq_true, ↓reduceIte]
    cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
    | none => simp only [StateT.run_pure]; exact PubMainRel.pure fun _ h => h
    | some _ => simp only [Mode.cfg, Config.auth, Bool.not_false, Bool.or_true, ↓reduceIte, StateT.run_pure]; exact PubMainRel.pure fun _ h => h

private theorem deliverE_hooksFSMulti_main_safe (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (q_dl : Party × (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))) (es : ShiftedEState Γ Pt RSt I ℓ) :
    PubMainRel C ℓ encT idOf N (fun σ => ShiftedSafe l t es σ) (fun p σ' => ShiftedSafe l t p.2 σ')
      ((deliverE (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false)
        maxForwardJumps (⟨true, some (l - 1), t⟩ : Mode).cfg q_dl).run es) := by
  rcases q_dl with ⟨P, c⟩; intro rc σ hSafe z hz
  rcases hSafe with hab | hact
  · simp only [deliverE, hab, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl hab
  · simp only [deliverE, hact.abort_false, hact.win_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hit : es.g.inTransit P.other c with
    | none =>
      simp only [hit, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inr hact
    | some r =>
      have ⟨hr_mem, hr_send, hr_ct⟩ : r ∈ es.g.trans ∧ r.pos.sender = P.other ∧ r.ct = c := by
        unfold GameState.inTransit at hit
        have hpred := List.find?_some hit; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
        exact ⟨List.mem_of_find?_eq_some hit, hpred.1, hpred.2⟩
      have hc_ep : c.1.1 = r.pos.epoch := by rw [← hr_ct]; exact (hact.trans_hdr r hr_mem).1
      simp only [hit, Mode.cfg, ↓reduceIte, Config.auth, Bool.false_and, StateT.run_bind] at hz
      refine ((PubMainRel.liftH C ℓ encT idOf N _ es (vRecv_hooksFSMulti_main_step C ℓ encT idOf N cka prng
          Δcka l t authH hAdm es σ hact P c (some r)
          (fun _ ht _ => Or.inl ⟨r, hr_mem, hr_send, by rw [hr_ct], hc_ep.symm.trans ht⟩) (fun h => nomatch h))).bind
        (Post := fun p σ' => ShiftedSafe l t p.2 σ') fun ⟨ro, es₁⟩ => ?_) rc σ rfl z hz
      rcases ro with _ | (_ | ⟨st', t', i', m'⟩)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubMainRel.pure fun _ _ => Or.inl rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        exact PubMainRel.pure fun _ ⟨hes₁, hv_none, _⟩ => hes₁ ▸ Or.inr (hv_none trivial)
      · simp only [commitE, hooksFSMulti, StateT.run_bind, liftH_pure_run, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          StateT.run_pure, StateT.run_modify, pure_bind]
        refine PubMainRel.pure fun σ' ⟨hes₁, _, hv_some⟩ => ?_
        rcases hv_some st' t' i' m' rfl with ⟨ht'_eq, hnsend, hle_ep, hid', htcur', hcur', hvS', hca₂, hlast₂, hcnt₂,
          hcorr₂, hnh₂, hvR_t', hvR_nt', hsub₂, h_at_t⟩
        have ht'_pos : t' = r.pos.epoch := ht'_eq.trans hc_ep; rw [hes₁]
        exact Or.inr (accept_main_preserves ℓ l t hact P st' r.pos es₁.h (ht'_pos ▸ hnsend) (ht'_pos ▸ hle_ep) hid'
          (ht'_pos ▸ htcur') hcur' hvS' hca₂ hlast₂ hcnt₂ hcorr₂ hnh₂ hvR_t' hvR_nt' hsub₂ fun hpos_t sIdx hhon cnt hdr₀ e₀ hm => by
            rcases h_at_t (ht'_pos.trans hpos_t) with ⟨hPR, hi'_eq, _, hno_i', _⟩
            have hidx_eq : r.pos.idx = i' := by
              have hct2 := ((hact.hon_book sIdx hhon).2 r hr_mem (by rw [hr_send, hPR, other_receiverOf]) hpos_t).1
              rw [hr_ct] at hct2; exact hct2.symm.trans hi'_eq.symm
            exact hidx_eq ▸ hno_i' sIdx hhon cnt hdr₀ e₀ hm)

-- Unified post-`vRecv` commit/reject tail shared by `injectEGen` (`b1 = false/true`) and `deliverForgeEGen` (`b1 = false/true`):
private theorem forge_post_vRecv_safe (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (es : ShiftedEState Γ Pt RSt I ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : ShiftedActiveInv l t es σ) (P : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (triv : Pos → Bool)
    (htriv_of_corr : ∀ i' c₀, (∃ lk, es.g.tL = some lk ∧ t ≤ lk) →
      (∀ r ∈ es.g.trans, r.pos.sender = Party.senderOf t → r.pos.epoch = t → c₀ < r.pos.idx → r.pos ∈ es.g.comp) →
      c₀ < i' → triv ⟨Party.senderOf t, t, i'⟩ = true)
    (h_rogue_guard : c.1.1 = es.g.epoch P + 1 → c.1.1 = t → P.sendsIn t = false →
      (∃ r ∈ es.g.trans, r.pos.sender = P.other ∧ r.ct.1 = c.1 ∧ r.pos.epoch = t) ∨ es.g.safeInj 2 = true)
    (hit_false : (es.g.inTransit P.other c).isSome = false)
    (w_vr : _) (hw_vr : w_vr ∈ support (runPubIdeal C ℓ encT idOf N false
      ((vRecv (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false)
        es.g P (es.g.st P) c none).run es.h) rc σ))
    (w_out : ShiftedEState Γ Pt RSt I ℓ × (ℕ → Option (IdealHSt Pt ℓ)))
    (h_none : w_vr.1.1.1 = none → w_out.1.abort = true)
    (h_rej : w_vr.1.1.1 = some none → w_out = ({ es with h := w_vr.1.1.2 }, w_vr.2))
    (h_acc : ∀ st' t' i' m', w_vr.1.1.1 = some (some (st', t', i', m')) →
      w_out = ({ es with h := w_vr.1.1.2 }, w_vr.2) ∨
      (triv ⟨P.other, t', i'⟩ = true ∧
        let s₁ := es.g.accept P st' ⟨P.other, t', i'⟩
        w_out = ({ es with g := { s₁ with st := Function.update s₁.st P st' }, h := w_vr.1.1.2 }, w_vr.2)) ∨
      (triv ⟨P.other, t', i'⟩ = false ∧ t' = t)) :
    ShiftedSafe l t w_out.1 w_out.2 := by
  have hv := vRecv_hooksFSMulti_main_step C ℓ encT idOf N cka prng Δcka l t authH hAdm es σ hact P c none h_rogue_guard (fun _ => hit_false) rc σ rfl w_vr hw_vr
  cases hro : w_vr.1.1.1 with
  | none => exact Or.inl (h_none hro)
  | some ro =>
    cases ro with
    | none => rcases Prod.mk.inj (h_rej hro) with ⟨h1, h2⟩; rw [h1, h2]; exact Or.inr (hv.1 hro)
    | some tup =>
      rcases tup with ⟨st', t', i', m'⟩
      rcases hv.2 st' t' i' m' hro with ⟨_, hnsend, hle_ep, hid', htcur', hcur', hvS', hca₂, hlast₂, hcnt₂, hcorr₂, hnh₂, hvR_t', hvR_nt', hsub₂, h_at_t⟩
      rcases h_acc st' t' i' m' hro with heq | ⟨_, heq⟩ | ⟨htriv_f, ht_eq⟩
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩; rw [h1, h2]
        exact Or.inr (shiftedActiveInv_of_book_shrink ℓ hact w_vr.1.1.2 hca₂ hlast₂ hcnt₂ hcorr₂ hnh₂ hsub₂)
      · rcases Prod.mk.inj heq with ⟨h1, h2⟩; rw [h1, h2]
        exact Or.inr (accept_main_preserves ℓ l t hact P st' ⟨P.other, t', i'⟩ w_vr.1.1.2 hnsend hle_ep hid' htcur' hcur' hvS'
          hca₂ hlast₂ hcnt₂ hcorr₂ hnh₂ hvR_t' hvR_nt' hsub₂ fun ht_eq => (h_at_t ht_eq).2.2.2.1)
      · rcases h_at_t ht_eq with ⟨hPR, _, _, _, hforged⟩
        rcases hforged rfl with ⟨sIdx, c₀, _, hc₀, hlt⟩
        rcases hcorr₂ sIdx c₀ hc₀ with ⟨_, _, htL, hcp⟩
        have htr := htriv_of_corr i' c₀ htL hcp hlt
        have hpos : (⟨P.other, t', i'⟩ : Pos) = ⟨Party.senderOf t, t, i'⟩ := by simp [hPR, ht_eq]
        rw [← hpos, htriv_f] at htr; exact nomatch htr

private theorem injectEGen_hooksFSMulti_main_safe (b1 : Bool) (qep : ℕ) (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (q_ij : Party × (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))) (es : ShiftedEState Γ Pt RSt I ℓ) :
    PubMainRel C ℓ encT idOf N (fun σ => ShiftedSafe l t es σ) (fun p σ' => ShiftedSafe l t p.2 σ')
      ((_root_.CryptoGames.SM.Engine.injectEGen b1
        (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false)
        (2 + Δcka) qep t (⟨true, some (l - 1), t⟩ : Mode).cfg q_ij).run es) := by
  rcases q_ij with ⟨P, c⟩; intro rc σ hSafe z hz
  cases b1
  · simp only [_root_.CryptoGames.SM.Engine.injectEGen, Bool.false_eq_true, ↓reduceIte, injectE,
      StateT.run_bind, StateT.run_get, pure_bind] at hz
    rcases hSafe with hab | hact
    · simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inl hab
    · by_cases hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj (2 + Δcka))) = true
      · simp only [hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact Or.inr hact
      · simp only [Bool.not_eq_true] at hguard; simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hz
        have hit_f : (es.g.inTransit P.other c).isSome = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hguard).1).2
        have hsafe : es.g.safeInj (2 + Δcka) = true := by simpa using (Bool.or_eq_false_iff.mp hguard).2
        simp only [StateT.run_bind, liftH_run_eq, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨_, ⟨w_vr, hw_vr, hw_lp⟩, hw_fin⟩
        simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
        refine forge_post_vRecv_safe C ℓ encT idOf N cka prng Δcka l t authH hAdm es rc σ hact P c
          (es.g.trivial (2 + Δcka))
          (fun _ _ htL hcp hlt => trivial_true_of_corr_inv (Δ₀ := 2 + Δcka) (by omega) htL hcp hlt)
          (fun _ _ _ => Or.inr (safeInj_two_of_safeInj_add hsafe)) hit_f w_vr hw_vr (z.1.1.2, z.2)
          (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
          (fun h => by simp only [h, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
          (fun st' t' i' m' h => by
            simp only [h] at hw_fin; by_cases hcap : qep + 1 < t'
            · simp only [hcap, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
            · simp only [hcap, ↓reduceIte] at hw_fin
              by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ = true
              · simp only [htriv, ↓reduceIte] at hw_fin; dsimp only [commitE, hooksFSMulti] at hw_fin
                simp only [StateT.run_bind, liftH_run_eq, StateT.run_pure, pure_bind, StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inr (Or.inl ⟨htriv, rfl⟩)
              · simp only [Bool.not_eq_true] at htriv; by_cases ht_eq : t' = t
                · exact Or.inr (Or.inr ⟨htriv, ht_eq⟩)
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte, Mode.cfg, Config.auth, beq_iff_eq, ht_eq, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl)
  · simp only [_root_.CryptoGames.SM.Engine.injectEGen, ↓reduceIte, _root_.CryptoGames.SM.Construction.DeliverForge.injectEB1,
      StateT.run_bind, StateT.run_get, pure_bind] at hz
    rcases hSafe with hab | hact
    · simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inl hab
    · by_cases hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 2)) = true
      · simp only [hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact Or.inr hact
      · simp only [Bool.not_eq_true] at hguard; simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hz
        have hit_f : (es.g.inTransit P.other c).isSome = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hguard).1).2
        have hsafe2 : es.g.safeInj 2 = true := by simpa using (Bool.or_eq_false_iff.mp hguard).2
        simp only [StateT.run_bind, liftH_run_eq, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨_, ⟨w_vr, hw_vr, hw_lp⟩, hw_fin⟩
        simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
        refine forge_post_vRecv_safe C ℓ encT idOf N cka prng Δcka l t authH hAdm es rc σ hact P c
          (_root_.CryptoGames.SM.Construction.DeliverForge.trivB1 t es.g)
          (fun _ _ htL hcp hlt => by simp [_root_.CryptoGames.SM.Construction.DeliverForge.trivB1, trivial_true_of_corr_inv (Δ₀ := 2) (by omega) htL hcp hlt])
          (fun _ _ _ => Or.inr hsafe2) hit_f w_vr hw_vr (z.1.1.2, z.2)
          (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
          (fun h => by simp only [h, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
          (fun st' t' i' m' h => by
            simp only [h] at hw_fin; by_cases hcap : qep + 1 < t'
            · simp only [hcap, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
            · simp only [hcap, ↓reduceIte] at hw_fin
              by_cases htriv : _root_.CryptoGames.SM.Construction.DeliverForge.trivB1 t es.g ⟨P.other, t', i'⟩ = true
              · simp only [htriv, ↓reduceIte] at hw_fin; dsimp only [commitE, hooksFSMulti] at hw_fin
                simp only [StateT.run_bind, liftH_run_eq, StateT.run_pure, pure_bind, StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inr (Or.inl ⟨htriv, rfl⟩)
              · simp only [Bool.not_eq_true] at htriv; by_cases ht_eq : t' = t
                · exact Or.inr (Or.inr ⟨htriv, ht_eq⟩)
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte, Mode.cfg, Config.auth, beq_iff_eq, ht_eq, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl)

private theorem corrEShiftedPaper_hooksFSMulti_main_safe (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (P : Party) (es : ShiftedEState Γ Pt RSt I ℓ) :
    PubMainRel C ℓ encT idOf N (fun σ => ShiftedSafe l t es σ) (fun p σ' => ShiftedSafe l t p.2 σ')
      ((corrEShiftedPaper l (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
        ⟨authH, some (l - 1), t⟩ false false) (⟨true, some (l - 1), t⟩ : Mode).policy P).run es) := by
  intro rc σ hSafe z hz; unfold corrEShiftedPaper at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hSafe with hab | hact
  · simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact Or.inl hab
  · by_cases hguard : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
    · simp only [hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inr hact
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte, Mode.policy] at hz
      set s₁ := _root_.CryptoGames.SM.Construction.DeliverForge.afterCorrShifted l es.g P
      by_cases hdoom : ((Policy.mk true (some (l - 1)) t).leakDoom es.g s₁ || (Policy.mk true (some (l - 1)) t).corrDoom es.g P) = true
      · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
      · simp only [Bool.not_eq_true] at hdoom
        have hleak_ok := leaks_ok_of_leakDoom_false (Bool.or_eq_false_iff.mp hdoom).1
        have hs₁_tL_mem : ∀ lk, s₁.tL = some lk → lk ∈ s₁.leaks := fun lk hlk => by
          simp only [s₁, _root_.CryptoGames.SM.Construction.DeliverForge.afterCorrShifted, GameState.leak, Option.some.injEq] at hlk ⊢
          subst hlk; exact List.mem_cons_self
        have hs₁_tL_mono : ∀ lk₀, es.g.tL = some lk₀ → ∃ lk₁, s₁.tL = some lk₁ ∧ lk₀ ≤ lk₁ := fun lk₀ hlk₀ => by
          simp only [s₁, _root_.CryptoGames.SM.Construction.DeliverForge.afterCorrShifted, GameState.leak]
          exact ⟨_, rfl, le_maxOpt_of_some hlk₀ _⟩
        have hs₁_comp_sub : ∀ pos ∈ es.g.comp, pos ∈ s₁.comp := fun pos hm => by
          simp only [s₁, _root_.CryptoGames.SM.Construction.DeliverForge.afterCorrShifted, GameState.leak]; exact List.mem_append_right _ hm
        simp only [hdoom, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hz
        have hBase : ∀ (h' : ShiftedHState Pt RSt I) (σ' : ℕ → Option (IdealHSt Pt ℓ)),
            h'.cache = es.h.cache →
            (∀ s, ((h'.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount) →
            (∀ s, ((h'.book s).getD {}).fsTrans = ((es.h.book s).getD {}).fsTrans) →
            (∀ s, sessLastIdx σ' s = ((h'.book s).getD {}).fsCount) →
            (∀ s c₀, sessCorrAt σ' s = some c₀ → CorrInv t s₁ h' s c₀) →
            ShiftedActiveInv l t { es with g := s₁, h := h' } σ' := fun h' σ' hca hcnt htr hlast hcorr => by
          have hhon_eq : honOpt t h' = honOpt t es.h := by simp [honOpt, hca]
          exact
            { abort_false := hact.abort_false, win_false := hact.win_false, st_id := hact.st_id,
              st_tcur := hact.st_tcur, tL_mem := hs₁_tL_mem, leaks_ok := hleak_ok, trans_hdr := hact.trans_hdr,
              cache_pre := fun h => hca ▸ hact.cache_pre h, cache_t_some := fun _ _ _ _ hc => hact.cache_t_some _ _ _ _ (hca ▸ hc),
              cache_other_none := fun t0 hne _ _ _ _ hc => hact.cache_other_none t0 hne _ _ _ _ (hca ▸ hc),
              vS_inr := fun Q s hv => by rw [hhon_eq]; exact hact.vS_inr Q s hv,
              sender_at_t := fun hep => by
                rcases hact.sender_at_t hep with ⟨s₀, hh₀, hv₀, hi₀⟩
                exact ⟨s₀, hhon_eq.trans hh₀, hv₀, hi₀.trans (hcnt s₀).symm⟩,
              sender_cka_at_t := fun hep => by rw [hca]; exact hact.sender_cka_at_t hep,
              trans_t_hdr := fun r hr hs he => by rw [hca]; exact hact.trans_t_hdr r hr hs he,
              vR_target := fun Q rsv hv => by rw [hhon_eq]; exact hact.vR_target Q rsv hv,
              vR_other := hact.vR_other,
              non_hon_empty := fun s hh => ⟨(hcnt s).trans (hact.non_hon_empty s (hhon_eq ▸ hh)).1, (htr s).trans (hact.non_hon_empty s (hhon_eq ▸ hh)).2⟩,
              hon_book := fun s hh => ⟨fun cnt hdr₀ e₀ hm => (hact.hon_book s (hhon_eq ▸ hh)).1 cnt hdr₀ e₀ (htr s ▸ hm),
                fun r hr hs he => let ⟨h1, h2⟩ := (hact.hon_book s (hhon_eq ▸ hh)).2 r hr hs he; ⟨h1, hcnt s ▸ h2⟩⟩,
              router_last := hlast, router_corr := hcorr }
        have hNoQuery : ShiftedActiveInv l t { es with g := s₁, h := es.h } σ :=
          hBase es.h σ rfl (fun _ => rfl) (fun _ => rfl) hact.router_last fun s c₀ hc => by
            rcases hact.router_corr s c₀ hc with ⟨hh, hle, ⟨lk₀, hlk₀, htle₀⟩, hcp⟩
            rcases hs₁_tL_mono lk₀ hlk₀ with ⟨lk₁, hlk₁, hle₀₁⟩
            exact ⟨hh, hle, ⟨lk₁, hlk₁, le_trans htle₀ hle₀₁⟩, fun r hr hs he hlt => hs₁_comp_sub _ (hcp r hr hs he hlt)⟩
        have hRev : PubMainRel C ℓ encT idOf N (fun σ₀ => σ₀ = σ)
            (fun p σ' => ∀ st_out, p.1 = some st_out → ShiftedActiveInv l t { es with g := s₁, h := p.2 } σ')
            (((hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false).reveal
              es.g P (es.g.st P)).run es.h) := by
          dsimp only [hooksFSMulti]
          cases hvS : (es.g.st P).vS with
          | none => split_ifs <;> exact PubMainRel.pure fun _ hσ₀ _ _ => hσ₀ ▸ hNoQuery
          | some v =>
            cases v with
            | inl _ => split_ifs <;> exact PubMainRel.pure fun _ hσ₀ _ _ => hσ₀ ▸ hNoQuery
            | inr sIdx =>
              rcases hact.vS_inr P sIdx hvS with ⟨hPS, hhon, hep_or⟩
              have htL_ge := afterCorrShifted_tL_ge_of_epoch_ge hAdm (by omega : t ≤ es.g.epoch P)
              simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
              intro rc₀ σ₀ hσ₀ z₀ hz₀; subst σ₀
              simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz₀
              rcases hz₀ with ⟨v₀, hv₀, hzv₀⟩
              erw [liftFSMulti_run_query_eq (ℓ := ℓ) sIdx (.inl (.inl (.inl (.inr ())))) es.h] at hv₀
              rcases pubQuery_corruptSender_main C ℓ encT idOf N sIdx es.h rc₀ σ hv₀ with ⟨hhv₀, st', hσ'_eq, hlast_st', hcr_cases⟩
              rcases v₀ with ⟨⟨⟨res, h_a⟩, rc₁⟩, σ'⟩; dsimp only at hhv₀ hσ'_eq hlast_st' hcr_cases hzv₀; subst h_a σ'
              cases res with
              | none =>
                simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv₀
                subst hzv₀; intro _ hf; exact nomatch hf
              | some _ =>
                rcases hcr_cases with ⟨hnone, _⟩ | ⟨_, _, hcorr_st'⟩
                · exact nomatch hnone
                simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hzv₀
                let b_new : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) := { ((es.h.book sIdx).getD {}) with sCorr := true }
                let h_new : ShiftedHState Pt RSt I := { es.h with book := Function.update es.h.book sIdx (some b_new) }
                have hcnt_eq : ∀ s, ((h_new.book s).getD {}).fsCount = ((es.h.book s).getD {}).fsCount :=
                  fun s => by by_cases hs : s = sIdx <;> simp [h_new, b_new, *]
                have htr_eq : ∀ s, ((h_new.book s).getD {}).fsTrans = ((es.h.book s).getD {}).fsTrans :=
                  fun s => by by_cases hs : s = sIdx <;> simp [h_new, b_new, *]
                have hActiveNew : ShiftedActiveInv l t { es with g := s₁, h := h_new } (Function.update σ sIdx (some st')) :=
                  hBase h_new (Function.update σ sIdx (some st')) rfl hcnt_eq htr_eq
                    (fun s => by
                      rw [hcnt_eq s]; by_cases hs : s = sIdx
                      · subst s; simp only [sessLastIdx, Function.update_self]; exact hlast_st'.trans (hact.router_last sIdx)
                      · simp only [sessLastIdx, Function.update_of_ne hs]; exact hact.router_last s)
                    (fun s c₀ hc => by
                      dsimp only [CorrInv]; rw [hcnt_eq s]
                      by_cases hs : s = sIdx
                      · subst s; simp only [sessCorrAt, Function.update_self] at hc; rw [hcorr_st', Option.some.injEq] at hc
                        cases hc_old : sessCorrAt σ sIdx with
                        | some c_old =>
                          rw [hc_old, Option.getD_some] at hc; subst hc
                          rcases hact.router_corr sIdx c_old hc_old with ⟨hh, hle, _, hcp⟩
                          exact ⟨hh, hle, htL_ge, fun r hr hrs hre hlt => hs₁_comp_sub _ (hcp r hr hrs hre hlt)⟩
                        | none =>
                          rw [hc_old, Option.getD_none, hact.router_last sIdx] at hc; subst hc
                          exact ⟨hhon, le_rfl, htL_ge, fun r hr hrs hre hlt => by have := ((hact.hon_book sIdx hhon).2 r hr hrs hre).2; omega⟩
                      · simp only [sessCorrAt, Function.update_of_ne hs] at hc
                        rcases hact.router_corr s c₀ hc with ⟨hh, hle, ⟨lk₀, hlk₀, htle₀⟩, hcp⟩
                        rcases hs₁_tL_mono lk₀ hlk₀ with ⟨lk₁, hlk₁, hle₀₁⟩
                        exact ⟨hh, hle, ⟨lk₁, hlk₁, le_trans htle₀ hle₀₁⟩, fun r hr hrs hre hlt => hs₁_comp_sub _ (hcp r hr hrs hre hlt)⟩)
                split_ifs at hzv₀
                · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv₀; subst hzv₀; intro _ hf; exact nomatch hf
                · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hzv₀; subst hzv₀; intro _ _; exact hActiveNew
        refine ((PubMainRel.liftH C ℓ encT idOf N _ es hRev).bind
          (Post := fun p σ' => ShiftedSafe l t p.2 σ') fun ⟨stOpt, _⟩ => ?_) rc σ rfl z hz
        cases stOpt with
        | none => simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubMainRel.pure fun _ _ => Or.inl rfl
        | some st_out =>
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact PubMainRel.pure fun _ ⟨hes₁, hInv⟩ => hes₁ ▸ Or.inr (hInv st_out rfl)

private theorem deliverForgeEGen_hooksFSMulti_main_safe (b1 : Bool) (qep : ℕ) (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (q_df : Party × (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) × (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))
    (es : ShiftedEState Γ Pt RSt I ℓ) :
    PubMainRel C ℓ encT idOf N (fun σ => ShiftedSafe l t es σ) (fun p σ' => ShiftedSafe l t p.2 σ')
      ((_root_.CryptoGames.SM.Engine.deliverForgeEGen b1
        (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka ⟨authH, some (l - 1), t⟩ false false)
        (2 + Δcka) qep t (⟨true, some (l - 1), t⟩ : Mode).cfg q_df).run es) := by
  rcases q_df with ⟨P, c, c'⟩; intro rc σ hSafe z hz
  cases b1
  · simp only [_root_.CryptoGames.SM.Engine.deliverForgeEGen, Bool.false_eq_true, ↓reduceIte, deliverForgeE,
      StateT.run_bind, StateT.run_get, pure_bind] at hz
    rcases hSafe with hab | hact
    · simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inl hab
    · simp only [hact.abort_false, hact.win_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hz
      cases hrc_it : es.g.inTransit P.other c with
      | none =>
        simp only [hrc_it, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact Or.inr hact
      | some r_c =>
        simp only [hrc_it] at hz
        have hrc_props : r_c ∈ es.g.trans ∧ r_c.pos.sender = P.other ∧ r_c.ct = c := by
          unfold GameState.inTransit at hrc_it
          have hp := List.find?_some hrc_it; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
          exact ⟨List.mem_of_find?_eq_some hrc_it, hp.1, hp.2⟩
        by_cases hguard : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r_c.pos || (c.1 != c'.1)) = true
        · simp only [hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact Or.inr hact
        · simp only [Bool.not_eq_true] at hguard; simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hz
          have hit_f : (es.g.inTransit P.other c').isSome = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hguard).1).1
          have hc_hdr : c.1 = c'.1 := bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp hguard).2
          simp only [StateT.run_bind, liftH_run_eq, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hz
          rcases hz with ⟨_, ⟨w_vr, hw_vr, hw_lp⟩, hw_fin⟩
          simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
          refine forge_post_vRecv_safe C ℓ encT idOf N cka prng Δcka l t authH hAdm es rc σ hact P c'
            (es.g.trivial (2 + Δcka))
            (fun _ _ htL hcp hlt => trivial_true_of_corr_inv (Δ₀ := 2 + Δcka) (by omega) htL hcp hlt)
            (fun _ ht _ => Or.inl ⟨r_c, hrc_props.1, hrc_props.2.1, (congrArg Prod.fst hrc_props.2.2).trans hc_hdr,
              ((hact.trans_hdr r_c hrc_props.1).1.symm.trans (congrArg (fun x => x.1.1) hrc_props.2.2)).trans ((congrArg Prod.fst hc_hdr).trans ht)⟩)
            hit_f w_vr hw_vr (z.1.1.2, z.2)
            (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun h => by simp only [h, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun st' t' i' m' h => by
              simp only [h] at hw_fin; by_cases hcap : (decide (qep + 1 < t') || t' != r_c.pos.epoch) = true
              · simp only [hcap, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
              · simp only [Bool.not_eq_true] at hcap; simp only [hcap, Bool.false_eq_true, ↓reduceIte] at hw_fin
                by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ = true
                · simp only [htriv, ↓reduceIte] at hw_fin; dsimp only [commitE, hooksFSMulti] at hw_fin
                  simp only [StateT.run_bind, liftH_run_eq, StateT.run_pure, pure_bind, StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin; exact Or.inr (Or.inl ⟨htriv, rfl⟩)
                · simp only [Bool.not_eq_true] at htriv; by_cases ht_eq : t' = t
                  · exact Or.inr (Or.inr ⟨htriv, ht_eq⟩)
                  · simp only [htriv, Bool.false_eq_true, ↓reduceIte, Mode.cfg, Config.auth, beq_iff_eq, ht_eq, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl)
  · simp only [_root_.CryptoGames.SM.Engine.deliverForgeEGen, ↓reduceIte, _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeEB1,
      StateT.run_bind, StateT.run_get, pure_bind] at hz
    rcases hSafe with hab | hact
    · simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact Or.inl hab
    · simp only [hact.abort_false, hact.win_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hz
      cases hrc_it : es.g.inTransit P.other c with
      | none =>
        simp only [hrc_it, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact Or.inr hact
      | some r_c =>
        simp only [hrc_it] at hz
        have hrc_props : r_c ∈ es.g.trans ∧ r_c.pos.sender = P.other ∧ r_c.ct = c := by
          unfold GameState.inTransit at hrc_it
          have hp := List.find?_some hrc_it; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
          exact ⟨List.mem_of_find?_eq_some hrc_it, hp.1, hp.2⟩
        by_cases hguard : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r_c.pos || (c.1 != c'.1)) = true
        · simp only [hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact Or.inr hact
        · simp only [Bool.not_eq_true] at hguard; simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hz
          have hit_f : (es.g.inTransit P.other c').isSome = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hguard).1).1
          have hc_hdr : c.1 = c'.1 := bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp hguard).2
          simp only [StateT.run_bind, liftH_run_eq, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hz
          rcases hz with ⟨_, ⟨w_vr, hw_vr, hw_lp⟩, hw_fin⟩
          simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_lp; subst hw_lp
          refine forge_post_vRecv_safe C ℓ encT idOf N cka prng Δcka l t authH hAdm es rc σ hact P c'
            (_root_.CryptoGames.SM.Construction.DeliverForge.trivB1 t es.g)
            (fun _ _ htL hcp hlt => by simp [_root_.CryptoGames.SM.Construction.DeliverForge.trivB1, trivial_true_of_corr_inv (Δ₀ := 2) (by omega) htL hcp hlt])
            (fun _ ht _ => Or.inl ⟨r_c, hrc_props.1, hrc_props.2.1, (congrArg Prod.fst hrc_props.2.2).trans hc_hdr,
              ((hact.trans_hdr r_c hrc_props.1).1.symm.trans (congrArg (fun x => x.1.1) hrc_props.2.2)).trans ((congrArg Prod.fst hc_hdr).trans ht)⟩)
            hit_f w_vr hw_vr (z.1.1.2, z.2)
            (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun h => by simp only [h, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun st' t' i' m' h => by
              simp only [h] at hw_fin; by_cases hcap : (decide (qep + 1 < t') || t' != r_c.pos.epoch) = true
              · simp only [hcap, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
              · simp only [Bool.not_eq_true] at hcap; simp only [hcap, Bool.false_eq_true, ↓reduceIte] at hw_fin
                by_cases htriv : _root_.CryptoGames.SM.Construction.DeliverForge.trivB1 t es.g ⟨P.other, t', i'⟩ = true
                · simp only [htriv, ↓reduceIte] at hw_fin; dsimp only [commitE, hooksFSMulti] at hw_fin
                  simp only [StateT.run_bind, liftH_run_eq, StateT.run_pure, pure_bind, StateT.run_modify, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin; exact Or.inr (Or.inl ⟨htriv, rfl⟩)
                · simp only [Bool.not_eq_true] at htriv; by_cases ht_eq : t' = t
                  · exact Or.inr (Or.inr ⟨htriv, ht_eq⟩)
                  · simp only [htriv, Bool.false_eq_true, ↓reduceIte, Mode.cfg, Config.auth, beq_iff_eq, ht_eq, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl)

private theorem implEDFShiftedPaperGen_step_main_safe (b1 : Bool) (qep : ℕ) (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (q : (ShiftedSpec Γ Pt RSt CCoins ℓ).Domain) (es : ShiftedEState Γ Pt RSt I ℓ) :
    PubMainRel C ℓ encT idOf N (fun σ => ShiftedSafe l t es σ) (fun p σ' => ShiftedSafe l t p.2 σ')
      ((implEDFShiftedPaperGen b1 l (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
        ⟨authH, some (l - 1), t⟩ false false) (2 + Δcka) qep maxForwardJumps t
        (⟨true, some (l - 1), t⟩ : Mode).cfg (⟨true, some (l - 1), t⟩ : Mode).policy q).run es) := by
  rcases q with n | (((((q_tr | q_ch) | q_dl) | q_ij) | q_cr) | q_df)
  · dsimp only [implEDFShiftedPaperGen, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inl, coinsE]
    rw [stateT_lift_run]; intro rc σ hSafe z hz
    simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query, pubMultiImpl,
      stateT_lift_run, idealSessImpl, sessLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, StateT.run_pure, simulateQ_pure,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact hSafe
  · exact transmitE_hooksFSMulti_main_safe C ℓ encT idOf N cka prng Δcka l t authH qep hAdm q_tr es
  · exact challE_hooksFSMulti_main_safe C ℓ encT idOf N cka prng Δcka l t authH qep q_ch es
  · exact deliverE_hooksFSMulti_main_safe C ℓ encT idOf N cka prng Δcka l t authH hAdm q_dl es
  · exact injectEGen_hooksFSMulti_main_safe C ℓ encT idOf N cka prng Δcka l t authH b1 qep hAdm q_ij es
  · exact corrEShiftedPaper_hooksFSMulti_main_safe C ℓ encT idOf N cka prng Δcka l t authH hAdm q_cr es
  · exact deliverForgeEGen_hooksFSMulti_main_safe C ℓ encT idOf N cka prng Δcka l t authH b1 qep hAdm q_df es

private theorem simulateQ_implEDFShiftedPaperGen_main_safe {α : Type} (b1 : Bool) (qep : ℕ) (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (x : OracleComp (ShiftedSpec Γ Pt RSt CCoins ℓ) α) (es : ShiftedEState Γ Pt RSt I ℓ) :
    PubMainRel C ℓ encT idOf N (fun σ => ShiftedSafe l t es σ) (fun p σ' => ShiftedSafe l t p.2 σ')
      ((simulateQ (implEDFShiftedPaperGen b1 l (hooksFSMulti cka prng (ShiftedFS Pt C ℓ encT idOf) Δcka
        ⟨authH, some (l - 1), t⟩ false false) (2 + Δcka) qep maxForwardJumps t
        (⟨true, some (l - 1), t⟩ : Mode).cfg (⟨true, some (l - 1), t⟩ : Mode).policy) x).run es) := by
  induction x using OracleComp.inductionOn generalizing es with
  | pure a => exact PubMainRel.pure fun _ hSafe => hSafe
  | query_bind q r ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
    exact (implEDFShiftedPaperGen_step_main_safe C ℓ encT idOf N cka prng Δcka l t authH b1 qep hAdm q es).bind
      fun ⟨ans, es'⟩ => ih ans es'

end ShiftedMainProof

section MultiSessEndZero

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- Ideal-cutoff (`hp cut cut la`, `min (2 * q) (q + 2) ≤ qR`) zero-output theorem for
`redFSAuthDFShiftedPaperMultiGen` (`B1` and `B2`). -/
theorem multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero_min
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qR Δcka qep l t : ℕ) (authH la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (hqR : min (2 * q) (q + 2) ≤ qR) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFShiftedPaperMultiGen (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t authH la' A))
      la = 0 := by
  let cka := dhScheme Dh
  let prng := CryptoGames.Ratchet.rootPRNG C.F encPt
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  let AdvPub := fun la' => redFSAuthDFShiftedPaperMultiGen cka prng fs lam Δcka qep l t authH la' A
  have hqb : ∀ la' s, (AdvPub la').IsQueryBoundP (fun x => sessQueryAt s x = true) (min (2 * q) (q + 2)) := by
    intro la' s
    convert redFSAuthDFShiftedPaperMultiGen_sess_isQueryBoundP_min cka prng fs lam q Δcka qep l t authH la' A hq s using 1
    funext x; rcases x with _ | ⟨_, _⟩ <;> rfl
  refine multiSessEndWinProb_eq_zero_of_hpIdeal_gen C ℓ encT idOf (min (2 * q) (q + 2)) qR AdvPub la hqb hqR ?_
  apply multiSessPubToAD_support_of_runPubIdeal
  let N := authHopCutoff maxForwardJumps qR la
  cases la with
  | true =>
    intro w hw
    dsimp only [AdvPub, redFSAuthDFShiftedPaperMultiGen, runFSMultiDFShiftedPaper] at hw; rw [bind_assoc] at hw
    have hRun : PubLaSafe C ℓ encT idOf N (fun b_out => b_out = false)
        (initFSMultiRaw cka prng fs lam ⟨authH, some (l - 1), t⟩ false >>= fun es₀ =>
          (simulateQ (implEDFShiftedPaperGen (!authH) l
            (hooksFSMulti cka prng fs Δcka ⟨authH, some (l - 1), t⟩ false true)
            (2 + Δcka) qep fs.maxSkip t (⟨true, some (l - 1), t⟩ : Mode).cfg
            (⟨true, some (l - 1), t⟩ : Mode).policy) A).run es₀ >>= fun p => pure p.2.h.lfWin) :=
      (initFSMultiRaw_la_safe C ℓ encT idOf N cka prng lam ⟨authH, some (l - 1), t⟩ false).bind fun es₀ hes₀ =>
        (simulateQ_implEDFShiftedPaperGen_la_safe C ℓ encT idOf N (!authH) l cka prng
          Δcka qep t ⟨authH, some (l - 1), t⟩ ⟨true, some (l - 1), t⟩ A es₀ hes₀).bind fun _ hp => PubLaSafe.pure hp
    exact (hRun (fun _ => false) (fun _ => none) (fun _ _ h => nomatch h) w hw).1
  | false =>
    by_cases hAdm : (l - 1) + (2 + Δcka) ≤ t
    · intro w hw
      dsimp only [AdvPub, redFSAuthDFShiftedPaperMultiGen, runFSMultiDFShiftedPaper] at hw
      have hms : fs.maxSkip = maxForwardJumps := rfl; rw [hms, bind_assoc] at hw
      simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hw
      rcases hw with ⟨w₀, hw₀, w₁, hw₁, hw₂⟩
      have hSafe₀ := initFSMultiRaw_main_safe C ℓ encT idOf N cka prng lam l t authH (by omega) (fun _ => false) (fun _ => none) rfl w₀ hw₀
      have hSafe₁ := simulateQ_implEDFShiftedPaperGen_main_safe C ℓ encT idOf N cka prng Δcka l t authH (!authH) qep hAdm A
        w₀.1.1 w₀.1.2 w₀.2 hSafe₀ w₁ hw₁
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₂; subst hw₂
      exact authOut_eq_false_of_shiftedSafe Δcka l t w₁.1.1.2 w₁.2 hSafe₁
    · intro w hw
      dsimp only [AdvPub, redFSAuthDFShiftedPaperMultiGen, runFSMultiDFShiftedPaper] at hw
      simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hw
      rcases hw with ⟨p, _, hwp⟩
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwp; subst hwp
      exact authOut_eq_false_of_not_adm Δcka l t hAdm p.1.1.2

/-- Ideal-cutoff (`hp cut cut la`) zero-output theorem for `redFSAuthDFShiftedPaperMultiGen`
(`B1` and `B2`). -/
theorem multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qR Δcka qep l t : ℕ) (authH la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (hqR : 2 * q ≤ qR) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFShiftedPaperMultiGen (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t authH la' A))
      la = 0 :=
  multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero_min ℓ Pt C Dh encPt encT idOf lam
    q qR Δcka qep l t authH la A hq ((Nat.min_le_left _ _).trans hqR)

end MultiSessEndZero

end

end Computational.Proofs.E2E.SessionAuthMultiEnd
