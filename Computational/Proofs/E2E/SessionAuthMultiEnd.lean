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
public import Computational.Proofs.E2E.SessionAuthMultiEndBucket -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiEndBucketCore
import Computational.Proofs.E2E.SessionAuthMultiPot
import Computational.Proofs.E2E.SessionAuthWireEnd
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions

/-!
# Multi-Session Ideal-Cutoff (`multiSessEndWinProb = 0`) Proofs for `DeliverForgePaper`

Proves that at the ideal FS-AEAD hopping endpoint (`Thm5.hp cut cut la`, with
`cut = authHopCutoff maxForwardJumps qR la` and `min (2 * q) (q + 2) ≤ qR`), all
multi-session Stage-2 `DeliverForgePaper` FS-AEAD reductions output `true` with probability `0`:
1. `multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero{,_min}` (`B1` and `B2`)
2. `multiSessEndWinProb_redFSAuthDFPaperMulti_eq_zero` (single-epoch Stage-2)
3. `multiSessEndWinProb_redFSAuthDFPaperMultiBucket_eq_zero{,_min}` (re-exported from `Bucket`)-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiEnd

public section

open scoped ENNReal MeasureTheory
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.CKA.DDH (State)
open _root_.CryptoGames.FSAEAD (corruptSenderQuery)
open _root_.CryptoGames.FSAEAD.Thm5 (corruptSenderH hInit)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lChainPRG lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (Config GameState Pos Record authLosingConditionsAvoided healedBy
  lastLeakGuessAdmissible ltOpt maxOpt)
open _root_.CryptoGames.SM.Construction (
  FSMultiSpec Mode hooksFSMulti initFSMultiRaw liftFSMulti lookupMultiF mkParties
  redFSAuthDFPaperMulti regSessMulti regSessOptMulti rootFSMulti runFSMultiDFPaper)
open _root_.CryptoGames.SM.Construction.DeliverForge (
  AdversaryDF MakesAtMostQueriesDF afterCorrShifted corrEPaper corrEShiftedPaper deliverForgeE
  deliverForgeEB1 implEDFPaper implEDFShiftedPaperGen injectEB1 trivB1)
open _root_.CryptoGames.SM.Engine (
  EM Policy abortE authOut challE coinsE deliverE deliverForgeEGen injectE injectEGen liftH
  transmitE vRecv vSend)
open _root_.CryptoVerification.E2E.Signed.SessionWire (hpIdeal)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthMultiEndBucketCore (
  ForgeVRecvObl accept_epoch_eq_of_sendsIn engine_deliver_forge_step engine_vRecv_ops_la_safe
  epMgmt_step_props ideal_fsRecv_book_step ideal_fsSend_book_step sessStInv_fsRecv_accept_core
  simulateQ_la_safe simulateQ_runPubIdeal_inv)
open Computational.Proofs.E2E.SessionAuthMultiPot (
  redFSAuthDFPaperMulti_sess_isQueryBoundP redFSAuthDFShiftedPaperMultiGen_sess_isQueryBoundP_min)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessEndWinProb)

section UnifiedPaperEnd

set_option linter.unusedSimpArgs false

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}

local notation "pCka" => State (BitVec 256) Pt
local notation "pFS" => EndFS Pt C ℓ encT idOf
local notation "pPRNG" => rootPRNG C.F encPt
local notation "pHk" => hooksFSMulti (dhScheme Dh) pPRNG pFS
local notation "pRun" => runPubIdeal C ℓ encT idOf N false
local notation "pLa" => PubLaSafe C ℓ encT idOf N
local notation "pCoin" => CoinOnly (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf) (N := N)

private abbrev mkPaperImpl (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka qep : ℕ) (lOpt : Option ℕ) (b1 : Bool) (mo mo' : Mode) (la : Bool) :
    QueryImpl (EndDFSpec Pt ℓ)
      (EM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) pCka
        Pt (BitVec 256) (SS256 ⊕ ℕ) (RS256 ⊕ ℕ) (MsgPub ℓ) CT32 (PaperHState Pt)) :=
  match lOpt with
  | none =>
    implEDFPaper (hooksFSMulti (dhScheme Dh) (rootPRNG C.F encPt) (EndFS Pt C ℓ encT idOf)
      Δcka mo false la) (2 + Δcka) qep maxForwardJumps mo'.cfg mo'.policy
  | some l =>
    implEDFShiftedPaperGen b1 l
      (hooksFSMulti (dhScheme Dh) (rootPRNG C.F encPt) (EndFS Pt C ℓ encT idOf)
        Δcka mo false la) (2 + Δcka) qep maxForwardJumps mo'.tStar mo'.cfg mo'.policy

local notation "pImpl" => mkPaperImpl C ℓ Dh encPt encT idOf

private theorem mem_pRun_pure {α : Type} {a : α} {rc : ℕ → Bool}
    {σ : ℕ → Option (IdealHSt Pt ℓ)} {w}
    (hw : w ∈ support (pRun (pure a) rc σ)) : w = ((a, rc), σ) := by
  simpa only [runPubIdeal, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] using hw

private theorem mem_pRun_abort {α : Type} {es : PaperEState Pt ℓ} {a : α} {rc : ℕ → Bool}
    {σ : ℕ → Option (IdealHSt Pt ℓ)} {w}
    (hw : w ∈ support (pRun ((do
        abortE
        return a).run es) rc σ)) :
    w.1.1.2.abort = true := by
  simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] at hw
  obtain rfl := mem_pRun_pure hw
  rfl

/-! ## 1. Unified `la = true` Invariant (`es.h.lfWin = false`) -/

section EndLaTrue

attribute [local irreducible] PubLaSafe

private theorem redFSAuthDFPaperAny_la_true_zero_aux
    (lam : Pt) (Δcka qep : ℕ) (lOpt : Option ℕ) (b1 : Bool) (mo mo' : Mode) (A : EndAdv Pt ℓ) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N true
      (initFSMultiRaw (dhScheme Dh) pPRNG pFS lam mo false >>= fun es₀ =>
        (simulateQ (pImpl Δcka qep lOpt b1 mo mo' true) A).run es₀ >>= fun p => pure p.2.h.lfWin)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hstep : ∀ (q_in : (EndDFSpec Pt ℓ).Domain) (es : PaperEState Pt ℓ), es.h.lfWin = false →
      pLa (fun p => p.2.h.lfWin = false) ((pImpl Δcka qep lOpt b1 mo mo' true q_in).run es) := by
    intro q_in es hlf
    have hPure : ∀ {α : Type} {a : α} {e : PaperEState Pt ℓ}, e.h.lfWin = false →
        pLa (fun p => p.2.h.lfWin = false) ((pure a : StateT _ _ α).run e) := fun h => by
      simp only [StateT.run_pure]
      exact PubLaSafe.pure h
    have hMod : ∀ {α : Type} {f : PaperEState Pt ℓ → PaperEState Pt ℓ} {a : α} {e : PaperEState Pt ℓ},
        (f e).h.lfWin = false →
        pLa (fun p => p.2.h.lfWin = false) ((modify f >>= fun _ => pure a : StateT _ _ α).run e) := fun h => by
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
      exact PubLaSafe.pure h
    have hvr := fun s₁ Q vp c rec hs h =>
      vRecv_hooksFSMulti_la_safe C ℓ encT idOf N (dhScheme Dh) pPRNG Δcka mo false s₁ Q vp c rec hs h
    have hcm : ∀ ctx Q vp vp' (hs : PaperHState Pt), hs.lfWin = false →
        pLa (fun p => p.2.lfWin = false) (((pHk Δcka mo false true).commit ctx Q vp vp').run hs) :=
      fun _ _ _ _ _ h => by
        simp only [hooksFSMulti, StateT.run_pure]
        exact PubLaSafe.pure h
    obtain ⟨hDel, hInj, hDF, hInjB1, hDFB1⟩ := engine_vRecv_ops_la_safe C ℓ encT idOf
      (Δ := 2 + Δcka) (qep := qep) (maxSkip := maxForwardJumps) _ hvr hcm
    have hSendBind : ∀ {α : Type} s₁ P m pair r
        (k : Option (EndVP Pt × Fig8C Pt) → StateT (PaperEState Pt ℓ) (OracleComp (PubMultiSpec Pt ℓ)) α),
        (∀ res e', e'.h.lfWin = false → pLa (fun p => p.2.h.lfWin = false) ((k res).run e')) →
        pLa (fun p => p.2.h.lfWin = false)
          ((liftH (vSend (pHk Δcka mo false true) s₁ P (s₁.st P) m pair r) >>= k).run es) :=
      fun s₁ P m pair r k hk => by
        rw [StateT.run_bind]
        exact (liftH_la_safe C ℓ encT idOf N _ es (vSend_hooksFSMulti_la_safe C ℓ encT idOf N
          (dhScheme Dh) pPRNG Δcka mo false s₁ P (s₁.st P) m pair r es.h hlf)).bind fun ⟨res, e'⟩ hlf₁ =>
            hk res e' hlf₁
    rcases q_in with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · suffices pLa (fun p => p.2.h.lfWin = false) ((coinsE n).run es) by
        cases lOpt
        all_goals exact this
      simp only [coinsE, StateT.run_bind, stateT_lift_run]
      exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => PubLaSafe.pure hlf
    · rcases lOpt with _ | l
      all_goals
        simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
          transmitE, StateT.run_bind, StateT.run_get, pure_bind]
        split
        · exact hPure hlf
        · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
          | none => exact hPure hlf
          | some s₁ =>
            dsimp only
            split
            · exact hMod hlf
            · exact hSendBind s₁ P m none r _ fun res _ hlf₁ => by
                cases res
                all_goals
                  simp only [abortE]
                  exact hMod hlf₁
    · rcases lOpt with _ | l
      all_goals
        simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
          challE, StateT.run_bind, StateT.run_get, pure_bind]
        split
        · exact hPure hlf
        · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
          | none => exact hPure hlf
          | some s₁ =>
            dsimp only
            split
            · exact hPure hlf
            · split
              · exact hMod hlf
              · exact hSendBind s₁ P _ (some (m₀, m₁)) r _ fun res _ hlf₁ => by
                  cases res
                  all_goals
                    simp only [abortE]
                    exact hMod hlf₁
    · cases lOpt
      all_goals exact hDel _ P c es hlf
    · rcases lOpt with _ | l
      on_goal 2 => cases b1
      on_goal 3 =>
        dsimp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, injectEGen]
        simp only [↓reduceIte]
        exact hInjB1 _ _ P c es hlf
      all_goals
        dsimp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply, injectEGen]
        try simp only [Bool.false_eq_true, ↓reduceIte]
        exact hInj _ P c es hlf
    · rcases lOpt with _ | l
      on_goal 1 => dsimp only [mkPaperImpl, implEDFPaper, QueryImpl.add_apply, corrEPaper]
      on_goal 2 => dsimp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, corrEShiftedPaper]
      all_goals
        rw [StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs
        · exact hPure hlf
        · exact hMod hlf
        · rw [StateT.run_bind]
          refine (liftH_la_safe C ℓ encT idOf N _ es (hooksFSMulti_reveal_la_safe C ℓ encT idOf N
            (dhScheme Dh) pPRNG Δcka mo false es.g P (es.g.st P) es.h hlf)).bind
            fun ⟨res, _⟩ hlf₁ => ?_
          cases res
          all_goals
            simp only [abortE]
            exact hMod hlf₁
    · rcases lOpt with _ | l
      on_goal 2 => cases b1
      on_goal 3 =>
        dsimp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, deliverForgeEGen]
        simp only [↓reduceIte]
        exact hDFB1 _ _ P c c' es hlf
      all_goals
        dsimp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply, deliverForgeEGen]
        try simp only [Bool.false_eq_true, ↓reduceIte]
        exact hDF _ P c c' es hlf
  have hred : pLa (fun b => b = false)
      (initFSMultiRaw (dhScheme Dh) pPRNG pFS lam mo false >>= fun es₀ =>
        (simulateQ (pImpl Δcka qep lOpt b1 mo mo' true) A).run es₀ >>= fun p => pure p.2.h.lfWin) :=
    (initFSMultiRaw_la_safe C ℓ encT idOf N (dhScheme Dh) pPRNG lam mo false).bind fun es₀ hlf₀ =>
      (simulateQ_la_safe C ℓ encT idOf (P := fun es : PaperEState Pt ℓ => es.h.lfWin = false)
        _ hstep A es₀ hlf₀).bind fun _ hlf => PubLaSafe.pure hlf
  intro w hw
  unfold PubLaSafe at hred
  exact (hred (fun _ => false) (fun _ => none) (fun _ _ h => nomatch h) w hw).1

end EndLaTrue

/-! ## 2. Unified `la = false` Joint Invariant `MainActiveInv` & Engine Induction -/

private theorem leaks_ok_of_leakDoom_false {St Msg C : Type} {l t : ℕ} {g s₁ : GameState St Msg C}
    (hdoom : Policy.leakDoom ⟨true, some (l - 1), t⟩ g s₁ = false) :
    ∀ lk ∈ s₁.leaks, lk ≤ l - 1 ∨ t ≤ lk := by
  simp only [Policy.leakDoom, Bool.or_eq_false_iff, List.any_eq_false, ltOpt,
    Bool.and_eq_true, decide_eq_true_eq] at hdoom
  intro lk hlk
  have := hdoom.1 lk hlk
  omega

private def SessPinOpt {ℓ : ℕ} (t : ℕ) (es : PaperEState Pt ℓ) : Option ℕ → Prop
  | none => ∀ P, (es.g.st P).vR t = none
  | some s₀ =>
    (∀ P v, (es.g.st P).vR t = some v → v = .inr s₀) ∧
    (0 < t → ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some s₀) ∧
      (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).curCkaMsg = some Tc) ∧
      (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.1.2 = some Tc))

private abbrev SafeOrPin {ℓ : ℕ} (Δcka t sIdx : ℕ) (es : PaperEState Pt ℓ) : Prop :=
  healedBy es.g.tL (2 + Δcka) t = true ∨ (∃ P, (es.g.st P).vR t = some (.inr sIdx)) ∨
  (0 < t ∧ (∃ r_hdr ∈ es.g.trans, r_hdr.pos.epoch = t) ∧
    ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some sIdx))

private structure MainSessAt {ℓ : ℕ} (Δcka t s₀ : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop where
  hle : t ≤ es.g.epoch (Party.senderOf t)
  hvS_eq : es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)
  hvS_only : ∀ P sIdx, (es.g.st P).vS = some (.inr sIdx) → P = Party.senderOf t ∧ sIdx = s₀ ∧
    ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
      es.g.epoch (Party.senderOf t) = t ∧
      ((σ s₀ = none ∧ es.g.idx (Party.senderOf t) = 0) ∨
        ∃ st, σ s₀ = some st ∧ st.1.lastSentIdx = es.g.idx (Party.senderOf t)))
  hidle : ∀ sIdx st, sIdx ≠ s₀ → σ sIdx = some st → IdleSessInv st
  hnone_tr : σ s₀ = none → ∀ r ∈ es.g.trans, r.pos.epoch ≠ t
  hsome : ∀ st, σ s₀ = some st → SessStInv Δcka t es.g st
  hpin : SessPinOpt t es (some s₀)

private structure MainActiveInv {ℓ : ℕ} (Δcka : ℕ) (lOpt : Option ℕ) (t : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop where
  habort : es.abort = false
  hwin : es.g.win = false
  hid : ∀ P, (es.g.st P).id = P
  htcur : ∀ P, (es.g.st P).tcur = es.g.epoch P
  htL_mem : ∀ lk, es.g.tL = some lk → lk ∈ es.g.leaks
  hshift : ∀ l, lOpt = some l → ∀ lk ∈ es.g.leaks, lk ≤ l - 1 ∨ t ≤ lk
  hcache_t : ∀ Tc σc k optIdx, es.h.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx
  hcache_ne : ∀ t' Tc σc k optIdx, t' ≠ t → es.h.cache t' = some (Tc, σc, k, optIdx) → optIdx = none
  hvR_t : ∀ P v, (es.g.st P).vR t = some v → ∃ sIdx, v = .inr sIdx
  hvR_ne : ∀ P t' v, t' ≠ t → (es.g.st P).vR t' = some v → ∃ rs, v = .inl rs
  htrans_wf : ∀ r ∈ es.g.trans,
    r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ es.g.epoch r.pos.sender ∧
    (r.pos.epoch = es.g.epoch r.pos.sender → r.pos.idx ≤ es.g.idx r.pos.sender) ∧
    (r.pos.epoch = t → r.ct.2.1 = r.pos.idx)
  hsess : (es.g.epoch (Party.senderOf t) < t ∧ (∀ P sIdx, (es.g.st P).vS ≠ some (.inr sIdx)) ∧
      (∀ sIdx st, σ sIdx = some st → IdleSessInv st) ∧ SessPinOpt t es none) ∨
    ∃ s₀, MainSessAt Δcka t s₀ es σ

private theorem MainActiveInv.with_cache {Δcka : ℕ} {lOpt : Option ℕ} {t : ℕ}
    {es : PaperEState Pt ℓ} {σ : ℕ → Option (IdealHSt Pt ℓ)} {hs' : PaperHState Pt}
    (h : MainActiveInv Δcka lOpt t es σ) (hc : hs'.cache = es.h.cache) :
    MainActiveInv Δcka lOpt t { es with h := hs' } σ :=
  { h with
    hcache_t := by simpa only [hc] using h.hcache_t
    hcache_ne := by simpa only [hc] using h.hcache_ne
    hsess := h.hsess.elim Or.inl fun ⟨s₀, hm⟩ =>
      Or.inr ⟨s₀, { hm with hpin := by simpa only [SessPinOpt, hc] using hm.hpin }⟩ }

private theorem MainSessAt.of_update_st {Δcka t s₀ : ℕ} {es : PaperEState Pt ℓ}
    {σ : ℕ → Option (IdealHSt Pt ℓ)} {hs' : PaperHState Pt} {st' : IdealHSt Pt ℓ}
    (hm : MainSessAt Δcka t s₀ es σ) (hc : hs'.cache = es.h.cache)
    (hls : ∀ st, σ s₀ = some st → st'.1.lastSentIdx = st.1.lastSentIdx)
    (hzero : σ s₀ = none → st'.1.lastSentIdx = 0)
    (hsess_st' : SessStInv Δcka t es.g st') :
    MainSessAt Δcka t s₀ { es with h := hs' } (Function.update σ s₀ (some st')) where
  hle := hm.hle
  hvS_eq := hm.hvS_eq
  hvS_only := fun Q idx hvS => by
    obtain ⟨hQ, hsx, hsend⟩ := hm.hvS_only Q idx hvS
    refine ⟨hQ, hsx, fun hsnd => ?_⟩
    obtain ⟨hep, hls_or⟩ := hsend hsnd
    exact ⟨hep, Or.inr ⟨st', Function.update_self _ _ _, by grind⟩⟩
  hidle := fun idx st hne hst => hm.hidle idx st hne (by grind [Function.update_of_ne])
  hnone_tr := fun h => by simp at h
  hsome := fun st hst => by
    simp only [Function.update_self, Option.some.injEq] at hst
    exact hst ▸ hsess_st'
  hpin := by simpa only [SessPinOpt, hc] using hm.hpin

private theorem MainActiveInv.of_meta_eq {Δcka : ℕ} {lOpt : Option ℕ} {t sIdx : ℕ}
    {es : PaperEState Pt ℓ} {σ : ℕ → Option (IdealHSt Pt ℓ)} {st₀ st' : IdealHSt Pt ℓ}
    (h : MainActiveInv Δcka lOpt t es σ)
    (hst₀ : (σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ sIdx = some st₀)
    (hend : st'.1.ended = st₀.1.ended)
    (hsc : st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt)
    (hls : st'.1.lastSentIdx = st₀.1.lastSentIdx)
    (hit : st'.1.inTransit = st₀.1.inTransit) :
    MainActiveInv Δcka lOpt t es (Function.update σ sIdx (some st')) := by
  have hIdleUpd : ∀ (hidle : ∀ st0, σ sIdx = some st0 → IdleSessInv st0), IdleSessInv st' := fun hidle => by
    rcases hst₀ with ⟨_, b, rfl⟩ | hσ
    · exact ⟨hend, hsc, hit, hls⟩
    · have hi := hidle st₀ hσ
      exact ⟨hend.trans hi.1, hsc.trans hi.2.1, hit.trans hi.2.2.1, hls.trans hi.2.2.2⟩
  rcases h.hsess with ⟨hlt, hno_vS, hidle, hpin0⟩ | ⟨s₀, hm⟩
  · refine { h with hsess := Or.inl ⟨hlt, hno_vS, fun idx st hst => ?_, hpin0⟩ }
    by_cases hx : idx = sIdx
    · grind [Function.update_self]
    · exact hidle idx st (by grind [Function.update_of_ne])
  · by_cases hsx : sIdx = s₀
    · subst hsx
      have hinv' : SessStInv Δcka t es.g st' := by
        rcases hst₀ with ⟨hσ, b, rfl⟩ | hσ
        · exact (SessStInv.of_idle (IdleSessInv.of_hInit b) (hm.hnone_tr hσ)).of_meta_eq hsc hls hend hit
        · exact (hm.hsome st₀ hσ).of_meta_eq hsc hls hend hit
      exact { h with hsess := Or.inr ⟨sIdx, hm.of_update_st rfl
        (fun st hσ => by grind) (fun hσ => by grind [hInit]) hinv'⟩ }
    · refine { h with hsess := Or.inr ⟨s₀, ⟨hm.hle, hm.hvS_eq, fun Q idx hvS => by
          simpa [Function.update_of_ne (Ne.symm hsx)] using hm.hvS_only Q idx hvS,
        fun idx st hne hst => ?_,
        fun hnone => hm.hnone_tr (by grind [Function.update_of_ne]),
        fun st hst => hm.hsome st (by grind [Function.update_of_ne]), hm.hpin⟩⟩ }
      by_cases hx : idx = sIdx
      · subst hx
        simp only [Function.update_self, Option.some.injEq] at hst
        subst hst
        exact hIdleUpd (fun st0 hσ => hm.hidle idx st0 hsx hσ)
      · exact hm.hidle idx st hne (by simpa [Function.update_of_ne hx] using hst)

private theorem MainActiveInv.of_leak_comp {Δcka : ℕ} {lOpt : Option ℕ} {t : ℕ}
    {es : PaperEState Pt ℓ} {s₁ : EndCtx Pt ℓ} {σ : ℕ → Option (IdealHSt Pt ℓ)}
    (h : MainActiveInv Δcka lOpt t es σ)
    (hwin : s₁.win = false) (hst : s₁.st = es.g.st) (htr : s₁.trans = es.g.trans)
    (hep : s₁.epoch = es.g.epoch) (hidx : s₁.idx = es.g.idx)
    (hcp : ∀ p ∈ es.g.comp, p ∈ s₁.comp)
    (hheal : healedBy s₁.tL (2 + Δcka) t = true → healedBy es.g.tL (2 + Δcka) t = true)
    (htL_mem : ∀ lk, s₁.tL = some lk → lk ∈ s₁.leaks)
    (hshift : ∀ l, lOpt = some l → ∀ lk ∈ s₁.leaks, lk ≤ l - 1 ∨ t ≤ lk) :
    MainActiveInv Δcka lOpt t { es with g := s₁ } σ where
  habort := h.habort
  hwin := hwin
  hid := fun P => hst ▸ h.hid P
  htcur := fun P => hst ▸ hep ▸ h.htcur P
  htL_mem := htL_mem
  hshift := hshift
  hcache_t := h.hcache_t
  hcache_ne := h.hcache_ne
  hvR_t := fun P => hst ▸ h.hvR_t P
  hvR_ne := fun P => hst ▸ h.hvR_ne P
  htrans_wf := fun r hr => hep ▸ hidx ▸ h.htrans_wf r (htr ▸ hr)
  hsess := h.hsess.elim
    (fun ⟨h1, h2, h3, h4⟩ => Or.inl ⟨hep ▸ h1, hst ▸ h2, h3, fun Q => hst ▸ h4 Q⟩)
    (fun ⟨s₀, hm⟩ => Or.inr ⟨s₀, ⟨hep ▸ hm.hle, hep ▸ hst ▸ hm.hvS_eq,
      fun Q idx hvS => hep ▸ hidx ▸ hm.hvS_only Q idx (hst ▸ hvS), hm.hidle,
      fun hnone r hr => hm.hnone_tr hnone r (htr ▸ hr),
      fun st hst0 => SessStInv.of_leak_comp (hm.hsome st hst0) htr hcp hheal,
      ⟨fun Q => hst ▸ hm.hpin.1 Q, fun ht0 => by
        obtain ⟨Tc, σc, k, h1, h2, h3⟩ := hm.hpin.2 ht0
        exact ⟨Tc, σc, k, h1, hep ▸ hst ▸ h2, fun r hr => h3 r (htr ▸ hr)⟩⟩⟩⟩)

private theorem update_proj_eq {α β γ : Type _} [DecidableEq α] {f : α → β} {a : α} {b : β}
    (proj : β → γ) (h : proj b = proj (f a)) (x : α) :
    proj (Function.update f a b x) = proj (f x) := by
  by_cases hx : x = a
  · subst hx
    simpa [Function.update_self] using h
  · simp [Function.update_of_ne hx]

private theorem MainActiveInv.of_accept {Δcka : ℕ} {lOpt : Option ℕ} {t : ℕ} {P : Party}
    {es : PaperEState Pt ℓ} {st' : EndVP Pt} {pos : Pos} {hs' : PaperHState Pt}
    {σ σ' : ℕ → Option (IdealHSt Pt ℓ)} (h : MainActiveInv Δcka lOpt t es σ)
    (hc : hs'.cache = es.h.cache) (hsends_f : P.sendsIn pos.epoch = false)
    (hpos_le : pos.epoch ≤ es.g.epoch P + 1)
    (hid' : st'.id = P) (htcur' : st'.tcur = max (es.g.epoch P) pos.epoch)
    (hvS' : st'.vS = (es.g.st P).vS) (hcurCka' : st'.curCkaMsg = (es.g.st P).curCkaMsg)
    (hvR_t' : ∀ v, st'.vR t = some v → ∃ sIdx, v = .inr sIdx)
    (hvR_ne' : ∀ t' v, t' ≠ t → st'.vR t' = some v → ∃ rs, v = .inl rs)
    (hpin_st' : (∀ s₀, MainSessAt Δcka t s₀ es σ → ∀ v, st'.vR t = some v → v = .inr s₀) ∧
      (es.g.epoch (Party.senderOf t) < t → st'.vR t = none))
    (hsess_upd : ∀ s₀, MainSessAt Δcka t s₀ es σ →
      (∀ idx st, idx ≠ s₀ → σ' idx = some st → IdleSessInv st) ∧
      ((σ s₀ = none → σ' s₀ = none ∨ ∃ st, σ' s₀ = some st ∧ st.1.lastSentIdx = 0) ∧
       (∀ st, σ s₀ = some st → ∃ st₁, σ' s₀ = some st₁ ∧ st₁.1.lastSentIdx = st.1.lastSentIdx)) ∧
      (σ' s₀ = none → ∀ r ∈ (es.g.accept P st' pos).trans, r.pos.epoch ≠ t) ∧
      (∀ st, σ' s₀ = some st → SessStInv Δcka t (es.g.accept P st' pos) st))
    (hsess_none : es.g.epoch (Party.senderOf t) < t → ∀ idx st, σ' idx = some st → IdleSessInv st) :
    MainActiveInv Δcka lOpt t { es with g := es.g.accept P st' pos, h := hs' } σ' := by
  have hst_vS := update_proj_eq (f := es.g.st) (a := P) (·.vS) hvS'
  have hst_cur := update_proj_eq (f := es.g.st) (a := P) (·.curCkaMsg) hcurCka'
  have hupd_prop : ∀ {R : EndVP Pt → Prop}, R st' → (∀ Q, R (es.g.st Q)) →
      ∀ Q, R ((es.g.accept P st' pos).st Q) := fun hP hAll Q => by
    by_cases hQ : Q = P
    · simpa [hQ, GameState.accept, GameState.delete] using hP
    · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hAll Q
  have hep_mono : ∀ Q, es.g.epoch Q ≤ (es.g.accept P st' pos).epoch Q := fun Q => by
    by_cases hQ : Q = P
    · simp [hQ, GameState.accept, GameState.delete]
    · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ]
  have hsIn_sender : ∀ ep, (Party.senderOf ep).sendsIn ep = true := fun ep => by
    simp only [Party.senderOf, Party.sendsIn]
    split_ifs
    all_goals grind
  have hep_eq_of_send : ∀ ep, (es.g.accept P st' pos).epoch (Party.senderOf ep) = ep →
      es.g.epoch (Party.senderOf ep) = ep := fun ep hep =>
    (accept_epoch_eq_of_sendsIn rfl hsends_f (hep.symm ▸ hsIn_sender ep)).symm.trans hep
  refine ⟨h.habort, h.hwin,
    fun Q => (update_proj_eq (f := es.g.st) (a := P) (·.id) (hid'.trans (h.hid P).symm) Q).trans (h.hid Q),
    fun Q => by
      by_cases hQ : Q = P
      · simp [hQ, GameState.accept, GameState.delete, htcur']
      · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using h.htcur Q,
    h.htL_mem, h.hshift, by simpa only [hc] using h.hcache_t, by simpa only [hc] using h.hcache_ne,
    hupd_prop (R := fun s => ∀ v, s.vR t = some v → ∃ sIdx, v = .inr sIdx) hvR_t' h.hvR_t,
    hupd_prop (R := fun s => ∀ t' v, t' ≠ t → s.vR t' = some v → ∃ rs, v = .inl rs) hvR_ne' h.hvR_ne,
    fun r hr => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.htrans_wf r (List.mem_filter.mp hr).1
      exact ⟨h1, h2, le_trans h3 (hep_mono _), fun hep => h4 (by
        rw [h2] at hep ⊢
        exact (hep_eq_of_send r.pos.epoch hep.symm).symm), h5⟩, ?_⟩
  rcases h.hsess with ⟨hlt, hno_vS, _, hpin0⟩ | ⟨s₀, hm⟩
  · refine Or.inl ⟨by
        by_cases hS : Party.senderOf t = P
        · have hne : t ≠ pos.epoch := fun heq =>
            Bool.noConfusion ((heq ▸ hS ▸ hsIn_sender t).symm.trans hsends_f)
          simp only [hS, GameState.accept, GameState.delete, Function.update_self] at hlt ⊢
          omega
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hlt,
      fun Q idx hvS => hno_vS Q idx (hst_vS Q ▸ hvS), hsess_none hlt,
      hupd_prop (R := fun s => s.vR t = none) (hpin_st'.2 hlt) hpin0⟩
  · obtain ⟨hidle', ⟨hnone_or, hsome_ls⟩, hnone_tr', hsome'⟩ := hsess_upd s₀ hm
    refine Or.inr ⟨s₀, ⟨le_trans hm.hle (hep_mono _),
      fun hep => (hst_vS _).trans (hm.hvS_eq (hep_eq_of_send t hep)),
      fun Q idx hvS => by
        obtain ⟨hQ, hsx, hsend⟩ := hm.hvS_only Q idx (hst_vS Q ▸ hvS)
        refine ⟨hQ, hsx, fun hsnd => ?_⟩
        have hep_eq := accept_epoch_eq_of_sendsIn (g := es.g) (P := P) (st' := st') (pos := pos) rfl hsends_f hsnd
        rw [hep_eq] at hsnd ⊢
        obtain ⟨hep, hls_or⟩ := hsend hsnd
        refine ⟨hep, ?_⟩
        rcases hls_or with ⟨hnone, hidx0⟩ | ⟨st, hst, hls_eq⟩
        · exact (hnone_or hnone).imp (fun h => ⟨h, hidx0⟩) fun ⟨st', hst', hls0⟩ => ⟨st', hst', hls0.trans hidx0.symm⟩
        · obtain ⟨st₁, hst₁, hls₁⟩ := hsome_ls st hst
          exact Or.inr ⟨st₁, hst₁, hls₁.trans hls_eq⟩,
      hidle', hnone_tr', hsome',
      ⟨hupd_prop (R := fun s => ∀ v, s.vR t = some v → v = .inr s₀) (hpin_st'.1 s₀ hm) hm.hpin.1,
       fun ht0 => by
        obtain ⟨Tc, σc, k, h1, h2, h3⟩ := hm.hpin.2 ht0
        exact ⟨Tc, σc, k, (congrFun hc t).trans h1,
          fun hep => (hst_cur _).trans (h2 (hep_eq_of_send t hep)),
          fun r hr => h3 r (List.mem_filter.mp hr).1⟩⟩⟩⟩

private theorem MainActiveInv.of_record {Δcka qep : ℕ} {lOpt tL : Option ℕ} {t : ℕ} {P : Party}
    {bad ch : Bool} {es : PaperEState Pt ℓ} {s₁ : EndCtx Pt ℓ} {st' : EndVP Pt}
    {rec : Record (MsgPub ℓ) (Fig8C Pt)} {hs' : PaperHState Pt}
    {σ σ' : ℕ → Option (IdealHSt Pt ℓ)} (h : MainActiveInv Δcka lOpt t es σ)
    (htL_shift : ∀ l, lOpt = some l → tL = some (l - 1))
    (hep : es.g.epMgmt (2 + Δcka) qep P bad = some s₁)
    (hdoom : (⟨true, tL, t⟩ : Mode).policy.leakDoom es.g s₁ = false)
    (hid' : st'.id = P) (htcur' : st'.tcur = s₁.epoch P) (hvR' : st'.vR = (es.g.st P).vR)
    (hrec_pos : rec.pos = ⟨P, s₁.epoch P, s₁.idx P + 1⟩) (hrec_ep : rec.ct.1.1 = s₁.epoch P)
    (hrec_ct : s₁.epoch P = t → rec.ct.2.1 = s₁.idx P + 1)
    (hcache_t' : ∀ Tc σc k optIdx, hs'.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx)
    (hcache_ne' : ∀ t' Tc σc k optIdx, t' ≠ t → hs'.cache t' = some (Tc, σc, k, optIdx) → optIdx = none)
    (hsess' : (s₁.epoch P ≠ t ∧ σ' = σ ∧ hs'.cache t = es.h.cache t ∧
        (∀ sIdx, st'.vS ≠ some (.inr sIdx))) ∨
      (s₁.epoch P = t ∧ ∃ s₀, st'.vS = some (.inr s₀) ∧
        MainSessAt Δcka t s₀ { es with g := s₁.record (2 + Δcka) P st' rec ch, h := hs' } σ')) :
    MainActiveInv Δcka lOpt t { es with g := s₁.record (2 + Δcka) P st' rec ch, h := hs' } σ' := by
  obtain ⟨hs1_win, hs1_st, hs1_tr, hs1_cp, hs1_ep_ne, hs1_ep_mono, hs1_ep_le, hs1_idx_ne,
    hs1_idx_same, hs1_tL_mem, hs1_leaks, hs1_heal, hbranch⟩ := epMgmt_step_props hep h.htL_mem
  have hP_sends : P = Party.senderOf (s₁.epoch P) := by
    cases P
    all_goals grind [Party.sendsIn, Party.senderOf]
  have hst_vR : ∀ Q, ((s₁.record (2 + Δcka) P st' rec ch).st Q).vR = (es.g.st Q).vR := fun Q => by
    simpa [GameState.record, hs1_st] using update_proj_eq (f := es.g.st) (a := P) (·.vR) hvR' Q
  refine ⟨h.habort, by simp [GameState.record, hs1_win, h.hwin],
    fun Q => (update_proj_eq (f := s₁.st) (a := P) (·.id) (by simp [hid', hs1_st, h.hid P]) Q).trans
      (hs1_st ▸ h.hid Q),
    fun Q => by
      by_cases hQ : Q = P
      · simp [hQ, GameState.record, htcur']
      · simp [GameState.record, Function.update_of_ne hQ, hs1_st, hs1_ep_ne Q hQ, h.htcur Q],
    by simpa [GameState.record] using hs1_tL_mem,
    fun l hl => by
      simpa [GameState.record] using leaks_ok_of_leakDoom_false (by
        simpa [htL_shift l hl, Mode.policy] using hdoom),
    hcache_t', hcache_ne', fun Q => hst_vR Q ▸ h.hvR_t Q, fun Q => hst_vR Q ▸ h.hvR_ne Q,
    fun r hr => by
      rcases (by simpa [GameState.record, hs1_tr] using hr) with rfl | hr
      · rw [hrec_pos]
        exact ⟨hrec_ep.symm, hP_sends, le_rfl, fun _ => by simp [GameState.record, hrec_pos], hrec_ct⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := h.htrans_wf r hr
        refine ⟨h1, h2, le_trans h3 (hs1_ep_mono _), fun hep_r => ?_, h5⟩
        by_cases hS : r.pos.sender = P
        · simp only [hS, GameState.record, Function.update_self, hrec_pos] at h3 h4 hep_r ⊢
          have heq_p : s₁.epoch P = es.g.epoch P := by linarith [hs1_ep_mono P]
          have hle_i := h4 (heq_p ▸ hep_r)
          rw [hs1_idx_same heq_p]
          omega
        · simpa [GameState.record, Function.update_of_ne hS, hs1_idx_ne _ hS] using
            h4 (by simpa [GameState.record, Function.update_of_ne hS, hs1_ep_ne _ hS] using hep_r),
    ?_⟩
  rcases hsess' with ⟨hne_t, rfl, hct_eq, hno_st'⟩ | ⟨_, s₀, _, hm'⟩
  · rcases h.hsess with ⟨hlt, hno_vS, hidle0, hpin0⟩ | ⟨s₀, hm⟩
    · refine Or.inl ⟨by
          by_cases hS : Party.senderOf t = P
          · simp only [hS, GameState.record] at hlt ⊢
            omega
          · simpa [GameState.record, hs1_ep_ne _ hS] using hlt,
        fun Q idx hvS => by
          by_cases hQ : Q = P
          · exact hno_st' idx (by simpa [hQ, GameState.record] using hvS)
          · exact hno_vS Q idx (by simpa [GameState.record, Function.update_of_ne hQ, hs1_st] using hvS),
        hidle0, fun Q => (congrFun (hst_vR Q) t).trans (hpin0 Q)⟩
    · have hneP : s₁.epoch (Party.senderOf t) = t → Party.senderOf t ≠ P := fun hep_t hEq => hne_t (hEq ▸ hep_t)
      refine Or.inr ⟨s₀, ⟨le_trans hm.hle (hs1_ep_mono _),
        fun hep_eq => by
          have hne' := hneP hep_eq
          simpa [GameState.record, Function.update_of_ne hne', hs1_st] using
            hm.hvS_eq ((hs1_ep_ne _ hne').symm.trans hep_eq),
        fun Q idx hvS => by
          have hQp : Q ≠ P := fun hEq => hno_st' idx (by simpa [hEq, GameState.record] using hvS)
          obtain ⟨hQs, hsx, hsend⟩ := hm.hvS_only Q idx
            (by simpa [GameState.record, Function.update_of_ne hQp, hs1_st] using hvS)
          have hSP : Party.senderOf t ≠ P := hQs ▸ hQp
          exact ⟨hQs, hsx, fun hsnd => by
            simpa [GameState.record, hs1_ep_ne _ hSP, Function.update_of_ne hSP, hs1_idx_ne _ hSP] using
              hsend (by simpa [GameState.record, hs1_ep_ne _ hSP] using hsnd)⟩,
        hm.hidle,
        fun hnone r hr => by
          rcases (by simpa [GameState.record, hs1_tr] using hr) with rfl | hr
          · exact hrec_pos ▸ hne_t
          · exact hm.hnone_tr hnone r hr,
        fun st hst0 => SessStInv.of_record_ne (hm.hsome st hst0) (hrec_pos ▸ hne_t) hs1_tr hs1_cp (hs1_heal t),
        ⟨fun Q => hst_vR Q ▸ hm.hpin.1 Q, fun ht0 => by
          obtain ⟨Tc, σc, k, h1, h2, h3⟩ := hm.hpin.2 ht0
          exact ⟨Tc, σc, k, hct_eq.trans h1, fun hep_eq => by
            have hne' := hneP hep_eq
            simpa [GameState.record, Function.update_of_ne hne', hs1_st] using
              h2 ((hs1_ep_ne _ hne').symm.trans hep_eq),
            fun r hr hep_r => by
              rcases (by simpa [GameState.record, hs1_tr] using hr) with rfl | hr
              · exact absurd ((congrArg Pos.epoch hrec_pos).symm.trans hep_r) hne_t
              · exact h3 r hr hep_r⟩⟩⟩⟩
  · exact Or.inr ⟨s₀, hm'⟩

private def MainInv {ℓ : ℕ} (Δcka : ℕ) (lOpt : Option ℕ) (t : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  es.abort = true ∨ MainActiveInv Δcka lOpt t es σ

/-! ### 2a. Coin-only setup helpers (`init`, `startSend`, `startRecv`) -/

private theorem lookupMultiF_coinOnly (Ik : Pt) (hs : PaperHState Pt) :
    pCoin (fun p => p.2.cache = hs.cache)
      ((lookupMultiF (T := Pt) (Sig := BitVec 256) (K := BitVec 256) (SS := SS256) (RS := RS256)
        (M := MsgPub ℓ) (E := CT32) Ik).run hs) := by
  unfold lookupMultiF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hs.table.lookup Ik with
  | some _ =>
    simpa only [StateT.run_pure] using
      CoinOnly.pure (P := fun p : _ × PaperHState Pt => p.2.cache = hs.cache) rfl
  | none =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ => by
      simpa only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] using
        CoinOnly.pure (P := fun p : _ × PaperHState Pt => p.2.cache = hs.cache) rfl

private theorem regSessMulti_coinOnly (Ik : Pt) (hs : PaperHState Pt) :
    pCoin (fun p => p.2.cache = hs.cache)
      ((regSessMulti (T := Pt) (Sig := BitVec 256) (K := BitVec 256) (SS := SS256) (RS := RS256)
        (M := MsgPub ℓ) (E := CT32) Ik).run hs) := by
  unfold regSessMulti
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  all_goals simpa only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure] using
    CoinOnly.pure (P := fun p : _ × PaperHState Pt => p.2.cache = hs.cache) rfl

private theorem rootFSMulti_coinOnly (tL : Option ℕ) (t t_next : ℕ) (authH : Bool)
    (ik0 : Pt) (σ0 : BitVec 256) (hs : PaperHState Pt) :
    pCoin (fun p => p.2.cache = hs.cache ∧
      ((t_next = t ∧ p.1.2.2.isSome = true) ∨ (t_next ≠ t ∧ p.1.2.2 = none)))
      ((rootFSMulti (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
        pPRNG ⟨authH, tL, t⟩ t_next ik0 σ0).run hs) := by
  unfold rootFSMulti
  by_cases heq : t_next = t
  · subst heq
    simp only [Mode.tStar, Nat.lt_irrefl, ↓reduceIte]
    split_ifs
    · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
      exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ =>
        (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ => by
          simpa only [StateT.run_pure] using CoinOnly.pure ⟨rfl, Or.inl ⟨trivial, rfl⟩⟩
    · simp only [StateT.run_bind]
      exact (lookupMultiF_coinOnly ik0 hs).bind fun _ hc => by
        simpa only [StateT.run_pure] using CoinOnly.pure ⟨hc, Or.inl ⟨trivial, rfl⟩⟩
  · by_cases hlt : t < t_next
    · simpa only [Mode.tStar, hlt, ↓reduceIte, StateT.run_pure] using CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩
    · simp only [Mode.tStar, hlt, heq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ => by
          simpa only [StateT.run_pure] using CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩
      · simpa only [StateT.run_pure] using CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩

private theorem initFSMultiRaw_mainInv (lam : Pt) (Δcka : ℕ) (lOpt tL : Option ℕ) (t : ℕ)
    (authH : Bool) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hσ_init : ∀ sIdx st, σ sIdx = some st → IdleSessInv st) :
    ∀ w ∈ support (pRun
      (initFSMultiRaw (dhScheme Dh) pPRNG pFS lam ⟨authH, tL, t⟩ false) rc σ),
      MainInv Δcka lOpt t w.1.1 σ ∧ w.1.2 = rc ∧ w.2 = σ := by
  have hcoin : pCoin (fun es => MainActiveInv Δcka lOpt t es σ)
      (initFSMultiRaw (dhScheme Dh) pPRNG pFS lam ⟨authH, tL, t⟩ false) := by
    unfold initFSMultiRaw
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    refine (CoinOnly.sampleT C ℓ encT idOf N).bind fun kr _ =>
      (CoinOnly.sampleT C ℓ encT idOf N).bind fun kc _ =>
        (rootFSMulti_coinOnly tL t 0 authH lam ((pPRNG).init kr) {}).bind
          fun ⟨⟨σ0, k0, sid0⟩, hs₁⟩ ⟨hc₁, hsid⟩ => ?_
    have hmk : ∀ {hs : PaperHState Pt} {ssv : SS256 ⊕ ℕ} {rsv : RS256 ⊕ ℕ},
        let p := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ0 ssv rsv
        let es : PaperEState Pt ℓ :=
          { g := { st := fun
              | .A => p.1
              | .B => p.2, b := false }, h := hs }
        hs.cache = (fun _ => none) →
        (∀ P v, (es.g.st P).vR t = some v → ∃ sIdx, v = .inr sIdx) →
        (∀ P t' v, t' ≠ t → (es.g.st P).vR t' = some v → ∃ rs, v = .inl rs) →
        ((es.g.epoch (Party.senderOf t) < t ∧ (∀ P sIdx, (es.g.st P).vS ≠ some (.inr sIdx)) ∧
            (∀ sIdx st, σ sIdx = some st → IdleSessInv st) ∧ SessPinOpt t es none) ∨
          ∃ s₀, MainSessAt Δcka t s₀ es σ) →
        MainActiveInv Δcka lOpt t es σ := fun hc hvRt hvRne hse =>
      ⟨rfl, rfl,
        (fun
          | .A => rfl
          | .B => rfl),
        (fun
          | .A => rfl
          | .B => rfl),
        (fun _ h => nomatch h), (fun _ _ _ h => nomatch h),
        fun _ _ _ _ h => by simp [hc] at h, fun _ _ _ _ _ _ h => by simp [hc] at h,
        hvRt, hvRne, (fun _ hr => nomatch hr), hse⟩
    rcases hsid with ⟨rfl, hsome⟩ | ⟨hne0, rfl⟩
    · rcases Option.isSome_iff_exists.mp hsome with ⟨Ik, rfl⟩
      simp only [regSessOptMulti, StateT.run_map, map_eq_bind_pure_comp, StateT.run_bind, bind_assoc]
      refine (regSessMulti_coinOnly Ik hs₁).bind fun ⟨s₀, hs₂⟩ hc₂ => ?_
      simp only [Prod.map, Function.comp_apply, pure_bind]
      refine CoinOnly.pure (P := fun es => MainActiveInv Δcka lOpt 0 es σ) (hmk (hc₂.trans hc₁)
        (fun P v hv => by
          cases P
          on_goal 1 => exact ⟨s₀, by simpa [mkParties] using hv.symm⟩
          simp [mkParties] at hv)
        (fun P t' v hne hv => by
          cases P
          all_goals simp [mkParties, hne] at hv)
        (Or.inr ⟨s₀, ⟨Nat.zero_le _, fun _ => rfl, fun P idx hvS => by
          cases P
          · simp [mkParties] at hvS
          · simp only [mkParties, Option.elim_some, Option.some.injEq, Sum.inr.injEq] at hvS
            refine ⟨rfl, hvS.symm, fun _ => ⟨rfl, ?_⟩⟩
            cases hst : σ s₀ with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some st => exact Or.inr ⟨st, rfl, (hσ_init s₀ st hst).2.2.2⟩,
          fun idx st _ hst => hσ_init idx st hst, (fun _ _ hr => nomatch hr),
          fun st hst => SessStInv.of_idle (hσ_init s₀ st hst) (fun _ hr => nomatch hr),
          ⟨fun P v hv => by
            cases P
            · simpa [mkParties] using hv.symm
            · simp [mkParties] at hv,
           fun h => (Nat.lt_irrefl 0 h).elim⟩⟩⟩))
    · simp only [regSessOptMulti, StateT.run_pure, pure_bind]
      dsimp only at hc₁
      refine CoinOnly.pure (P := fun es => MainActiveInv Δcka lOpt t es σ) (hmk hc₁
        (fun P v hv => by
          cases P
          all_goals simp [mkParties, hne0.symm] at hv)
        (fun P t' v _ hv => by
          cases P
          · simp only [mkParties, Option.elim_none] at hv
            split_ifs at hv
            exact ⟨_, (Option.some.inj hv).symm⟩
          · simp [mkParties] at hv)
        (Or.inl ⟨by
            cases Party.senderOf t
            all_goals
              dsimp only
              omega,
          fun P idx hvS => by
            cases P
            all_goals simp [mkParties] at hvS,
          hσ_init,
          fun P => by
            cases P
            all_goals simp [mkParties, hne0.symm]⟩))
  intro w hw
  obtain ⟨hinv, hrc, hσ⟩ := hcoin rc σ w hw
  exact ⟨Or.inr hinv, hrc, hσ⟩

private theorem startSend_coinOnly_spec (Δcka : ℕ) (tL : Option ℕ) (t t_next : ℕ) (authH : Bool)
    (P : Party) (ctx : EndCtx Pt ℓ) (γ : pCka) (σr : BitVec 256) (r : Option (BitVec 256))
    (hs : PaperHState Pt) :
    pCoin (fun p => ∃ γ' T' σr' ssv, p.1 = some (γ', T', σr', ssv) ∧
      (t_next = t → ∃ s₀ σc k, ssv = .inr s₀ ∧ p.2.cache t = some (T', σc, k, some s₀) ∧
        (∀ Tc σc' k' optIdx, p.2.cache t = some (Tc, σc', k', optIdx) → optIdx = some s₀) ∧
        (∀ t', t' ≠ t → p.2.cache t' = hs.cache t')) ∧
      (t_next ≠ t → (∃ ss, ssv = .inl ss) ∧ p.2.cache t = hs.cache t ∧
        ∀ t' Tc σc k optIdx, t' ≠ t →
          (∀ Tc' σc' k' optIdx', hs.cache t' = some (Tc', σc', k', optIdx') → optIdx' = none) →
          p.2.cache t' = some (Tc, σc, k, optIdx) → optIdx = none))
      (((pHk Δcka ⟨authH, tL, t⟩ false false).startSend ctx P t_next γ σr r).run hs) := by
  dsimp only [hooksFSMulti]
  rcases r with _ | coins
  on_goal 1 =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    refine (CoinOnly.sampleT C ℓ encT idOf N).bind fun coins _ => ?_
  on_goal 2 => simp only [StateT.run_bind, StateT.run_pure, pure_bind]
  all_goals
    set c := (dhScheme Dh).send γ coins
    refine (rootFSMulti_coinOnly tL t t_next authH c.2.2 σr hs).bind
      fun ⟨⟨σ', k, sid⟩, hs₁⟩ ⟨hc₁, hsid⟩ => ?_
    rcases hsid with ⟨rfl, hsome⟩ | ⟨hne, rfl⟩
    · rcases Option.isSome_iff_exists.mp hsome with ⟨Ik, rfl⟩
      simp only [regSessOptMulti, StateT.run_map, map_eq_bind_pure_comp, StateT.run_bind, bind_assoc]
      refine (regSessMulti_coinOnly Ik hs₁).bind fun ⟨s₀, _⟩ hc₂ => ?_
      dsimp only at hc₁ hc₂
      simp only [Prod.map, Function.comp_apply, StateT.run_bind, pure_bind, StateT.run_modify,
        StateT.run_pure]
      exact CoinOnly.pure ⟨c.1, c.2.1, σ', .inr s₀, rfl, fun _ => ⟨s₀, σ', k, rfl, by simp,
        fun _ _ _ _ hup => by grind [Function.update_self],
        fun t' ht' => by grind [Function.update_of_ne]⟩, fun h => (h rfl).elim⟩
    · dsimp only at hc₁
      simp only [regSessOptMulti, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify]
      exact CoinOnly.pure ⟨c.1, c.2.1, σ', .inl _, rfl, fun h => (hne h).elim,
        fun _ => ⟨⟨_, rfl⟩, by grind [Function.update_of_ne],
          fun t' Tc σc k' optIdx _ hprev hup => by
            have := hprev Tc σc k' optIdx
            grind [Function.update]⟩⟩

private theorem startRecv_coinOnly_spec (Δcka : ℕ) (tL : Option ℕ) (t t_recv : ℕ) (authH : Bool)
    (P : Party) (ctx : EndCtx Pt ℓ) (γ : pCka) (σr : BitVec 256) (Tn : Pt) (hs : PaperHState Pt)
    (hcache_t : ∀ Tc σc k optIdx, hs.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx)
    (hcache_ne : ∀ t' Tc σc k optIdx, t' ≠ t → hs.cache t' = some (Tc, σc, k, optIdx) → optIdx = none) :
    pCoin (fun p => p.2.cache = hs.cache ∧ (p.1 = none ∨ p.1 = some none ∨
      ∃ γ' σr' rsv, p.1 = some (some (γ', σr', rsv)) ∧
        (t_recv = t → ∃ sIdx, rsv = .inr sIdx ∧ ∀ σc k s₀, hs.cache t = some (Tn, σc, k, some s₀) → sIdx = s₀) ∧
        (t_recv ≠ t → ∃ rs, rsv = .inl rs)))
      (((pHk Δcka ⟨authH, tL, t⟩ false false).startRecv ctx P t_recv γ σr Tn).run hs) := by
  dsimp only [hooksFSMulti]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rcases hct : hs.cache t_recv with _ | ⟨Tc, σc, k, optIdx⟩
  on_goal 1 =>
    have hne_cache : t_recv = t → ∀ σc k s₀, hs.cache t ≠ some (Tn, σc, k, some s₀) := by grind
  on_goal 2 =>
    by_cases hT : Tc = Tn
    · simp only [hT, ↓reduceIte, StateT.run_pure]
      refine CoinOnly.pure ⟨rfl, Or.inr (Or.inr ⟨_, σc, _, rfl, fun heq => ?_, fun hne => ?_⟩)⟩
      · subst heq hT
        rcases hcache_t Tc σc k optIdx hct with ⟨sIdx, rfl⟩
        exact ⟨sIdx, rfl, by grind⟩
      · rw [hcache_ne t_recv Tc σc k optIdx hne hct]
        exact ⟨_, rfl⟩
    simp only [hT, ↓reduceIte]
    have hne_cache : t_recv = t → ∀ σc k s₀, hs.cache t ≠ some (Tn, σc, k, some s₀) := by grind
  all_goals
    try dsimp only
    cases authH with
    | false =>
      simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, StateT.run_pure]
      exact CoinOnly.pure ⟨rfl, Or.inr (Or.inl rfl)⟩
    | true =>
      by_cases heq : t_recv = t
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true heq, Bool.and_true]
        split_ifs
        · exact CoinOnly.pure ⟨rfl, Or.inl rfl⟩
        · simp only [StateT.run_bind]
          set kk := (dhScheme Dh).receive γ Tn
          refine (lookupMultiF_coinOnly kk.2 hs).bind fun ⟨_, hs₁⟩ hc₁ =>
            (regSessMulti_coinOnly kk.2 hs₁).bind fun ⟨sIdx, _⟩ hc₂ =>
              CoinOnly.pure ⟨hc₂.trans hc₁, Or.inr (Or.inr ⟨kk.1, _, .inr sIdx, rfl,
                fun _ => ⟨sIdx, rfl, fun σc k s₀ hct' => absurd hct' (hne_cache heq σc k s₀)⟩,
                fun h => (h heq).elim⟩)⟩
      · simp only [Bool.false_eq_true, decide_eq_false heq, Bool.and_false, ↓reduceIte, StateT.run_pure]
        exact CoinOnly.pure ⟨rfl, Or.inr (Or.inl rfl)⟩

/-! ### 2b. FS-session query preservation (`corruptSender`, `fsRecv`) -/

private theorem MainActiveInv.of_corruptSender {Δcka : ℕ} {lOpt : Option ℕ} {t sIdx : ℕ}
    {es : PaperEState Pt ℓ} {σ : ℕ → Option (IdealHSt Pt ℓ)} {st₀ st₁ : IdealHSt Pt ℓ}
    {res : Option SS256} (hact : MainActiveInv Δcka lOpt t es σ)
    (hnot_heal : healedBy es.g.tL (2 + Δcka) t = false)
    (hsafe : SafeOrPin Δcka t sIdx es ∨ ∃ P, (es.g.st P).vS = some (.inr sIdx))
    (hst₀ : (σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ sIdx = some st₀)
    (hu_cs : (res, st₁) ∈ support ((corruptSenderH (lChainPRG C.F) (hpIdeal N false) () :
      StateT (IdealHSt Pt ℓ) ProbComp _).run st₀)) :
    res.isSome = true ∧ MainActiveInv Δcka lOpt t es (Function.update σ sIdx (some st₁)) := by
  rcases hact.hsess with ⟨hlt, hno_vS, _, hpin0⟩ | ⟨s₀, hm⟩
  · exfalso
    rcases hsafe with (hh | ⟨P, hvR⟩ | ⟨_, ⟨r, hr, hep⟩, _⟩) | ⟨P, hvS⟩
    · grind
    · have := hpin0 P
      grind
    · have := hact.htrans_wf r hr
      grind
    · exact hno_vS P sIdx hvS
  · have hsame : sIdx = s₀ := by
      rcases hsafe with (hh | ⟨P, hvR⟩ | ⟨ht0, _, Tc, σc, k, hct⟩) | ⟨P, hvS⟩
      · grind
      · have := hm.hpin.1 P (.inr sIdx) hvR
        grind
      · obtain ⟨_, _, _, hct₀, _, _⟩ := hm.hpin.2 ht0
        grind
      · exact (hm.hvS_only P sIdx hvS).2.1
    subst hsame
    have hinv0 : SessStInv Δcka t es.g st₀ := by
      rcases hst₀ with ⟨hσ, b, rfl⟩ | hσ
      · exact SessStInv.of_idle (IdleSessInv.of_hInit b) (hm.hnone_tr hσ)
      · exact hm.hsome st₀ hσ
    obtain ⟨hsome_u, hend₁, hsc₁, hls₁, hit₁⟩ :=
      corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st₁ res hinv0.1 hu_cs
    exact ⟨hsome_u, { hact with hsess := Or.inr ⟨sIdx, hm.of_update_st rfl
      (fun st hσ => by grind) (fun hσ => by grind [hInit])
      (hinv0.of_corruptSender rfl (fun _ hp => hp) hnot_heal hend₁ hsc₁ hls₁ hit₁)⟩ }⟩

private theorem fsRecv_accept_post {Δcka : ℕ} {lOpt : Option ℕ} {t sIdx i' : ℕ}
    {es : PaperEState Pt ℓ} {c : Fig8C Pt} {rec : Option (Record (MsgPub ℓ) (Fig8C Pt))}
    {hs₁ hs' : PaperHState Pt} {σc : ℕ → Option (IdealHSt Pt ℓ)} {st₀ st'ᵢ : IdealHSt Pt ℓ}
    (hact : MainActiveInv Δcka lOpt t { es with h := hs₁ } σc) (hc : hs'.cache = hs₁.cache)
    (hst₀ : (σc sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σc sIdx = some st₀)
    (hend' : st'ᵢ.1.ended = st₀.1.ended)
    (hsc' : st'ᵢ.1.senderCorruptedAt = st₀.1.senderCorruptedAt)
    (hls' : st'ᵢ.1.lastSentIdx = st₀.1.lastSentIdx)
    (hsub' : ∀ r_fs ∈ st'ᵢ.1.inTransit, r_fs ∈ st₀.1.inTransit)
    (hcor_or_hit : st₀.1.isCompromised i' = true ∨
      ∃ r_hit ∈ st₀.1.inTransit,
        r_hit.ad.1 = c.1 ∧ r_hit.ct = c.2 ∧ r_hit.idx = i' ∧
        ∀ r_fs ∈ st'ᵢ.1.inTransit, r_fs.idx ≠ i') :
    MainActiveInv Δcka lOpt t { es with h := hs' } (Function.update σc sIdx (some st'ᵢ)) ∧
    ((rec = none ∧ (es.g.inTransit (Party.senderOf t) c).isSome = false) →
      es.g.trivial (2 + Δcka) ⟨Party.senderOf t, t, i'⟩ = true ∧
      ∀ l, lOpt = some l → (l - 1) + (2 + Δcka) ≤ t →
        trivB1 t es.g ⟨Party.senderOf t, t, i'⟩ = true) ∧
    (∀ st' pos,
      pos.epoch = t → pos.epoch ≤ es.g.epoch (Party.receiverOf t) + 1 →
      st'.id = Party.receiverOf t →
      st'.tcur = max (es.g.epoch (Party.receiverOf t)) pos.epoch →
      st'.vS = (es.g.st (Party.receiverOf t)).vS →
      st'.curCkaMsg = (es.g.st (Party.receiverOf t)).curCkaMsg →
      st'.vR t = some (.inr sIdx) →
      (∀ t' v, t' ≠ t → st'.vR t' = some v → ∃ rs, v = .inl rs) →
      ((rec = none ∧ (es.g.inTransit (Party.senderOf t) c).isSome = false) ∨
       ∃ r ∈ es.g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c) →
      MainActiveInv Δcka lOpt t
        { es with g := es.g.accept (Party.receiverOf t) st' pos, h := hs' }
        (Function.update σc sIdx (some st'ᵢ))) := by
  have hnot_idle : IdleSessInv st₀ → False := fun hi0 => by
    rcases hcor_or_hit with hcor | ⟨_, hr, _⟩
    · grind [isCompromised_of_senderCorruptedAt_none st₀.1 hi0.2.1 i']
    · simp [hi0.2.2.1] at hr
  have hrecv_sends_f : (Party.receiverOf t).sendsIn t = false := by
    grind [Party.receiverOf, Party.senderOf, Party.other, Party.sendsIn]
  rcases hst₀ with ⟨_, b, rfl⟩ | hσ
  · exact (hnot_idle (IdleSessInv.of_hInit b)).elim
  rcases hact.hsess with ⟨_, _, hidle, _⟩ | ⟨s₀, hm⟩
  · exact (hnot_idle (hidle sIdx st₀ hσ)).elim
  have hsx : sIdx = s₀ := by
    by_contra hne
    exact hnot_idle (hm.hidle sIdx st₀ hne hσ)
  subst hsx
  obtain ⟨hnoacc_st, htriv_core, hacc_core⟩ :=
    sessStInv_fsRecv_accept_core (rec := rec) (hm.hsome st₀ hσ)
      (fun r hr hep => (hact.htrans_wf r hr).2.2.2.2 hep) hend' hsc' hls' hsub' hcor_or_hit
  refine ⟨{ hact.with_cache hc with
      hsess := Or.inr ⟨sIdx, hm.of_update_st hc (fun st hst => by grind) (fun h => by grind) hnoacc_st⟩ },
    fun ⟨_, hnot_tr⟩ => ?_, fun st' pos hpos_ep hpos_le hid' htcur' hvS' hcurCka' hvRt' hvRne' hcase => ?_⟩
  · obtain ⟨hnheal, hcomp_or_any, htriv⟩ := htriv_core hnot_tr
    refine ⟨htriv, fun l hl hAdm => ?_⟩
    rcases hcomp_or_any with hcomp | hany
    · simp [trivB1, GameState.trivial, hcomp]
    · have hnheal2 : healedBy es.g.tL 2 t = false := by
        cases htL : es.g.tL with
        | none => simp [htL, healedBy] at hnheal
        | some lk =>
          have := hact.hshift l hl lk (hact.htL_mem lk htL)
          simp only [htL, healedBy, decide_eq_false_iff_not] at hnheal ⊢
          omega
      simp [trivB1, GameState.trivial, hany, hnheal2]
  · have huniq : ∀ s₁, MainSessAt Δcka t s₁ { es with h := hs₁ } σc → s₁ = sIdx := fun s₁ hm₁ => by
      by_contra hne
      exact hnot_idle (hm₁.hidle sIdx st₀ (Ne.symm hne) hσ)
    exact hact.of_accept hc (hpos_ep.symm ▸ hrecv_sends_f) hpos_le hid' htcur' hvS' hcurCka'
      (fun v hv => ⟨sIdx, by grind⟩) hvRne'
      ⟨fun s₁ hm₁ v hv => by grind [huniq s₁ hm₁], fun hlt => (Nat.not_le.mpr hlt hm.hle).elim⟩
      (fun s₁ hm₁ => by
        have := huniq s₁ hm₁
        subst this
        exact ⟨fun idx st hne hst => hm.hidle idx st hne (by grind [Function.update_of_ne]),
          ⟨fun h => by grind, fun st hst => ⟨st'ᵢ, Function.update_self _ _ _, by grind⟩⟩,
          fun h => by simp at h, fun st hst => by
            simp only [Function.update_self, Option.some.injEq] at hst
            exact hst ▸ hacc_core st' pos hpos_ep hcase⟩)
      (fun hlt => (Nat.not_le.mpr hlt hm.hle).elim)

/-! ### 2c. Unified `vRecv` Step Specification -/

private theorem vRecv_step_spec (Δcka : ℕ) (lOpt tL : Option ℕ) (t : ℕ) (authH : Bool) (P : Party)
    (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : MainActiveInv Δcka lOpt t es σ) (c : Fig8C Pt)
    (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (hcall : c.1.1 = t → c.1.1 = es.g.epoch P + 1 →
      healedBy es.g.tL (2 + Δcka) t = true ∨
      ∃ r_hdr ∈ es.g.trans, r_hdr.pos.epoch = t ∧ r_hdr.ct.1.2 = c.1.2)
    (w) (hw : w ∈ support (pRun
      ((vRecv (pHk Δcka ⟨authH, tL, t⟩ false false) es.g P (es.g.st P) c rec).run es.h) rc σ)) :
    (w.1.1.1 = some none → MainActiveInv Δcka lOpt t { es with h := w.1.1.2 } w.2) ∧
    (∀ st' t' i' m', w.1.1.1 = some (some (st', t', i', m')) →
      MainActiveInv Δcka lOpt t { es with h := w.1.1.2 } w.2 ∧ t' = c.1.1 ∧
      ((rec = none ∧ (es.g.inTransit P.other c).isSome = false ∧ t' = t) →
        es.g.trivial (2 + Δcka) ⟨P.other, t, i'⟩ = true ∧
        ∀ l, lOpt = some l → (l - 1) + (2 + Δcka) ≤ t →
          trivB1 t es.g ⟨P.other, t, i'⟩ = true) ∧
      (∀ pos, pos.epoch = t' →
        (t' = t → (rec = none ∧ (es.g.inTransit P.other c).isSome = false) ∨
          ∃ r ∈ es.g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c) →
        MainActiveInv Δcka lOpt t { es with g := es.g.accept P st' pos, h := w.1.1.2 } w.2)) := by
  unfold vRecv at hw
  have hidP := hact.hid P
  have htcurP := hact.htcur P
  by_cases hguard : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true
  · simp only [hidP, htcurP, hguard, ↓reduceIte, StateT.run_pure] at hw
    obtain rfl := mem_pRun_pure hw
    exact ⟨fun _ => hact, fun _ _ _ _ h => nomatch h⟩
  simp only [hidP, htcurP, hguard, Bool.false_eq_true, ↓reduceIte] at hw
  have hnot_sends : P.sendsIn c.1.1 = false := by grind
  have hle_ep1 : c.1.1 ≤ es.g.epoch P + 1 := by grind
  have hP_recv : P = Party.receiverOf c.1.1 ∧ P.other = Party.senderOf c.1.1 := by
    cases P
    all_goals grind [Party.receiverOf, Party.senderOf, Party.other, Party.sendsIn]
  let VRecvMid (s₁ : EndVP Pt) (hs₁ : PaperHState Pt) : Prop :=
    hs₁.cache = es.h.cache ∧ s₁.id = P ∧ s₁.tcur = max (es.g.epoch P) c.1.1 ∧
    s₁.vS = (es.g.st P).vS ∧ s₁.curCkaMsg = (es.g.st P).curCkaMsg ∧
    (∀ v, s₁.vR t = some v → ∃ sIdx, v = .inr sIdx ∧ SafeOrPin Δcka t sIdx es) ∧
    (∀ t' v, t' ≠ t → s₁.vR t' = some v → ∃ rs, v = .inl rs) ∧
    (c.1.1 ≠ t → s₁.vR t = (es.g.st P).vR t)
  by_cases hnext : c.1.1 = es.g.epoch P + 1
  on_goal 1 =>
    simp only [hnext, ↓reduceIte] at hw
    rcases hT : c.1.2 with _ | Tn
    · obtain rfl := mem_pRun_pure (by simpa only [hT, StateT.run_bind, StateT.run_pure, pure_bind] using hw)
      exact ⟨fun _ => hact, fun _ _ _ _ h => nomatch h⟩
    simp only [hT, StateT.run_bind] at hw
    rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨w_sr, hw_sr, hw_tail⟩
    obtain ⟨⟨hc_sr, hsr_cases⟩, hrc_sr, hσ_sr⟩ := startRecv_coinOnly_spec Δcka tL t
      (es.g.epoch P + 1) authH P es.g (es.g.st P).γ (es.g.st P).root Tn es.h
      hact.hcache_t hact.hcache_ne rc σ w_sr hw_sr
    rw [hrc_sr, hσ_sr] at hw_tail
    rcases hsr_cases with h_none | h_rej | ⟨γ', σ', rsv, h_ok, ht_eq, ht_ne⟩
    · obtain rfl := mem_pRun_pure (by
        simpa only [h_none, StateT.run_bind, StateT.run_pure, pure_bind] using hw_tail)
      exact ⟨(fun h => nomatch h), fun _ _ _ _ h => nomatch h⟩
    · obtain rfl := mem_pRun_pure (by
        simpa only [h_rej, StateT.run_bind, StateT.run_pure, pure_bind] using hw_tail)
      exact ⟨fun _ => hact.with_cache hc_sr, fun _ _ _ _ h => nomatch h⟩
    simp only [h_ok, ← hnext, StateT.run_bind, StateT.run_pure, pure_bind] at hw_tail
    set s₁ : EndVP Pt := { es.g.st P with
      id := P, tcur := c.1.1, γ := γ', root := σ',
      vR := Function.update (es.g.st P).vR c.1.1 (some rsv) }
    set hs₁ := w_sr.1.1.2
    have hmid : VRecvMid s₁ hs₁ :=
      ⟨hc_sr, rfl, by grind, rfl, rfl,
        fun v₀ hv₀ => by
          by_cases heq_t : t = es.g.epoch P + 1
          · subst heq_t
            obtain ⟨sIdx, rfl, hpin_c⟩ := ht_eq rfl
            refine ⟨sIdx, by grind [Function.update], ?_⟩
            rcases hcall hnext hnext with hh | ⟨r_hdr, hr_mem, hr_ep, hr_T⟩
            · exact Or.inl hh
            · rcases hact.hsess with ⟨hlt, _⟩ | ⟨s₀, hm⟩
              · grind [hact.htrans_wf r_hdr hr_mem]
              · obtain ⟨Tc, σc, k, hct, _, htr_Tc⟩ := hm.hpin.2 (Nat.succ_pos _)
                have hTc : Tc = Tn := by grind [htr_Tc r_hdr hr_mem hr_ep]
                subst hTc
                have hsx := hpin_c σc k s₀ hct
                subst hsx
                exact Or.inr (Or.inr ⟨Nat.succ_pos _, ⟨r_hdr, hr_mem, hr_ep⟩, Tc, σc, k, hct⟩)
          · obtain ⟨sIdx, rfl⟩ := hact.hvR_t P v₀ (by grind [Function.update])
            exact ⟨sIdx, rfl, Or.inr (Or.inl ⟨P, by grind [Function.update]⟩)⟩,
        fun t' v₀ hne hv₀ => by
          by_cases heq : t' = es.g.epoch P + 1
          · subst heq
            obtain ⟨rs, rfl⟩ := ht_ne hne
            exact ⟨rs, by grind [Function.update]⟩
          · exact hact.hvR_ne P t' v₀ hne (by grind [Function.update]),
        fun hne => Function.update_of_ne (Ne.symm hne) _ _⟩
    rw [show Function.update (es.g.st P).vR c.1.1 (some rsv) = s₁.vR from rfl] at hw_tail
    have hw_m := hw_tail
  on_goal 2 =>
    have hmax : max (es.g.epoch P) c.1.1 = es.g.epoch P := Nat.max_eq_left (by omega)
    simp only [hnext, ↓reduceIte, hmax, StateT.run_bind, StateT.run_pure, pure_bind] at hw
    set s₁ : EndVP Pt := es.g.st P
    set hs₁ := es.h
    have hmid : VRecvMid s₁ hs₁ :=
      ⟨rfl, hact.hid P, (hact.htcur P).trans hmax.symm, rfl, rfl,
        fun v₀ hv₀ => by
          obtain ⟨sIdx, rfl⟩ := hact.hvR_t P v₀ hv₀
          exact ⟨sIdx, rfl, Or.inr (Or.inl ⟨P, hv₀⟩)⟩,
        hact.hvR_ne P, fun _ => rfl⟩
    have hw_m := hw
  all_goals
    obtain ⟨hc₁, hid₁, htcur₁, hvS₁, hcur₁, hvR₁_t, hvR₁_ne, hvR₁_unch⟩ := hmid
    have hact₁ := hact.with_cache hc₁
    cases hvRc : s₁.vR c.1.1 with
    | none =>
      obtain rfl := mem_pRun_pure (by simpa only [hvRc, StateT.run_pure] using hw_m)
      exact ⟨fun _ => hact₁, fun _ _ _ _ h => nomatch h⟩
    | some v =>
      simp only [hvRc, StateT.run_bind] at hw_m
      by_cases hct : c.1.1 = t
      · subst hct
        obtain ⟨sIdx, rfl, hsafe⟩ := hvR₁_t v hvRc
        rcases runPubIdeal_bind_support_false _ _ rc σ hw_m with ⟨w_r, hw_r, hw_fin⟩
        dsimp only [hooksFSMulti] at hw_r
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hw_r
        rcases ideal_fsRecv_book_step C ℓ encT idOf (HS := PaperHState Pt) (·.book)
            (fun s b => { s with book := b }) (fun _ _ _ => rfl) liftFSMulti
            (fun idx q₀ h => liftFSMulti_run_query_eq idx q₀ h)
            es.g c rec hs₁ rc σ (MainActiveInv Δcka lOpt c.1.1 { es with h := hs₁ })
            (fun hI st₀ hsm => by
              rcases hI.hsess with ⟨_, _, hidle, _⟩ | ⟨s₀, hm⟩
              · simp [(hidle sIdx st₀ hsm).2.2.1]
              · by_cases hsx : sIdx = s₀
                · subst hsx
                  exact fun r hr => ((hm.hsome st₀ hsm).2.1 r hr).1
                · simp [(hm.hidle sIdx st₀ hsx hsm).2.2.1])
            (fun hI hnh st_c0 st_c1 _ hstc0 huc_spec =>
              (hI.of_corruptSender hnh (Or.inl (by simpa only [SafeOrPin, hc₁] using hsafe)) hstc0 huc_spec).2)
            (fun _ _ _ hIc hst₀ hend hsc hls hit => hIc.of_meta_eq hst₀ hend hsc hls hit)
            _ _ _ _ _ w_r hw_r
            (by simp only [pure_bind, Bool.not_false, ↓reduceIte])
            (fun _ => rfl)
            (fun h => by
              simp only [pure_bind, Bool.not_true, Bool.false_eq_true, h, ↓reduceIte]
              rfl)
            (fun h => by
              simp only [pure_bind, Bool.not_true, Bool.false_eq_true, h, ↓reduceIte]
              rfl)
            (by
              rintro _ (rfl | rfl)
              all_goals
                refine ⟨rfl, rfl, fun _ mo' => ?_⟩
                rcases mo' with _ | _
                on_goal 1 => rcases rec with _ | _
                all_goals simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]) with
          ⟨hhs_r, _, hr_none | ⟨hr_rej, hr_inv⟩ | ⟨i', m', hr_acc, hr_post⟩⟩
        · obtain rfl := mem_pRun_pure (by simpa only [hr_none, StateT.run_pure] using hw_fin)
          exact ⟨(fun h => nomatch h), fun _ _ _ _ h => nomatch h⟩
        · have hc_r : w_r.1.1.2.cache = hs₁.cache := hhs_r.elim (fun h => h ▸ rfl) fun ⟨_, h⟩ => h ▸ rfl
          obtain rfl := mem_pRun_pure (by simpa only [hr_rej, StateT.run_pure] using hw_fin)
          exact ⟨fun _ => (hr_inv hact₁).with_cache hc_r, fun _ _ _ _ h => nomatch h⟩
        · have hc_r : w_r.1.1.2.cache = hs₁.cache := hhs_r.elim (fun h => h ▸ rfl) fun ⟨_, h⟩ => h ▸ rfl
          obtain rfl := mem_pRun_pure (by simpa only [hr_acc, StateT.run_pure] using hw_fin)
          obtain ⟨σc, st₀, st', hact_c, hσ_upd, hst₀, hend, hsc, hls, hsub, hcor⟩ := hr_post hact₁
          obtain ⟨hnoacc, hnh, hmk⟩ := hσ_upd ▸
            fsRecv_accept_post (rec := rec) (hs' := w_r.1.1.2) hact_c hc_r hst₀ hend hsc hls hsub hcor
          refine ⟨(fun h => nomatch h), fun st' t' i₀ m₀ hv => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨hnoacc, rfl, fun ⟨h1, h2, _⟩ => by
              simpa [hP_recv.2] using hnh ⟨h1, hP_recv.2 ▸ h2⟩, fun pos hpos_ep hcase_t => ?_⟩
          rw [hP_recv.1]
          exact hmk _ pos hpos_ep (hpos_ep.symm ▸ hP_recv.1 ▸ hle_ep1) (hP_recv.1 ▸ hid₁)
            (hpos_ep.symm ▸ hP_recv.1 ▸ htcur₁) (hP_recv.1 ▸ hvS₁) (hP_recv.1 ▸ hcur₁) (by simp)
            (fun t' v₀ hne hv₀ => hvR₁_ne t' v₀ hne (by grind [Function.update_of_ne]))
            (by simpa [hP_recv.2] using hcase_t rfl)
      · obtain ⟨rs, rfl⟩ := hvR₁_ne c.1.1 v hct hvRc
        dsimp only [hooksFSMulti] at hw_m
        cases hrcv : (pFS).receive rs c.1 c.2 with
        | none =>
          obtain rfl := mem_pRun_pure (by
            simpa only [hrcv, Option.map_none, StateT.run_pure, pure_bind] using hw_m)
          exact ⟨fun _ => hact₁, fun _ _ _ _ h => nomatch h⟩
        | some out =>
          rcases out with ⟨rs', i', m'⟩
          obtain rfl := mem_pRun_pure (by
            simpa only [hrcv, Option.map_some, StateT.run_pure, pure_bind] using hw_m)
          refine ⟨(fun h => nomatch h), fun st' t' i₀ m₀ hv => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨hact₁, rfl, fun ⟨_, _, hEq⟩ => (hct hEq).elim, fun pos hpos_ep _ => ?_⟩
          refine hact₁.of_accept rfl (hpos_ep.symm ▸ hnot_sends) (hpos_ep.symm ▸ hle_ep1)
            hid₁ (hpos_ep.symm ▸ htcur₁) hvS₁ hcur₁
            (fun v₀ hv₀ => hact.hvR_t P v₀ (by grind [hvR₁_unch hct, Function.update_of_ne]))
            (fun t' v₀ hne hv₀ => by
              by_cases ht' : t' = c.1.1
              · exact ⟨rs', by grind [Function.update]⟩
              · exact hvR₁_ne t' v₀ hne (by grind [Function.update]))
            ⟨fun s₀ hm v₀ hv₀ => hm.hpin.1 P v₀ (by grind [hvR₁_unch hct, Function.update_of_ne]),
             fun hlt => by
              rcases hact.hsess with ⟨_, _, _, hpin0⟩ | ⟨_, hm⟩
              · grind [hvR₁_unch hct, hpin0 P, Function.update_of_ne]
              · exact (Nat.not_le.mpr hlt hm.hle).elim⟩
            (fun s₀ hm => ⟨hm.hidle, ⟨fun h => Or.inl h, fun st hst => ⟨st, hst, rfl⟩⟩,
              fun hnone r hr => hm.hnone_tr hnone r (by
                simp only [GameState.accept, GameState.delete, List.mem_filter] at hr
                exact hr.1),
              fun st hst => SessStInv.of_accept_ne (hm.hsome st hst) (hpos_ep.symm ▸ hct)⟩)
            (fun hlt => by
              rcases hact₁.hsess with ⟨_, _, hidle0, _⟩ | ⟨_, hm⟩
              · exact hidle0
              · exact (Nat.not_le.mpr hlt hm.hle).elim)

/-! ### 2d. Unified Engine-Step Preservation (`implEDF_step_mainInv`) -/

private theorem transmitE_step_mainInv (Δcka qep : ℕ) (lOpt tL : Option ℕ) (t : ℕ) (authH : Bool)
    (htL_shift : ∀ l, lOpt = some l → tL = some (l - 1))
    (P : Party) (pm : MsgPub ℓ) (r : Option (BitVec 256))
    (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : MainActiveInv Δcka lOpt t es σ) (w)
    (hw_tr : w ∈ support (pRun
      ((transmitE (pHk Δcka ⟨authH, tL, t⟩ false false) (2 + Δcka) qep
        (⟨true, tL, t⟩ : Mode).policy (P, pm, r)).run es) rc σ)) :
    MainInv Δcka lOpt t w.1.1.2 w.2 := by
  simp only [transmitE, StateT.run_bind, StateT.run_get, pure_bind, hact.habort, hact.hwin,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hw_tr
  cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
  | none =>
    obtain rfl := mem_pRun_pure (by simpa only [hep, StateT.run_pure] using hw_tr)
    exact Or.inr hact
  | some s₁ =>
    simp only [hep] at hw_tr
    by_cases hdoom : (⟨true, tL, t⟩ : Mode).policy.leakDoom es.g s₁ = true
    · exact Or.inl (mem_pRun_abort (by simpa only [hdoom, ↓reduceIte] using hw_tr))
    simp only [Bool.not_eq_true] at hdoom
    simp only [hdoom, Bool.false_eq_true, ↓reduceIte] at hw_tr
    obtain ⟨_, hs1_st, hs1_tr, hs1_cp, _, _, _, _, hs1_idx_same, _, _, hs1_heal, hbranch⟩ :=
      epMgmt_step_props hep hact.htL_mem
    have hP_sends_s1 : P = Party.senderOf (s₁.epoch P) := by
      cases P
      all_goals grind [Party.sendsIn, Party.senderOf]
    rw [hs1_st] at hw_tr
    unfold vSend at hw_tr
    rw [hact.hid P, hact.htcur P] at hw_tr
    let SendPre (st₁ : EndVP Pt) (hs₁ : PaperHState Pt) (v : SS256 ⊕ ℕ) : Prop :=
      st₁.id = P ∧ st₁.tcur = s₁.epoch P ∧ st₁.vR = (es.g.st P).vR ∧
      (∀ Tc σc k optIdx, hs₁.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx) ∧
      (∀ t' Tc σc k optIdx, t' ≠ t → hs₁.cache t' = some (Tc, σc, k, optIdx) → optIdx = none) ∧
      ((s₁.epoch P ≠ t ∧ hs₁.cache t = es.h.cache t ∧ ∃ ss, v = .inl ss) ∨
       (s₁.epoch P = t ∧ ∃ s₀, v = .inr s₀ ∧
          (0 < t → ∃ Tc σc k, hs₁.cache t = some (Tc, σc, k, some s₀) ∧
            st₁.curCkaMsg = some Tc ∧
            (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.1.2 = some Tc)) ∧
          (∀ Q v', (es.g.st Q).vR t = some v' → v' = .inr s₀) ∧
          (∀ idx st, idx ≠ s₀ → σ idx = some st → IdleSessInv st) ∧
          ((σ s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ t)) ∨
           ∃ st₀, σ s₀ = some st₀ ∧ st₀.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧
             SessStInv Δcka t s₁ st₀)))
    rcases hbranch with ⟨hsIn, hep1, hidx0, _⟩ | ⟨hsIn, _, hep0⟩
    on_goal 1 =>
      simp only [hsIn, ↓reduceIte, liftH_run_eq, StateT.run_bind, bind_assoc] at hw_tr
      rcases runPubIdeal_bind_support_false _ _ rc σ hw_tr with ⟨w_ss, hw_ss, hw_st⟩
      obtain ⟨⟨γ', T', σr', ssv, hss_eq, hss_t, hss_ne⟩, hrc_ss, hσ_ss⟩ :=
        startSend_coinOnly_spec Δcka tL t (es.g.epoch P + 1) authH P s₁ (es.g.st P).γ
          (es.g.st P).root r es.h rc σ w_ss hw_ss
      rw [hrc_ss, hσ_ss] at hw_st
      simp only [hss_eq, ← hep1, StateT.run_bind, StateT.run_pure, pure_bind] at hw_st
      set st₁ : EndVP Pt := { es.g.st P with
        id := P, tcur := s₁.epoch P, γ := γ', curCkaMsg := some T', root := σr', vS := some ssv }
      set hs₁ := w_ss.1.1.2
      set vSendVal : SS256 ⊕ ℕ := ssv
      have hpre : SendPre st₁ hs₁ vSendVal := by
        refine ⟨rfl, rfl, rfl, ?_⟩
        by_cases hept : s₁.epoch P = t
        · obtain ⟨s₀, σc, k, rfl, hct_s, hct_all, hcn_s⟩ := hss_t (hep1.symm.trans hept)
          have hPs : P = Party.senderOf t := hept ▸ hP_sends_s1
          rcases hact.hsess with ⟨hlt, _, hidle0, hpin0⟩ | ⟨_, hm⟩
          · have hno_tr : ∀ r ∈ es.g.trans, r.pos.epoch ≠ t := fun r hr hep_r => by
              grind [hact.htrans_wf r hr]
            refine ⟨fun Tc σc' k' optIdx h => ⟨s₀, hct_all Tc σc' k' optIdx h⟩,
              fun t' Tc σc' k' optIdx hne h => hact.hcache_ne t' Tc σc' k' optIdx hne (hcn_s t' hne ▸ h),
              Or.inr ⟨hept, s₀, rfl, fun _ => ⟨T', σc, k, hct_s, rfl, fun r hr hep_r => (hno_tr r hr hep_r).elim⟩,
                fun Q v' hv => by grind [hpin0 Q], fun idx st _ hst => hidle0 idx st hst, ?_⟩⟩
            cases hσ : σ s₀ with
            | none => exact Or.inl ⟨rfl, hPs ▸ hidx0, fun r hr => hno_tr r (hs1_tr ▸ hr)⟩
            | some st0 =>
              exact Or.inr ⟨st0, rfl, (hidle0 s₀ st0 hσ).2.2.2.trans (hPs ▸ hidx0).symm,
                SessStInv.of_idle (hidle0 s₀ st0 hσ) (fun r hr => hno_tr r (hs1_tr ▸ hr))⟩
          · grind [hm.hle]
        · obtain ⟨⟨ss, rfl⟩, hct_eq, hcn_s⟩ := hss_ne (fun h => hept (hep1.trans h))
          exact ⟨by simpa only [hct_eq] using hact.hcache_t,
            fun t' Tc σc k optIdx hne => hcn_s t' Tc σc k optIdx hne (hact.hcache_ne t' · · · · hne),
            Or.inl ⟨hept, hct_eq, ss, rfl⟩⟩
    on_goal 2 =>
      simp only [hsIn, Bool.false_eq_true, ↓reduceIte, liftH_run_eq, StateT.run_bind,
        bind_assoc] at hw_tr
      have hsIn_cur : P.sendsIn (es.g.epoch P) = true := by
        cases P
        all_goals grind [Party.sendsIn]
      rcases hv : (es.g.st P).vS with _ | vSendVal
      · have hne_t : s₁.epoch P ≠ t := fun hept => by
          have hPs : P = Party.senderOf t := hept ▸ hP_sends_s1
          rcases hact.hsess with ⟨hlt, _⟩ | ⟨_, hm⟩
          · grind
          · have := hm.hvS_eq (hPs ▸ hep0.symm.trans hept)
            rw [← hPs, hv] at this
            cases this
        obtain rfl := mem_pRun_pure (by
          simpa only [hv, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify] using hw_tr)
        exact Or.inr (hact.of_record htL_shift hep hdoom (hact.hid P) ((hact.htcur P).trans hep0.symm) rfl
          rfl ((hact.htcur P).trans hep0.symm) (fun h => (hne_t h).elim) hact.hcache_t hact.hcache_ne
          (Or.inl ⟨hne_t, rfl, rfl, fun _ h => by simp [hv] at h⟩))
      simp only [hv, StateT.run_bind, StateT.run_pure, pure_bind] at hw_tr
      set st₁ := es.g.st P
      set hs₁ := es.h
      have hpre : SendPre st₁ hs₁ vSendVal := by
        refine ⟨hact.hid P, (hact.htcur P).trans hep0.symm, rfl, hact.hcache_t, hact.hcache_ne, ?_⟩
        by_cases hept : s₁.epoch P = t
        · have hPs : P = Party.senderOf t := hept ▸ hP_sends_s1
          rcases hact.hsess with ⟨hlt, _⟩ | ⟨s₀, hm⟩
          · grind
          · have hvS_s₀ := hm.hvS_eq (hPs ▸ hep0.symm.trans hept)
            rw [← hPs] at hvS_s₀
            obtain ⟨_, _, hsend_s₀⟩ := hm.hvS_only P s₀ hvS_s₀
            obtain ⟨_, hls_or⟩ := hsend_s₀ (hPs ▸ hsIn_cur)
            refine Or.inr ⟨hept, s₀, Option.some.inj (hv.symm.trans hvS_s₀),
              fun ht0 => by
                obtain ⟨Tc, σc, k, h1, h2, h3⟩ := hm.hpin.2 ht0
                exact ⟨Tc, σc, k, h1, by simpa only [st₁, hPs] using h2 (hPs ▸ hep0.symm.trans hept), h3⟩,
              hm.hpin.1, hm.hidle, ?_⟩
            rcases hls_or with ⟨hnone, hidx0⟩ | ⟨st0, hst0, hls0⟩
            · exact Or.inl ⟨hnone, (hPs ▸ hs1_idx_same hep0).trans hidx0,
                fun r hr => hm.hnone_tr hnone r (hs1_tr ▸ hr)⟩
            · exact Or.inr ⟨st0, hst0, hls0.trans (hPs ▸ hs1_idx_same hep0).symm,
                SessStInv.of_leak_comp (hm.hsome st0 hst0) hs1_tr (fun _ hp => hs1_cp ▸ hp) (hs1_heal t)⟩
        · refine Or.inl ⟨hept, rfl, ?_⟩
          rcases vSendVal with ss | sIdx
          · exact ⟨ss, rfl⟩
          · rcases hact.hsess with ⟨_, hno_vS, _⟩ | ⟨_, hm⟩
            · exact (hno_vS P sIdx hv).elim
            · obtain ⟨hPs, _, hsend⟩ := hm.hvS_only P sIdx hv
              grind [hsend (hPs ▸ hsIn_cur)]
      have hw_st := hw_tr
    all_goals
      obtain ⟨hid₁, htcur₁, hvR₁, hct₁, hcn₁, hcase₁⟩ := hpre
      rcases hcase₁ with ⟨hne_t, hct_eq, ss, hv_eq⟩ |
        ⟨hep_t, s₀, hv_eq, hpin_c, hpin_vR, hidle_s₀, hs₀_pre⟩
      · simp only [hv_eq, hooksFSMulti, StateT.run_bind, StateT.run_pure, pure_bind,
          StateT.run_modify] at hw_st
        obtain rfl := mem_pRun_pure hw_st
        exact Or.inr (hact.of_record htL_shift hep hdoom hid₁ htcur₁ hvR₁
          rfl htcur₁ (fun h => (hne_t h).elim) hct₁ hcn₁
          (Or.inl ⟨hne_t, rfl, hct_eq, fun _ h => nomatch h⟩))
      · have hPs : P = Party.senderOf t := hep_t ▸ hP_sends_s1
        simp only [hv_eq, StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc] at hw_st
        rcases runPubIdeal_bind_support_false _ _ rc σ hw_st with ⟨w_s, hw_s, hw_rec⟩
        dsimp only [hooksFSMulti] at hw_s
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hw_s
        rcases ideal_fsSend_book_step C ℓ encT idOf (HS := PaperHState Pt) (u := t) (·.book)
            (fun s b => { s with book := b }) (fun _ _ _ => rfl) liftFSMulti
            (fun idx q₀ h => liftFSMulti_run_query_eq idx q₀ h)
            P s₁ (t, st₁.curCkaMsg) pm hs₁ rc σ _ _ _ w_s (by simpa only [hep_t, htcur₁] using hw_s)
            (by simp only [pure_bind, Bool.not_false, ↓reduceIte])
            (fun _ => rfl)
            (by
              simp only [pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rfl)
            rfl (fun _ => rfl) with
          ⟨hhs_s, hne_s, hsd_none | ⟨e, hv_s, hsd_clean⟩⟩
        · exact Or.inl (mem_pRun_abort (by simpa only [hsd_none, StateT.run_pure, pure_bind] using hw_rec))
        · have hc_s : w_s.1.1.2.cache = hs₁.cache := hhs_s.elim (fun h => h ▸ rfl) fun ⟨_, h⟩ => h ▸ rfl
          obtain ⟨st_s, hσ_upd, he1_s, hls_s, hst_rec⟩ := hsd_clean hPs (hPs ▸ hep_t) hs₀_pre
          have hσ_s : w_s.2 s₀ = some st_s := by simp [hσ_upd]
          simp only [hv_s, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify] at hw_rec
          obtain rfl := mem_pRun_pure hw_rec
          refine Or.inr (hact.of_record htL_shift hep hdoom hid₁ htcur₁ hvR₁
            rfl htcur₁ (fun _ => hPs ▸ he1_s)
            (by simpa only [hc_s] using hct₁) (by simpa only [hc_s] using hcn₁)
            (Or.inr ⟨hep_t, s₀, rfl, ⟨by simp [GameState.record, ← hPs, hep_t],
              fun _ => by simp [GameState.record, ← hPs], fun Q idx hvS => ?_,
              fun idx st hne hst => hidle_s₀ idx st hne (by rwa [hne_s idx hne] at hst),
              by grind,
              (fun st hst_s => by
                rw [hσ_s, Option.some.injEq] at hst_s
                subst hst_s
                have hst_r := hst_rec { st₁ with vS := some (.inr s₀) }
                simp only [← hPs] at hst_r
                simpa only [htcur₁, hep_t, st₁] using hst_r),
              ⟨fun Q v hv => hpin_vR Q v
                ((update_proj_eq (f := s₁.st) (a := P) (b := { st₁ with vS := some (.inr s₀) })
                  (·.vR) (hs1_st ▸ hvR₁) Q).trans (by rw [hs1_st]) ▸ hv),
               fun ht0 => ?_⟩⟩⟩))
          · by_cases hQ : Q = P
            · subst hQ
              simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hvS
              subst hvS
              exact ⟨hPs, rfl, fun _ =>
                ⟨hPs ▸ hep_t, Or.inr ⟨st_s, hσ_s, by simp [GameState.record, ← hPs, hls_s]⟩⟩⟩
            · simp only [GameState.record, Function.update_of_ne hQ, hs1_st] at hvS
              rcases hact.hsess with ⟨_, hno_vS, _⟩ | ⟨_, hm⟩
              · exact (hno_vS Q idx hvS).elim
              · exact (hQ ((hm.hvS_only Q idx hvS).1.trans hPs.symm)).elim
          · obtain ⟨Tc, σc, k, hc_t, hcka_t, htr_t⟩ := hpin_c ht0
            dsimp only [st₁] at hcka_t
            refine ⟨Tc, σc, k, (congrFun hc_s t).trans hc_t,
              fun _ => by simp [GameState.record, ← hPs, st₁, hcka_t], fun r hr hep_r => by
                simp only [GameState.record, List.mem_cons, hs1_tr] at hr
                rcases hr with rfl | hr
                · exact hcka_t
                · exact htr_t r hr hep_r⟩

private theorem implEDF_step_mainInv (Δcka qep : ℕ) (lOpt tL : Option ℕ) (t : ℕ) (authH b1 : Bool)
    (htL_shift : ∀ l, lOpt = some l → tL = some (l - 1))
    (hAdm : ∀ l, lOpt = some l → (l - 1) + (2 + Δcka) ≤ t)
    (hb1 : b1 = true → lOpt.isSome = true)
    (q : (EndDFSpec Pt ℓ).Domain) (es : PaperEState Pt ℓ)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hinv : MainInv Δcka lOpt t es σ) (w)
    (hw : w ∈ support (pRun
      ((pImpl Δcka qep lOpt b1 ⟨authH, tL, t⟩ ⟨true, tL, t⟩ false q).run es) rc σ)) :
    MainInv Δcka lOpt t w.1.1.2 w.2 := by
  rcases hinv with habort | hact
  · rcases q with n | (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · rcases lOpt with _ | l
      all_goals
        simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply] at hw
        rcases runPubIdeal_coinsE_support C ℓ encT idOf N n es rc σ hw with ⟨he, _, _⟩
        exact Or.inl (he ▸ habort)
    all_goals
      rcases lOpt with _ | l
      on_goal 2 => cases b1
      all_goals
        simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
          transmitE, challE, deliverE, injectEGen, deliverForgeEGen, Bool.false_eq_true, ↓reduceIte,
          injectE, injectEB1, corrEPaper, corrEShiftedPaper, deliverForgeE, deliverForgeEB1,
          StateT.run_bind, StateT.run_get, pure_bind, habort, Bool.true_or, StateT.run_pure] at hw
        obtain rfl := mem_pRun_pure hw
        exact Or.inl habort
  · obtain ⟨hDel, hInj, hDF, hInjB1, hDFB1⟩ := engine_deliver_forge_step C ℓ encT idOf (N := N)
      (P_out := MainInv Δcka lOpt t) (Δ := 2 + Δcka) (qep := qep) (maxSkip := maxForwardJumps)
      (pHk Δcka ⟨authH, tL, t⟩ false false) (fun _ _ _ _ => rfl)
      (⟨true, tL, t⟩ : Mode).cfg es hact.habort hact.hwin rc σ (Or.inr hact)
    have hForgeObl : ∀ (P : Party) (c_f : Fig8C Pt) (capCond : ℕ → Prop) (trivFn : Pos → Bool),
        (es.g.inTransit P.other c_f).isSome = false →
        (c_f.1.1 = t → c_f.1.1 = es.g.epoch P + 1 →
          healedBy es.g.tL (2 + Δcka) t = true ∨
          ∃ r_hdr ∈ es.g.trans, r_hdr.pos.epoch = t ∧ r_hdr.ct.1.2 = c_f.1.2) →
        (∀ i',
          es.g.trivial (2 + Δcka) ⟨P.other, t, i'⟩ = true →
          (∀ l, lOpt = some l → (l - 1) + (2 + Δcka) ≤ t →
            trivB1 t es.g ⟨P.other, t, i'⟩ = true) →
          trivFn ⟨P.other, t, i'⟩ = true) →
        ∀ w_vr ∈ support (pRun
          ((vRecv (pHk Δcka ⟨authH, tL, t⟩ false false) es.g P (es.g.st P) c_f none).run es.h) rc σ),
          ForgeVRecvObl (MainInv Δcka lOpt t) capCond trivFn (⟨true, tL, t⟩ : Mode).cfg P es w_vr := by
      intro P c_f capCond trivFn hnot_tr hcall htriv_ok w_vr hw_vr
      obtain ⟨hrej, h_acc⟩ := vRecv_step_spec Δcka lOpt tL t authH P es rc σ hact
        c_f none hcall w_vr hw_vr
      refine ⟨fun _ => Or.inl rfl, fun h => Or.inr (hrej h), fun st' t' i' m' hvr => ?_⟩
      obtain ⟨hnoacc, rfl, hnh, hacc_inv⟩ := h_acc st' t' i' m' hvr
      refine ⟨fun _ => Or.inr hnoacc,
        fun _ _ => Or.inr (hacc_inv ⟨P.other, c_f.1.1, i'⟩ rfl (fun _ => Or.inl ⟨rfl, hnot_tr⟩)),
        fun _ htriv hinj => ?_⟩
      have ht_eq : c_f.1.1 = t := by simpa [Mode.cfg, Config.auth] using hinj
      subst ht_eq
      obtain ⟨ht1, ht2⟩ := hnh ⟨rfl, hnot_tr, rfl⟩
      exact Bool.noConfusion (htriv.symm.trans (htriv_ok i' ht1 ht2))
    rcases q with n | (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · rcases lOpt with _ | l
      all_goals
        simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply] at hw
        rcases runPubIdeal_coinsE_support C ℓ encT idOf N n es rc σ hw with ⟨he, _, hσ⟩
        exact Or.inr (he ▸ hσ ▸ hact)
    · exact transmitE_step_mainInv Δcka qep lOpt tL t authH htL_shift P pm r es rc σ hact w
        (by
          cases lOpt
          all_goals exact hw)
    · have hw_ch : w ∈ support (pRun
          ((challE (pHk Δcka ⟨authH, tL, t⟩ false false) (2 + Δcka) qep
            (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy (P, m₀, m₁, r)).run es) rc σ) := by
        cases lOpt
        all_goals exact hw
      simp only [challE, Mode.cfg, Config.auth, StateT.run_bind, StateT.run_get, pure_bind,
        hact.habort, hact.hwin, Bool.or_self, Bool.false_eq_true, Bool.not_false, Bool.or_true,
        ↓reduceIte] at hw_ch
      cases h_ep : es.g.epMgmt (2 + Δcka) qep P r.isSome
      all_goals
        obtain rfl := mem_pRun_pure (by simpa only [h_ep, StateT.run_pure] using hw_ch)
        exact Or.inr hact
    · have hw_dl : w ∈ support (pRun
          ((deliverE (pHk Δcka ⟨authH, tL, t⟩ false false) maxForwardJumps
            (⟨true, tL, t⟩ : Mode).cfg (P, c)).run es) rc σ) := by
        cases lOpt
        all_goals exact hw
      refine hDel P c w rfl hw_dl fun r_del hit w_vr hw_vr => ?_
      have hr_mem := List.mem_of_find?_eq_some hit
      have hr_pred := List.find?_some hit
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
      have hr_ep : r_del.pos.epoch = c.1.1 :=
        (hact.htrans_wf r_del hr_mem).1.trans (congrArg (fun x => x.1.1) hr_pred.2)
      obtain ⟨hrej, h_acc⟩ := vRecv_step_spec Δcka lOpt tL t authH P es rc σ hact c (some r_del)
        (fun hct _ => Or.inr ⟨r_del, hr_mem, hr_ep.trans hct, congrArg (fun x => x.1.2) hr_pred.2⟩) w_vr hw_vr
      exact ⟨fun _ => Or.inl rfl, fun h => Or.inr (hrej h), fun st' t' i' m' hvr => by
        obtain ⟨_, rfl, _, hacc⟩ := h_acc st' t' i' m' hvr
        exact Or.inr (hacc r_del.pos hr_ep (fun _ => Or.inr ⟨r_del, hr_mem, rfl, rfl, hr_pred.2⟩))⟩
    · rcases lOpt with _ | l
      on_goal 2 => cases b1
      on_goal 3 =>
        dsimp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, injectEGen] at hw
        simp only [↓reduceIte] at hw
        refine hInjB1 t P c w hw fun hntr hsafe =>
          hForgeObl P c (fun t' => qep + 1 < t') (trivB1 t es.g) hntr
            (fun hct hnext => Or.inl ?_) (fun _ _ ht2 => ht2 l rfl (hAdm l rfl))
        cases htL : es.g.tL with
        | none => simp [healedBy]
        | some lk =>
          have hlk_ok := hact.hshift l rfl lk (hact.htL_mem lk htL)
          have hadm := hAdm l rfl
          cases P
          all_goals
            simp only [GameState.safeInj, htL, healedBy, decide_eq_true_eq] at hsafe ⊢
            omega
      all_goals
        dsimp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
          injectEGen] at hw
        try simp only [Bool.false_eq_true, ↓reduceIte] at hw
        exact hInj P c w hw fun hntr hsafe =>
          hForgeObl P c (fun t' => qep + 1 < t') (es.g.trivial (2 + Δcka)) hntr
            (fun hct hnext => Or.inl (hct ▸ hnext.symm ▸ healedBy_of_safeInj_next hsafe))
            (fun _ ht1 _ => ht1)
    · rcases lOpt with _ | l
      on_goal 1 => dsimp only [mkPaperImpl, implEDFPaper, QueryImpl.add_apply, corrEPaper] at hw
      on_goal 2 => dsimp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, corrEShiftedPaper] at hw
      all_goals
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hact.habort, hact.hwin, Bool.false_or] at hw
        by_cases hallow : (!es.g.corrAllowedPaper P) = true
        · obtain rfl := mem_pRun_pure (by simpa only [hallow, ↓reduceIte, StateT.run_pure] using hw)
          exact Or.inr hact
        simp only [Bool.not_eq_true] at hallow
        simp only [hallow, Bool.false_eq_true, ↓reduceIte] at hw
      on_goal 1 =>
        set s₁ := es.g.afterCorr P
        let lOpt' : Option ℕ := none
      on_goal 2 =>
        set s₁ := afterCorrShifted l es.g P
        let lOpt' : Option ℕ := some l
      all_goals
        by_cases hdoom : ((⟨true, tL, t⟩ : Mode).policy.leakDoom es.g s₁ ||
            (⟨true, tL, t⟩ : Mode).policy.corrDoom es.g P) = true
        · exact Or.inl (mem_pRun_abort (by simpa only [hdoom, ↓reduceIte] using hw))
        simp only [Bool.not_eq_true] at hdoom
        simp only [hdoom, Bool.false_eq_true, ↓reduceIte] at hw
        have hac : s₁.win = false ∧ s₁.st = es.g.st ∧ s₁.trans = es.g.trans ∧
            s₁.epoch = es.g.epoch ∧ s₁.idx = es.g.idx ∧ (∀ p ∈ es.g.comp, p ∈ s₁.comp) ∧
            (healedBy s₁.tL (2 + Δcka) t = true → healedBy es.g.tL (2 + Δcka) t = true) ∧
            (∀ lk, s₁.tL = some lk → lk ∈ s₁.leaks) := by
          dsimp only [s₁, GameState.afterCorr, afterCorrShifted]
          try split_ifs
          all_goals
            exact ⟨hact.hwin, rfl, rfl, rfl, rfl, fun _ hp => List.mem_append_right _ hp,
              fun hh => healedBy_of_leak es.g _ (2 + Δcka) t hh, tL_mem_of_leak _⟩
        have hNoQuery : MainActiveInv Δcka lOpt' t { es with g := s₁ } σ :=
          hact.of_leak_comp hac.1 hac.2.1 hac.2.2.1 hac.2.2.2.1 hac.2.2.2.2.1 hac.2.2.2.2.2.1
            hac.2.2.2.2.2.2.1 hac.2.2.2.2.2.2.2 (fun l' hl' =>
              leaks_ok_of_leakDoom_false (by
                simpa [htL_shift l' hl', Mode.policy] using (Bool.or_eq_false_iff.mp hdoom).1))
        rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_h, hw_h, hw_fin⟩
        have hFin : ∀ (σ' : ℕ → Option (IdealHSt Pt ℓ)),
            MainActiveInv Δcka lOpt' t { es with g := s₁ } σ' →
            w_h.1.1.2.cache = es.h.cache → w_h.2 = σ' → MainInv Δcka lOpt' t w.1.1.2 w.2 := by
          intro σ' hact' hhc hσ'
          rcases hres : w_h.1.1.1 with _ | _
          · exact Or.inl (mem_pRun_abort (by simpa only [hres] using hw_fin))
          · simp only [hres, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] at hw_fin
            obtain rfl := mem_pRun_pure hw_fin
            exact Or.inr (hσ' ▸ hact'.with_cache hhc)
        dsimp only [hooksFSMulti] at hw_h
        rcases hvSP : (es.g.st P).vS with _ | (_ | sIdx)
        on_goal 3 =>
          have hs1_nh : healedBy s₁.tL (2 + Δcka) t = false := by
            have hle_max : t ≤ max (es.g.epoch .A) (es.g.epoch .B) := by
              rcases hact.hsess with ⟨_, hno_vS, _⟩ | ⟨_, hm⟩
              · exact (hno_vS P sIdx hvSP).elim
              · exact le_trans ((hm.hvS_only P sIdx hvSP).1 ▸ hm.hle) (by
                  cases P
                  all_goals simp)
            dsimp only [s₁, GameState.afterCorr, afterCorrShifted]
            try split_ifs
            all_goals
              simp only [GameState.leak, maxOpt, healedBy, decide_eq_false_iff_not]
              cases es.g.tL
              all_goals
                dsimp only
                try have := hAdm _ rfl
                omega
          simp only [hvSP, StateT.run_bind, Bool.false_eq_true, ↓reduceIte, corruptSenderQuery] at hw_h
          erw [liftFSMulti_run_query_eq] at hw_h
          rcases runPubIdeal_query_bind_cs C ℓ encT idOf N sIdx es.h _ rc σ hw_h with ⟨u_cs, hu_cs, hw_cs⟩
          rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu_cs with
            ⟨st₀, st₁, hu2, hst₀, hu_spec⟩
          rw [hu2] at hw_cs
          obtain ⟨hsome_u, hact_cs⟩ := hNoQuery.of_corruptSender hs1_nh
            (Or.inr ⟨P, hac.2.1 ▸ hvSP⟩) hst₀ hu_spec
          rcases Option.isSome_iff_exists.mp hsome_u with ⟨_, hu1⟩
          rw [hu1] at hw_cs
          have hw_vr := hw_cs
          have hActFinal := hact_cs
        on_goal 1 =>
          simp only [hvSP] at hw_h
          have hw_vr := hw_h
          have hActFinal := hNoQuery
        on_goal 2 =>
          simp only [hvSP] at hw_h
          have hw_vr := hw_h
          have hActFinal := hNoQuery
        all_goals
          rcases hvr : (es.g.st P).vR t with _ | (_ | _)
          all_goals
            obtain rfl := mem_pRun_pure (by
              simpa only [hvr, StateT.run_bind, StateT.run_modify, StateT.run_pure,
                pure_bind, Bool.false_eq_true, ↓reduceIte] using hw_vr)
            exact hFin _ hActFinal rfl rfl
    · have hcall_df : ∀ r_ref, es.g.inTransit P.other c = some r_ref → c.1 = c'.1 →
          c'.1.1 = t → c'.1.1 = es.g.epoch P + 1 →
          healedBy es.g.tL (2 + Δcka) t = true ∨
          ∃ r_hdr ∈ es.g.trans, r_hdr.pos.epoch = t ∧ r_hdr.ct.1.2 = c'.1.2 :=
        fun r_ref hit_c hhdr hct _ => by
          have hr_mem := List.mem_of_find?_eq_some hit_c
          have hr_pred := List.find?_some hit_c
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
          have hhdr' : r_ref.ct.1 = c'.1 := (congrArg Prod.fst hr_pred.2).trans hhdr
          exact Or.inr ⟨r_ref, hr_mem, (hact.htrans_wf r_ref hr_mem).1.trans ((congrArg Prod.fst hhdr').trans hct),
            congrArg Prod.snd hhdr'⟩
      rcases lOpt with _ | l
      on_goal 2 => cases b1
      on_goal 3 =>
        dsimp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, deliverForgeEGen] at hw
        simp only [↓reduceIte] at hw
        exact hDFB1 t P c c' w hw fun r_ref hit_c hntr _ hhdr =>
          hForgeObl P c' (fun t' => (decide (qep + 1 < t') || t' != r_ref.pos.epoch) = true)
            (trivB1 t es.g) hntr (hcall_df r_ref hit_c hhdr) (fun _ _ ht2 => ht2 l rfl (hAdm l rfl))
      all_goals
        dsimp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
          deliverForgeEGen] at hw
        try simp only [Bool.false_eq_true, ↓reduceIte] at hw
        exact hDF P c c' w hw fun r_ref hit_c hntr _ hhdr =>
          hForgeObl P c' (fun t' => (decide (qep + 1 < t') || t' != r_ref.pos.epoch) = true)
            (es.g.trivial (2 + Δcka)) hntr (hcall_df r_ref hit_c hhdr)
            (fun _ ht1 _ => ht1)

private theorem redFSAuthDFPaperAny_la_false_zero_aux
    (lam : Pt) (Δcka qep : ℕ) (lOpt tL : Option ℕ) (t : ℕ) (authH b1 : Bool)
    (htL_shift : ∀ l, lOpt = some l → tL = some (l - 1))
    (hAdm : ∀ l, lOpt = some l → (l - 1) + (2 + Δcka) ≤ t)
    (hb1 : b1 = true → lOpt.isSome = true) (A : EndAdv Pt ℓ) :
    ∀ w ∈ support (pRun
      (initFSMultiRaw (dhScheme Dh) pPRNG pFS lam ⟨authH, tL, t⟩ false >>= fun es₀ =>
        (simulateQ (pImpl Δcka qep lOpt b1 ⟨authH, tL, t⟩ ⟨true, tL, t⟩ false) A).run es₀ >>=
        fun p => pure (authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy p.2))
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  intro w hw
  rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw with ⟨z₀, hz₀, hw₁⟩
  have ⟨hinv₀, hrc₀, hσ₀⟩ :=
    initFSMultiRaw_mainInv lam Δcka lOpt tL t authH (fun _ => false) (fun _ => none)
      (fun _ _ h => nomatch h) z₀ hz₀
  rw [hrc₀, hσ₀] at hw₁
  rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw₁ with ⟨z₁, hz₁, hw₂⟩
  have hinv₁ := simulateQ_runPubIdeal_inv C ℓ encT idOf
    (bad := fun _ => False) (P := MainInv Δcka lOpt t)
    (pImpl Δcka qep lOpt b1 ⟨authH, tL, t⟩ ⟨true, tL, t⟩ false)
    (fun q es rc σ u _ hinv hu =>
      implEDF_step_mainInv Δcka qep lOpt tL t authH b1 htL_shift hAdm hb1 q es rc σ hinv u hu)
    A (Or.inl fun _ h => h) z₀.1.1 (fun _ => false) (fun _ => none) hinv₀ z₁ hz₁
  obtain rfl := mem_pRun_pure (by simpa only [StateT.run_pure] using hw₂)
  rcases hinv₁ with hab | hact
  · simp [authOut, hab]
  · simp [authOut, hact.hwin]

end UnifiedPaperEnd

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
      (EndFS Pt C ℓ encT idOf) lam Δcka qep la' tL t A) la (fun la' s => ?_) hqR ?_
  · convert redFSAuthDFPaperMulti_sess_isQueryBoundP (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (EndFS Pt C ℓ encT idOf) lam q Δcka qep tL t la' A hq s using 2
    rename_i x; rcases x with _ | ⟨_, _⟩ <;> rfl
  · refine multiSessPubToAD_support_of_runPubIdeal C ℓ encT idOf (authHopCutoff maxForwardJumps qR la) la _ ?_
    have hms : (EndFS Pt C ℓ encT idOf).maxSkip = maxForwardJumps := rfl
    intro w hw; dsimp only [redFSAuthDFPaperMulti, runFSMultiDFPaper] at hw; rw [hms, bind_assoc] at hw
    cases la with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hw
      exact redFSAuthDFPaperAny_la_false_zero_aux (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (N := authHopCutoff maxForwardJumps qR false)
        lam Δcka qep none tL t true false (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun h => nomatch h) A w hw
    | true =>
      simp only [↓reduceIte] at hw
      exact redFSAuthDFPaperAny_la_true_zero_aux (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (N := authHopCutoff maxForwardJumps qR true)
        lam Δcka qep none false ⟨true, tL, t⟩ ⟨true, tL, t⟩ A w hw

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
  refine multiSessEndWinProb_eq_zero_of_hpIdeal_gen C ℓ encT idOf (min (2 * q) (q + 2)) qR
    (fun la' => redFSAuthDFShiftedPaperMultiGen (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (EndFS Pt C ℓ encT idOf) lam Δcka qep l t authH la' A) la (fun la' s => ?_) hqR ?_
  · convert redFSAuthDFShiftedPaperMultiGen_sess_isQueryBoundP_min (dhScheme Dh)
      (CryptoGames.Ratchet.rootPRNG C.F encPt) (EndFS Pt C ℓ encT idOf) lam q Δcka qep l t authH la' A hq s using 1
    funext x; rcases x with _ | ⟨_, _⟩ <;> rfl
  · refine multiSessPubToAD_support_of_runPubIdeal C ℓ encT idOf (authHopCutoff maxForwardJumps qR la) la _ ?_
    have hms : (EndFS Pt C ℓ encT idOf).maxSkip = maxForwardJumps := rfl
    intro w hw; dsimp only [redFSAuthDFShiftedPaperMultiGen, runFSMultiDFShiftedPaper] at hw; rw [hms, bind_assoc] at hw
    cases la with
    | true =>
      exact redFSAuthDFPaperAny_la_true_zero_aux (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (N := authHopCutoff maxForwardJumps qR true)
        lam Δcka qep (some l) (!authH) ⟨authH, some (l - 1), t⟩ ⟨true, some (l - 1), t⟩ A w hw
    | false =>
      by_cases hAdm : (l - 1) + (2 + Δcka) ≤ t
      · exact redFSAuthDFPaperAny_la_false_zero_aux (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt)
          (encT := encT) (idOf := idOf) (N := authHopCutoff maxForwardJumps qR false)
          lam Δcka qep (some l) (some (l - 1)) t authH (!authH)
          (fun _ h => by cases Option.some.inj h; rfl)
          (fun _ h => by cases Option.some.inj h; exact hAdm)
          (fun _ => rfl) A w hw
      · simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hw
        rcases hw with ⟨_, _, p, _, hwp⟩
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwp
        subst hwp
        have hAdmF : lastLeakGuessAdmissible (2 + Δcka) (some (l - 1)) t = false := by
          simp only [lastLeakGuessAdmissible, healedBy, decide_eq_false_iff_not]
          omega
        simp [authOut, Mode.policy, authLosingConditionsAvoided, hAdmF]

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
