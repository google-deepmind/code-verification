/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3 -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiRealBase -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.WireHop
import Computational.Proofs.E2E.SessionAuthMultiRealCore
import Computational.Proofs.E2E.SessionAuthMultiRealPaperAux
import Computational.Proofs.E2E.SessionAuthMultiRealShiftedAux
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SignalWireRoundTrip

/-!
# Real Multi-Session Hop-3 Coupling (`localAuthDFShiftedDir2Paper ≤ multiSessRealWinProb`)

Couples the post-PRNG local game `localAuthDFShiftedDir2Paper` (`B1`) to the two-mode
(`la = false` + `la = true`) real multi-session `FSMultiSpec` experiment
`multiSessRealWinProb`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiReal

public section

open scoped ENNReal MeasureTheory
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.FSAEAD (ReceiveResult withPub)
open _root_.CryptoGames.FSAEAD.Thm5 (DG SpecialOps corruptSenderH deliverH hInit hp injectH
  transmitHWith)
open _root_.CryptoGames.LibsignalSM.Proofs.WireHop (isQueryBoundP_zero_query_bind)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart dummyKey lAeadR lChainPRG lFS lIdeal lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult healedBy
  lastLeakGuessAdmissible spec)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiSpec FSMultiState Header Mode
  PartyState healEpoch hooksFSMulti initFSMultiRaw mkParties realParty regSessMulti
  regSessOptMulti rootFSMulti sampleT)
open _root_.CryptoGames.SM.Construction.AuthL11 (EStateL LHSDead LState SMCompDF SMSpecDF
  accept_update_self corrDoom_true_of_ge eraseSt eraseSt_accept eraseSt_authOK eraseSt_inTransit
  eraseSt_leakDoom eraseSt_record hooksLocalFixed initLocalFixed lImpl nilSpec
  party_eq_receiverOf_of_sendsIn_false regSess regSessOf rootLFixed
  simulateQ_lImpl_run_lift_sampleT vRecvTail)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF
  afterCorrShifted corrEShiftedPaper deliverForgeEB1 deliverForgeTailB1
  deliverForgeTailB1_eq_injectTailB1 eraseSt_afterCorrShifted eraseSt_trivB1_l11
  evalDist_runLocAtFixedDFShiftedDir2Paper_eq_zero_of_dead implEDFShiftedB1
  implEDFShiftedPaperGen inTransit_mem_trans injectEB1 injectTailB1
  localAuthAtDFShiftedDir2Paper_le_localAuthAtFixedDFShiftedDir2Paper
  localAuthAtFixedDFShiftedDir2Paper localAuthDFShiftedDir2Paper moAuth
  runLocAtFixedDFShiftedDir2Paper runLocAtFixedDFShiftedDir2Paper_pure
  runLocAtFixedDFShiftedDir2Paper_query_bind specDF stepLFixedDFShiftedDir2Paper trivB1)
open _root_.CryptoGames.SM.Engine (Ctx EM EState HM Hooks Policy TComp VP abortE authOut challE
  coinsE commitE deliverE deliverForgeEGen injectEGen liftH run_liftH_bind transmitE
  vRecv vRecvStep1 vRecv_eq_bind vSend)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessOffRange)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF badSendMsgDF)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthMultiRealCore (LePhase MultiVP ct_beq_iff_local
  filter_delete_pos_ne filter_map_delete_pos find_filter_map_trans hdr_beq_iff_local
  hrt_and_len_check lePhase_bind lePhase_of_leOne lePhase_of_lhs_zero liftH_run_eq pubFsImplOpt
  sendsIn_iff_senderOf sendsIn_of_not_sendsIn_succ sim_sampleT_pubImpl)
open Computational.Proofs.E2E.SessionAuthMultiRealPaperAux (activeSessInv_mono_phase
  challE_auth_run_gen liftFSMulti_corruptSender_eval liftFSMulti_deliver_some_eval
  liftFSMulti_inject_none_eval liftFSMulti_inject_some_eval liftFSMulti_transmit_eval)
open Computational.Proofs.E2E.SessionAuthMultiRealShiftedAux (
  localAuthDFShiftedDir2Paper_le_at_zero redFSAuthDFShiftedDir2PaperMulti_offRange_one)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedDir2PaperMulti redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (ActiveSessInv SessHSt
  activeSessInv_corruptSender activeSessInv_deliver activeSessInv_init activeSessInv_inject_phase1
  activeSessInv_inject_phase2 activeSessInv_transmit)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (LeAdd LeOne
  lFS_receive_eq leAdd_bind leAdd_of_la_one pubFsMultiImpl_inl_run sampleVec
  simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)

section Dir2PrivateHelpers

private abbrev DDHSt (Pt : Type) := _root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt
private abbrev SS256 := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)
private abbrev RS256 := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)
private abbrev MsgPt (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ
private abbrev Ct32 := ℕ × LibsignalCiphertextWithSalt32
private abbrev VPL (Pt : Type) :=
  PartyState (DDHSt Pt) Pt (BitVec 256) (SS256 × Option ℕ) (RS256 × Option ℕ)
private abbrev HSL (Pt : Type) := LState Pt (BitVec 256) (BitVec 256) Pt
private abbrev HSM (Pt : Type) := FSMultiState Pt (BitVec 256) (BitVec 256) Pt Ct32
private abbrev Dir2ESL (Pt : Type) (ℓ : ℕ) :=
  EStateL (DDHSt Pt) Pt (BitVec 256) SS256 RS256 (MsgPt ℓ) Ct32 (BitVec 256) Pt
private abbrev Dir2ESM (Pt : Type) (ℓ : ℕ) :=
  EState (MultiVP Pt) (MsgPt ℓ) (Header Pt × Ct32) (HSM Pt)
private abbrev CompDF (Pt : Type) (ℓ : ℕ) :=
  SMCompDF (DDHSt Pt) Pt (BitVec 256) SS256 RS256 (MsgPt ℓ) (BitVec 256) Ct32 Bool

private theorem upd_proj_eq {α β γ : Type} [DecidableEq α] (f : α → β) (a : α) (v : β)
    (p : β → γ) (hp : p v = p (f a)) (x : α) :
    p (Function.update f a v x) = p (f x) := by
  by_cases h : x = a
  · subst h
    simpa [Function.update_self] using hp
  · simp [Function.update_of_ne h]

private theorem lePhase_step {phase1 : Bool} {α β γ : Type}
    {cL : ProbComp α} {cM : ProbComp β} {cLa : ProbComp γ}
    {kL : α → ProbComp Bool} {kM : β → ProbComp Bool} {kLa : γ → ProbComp Bool}
    {aL : α} {aM : β} {aLa : γ}
    (hL : cL = pure aL) (hM : cM = pure aM) (hLa : phase1 = true → cLa = pure aLa)
    (hk : LePhase phase1 (kL aL) (kM aM) (kLa aLa)) :
    LePhase phase1 (cL >>= kL) (cM >>= kM) (cLa >>= kLa) := by
  rw [hL, hM, pure_bind, pure_bind]
  cases phase1
  · exact hk
  · rw [hLa rfl, pure_bind]
    exact hk

private structure Dir2EpStep {StL StM Msg C : Type}
    (gL s₁L : GameState StL Msg C) (gM s₁M : GameState StM Msg C) (P : Party) : Prop where
  herase : eraseSt s₁L = eraseSt s₁M
  hstL : s₁L.st = gL.st
  hstM : s₁M.st = gM.st
  hwinL : s₁L.win = gL.win
  hwinM : s₁M.win = gM.win
  htr : s₁L.trans = gL.trans
  hother : ∀ Q, Q ≠ P → s₁L.epoch Q = gL.epoch Q ∧ s₁L.idx Q = gL.idx Q
  hge : gL.epoch P ≤ s₁L.epoch P
  hle : s₁L.epoch P ≤ gL.epoch P + 1

private theorem dir2_epMgmt_sync {StL StM Msg C : Type}
    {gL : GameState StL Msg C} {gM : GameState StM Msg C}
    (herase : eraseSt gL = eraseSt gM) (qep : ℕ) (P : Party) (bad : Bool) :
    (gL.epMgmt 2 qep P bad = none ∧ gM.epMgmt 2 qep P bad = none) ∨
    ∃ s₁L s₁M, gL.epMgmt 2 qep P bad = some s₁L ∧ gM.epMgmt 2 qep P bad = some s₁M ∧
      Dir2EpStep gL s₁L gM s₁M P ∧
      ((P.sendsIn (gL.epoch P + 1) = false ∧ s₁L.epoch P = gL.epoch P ∧ s₁L.idx P = gL.idx P) ∨
       (P.sendsIn (gL.epoch P + 1) = true ∧ s₁L.epoch P = gL.epoch P + 1 ∧
        s₁L.idx P = 0 ∧ gL.epoch P + 1 ≤ qep)) := by
  obtain ⟨hep, hidx, htL, htr, hch, hcp, hma, hb, hwin, hlk, hcr⟩ :
      gL.epoch = gM.epoch ∧ gL.idx = gM.idx ∧ gL.tL = gM.tL ∧ gL.trans = gM.trans ∧
      gL.chall = gM.chall ∧ gL.comp = gM.comp ∧ gL.maxAcc = gM.maxAcc ∧ gL.b = gM.b ∧
      gL.win = gM.win ∧ gL.leaks = gM.leaks ∧ gL.corrs = gM.corrs := by
    simpa [eraseSt] using herase
  have hsafe : gM.safeCh 2 P = gL.safeCh 2 P := by simp [GameState.safeCh, htL, hep]
  unfold GameState.epMgmt
  rw [← hep, hsafe]
  split_ifs with hsends hq1 hbb hq2
  on_goal 1 => exact Or.inl ⟨rfl, rfl⟩
  on_goal 3 => exact Or.inl ⟨rfl, rfl⟩
  on_goal 3 =>
    exact Or.inr ⟨gL, gM, rfl, rfl,
      ⟨herase, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, le_rfl, Nat.le_succ _⟩,
      Or.inl ⟨Bool.eq_false_iff.mpr hsends, rfl, rfl⟩⟩
  all_goals
    exact Or.inr ⟨_, _, rfl, rfl,
      ⟨by simp [eraseSt, GameState.leak, hep, hidx, htL, htr, hch, hcp, hma, hb, hwin, hlk, hcr],
       rfl, rfl, rfl, rfl, rfl, fun Q hQ => by simp [GameState.leak, Function.update_of_ne hQ],
       by simp [GameState.leak], by simp [GameState.leak]⟩,
      Or.inr ⟨hsends, by simp [GameState.leak], by simp [GameState.leak], by omega⟩⟩

section GenericEngine

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
  {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]

private def vSendStepTail (s₁ : GameState (VP Γv T Sv SSv RSv) M (Header T × E)) (P : Party)
    (m : M) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (p : Option (VP Γv T Sv SSv RSv × (Header T × E)) × HS) :
    TComp tspec (Option (Header T × E) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :=
  (match p.1 with
    | none => do
      abortE
      return none
    | some (st', c) => do
      modify fun (es' : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) =>
        { es' with g := s₁.record 2 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false }
      return some c).run { es with h := p.2 }

private theorem transmitE_to_vSend (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep : ℕ) (pol : Policy) (P : Party) (m0 : M) (rc0 : Option CCoins)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (s₁ : GameState (VP Γv T Sv SSv RSv) M (Header T × E))
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hep : es.g.epMgmt 2 qep P rc0.isSome = some s₁) (hld : pol.leakDoom es.g s₁ = false) :
    (transmitE hk 2 qep pol (P, m0, rc0)).run es =
      ((vSend hk s₁ P (s₁.st P) m0 none rc0).run es.h >>= vSendStepTail s₁ P m0 es) := by
  unfold transmitE
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  simp only [hab, hwin, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hep, hld]
  rw [run_liftH_bind]
  refine bind_congr fun ⟨p1, _⟩ => ?_
  rcases p1 with _ | ⟨_, _⟩
  all_goals simp [vSendStepTail, hab]

private theorem vSend_run_eq (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (s : VP Γv T Sv SSv RSv) (m0 : M)
    (r0 : Option CCoins) (h : HS) :
    (∀ {v : SSv}, s.id.sendsIn (s.tcur + 1) = false → s.vS = some v →
      (vSend hk ctx P s m0 none r0).run h =
        ((hk.fsSend ctx P s.tcur v (s.tcur, s.curCkaMsg) m0 none).run h >>= fun p =>
          pure (p.1.map fun q => ({ s with vS := some q.1 }, ((s.tcur, s.curCkaMsg), q.2)), p.2))) ∧
    (s.id.sendsIn (s.tcur + 1) = true →
      (vSend hk ctx P s m0 none r0).run h =
        ((hk.startSend ctx P (s.tcur + 1) s.γ s.root r0).run h >>= fun p =>
          match p.1 with
          | none => pure (none, p.2)
          | some (γ', T', σ', ss) =>
            (hk.fsSend ctx P (s.tcur + 1) ss (s.tcur + 1, some T') m0 none).run p.2 >>= fun q =>
              pure (q.1.map fun u =>
                ({ s with
                   tcur := s.tcur + 1, γ := γ', curCkaMsg := some T',
                   root := σ', vS := some u.1 }, ((s.tcur + 1, some T'), u.2)), q.2))) := by
  refine ⟨fun hns hv => ?_, fun hs1 => ?_⟩
  · unfold vSend
    simp only [hns, Bool.false_eq_true, ↓reduceIte, hv, StateT.run_bind, pure_bind]
    refine bind_congr fun ⟨r', _⟩ => ?_
    rcases r' with _ | ⟨_, _⟩
    all_goals rfl
  · unfold vSend
    simp only [hs1, ↓reduceIte, StateT.run_bind]
    refine bind_congr fun ⟨r', _⟩ => ?_
    rcases r' with _ | ⟨_, _, _, _⟩
    · simp only [StateT.run_pure, pure_bind]
    · simp only [pure_bind, StateT.run_bind]
      refine bind_congr fun ⟨r'', _⟩ => ?_
      rcases r'' with _ | ⟨_, _⟩
      all_goals rfl

private def forgedStep (qep : ℕ) (moT : Mode)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (P : Party) (c0 : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    TComp tspec (Option (RecvResult M) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :=
  if (es.g.st P).id.sendsIn c0.1.1 || decide ((es.g.st P).tcur + 1 < c0.1.1) then
    pure (some RecvResult.rejected, es)
  else
    (vRecvStep1 hk es.g P (es.g.st P) c0).run es.h >>= fun q =>
      match q.1 with
      | none => (do
          abortE
          return none).run { es with h := q.2 }
      | some none => pure (some RecvResult.rejected, { es with h := q.2 })
      | some (some s₁) => injectTailB1 qep moT hk P c0 s₁ { es with h := q.2 }

private theorem forged_ops_eq_forgedStep (qep : ℕ) (moT : Mode)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (P : Party) (c1 : Header T × E)
    (hab : es.abort = false) (hwin : es.g.win = false) :
    (es.g.inTransit P.other c1 = none → es.g.safeInj 2 = true →
      (injectEB1 hk qep moT.tStar moT.cfg (P, c1)).run es = forgedStep qep moT hk P c1 es) ∧
    (∀ (r0 : Record M (Header T × E)) (c0 : Header T × E),
      r0.pos.epoch = c1.1.1 → es.g.inTransit P.other c0 = some r0 →
      ((es.g.inTransit P.other c1).isSome || es.g.comp.contains r0.pos || (c0.1 != c1.1)) = false →
      (deliverForgeEB1 hk qep moT.tStar moT.cfg (P, c0, c1)).run es =
        forgedStep qep moT hk P c1 es) := by
  have hof : ∀ (k : Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M)) →
      EM tspec Γv T Sv SSv RSv M E HS (Option (RecvResult M))),
      (∀ h', (k none).run { es with h := h' } = (do
          abortE
          return none).run { es with h := h' }) →
      (∀ h', (k (some none)).run { es with h := h' } =
        pure (some RecvResult.rejected, { es with h := h' })) →
      (∀ s₁ h', (liftH (vRecvTail hk es.g P s₁ c1 none) >>= k).run { es with h := h' } =
        injectTailB1 qep moT hk P c1 s₁ { es with h := h' }) →
      (liftH (vRecv hk es.g P (es.g.st P) c1 none) >>= k).run es =
        forgedStep qep moT hk P c1 es := fun k hnone hrej hk_eq => by
    unfold forgedStep
    by_cases hc : ((es.g.st P).id.sendsIn c1.1.1 || decide ((es.g.st P).tcur + 1 < c1.1.1)) = true
    · simp only [hc, ↓reduceIte, liftH_run_eq, StateT.run_bind, vRecv]
      simpa using hrej es.h
    · rw [vRecv_eq_bind]
      simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, liftH_run_eq,
        StateT.run_bind, bind_assoc]
      refine bind_congr fun ⟨q1, q2⟩ => ?_
      rcases q1 with _ | (_ | s₁)
      · exact hnone q2
      · exact hrej q2
      · dsimp only
        rw [← hk_eq s₁ q2]
        simp only [run_liftH_bind, vRecvTail, pure_bind]
        cases s₁.vR c1.1.1 with
        | none => rfl
        | some _ =>
          simp only [StateT.run_bind, bind_assoc]
          refine bind_congr fun ⟨x1, _⟩ => ?_
          rcases x1 with _ | (_ | ⟨_, _, _⟩)
          all_goals rfl
  refine ⟨fun hi hsaf => ?_, fun r0 c0 hep hi hsk => ?_⟩
  on_goal 1 =>
    unfold injectEB1
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [hab, hwin, hi, Option.isSome_none, hsaf, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
  on_goal 2 =>
    unfold deliverForgeEB1
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [hab, hwin, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hi, hsk]
  all_goals
    refine hof _ (fun _ => by simp [hab]) (fun _ => by simp [hab]) fun s₁ h' => ?_
    try rw [← deliverForgeTailB1_eq_injectTailB1 qep moT hk P c1 r0 hep s₁ { es with h := h' }]
    simp only [injectTailB1, deliverForgeTailB1, run_liftH_bind, vRecvTail, hab]
    refine bind_congr fun ⟨x1, _⟩ => ?_
    rcases x1 with _ | (_ | ⟨_, _, _, _⟩)
    all_goals rfl

end GenericEngine

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {qep l t : ℕ} {k_fs : BitVec 256}

private def runMulti0 (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qep l t : ℕ) (la : Bool) (oa : CompDF Pt ℓ) (es : Dir2ESM Pt ℓ)
    (st0 : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf la) (do
        let (_, es') ← (simulateQ
            (implEDFShiftedPaperGen true l
              (hooksFSMulti (dhScheme Dh) (rootPRNG C.F encPt)
                (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 0
                ⟨false, some (l - 1), t⟩ false la)
              2 qep maxForwardJumps t (⟨true, some (l - 1), t⟩ : Mode).cfg
              (⟨true, some (l - 1), t⟩ : Mode).policy) oa).run es
        return (if la then es'.h.lfWin
                else authOut 2 (⟨true, some (l - 1), t⟩ : Mode).policy es'))).run st0

local notation "d2FS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "d2PRNG" => rootPRNG C.F encPt
local notation "d2Mo" => Mode.mk false (some (l - 1)) t
local notation "d2MoT" => Mode.mk true (some (l - 1)) t
local notation "d2HkL" => hooksLocalFixed (dhScheme Dh) d2PRNG d2FS d2Mo 0 k_fs
local notation "d2HkM" => hooksFSMulti (dhScheme Dh) d2PRNG d2FS 0 d2Mo false
local notation "d2Loc" => runLocAtFixedDFShiftedDir2Paper (dhScheme Dh) d2PRNG d2FS 0 qep l d2Mo 0 k_fs
local notation "d2Mul" => runMulti0 (ℓ := ℓ) C Dh encPt encT idOf qep l t
local notation "d2Imp" => pubFsImplOpt C ℓ encT idOf
local notation "d2ASI" => ActiveSessInv C ℓ encT idOf
local notation "d2Inj" =>
  injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps

private theorem runMulti0_query_bind (la : Bool) (q : (SMSpecDF _ _ _ _ _ _ _ _).Domain)
    (cont : _ → CompDF Pt ℓ) (es : Dir2ESM Pt ℓ) (st0 : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) :
    d2Mul la ((liftM (OracleSpec.query q) : SMCompDF _ _ _ _ _ _ _ _ _) >>= cont) es st0 =
      ((simulateQ (d2Imp la)
        ((implEDFShiftedPaperGen true l (d2HkM la) 2 qep maxForwardJumps t (d2MoT).cfg
          (d2MoT).policy q).run es)).run st0 >>=
        fun z => d2Mul la (cont z.1.1) z.1.2 z.2) := by
  unfold runMulti0
  rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self,
    simulateQ_bind, StateT.run_bind, bind_assoc, map_bind]

private theorem sim_lift_sampleT_dir2 {HS α : Type} [SampleableType α]
    (la : Bool) (hM : HS) (st0 : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) :
    (simulateQ (d2Imp la)
      ((StateT.lift (sampleT α) : HM (FSMultiSpec SS256 RS256 Pt (MsgPt ℓ) Ct32) HS α).run hM)).run
        st0 = (($ᵗ α : ProbComp α) >>= fun x => pure ((x, hM), st0)) := by
  change (simulateQ (d2Imp la) (sampleT α >>= fun a => pure (a, hM))).run st0 = _
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    sim_sampleT_pubImpl, bind_assoc, pure_bind]

private theorem runMulti0_coins_step (la : Bool) (n : ℕ) (esM : Dir2ESM Pt ℓ)
    (st0 : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) :
    (simulateQ (d2Imp la) ((implEDFShiftedPaperGen true l (d2HkM la) 2 qep maxForwardJumps t
      (d2MoT).cfg (d2MoT).policy (.inl n)).run esM)).run st0 =
      (liftM (OracleSpec.query (spec := unifSpec) n) >>= fun u => pure ((u, esM), st0)) := by
  have hM : (implEDFShiftedPaperGen true l (d2HkM la) 2 qep maxForwardJumps t
      (d2MoT).cfg (d2MoT).policy (.inl n)).run esM =
    (liftM (OracleSpec.query (spec := unifSpec + FSMultiSpec SS256 RS256 Pt (MsgPt ℓ) Ct32)
      (.inl n)) >>= fun u => pure (u, esM)) := by
    simp [implEDFShiftedPaperGen, QueryImpl.add_apply_inl, coinsE]
  rw [hM, simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, pubFsMultiImpl_inl_run, bind_assoc, pure_bind]

private theorem runLoc_coins_step (n : ℕ) (esL : Dir2ESL Pt ℓ) :
    simulateQ lImpl ((implEDFShiftedB1 l d2HkL (2 + 0) qep (d2FS).maxSkip (d2Mo).tStar
      (moAuth d2Mo).cfg (moAuth d2Mo).policy (.inl n)).run esL) =
      (liftM (OracleSpec.query (spec := unifSpec) n) >>= fun u => pure (u, esL)) := by
  rw [show (implEDFShiftedB1 l d2HkL (2 + 0) qep (d2FS).maxSkip (d2Mo).tStar
        (moAuth d2Mo).cfg (moAuth d2Mo).policy (.inl n)).run esL =
      (liftM (OracleSpec.query (spec := unifSpec + nilSpec) (.inl n)) >>= fun u => pure (u, esL)) by
      simp [implEDFShiftedB1, QueryImpl.add_apply_inl, coinsE], simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, lImpl,
    QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, simulateQ_pure]
  rfl

private theorem dir2_frozen_evalDist (oa : CompDF Pt ℓ) :
    (∀ (la : Bool) (esM : Dir2ESM Pt ℓ) (stM : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)),
      (esM.abort || esM.g.win) = true →
      𝒟[d2Mul la oa esM stM] {true} =
        𝒟[(pure (if la then esM.h.lfWin else authOut 2 (d2MoT).policy esM) : ProbComp Bool)] {true}) ∧
    (∀ (esL : Dir2ESL Pt ℓ), (esL.abort || esL.g.win) = true →
      𝒟[d2Loc oa esL] {true} =
        𝒟[(pure (authOut 2 (moAuth d2Mo).policy esL && (esL.h.lastIdx == some 0)) : ProbComp Bool)]
          {true}) := by
  have hcoins : ∀ (n : ℕ) (f : Fin (n + 1) → ProbComp Bool) (c : ℝ≥0∞), (∀ u, 𝒟[f u] {true} = c) →
      𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= f] {true} = c := by
    intro n f c hf
    rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
      Measurable.of_discrete.aemeasurable, MeasureTheory.lintegral_congr hf,
      MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    exact ⟨fun _ _ _ _ => by simp [runMulti0],
      fun _ _ => congrArg (fun p => 𝒟[p] {true}) (runLocAtFixedDFShiftedDir2Paper_pure ..)⟩
  | query_bind q cont ih =>
    refine ⟨fun la esM stM hfr => ?_, fun esL hfr => ?_⟩
    · rw [runMulti0_query_bind]
      rcases q with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
      · rw [runMulti0_coins_step, bind_assoc]
        simpa only [pure_bind] using hcoins n _ _ fun u => (ih u).1 la esM stM hfr
      all_goals
        simp only [implEDFShiftedPaperGen, injectEGen, deliverForgeEGen, QueryImpl.add_apply,
          transmitE, challE, deliverE, injectEB1, corrEShiftedPaper, deliverForgeEB1,
          StateT.run_bind, StateT.run_get, pure_bind, hfr, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact (ih none).1 la esM stM hfr
    · rw [runLocAtFixedDFShiftedDir2Paper_query_bind]
      unfold stepLFixedDFShiftedDir2Paper
      rcases q with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
      · rw [runLoc_coins_step, bind_assoc]
        simpa only [pure_bind] using hcoins n _ _ fun u => (ih u).2 esL hfr
      all_goals
        simp only [implEDFShiftedB1, QueryImpl.add_apply, transmitE, challE, deliverE, injectEB1,
          corrEShiftedPaper, deliverForgeEB1, StateT.run_bind, StateT.run_get, pure_bind, hfr,
          ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact (ih none).2 esL hfr

private structure Dir2Sync (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (qep t : ℕ) (k_fs : BitVec 256) (phase1 : Bool) (ss0 : SS256) (rs0 : RS256)
    (esL : Dir2ESL Pt ℓ) (esM : Dir2ESM Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  habL : esL.abort = false
  habM : esM.abort = false
  hwinL : esL.g.win = false
  hwinM : esM.g.win = false
  hlfM : esM.h.lfWin = false
  herase : eraseSt esL.g = eraseSt esM.g
  hp : ∀ P, (esL.g.st P).id = P ∧ (esM.g.st P).id = P ∧
    (esL.g.st P).tcur = esL.g.epoch P ∧ (esM.g.st P).tcur = esL.g.epoch P ∧
    (esM.g.st P).γ = (esL.g.st P).γ ∧ (esM.g.st P).root = (esL.g.st P).root ∧
    (esM.g.st P).curCkaMsg = (esL.g.st P).curCkaMsg
  htrans_wf : ∀ r ∈ esL.g.trans, r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch
  hinv : ActiveSessInv C ℓ encT idOf phase1 k_fs ss0 rs0 ((esM.h.book 0).getD {}) (tblM 0) (tblL 0)
  hscorr2 : phase1 = false → ((esM.h.book 0).getD {}).sCorr = true
  hbk_trans : ((esM.h.book 0).getD {}).fsTrans =
    (esL.g.trans.filter (fun r => r.pos.epoch == t)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))
  hbk_count : (esL.g.st (Party.senderOf t)).tcur = t →
    ((esM.h.book 0).getD {}).fsCount = esL.g.idx (Party.senderOf t)
  hsess_nil : ¬ t ≤ (esL.g.st (Party.senderOf t)).tcur →
    esL.h.sessions = [] ∧ esM.h.sessions = [] ∧
    esL.h.cache t = none ∧ esM.h.cache t = none ∧ esM.h.book 0 = none ∧ phase1 = true ∧
    ss0 = (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender k_fs ∧
    rs0 = (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver k_fs
  hsess_sent : t ≤ (esL.g.st (Party.senderOf t)).tcur →
    t ≤ qep ∧ ∃ Tc σc km, esL.h.cache t = some (Tc, σc, k_fs, some 0) ∧
      esM.h.cache t = some (Tc, σc, km, some 0)
  hcache_ne : ∀ ep, ep ≠ t → (esL.h.cache ep = none ∧ esM.h.cache ep = none) ∨
    ∃ Tc σc k, esL.h.cache ep = some (Tc, σc, k, none) ∧ esM.h.cache ep = some (Tc, σc, k, none)
  hvS_rel : ∀ P, ((esL.g.st P).vS = none ∧ (esM.g.st P).vS = none ∧
      ¬ (P = Party.senderOf t ∧ (esL.g.st P).tcur = t)) ∨
    (∃ ss, (esL.g.st P).vS = some (ss, none) ∧ (esM.g.st P).vS = some (.inl ss) ∧
      ¬ (P = Party.senderOf t ∧ (esL.g.st P).tcur = t)) ∨
    (t ≤ (esL.g.st (Party.senderOf t)).tcur ∧ P = Party.senderOf t ∧
      ((esL.g.st P).tcur = t ∨ P.sendsIn (esL.g.st P).tcur = false) ∧
      (esL.g.st P).vS = some (ss0, some 0) ∧ (esM.g.st P).vS = some (.inr 0))
  hvR_ne : ∀ P ep, (P, ep) ≠ (Party.receiverOf t, t) →
    ((esL.g.st P).vR ep = none ∧ (esM.g.st P).vR ep = none) ∨
    ∃ rs, (esL.g.st P).vR ep = some (rs, none) ∧ (esM.g.st P).vR ep = some (.inl rs)
  hvR_star :
    ((esL.g.st (Party.receiverOf t)).vR t = none ∧ (esM.g.st (Party.receiverOf t)).vR t = none ∧
      rs0 = (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver k_fs) ∨
    (t ≤ (esL.g.st (Party.senderOf t)).tcur ∧ t ≤ (esL.g.st (Party.receiverOf t)).tcur ∧
      (esL.g.st (Party.receiverOf t)).vR t = some (rs0, some 0) ∧
      (esM.g.st (Party.receiverOf t)).vR t = some (.inr 0))

local notation "D2S" => Dir2Sync (Pt := Pt) (ℓ := ℓ) C encT idOf qep t k_fs

private theorem dir2_find_fsTrans_eq {phase1 ss0 rs0 esL esM tblM tblL}
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) {c : Header Pt × Ct32} (hc : c.1.1 = t) :
    ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == c) =
      (esL.g.inTransit (Party.senderOf t) c).map fun r => (r.pos.idx, r.ct.1, r.ct.2) := by
  rw [hs.hbk_trans, find_filter_map_trans esL.g.trans t (Party.senderOf t) c hs.htrans_wf rfl hc]
  congr 1
  unfold GameState.inTransit
  congr 1
  funext ⟨pos, _, a1, c1⟩
  rcases c with ⟨a2, c2⟩
  change (pos.sender == Party.senderOf t && (a1 == a2 && c1 == c2)) =
    (pos.sender == Party.senderOf t && decide ((a1, c1) = (a2, c2)))
  congr 1
  exact Bool.eq_iff_iff.mpr (by
    simp only [Bool.and_eq_true, hdr_beq_iff_local, ct_beq_iff_local, decide_eq_true_eq,
      Prod.ext_iff])

private theorem dir2_find_beq_eq (tr : List (ℕ × Header Pt × Ct32)) (h : Header Pt) (e : Ct32) :
    List.find? (fun x => @BEq.beq (Header Pt × Ct32)
      (@instBEqProd (Header Pt) Ct32 inferInstance (@instBEqOfDecidableEq Ct32 inferInstance))
      x.2 (h, e)) tr = tr.find? (fun x => x.2 == (h, e)) := by
  congr 1
  funext x
  change (x.2.1 == h && decide (x.2.2 = e)) = (x.2.1 == h && x.2.2 == e)
  congr 1
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, ct_beq_iff_local])

private theorem dir2_corrupt0_step {phase1 ss0 rs0 esL esM tblM tblL}
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) (hsent : t ≤ (esL.g.st (Party.senderOf t)).tcur) :
    ∃ sM_c,
      ((corruptSenderH (lChainPRG C.F) (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _)).run
        (tblM 0) = pure (some ss0, sM_c) ∧
      D2S false ss0 rs0 esL
        { esM with h := { esM.h with
            book := Function.update esM.h.book 0
              (some { (esM.h.book 0).getD {} with sCorr := true }) } }
        (Function.update tblM 0 sM_c) tblL := by
  obtain ⟨sM_c, hstep, hinv'⟩ := activeSessInv_corruptSender C ℓ encT idOf
    (activeSessInv_mono_phase C ℓ encT idOf (fun h => Bool.noConfusion h)
      (fun h => Bool.noConfusion h) hs.hinv)
  exact ⟨sM_c, hstep,
    { hs with
      hinv := by simpa [Function.update_self] using hinv'
      hscorr2 := fun _ => by simp
      hbk_trans := by simpa [Function.update_self] using hs.hbk_trans
      hbk_count := fun ht => by simpa [Function.update_self] using hs.hbk_count ht
      hsess_nil := fun hnot => absurd hsent hnot }⟩

private theorem dir2_corrE_cases {phase1 ss0 rs0 esL esM tblM tblL}
    (ht2 : 2 ≤ t) (hl : l = t - 1) (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) (P : Party) :
    (∃ esL', esL'.abort = true ∧ simulateQ lImpl ((corrEShiftedPaper l d2HkL
        (d2MoT).policy P).run esL) = pure (none, esL')) ∨
    (∃ u esL' esM', D2S phase1 ss0 rs0 esL' esM' tblM tblL ∧
      simulateQ lImpl ((corrEShiftedPaper l d2HkL (d2MoT).policy P).run esL) = pure (u, esL') ∧
      ∀ la st0, (simulateQ (d2Imp la) ((corrEShiftedPaper l (d2HkM la)
          (d2MoT).policy P).run esM)).run st0 = pure ((u, esM'), st0)) ∨
    (∃ u esL' esM' tblM', D2S false ss0 rs0 esL' esM' tblM' tblL ∧
      simulateQ lImpl ((corrEShiftedPaper l d2HkL (d2MoT).policy P).run esL) = pure (u, esL') ∧
      (simulateQ (d2Imp false) ((corrEShiftedPaper l (d2HkM false)
          (d2MoT).policy P).run esM)).run (fun _ => false, tblM) =
        pure ((u, esM'), (fun _ => false, tblM'))) := by
  have hallow_eq : esM.g.corrAllowedPaper P = esL.g.corrAllowedPaper P := by
    have hch : esM.g.chall = esL.g.chall := congrArg GameState.chall hs.herase.symm
    simp only [GameState.corrAllowedPaper, hch]
  by_cases hallow : esL.g.corrAllowedPaper P = true
  on_goal 2 =>
    exact Or.inr (Or.inl ⟨none, esL, esM, hs,
      by simp [corrEShiftedPaper, hs.habL, hs.hwinL, Bool.eq_false_iff.mpr hallow],
      fun _ _ => by simp [corrEShiftedPaper, hs.habM, hs.hwinM, hallow_eq, Bool.eq_false_iff.mpr hallow]⟩)
  have hdoom_eq :
      ((d2MoT).policy.leakDoom esM.g (afterCorrShifted l esM.g P) || (d2MoT).policy.corrDoom esM.g P) =
      ((d2MoT).policy.leakDoom esL.g (afterCorrShifted l esL.g P) || (d2MoT).policy.corrDoom esL.g P) := by
    have hep : esM.g.epoch = esL.g.epoch := congrArg GameState.epoch hs.herase.symm
    have htL : esM.g.tL = esL.g.tL := congrArg GameState.tL hs.herase.symm
    have hlk : esM.g.leaks = esL.g.leaks := congrArg GameState.leaks hs.herase.symm
    simp only [Policy.leakDoom, Policy.corrDoom, afterCorrShifted, GameState.leak, hep, htL, hlk]
  by_cases hdoom : ((d2MoT).policy.leakDoom esL.g (afterCorrShifted l esL.g P) ||
      (d2MoT).policy.corrDoom esL.g P) = true
  · exact Or.inl ⟨{ esL with abort := true }, rfl, by
      simp only [corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.hwinL,
        Bool.false_or, hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdoom, abortE,
        StateT.run_modify, StateT.run_pure, simulateQ_pure]⟩
  have hdoom_f := Bool.eq_false_iff.mpr hdoom
  have hvR_rel : ∀ ep, ((esL.g.st P).vR ep = none ∧ (esM.g.st P).vR ep = none) ∨
      ∃ rs, (esL.g.st P).vR ep = some (rs, none) ∧ (esM.g.st P).vR ep = some (.inl rs) := fun ep => by
    by_cases hPep : (P, ep) = (Party.receiverOf t, t)
    · obtain ⟨hP, hep⟩ := Prod.mk.inj hPep
      subst hP
      subst ep
      rcases hs.hvR_star with ⟨hL, hM, _⟩ | ⟨_, hge, _, _⟩
      · exact Or.inl ⟨hL, hM⟩
      · rw [(hs.hp _).2.2.1] at hge
        have hadm : lastLeakGuessAdmissible (2 + 0) (some (l - 1)) t = true := by
          simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq]
          omega
        exact absurd ((corrDoom_true_of_ge 0 d2MoT rfl hadm esL.g hge).symm.trans
          (Bool.or_eq_false_iff.mp hdoom_f).2) (by decide)
    · exact hs.hvR_ne P ep hPep
  have hac : ∀ {St} (g : GameState St (MsgPt ℓ) (Header Pt × Ct32)),
      (afterCorrShifted l g P).st = g.st ∧ (afterCorrShifted l g P).win = g.win ∧
      (afterCorrShifted l g P).epoch = g.epoch ∧ (afterCorrShifted l g P).idx = g.idx ∧
      (afterCorrShifted l g P).trans = g.trans := fun g => by
    unfold afterCorrShifted GameState.leak
    split_ifs
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hLst, hLw, hLep, hLidx, hLtr⟩ := hac esL.g
  obtain ⟨hMst, hMw, _, _, _⟩ := hac esM.g
  have hs_ac : D2S phase1 ss0 rs0
      { esL with g := afterCorrShifted l esL.g P }
      { esM with g := afterCorrShifted l esM.g P } tblM tblL :=
    { hs with
      hwinL := hLw.trans hs.hwinL
      hwinM := hMw.trans hs.hwinM
      herase := eraseSt_afterCorrShifted hs.herase l P
      hp := fun Q => by simpa only [hLst, hMst, hLep] using hs.hp Q
      htrans_wf := fun r hr => hs.htrans_wf r (hLtr ▸ hr)
      hbk_trans := hLtr ▸ hs.hbk_trans
      hbk_count := hLst ▸ hLidx ▸ hs.hbk_count
      hsess_nil := hLst ▸ hs.hsess_nil
      hsess_sent := hLst ▸ hs.hsess_sent
      hvS_rel := fun Q => hLst ▸ hMst ▸ hs.hvS_rel Q
      hvR_ne := fun Q ep hne => hLst ▸ hMst ▸ hs.hvR_ne Q ep hne
      hvR_star := hLst ▸ hMst ▸ hs.hvR_star }
  have hrp : ∀ (vS : Option SS256) (vRM : ℕ → Option RS256),
      (∀ ep, vRM ep = ((esL.g.st P).vR ep).map Prod.fst) →
      realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root vS vRM =
      realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root vS
        (fun ep => ((esL.g.st P).vR ep).map Prod.fst) := fun _ _ hv => by
    have hpP := hs.hp P
    simp only [realParty, hpP.1, hpP.2.1, hpP.2.2.1, hpP.2.2.2.1, hpP.2.2.2.2.1, hpP.2.2.2.2.2.1,
      hpP.2.2.2.2.2.2, funext hv]
  have hL_sim : ∀ (vS : Option SS256) (tag : Option ℕ), (esL.g.st P).vS = vS.map (·, tag) →
      simulateQ lImpl ((corrEShiftedPaper l d2HkL (d2MoT).policy P).run esL) =
        pure (some (realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root vS
          (fun ep => ((esL.g.st P).vR ep).map Prod.fst)),
          { esL with g := afterCorrShifted l esL.g P }) := fun vS _ hvSL => by
    cases vS
    all_goals
      simp only [Option.map_none, Option.map_some] at hvSL
      simp only [corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind, hs.habL,
        hs.hwinL, Bool.false_or, hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hdoom_f, liftH_run_eq, hooksLocalFixed, hvSL, Option.map_none, Option.map_some,
        StateT.run_pure, StateT.run_modify, simulateQ_pure]
  rcases hs.hvS_rel P with ⟨hvSL, hvSM, _⟩ | ⟨ss, hvSL, hvSM, _⟩ | ⟨ht_le, _, _, hvSL, hvSM⟩
  on_goal 3 =>
    obtain ⟨sM', hcorr_step, hs_c⟩ := dir2_corrupt0_step hs_ac (hLst ▸ ht_le)
    refine Or.inr (Or.inr ⟨_, _, _, _, hs_c, hL_sim (some ss0) (some 0) hvSL, ?_⟩)
  on_goal 1 => refine Or.inr (Or.inl ⟨_, _, _, hs_ac, hL_sim none none hvSL, fun la st0 => ?_⟩)
  on_goal 2 => refine Or.inr (Or.inl ⟨_, _, _, hs_ac, hL_sim (some ss) none hvSL, fun la st0 => ?_⟩)
  all_goals
    rcases hvR_rel t with ⟨_, hvt⟩ | ⟨rs, _, hvt⟩
    all_goals
      simp only [corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind, hs.habM,
        hs.hwinM, Bool.false_or, hallow_eq, hallow, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hdoom_eq, hdoom_f, liftH_run_eq, hooksFSMulti, hvSM, hvt,
        StateT.run_modify, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc]
      try rw [liftFSMulti_corruptSender_eval C encT idOf 0 esM.h tblM hcorr_step]
      try simp only [pure_bind, StateT.run_bind, StateT.run_pure, StateT.run_modify, simulateQ_pure]
      rw [hrp _ _ fun ep => by
        rcases hvR_rel ep with ⟨hL, hM⟩ | ⟨rs', hL, hM⟩
        all_goals simp [hL, hM]]

private theorem dir2Sync_accept {phase1 ss0 rs0 rs0' esL esM tblM tblL tblM' tblL'}
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) (P : Party) (ep i' : ℕ)
    (hsends_f : P.sendsIn ep = false) (hep_le : ep ≤ (esL.g.st P).tcur + 1)
    (γ' : DDHSt Pt) (σ' : BitVec 256) (vRL : Option (RS256 × Option ℕ)) (vRM : Option (RS256 ⊕ ℕ))
    (hL' : HSL Pt) (hM' : HSM Pt) (hlf' : hM'.lfWin = false)
    (hL_cache : hL'.cache = esL.h.cache) (hM_cache : hM'.cache = esM.h.cache)
    (hinv' : d2ASI phase1 k_fs ss0 rs0' ((hM'.book 0).getD {}) (tblM' 0) (tblL' 0))
    (hcase : (ep ≠ t ∧ rs0' = rs0 ∧ (∃ rs', vRL = some (rs', none) ∧ vRM = some (.inl rs')) ∧
        hL'.sessions = esL.h.sessions ∧ hM'.sessions = esM.h.sessions ∧ hM'.book = esM.h.book) ∨
      (ep = t ∧ P = Party.receiverOf t ∧ P.other = Party.senderOf t ∧
        t ≤ (esL.g.st (Party.senderOf t)).tcur ∧ vRL = some (rs0', some 0) ∧ vRM = some (.inr 0) ∧
        hM'.book = Function.update esM.h.book 0 (some
          { (esM.h.book 0).getD {} with
            fsTrans := ((esM.h.book 0).getD {}).fsTrans.filter (·.1 != i') }))) :
    let stL' : VPL Pt :=
      { esL.g.st P with
        tcur := max (esL.g.st P).tcur ep, γ := γ', root := σ',
        vR := Function.update (esL.g.st P).vR ep vRL }
    let stM' : MultiVP Pt :=
      { esM.g.st P with
        tcur := max (esM.g.st P).tcur ep, γ := γ', root := σ',
        vR := Function.update (esM.g.st P).vR ep vRM }
    D2S phase1 ss0 rs0'
      { esL with g := esL.g.accept P stL' ⟨P.other, ep, i'⟩, h := hL' }
      { esM with g := esM.g.accept P stM' ⟨P.other, ep, i'⟩, h := hM' } tblM' tblL' := by
  intro stL' stM'
  let gL' := esL.g.accept P stL' ⟨P.other, ep, i'⟩
  let gM' := esM.g.accept P stM' ⟨P.other, ep, i'⟩
  have htcur_eq := (hs.hp P).2.2.2.1.trans (hs.hp P).2.2.1.symm
  have hnot_ep_t : Party.senderOf t = P → ep ≠ t := fun hPs heq =>
    Bool.noConfusion ((heq ▸ (sendsIn_iff_senderOf P t).mpr hPs.symm).symm.trans hsends_f)
  have hmax_s : Party.senderOf t = P → max (esL.g.st P).tcur ep = t → (esL.g.st P).tcur = t :=
    fun hPs hm => by
      have := hnot_ep_t hPs
      omega
  have htcur_s : t ≤ (gL'.st (Party.senderOf t)).tcur ↔ t ≤ (esL.g.st (Party.senderOf t)).tcur := by
    by_cases hPs : Party.senderOf t = P
    · subst hPs
      have := hnot_ep_t rfl
      simp only [gL', GameState.accept, GameState.delete, Function.update_self, stL']
      omega
    · simp only [gL', GameState.accept, GameState.delete, Function.update_of_ne hPs]
  have hsc_cnt : ((hM'.book 0).getD {}).sCorr = ((esM.h.book 0).getD {}).sCorr ∧
      ((hM'.book 0).getD {}).fsCount = ((esM.h.book 0).getD {}).fsCount := by
    rcases hcase with ⟨_, _, _, _, _, hMb⟩ | ⟨_, _, _, _, _, _, hMb⟩
    all_goals simp [hMb]
  refine
    { hs with
      hlfM := hlf'
      herase := eraseSt_accept hs.herase P stL' stM' _
      hp := fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          have hpP := hs.hp Q
          simp [GameState.accept, GameState.delete, stL', stM', hpP.1, hpP.2.1, hpP.2.2.1,
            htcur_eq, hpP.2.2.2.2.2.2]
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hs.hp Q
      htrans_wf := fun r hr => hs.htrans_wf r (by
        simpa [GameState.accept, GameState.delete] using (List.mem_filter.mp hr).1)
      hinv := hinv'
      hscorr2 := fun hp => hsc_cnt.1.trans (hs.hscorr2 hp)
      hbk_trans := by
        rcases hcase with ⟨hne, _, _, _, _, hMb⟩ | ⟨rfl, _, hPo, _, _, _, hMb⟩
        · simpa [hMb, GameState.accept, GameState.delete,
            filter_delete_pos_ne esL.g.trans ⟨P.other, ep, i'⟩ t hne.symm] using hs.hbk_trans
        · simp only [hMb, Function.update_self, Option.getD_some, hs.hbk_trans,
            GameState.accept, GameState.delete]
          exact (filter_map_delete_pos esL.g.trans ⟨P.other, ep, i'⟩ ep rfl
            (fun r0 hr0 hep => by rw [(hs.htrans_wf r0 hr0).2, hep, ← hPo])).symm
      hbk_count := fun heq => hsc_cnt.2.trans (hs.hbk_count (by
        by_cases hPs : Party.senderOf t = P
        · exact hPs.symm ▸ hmax_s hPs (by
            simpa [hPs, GameState.accept, GameState.delete, stL'] using heq)
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hPs] using heq))
      hsess_nil := fun hnot => by
        have hnot0 := mt htcur_s.mpr hnot
        rcases hcase with ⟨_, rfl, _, hLs, hMs, hMb⟩ | ⟨_, _, _, hsent, _⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs.hsess_nil hnot0
          exact ⟨hLs.trans h1, hMs.trans h2, hL_cache ▸ h3, hM_cache ▸ h4, hMb ▸ h5, h6, h7, h8⟩
        · exact absurd hsent hnot0
      hsess_sent := fun hge => by
        obtain ⟨hq, Tc, σc, km, hcL, hcM⟩ := hs.hsess_sent (htcur_s.mp hge)
        exact ⟨hq, Tc, σc, km, hL_cache ▸ hcL, hM_cache ▸ hcM⟩
      hcache_ne := fun ep' hne => hL_cache ▸ hM_cache ▸ hs.hcache_ne ep' hne
      hvS_rel := fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          simp only [GameState.accept, GameState.delete, Function.update_self, stL', stM']
          rcases hs.hvS_rel Q with ⟨hL, hM, hnot⟩ | ⟨ss, hL, hM, hnot⟩ | ⟨ht_le, hQs, hcur_or, hL, hM⟩
          · exact Or.inl ⟨hL, hM, fun ⟨hQs, hm⟩ => hnot ⟨hQs, hmax_s hQs.symm hm⟩⟩
          · exact Or.inr (Or.inl ⟨ss, hL, hM, fun ⟨hQs, hm⟩ => hnot ⟨hQs, hmax_s hQs.symm hm⟩⟩)
          · refine Or.inr (Or.inr ⟨by
                subst hQs
                simp only [Function.update_self]
                omega, hQs, ?_, hL, hM⟩)
            by_cases hle : ep ≤ (esL.g.st Q).tcur
            · rwa [Nat.max_eq_left hle]
            · exact Or.inr (by rwa [Nat.max_eq_right (by omega)])
        · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ]
          exact (hs.hvS_rel Q).imp id (Or.imp id fun ⟨ht_le, hQs, hrest⟩ =>
            ⟨by simpa [gL', GameState.accept, GameState.delete] using htcur_s.mpr ht_le, hQs, hrest⟩)
      hvR_ne := fun Q ep' hne => by
        by_cases hQ : Q = P
        · subst hQ
          simp only [GameState.accept, GameState.delete, Function.update_self, stL', stM']
          by_cases hep' : ep' = ep
          · subst hep'
            rcases hcase with ⟨_, _, ⟨rs', rfl, rfl⟩, _⟩ | ⟨rfl, rfl, _⟩
            · exact Or.inr ⟨rs', by simp, by simp⟩
            · exact absurd rfl hne
          · simpa [Function.update_of_ne hep'] using hs.hvR_ne Q ep' hne
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hs.hvR_ne Q ep' hne
      hvR_star := by
        simp only [GameState.accept, GameState.delete]
        rcases hcase with ⟨hne, rfl, _, _⟩ | ⟨rfl, rfl, _, hsent, rfl, rfl, _⟩
        · have hstarL := upd_proj_eq esL.g.st P stL' (·.vR t)
            (by simp [stL', Function.update_of_ne hne.symm]) (Party.receiverOf t)
          have hstarM := upd_proj_eq esM.g.st P stM' (·.vR t)
            (by simp [stM', Function.update_of_ne hne.symm]) (Party.receiverOf t)
          have hmono : (esL.g.st (Party.receiverOf t)).tcur ≤ (gL'.st (Party.receiverOf t)).tcur := by
            by_cases hPr : Party.receiverOf t = P
            · simp [gL', GameState.accept, GameState.delete, hPr, stL']
            · simp [gL', GameState.accept, GameState.delete, Function.update_of_ne hPr]
          exact hs.hvR_star.imp (fun ⟨h1, h2, h3⟩ => ⟨hstarL.trans h1, hstarM.trans h2, h3⟩)
            (fun ⟨h1, h2, h3, h4⟩ => ⟨by simpa [gL', GameState.accept, GameState.delete] using htcur_s.mpr h1,
              by simpa [gL', GameState.accept, GameState.delete] using le_trans h2 hmono,
              hstarL.trans h3, hstarM.trans h4⟩)
        · exact Or.inr ⟨by simpa [gL', GameState.accept, GameState.delete] using htcur_s.mpr hsent,
            by simp [stL'], by simp [stL'], by simp [stM']⟩ }

private theorem dir2Sync_record {phase1 phase1' ss0 ss0' rs0 esL esM tblM tblL tblM' tblL'}
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) {s₁L : Ctx _ _ _ _ _ _ _} {s₁M : Ctx _ _ _ _ _ _ _}
    (P : Party) (he : Dir2EpStep esL.g s₁L esM.g s₁M P)
    (hP_sends : P = Party.senderOf (s₁L.epoch P))
    (γ' : DDHSt Pt) (T' : Option Pt) (σ' : BitVec 256)
    (vSL : Option (SS256 × Option ℕ)) (vSM : Option (SS256 ⊕ ℕ))
    (m : MsgPt ℓ) (e : Ct32) (hL' : HSL Pt) (hM' : HSM Pt) (hlf' : hM'.lfWin = false)
    (hh_cache_ne : ∀ ep', ep' ≠ t → (hL'.cache ep' = none ∧ hM'.cache ep' = none) ∨
      ∃ Tc σc k, hL'.cache ep' = some (Tc, σc, k, none) ∧ hM'.cache ep' = some (Tc, σc, k, none))
    (hcase : (s₁L.epoch P ≠ t ∧ phase1' = phase1 ∧ ss0' = ss0 ∧ tblM' = tblM ∧ tblL' = tblL ∧
        ((vSL = none ∧ vSM = none) ∨ ∃ ss, vSL = some (ss, none) ∧ vSM = some (.inl ss)) ∧
        hL'.sessions = esL.h.sessions ∧ hM'.sessions = esM.h.sessions ∧
        hM'.book = esM.h.book ∧ hL'.cache t = esL.h.cache t ∧ hM'.cache t = esM.h.cache t) ∨
      (s₁L.epoch P = t ∧ t ≤ qep ∧ vSL = some (ss0', some 0) ∧ vSM = some (.inr 0) ∧
        (∃ Tc σc km, hL'.cache t = some (Tc, σc, k_fs, some 0) ∧
          hM'.cache t = some (Tc, σc, km, some 0)) ∧
        d2ASI phase1' k_fs ss0' rs0 ((hM'.book 0).getD {}) (tblM' 0) (tblL' 0) ∧
        (phase1' = false → ((hM'.book 0).getD {}).sCorr = true) ∧
        ((hM'.book 0).getD {}).fsCount = s₁L.idx P + 1 ∧
        ((hM'.book 0).getD {}).fsTrans =
          (s₁L.idx P + 1, (t, T'), e) :: ((esM.h.book 0).getD {}).fsTrans)) :
    let stL' : VPL Pt :=
      { esL.g.st P with tcur := s₁L.epoch P, γ := γ', curCkaMsg := T', root := σ', vS := vSL }
    let stM' : MultiVP Pt :=
      { esM.g.st P with tcur := s₁L.epoch P, γ := γ', curCkaMsg := T', root := σ', vS := vSM }
    let recL : Record (MsgPt ℓ) (Header Pt × Ct32) :=
      ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, (s₁L.epoch P, T'), e⟩
    let recM : Record (MsgPt ℓ) (Header Pt × Ct32) :=
      ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (s₁L.epoch P, T'), e⟩
    D2S phase1' ss0' rs0
      { esL with g := s₁L.record 2 P stL' recL false, h := hL' }
      { esM with g := s₁M.record 2 P stM' recM false, h := hM' } tblM' tblL' := by
  intro stL' stM' recL recM
  have hs₁_ep : s₁M.epoch = s₁L.epoch := congrArg GameState.epoch he.herase.symm
  have hs₁_idx : s₁M.idx = s₁L.idx := congrArg GameState.idx he.herase.symm
  have hrec_eq : recM = recL := by simp [recL, recM, hs₁_ep, hs₁_idx]
  have htcur_mono : ∀ Q, (esL.g.st Q).tcur ≤ ((s₁L.record 2 P stL' recL false).st Q).tcur := fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      simp only [GameState.record, he.hstL, Function.update_self, stL', (hs.hp Q).2.2.1]
      exact he.hge
    · simp [GameState.record, he.hstL, Function.update_of_ne hQ]
  have hvRL : ∀ Q, ((s₁L.record 2 P stL' recL false).st Q).vR = (esL.g.st Q).vR := fun Q => by
    simpa [GameState.record, he.hstL] using upd_proj_eq esL.g.st P stL' (·.vR) rfl Q
  have hvRM : ∀ Q, ((s₁M.record 2 P stM' recM false).st Q).vR = (esM.g.st Q).vR := fun Q => by
    simpa [GameState.record, he.hstM] using upd_proj_eq esM.g.st P stM' (·.vR) rfl Q
  refine
    { habL := hs.habL
      habM := hs.habM
      hwinL := by simp [GameState.record, he.hwinL, hs.hwinL]
      hwinM := by simp [GameState.record, he.hwinM, hs.hwinM]
      hlfM := hlf'
      herase := hrec_eq ▸ eraseSt_record he.herase 2 P stL' stM' recL false
      hp := fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          have hpQ := hs.hp Q
          simp [GameState.record, he.hstL, he.hstM, stL', stM', hpQ.1, hpQ.2.1]
        · simpa [GameState.record, he.hstL, he.hstM, Function.update_of_ne hQ,
            (he.hother Q hQ).1] using hs.hp Q
      htrans_wf := fun r hr => by
        rcases (by simpa [GameState.record, he.htr] using hr) with rfl | hr
        · exact ⟨rfl, hP_sends⟩
        · exact hs.htrans_wf r hr
      hinv := by
        rcases hcase with ⟨_, rfl, rfl, rfl, rfl, _, _, _, hbk, _⟩ | ⟨_, _, _, _, _, hinv', _⟩
        · exact hbk ▸ hs.hinv
        · exact hinv'
      hscorr2 := by
        rcases hcase with ⟨_, rfl, _, _, _, _, _, _, hbk, _⟩ | ⟨_, _, _, _, _, _, hsc', _⟩
        · exact hbk ▸ hs.hscorr2
        · exact hsc'
      hbk_trans := by
        rcases hcase with ⟨hne, _, _, _, _, _, _, _, hbk, _⟩ | ⟨heq, _, _, _, _, _, _, _, htr'⟩
        · have hbeq : (recL.pos.epoch == t) = false := beq_false_of_ne hne
          simpa [hbk, GameState.record, he.htr, List.filter_cons, hbeq] using hs.hbk_trans
        · dsimp only
          rw [htr', ← heq]
          simp only [GameState.record, recL, he.htr, heq, BEq.rfl, ↓reduceIte, List.filter_cons,
            List.map_cons]
          exact congrArg _ hs.hbk_trans
      hbk_count := fun htcur => by
        dsimp only
        rcases hcase with ⟨hne, _, _, _, _, _, _, _, hbk, _⟩ | ⟨heq, _, _, _, _, _, _, hcnt', _⟩
        · rw [hbk]
          by_cases hPs : Party.senderOf t = P
          · exact absurd (by simpa [hPs, GameState.record, he.hstL, stL'] using htcur) hne
          · simp only [GameState.record, he.hstL, Function.update_of_ne hPs] at htcur ⊢
            rw [(he.hother _ hPs).2]
            exact hs.hbk_count htcur
        · have hPs : P = Party.senderOf t := heq ▸ hP_sends
          rw [hcnt', ← hPs]
          simp [GameState.record, recL]
      hsess_nil := fun hnot => by
        rcases hcase with ⟨_, rfl, rfl, _, _, _, hLs, hMs, hbk, hcL, hcM⟩ | ⟨heq, _⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            hs.hsess_nil (fun hle => hnot (le_trans hle (htcur_mono _)))
          exact ⟨hLs.trans h1, hMs.trans h2, hcL.trans h3, hcM.trans h4,
            (congrFun hbk 0).trans h5, h6, h7, h8⟩
        · have hPs : P = Party.senderOf t := heq ▸ hP_sends
          exact absurd (by simp [GameState.record, he.hstL, ← hPs, stL', heq]) hnot
      hsess_sent := fun hle => by
        rcases hcase with ⟨hne, _, _, _, _, _, _, _, _, hcL, hcM⟩ | ⟨_, hqep, _, _, hct, _⟩
        · have hle0 : t ≤ (esL.g.st (Party.senderOf t)).tcur := by
            by_cases hPs : Party.senderOf t = P
            · subst hPs
              have := he.hle
              simp only [GameState.record, he.hstL, Function.update_self, stL', (hs.hp _).2.2.1] at hle ⊢
              omega
            · simpa [GameState.record, he.hstL, Function.update_of_ne hPs] using hle
          obtain ⟨hq, Tc, σc, km, hc1, hc2⟩ := hs.hsess_sent hle0
          exact ⟨hq, Tc, σc, km, hcL.trans hc1, hcM.trans hc2⟩
        · exact ⟨hqep, hct⟩
      hcache_ne := hh_cache_ne
      hvS_rel := fun Q => by
        rcases hcase with ⟨hne, _, rfl, _, _, hvS_new, _⟩ | ⟨heq, _, rfl, rfl, _⟩
        · by_cases hQ : Q = P
          · subst hQ
            simp only [GameState.record, he.hstL, he.hstM, Function.update_self, stL', stM']
            exact hvS_new.imp (fun ⟨h1, h2⟩ => ⟨h1, h2, fun h => hne h.2⟩)
              (fun ⟨ss, h1, h2⟩ => Or.inl ⟨ss, h1, h2, fun h => hne h.2⟩)
          · simp only [GameState.record, he.hstL, he.hstM, Function.update_of_ne hQ]
            exact (hs.hvS_rel Q).imp id (Or.imp id fun ⟨h1, hrest⟩ =>
              ⟨by simpa [GameState.record, he.hstL] using le_trans h1 (htcur_mono _), hrest⟩)
        · have hPs : P = Party.senderOf t := heq ▸ hP_sends
          by_cases hQ : Q = P
          · subst hQ
            simp only [GameState.record, he.hstL, he.hstM, Function.update_self]
            exact Or.inr (Or.inr ⟨by simp [← hPs, stL', heq], hPs, Or.inl heq, rfl, rfl⟩)
          · simp only [GameState.record, he.hstL, he.hstM, Function.update_of_ne hQ]
            rcases hs.hvS_rel Q with h1 | h2 | ⟨_, h2, _⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact absurd (h2.trans hPs.symm) hQ
      hvR_ne := fun Q ep' hne => by
        rw [hvRL Q, hvRM Q]
        exact hs.hvR_ne Q ep' hne
      hvR_star := by
        rw [hvRL (Party.receiverOf t), hvRM (Party.receiverOf t)]
        exact hs.hvR_star.imp id fun ⟨h1, h2, h3, h4⟩ =>
          ⟨le_trans h1 (htcur_mono _), le_trans h2 (htcur_mono _), h3, h4⟩ }

private theorem dir2_vRecv_step1 {phase1 ss0 rs0 esL esM tblM tblL}
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) (P : Party) (c : Header Pt × Ct32)
    (hsends_f : P.sendsIn c.1.1 = false) (ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1) :
    (∃ s₁L? s₁M?, (vRecvStep1 d2HkL esL.g P (esL.g.st P) c).run esL.h = pure (s₁L?, esL.h) ∧
      (∀ la, (vRecvStep1 (d2HkM la) esM.g P (esM.g.st P) c).run esM.h = pure (s₁M?, esM.h)) ∧
      ((s₁L? = some none ∧ s₁M? = some none) ∨
       (∃ s₁L s₁M, s₁L? = some (some s₁L) ∧ s₁M? = some (some s₁M) ∧
         s₁L.vR c.1.1 = none ∧ s₁M.vR c.1.1 = none))) ∨
    (c.1.1 ≠ t ∧ ∃ γ' σ' rs,
      (vRecvStep1 d2HkL esL.g P (esL.g.st P) c).run esL.h = pure (some (some { esL.g.st P with
          tcur := max (esL.g.st P).tcur c.1.1, γ := γ', root := σ',
          vR := Function.update (esL.g.st P).vR c.1.1 (some (rs, none)) }), esL.h) ∧
      (∀ la, (vRecvStep1 (d2HkM la) esM.g P (esM.g.st P) c).run esM.h = pure (some (some
        { esM.g.st P with
          tcur := max (esM.g.st P).tcur c.1.1, γ := γ', root := σ',
          vR := Function.update (esM.g.st P).vR c.1.1 (some (.inl rs)) }), esM.h))) ∨
    (c.1.1 = t ∧ P = Party.receiverOf t ∧ t ≤ (esL.g.st (Party.senderOf t)).tcur ∧ t ≤ qep ∧
      ∃ γ' σ', (vRecvStep1 d2HkL esL.g P (esL.g.st P) c).run esL.h = pure (some (some
          { esL.g.st P with
            tcur := max (esL.g.st P).tcur t, γ := γ', root := σ',
            vR := Function.update (esL.g.st P).vR t (some (rs0, some 0)) }), esL.h) ∧
        (∀ la, (vRecvStep1 (d2HkM la) esM.g P (esM.g.st P) c).run esM.h = pure (some (some
          { esM.g.st P with
            tcur := max (esM.g.st P).tcur t, γ := γ', root := σ',
            vR := Function.update (esM.g.st P).vR t (some (.inr 0)) }), esM.h))) := by
  rcases c with ⟨⟨ep0, Topt⟩, ct0⟩
  dsimp only at hsends_f ht_le ⊢
  have hpP := hs.hp P
  have htcur_eq := hpP.2.2.2.1.trans hpP.2.2.1.symm
  have hP_recv := party_eq_receiverOf_of_sendsIn_false P ep0 hsends_f
  by_cases heq : ep0 = (esL.g.st P).tcur + 1
  · have heqM : ep0 = (esM.g.st P).tcur + 1 := htcur_eq ▸ heq
    have hmaxL : max (esL.g.st P).tcur ep0 = ep0 := Nat.max_eq_right (by omega)
    have hmaxM : max (esM.g.st P).tcur ep0 = ep0 := Nat.max_eq_right (by omega)
    rcases Topt with _ | Tn
    · exact Or.inl ⟨some none, some none, by simp [vRecvStep1, heq],
        fun _ => by simp [vRecvStep1, heqM], Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hct : ep0 = t
      · subst hct
        by_cases hsnd_le : ep0 ≤ (esL.g.st (Party.senderOf ep0)).tcur
        · obtain ⟨hqep, Tc, σc, km, hcL, hcM⟩ := hs.hsess_sent hsnd_le
          by_cases hTc : Tc = Tn
          · subst hTc
            have hrs0 : rs0 = (d2FS).initReceiver k_fs :=
              hs.hvR_star.elim (fun h => h.2.2) (fun ⟨_, h2, _, _⟩ => by
                rw [← hP_recv] at h2
                omega)
            exact Or.inr (Or.inr ⟨rfl, hP_recv, hsnd_le, hqep,
              ((dhScheme Dh).receive (esL.g.st P).γ Tc).1, σc,
              by simp [vRecvStep1, ← heq, hmaxL, hooksLocalFixed, hcL, ← hrs0],
              fun _ => by simp [vRecvStep1, ← heqM, hmaxM, hooksFSMulti, hcM, hpP.2.2.2.2.1]⟩)
          · exact Or.inl ⟨some none, some none, by simp [vRecvStep1, ← heq, hooksLocalFixed, hcL, hTc],
              fun _ => by simp [vRecvStep1, ← heqM, hooksFSMulti, hcM, hTc], Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨_, _, hcL, hcM, _⟩ := hs.hsess_nil hsnd_le
          exact Or.inl ⟨some none, some none, by simp [vRecvStep1, ← heq, hooksLocalFixed, hcL],
            fun _ => by simp [vRecvStep1, ← heqM, hooksFSMulti, hcM], Or.inl ⟨rfl, rfl⟩⟩
      · rcases hs.hcache_ne ep0 hct with ⟨hcL, hcM⟩ | ⟨Tc, σc, k, hcL, hcM⟩
        · exact Or.inl ⟨some none, some none, by simp [vRecvStep1, ← heq, hooksLocalFixed, hcL],
            fun _ => by simp [vRecvStep1, ← heqM, hooksFSMulti, hcM], Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hTc : Tc = Tn
          · subst hTc
            exact Or.inr (Or.inl ⟨hct, ((dhScheme Dh).receive (esL.g.st P).γ Tc).1, σc,
              (d2FS).initReceiver k,
              by simp [vRecvStep1, ← heq, hmaxL, hooksLocalFixed, hcL],
              fun _ => by simp [vRecvStep1, ← heqM, hmaxM, hooksFSMulti, hcM, hpP.2.2.2.2.1]⟩)
          · exact Or.inl ⟨some none, some none, by simp [vRecvStep1, ← heq, hooksLocalFixed, hcL, hTc],
              fun _ => by simp [vRecvStep1, ← heqM, hooksFSMulti, hcM, hTc], Or.inl ⟨rfl, rfl⟩⟩
  · have heqM : ep0 ≠ (esM.g.st P).tcur + 1 := htcur_eq ▸ heq
    have hmaxL : max (esL.g.st P).tcur ep0 = (esL.g.st P).tcur := Nat.max_eq_left (by omega)
    have hmaxM : max (esM.g.st P).tcur ep0 = (esM.g.st P).tcur := Nat.max_eq_left (by omega)
    have hstay : ∀ {vL vM}, (esL.g.st P).vR ep0 = vL → (esM.g.st P).vR ep0 = vM →
        (vRecvStep1 d2HkL esL.g P (esL.g.st P) (⟨ep0, Topt⟩, ct0)).run esL.h =
          pure (some (some { esL.g.st P with
            tcur := max (esL.g.st P).tcur ep0, γ := (esL.g.st P).γ, root := (esL.g.st P).root,
            vR := Function.update (esL.g.st P).vR ep0 vL }), esL.h) ∧
        ∀ la, (vRecvStep1 (d2HkM la) esM.g P (esM.g.st P) (⟨ep0, Topt⟩, ct0)).run esM.h =
          pure (some (some { esM.g.st P with
            tcur := max (esM.g.st P).tcur ep0, γ := (esL.g.st P).γ, root := (esL.g.st P).root,
            vR := Function.update (esM.g.st P).vR ep0 vM }), esM.h) := fun hL hM => by
      subst hL hM
      exact ⟨by simp [vRecvStep1, heq, hmaxL],
        fun _ => by simp [vRecvStep1, heqM, hmaxM, ← hpP.2.2.2.2.1, ← hpP.2.2.2.2.2.1]⟩
    by_cases hct : ep0 = t
    · subst hct
      rcases hs.hvR_star with ⟨hvL, hvM, _⟩ | ⟨hsnd_le, _, hvL, hvM⟩
      on_goal 2 =>
        obtain ⟨h1, h2⟩ := hstay (hP_recv ▸ hvL) (hP_recv ▸ hvM)
        exact Or.inr (Or.inr ⟨rfl, hP_recv, hsnd_le, (hs.hsess_sent hsnd_le).1,
          (esL.g.st P).γ, (esL.g.st P).root, h1, h2⟩)
      exact Or.inl ⟨some (some (esL.g.st P)), some (some (esM.g.st P)), by simp [vRecvStep1, heq],
        fun _ => by simp [vRecvStep1, heqM],
        Or.inr ⟨esL.g.st P, esM.g.st P, rfl, rfl, hP_recv ▸ hvL, hP_recv ▸ hvM⟩⟩
    · rcases hs.hvR_ne P ep0 (fun h => hct (congrArg Prod.snd h)) with ⟨hvL, hvM⟩ | ⟨rs, hvL, hvM⟩
      · exact Or.inl ⟨some (some (esL.g.st P)), some (some (esM.g.st P)), by simp [vRecvStep1, heq],
          fun _ => by simp [vRecvStep1, heqM], Or.inr ⟨esL.g.st P, esM.g.st P, rfl, rfl, hvL, hvM⟩⟩
      · obtain ⟨h1, h2⟩ := hstay hvL hvM
        exact Or.inr (Or.inl ⟨hct, (esL.g.st P).γ, (esL.g.st P).root, rs, h1, h2⟩)

private theorem d2HkM_fsRecv_eval (la : Bool) (ctx : Ctx _ _ _ _ _ _ _) (P : Party) (t0 : ℕ)
    (h : Header Pt) (e : Ct32) (rec : Option (Record (MsgPt ℓ) (Header Pt × Ct32)))
    (hM : HSM Pt) (tbl : ℕ → SessHSt Pt ℓ) (p : LibsignalMsgPublicPart)
    (hpub : lPubOf protoSignalCodec e.2 = some p) {res : ReceiveResult (Plain ℓ)} {s' : SessHSt Pt ℓ}
    (hstep : (∃ mEntry, ((hM.book 0).getD {}).fsTrans.find? (fun x => x.2 == (h, e)) = some mEntry ∧
        (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
          (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
          ((h, p), e)).run (tbl 0) = pure (some res, s')) ∨
      (((hM.book 0).getD {}).fsTrans.find? (fun x => x.2 == (h, e)) = none ∧
        (!(healedBy ctx.tL 2 t0) && !((hM.book 0).getD {}).sCorr) = false ∧
        (d2Inj (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
          ((h, p), e)).run (tbl 0) = pure (some res, s'))) :
    let bk := (hM.book 0).getD {}
    let matched := bk.fsTrans.find? (fun x => x.2 == (h, e))
    (simulateQ (d2Imp la) (((d2HkM la).fsRecv ctx P t0 (.inr 0) h e rec).run hM)).run
      (fun _ => false, tbl) =
    pure (match res with
      | .rejected => ((some none, hM), (fun _ => false, Function.update tbl 0 s'))
      | .accepted i mo =>
        if la && matched.isNone && !bk.sCorr && decide (bk.fsCount < i) then
          ((none, { hM with lfWin := true }), (fun _ => false, Function.update tbl 0 s'))
        else
          let drop := (matched.map (·.1)).getD i
          let bk' : FSMultiBook Pt Ct32 := { bk with fsTrans := bk.fsTrans.filter (·.1 != drop) }
          let hM' : HSM Pt := { hM with book := Function.update hM.book 0 (some bk') }
          match mo, rec with
          | some m2, _ =>
            ((some (some (.inr 0, i, (p, m2))), hM'), (fun _ => false, Function.update tbl 0 s'))
          | none, some r =>
            ((some (some (.inr 0, i, r.msg)), hM'), (fun _ => false, Function.update tbl 0 s'))
          | none, none => ((none, hM'), (fun _ => false, Function.update tbl 0 s'))) := by
  dsimp only [hooksFSMulti]
  simp only [Nat.add_zero, dir2_find_beq_eq, StateT.run_bind, StateT.run_get, pure_bind]
  rcases hstep with ⟨mEntry, hmatch, hdel⟩ | ⟨hmatch, hneed, hinj⟩
  · simp only [hmatch, Option.isNone_some, Option.isSome_some, Bool.false_and, Bool.and_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    rw [liftFSMulti_deliver_some_eval C encT idOf la 0 h e p hpub hM tbl hdel]
    rcases res with _ | ⟨i, _ | m2⟩
    all_goals cases rec
    all_goals simp [withPub]
  · simp only [hmatch, Option.isNone_none, Option.isSome_none, Bool.true_and, hneed,
      Bool.false_eq_true, ↓reduceIte, Bool.not_true, StateT.run_bind, simulateQ_bind]
    rw [liftFSMulti_inject_some_eval C encT idOf la 0 h e p hpub hM tbl hinj]
    rcases res with _ | ⟨i, mo⟩
    · simp [withPub]
    · by_cases hlf : (la && !((hM.book 0).getD {}).sCorr &&
          decide (((hM.book 0).getD {}).fsCount < i)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hlf
        simp [hlf, withPub]
      · have hlf_f := Bool.eq_false_iff.mpr hlf
        have hlf_p : ¬ ((la = true ∧ ((hM.book 0).getD {}).sCorr = false) ∧
            ((hM.book 0).getD {}).fsCount < i) := by
          simpa [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] using hlf
        rcases mo with _ | m2
        all_goals cases rec
        all_goals simp [hlf_f, hlf_p, withPub]

private theorem dir2_deliverE {phase1 ss0 rs0 esL esM tblM tblL}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) (P : Party) (c : Header Pt × Ct32) :
    ∃ u esL' esM' tblM' tblL' rs0', D2S phase1 ss0 rs0' esL' esM' tblM' tblL' ∧
      simulateQ lImpl ((deliverE d2HkL maxForwardJumps (moAuth d2Mo).cfg (P, c)).run esL) =
        pure (u, esL') ∧
      (simulateQ (d2Imp false) ((deliverE (d2HkM false) maxForwardJumps (d2MoT).cfg (P, c)).run
          esM)).run (fun _ => false, tblM) = pure ((u, esM'), (fun _ => false, tblM')) ∧
      (phase1 = true → (simulateQ (d2Imp true) ((deliverE (d2HkM true) maxForwardJumps
          (d2MoT).cfg (P, c)).run esM)).run (fun _ => false, tblL) =
        pure ((u, esM'), (fun _ => false, tblL'))) := by
  have hin_eq := eraseSt_inTransit hs.herase.symm P.other c
  have hchall : esM.g.chall = esL.g.chall := congrArg GameState.chall hs.herase.symm
  have hdelWinL : ((moAuth d2Mo).cfg (M := MsgPt ℓ)).deliverWin = false := rfl
  have hdelWinM : ((d2MoT).cfg (M := MsgPt ℓ)).deliverWin = false := rfl
  unfold deliverE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL, hs.hwinM,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hin_eq]
  cases hin : esL.g.inTransit P.other c with
  | none => exact ⟨none, esL, esM, tblM, tblL, rs0, hs, by simp, by simp, fun _ => by simp⟩
  | some r =>
    obtain ⟨hr_mem, hr_snd, hr_ct⟩ := inTransit_mem_trans hin
    have hr_wf := hs.htrans_wf r hr_mem
    have hPother_s : P.other = Party.senderOf c.1.1 := by rw [← hr_snd, hr_wf.2, ← hr_wf.1, hr_ct]
    have hsends_f : P.sendsIn c.1.1 = false := by
      cases P
      all_goals simp_all [Party.other, Party.sendsIn, Party.senderOf]
    have hpP := hs.hp P
    have htcur_eq := hpP.2.2.2.1.trans hpP.2.2.1.symm
    by_cases hgt : (esL.g.st P).tcur + 1 < c.1.1
    · exact ⟨some .rejected, esL, esM, tblM, tblL, rs0, hs,
        by simp [vRecv, hpP.1, hsends_f, hgt, hdelWinL],
        by simp [vRecv, hpP.2.1, htcur_eq, hsends_f, hgt, hdelWinM],
        fun _ => by simp [vRecv, hpP.2.1, htcur_eq, hsends_f, hgt, hdelWinM]⟩
    · have ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1 := Nat.le_of_not_lt hgt
      have hcL : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = false :=
        by simp [hpP.1, hsends_f, hgt]
      have hcM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false :=
        by simp [hpP.2.1, htcur_eq, hsends_f, hgt]
      simp only [vRecv_eq_bind, hcL, hcM, Bool.false_eq_true, ↓reduceIte, liftH_run_eq,
        StateT.run_bind, pure_bind, simulateQ_bind, bind_assoc]
      have hr_pos : (⟨P.other, c.1.1, r.pos.idx⟩ : Pos) = r.pos := by
        rcases r with ⟨⟨_, _, _⟩, _, _⟩
        dsimp only at hr_snd hr_ct hr_wf
        rw [← hr_snd, ← hr_wf.1, hr_ct]
      rcases dir2_vRecv_step1 (Dh := Dh) (encPt := encPt) (l := l) hs P c hsends_f ht_le with
        ⟨s₁L?, s₁M?, hst1L, hst1M, hnone_cases⟩ | ⟨hct_ne, γ', σ', rs, hst1L, hst1M⟩ |
        ⟨hct_t, hPr, hsnd_le, _, γ', σ', hst1L, hst1M⟩
      · rcases hnone_cases with ⟨rfl, rfl⟩ | ⟨s₁L, s₁M, rfl, rfl, hvL, hvM⟩
        · refine ⟨some .rejected, esL, esM, tblM, tblL, rs0, hs, ?_, ?_, fun _ => ?_⟩
          · rw [hst1L]
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, hdelWinL,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          all_goals
            first
              | rw [hst1M false]
              | rw [hst1M true]
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, hdelWinM,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · refine ⟨some .rejected, esL, esM, tblM, tblL, rs0, hs, ?_, ?_, fun _ => ?_⟩
          · rw [hst1L]
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, hdelWinL,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, hvL]
          all_goals
            first
              | rw [hst1M false]
              | rw [hst1M true]
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, hdelWinM,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte, hvM]
      · cases hrcv : (d2FS).receive rs c.1 c.2 with
        | none =>
          refine ⟨some .rejected, esL, esM, tblM, tblL, rs0, hs, ?_, ?_, fun _ => ?_⟩
          · rw [hst1L]
            simp [hooksLocalFixed, hrcv, hdelWinL]
          all_goals
            first
              | rw [hst1M false]
              | rw [hst1M true]
            simp [hooksFSMulti, hrcv, hdelWinM]
        | some rim =>
          rcases rim with ⟨rs', i', m'⟩
          have hs' := dir2Sync_accept hs P c.1.1 r.pos.idx hsends_f ht_le γ' σ'
            (some (rs', none)) (some (.inl rs')) { esL.h with lastIdx := none } esM.h hs.hlfM
            rfl rfl hs.hinv (Or.inl ⟨hct_ne, rfl, ⟨rs', rfl, rfl⟩, rfl, rfl, rfl⟩)
          dsimp only at hs'
          rw [hr_pos] at hs'
          refine ⟨some (.accepted c.1.1 i' (if esL.g.chall.contains r.pos then none else some m')),
            _, _, tblM, tblL, rs0, hs', ?_, ?_, fun _ => ?_⟩
          · rw [hst1L]
            simp [hrcv, commitE, hooksLocalFixed, hdelWinL]
          all_goals
            first
              | rw [hst1M false]
              | rw [hst1M true]
            simp [hrcv, commitE, hooksFSMulti, hdelWinM, hchall]
      · have hmatch : ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) =
            some (r.pos.idx, r.ct.1, r.ct.2) := by
          have hin_s : esL.g.inTransit (Party.senderOf t) c = some r := by
            rwa [← hct_t, ← hPother_s]
          simpa [hin_s] using dir2_find_fsTrans_eq hs hct_t
        obtain ⟨p, hpub, hdel_cases⟩ := activeSessInv_deliver C hD signalRoundTripShort_proto ℓ
          (hrt_and_len_check ℓ hℓ).2 encT idOf hs.hinv c.1 c.2 hmatch
        cases hrcv : (d2FS).receive rs0 c.1 c.2 with
        | none =>
          rw [hrcv] at hdel_cases
          obtain ⟨sM', sL', hM_del, hL_del, hinv'⟩ := hdel_cases
          refine ⟨some .rejected, esL, esM, Function.update tblM 0 sM', Function.update tblL 0 sL',
            rs0, { hs with hinv := by simpa [Function.update_self] using hinv' }, ?_, ?_, fun hp1 => ?_⟩
          · rw [hst1L]
            simp [hct_t, hooksLocalFixed, hrcv, hdelWinL]
          on_goal 1 => have hd := hM_del
          on_goal 2 => have hd := hL_del hp1
          all_goals
            first
              | rw [hst1M false]
              | rw [hst1M true]
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, hct_t,
              Function.update_self, StateT.run_bind, simulateQ_bind,
              d2HkM_fsRecv_eval _ esM.g P t c.1 c.2 (some r) esM.h _ p hpub (Or.inl ⟨_, hmatch, hd⟩)]
            simp [hdelWinM]
        | some rim =>
          rcases rim with ⟨rs', idxOut, pmOut⟩
          rw [hrcv] at hdel_cases
          obtain ⟨_, sM', sL', hM_del, hL_del, hpm_fst, hinv'⟩ := hdel_cases
          have hpm_eq : (p, pmOut.2) = pmOut := Prod.ext hpm_fst.symm rfl
          let bk' : FSMultiBook Pt Ct32 :=
            { ((esM.h.book 0).getD {}) with
              fsTrans := ((esM.h.book 0).getD {}).fsTrans.filter (·.1 != r.pos.idx) }
          have hs' := dir2Sync_accept (tblM' := Function.update tblM 0 sM')
            (tblL' := Function.update tblL 0 sL') hs P t r.pos.idx (hct_t ▸ hsends_f)
            (hct_t ▸ ht_le) γ' σ' (some (rs', some 0)) (some (.inr 0))
            { esL.h with lastIdx := some 0 }
            { esM.h with book := Function.update esM.h.book 0 (some bk') }
            hs.hlfM rfl rfl (by simpa [bk', Function.update_self] using hinv')
            (Or.inr ⟨rfl, hPr, hct_t ▸ hPother_s, hsnd_le, rfl, rfl, rfl⟩)
          dsimp only at hs'
          rw [show (⟨P.other, t, r.pos.idx⟩ : Pos) = r.pos from hct_t ▸ hr_pos] at hs'
          refine ⟨some (.accepted t idxOut (if esL.g.chall.contains r.pos then none else some pmOut)),
            _, _, Function.update tblM 0 sM', Function.update tblL 0 sL', rs', hs', ?_, ?_, fun hp1 => ?_⟩
          · rw [hst1L]
            simp [hct_t, hrcv, commitE, hooksLocalFixed, hdelWinL]
          on_goal 1 => have hd := hM_del
          on_goal 2 => have hd := hL_del hp1
          all_goals
            first
              | rw [hst1M false]
              | rw [hst1M true]
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, hct_t,
              Function.update_self, StateT.run_bind, simulateQ_bind,
              d2HkM_fsRecv_eval _ esM.g P t c.1 c.2 (some r) esM.h _ p hpub (Or.inl ⟨_, hmatch, hd⟩)]
            simp [hmatch, hpm_eq, commitE, hooksFSMulti, hdelWinM, hchall, bk']

private theorem dir2_fsSend0_step {phase1 ss0 rs0 esL esM tblM tblL} (hℓ : ℓ < 10 ^ 6)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) {s₁L : Ctx _ _ _ _ _ _ _} {s₁M : Ctx _ _ _ _ _ _ _}
    (P : Party) (he : Dir2EpStep esL.g s₁L esM.g s₁M P)
    (hP_sends : P = Party.senderOf t) (hep_eq_t : s₁L.epoch P = t) (ht_le_qep : t ≤ qep)
    (γ' : DDHSt Pt) (T' : Option Pt) (σ' : BitVec 256)
    (m : MsgPt ℓ) (hm : atomicShortPubB m.1 = true) (hL₁ : HSL Pt) (hM₁ : HSM Pt)
    (hh_book1 : hM₁.book = esM.h.book ∧ hM₁.lfWin = false)
    (hh_cache_t : ∃ Tc σc km, hL₁.cache t = some (Tc, σc, k_fs, some 0) ∧
      hM₁.cache t = some (Tc, σc, km, some 0))
    (hh_cache_ne : ∀ ep', ep' ≠ t → (hL₁.cache ep' = none ∧ hM₁.cache ep' = none) ∨
      ∃ Tc σc k, hL₁.cache ep' = some (Tc, σc, k, none) ∧ hM₁.cache ep' = some (Tc, σc, k, none))
    (hcnt_eq : ((esM.h.book 0).getD {}).fsCount = s₁L.idx P)
    (cont : Option (Header Pt × Ct32) → CompDF Pt ℓ)
    (hnext : ∀ phase1' u esL' esM' tblM' tblL' ss0' rs0',
      D2S phase1' ss0' rs0' esL' esM' tblM' tblL' →
      LePhase phase1' (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))
        (d2Mul true (cont u) esM' (fun _ => false, tblL'))) :
    let mkM := fun (la : Bool) (hMc : HSM Pt) (tbl : ℕ → SessHSt Pt ℓ) =>
      (simulateQ (d2Imp la)
        ((((d2HkM la).fsSend s₁M P t (.inr 0) (t, T') m none).run hMc >>= fun p =>
          pure (p.1.map fun q =>
            ({ esM.g.st P with tcur := t, γ := γ', curCkaMsg := T', root := σ', vS := some q.1 },
              ((t, T'), q.2)), p.2)) >>= vSendStepTail s₁M P m esM)).run
        (fun _ => false, tbl) >>= fun r => d2Mul la (cont r.1.1) r.1.2 r.2
    LePhase phase1
      (d2Loc (cont (some ((t, T'), ((d2FS).send ss0 (t, T') m).2)))
        { esL with
          g := s₁L.record 2 P
            { esL.g.st P with
              tcur := t, γ := γ', curCkaMsg := T', root := σ',
              vS := some (((d2FS).send ss0 (t, T') m).1, some 0) }
            ⟨⟨P, t, s₁L.idx P + 1⟩, m, (t, T'), ((d2FS).send ss0 (t, T') m).2⟩ false,
          h := hL₁ })
      (mkM false hM₁ tblM) (mkM true hM₁ tblL) := by
  intro mkM
  let o := (d2FS).send ss0 (t, T') m
  let stL' : VPL Pt :=
    { esL.g.st P with tcur := t, γ := γ', curCkaMsg := T', root := σ', vS := some (o.1, some 0) }
  let recL : Record (MsgPt ℓ) (Header Pt × Ct32) := ⟨⟨P, t, s₁L.idx P + 1⟩, m, (t, T'), o.2⟩
  have hbk1 : (hM₁.book 0).getD {} = (esM.h.book 0).getD {} := by rw [hh_book1.1]
  have hdo : ∀ (ph : Bool) (hM_cur : HSM Pt) (tblM_c : ℕ → SessHSt Pt ℓ),
      (!(s₁M.safeCh 2 P) && !((hM_cur.book 0).getD {}).sCorr) = false →
      hM_cur.lfWin = false → hM_cur.cache = hM₁.cache →
      ((hM_cur.book 0).getD {}).fsTrans = ((esM.h.book 0).getD {}).fsTrans →
      ((hM_cur.book 0).getD {}).fsCount = s₁L.idx P →
      d2ASI ph k_fs ss0 rs0 ((hM_cur.book 0).getD {}) (tblM_c 0) (tblL 0) →
      (ph = false → ((hM_cur.book 0).getD {}).sCorr = true) →
      LePhase ph (d2Loc (cont (some ((t, T'), o.2)))
          { esL with g := s₁L.record 2 P stL' recL false, h := hL₁ })
        (mkM false hM_cur tblM_c) (mkM true hM_cur tblL) := fun ph hM_cur tblM_c hcs_f
          hlf_c hct_c hbk_tr_c hbk_cnt_c hinv_cur hsc_c => by
    obtain ⟨sM', sL', hM_tr, hL_tr, hinv'⟩ := activeSessInv_transmit C signalRoundTripShort_proto
      ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf hinv_cur (t, T') m (atomicShortPubB_imp_shortB hm)
    let bk' : FSMultiBook Pt Ct32 :=
      { (hM_cur.book 0).getD {} with
        fsCount := ((hM_cur.book 0).getD {}).fsCount + 1,
        fsTrans := (((hM_cur.book 0).getD {}).fsCount + 1, (t, T'), o.2) ::
          ((hM_cur.book 0).getD {}).fsTrans }
    let hM' : HSM Pt := { hM_cur with book := Function.update hM_cur.book 0 (some bk') }
    have hs' := dir2Sync_record (phase1' := ph) (ss0' := o.1)
      (tblM' := Function.update tblM_c 0 sM') (tblL' := Function.update tblL 0 sL')
      hs P he (hep_eq_t.symm ▸ hP_sends) γ' T' σ' (some (o.1, some 0)) (some (.inr 0)) m o.2 hL₁
      hM' hlf_c (fun ep' hne => hct_c ▸ hh_cache_ne ep' hne)
      (Or.inr ⟨hep_eq_t, ht_le_qep, rfl, rfl,
        by
          rcases hh_cache_t with ⟨Tc, σc, km, h1, h2⟩
          exact ⟨Tc, σc, km, h1, hct_c ▸ h2⟩,
        by simpa [hM', bk', Function.update_self] using hinv',
        fun hp => by simpa [hM', bk'] using hsc_c hp,
        by simp [hM', bk', hbk_cnt_c], by simp [hM', bk', hbk_cnt_c, hbk_tr_c]⟩)
    dsimp only at hs'
    rw [hep_eq_t] at hs'
    let stM' : MultiVP Pt :=
      { esM.g.st P with tcur := t, γ := γ', curCkaMsg := T', root := σ', vS := some (.inr 0) }
    have hrun : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ),
        (transmitHWith (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
          (none : Option (SpecialOps _ _ _ ProbComp)) ((⟨t, T'⟩, m.1), m.2)).run (tbl 0) =
          pure (some o.2, s') →
        mkM la hM_cur tbl =
          d2Mul la (cont (some ((t, T'), o.2)))
            { esM with
              g := s₁M.record 2 P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (t, T'), o.2⟩ false,
              h := hM' } (fun _ => false, Function.update tbl 0 s') := fun la tbl s' htr => by
      dsimp only [mkM, hooksFSMulti]
      simp only [Nat.add_zero, StateT.run_bind, StateT.run_get, pure_bind, hcs_f, Bool.false_eq_true,
        ↓reduceIte, Bool.not_true, simulateQ_bind, bind_assoc]
      rw [liftFSMulti_transmit_eval C encT idOf la 0 (t, T') m hM_cur tbl htr]
      simp [vSendStepTail, hM', bk', stM', o]
    dsimp only [stL', recL]
    rw [hrun false tblM_c sM' hM_tr]
    have hnext' := hnext ph (some ((t, T'), o.2)) _ _ _ _ o.1 rs0 hs'
    cases ph with
    | false => exact hnext'
    | true =>
      rw [hrun true tblL sL' (hL_tr rfl)]
      exact hnext'
  by_cases hcs : (!(s₁M.safeCh 2 P) && !((hM₁.book 0).getD {}).sCorr) = true
  · refine lePhase_of_leOne ?_
    obtain ⟨sM_c, hcorr_step, hinv_c⟩ := activeSessInv_corruptSender C ℓ encT idOf
      (activeSessInv_mono_phase C ℓ encT idOf (fun h => Bool.noConfusion h)
        (fun h => Bool.noConfusion h) hs.hinv)
    let bk_c : FSMultiBook Pt Ct32 := { (esM.h.book 0).getD {} with sCorr := true }
    let hM_c : HSM Pt := { hM₁ with book := Function.update hM₁.book 0 (some bk_c) }
    have h2 := hdo false hM_c (Function.update tblM 0 sM_c) (by simp [hM_c, bk_c]) hh_book1.2
      rfl (by simp [hM_c, bk_c]) (by simp [hM_c, bk_c, hcnt_eq])
      (by simpa [hM_c, bk_c, Function.update_self] using hinv_c) (fun _ => by simp [hM_c, bk_c])
    simp only [LePhase, Bool.false_eq_true, ↓reduceIte] at h2
    have hcorr_rw : (simulateQ (d2Imp false)
          (((d2HkM false).fsSend s₁M P t (.inr 0) (t, T') m none).run hM₁)).run (fun _ => false, tblM) =
        (simulateQ (d2Imp false)
          (((d2HkM false).fsSend s₁M P t (.inr 0) (t, T') m none).run hM_c)).run
          (fun _ => false, Function.update tblM 0 sM_c) := by
      dsimp only [hooksFSMulti]
      simp only [Nat.add_zero, StateT.run_bind, StateT.run_get, pure_bind, hcs, Bool.false_eq_true,
        ↓reduceIte, simulateQ_bind, liftFSMulti_corruptSender_eval C encT idOf 0 hM₁ tblM hcorr_step]
      simp [hM_c, bk_c, hbk1]
    simpa only [mkM, simulateQ_bind, StateT.run_bind, bind_assoc, hcorr_rw] using h2
  · exact hdo phase1 hM₁ tblM (Bool.eq_false_iff.mpr hcs) hh_book1.2 rfl
      (congrArg FSMultiBook.fsTrans hbk1) ((congrArg FSMultiBook.fsCount hbk1).trans hcnt_eq)
      (hbk1 ▸ hs.hinv) (fun hp => hbk1 ▸ hs.hscorr2 hp)

private theorem dir2_transmitE {phase1 ss0 rs0 esL esM tblM tblL}
    (hℓ : ℓ < 10 ^ 6) (ht2 : 2 ≤ t) (hl : l = t - 1)
    (P : Party) (m : MsgPt ℓ) (rc : Option (BitVec 256)) (hm : atomicShortPubB m.1 = true)
    (cont : Option (Header Pt × Ct32) → CompDF Pt ℓ) (hs : D2S phase1 ss0 rs0 esL esM tblM tblL)
    (hnext : ∀ phase1' u esL' esM' tblM' tblL' ss0' rs0',
      D2S phase1' ss0' rs0' esL' esM' tblM' tblL' →
      LePhase phase1' (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))
        (d2Mul true (cont u) esM' (fun _ => false, tblL'))) :
    LePhase phase1 (simulateQ lImpl ((transmitE d2HkL (2 + 0) qep
        (moAuth d2Mo).policy (P, m, rc)).run esL) >>= fun r => d2Loc (cont r.1) r.2)
      ((simulateQ (d2Imp false) ((transmitE (d2HkM false) 2 qep
          (d2MoT).policy (P, m, rc)).run esM)).run (fun _ => false, tblM) >>=
        fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
      ((simulateQ (d2Imp true) ((transmitE (d2HkM true) 2 qep
          (d2MoT).policy (P, m, rc)).run esM)).run (fun _ => false, tblL) >>=
        fun r => d2Mul true (cont r.1.1) r.1.2 r.2) := by
  have hpol : (moAuth d2Mo).policy = (d2MoT).policy := rfl
  rcases dir2_epMgmt_sync hs.herase qep P rc.isSome with
    ⟨hL_ep, hM_ep⟩ | ⟨s₁L, s₁M, hL_ep, hM_ep, he, hcases_ep⟩
  · unfold transmitE
    simp only [Nat.add_zero, hpol, StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM,
      hs.hwinL, hs.hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hL_ep, hM_ep,
      StateT.run_pure, simulateQ_pure]
    exact hnext phase1 none esL esM tblM tblL ss0 rs0 hs
  · have hld_eq := eraseSt_leakDoom hs.herase.symm he.herase.symm (d2MoT).policy
    by_cases hld : (d2MoT).policy.leakDoom esL.g s₁L = true
    · unfold transmitE
      simp only [Nat.add_zero, hpol, StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM,
        hs.hwinL, hs.hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hL_ep, hM_ep, hld,
        abortE, StateT.run_modify, StateT.run_pure, simulateQ_pure]
      exact lePhase_of_lhs_zero (evalDist_runLocAtFixedDFShiftedDir2Paper_eq_zero_of_dead
        (dhScheme Dh) d2PRNG d2FS 0 qep l d2Mo 0 k_fs (cont none) _ (LHSDead.of_abort 0 _ 0 rfl))
    · have hld_f := Bool.eq_false_iff.mpr hld
      rw [show (2 + 0 : ℕ) = 2 from rfl,
          transmitE_to_vSend _ qep _ P m rc esL s₁L hs.habL hs.hwinL hL_ep (hpol ▸ hld_f),
          transmitE_to_vSend _ qep _ P m rc esM s₁M hs.habM hs.hwinM hM_ep (hld_eq ▸ hld_f),
          transmitE_to_vSend _ qep _ P m rc esM s₁M hs.habM hs.hwinM hM_ep (hld_eq ▸ hld_f),
          congrFun he.hstL P, congrFun he.hstM P]
      have hpP := hs.hp P
      rcases hcases_ep with ⟨hsends_f, hep_eq, hidx_eq⟩ | ⟨hsends_t, hep_eq, hidx_eq, hqep_le⟩
      · have hP_sends : P = Party.senderOf (s₁L.epoch P) :=
          hep_eq.symm ▸ (sendsIn_of_not_sendsIn_succ P (esL.g.epoch P) hsends_f).2
        have htcur_s1L : (esL.g.st P).tcur = s₁L.epoch P := hpP.2.2.1.trans hep_eq.symm
        have htcur_s1M : (esM.g.st P).tcur = s₁L.epoch P := hpP.2.2.2.1.trans hep_eq.symm
        rcases hs.hvS_rel P with ⟨hvL, hvM, hnot_t⟩ | ⟨ss, hvL, hvM, hnot_t⟩ |
            ⟨ht_le, hPs, hcur_or, hvL, hvM⟩
        on_goal 3 =>
          have htcur_t : (esL.g.st P).tcur = t := hcur_or.resolve_right (by
            rw [htcur_s1L, hep_eq, (sendsIn_of_not_sendsIn_succ P (esL.g.epoch P) hsends_f).1]
            decide)
          have hep_t : s₁L.epoch P = t := htcur_s1L.symm.trans htcur_t
          obtain ⟨ht_qep, hcache_t⟩ := hs.hsess_sent ht_le
          have hcnt_eq : ((esM.h.book 0).getD {}).fsCount = s₁L.idx P := by
            rw [hs.hbk_count (hPs ▸ htcur_t), ← hPs, hidx_eq]
          rw [(vSend_run_eq d2HkL s₁L P (esL.g.st P) m rc esL.h).1
                (hpP.1.symm ▸ hpP.2.2.1.symm ▸ hsends_f) hvL,
              (vSend_run_eq (d2HkM false) s₁M P (esM.g.st P) m rc esM.h).1
                (hpP.2.1.symm ▸ hpP.2.2.2.1.symm ▸ hsends_f) hvM,
              (vSend_run_eq (d2HkM true) s₁M P (esM.g.st P) m rc esM.h).1
                (hpP.2.1.symm ▸ hpP.2.2.2.1.symm ▸ hsends_f) hvM]
          have hstep := dir2_fsSend0_step (Dh := Dh) (encPt := encPt) (l := l) hℓ hs P he hPs hep_t
            ht_qep (esL.g.st P).γ (esL.g.st P).curCkaMsg (esL.g.st P).root m hm esL.h esM.h
            ⟨rfl, hs.hlfM⟩ hcache_t hs.hcache_ne hcnt_eq cont hnext
          simpa only [htcur_t, htcur_s1M.trans hep_t, hpP.2.2.2.2.1, hpP.2.2.2.2.2.1,
            hpP.2.2.2.2.2.2, hooksLocalFixed, StateT.run_pure, Option.map_some, vSendStepTail,
            StateT.run_bind, pure_bind, StateT.run_modify, simulateQ_pure, hep_t] using hstep
        on_goal 1 =>
          let ct0 : Ct32 := default
          have hs' := dir2Sync_record hs P he hP_sends (esL.g.st P).γ (esL.g.st P).curCkaMsg
            (esL.g.st P).root none none m ct0 esL.h esM.h hs.hlfM hs.hcache_ne
            (Or.inl ⟨fun h => hnot_t ⟨h ▸ hP_sends, htcur_s1L.trans h⟩, rfl, rfl, rfl, rfl,
              Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩)
          have hL_eq : { esL.g.st P with tcur := s₁L.epoch P, vS := none } = esL.g.st P := by
            cases h : esL.g.st P
            simp only [h] at htcur_s1L hvL ⊢
            rw [htcur_s1L, hvL]
          have hM_eq :
              { esM.g.st P with
                tcur := s₁L.epoch P, γ := (esL.g.st P).γ, curCkaMsg := (esL.g.st P).curCkaMsg,
                root := (esL.g.st P).root, vS := none } = esM.g.st P := by
            cases h : esM.g.st P
            simp only [h] at htcur_s1M hvM hpP ⊢
            rw [htcur_s1M, hpP.2.2.2.2.1, hpP.2.2.2.2.2.1, hpP.2.2.2.2.2.2, hvM]
          dsimp only at hs'
          rw [hL_eq, hM_eq] at hs'
        on_goal 2 =>
          let o := (d2FS).send ss (s₁L.epoch P, (esL.g.st P).curCkaMsg) m
          let ct0 : Ct32 := o.2
          have hs' := dir2Sync_record hs P he hP_sends (esL.g.st P).γ (esL.g.st P).curCkaMsg
            (esL.g.st P).root (some (o.1, none)) (some (.inl o.1)) m ct0 esL.h esM.h hs.hlfM
            hs.hcache_ne
            (Or.inl ⟨fun h => hnot_t ⟨h ▸ hP_sends, htcur_s1L.trans h⟩, rfl, rfl, rfl, rfl,
              Or.inr ⟨o.1, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩)
          dsimp only at hs'
        all_goals
          simp only [vSend, hpP.1, hpP.2.1, hpP.2.2.1, hpP.2.2.2.1, hsends_f,
            Bool.false_eq_true, ↓reduceIte, hvL, hvM, hpP.2.2.2.2.1, hpP.2.2.2.2.2.1,
            hpP.2.2.2.2.2.2, hooksLocalFixed, hooksFSMulti, vSendStepTail, StateT.run_bind,
            StateT.run_pure, pure_bind, StateT.run_modify, simulateQ_pure]
          simpa only [← hep_eq, hpP.1, hpP.2.1] using
            hnext phase1 (some ((s₁L.epoch P, (esL.g.st P).curCkaMsg), ct0)) _ _ tblM tblL
              ss0 rs0 hs'
      · have hP_sends : P = Party.senderOf (s₁L.epoch P) :=
          hep_eq.symm ▸ (sendsIn_iff_senderOf P _).mp hsends_t
        rw [(vSend_run_eq d2HkL s₁L P (esL.g.st P) m rc esL.h).2
              (hpP.1.symm ▸ hpP.2.2.1.symm ▸ hsends_t),
            (vSend_run_eq (d2HkM false) s₁M P (esM.g.st P) m rc esM.h).2
              (hpP.2.1.symm ▸ hpP.2.2.2.1.symm ▸ hsends_t),
            (vSend_run_eq (d2HkM true) s₁M P (esM.g.st P) m rc esM.h).2
              (hpP.2.1.symm ▸ hpP.2.2.2.1.symm ▸ hsends_t)]
        rcases rc with _ | c0
        on_goal 1 =>
          simp only [hooksLocalFixed, hooksFSMulti, StateT.run_bind, bind_assoc,
            simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, sim_lift_sampleT_dir2, pure_bind]
          refine lePhase_bind ($ᵗ (BitVec 256)) fun c0 _ => ?_
        on_goal 2 =>
          simp only [hooksLocalFixed, hooksFSMulti, StateT.run_bind, bind_assoc,
            simulateQ_bind, pure_bind]
        all_goals
          let ep1 := esL.g.epoch P + 1
          let ck := (dhScheme Dh).send (esL.g.st P).γ c0
          have htH : (d2Mo).tH = t := by
            simp [Mode.tH, healEpoch]
            omega
          by_cases hep_t : ep1 = t
          · have hep_s1_t : s₁L.epoch P = t := hep_eq.trans hep_t
            have hP_sends_t : P = Party.senderOf t := hep_s1_t ▸ hP_sends
            obtain ⟨hsessL, hsessM, _, _, hbk0, _, hss0, _⟩ := hs.hsess_nil (by
              rw [← hP_sends_t, hpP.2.2.1]
              omega)
            have htLis : (d2Mo).tL.isSome = true := rfl
            simp only [hpP.2.2.1, hpP.2.2.2.1, hpP.2.2.2.2.1, hpP.2.2.2.2.2.1,
              rootLFixed, rootFSMulti,
              show esL.g.epoch P + 1 = t from hep_t, lt_irrefl, htLis, htH, decide_true,
              ↓reduceIte, StateT.run_bind, bind_assoc, simulateQ_bind,
              simulateQ_lImpl_run_lift_sampleT, sim_lift_sampleT_dir2, pure_bind, regSessOf,
              regSess, regSessOptMulti, regSessMulti, StateT.run_map, StateT.run_get, StateT.run_set,
              StateT.run_modify, StateT.run_pure, hsessL, hsessM, List.not_mem_nil,
              not_false_eq_true, List.nil_append, List.length_nil, BEq.rfl, Bool.and_self,
              map_pure, simulateQ_pure, ← hss0]
            refine lePhase_bind ($ᵗ Pt) fun Ir _ => lePhase_bind ($ᵗ (BitVec 256)) fun kr _ => ?_
            let σ' := ((d2PRNG).up (esL.g.st P).root Ir).1
            let hL₁ : HSL Pt :=
              { esL.h with
                sessions := [Ir],
                cache := Function.update esL.h.cache t (some (ck.2.1, σ', k_fs, some 0)) }
            let hM₁ : HSM Pt :=
              { esM.h with
                sessions := [Ir],
                cache := Function.update esM.h.cache t (some (ck.2.1, σ', kr, some 0)) }
            have hstep := dir2_fsSend0_step (Dh := Dh) (encPt := encPt) (l := l) hℓ hs P he
              hP_sends_t hep_s1_t (hep_t ▸ hqep_le) ck.1 (some ck.2.1) σ' m hm hL₁ hM₁
              ⟨rfl, hs.hlfM⟩ ⟨ck.2.1, σ', kr, by simp [hL₁], by simp [hM₁]⟩
              (fun ep' hne => by
                simp only [hL₁, hM₁, Function.update_of_ne hne]
                exact hs.hcache_ne ep' hne)
              (by simp [hbk0, hidx_eq]) cont hnext
            simpa only [hooksLocalFixed, hooksFSMulti, Option.map_some, vSendStepTail, StateT.run_bind,
              StateT.run_get, StateT.run_pure, pure_bind, StateT.run_modify, simulateQ_pure,
              simulateQ_bind, bind_assoc, ↓reduceIte, hep_s1_t, ck, σ', hL₁, hM₁] using hstep
          · let p := (d2PRNG).up (esL.g.st P).root ck.2.2
            have hrootL : (rootLFixed d2PRNG d2Mo 0 k_fs ep1 ck.2.2 (esL.g.st P).root).run esL.h =
                pure ((p.1, p.2, none), esL.h) := by
              unfold rootLFixed
              by_cases hlt : t < ep1
              all_goals simp [htH, hlt, hep_t, p]
            have hrootM : ∀ {SS RS M'},
                (rootFSMulti (SS := SS) (RS := RS) (T := Pt) (M := M') (E := Ct32) d2PRNG
                  d2Mo ep1 ck.2.2 (esL.g.st P).root).run esM.h =
                pure ((p.1, p.2, none), esM.h) := fun {_ _ _} => by
              unfold rootFSMulti
              by_cases hlt : t < ep1
              all_goals simp [htH, hlt, hep_t, p]
            let hL' : HSL Pt :=
              { esL.h with cache := Function.update esL.h.cache ep1 (some (ck.2.1, p.1, p.2, none)) }
            let hM' : HSM Pt :=
              { esM.h with cache := Function.update esM.h.cache ep1 (some (ck.2.1, p.1, p.2, none)) }
            let o := (d2FS).send ((d2FS).initSender p.2) (ep1, some ck.2.1) m
            have hs' := dir2Sync_record hs P he hP_sends ck.1 (some ck.2.1) p.1 (some (o.1, none))
              (some (.inl o.1)) m o.2 hL' hM' hs.hlfM
              (fun ep' hne => by
                dsimp [hL', hM']
                by_cases h' : ep' = ep1
                · subst h'
                  exact Or.inr ⟨ck.2.1, p.1, p.2, by simp, by simp⟩
                · simpa [Function.update_of_ne h'] using hs.hcache_ne ep' hne)
              (Or.inl ⟨hep_eq ▸ hep_t, rfl, rfl, rfl, rfl, Or.inr ⟨o.1, rfl, rfl⟩, rfl, rfl, rfl,
                by simp [hL', Function.update_of_ne (Ne.symm hep_t)],
                by simp [hM', Function.update_of_ne (Ne.symm hep_t)]⟩)
            have hepM_eq : s₁M.epoch P = esL.g.epoch P + 1 :=
              (congrFun (congrArg GameState.epoch he.herase.symm) P).trans hep_eq
            dsimp only [ep1, ck] at hrootL hrootM
            dsimp only [ep1] at hs'
            rw [hep_eq, hepM_eq] at hs'
            simpa only [hpP.2.2.1, hpP.2.2.2.1, hpP.2.2.2.2.1, hpP.2.2.2.2.2.1, bind_assoc,
              StateT.run_bind, pure_bind, hrootL, hrootM, regSessOf, regSessOptMulti,
              StateT.run_modify, StateT.run_pure, hooksLocalFixed, hooksFSMulti, Option.map_some,
              vSendStepTail, simulateQ_bind, simulateQ_pure, hep_eq, hepM_eq] using
              hnext phase1 (some ((ep1, some ck.2.1), o.2)) _ _ tblM tblL ss0 rs0 hs'

private theorem dir2_forged_step_t {ph ss0 rs0 esL esM tblM_c tblL}
    (P : Party) (c : Header Pt × Ct32) (γ' : DDHSt Pt) (σ' : BitVec 256)
    (hct_t : c.1.1 = t) (hsends_f : P.sendsIn c.1.1 = false)
    (ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1) (hPr : P = Party.receiverOf t)
    (hsnd_le : t ≤ (esL.g.st (Party.senderOf t)).tcur) (hqep_f : ¬ (qep + 1 < t))
    (hs_c : D2S ph ss0 rs0 esL esM tblM_c tblL)
    (hm_c : ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none)
    (hneed_f : (!(healedBy esM.g.tL 2 t) && !((esM.h.book 0).getD {}).sCorr) = false)
    (cont : Option (RecvResult (MsgPt ℓ)) → CompDF Pt ℓ)
    (hnext : ∀ phase1' u esL' esM' tblM' tblL' ss0' rs0',
      D2S phase1' ss0' rs0' esL' esM' tblM' tblL' →
      LePhase phase1' (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))
        (d2Mul true (cont u) esM' (fun _ => false, tblL'))) :
    let s₁L : VPL Pt :=
      { esL.g.st P with
        tcur := max (esL.g.st P).tcur t, γ := γ', root := σ',
        vR := Function.update (esL.g.st P).vR t (some (rs0, some 0)) }
    let s₁M : MultiVP Pt :=
      { esM.g.st P with
        tcur := max (esM.g.st P).tcur t, γ := γ', root := σ',
        vR := Function.update (esM.g.st P).vR t (some (.inr 0)) }
    LePhase ph
      (simulateQ lImpl (injectTailB1 qep d2MoT d2HkL P c s₁L esL) >>= fun r => d2Loc (cont r.1) r.2)
      ((simulateQ (d2Imp false) (injectTailB1 qep d2MoT (d2HkM false) P c s₁M esM)).run
          (fun _ => false, tblM_c) >>= fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
      ((simulateQ (d2Imp true) (injectTailB1 qep d2MoT (d2HkM true) P c s₁M esM)).run
          (fun _ => false, tblL) >>= fun r => d2Mul true (cont r.1.1) r.1.2 r.2) := by
  intro s₁L s₁M
  have hPo : P.other = Party.senderOf t := by
    cases P
    all_goals grind [Party.other, Party.sendsIn, Party.senderOf]
  have hinjFull : ((d2MoT).cfg (M := MsgPt ℓ)).injectFull t = true := by simp [Mode.cfg, Config.auth]
  have herase_win : eraseSt { esL.g with win := true } = eraseSt { esM.g with win := true } := by
    change { eraseSt esL.g with win := true } = { eraseSt esM.g with win := true }
    rw [hs_c.herase]
  cases hpub : lPubOf protoSignalCodec c.2.2 with
  | none =>
    have hrcv : (d2FS).receive rs0 c.1 c.2 = none := by rw [lFS_receive_eq, hpub]
    have hM_n : ∀ la tbl, (simulateQ (d2Imp la)
        (((d2HkM la).fsRecv esM.g P t (.inr 0) c.1 c.2 none).run esM.h)).run
        (fun _ => false, tbl) = pure ((some none, esM.h), (fun _ => false, tbl)) := fun la tbl => by
      dsimp only [hooksFSMulti]
      simp only [Nat.add_zero, dir2_find_beq_eq, StateT.run_bind, StateT.run_get, pure_bind,
        hm_c, Option.isNone_none, Option.isSome_none, Bool.true_and, hneed_f,
        Bool.false_eq_true, ↓reduceIte, Bool.not_true, simulateQ_bind]
      rw [liftFSMulti_inject_none_eval C encT idOf la 0 c.1 c.2 hpub esM.h tbl]
      simp
    simp only [injectTailB1, vRecvTail, liftH_run_eq, hct_t, s₁L, s₁M, Function.update_self,
      StateT.run_bind, simulateQ_bind, bind_assoc, hooksLocalFixed, hrcv, hM_n,
      StateT.run_pure, simulateQ_pure, pure_bind]
    exact hnext ph (some .rejected) esL esM tblM_c tblL ss0 rs0 hs_c
  | some p =>
    let inj := fun la =>
      d2Inj (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((c.1, p), c.2)
    have hEval := fun la tbl {res s'} (h : (inj la).run (tbl 0) = pure (some res, s')) =>
      d2HkM_fsRecv_eval (Dh := Dh) (encPt := encPt) (l := l) (t := t) la esM.g P t c.1 c.2
        none esM.h tbl p hpub (Or.inr ⟨hm_c, hneed_f, h⟩)
    have hAfter :
        (match (d2FS).receive rs0 c.1 c.2 with
          | none => ∃ sM' sL',
              (inj false).run (tblM_c 0) = pure (some .rejected, sM') ∧
              (ph = true → (inj true).run (tblL 0) = pure (some .rejected, sL')) ∧
              d2ASI ph k_fs ss0 rs0 ((esM.h.book 0).getD {}) sM' sL'
          | some (rs', idxOut, pmOut) => ∃ sM' sL',
              (inj false).run (tblM_c 0) = pure (some (.accepted idxOut (some pmOut.2)), sM') ∧
              (ph = true → (inj true).run (tblL 0) = pure (some (.accepted idxOut (some pmOut.2)), sL')) ∧
              (ph = true → ((esM.h.book 0).getD {}).sCorr = false →
                idxOut ≤ ((esM.h.book 0).getD {}).fsCount) ∧
              pmOut.1 = p ∧
              d2ASI ph k_fs ss0 rs'
                { (esM.h.book 0).getD {} with
                  fsTrans := ((esM.h.book 0).getD {}).fsTrans.filter (·.1 != idxOut) } sM' sL') →
        LePhase ph
          (simulateQ lImpl (injectTailB1 qep d2MoT d2HkL P c s₁L esL) >>= fun r => d2Loc (cont r.1) r.2)
          ((simulateQ (d2Imp false) (injectTailB1 qep d2MoT (d2HkM false) P c s₁M esM)).run
              (fun _ => false, tblM_c) >>= fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
          ((simulateQ (d2Imp true) (injectTailB1 qep d2MoT (d2HkM true) P c s₁M esM)).run
              (fun _ => false, tblL) >>= fun r => d2Mul true (cont r.1.1) r.1.2 r.2) := by
      intro hinj
      rcases hrcv : (d2FS).receive rs0 c.1 c.2 with _ | ⟨rs', idxOut, pmOut⟩
      · obtain ⟨sM', sL', hM_inj, hL_inj, hinv'⟩ := by simpa only [hrcv] using hinj
        have hM_step : ∀ la tbl s', (inj la).run (tbl 0) = pure (some .rejected, s') →
            (simulateQ (d2Imp la) (injectTailB1 qep d2MoT (d2HkM la) P c s₁M esM)).run
              (fun _ => false, tbl) =
            pure ((some .rejected, esM), (fun _ => false, Function.update tbl 0 s')) := fun la tbl s' h => by
          simp only [injectTailB1, vRecvTail, liftH_run_eq, hct_t, s₁M, Function.update_self,
            StateT.run_bind, simulateQ_bind, bind_assoc]
          rw [hEval la tbl h]
          simp only [pure_bind, StateT.run_pure, simulateQ_pure]
        exact lePhase_step (aL := (some .rejected, esL)) (by
            simp only [injectTailB1, vRecvTail, liftH_run_eq, hct_t, s₁L, Function.update_self,
              hooksLocalFixed, hrcv, StateT.run_bind, StateT.run_pure, pure_bind, simulateQ_pure])
          (hM_step false tblM_c sM' hM_inj) (fun hp => hM_step true tblL sL' (hL_inj hp))
          (hnext ph (some .rejected) esL esM (Function.update tblM_c 0 sM')
            (Function.update tblL 0 sL') ss0 rs0
            { hs_c with hinv := by simpa only [Function.update_self] using hinv' })
      · obtain ⟨sM', sL', hM_inj, hL_inj, hle_cnt, hpm_fst, hinv'⟩ := by simpa only [hrcv] using hinj
        have hpm_eq : (p, pmOut.2) = pmOut := Prod.ext hpm_fst.symm rfl
        have htriv_eq := eraseSt_trivB1_l11 hs_c.herase.symm t ⟨P.other, t, idxOut⟩
        cases htriv : trivB1 t esL.g ⟨P.other, t, idxOut⟩ with
        | false =>
          refine lePhase_of_leOne ?_
          simp only [injectTailB1, vRecvTail, liftH_run_eq, hct_t, s₁L, s₁M,
            Function.update_self, StateT.run_bind, simulateQ_bind, bind_assoc]
          rw [hEval false tblM_c hM_inj]
          simp only [hooksLocalFixed, hrcv, hm_c, Option.isNone_none, Option.map_none,
            Option.getD_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpm_eq,
            StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
            hqep_f, htriv_eq, htriv, hinjFull]
          dsimp only [LeOne]
          have hauth_eq : ∀ (hL' : HSL Pt) (hM' : HSM Pt),
              authOut 2 (moAuth d2Mo).policy { esL with g := { esL.g with win := true }, h := hL' } =
              authOut 2 (d2MoT).policy { esM with g := { esM.g with win := true }, h := hM' } :=
            fun _ _ => by simp only [authOut, moAuth, hs_c.habL, hs_c.habM, eraseSt_authOK herase_win]
          rw [(dir2_frozen_evalDist (k_fs := k_fs) (cont (some .rejected))).2 _ (by simp),
            (dir2_frozen_evalDist (k_fs := k_fs) (cont (some .rejected))).1 false _ _ (by simp),
            hauth_eq]
          cases authOut 2 (d2MoT).policy { esM with g := { esM.g with win := true }, h := _ }
          all_goals simp
        | true =>
          let bk' : FSMultiBook Pt Ct32 :=
            { (esM.h.book 0).getD {} with
              fsTrans := ((esM.h.book 0).getD {}).fsTrans.filter (·.1 != idxOut) }
          have hs' := dir2Sync_accept (tblM' := Function.update tblM_c 0 sM')
            (tblL' := Function.update tblL 0 sL') hs_c P t idxOut (hct_t ▸ hsends_f)
            (hct_t ▸ ht_le) γ' σ' (some (rs', some 0)) (some (.inr 0))
            { esL.h with lastIdx := some 0 }
            { esM.h with book := Function.update esM.h.book 0 (some bk') }
            hs_c.hlfM rfl rfl (by simpa only [bk', Function.update_self, Option.getD_some] using hinv')
            (Or.inr ⟨rfl, hPr, hPo, hsnd_le, rfl, rfl, rfl⟩)
          dsimp only at hs'
          have hM_step : ∀ la tbl s',
              (inj la).run (tbl 0) = pure (some (.accepted idxOut (some pmOut.2)), s') →
              (la = true → ph = true) →
              (simulateQ (d2Imp la) (injectTailB1 qep d2MoT (d2HkM la) P c s₁M esM)).run
                (fun _ => false, tbl) =
              pure ((some (.accepted t idxOut (some pmOut)),
                  { esM with
                    g := esM.g.accept P s₁M ⟨P.other, t, idxOut⟩,
                    h := { esM.h with book := Function.update esM.h.book 0 (some bk') } }),
                (fun _ => false, Function.update tbl 0 s')) := fun la tbl s' hinj_la hla => by
            have hlf_f : (la && !((esM.h.book 0).getD {}).sCorr &&
                decide (((esM.h.book 0).getD {}).fsCount < idxOut)) = false := by
              cases la
              · rfl
              · cases hsc : ((esM.h.book 0).getD {}).sCorr
                · simp [Nat.not_lt.mpr (hle_cnt (hla rfl) hsc)]
                · simp
            simp only [injectTailB1, vRecvTail, liftH_run_eq, hct_t, s₁M, Function.update_self,
              StateT.run_bind, simulateQ_bind, bind_assoc]
            rw [hEval la tbl hinj_la]
            simp only [hm_c, hlf_f, Option.isNone_none, Option.map_none, Option.getD_none,
              Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpm_eq, bk',
              hqep_f, htriv_eq, htriv, commitE, hooksFSMulti, liftH_run_eq, accept_update_self,
              Function.update_idem, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              simulateQ_pure]
          exact lePhase_step (aL := (some (.accepted t idxOut (some pmOut)),
                { esL with
                  g := esL.g.accept P
                    { s₁L with vR := Function.update (esL.g.st P).vR t (some (rs', some 0)) }
                    ⟨P.other, t, idxOut⟩,
                  h := { esL.h with lastIdx := some 0 } })) (by
              simp only [injectTailB1, vRecvTail, liftH_run_eq, hct_t, s₁L, Function.update_self,
                hooksLocalFixed, hrcv, hqep_f, htriv, ↓reduceIte, commitE,
                accept_update_self, Function.update_idem, StateT.run_bind, StateT.run_modify,
                StateT.run_pure, pure_bind, simulateQ_pure, bind_assoc])
            (hM_step false tblM_c sM' hM_inj (fun h => Bool.noConfusion h))
            (fun hp => hM_step true tblL sL' (hL_inj hp) (fun _ => hp))
            (hnext ph (some (.accepted t idxOut (some pmOut))) _ _
              (Function.update tblM_c 0 sM') (Function.update tblL 0 sL') ss0 rs' hs')
    cases ph with
    | false =>
      have hinj := activeSessInv_inject_phase2 C ℓ encT idOf hs_c.hinv
        (hs_c.hscorr2 rfl) c.1 c.2 hm_c p hpub
      refine hAfter ?_
      rcases hrcv : (d2FS).receive rs0 c.1 c.2 with _ | ⟨_, _, _⟩
      · obtain ⟨sM', hM, hinv'⟩ := by simpa only [hrcv] using hinj
        exact ⟨sM', tblL 0, hM, fun h => Bool.noConfusion h, hinv'⟩
      · obtain ⟨sM', hM, hfst, hinv'⟩ := by simpa only [hrcv] using hinj
        exact ⟨sM', tblL 0, hM, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, hfst, hinv'⟩
    | true =>
      rcases activeSessInv_inject_phase1 C ℓ encT idOf hs_c.hinv c.1 c.2 hm_c p hpub with
        ⟨_, _, hsc, hlt, hL⟩ | hinj
      · dsimp only [LePhase]
        simp only [injectTailB1, vRecvTail, liftH_run_eq, hct_t, s₁M, Function.update_self,
          StateT.run_bind, simulateQ_bind, bind_assoc]
        rw [hEval true tblL hL]
        simp only [hm_c, Option.isNone_none, hsc, Bool.not_false, Bool.and_true,
          decide_eq_true hlt, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_modify,
          StateT.run_pure, abortE, simulateQ_pure]
        exact leAdd_of_la_one (by
          rw [(dir2_frozen_evalDist (k_fs := k_fs) (cont none)).1 true _ _ (by simp)]
          simp)
      · refine hAfter ?_
        rcases hrcv : (d2FS).receive rs0 c.1 c.2 with _ | ⟨_, _, _⟩
        · obtain ⟨sM', sL', hM, hL, hinv'⟩ := by simpa only [hrcv] using hinj
          exact ⟨sM', sL', hM, fun _ => hL, hinv'⟩
        · obtain ⟨sM', sL', hM, hL, hle, hfst, hinv'⟩ := by simpa only [hrcv] using hinj
          exact ⟨sM', sL', hM, fun _ => hL, fun _ => hle, hfst, hinv'⟩

private theorem dir2_forged_step {phase1 ss0 rs0 esL esM tblM tblL}
    (P : Party) (c : Header Pt × Ct32) (cont : Option (RecvResult (MsgPt ℓ)) → CompDF Pt ℓ)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) (hin : esL.g.inTransit P.other c = none)
    (hnext : ∀ phase1' u esL' esM' tblM' tblL' ss0' rs0',
      D2S phase1' ss0' rs0' esL' esM' tblM' tblL' →
      LePhase phase1' (d2Loc (cont u) esL') (d2Mul false (cont u) esM' (fun _ => false, tblM'))
        (d2Mul true (cont u) esM' (fun _ => false, tblL'))) :
    LePhase phase1
      (simulateQ lImpl (forgedStep qep d2MoT d2HkL P c esL) >>= fun r => d2Loc (cont r.1) r.2)
      ((simulateQ (d2Imp false) (forgedStep qep d2MoT (d2HkM false) P c esM)).run (fun _ => false, tblM) >>=
        fun r => d2Mul false (cont r.1.1) r.1.2 r.2)
      ((simulateQ (d2Imp true) (forgedStep qep d2MoT (d2HkM true) P c esM)).run (fun _ => false, tblL) >>=
        fun r => d2Mul true (cont r.1.1) r.1.2 r.2) := by
  unfold forgedStep
  have hpP := hs.hp P
  have hbad_eq : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) =
      (P.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) := by
    rw [hpP.2.1, hpP.2.2.2.1, hpP.2.2.1]
  rw [hpP.1, hbad_eq]
  by_cases hbad : (P.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = true
  · simp only [hbad, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
    exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
  · have hbad_f := Bool.eq_false_iff.mpr hbad
    obtain ⟨hsends_f, hgt_f⟩ := Bool.or_eq_false_iff.mp hbad_f
    have ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1 := Nat.le_of_not_lt (decide_eq_false_iff_not.mp hgt_f)
    simp only [hbad_f, Bool.false_eq_true, ↓reduceIte]
    rcases dir2_vRecv_step1 (Dh := Dh) (encPt := encPt) (l := l) hs P c hsends_f ht_le with
      ⟨s₁L?, s₁M?, hst1L, hst1M, hnone_cases⟩ | ⟨hct_ne, γ', σ', rs, hst1L, hst1M⟩ |
      ⟨hct_t, hPr, hsnd_le, ht_qep, γ', σ', hst1L, hst1M⟩
    · rcases hnone_cases with ⟨rfl, rfl⟩ | ⟨s₁L, s₁M, rfl, rfl, hvL, hvM⟩
      all_goals
        rw [hst1L, hst1M false, hst1M true]
        simp only [pure_bind, injectTailB1, run_liftH_bind, vRecvTail, StateT.run_pure,
          simulateQ_pure]
        try simp only [hvL, hvM, StateT.run_pure, simulateQ_pure, pure_bind]
        exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
    · rw [hst1L, hst1M false, hst1M true]
      simp only [pure_bind, injectTailB1, run_liftH_bind, vRecvTail, Function.update_self,
        hooksLocalFixed, hooksFSMulti]
      cases hrcv : (d2FS).receive rs c.1 c.2 with
      | none =>
        simp only [Option.map_none, StateT.run_pure, pure_bind, simulateQ_pure]
        exact hnext phase1 (some .rejected) esL esM tblM tblL ss0 rs0 hs
      | some rim =>
        rcases rim with ⟨rs', i', m'⟩
        have hs_non : D2S phase1 ss0 rs0 { esL with h := { esL.h with lastIdx := none } } esM tblM
            tblL := { hs with }
        simp only [Option.map_some, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        by_cases hqep : qep + 1 < c.1.1
        · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
          exact hnext phase1 (some .rejected) _ esM tblM tblL ss0 rs0 hs_non
        · simp only [hqep, ↓reduceIte]
          rw [eraseSt_trivB1_l11 hs.herase.symm t ⟨P.other, c.1.1, i'⟩]
          cases htriv : trivB1 t esL.g ⟨P.other, c.1.1, i'⟩ with
          | false =>
            have hinjF : ((d2MoT).cfg (M := MsgPt ℓ)).injectFull c.1.1 = false := by
              simp [Mode.cfg, Config.auth, beq_eq_false_iff_ne.mpr hct_ne]
            simp only [Bool.false_eq_true, ↓reduceIte, hinjF, StateT.run_pure, simulateQ_pure,
              pure_bind]
            exact hnext phase1 (some .rejected) _ esM tblM tblL ss0 rs0 hs_non
          | true =>
            have hs' := dir2Sync_accept hs_non P c.1.1 i' hsends_f ht_le γ' σ'
              (some (rs', none)) (some (.inl rs')) { esL.h with lastIdx := none } esM.h hs.hlfM
              rfl rfl hs.hinv (Or.inl ⟨hct_ne, rfl, ⟨rs', rfl, rfl⟩, rfl, rfl, rfl⟩)
            dsimp only at hs'
            simp only [↓reduceIte, commitE, StateT.run_bind, liftH_run_eq, StateT.run_pure,
              pure_bind, StateT.run_modify, Function.update_idem, accept_update_self, simulateQ_pure]
            exact hnext phase1 (some (.accepted c.1.1 i' (some m'))) _ _ tblM tblL ss0 rs0 hs'
    · rw [hst1L, hst1M false, hst1M true]
      simp only [pure_bind]
      have hPo : P.other = Party.senderOf t := by
        cases P
        all_goals grind [Party.other, Party.sendsIn, Party.senderOf]
      have hmatch : ((esM.h.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none := by
        simpa [hPo ▸ hin] using dir2_find_fsTrans_eq hs hct_t
      have hqep_f : ¬ (qep + 1 < t) := by omega
      by_cases hneed : (!(healedBy esM.g.tL 2 t) && !((esM.h.book 0).getD {}).sCorr) = true
      · refine lePhase_of_leOne ?_
        obtain ⟨sM_c, hcorr_step, hs_c⟩ := dir2_corrupt0_step hs hsnd_le
        let bk_c : FSMultiBook Pt Ct32 := { (esM.h.book 0).getD {} with sCorr := true }
        let hM_c : HSM Pt := { esM.h with book := Function.update esM.h.book 0 (some bk_c) }
        have h2 := dir2_forged_step_t (Dh := Dh) (encPt := encPt) (l := l) P c γ' σ' hct_t
          hsends_f ht_le hPr hsnd_le hqep_f hs_c
          (by simpa [hM_c, bk_c] using hmatch) (by simp) cont hnext
        simp only [LePhase, Bool.false_eq_true, ↓reduceIte] at h2
        have hcorr_rw : (simulateQ (d2Imp false)
              (((d2HkM false).fsRecv esM.g P t (.inr 0) c.1 c.2 none).run esM.h)).run (fun _ => false, tblM) =
            (simulateQ (d2Imp false)
              (((d2HkM false).fsRecv esM.g P t (.inr 0) c.1 c.2 none).run hM_c)).run
              (fun _ => false, Function.update tblM 0 sM_c) := by
          have hm_c : ((hM_c.book 0).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none := by
            simpa [hM_c, bk_c] using hmatch
          dsimp only [hooksFSMulti]
          simp only [Nat.add_zero, dir2_find_beq_eq, StateT.run_bind, StateT.run_get, pure_bind,
            hmatch, hm_c, Option.isNone_none, Option.isSome_none, Bool.true_and, hneed,
            Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            liftFSMulti_corruptSender_eval C encT idOf 0 esM.h tblM hcorr_step]
          simp [hM_c, bk_c]
        simpa only [injectTailB1, vRecvTail, liftH_run_eq, hct_t, Function.update_self,
          StateT.run_bind, simulateQ_bind, bind_assoc, hcorr_rw] using h2
      · exact dir2_forged_step_t (Dh := Dh) (encPt := encPt) (l := l) P c γ' σ' hct_t hsends_f
          ht_le hPr hsnd_le hqep_f hs hmatch (Bool.eq_false_iff.mpr hneed) cont hnext

variable (C) (Dh) (encPt) (encT) (idOf) (qep) (l) (t) (k_fs)

private theorem dir2Sync_init (lam : Pt) (ht2 : 2 ≤ t) (b_fs : Bool) (tbl : ℕ → SessHSt Pt ℓ)
    (htbl0 : tbl 0 = hInit b_fs (.seed k_fs))
    (A : AdversaryDF (Fig8St Pt) (MsgPt ℓ) (BitVec 256) (Fig8C Pt))
    (hstep : ∀ esL esM ss0 rs0, D2S true ss0 rs0 esL esM tbl tbl →
      LeAdd (d2Loc A esL) (d2Mul false A esM (fun _ => false, tbl))
        (d2Mul true A esM (fun _ => false, tbl))) :
    LeAdd (localAuthAtFixedDFShiftedDir2Paper (dhScheme Dh) d2PRNG d2FS lam 0 qep 0 l k_fs
        (some (l - 1)) t A)
      (Prod.fst <$> (simulateQ (d2Imp false)
        (redFSAuthDFShiftedDir2PaperMulti (dhScheme Dh) d2PRNG d2FS lam qep l t false A)).run
          (fun _ => false, tbl))
      (Prod.fst <$> (simulateQ (d2Imp true)
        (redFSAuthDFShiftedDir2PaperMulti (dhScheme Dh) d2PRNG d2FS lam qep l t true A)).run
          (fun _ => false, tbl)) := by
  have hRHS : ∀ la : Bool, Prod.fst <$> (simulateQ (d2Imp la)
        (redFSAuthDFShiftedDir2PaperMulti (dhScheme Dh) d2PRNG d2FS lam qep l t la A)).run
          (fun _ => false, tbl) =
      (((simulateQ (d2Imp la) (initFSMultiRaw (dhScheme Dh) d2PRNG d2FS lam d2Mo false)).run
        (fun _ => false, tbl)) >>= fun z => d2Mul la A z.1 z.2) := fun la => by
    have hms : (d2FS).maxSkip = maxForwardJumps := rfl
    unfold redFSAuthDFShiftedDir2PaperMulti redFSAuthDFShiftedPaperMultiGen
      runFSMultiDFShiftedPaper runMulti0
    dsimp only [Bool.not_false, Nat.add_zero]
    rw [hms]
    simp only [bind_assoc, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, Function.comp_def]
    rfl
  have hinit_st : ∀ (kc σ0 k0 : BitVec 256),
      let pL := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ0
        ((d2FS).initSender k0, none) ((d2FS).initReceiver k0, none)
      let pM := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc) σ0
        (.inl ((d2FS).initSender k0)) (.inl ((d2FS).initReceiver k0))
      D2S true ((d2FS).initSender k_fs) ((d2FS).initReceiver k_fs)
        { g := { st := fun
            | .A => pL.1
            | .B => pL.2, b := false }, h := {} }
        { g := { st := fun
            | .A => pM.1
            | .B => pM.2, b := false }, h := {} } tbl tbl := fun kc σ0 k0 => by
    intro pL pM
    refine
      { habL := rfl
        habM := rfl
        hwinL := rfl
        hwinM := rfl
        hlfM := rfl
        herase := (by simp [eraseSt])
        hp := (fun
          | .A => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | .B => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        htrans_wf := (fun _ hr => nomatch hr)
        hinv := htbl0 ▸ activeSessInv_init C ℓ encT idOf true k_fs b_fs
        hscorr2 := (fun h => nomatch h)
        hbk_trans := rfl
        hbk_count := (fun heq => by
          cases h : Party.senderOf t
          all_goals simp [h, pL, mkParties] at heq
          all_goals omega),
        hsess_nil := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hsess_sent := (fun hge => by
          cases h : Party.senderOf t
          all_goals simp [h, pL, mkParties] at hge
          all_goals omega),
        hcache_ne := fun _ _ => Or.inl ⟨rfl, rfl⟩,
        hvS_rel := (fun
          | .A => Or.inl ⟨rfl, rfl, fun ⟨_, heq⟩ => by grind [mkParties]⟩
          | .B => Or.inr (Or.inl ⟨_, rfl, rfl, fun ⟨_, heq⟩ => by grind [mkParties]⟩)),
        hvR_ne := (fun
          | .A, 0, _ => Or.inr ⟨_, rfl, rfl⟩
          | .A, _ + 1, _ => Or.inl ⟨rfl, rfl⟩
          | .B, _, _ => Or.inl ⟨rfl, rfl⟩),
        hvR_star := Or.inl ⟨?_, ?_, rfl⟩ }
    all_goals
      cases Party.receiverOf t
      · simp [pL, pM, mkParties]
        omega
      · rfl
  rw [hRHS false, hRHS true]
  unfold localAuthAtFixedDFShiftedDir2Paper initLocalFixed initFSMultiRaw
  simp only [StateT.run_bind, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, sim_sampleT_pubImpl,
    bind_assoc, pure_bind]
  refine leAdd_bind ($ᵗ BitVec 256 : ProbComp (BitVec 256)) fun kr _ =>
    leAdd_bind ($ᵗ BitVec 256 : ProbComp (BitVec 256)) fun kc _ => ?_
  have htStar_ne : ¬ (0 = (d2Mo).tStar) := by
    dsimp
    omega
  by_cases htH0 : ((d2Mo).tL.isSome && 0 = (d2Mo).tH) = true
  · simp only [rootLFixed, rootFSMulti, Nat.not_lt_zero, htStar_ne, htH0, ↓reduceIte,
      StateT.run_bind, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, sim_lift_sampleT_dir2,
      StateT.run_pure, simulateQ_pure, regSessOf, regSessOptMulti, bind_assoc, pure_bind]
    exact leAdd_bind ($ᵗ Pt : ProbComp Pt) fun _ _ => hstep _ _ _ _ (hinit_st kc _ _)
  · simp only [rootLFixed, rootFSMulti, Nat.not_lt_zero, htStar_ne, htH0, Bool.false_eq_true,
      ↓reduceIte, StateT.run_pure, simulateQ_pure, regSessOf, regSessOptMulti, pure_bind]
    exact hstep _ _ _ _ (hinit_st kc _ _)

private theorem dir2_run {phase1 ss0 rs0 esL esM tblM tblL}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (ht2 : 2 ≤ t) (hl : l = t - 1)
    (oa : CompDF Pt ℓ) (hsh : SendMsgsOkDF (fun m : MsgPt ℓ => atomicShortPubB m.1) oa)
    (hs : D2S phase1 ss0 rs0 esL esM tblM tblL) :
    LePhase phase1 (d2Loc oa esL) (d2Mul false oa esM (fun _ => false, tblM))
      (d2Mul true oa esM (fun _ => false, tblL)) := by
  induction oa using OracleComp.inductionOn generalizing phase1 esL esM tblM tblL ss0 rs0 with
  | pure a =>
    rw [runLocAtFixedDFShiftedDir2Paper_pure]
    simp only [runMulti0, simulateQ_pure, StateT.run_pure, pure_bind, map_pure]
    exact lePhase_of_lhs_zero (by simp [authOut, hs.hwinL])
  | query_bind q cont ih =>
    have hq0 := isQueryBoundP_zero_query_bind
      (P := fun x => badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
        (fun m : MsgPt ℓ => atomicShortPubB m.1) x = true) q cont hsh
    have hsh' := hq0.2
    rw [runLocAtFixedDFShiftedDir2Paper_query_bind, runMulti0_query_bind, runMulti0_query_bind]
    unfold stepLFixedDFShiftedDir2Paper
    rcases q with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · rw [runLoc_coins_step, runMulti0_coins_step, runMulti0_coins_step]
      simp only [bind_assoc, pure_bind]
      exact lePhase_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ => ih u (hsh' u) hs
    · dsimp only [SMSpecDF, specDF, spec, Sum.elim_inl, Sum.elim_inr] at cont hsh' ih ⊢
      simp only [implEDFShiftedB1, implEDFShiftedPaperGen, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
      exact dir2_transmitE hℓ ht2 hl P m rc (by simpa [badSendMsgDF] using hq0.1) cont hs
        fun _ u _ _ _ _ _ _ hs' => ih u (hsh' u) hs'
    · simp only [implEDFShiftedB1, implEDFShiftedPaperGen, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
      have hmo : moAuth d2Mo = d2MoT := rfl
      rw [hmo, Nat.add_zero, challE_auth_run_gen, challE_auth_run_gen, challE_auth_run_gen]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact ih none (hsh' none) hs
    · simp only [implEDFShiftedB1, implEDFShiftedPaperGen, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
      obtain ⟨u, esL', esM', tblM', tblL', rs0', hs', hL, hM, hLa⟩ :=
        dir2_deliverE (Dh := Dh) (encPt := encPt) (l := l) hD hℓ hs P c
      have hmax : (d2FS).maxSkip = maxForwardJumps := rfl
      rw [hmax]
      exact lePhase_step hL hM hLa (ih u (hsh' u) hs')
    · dsimp only [SMSpecDF, specDF, spec, Sum.elim_inl, Sum.elim_inr] at cont hsh' ih ⊢
      simp only [implEDFShiftedB1, implEDFShiftedPaperGen, injectEGen, ↓reduceIte,
        QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
      have hin_eq := eraseSt_inTransit hs.herase.symm P.other c
      have hsafe_eq : esM.g.safeInj 2 = esL.g.safeInj 2 := by
        have htL : esM.g.tL = esL.g.tL := congrArg GameState.tL hs.herase.symm
        have hep : esM.g.epoch = esL.g.epoch := congrArg GameState.epoch hs.herase.symm
        simp only [GameState.safeInj, htL, hep]
      by_cases hskip : ((esL.g.inTransit P.other c).isSome || !esL.g.safeInj 2) = true
      · unfold injectEB1
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL, hs.hwinM,
          hin_eq, hsafe_eq, Bool.false_or, hskip, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact ih none (hsh' none) hs
      · obtain ⟨hin_n, hsafe_t⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hskip)
        have hin : esL.g.inTransit P.other c = none := Option.not_isSome_iff_eq_none.mp (by simp [hin_n])
        have hsafe : esL.g.safeInj 2 = true := by simpa using hsafe_t
        have hcfg : (moAuth d2Mo).cfg (M := MsgPt ℓ) = (d2MoT).cfg := rfl
        rw [hcfg,
            (forged_ops_eq_forgedStep qep d2MoT d2HkL esL P c hs.habL hs.hwinL).1 hin hsafe,
            (forged_ops_eq_forgedStep qep d2MoT (d2HkM false) esM P c hs.habM hs.hwinM).1
              (hin_eq.trans hin) (hsafe_eq.trans hsafe),
            (forged_ops_eq_forgedStep qep d2MoT (d2HkM true) esM P c hs.habM hs.hwinM).1
              (hin_eq.trans hin) (hsafe_eq.trans hsafe)]
        exact dir2_forged_step (Dh := Dh) (encPt := encPt) (l := l) P c cont hs hin
          fun _ u _ _ _ _ _ _ hs' => ih u (hsh' u) hs'
    · simp only [implEDFShiftedB1, implEDFShiftedPaperGen, QueryImpl.add_apply_inl,
        QueryImpl.add_apply_inr]
      have hmo : (moAuth d2Mo).policy = (d2MoT).policy := rfl
      rw [hmo]
      rcases dir2_corrE_cases (Dh := Dh) (encPt := encPt) (l := l) ht2 hl hs P with
        ⟨esL', hab', hL⟩ | ⟨u, esL', esM', hs', hL, hM⟩ | ⟨u, esL', esM', tblM', hs', hL, hM⟩
      · rw [hL, pure_bind]
        exact lePhase_of_lhs_zero (evalDist_runLocAtFixedDFShiftedDir2Paper_eq_zero_of_dead
          (dhScheme Dh) d2PRNG d2FS 0 qep l d2Mo 0 k_fs (cont none) esL'
          (LHSDead.of_abort 0 _ 0 hab'))
      · exact lePhase_step hL (hM false (fun _ => false, tblM))
          (fun _ => hM true (fun _ => false, tblL)) (ih u (hsh' u) hs')
      · rw [hL, hM, pure_bind, pure_bind]
        exact lePhase_of_leOne (ih u (hsh' u) hs')
    · dsimp only [SMSpecDF, specDF, spec, Sum.elim_inl, Sum.elim_inr] at cont hsh' ih ⊢
      simp only [implEDFShiftedB1, implEDFShiftedPaperGen, deliverForgeEGen, ↓reduceIte,
        QueryImpl.add_apply_inr]
      have hin_eq := eraseSt_inTransit hs.herase.symm P.other c
      cases hin : esL.g.inTransit P.other c with
      | none =>
        unfold deliverForgeEB1
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL, hs.hwinM,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hin_eq, hin, StateT.run_pure, simulateQ_pure]
        exact ih none (hsh' none) hs
      | some r =>
        have hin'_eq := eraseSt_inTransit hs.herase.symm P.other c'
        have hcomp_eq : esM.g.comp = esL.g.comp := congrArg GameState.comp hs.herase.symm
        by_cases hskip : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos ||
            (c.1 != c'.1)) = true
        · unfold deliverForgeEB1
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hs.habL, hs.habM, hs.hwinL,
            hs.hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hin_eq, hin, hin'_eq, hcomp_eq,
            hskip, StateT.run_pure, simulateQ_pure]
          exact ih none (hsh' none) hs
        · have hskip_f := Bool.eq_false_iff.mpr hskip
          obtain ⟨h1, hhdr_f⟩ := Bool.or_eq_false_iff.mp hskip_f
          obtain ⟨hin'_n, _⟩ := Bool.or_eq_false_iff.mp h1
          have hin' : esL.g.inTransit P.other c' = none :=
            Option.not_isSome_iff_eq_none.mp (by simp [hin'_n])
          obtain ⟨hr_mem, _, hr_ct⟩ := inTransit_mem_trans hin
          have hr_ep : r.pos.epoch = c'.1.1 := by
            rw [← (by simpa [bne_iff_ne] using hhdr_f : c.1 = c'.1), ← hr_ct, (hs.htrans_wf r hr_mem).1]
          have hcfg : (moAuth d2Mo).cfg (M := MsgPt ℓ) = (d2MoT).cfg := rfl
          rw [hcfg,
              (forged_ops_eq_forgedStep qep d2MoT d2HkL esL P c' hs.habL hs.hwinL).2 r c hr_ep hin
                hskip_f,
              (forged_ops_eq_forgedStep qep d2MoT (d2HkM false) esM P c' hs.habM hs.hwinM).2 r c
                hr_ep (hin_eq.trans hin) (hin'_eq ▸ hcomp_eq ▸ hskip_f),
              (forged_ops_eq_forgedStep qep d2MoT (d2HkM true) esM P c' hs.habM hs.hwinM).2 r c
                hr_ep (hin_eq.trans hin) (hin'_eq ▸ hcomp_eq ▸ hskip_f)]
          exact dir2_forged_step (Dh := Dh) (encPt := encPt) (l := l) P c' cont hs hin'
            fun _ u _ _ _ _ _ _ hs' => ih u (hsh' u) hs'

end Dir2PrivateHelpers

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- `B1` (`localAuthDFShiftedDir2Paper`) post-PRNG local game bounded by the two-mode
(`la = false` + `la = true`) `multiSessRealWinProb` of `redFSAuthDFShiftedDir2PaperMulti`. -/
theorem localAuthDFShiftedDir2Paper_le_multiSessRealWinProb (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep l t : ℕ) (ht2 : 2 ≤ t) (hl : l = t - 1)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFShiftedDir2PaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep l t la A)
    𝒟[localAuthDFShiftedDir2Paper (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 0 qep l (some (l - 1)) t A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  have _ := And.intro hinj hdum
  let cka := dhScheme Dh
  let prng := CryptoGames.Ratchet.rootPRNG C.F encPt
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  let red := fun la => redFSAuthDFShiftedDir2PaperMulti cka prng fs lam qep l t la A
  have hoff_adv : ∀ la, (Adv la).IsQueryBoundP (fun x => sessOffRange 1 x = true) 0 := fun la =>
    multiSessPubToAD_offRange protoSignalCodec (red la) 1
      (redFSAuthDFShiftedDir2PaperMulti_offRange_one cka prng fs lam ht2 la A)
  refine le_multiSessRealWinProb_of_perKey C ℓ encT idOf Adv _
    (fun ks => localAuthAtFixedDFShiftedDir2Paper cka prng fs lam 0 qep 0 l (ks 0)
      (some (l - 1)) t A) 1 0 ?_ hoff_adv fun ks bs => ?_
  · refine (localAuthDFShiftedDir2Paper_le_at_zero cka prng fs lam q qep l t ht2 A hq).trans ?_
    refine (localAuthAtDFShiftedDir2Paper_le_localAuthAtFixedDFShiftedDir2Paper cka prng fs lam 0
      qep 0 l (some (l - 1)) t A).trans ?_
    simp only [sampleVec, pure_bind]; exact le_rfl
  · rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl _ (red false),
        simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl _ (red true)]
    exact dir2Sync_init C Dh encPt encT idOf qep l t (ks 0) lam ht2 (bs 0)
      (fun i => _root_.CryptoGames.FSAEAD.Thm5.hInit (bs i) (.seed (ks i))) rfl A
      fun _ _ _ _ hs => dir2_run C Dh encPt encT idOf qep l t (ks 0) hD hℓ ht2 hl A hsh hs

end LibsignalBridges

end

end Computational.Proofs.E2E.SessionAuthMultiReal
