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
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiRealBase -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3 -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiRealCore
import Computational.Proofs.E2E.SessionAuthMultiRealPaperAux
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11

/-!
# Real Multi-Session Hop-3 Coupling (`localAuthDFPaper ≤ multiSessRealWinProb`)

Couples the post-PRNG local game `AuthL11.localAuthDFPaper` to the two-mode
(`la = false` + `la = true`) real multi-session `FSMultiSpec` experiments (`multiSessRealWinProb`).-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Computational.Proofs.E2E.SessionAuthMultiRealPaper

public section

open scoped ENNReal MeasureTheory
open OracleComp (isQueryBoundP_query_bind_iff)
open _root_.CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.CKA.DDH (State)
open _root_.CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState ReceiveResult
  deliverQuery injectQuery withPub)
open _root_.CryptoGames.FSAEAD.Thm5 (DG SpecialOps deliverH hInit hp injectH transmitHWith)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (RootKey rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lFS lIdeal lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult healedBy
  lastLeakGuessAdmissible ltOpt)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiSpec FSMultiState Header Mode
  PartyState hooksFSMulti initFSMultiRaw liftFSMulti lookupMultiF mkParties realParty
  regSessMulti regSessOptMulti rootFSMulti sampleT)
open _root_.CryptoGames.SM.Construction.AuthL11 (LState eraseSt eraseSt_accept eraseSt_authOK
  eraseSt_chall eraseSt_comp eraseSt_corrAllowedPaper eraseSt_corrDoom eraseSt_epoch eraseSt_idx
  eraseSt_inTransit eraseSt_leakDoom eraseSt_record eraseSt_safeCh eraseSt_safeInj eraseSt_tL
  eraseSt_trivial eraseSt_win evalDist_bind_congr_true hooksLocal initLocal lImpl lookupFL
  nilSpec regSess regSessOf rootL simulateQ_lImpl_sampleT)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF
  SchemeAdversaryDF corrEPaper corrEShiftedPaper deliverForgeE implEDFPaper implEDFShiftedPaper
  specDF)
open _root_.CryptoGames.SM.Engine (Ctx EState HM Hooks Policy TComp VP abortE authOut challE
  coinsE commitE deliverE injectE liftH transmitE vRecv vSend)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (multiSessSpec sessOffRange)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF badSendMsgDF)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthMultiReal (le_multiSessRealWinProb_of_perKey)
open Computational.Proofs.E2E.SessionAuthMultiRealCore (
  EqDistRel HooksEqDist HooksInRange LePhase OffZeroBound epMgmt_some_not_sendsIn
  epMgmt_some_sendsIn epMgmt_st_eq eqDist_keySlot_fresh eqDist_sampleT_lazyKey healedBy_leak_imp
  hrt_and_len_check idxOf_append_singleton_of_mem idxOf_append_singleton_of_not_mem
  keySlotFixedImpl lazyKeyImpl lePhase_bind lePhase_of_leOne lePhase_of_lhs_zero liftH_run_eq
  not_sendsIn_iff_receiverOf off_lift_sampleT pubFsImplOpt sendsIn_iff_senderOf
  sendsIn_of_not_sendsIn_succ sim_sampleT_pubImpl simulateQ_sessLift_keySlotImpl_fst)
open Computational.Proofs.E2E.SessionAuthMultiRealPaperAux (
  activeSessInv_false_set_sL activeSessInv_mono_phase afterCorrOpt afterCorrOpt_props
  challE_auth_run_gen commitE_trivial_run corrEOpt eraseSt_afterCorrOpt hdr_ct_beq_eq_decide
  healedBy_afterCorrOpt_false healedBy_afterCorrOpt_false_of_false hooksInRange_implEDFOpt_ok
  implEDFOpt implEDFOpt_eqDist liftFSMulti_corruptSender_eval liftFSMulti_deliver_some_eval
  liftFSMulti_inject_none_eval liftFSMulti_inject_some_eval liftFSMulti_transmit_eval)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (
  ActiveSessInv SessHSt activeSessInv_corruptSender activeSessInv_deliver activeSessInv_init
  activeSessInv_inject_phase1 activeSessInv_inject_phase2 activeSessInv_transmit)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (
  LeAdd LeOne keySlotSpec keySlot_lazy_eq_eager lFS_receive_eq leAdd_bind leAdd_bind_dummy_loc
  leAdd_of_la_one leAdd_of_le_main pubFsMultiImpl pubFsMultiImpl_inl_run sampleVec
  simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)

/-! ### 1. Policy, Healing, `epMgmt`, and `EpochQepInv` Helpers -/

private theorem epMgmt_props {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {fresh : Bool}
    (hep : g.epMgmt Δ qep P fresh = some s₁) :
    s₁.st = g.st ∧ s₁.win = g.win ∧ s₁.b = g.b ∧ s₁.trans = g.trans ∧
      (∀ t, healedBy g.tL Δ t = false → healedBy s₁.tL Δ t = false) := by
  unfold GameState.epMgmt at hep
  split at hep
  · split at hep
    · cases hep
    · cases Option.some.inj hep
      split_ifs
      · exact ⟨rfl, rfl, rfl, rfl, fun t hf =>
          Bool.eq_false_iff.mpr fun h => Bool.eq_false_iff.mp hf (healedBy_leak_imp g _ Δ t h).1⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun _ hf => hf⟩
  · split at hep
    · cases hep
    · cases Option.some.inj hep
      exact ⟨rfl, rfl, rfl, rfl, fun _ hf => hf⟩

private theorem eraseSt_epMgmt_sync {St₁ St₂ Msg C : Type}
    {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (h : eraseSt g₁ = eraseSt g₂) (Δ qep : ℕ) (P : Party) (fresh : Bool) :
    (g₁.epMgmt Δ qep P fresh).map eraseSt = (g₂.epMgmt Δ qep P fresh).map eraseSt := by
  have hmap : ∀ {St : Type} (g : GameState St Msg C),
      (g.epMgmt Δ qep P fresh).map eraseSt = (eraseSt g).epMgmt Δ qep P fresh := fun g => by
    unfold GameState.epMgmt
    by_cases hs : P.sendsIn (g.epoch P + 1) = true
    · by_cases hq : qep < g.epoch P + 1
      · simp [hs, hq, eraseSt]
      · have hbe : (fresh && !(eraseSt g).safeCh Δ P) = (fresh && !g.safeCh Δ P) := by
          simp [eraseSt, GameState.safeCh]
        rcases Bool.eq_false_or_eq_true (fresh && !g.safeCh Δ P) with hb | hb
        · simp only [hs, hq, hb, hbe, ↓reduceIte, Option.map_some]
          simp [hs, show ¬ qep ≤ g.epoch P by omega, eraseSt, GameState.leak]
        · simp only [hs, hq, hb, hbe, Bool.false_eq_true, ↓reduceIte, Option.map_some]
          simp [hs, show ¬ qep ≤ g.epoch P by omega, eraseSt]
    · by_cases hq : qep < g.epoch P
      all_goals simp [hs, hq, eraseSt]
  rw [hmap g₁, hmap g₂, h]

private def EpochQepInv {St Msg C : Type} (qep : ℕ) (g : GameState St Msg C) : Prop :=
  ∀ P : Party, g.epoch P ≤ qep + 1 ∧ (g.epoch P = qep + 1 → P.sendsIn (qep + 1) = false)

private theorem epochQepInv_epMgmt {St Msg C : Type} {qep Δ : ℕ} {g s₁ : GameState St Msg C}
    {P : Party} {fresh : Bool}
    (hqep : EpochQepInv qep g) (hep : g.epMgmt Δ qep P fresh = some s₁) :
    EpochQepInv qep s₁ := by
  by_cases hs : P.sendsIn (g.epoch P + 1) = true
  · obtain ⟨_, hs_ep, _⟩ := epMgmt_some_sendsIn hep hs
    intro Q
    rw [hs_ep]
    by_cases hQP : Q = P
    · subst hQP
      refine ⟨?_, fun h => ?_⟩
      · simp
        omega
      · simp at h
        omega
    · simpa [Function.update_of_ne hQP] using hqep Q
  · rw [(epMgmt_some_not_sendsIn hep (Bool.eq_false_iff.mpr hs)).2]
    exact hqep

private theorem epochQepInv_accept {St Msg C : Type} {qep : ℕ} {g : GameState St Msg C}
    (P : Party) (st' : St) (pos : Pos)
    (hqep : EpochQepInv qep g) (hs : P.sendsIn pos.epoch = false) (hle : pos.epoch ≤ qep + 1) :
    EpochQepInv qep (g.accept P st' pos) := fun Q => by
  dsimp only [GameState.accept, GameState.delete]
  by_cases hQP : Q = P
  · subst hQP
    rw [Function.update_self]
    refine ⟨Nat.max_le.mpr ⟨(hqep Q).1, hle⟩, fun hmax => ?_⟩
    rcases max_choice (g.epoch Q) pos.epoch with h | h
    · exact (hqep Q).2 (h ▸ hmax)
    · exact (h ▸ hmax) ▸ hs
  · simpa [Function.update_of_ne hQP] using hqep Q

/-! ### 2. Slot-Parameterized Local Game (`W6a` exact match) & Stateless Terminal Helpers -/

private structure LocalSlotState (T Sig K I : Type) where
  loc : LState T Sig K I := {}
  usedSlot : ℕ → Bool := fun _ => false

private abbrev SlotHM (T Sig K I : Type) :=
  HM (multiSessSpec (keySlotSpec K)) (LocalSlotState T Sig K I)

private def sampleOrSlot {T Sig K I : Type} [SampleableType K]
    (M_sess sIdx : ℕ) : SlotHM T Sig K I K := do
  let st ← get
  if decide (sIdx < M_sess) && !st.usedSlot sIdx then
    modify fun s => { s with usedSlot := Function.update s.usedSlot sIdx true }
    StateT.lift (query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩))
  else StateT.lift (sampleT K)

private def regSessSlot {T Sig K I : Type} [DecidableEq I] (Ik : I) : SlotHM T Sig K I ℕ := do
  let st ← get
  if Ik ∈ st.loc.sessions then return st.loc.sessions.idxOf Ik
  else
    modify fun s => { s with loc := { s.loc with sessions := st.loc.sessions ++ [Ik] } }
    return st.loc.sessions.length

private def allocSlot {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (M_sess : ℕ) (Ik : I) : SlotHM T Sig K I (K × ℕ) := do
  let st ← get
  let k ← match st.loc.table.lookup Ik with
    | some k => pure k
    | none =>
      let k ← sampleOrSlot M_sess st.loc.sessions.length
      modify fun s => { s with loc := { s.loc with table := (Ik, k) :: s.loc.table } }
      pure k
  let idx ← regSessSlot Ik
  return (k, idx)

private def rootSlotL {KR T Sig K I : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (mo : Mode) (M_sess : ℕ) (ep : ℕ) (Ik : I) (σ : Sig) :
    SlotHM T Sig K I (Sig × K × Option ℕ) := do
  if mo.tStar < ep then
    let p := prng.up σ Ik
    return (p.1, p.2, none)
  else if ep = mo.tStar then
    if mo.tL.isSome && ep = mo.tH then
      let Ir ← StateT.lift (sampleT I)
      let sIdx := (← get).loc.sessions.length
      let k ← sampleOrSlot M_sess sIdx
      let idx ← regSessSlot Ir
      return ((prng.up σ Ir).1, k, some idx)
    else
      let (k, idx) ← allocSlot M_sess Ik
      return ((prng.up σ Ik).1, k, some idx)
  else if mo.tL.isSome && ep = mo.tH then
    let Ir ← StateT.lift (sampleT I)
    let p := prng.up σ Ir
    return (p.1, p.2, none)
  else
    let p := prng.up σ Ik
    return (p.1, p.2, none)

private def hooksSlotLocal {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (M_sess : ℕ) :
    Hooks (multiSessSpec (keySlotSpec K)) (LocalSlotState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig (SS × Option ℕ) (RS × Option ℕ) where
  startSend _ _ ep γ σ r := do
    let coins ← match r with
      | some c => pure c
      | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ coins
    let (σ', k, idx?) ← rootSlotL prng mo M_sess ep c.2.2 σ
    modify fun s => { s with loc := { s.loc with cache := Function.update s.loc.cache ep (some (c.2.1, σ', k, idx?)) } }
    return some (c.1, c.2.1, σ', (fs.initSender k, idx?))
  startRecv _ _ ep γ σ Tn := do
    let honest := match (← get).loc.cache ep with
      | some (Tc, σc, k, idx?) => if Tc = Tn then some (σc, k, idx?) else none
      | none => none
    match honest with
    | some (σc, k, idx?) =>
      return some (some ((cka.receive γ Tn).1, σc, (fs.initReceiver k, idx?)))
    | none =>
      if mo.auth && ep = mo.tStar then
        if mo.tL.isSome && mo.tStar = mo.tH then return none
        let kk := cka.receive γ Tn
        let (k', idx) ← allocSlot M_sess kk.2
        return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
      else return some none
  fsSend _ _ _ ssv h m _ := do
    let o := fs.send ssv.1 h m
    return some ((o.1, ssv.2), o.2)
  fsRecv _ _ _ rsv h e _ := do
    match fs.receive rsv.1 h e with
    | none => return some none
    | some (rs', i, m) =>
      modify fun s => { s with loc := { s.loc with lastIdx := rsv.2 } }
      return some (some ((rs', rsv.2), i, m))
  commit _ _ _ new := pure (some new)
  reveal _ _ vp := do
    return some (realParty vp vp.γ vp.root (vp.vS.map Prod.fst) (fun ep => (vp.vR ep).map Prod.fst))

private def initSlotLocal {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (mo : Mode) (M_sess : ℕ) :
    SlotHM T Sig K I (Option (PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ) ×
      PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ))) := do
  let kr ← StateT.lift (sampleT KR)
  let kc ← StateT.lift (sampleT KC)
  let (σ, k, idx?) ← rootSlotL prng mo M_sess 0 lam (prng.init kr)
  return some (mkParties (cka.initA kc) (cka.initB kc) σ
    (fs.initSender k, idx?) (fs.initReceiver k, idx?))

private def partyPair {α : Type} (p : α × α) : Party → α
  | .A => p.1
  | .B => p.2

private def localAuthDFPaperSlot {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K] (shift? : Option ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δcka qep M_sess : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← (initSlotLocal cka prng fs lam mo M_sess).run {}
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := partyPair (vA, vB), b := false }
    let (_, es) ← (simulateQ (implEDFOpt shift? (hooksSlotLocal cka prng fs mo M_sess)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) A).run { g := g, h := h }
    return authOut (2 + Δcka) mo.policy es

local notation "pSS" => RatchetSenderState (BitVec 256)
local notation "pRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "pCt" => ℕ × LibsignalCiphertextWithSalt32

private theorem implEDFPaper_inl_run {ι : Type} {S : OracleSpec ι}
    {H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS' : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] (shift? : Option ℕ)
    (hk : Hooks S H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS')
    (Δ qep maxSkip : ℕ) (cfg : Config M) (pol : Policy) (n : ℕ)
    (es : EState (VP Γ' T Sig' SS' RS') M (Header T × E) H) :
    (implEDFOpt shift? hk Δ qep maxSkip cfg pol (.inl n)).run es =
      (liftM (OracleSpec.query (spec := unifSpec + S) (.inl n)) >>= fun u => pure (u, es)) := by
  cases shift?
  all_goals simp [implEDFOpt, implEDFPaper, implEDFShiftedPaper, QueryImpl.add_apply_inl,
    coinsE, StateT.lift, StateT.run]

private theorem implEDFOpt_inr_eq {ι : Type} {S : OracleSpec ι}
    {H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS' : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] (shift? : Option ℕ)
    (hk : Hooks S H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS')
    (Δ qep maxSkip : ℕ) (cfg : Config M) (pol : Policy)
    (qry : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain) :
    implEDFOpt shift? hk Δ qep maxSkip cfg pol (.inr qry) =
      match qry with
      | .inl (.inl (.inl (.inl (.inl q)))) => transmitE hk Δ qep pol q
      | .inl (.inl (.inl (.inl (.inr q)))) => challE hk Δ qep cfg pol q
      | .inl (.inl (.inl (.inr q))) => deliverE hk maxSkip cfg q
      | .inl (.inl (.inr q)) => injectE hk Δ qep cfg q
      | .inl (.inr P) => corrEOpt shift? hk pol P
      | .inr q => deliverForgeE hk Δ qep cfg q := by
  cases shift?
  all_goals rcases qry with ((((q | q) | q) | q) | P) | q
  all_goals rfl

private theorem evalDist_sim_halt {ι : Type} {S : OracleSpec ι}
    {H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS' : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] (shift? : Option ℕ)
    (hk : Hooks S H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS')
    (Δ qep maxSkip : ℕ) (cfg : Config M) (pol : Policy)
    (out : EState (VP Γ' T Sig' SS' RS') M (Header T × E) H → Bool)
    (eval : OracleComp (unifSpec + S) Bool → ProbComp Bool)
    (hpure : ∀ b, eval (pure b) = Pure.pure b)
    (hinl : ∀ n (k : Fin (n + 1) → OracleComp (unifSpec + S) Bool),
      eval (liftM (OracleSpec.query (spec := unifSpec + S) (.inl n)) >>= k) =
        ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
          fun u => eval (k u)))
    (oa : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (es : EState (VP Γ' T Sig' SS' RS') M (Header T × E) H)
    (hhalt : (es.abort || es.g.win) = true) :
    𝒟[eval ((simulateQ (implEDFOpt shift? hk Δ qep maxSkip cfg pol) oa).run es >>=
        fun r => pure (out r.2))] {true} =
      𝒟[(Pure.pure (out es) : ProbComp Bool)] {true} := by
  have hhalt' := (Bool.or_eq_true _ _).mp hhalt
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [hpure]
  | query_bind q cont ih =>
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, bind_assoc]
    rcases q with n | qry
    · rw [implEDFPaper_inl_run, bind_assoc, hinl]
      simp only [pure_bind]
      let c : ProbComp (Fin (n + 1)) := liftM (OracleSpec.query (spec := unifSpec) n)
      refine (evalDist_bind_congr_true c _ (fun _ => Pure.pure (out es)) fun u _ => ih u).trans ?_
      exact congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const c (Pure.pure (out es)))
    · have hinr : ∃ a, (implEDFOpt shift? hk Δ qep maxSkip cfg pol (.inr qry)).run es =
          pure (a, es) := by
        rw [implEDFOpt_inr_eq]
        rcases qry with ((((q | q) | q) | q) | P) | q
        · exact ⟨none, by simp [transmitE, hhalt']⟩
        · exact ⟨none, by simp [challE, hhalt']⟩
        · exact ⟨none, by simp [deliverE, hhalt']⟩
        · exact ⟨none, by simp [injectE, hhalt']⟩
        · refine ⟨none, ?_⟩
          cases shift?
          all_goals simp [corrEOpt, corrEPaper, corrEShiftedPaper, hhalt']
        · exact ⟨none, by simp [deliverForgeE, hhalt']⟩
      rcases hinr with ⟨a, ha⟩
      rw [ha, pure_bind]
      exact ih a

/-! ### 3. Phase-Indexed Continuation-Passing `CoupledP` and `UnifCoupled` Combinators -/

private theorem leAdd_bind_dummy_m2 {γ : Type} (c : ProbComp γ)
    (mL m₁ : ProbComp Bool) (g₂ : γ → ProbComp Bool) (h : ∀ x, LeAdd mL m₁ (g₂ x)) :
    LeAdd mL m₁ (c >>= g₂) := by
  have hloc : LeAdd mL (c >>= fun _ => m₁) (c >>= g₂) :=
    leAdd_bind_dummy_loc c fun x _ => h x
  unfold LeAdd at hloc ⊢
  rwa [congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const c m₁)] at hloc

private theorem lePhase_bind_dummy_loc {γ : Type} {phase1 : Bool} (c : ProbComp γ)
    {mL : ProbComp Bool} {g₁ g₂ : γ → ProbComp Bool}
    (h : ∀ x ∈ support c, LePhase phase1 mL (g₁ x) (g₂ x)) :
    LePhase phase1 mL (c >>= g₁) (c >>= g₂) := by
  cases phase1 with
  | false =>
    have hloc := lePhase_bind (phase1 := false) c (fLoc := fun _ => mL) h
    unfold LePhase LeOne at hloc ⊢
    rwa [congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const c mL)] at hloc
  | true => exact leAdd_bind_dummy_loc c h

private def CoupledP (phase1 : Bool) {α β₁ β₂ : Type} (R : α → β₁ → β₂ → Prop)
    (mL : ProbComp α) (m₁ : ProbComp β₁) (m₂ : ProbComp β₂) : Prop :=
  ∀ (kL : α → ProbComp Bool) (k₁ : β₁ → ProbComp Bool) (k₂ : β₂ → ProbComp Bool),
    (∀ a b₁ b₂, R a b₁ b₂ → LePhase phase1 (kL a) (k₁ b₁) (k₂ b₂)) →
    LePhase phase1 (mL >>= kL) (m₁ >>= k₁) (m₂ >>= k₂)

private theorem CoupledP.pure {phase1 : Bool} {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {a : α} {b₁ : β₁} {b₂ : β₂} (h : R a b₁ b₂) :
    CoupledP phase1 R (Pure.pure a) (Pure.pure b₁) (Pure.pure b₂) := fun _ _ _ hk => by
  simpa only [pure_bind] using hk a b₁ b₂ h

private theorem CoupledP.pure_false {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {a : α} {b₁ : β₁} {b₂ : β₂} {m₂ : ProbComp β₂} (h : R a b₁ b₂) :
    CoupledP false R (Pure.pure a) (Pure.pure b₁) m₂ := fun _ _ _ hk => by
  simpa only [LePhase, Bool.false_eq_true, ↓reduceIte, pure_bind] using hk a b₁ b₂ h

private theorem CoupledP.of_pure {phase1 : Bool} {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {a : α} {b₁ : β₁} {b₂ : β₂} {m₂ : ProbComp β₂}
    (hm2 : phase1 = true → m₂ = Pure.pure b₂) (h : R a b₁ b₂) :
    CoupledP phase1 R (Pure.pure a) (Pure.pure b₁) m₂ := by
  cases phase1 with
  | false => exact CoupledP.pure_false h
  | true =>
    rw [hm2 rfl]
    exact CoupledP.pure h

private theorem CoupledP.bind {phase1 : Bool} {α β₁ β₂ α' β₁' β₂' : Type}
    {R₁ : α → β₁ → β₂ → Prop} {R₂ : α' → β₁' → β₂' → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} {m₂ : ProbComp β₂}
    {fL : α → ProbComp α'} {f₁ : β₁ → ProbComp β₁'} {f₂ : β₂ → ProbComp β₂'}
    (hc : CoupledP phase1 R₁ mL m₁ m₂)
    (hf : ∀ a b₁ b₂, R₁ a b₁ b₂ → CoupledP phase1 R₂ (fL a) (f₁ b₁) (f₂ b₂)) :
    CoupledP phase1 R₂ (mL >>= fL) (m₁ >>= f₁) (m₂ >>= f₂) := fun kL k₁ k₂ hk => by
  simp only [bind_assoc]
  exact hc _ _ _ fun a b₁ b₂ hr => hf a b₁ b₂ hr kL k₁ k₂ hk

private theorem CoupledP.of_pure_l {phase1 : Bool} {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {a : α} {m₁ : ProbComp β₁} {m₂ : ProbComp β₂} (h : ∀ b₁ b₂, R a b₁ b₂) :
    CoupledP phase1 R (Pure.pure a) m₁ m₂ := fun kL k₁ k₂ hk => by
  rw [pure_bind]
  cases phase1 with
  | false =>
    have hloc : LeOne (m₂ >>= fun _ => kL a) (m₂ >>= fun _ => m₁ >>= k₁) :=
      lePhase_bind (phase1 := false) m₂ (fL := k₂) fun b₂ _ =>
        lePhase_bind_dummy_loc (phase1 := false) m₁ (g₂ := fun _ => k₂ b₂) fun b₁ _ =>
          hk a b₁ b₂ (h b₁ b₂)
    unfold LePhase LeOne at hloc ⊢
    rwa [congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const m₂ _),
      congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const m₂ _)] at hloc
  | true =>
    have h1 := leAdd_bind_dummy_m2 m₁ (kL a) (m₂ >>= k₂) k₁ fun b₁ =>
      leAdd_bind_dummy_m2 m₂ (kL a) (k₁ b₁) k₂ (fun b₂ => hk a b₁ b₂ (h b₁ b₂)) |>
        fun h2 => by simpa only [LeAdd, add_comm] using h2
    simpa only [LePhase, ↓reduceIte, LeAdd, add_comm] using h1

private theorem CoupledP.of_pure_r {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} {b₂ : β₂} (h : ∀ a b₁, R a b₁ b₂) :
    CoupledP true R mL m₁ (Pure.pure b₂) := fun kL k₁ k₂ hk => by
  rw [pure_bind]
  have hloc : LeAdd (mL >>= kL) (mL >>= fun _ => m₁ >>= k₁) (mL >>= fun _ => k₂ b₂) :=
    leAdd_bind mL fun a _ =>
      leAdd_bind_dummy_m2 m₁ (kL a) (k₂ b₂) k₁ (fun b₁ => by
        simpa only [LePhase, ↓reduceIte, LeAdd, add_comm] using hk a b₁ b₂ (h a b₁)) |>
      fun h1 => by simpa only [LeAdd, add_comm] using h1
  unfold LePhase LeAdd at hloc ⊢
  rwa [congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const mL _),
    congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const mL _)] at hloc

private theorem CoupledP.swap_r_false {α β₁ β₂ : Type} {R : α → β₁ → β₂ → Prop}
    {mL : ProbComp α} {m₁ : ProbComp β₁} {m₂ m₂' : ProbComp β₂}
    (hc : CoupledP false R mL m₁ m₂) : CoupledP false R mL m₁ m₂' :=
  fun kL k₁ k₂ hk => by
    change LeOne _ _
    exact hc kL k₁ k₂ hk

private theorem CoupledP.to_lePhase {phase1 phase1' : Bool} {α β₁ β₂ : Type}
    {R : α → β₁ → β₂ → Prop} {mL : ProbComp α} {m₁ : ProbComp β₁} {m₂ : ProbComp β₂}
    {m₂' : ProbComp Bool}
    {kL : α → ProbComp Bool} {k₁ : β₁ → ProbComp Bool} {k₂ : β₂ → ProbComp Bool}
    (hmono : phase1' = true → phase1 = true) (hm2 : phase1' = true → m₂' = (m₂ >>= k₂))
    (hc : CoupledP phase1' R mL m₁ m₂)
    (hk : ∀ a b₁ b₂, R a b₁ b₂ → LePhase phase1' (kL a) (k₁ b₁) (k₂ b₂)) :
    LePhase phase1 (mL >>= kL) (m₁ >>= k₁) m₂' := by
  cases phase1' with
  | false => exact lePhase_of_leOne (hc kL k₁ k₂ hk)
  | true =>
    rcases hmono rfl with rfl
    rw [hm2 rfl]
    exact hc kL k₁ k₂ hk

section PaperStepCoupling

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {Δcka qep M_sess t : ℕ} {tL : Option ℕ} {ks : ℕ → BitVec 256} {bs : ℕ → Bool}

local notation "pMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "pFS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pKS" => keySlotFixedImpl ks
local notation "pImpl" => pubFsImplOpt (Pt := Pt) C ℓ encT idOf
local notation "pMo" => Mode.mk true tL t
local notation "pPol" => Mode.policy (Mode.mk true tL t)
local notation "pCfg" => Mode.cfg (Mode.mk true tL t)
local notation "pTH" => Mode.tH (Mode.mk true tL t)
local notation "pHkL" => hooksSlotLocal (dhScheme Dh) (rootPRNG C.F encPt) pFS pMo M_sess
local notation "pHkM" => hooksFSMulti (dhScheme Dh) (rootPRNG C.F encPt) pFS Δcka pMo false
local notation "pASI" => ActiveSessInv C ℓ encT idOf
local notation "pCka" => State (BitVec 256) Pt
local notation "pSlotVP" => VP pCka Pt RootKey (pSS × Option ℕ) (pRS × Option ℕ)
local notation "pMultiVP" => VP pCka Pt RootKey (pSS ⊕ ℕ) (pRS ⊕ ℕ)
local notation "pHStL" => LocalSlotState Pt RootKey (BitVec 256) Pt
local notation "pHStM" => FSMultiState Pt RootKey (BitVec 256) Pt pCt
local notation "pCtxL" => Ctx pCka Pt RootKey (pSS × Option ℕ) (pRS × Option ℕ) pMsg pCt
local notation "pCtxM" => Ctx pCka Pt RootKey (pSS ⊕ ℕ) (pRS ⊕ ℕ) pMsg pCt
local notation "pESL" => EState pSlotVP pMsg (Header Pt × pCt) pHStL
local notation "pESM" => EState pMultiVP pMsg (Header Pt × pCt) pHStM
local notation "pFsImpl" => QueryImpl (fsSpec (BitVec 256) (BitVec 256)
  (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
  (StateT (SessHSt Pt ℓ) ProbComp)
local notation:max "pMRun " la:arg c:arg tbl:arg =>
  StateT.run (simulateQ (pImpl la) c) (fun _ => false, tbl)
local notation:max "pPure " x:arg tbl:arg =>
  Pure.pure (x, (fun (_ : ℕ) => false, tbl))

private theorem senderOf_ne_receiverOf (ep : ℕ) : Party.senderOf ep ≠ Party.receiverOf ep := by
  unfold Party.receiverOf
  cases Party.senderOf ep with
  | A => decide
  | B => decide

private def UnifCoupled {α β : Type} (R : α → β → Prop)
    (mL : ProbComp α) (compM : TComp (FSMultiSpec pSS pRS Pt pMsg pCt) β) : Prop :=
  ∀ (phase1 : Bool) (impl₀ impl₁ : pFsImpl) (s₀ s₁ : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)),
    CoupledP phase1 (fun a r₀ r₁ => R a r₀.1 ∧ r₁.1 = r₀.1 ∧ r₀.2 = s₀ ∧ r₁.2 = s₁)
      mL ((simulateQ (pubFsMultiImpl impl₀) compM).run s₀)
      ((simulateQ (pubFsMultiImpl impl₁) compM).run s₁)

private theorem UnifCoupled.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    UnifCoupled (Pt := Pt) (ℓ := ℓ) R (Pure.pure a) (Pure.pure b) :=
  fun _ _ _ _ _ => by
    simp only [simulateQ_pure, StateT.run_pure]
    exact CoupledP.pure ⟨h, rfl, rfl, rfl⟩

private theorem UnifCoupled.bind {α β α' β' : Type}
    {R₁ : α → β → Prop} {R₂ : α' → β' → Prop} {mL : ProbComp α} {fL : α → ProbComp α'}
    {compM : TComp (FSMultiSpec pSS pRS Pt pMsg pCt) β}
    {fM : β → TComp (FSMultiSpec pSS pRS Pt pMsg pCt) β'}
    (hc : UnifCoupled R₁ mL compM) (hf : ∀ a b, R₁ a b → UnifCoupled R₂ (fL a) (fM b)) :
    UnifCoupled R₂ (mL >>= fL) (compM >>= fM) := fun phase1 impl₀ impl₁ s₀ s₁ => by
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  refine (hc phase1 impl₀ impl₁ s₀ s₁).bind ?_
  rintro a ⟨b₀, s₀'⟩ ⟨b₁, s₁'⟩ ⟨hr, rfl, rfl, rfl⟩
  exact hf a b₁ hr phase1 impl₀ impl₁ s₀' s₁'

private theorem UnifCoupled.sampleT_same {α : Type} [SampleableType α] :
    UnifCoupled (Pt := Pt) (ℓ := ℓ) Eq ($ᵗ α : ProbComp α)
      (sampleT (tspec := FSMultiSpec pSS pRS Pt pMsg pCt) α) :=
  fun phase1 impl₀ impl₁ s₀ s₁ kL k₀ k₁ hk => by
    rw [sim_sampleT_pubImpl impl₀ s₀, sim_sampleT_pubImpl impl₁ s₁, bind_assoc, bind_assoc]
    simp only [pure_bind]
    exact lePhase_bind ($ᵗ α) fun x _ => hk x (x, s₀) (x, s₁) ⟨rfl, rfl, rfl, rfl⟩

private theorem UnifCoupled.sampleT_dummy_loc {α β γ : Type} [SampleableType γ]
    {R : α → β → Prop} {mL : ProbComp α}
    {g : γ → TComp (FSMultiSpec pSS pRS Pt pMsg pCt) β}
    (h : ∀ x, UnifCoupled R mL (g x)) :
    UnifCoupled R mL (sampleT (tspec := FSMultiSpec pSS pRS Pt pMsg pCt) γ >>= g) :=
  fun phase1 impl₀ impl₁ s₀ s₁ kL k₀ k₁ hk => by
    rw [simulateQ_bind, StateT.run_bind, sim_sampleT_pubImpl impl₀ s₀,
      simulateQ_bind, StateT.run_bind, sim_sampleT_pubImpl impl₁ s₁]
    simp only [bind_assoc, pure_bind]
    exact lePhase_bind_dummy_loc ($ᵗ γ) fun x _ => h x phase1 impl₀ impl₁ s₀ s₁ kL k₀ k₁ hk

/-! ### 4. Modular Synchronized Invariants -/

private def VSR (t nSess : ℕ) (P : Party) (tcur : ℕ) :
    Option (pSS × Option ℕ) → Option (pSS ⊕ ℕ) → Prop
  | none, vM => vM = none
  | some (ss, none), vM => vM = some (.inl ss)
  | some (_, some sIdx), vM =>
    vM = some (.inr sIdx) ∧ sIdx < nSess ∧ P = Party.senderOf t ∧ t ≤ tcur

private theorem VSR.mono {n n' tc tc' : ℕ} {P : Party} {a : Option (pSS × Option ℕ)}
    {b : Option (pSS ⊕ ℕ)} (h : VSR t n P tc a b) (hn : n ≤ n') (htc : tc ≤ tc') :
    VSR t n' P tc' a b := by
  cases a with
  | none => exact h
  | some so =>
    rcases so with ⟨_, _ | sIdx⟩
    · exact h
    · exact ⟨h.1, Nat.lt_of_lt_of_le h.2.1 hn, h.2.2.1, Nat.le_trans h.2.2.2 htc⟩

private def VRR (t nSess : ℕ) (P : Party) (tcur ep : ℕ) :
    Option (pRS × Option ℕ) → Option (pRS ⊕ ℕ) → Prop
  | none, vM => vM = none
  | some (rs, optIdx), vM =>
    ep ≤ tcur ∧ P.sendsIn ep = false ∧
    if ep = t then ∃ sIdx, optIdx = some sIdx ∧ vM = some (.inr sIdx) ∧ sIdx < nSess
    else optIdx = none ∧ vM = some (.inl rs)

private theorem VRR.mono {n n' tc tc' ep : ℕ} {P : Party} {a : Option (pRS × Option ℕ)}
    {b : Option (pRS ⊕ ℕ)} (h : VRR t n P tc ep a b) (hn : n ≤ n') (htc : tc ≤ tc') :
    VRR t n' P tc' ep a b := by
  cases a with
  | none => exact h
  | some ro =>
    rcases h with ⟨hle, hs, hbody⟩
    refine ⟨Nat.le_trans hle htc, hs, ?_⟩
    split_ifs at hbody ⊢
    · rcases hbody with ⟨sIdx, h1, h2, hlt⟩
      exact ⟨sIdx, h1, h2, Nat.lt_of_lt_of_le hlt hn⟩
    · exact hbody

private structure PartySync (t nSess : ℕ) (P : Party) (epP : ℕ)
    (vpL : pSlotVP) (vpM : pMultiVP) : Prop where
  hidL : vpL.id = P
  hidM : vpM.id = P
  htcurL : vpL.tcur = epP
  htcurM : vpM.tcur = vpL.tcur
  hγ : vpM.γ = vpL.γ
  hroot : vpM.root = vpL.root
  hckaMsg : vpM.curCkaMsg = vpL.curCkaMsg
  hvS : VSR t nSess P vpL.tcur vpL.vS vpM.vS
  hvR : ∀ ep, VRR t nSess P vpL.tcur ep (vpL.vR ep) (vpM.vR ep)

private theorem partySync_update {n n' : ℕ} {P : Party} {ep ep' : Party → ℕ}
    {stL : Party → pSlotVP} {stM : Party → pMultiVP} {stL' : pSlotVP} {stM' : pMultiVP}
    (hp : ∀ Q, PartySync t n Q (ep Q) (stL Q) (stM Q))
    (hle : n ≤ n') (hep_other : ∀ Q, Q ≠ P → ep' Q = ep Q)
    (hP : PartySync t n' P (ep' P) stL' stM') :
    ∀ Q, PartySync t n' Q (ep' Q) (Function.update stL P stL' Q)
      (Function.update stM P stM' Q) := fun Q => by
  by_cases hQ : Q = P
  · subst hQ
    simpa [Function.update_self] using hP
  · rw [Function.update_of_ne hQ, Function.update_of_ne hQ, hep_other Q hQ]
    exact { hp Q with
      hvS := (hp Q).hvS.mono hle le_rfl
      hvR := fun ep => ((hp Q).hvR ep).mono hle le_rfl }

private structure HookBookInv (rem : ℕ) (hL : pHStL) (hM : pHStM) : Prop where
  hsess : hM.sessions = hL.loc.sessions
  hnodup : hL.loc.sessions.Nodup
  hlen : hL.loc.sessions.length + rem ≤ M_sess
  hused : ∀ i, hL.usedSlot i = decide (i < hL.loc.sessions.length)
  htblL_lk : (tL.isSome && decide (t = pTH)) = false →
    ∀ Ik, hL.loc.table.lookup Ik =
      if Ik ∈ hL.loc.sessions then some (ks (hL.loc.sessions.idxOf Ik)) else none
  htblM_lk : (tL.isSome && decide (t = pTH)) = false →
    ∀ Ik, (hM.table.lookup Ik).isSome = decide (Ik ∈ hM.sessions)

local notation "pHBInv" => HookBookInv (M_sess := M_sess) (t := t) (tL := tL) (ks := ks)

private theorem HookBookInv.mono_rem {rem rem' : ℕ} {hL : pHStL} {hM : pHStM}
    (h : pHBInv rem hL hM) (hle : rem' ≤ rem) :
    pHBInv rem' hL hM :=
  { h with hlen := le_trans (Nat.add_le_add_left hle _) h.hlen }

private theorem HookBookInv.with_eq {rem : ℕ} {hL hL' : pHStL} {hM hM' : pHStM}
    (h : pHBInv rem hL hM)
    (hused : hL'.usedSlot = hL.usedSlot := by rfl)
    (htableL : hL'.loc.table = hL.loc.table := by rfl)
    (hsessL : hL'.loc.sessions = hL.loc.sessions := by rfl)
    (htableM : hM'.table = hM.table := by rfl)
    (hsessM : hM'.sessions = hM.sessions := by rfl) :
    pHBInv rem hL' hM' :=
  { hsess := hsessM.trans (h.hsess.trans hsessL.symm)
    hnodup := hsessL ▸ h.hnodup
    hlen := hsessL ▸ h.hlen
    hused := fun i => by simpa [hused, hsessL] using h.hused i
    htblL_lk := fun htH Ik => by simpa [htableL, hsessL] using h.htblL_lk htH Ik
    htblM_lk := fun htH Ik => by simpa [htableM, hsessM] using h.htblM_lk htH Ik }

private theorem usedSlot_update_inv {used : ℕ → Bool} {n : ℕ}
    (h : ∀ i, used i = decide (i < n)) (i : ℕ) :
    Function.update used n true i = decide (i < n + 1) := by
  by_cases hi : i = n
  · simp [hi]
  · rw [Function.update_of_ne hi, h i]
    by_cases hlt : i < n
    · simp [hlt, show i < n + 1 by omega]
    · simp [hlt, show ¬ i < n + 1 by omega]

private theorem HookBookInv.append_new {rem' : ℕ} {hL : pHStL} {hM : pHStM}
    (h : pHBInv (rem' + 1) hL hM)
    {Ik : Pt} (hmem : Ik ∉ hL.loc.sessions) (kM : BitVec 256) :
    pHBInv rem'
      { loc := { hL.loc with
          table := (Ik, ks hL.loc.sessions.length) :: hL.loc.table
          sessions := hL.loc.sessions ++ [Ik] }
        usedSlot := Function.update hL.usedSlot hL.loc.sessions.length true }
      { hM with table := (Ik, kM) :: hM.table, sessions := hM.sessions ++ [Ik] } :=
  { hsess := by simp [h.hsess]
    hnodup := List.nodup_append.mpr ⟨h.hnodup, List.nodup_singleton _, fun _ hx _ hy hxy =>
      hmem (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩
    hlen := by
      simp only [List.length_append, List.length_singleton]
      have := h.hlen
      omega
    hused := fun i => by simpa using usedSlot_update_inv h.hused i
    htblL_lk := fun htH J => by
      dsimp only [List.lookup]
      by_cases hJE : J = Ik
      · subst hJE
        simp [idxOf_append_singleton_of_not_mem _ _ hmem]
      · simp only [beq_eq_false_iff_ne.mpr hJE, List.mem_append, List.mem_singleton, hJE, or_false]
        rw [h.htblL_lk htH J]
        by_cases hJ : J ∈ hL.loc.sessions
        · simp [hJ, idxOf_append_singleton_of_mem _ _ _ hJ]
        · simp [hJ]
    htblM_lk := fun htH J => by
      dsimp only [List.lookup]
      by_cases hJE : J = Ik
      · simp [hJE]
      · simp only [beq_eq_false_iff_ne.mpr hJE, List.mem_append, List.mem_singleton, hJE, or_false]
        exact h.htblM_lk htH J }

private def CacheEntryR (t nSess : ℕ) (ks : ℕ → BitVec 256) (tcurS ep : ℕ) :
    Option (Pt × RootKey × BitVec 256 × Option ℕ) →
    Option (Pt × RootKey × BitVec 256 × Option ℕ) → Prop
  | none, cM => cM = none
  | some (Tc, σc, k, idx?), cM =>
    if ep = t then
      t ≤ tcurS ∧ ∃ sIdx kM, idx? = some sIdx ∧ k = ks sIdx ∧ sIdx < nSess ∧
        cM = some (Tc, σc, kM, some sIdx)
    else idx? = none ∧ cM = some (Tc, σc, k, none)

private theorem CacheEntryR.mono {n n' tc tc' ep : ℕ}
    {a b : Option (Pt × RootKey × BitVec 256 × Option ℕ)}
    (h : CacheEntryR t n ks tc ep a b) (hn : n ≤ n') (htc : tc ≤ tc') :
    CacheEntryR t n' ks tc' ep a b := by
  cases a with
  | none => exact h
  | some entry =>
    rcases entry with ⟨Tc, σc, k, idx?⟩
    dsimp only [CacheEntryR] at h ⊢
    split_ifs at h ⊢
    · rcases h with ⟨hle, sIdx, kM, h1, h2, hlt, h3⟩
      exact ⟨Nat.le_trans hle htc, sIdx, kM, h1, h2, Nat.lt_of_lt_of_le hlt hn, h3⟩
    · exact h

private structure CacheInv (stL : Party → pSlotVP) (hL : pHStL) (hM : pHStM) : Prop where
  htH_empty : (tL.isSome && decide (t = pTH)) = true →
    (stL (Party.senderOf t)).tcur < t → hL.loc.sessions = []
  hcache : ∀ ep, CacheEntryR t hM.sessions.length ks (stL (Party.senderOf t)).tcur ep
    (hL.loc.cache ep) (hM.cache ep)

local notation "pCInv" => CacheInv (t := t) (tL := tL) (ks := ks)

private theorem CacheInv.mono {stL stL' : Party → pSlotVP} {hL hL' : pHStL} {hM hM' : pHStM}
    (h : pCInv stL hL hM)
    (hsessL : (tL.isSome && decide (t = pTH)) = true →
      (stL' (Party.senderOf t)).tcur < t → hL'.loc.sessions = hL.loc.sessions := by exact fun _ _ => rfl)
    (hsess_le : hM.sessions.length ≤ hM'.sessions.length := by exact le_rfl)
    (htcur_le : (stL (Party.senderOf t)).tcur ≤ (stL' (Party.senderOf t)).tcur := by exact le_rfl)
    (hcL : hL'.loc.cache = hL.loc.cache := by rfl) (hcM : hM'.cache = hM.cache := by rfl) :
    pCInv stL' hL' hM' :=
  { htH_empty := fun htH hlt => (hsessL htH hlt).trans (h.htH_empty htH (Nat.lt_of_le_of_lt htcur_le hlt))
    hcache := fun ep => by simpa [hcL, hcM] using (h.hcache ep).mono hsess_le htcur_le }

private theorem CacheInv.update {ep' : ℕ} {stL stL' : Party → pSlotVP} {hL hL' : pHStL}
    {hM hM' : pHStM} {eL eM : Option (Pt × RootKey × BitVec 256 × Option ℕ)}
    (h : pCInv stL hL hM)
    (hsessL : (tL.isSome && decide (t = pTH)) = true →
      (stL' (Party.senderOf t)).tcur < t → hL'.loc.sessions = hL.loc.sessions)
    (hsess_le : hM.sessions.length ≤ hM'.sessions.length)
    (htcur_le : (stL (Party.senderOf t)).tcur ≤ (stL' (Party.senderOf t)).tcur)
    (hcL : hL'.loc.cache = Function.update hL.loc.cache ep' eL)
    (hcM : hM'.cache = Function.update hM.cache ep' eM)
    (he : CacheEntryR t hM'.sessions.length ks (stL' (Party.senderOf t)).tcur ep' eL eM) :
    pCInv stL' hL' hM' :=
  { htH_empty := fun htH hlt => (hsessL htH hlt).trans (h.htH_empty htH (Nat.lt_of_le_of_lt htcur_le hlt))
    hcache := fun ep => by
      rw [hcL, hcM]
      by_cases hEq : ep = ep'
      · subst hEq
        simpa [Function.update_self] using he
      · simpa [Function.update_of_ne hEq] using (h.hcache ep).mono hsess_le htcur_le }

private def rsAt (stL : Party → pSlotVP) (i : ℕ) : pRS :=
  match (stL (Party.receiverOf t)).vR t with
  | some (rs, some j) => if j = i then rs else (pFS).initReceiver (ks i)
  | _ => (pFS).initReceiver (ks i)

local notation "pRsAt" => rsAt (ℓ := ℓ) (C := C) (encT := encT) (idOf := idOf) (t := t) (ks := ks)

private theorem rsAt_update_vR_eq {stL : Party → pSlotVP} {P : Party} {stL' : pSlotVP}
    (hvR : P = Party.receiverOf t → stL'.vR t = (stL P).vR t) (i : ℕ) :
    pRsAt (Function.update stL P stL') i = pRsAt stL i := by
  unfold rsAt
  by_cases hQ : Party.receiverOf t = P
  · rw [hQ, Function.update_self, hvR hQ.symm]
  · rw [Function.update_of_ne hQ]

private theorem rsAt_update_vR_some {stL : Party → pSlotVP} {P : Party} {stL' : pSlotVP}
    {rs' : pRS} {sIdx : ℕ} (hPr : P = Party.receiverOf t)
    (hvR : stL'.vR t = some (rs', some sIdx)) (i : ℕ) :
    pRsAt (Function.update stL P stL') i =
      if sIdx = i then rs' else (pFS).initReceiver (ks i) := by
  unfold rsAt
  rw [← hPr, Function.update_self, hvR]

private theorem vS_update_eq {stL : Party → pSlotVP} {P : Party} {stL' : pSlotVP}
    (hvS : stL'.vS = (stL P).vS) (Q : Party) :
    (Function.update stL P stL' Q).vS = (stL Q).vS := by
  by_cases hQ : Q = P
  · simpa [hQ] using hvS
  · rw [Function.update_of_ne hQ]

private structure BookInv (phase1 : Bool)
    (stL : Party → pSlotVP) (hM : pHStM) (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  out : ∀ i, hM.sessions.length ≤ i →
    hM.book i = none ∧ tblM i = hInit (bs i) (.seed (ks i)) ∧
      (phase1 = true → tblL i = hInit (bs i) (.seed (ks i)))
  in_ : ∀ i, i < hM.sessions.length →
    ∃ ssLoc, pASI phase1 (ks i) ssLoc (pRsAt stL i)
        ((hM.book i).getD {}) (tblM i) (tblL i) ∧
      ((stL (Party.senderOf t)).tcur < t → ssLoc = (pFS).initSender (ks i)) ∧
      (∀ Q ss, (stL Q).vS = some (ss, some i) → ssLoc = ss)

local notation "pBookInv" =>
  BookInv (ℓ := ℓ) (C := C) (encT := encT) (idOf := idOf) (t := t) (ks := ks) (bs := bs)

private theorem BookInv.mono_phase {phase1 phase1' : Bool} {stL : Party → pSlotVP}
    {hM : pHStM} {tblM tblL tblL' : ℕ → SessHSt Pt ℓ}
    (h : pBookInv phase1 stL hM tblM tblL)
    (hph : phase1' = true → phase1 = true) (htbl : phase1' = true → tblL' = tblL) :
    pBookInv phase1' stL hM tblM tblL' :=
  { out := fun i hi =>
      let ⟨hb, hm, hl⟩ := h.out i hi
      ⟨hb, hm, fun hp => by
        rw [htbl hp]
        exact hl (hph hp)⟩
    in_ := fun i hi =>
      let ⟨ss_i, hinv, h1, h2⟩ := h.in_ i hi
      ⟨ss_i, activeSessInv_mono_phase C ℓ encT idOf hph (fun hp => by rw [htbl hp]) hinv, h1, h2⟩ }

private theorem BookInv.with_stL {phase1 : Bool} {stL stL' : Party → pSlotVP}
    {hM : pHStM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (h : pBookInv phase1 stL hM tblM tblL)
    (hrs : ∀ i, i < hM.sessions.length → pRsAt stL' i = pRsAt stL i)
    (htcur : (stL (Party.senderOf t)).tcur ≤ (stL' (Party.senderOf t)).tcur)
    (hvS : ∀ i, i < hM.sessions.length → ∀ Q ss, (stL' Q).vS = some (ss, some i) →
      (stL Q).vS = some (ss, some i)) :
    pBookInv phase1 stL' hM tblM tblL :=
  { out := h.out
    in_ := fun i hi => by
      rcases h.in_ i hi with ⟨ss_i, hinv, h1, h2⟩
      rw [hrs i hi]
      exact ⟨ss_i, hinv, fun hlt => h1 (Nat.lt_of_le_of_lt htcur hlt),
        fun Q ss hq => h2 Q ss (hvS i hi Q ss hq)⟩ }

private theorem BookInv.update_slot {sIdx : ℕ} {phase1 : Bool} {stL stL' : Party → pSlotVP}
    {hM : pHStM} {bkOpt : Option (FSMultiBook Pt pCt)}
    {tblM tblL : ℕ → SessHSt Pt ℓ} {sM' sL' : SessHSt Pt ℓ}
    (h : pBookInv phase1 stL hM tblM tblL) (hsIdx : sIdx < hM.sessions.length)
    (hrs_other : ∀ i, i < hM.sessions.length → i ≠ sIdx → pRsAt stL' i = pRsAt stL i :=
      by exact fun _ _ _ => rfl)
    (htcur : (stL (Party.senderOf t)).tcur ≤ (stL' (Party.senderOf t)).tcur := by exact le_rfl)
    (hvS_other : ∀ i, i < hM.sessions.length → i ≠ sIdx → ∀ Q ss,
      (stL' Q).vS = some (ss, some i) → (stL Q).vS = some (ss, some i) :=
      by exact fun _ _ _ _ _ h => h)
    (hsIdx_in : ∃ ssLoc, pASI phase1 (ks sIdx) ssLoc
        (pRsAt stL' sIdx) (bkOpt.getD {}) sM' sL' ∧
      ((stL' (Party.senderOf t)).tcur < t → ssLoc = (pFS).initSender (ks sIdx)) ∧
      (∀ Q ss, (stL' Q).vS = some (ss, some sIdx) → ssLoc = ss)) :
    pBookInv phase1 stL' { hM with book := Function.update hM.book sIdx bkOpt }
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') :=
  { out := fun i hi => by
      dsimp only at hi
      have hne : i ≠ sIdx := by omega
      simp only [Function.update_of_ne hne]
      exact h.out i hi
    in_ := fun i hi => by
      by_cases heq : i = sIdx
      · subst heq
        simpa only [Function.update_self] using hsIdx_in
      · simp only [Function.update_of_ne heq, hrs_other i hi heq]
        rcases h.in_ i hi with ⟨ss_i, hinv, h1, h2⟩
        exact ⟨ss_i, hinv, fun hlt => h1 (Nat.lt_of_le_of_lt htcur hlt),
          fun Q ss hq => h2 Q ss (hvS_other i hi heq Q ss hq)⟩ }

private structure SyncPaperMulti (phase1 : Bool) (rem : ℕ)
    (esL : pESL) (esM : pESM) (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  habL : esL.abort = false
  habM : esM.abort = false
  hwinL : esL.g.win = false
  hbL : esL.g.b = false
  herase : eraseSt esL.g = eraseSt esM.g
  htrans_ep : ∀ r ∈ esL.g.trans, r.pos.epoch = r.ct.1.1
  hlf : phase1 = true → esM.h.lfWin = false
  hhealed : phase1 = false → healedBy esL.g.tL (2 + Δcka) t = false
  hp : ∀ P, PartySync t esM.h.sessions.length P (esL.g.epoch P) (esL.g.st P) (esM.g.st P)
  hbk : pHBInv rem esL.h esM.h
  hcache : pCInv esL.g.st esL.h esM.h
  hbook : pBookInv phase1 esL.g.st esM.h tblM tblL

local notation "SPM" =>
  SyncPaperMulti (ℓ := ℓ) (C := C) (encT := encT) (idOf := idOf)
    (Δcka := Δcka) (M_sess := M_sess) (t := t) (tL := tL) (ks := ks) (bs := bs)

private theorem SyncPaperMulti.hwinM {phase1 : Bool} {rem : ℕ}
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (h : SPM phase1 rem esL esM tblM tblL) : esM.g.win = false :=
  (eraseSt_win h.herase).symm.trans h.hwinL

private theorem SyncPaperMulti.inTransit_ep {phase1 : Bool} {rem : ℕ}
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (h : SPM phase1 rem esL esM tblM tblL) {Q : Party} {c : Fig8C Pt}
    {r : Record pMsg (Fig8C Pt)} (htr : esL.g.inTransit Q c = some r) :
    r.pos.epoch = c.1.1 := by
  have hmem := List.mem_of_find?_eq_some htr
  have hpred := List.find?_some htr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  exact (h.htrans_ep r hmem).trans (congrArg (fun x => x.1.1) hpred.2)

private theorem SyncPaperMulti.mono_rem {phase1 : Bool} {rem rem' : ℕ}
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (h : SPM phase1 rem esL esM tblM tblL) (hle : rem' ≤ rem) :
    SPM phase1 rem' esL esM tblM tblL :=
  { h with hbk := h.hbk.mono_rem hle }

private theorem SyncPaperMulti.extend_book {phase1 : Bool} {rem : ℕ}
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ} {hM₁ : pHStM}
    (h : SPM phase1 rem esL esM tblM tblL)
    (hbook : hM₁.book = esM.h.book) (hsess : esM.h.sessions.length ≤ hM₁.sessions.length) :
    pBookInv phase1 esL.g.st hM₁ tblM tblL :=
  { out := fun i hi => by
      rw [hbook]
      exact h.hbook.out i (Nat.le_trans hsess hi)
    in_ := fun i hi => by
      rw [hbook]
      by_cases hlt : i < esM.h.sessions.length
      · exact h.hbook.in_ i hlt
      · rcases h.hbook.out i (Nat.le_of_not_lt hlt) with ⟨hb, hm, hl⟩
        have hrs : pRsAt esL.g.st i = (pFS).initReceiver (ks i) := by
          unfold rsAt
          cases hvr : (esL.g.st (Party.receiverOf t)).vR t with
          | none => rfl
          | some ro =>
            rcases ro with ⟨_, (_ | j)⟩
            · rfl
            · have hv := (h.hp (Party.receiverOf t)).hvR t
              rw [hvr] at hv
              simp only [VRR, ↓reduceIte] at hv
              rcases hv.2.2 with ⟨s', hs', _, hs'_lt⟩
              cases Option.some.inj hs'
              simp [show ¬ j = i by omega]
        rw [hb, Option.getD_none, hrs, hm]
        exact ⟨(pFS).initSender (ks i),
          activeSessInv_mono_phase C ℓ encT idOf id hl
            (activeSessInv_init C ℓ encT idOf phase1 (ks i) (bs i)),
          fun _ => rfl, fun Q ss hq => by
            have hv := (h.hp Q).hvS
            rw [hq] at hv
            dsimp only [VSR] at hv
            omega⟩ }

private theorem htcur_sender_mono_update {stL : Party → pSlotVP} {P : Party} {stL' : pSlotVP}
    (hle : (stL P).tcur ≤ stL'.tcur) :
    (stL (Party.senderOf t)).tcur ≤ (Function.update stL P stL' (Party.senderOf t)).tcur := by
  by_cases hQ : Party.senderOf t = P
  · simpa [hQ, Function.update_self] using hle
  · rw [Function.update_of_ne hQ]

private theorem SyncPaperMulti.with_g_same_st {phase1_in phase1_out : Bool} {rem rem' : ℕ}
    {esL : pESL} {esM : pESM} {gL' : pCtxL} {gM' : pCtxM}
    {tblM tblL tblL' : ℕ → SessHSt Pt ℓ}
    (h : SPM phase1_in rem esL esM tblM tblL) (hrem : rem' ≤ rem)
    (hph : phase1_out = true → phase1_in = true)
    (htbl_out : phase1_out = true → tblL' = tblL)
    (her : eraseSt gL' = eraseSt gM') (hstL : gL'.st = esL.g.st) (hstM : gM'.st = esM.g.st)
    (hwL : gL'.win = false) (hbL : gL'.b = false)
    (hepL : gL'.epoch = esL.g.epoch) (htrL : gL'.trans = esL.g.trans)
    (hh : phase1_out = false → healedBy gL'.tL (2 + Δcka) t = false) :
    SPM phase1_out rem' { esL with g := gL' } { esM with g := gM' } tblM tblL' :=
  { habL := h.habL
    habM := h.habM
    hwinL := hwL
    hbL := hbL
    herase := her
    htrans_ep := by simpa [htrL] using h.htrans_ep
    hlf := fun hp => h.hlf (hph hp)
    hhealed := hh
    hp := fun P => by simpa [hstL, hstM, hepL] using h.hp P
    hbk := h.hbk.mono_rem hrem
    hcache := by simpa [hstL] using h.hcache
    hbook := by simpa [hstL] using h.hbook.mono_phase hph htbl_out }

/-! ### 5. `sampleT` Reductions and `.inl`-Only Hook Couplings -/

private theorem sampleOrSlot_run_pos {T Sig K I : Type} [SampleableType K]
    (M_sess sIdx : ℕ) (st : LocalSlotState T Sig K I)
    (hlt : sIdx < M_sess) (hused : st.usedSlot sIdx = false) :
    (sampleOrSlot M_sess sIdx).run st =
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) :
        OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) K) >>= fun k =>
        Pure.pure (k, { st with usedSlot := Function.update st.usedSlot sIdx true })) := by
  dsimp only [sampleOrSlot]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind,
    decide_eq_true hlt, hused, Bool.not_false, Bool.and_self, ↓reduceIte]
  rfl

private theorem simulateQ_keySlotFixedImpl_query_inr {K α : Type}
    (ks : ℕ → K) (sIdx : ℕ) (f : K → OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α) :
    simulateQ (keySlotFixedImpl ks)
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) :
        OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) K) >>= f) =
      simulateQ (keySlotFixedImpl ks) (f (ks sIdx)) := by
  erw [simulateQ_query_bind]

private theorem simulateQ_keySlotFixedImpl_sampleT {K α β : Type} [SampleableType α]
    (ks : ℕ → K) (f : α → OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) β) :
    simulateQ (keySlotFixedImpl ks) (sampleT (tspec := multiSessSpec (keySlotSpec K)) α >>= f) =
      (($ᵗ α : ProbComp α) >>= fun x => simulateQ (keySlotFixedImpl ks) (f x)) := by
  rw [simulateQ_bind]
  suffices h : ∀ oa : ProbComp α, simulateQ (keySlotFixedImpl ks)
      (liftM oa : OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α) = oa by
    rw [show sampleT (tspec := multiSessSpec (keySlotSpec K)) α = liftM ($ᵗ α : ProbComp α) from rfl,
      h ($ᵗ α : ProbComp α)]
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n k ih =>
    change simulateQ (keySlotFixedImpl ks)
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inl n)) :
        OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) _) >>=
      fun u => (liftM (k u) : OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α)) = _
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
      keySlotFixedImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
    congr 1
    funext u
    exact ih u

private structure HookFrame (rem' : ℕ) (hL hL' : pHStL) (hM hM' : pHStM) : Prop where
  hbk : pHBInv rem' hL' hM'
  hcacheL : hL'.loc.cache = hL.loc.cache
  hcacheM : hM'.cache = hM.cache
  hbookM : hM'.book = hM.book
  hlfM : hM'.lfWin = hM.lfWin
  hsess_le : hM.sessions.length ≤ hM'.sessions.length

local notation "pHFrame" => HookFrame (M_sess := M_sess) (t := t) (tL := tL) (ks := ks)

private theorem HookFrame.refl {rem' : ℕ} {hL : pHStL} {hM : pHStM}
    (hbk : pHBInv rem' hL hM) :
    pHFrame rem' hL hL hM hM :=
  ⟨hbk, rfl, rfl, rfl, rfl, le_rfl⟩

private theorem lookup_regSess_bind {α β : Type} {rem' : ℕ} {hL : pHStL} {hM : pHStM}
    {R : α → β → Prop} (hbk : pHBInv (rem' + 1) hL hM)
    (htH : (tL.isSome && decide (t = pTH)) = false) (Ik : Pt)
    (fL : ((BitVec 256 × ℕ) × pHStL) →
      OracleComp (unifSpec + multiSessSpec (keySlotSpec (BitVec 256))) α)
    (fM : (BitVec 256 × pHStM) → (ℕ × pHStM) → TComp (FSMultiSpec pSS pRS Pt pMsg pCt) β)
    (hf : ∀ sIdx kM hL' hM₀ hM', pHFrame rem' hL hL' hM hM' → sIdx < hM'.sessions.length →
      UnifCoupled (Pt := Pt) (ℓ := ℓ) R
        (simulateQ pKS (fL ((ks sIdx, sIdx), hL'))) (fM (kM, hM₀) (sIdx, hM'))) :
    UnifCoupled (Pt := Pt) (ℓ := ℓ) R
      (simulateQ pKS ((allocSlot M_sess Ik).run hL >>= fL))
      ((lookupMultiF (SS := pSS) (RS := pRS) (M := pMsg) Ik).run hM >>= fun x =>
        (regSessMulti Ik).run x.2 >>= fun y => fM x y) := by
  have hlkL := hbk.htblL_lk htH Ik
  have hlkM := hbk.htblM_lk htH Ik
  by_cases hmem : Ik ∈ hL.loc.sessions
  · have hmemM : Ik ∈ hM.sessions := by rwa [hbk.hsess]
    simp only [hmem, ↓reduceIte] at hlkL
    rw [decide_eq_true hmemM, Option.isSome_iff_exists] at hlkM
    rcases hlkM with ⟨kM, hkM⟩
    simp only [allocSlot, regSessSlot, lookupMultiF, regSessMulti, hlkL, hkM, hmem, hmemM,
      ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hbk.hsess]
    refine hf (hL.loc.sessions.idxOf Ik) kM hL hM hM
      (HookFrame.refl (hbk.mono_rem (Nat.le_succ rem'))) ?_
    rw [hbk.hsess]
    exact List.idxOf_lt_length_of_mem hmem
  · have hmemM : Ik ∉ hM.sessions := by rwa [hbk.hsess]
    simp only [hmem, ↓reduceIte] at hlkL
    have hkM_none : hM.table.lookup Ik = none := by simpa [hmemM] using hlkM
    have hsIdx_lt : hL.loc.sessions.length < M_sess := by
      have := hbk.hlen
      omega
    have hused_f : hL.usedSlot hL.loc.sessions.length = false := by simp [hbk.hused]
    simp only [allocSlot, regSessSlot, lookupMultiF, regSessMulti, hlkL, hkM_none,
      StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_lift, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc]
    rw [sampleOrSlot_run_pos M_sess hL.loc.sessions.length hL hsIdx_lt hused_f]
    simp only [bind_assoc, pure_bind]
    rw [simulateQ_keySlotFixedImpl_query_inr]
    simp only [hmem, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
    refine UnifCoupled.sampleT_dummy_loc fun kM => ?_
    simp only [hbk.hsess, hmem, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
      pure_bind]
    exact hf hL.loc.sessions.length kM _ _ _
      ⟨by simpa [hbk.hsess] using hbk.append_new hmem kM, rfl, rfl, rfl, rfl, by simp [hbk.hsess]⟩
      (by simp [hbk.hsess])

private theorem root_regSessOpt_bind {α β : Type} {ep rem' : ℕ} {hL : pHStL} {hM : pHStM}
    {R : α → β → Prop} (hbk : pHBInv (rem' + 1) hL hM)
    (hempty : ep = t → (tL.isSome && decide (t = pTH)) = true → hL.loc.sessions = [])
    (Ik : Pt) (σ : RootKey)
    (fL : ((RootKey × BitVec 256 × Option ℕ) × pHStL) →
      OracleComp (unifSpec + multiSessSpec (keySlotSpec (BitVec 256))) α)
    (fM : ((RootKey × BitVec 256 × Option Pt) × pHStM) → (Option ℕ × pHStM) →
      TComp (FSMultiSpec pSS pRS Pt pMsg pCt) β)
    (hf_t : ep = t → ∀ sIdx σ' kM sidM hL' hM₀ hM', pHFrame rem' hL hL' hM hM' →
      sIdx < hM'.sessions.length →
      UnifCoupled (Pt := Pt) (ℓ := ℓ) R
        (simulateQ pKS (fL ((σ', ks sIdx, some sIdx), hL')))
        (fM ((σ', kM, sidM), hM₀) (some sIdx, hM')))
    (hf_ne : ep ≠ t → ∀ σ' k,
      UnifCoupled (Pt := Pt) (ℓ := ℓ) R
        (simulateQ pKS (fL ((σ', k, none), hL)))
        (fM ((σ', k, none), hM) (none, hM))) :
    UnifCoupled (Pt := Pt) (ℓ := ℓ) R
      (simulateQ pKS ((rootSlotL (rootPRNG C.F encPt) pMo M_sess ep Ik σ).run hL >>= fL))
      ((rootFSMulti (SS := pSS) (RS := pRS) (M := pMsg)
        (rootPRNG C.F encPt) pMo ep Ik σ).run hM >>= fun x =>
        (regSessOptMulti x.1.2.2).run x.2 >>= fun y => fM x y) := by
  by_cases hgt : (pMo).tStar < ep
  · have hne : ep ≠ t := by
      dsimp [Mode.tStar] at hgt
      omega
    simp only [rootSlotL, rootFSMulti, hgt, ↓reduceIte, regSessOptMulti, StateT.run_pure, pure_bind]
    exact hf_ne hne _ _
  · by_cases heq : ep = (pMo).tStar
    · have hep : ep = t := heq
      rcases hep.symm with rfl
      by_cases htH : (tL.isSome && decide (t = pTH)) = true
      · have hsessL : hL.loc.sessions = [] := hempty rfl htH
        have hsessM : hM.sessions = [] := by rw [hbk.hsess, hsessL]
        have hM0 : 0 < M_sess := by
          have := hbk.hlen
          rw [hsessL] at this
          simp at this
          omega
        have hused0 : hL.usedSlot 0 = false := by simp [hbk.hused, hsessL]
        simp only [rootSlotL, rootFSMulti, show (pMo).tStar = t from rfl, lt_irrefl, ↓reduceIte,
          htH, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_pure, pure_bind,
          bind_assoc]
        rw [simulateQ_keySlotFixedImpl_sampleT]
        refine UnifCoupled.sampleT_same.bind fun Ir _ hIr => ?_
        subst hIr
        simp only [regSessSlot, hsessL, List.length_nil, StateT.run_bind, StateT.run_get,
          StateT.run_modify, StateT.run_lift, StateT.run_pure, pure_bind, bind_assoc]
        rw [sampleOrSlot_run_pos M_sess 0 hL hM0 hused0]
        simp only [bind_assoc, pure_bind]
        rw [simulateQ_keySlotFixedImpl_query_inr]
        simp only [hsessL, List.not_mem_nil, ↓reduceIte, List.nil_append, List.length_nil,
          StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        refine UnifCoupled.sampleT_dummy_loc fun kM => ?_
        simp only [regSessOptMulti, regSessMulti, hsessM, map_eq_bind_pure_comp, StateT.run_bind,
          StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, List.not_mem_nil,
          List.nil_append, List.length_nil, ↓reduceIte, Function.comp_apply]
        refine hf_t rfl 0 ((rootPRNG C.F encPt).up σ Ir).1 kM (some Ir) _ _ _
          ⟨⟨rfl, List.nodup_singleton Ir, ?_,
            usedSlot_update_inv (fun i => by simpa [hsessL] using hbk.hused i),
            (fun htH' => by
              rw [htH] at htH'
              exact Bool.noConfusion htH'),
            (fun htH' => by
              rw [htH] at htH'
              exact Bool.noConfusion htH')⟩, rfl, rfl, rfl, rfl, by simp [hsessM]⟩ (by simp)
        have := hbk.hlen
        rw [hsessL] at this
        simp at this ⊢
        omega
      · have htH_f : (tL.isSome && decide (t = pTH)) = false := Bool.eq_false_iff.mpr htH
        simp only [rootSlotL, rootFSMulti, show (pMo).tStar = t from rfl, lt_irrefl, ↓reduceIte,
          htH_f, Bool.false_eq_true, regSessOptMulti, map_eq_bind_pure_comp,
          StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc, Function.comp_apply]
        exact lookup_regSess_bind hbk htH_f Ik _ _ fun sIdx kM hL' hM₀ hM' hf hsIdx =>
          hf_t rfl sIdx ((rootPRNG C.F encPt).up σ Ik).1 kM (some Ik) hL' hM₀ hM' hf hsIdx
    · have hne : ep ≠ t := heq
      by_cases htH : (tL.isSome && decide (ep = pTH)) = true
      · simp only [rootSlotL, rootFSMulti, hgt, heq, ↓reduceIte, htH, StateT.run_bind,
          StateT.run_lift, StateT.run_pure, pure_bind, bind_assoc, regSessOptMulti]
        rw [simulateQ_keySlotFixedImpl_sampleT]
        refine UnifCoupled.sampleT_same.bind fun Ir _ hIr => ?_
        subst hIr
        exact hf_ne hne _ _
      · have htH_f : (tL.isSome && decide (ep = pTH)) = false := Bool.eq_false_iff.mpr htH
        simp only [rootSlotL, rootFSMulti, hgt, heq, htH_f, Bool.false_eq_true, ↓reduceIte,
          regSessOptMulti, StateT.run_pure, pure_bind]
        exact hf_ne hne _ _

private theorem init_coupled3 (lam : Pt) (q : ℕ) (hM : q + 1 ≤ M_sess) :
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    let st0 := (fun (_ : ℕ) => false, tbl0)
    let phase1₀ := healedBy (none : Option ℕ) (2 + Δcka) t
    CoupledP true
      (fun (rL : Option (pSlotVP × pSlotVP) × pHStL)
           (r₀ r₁ : pESM × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) =>
        (∃ vA vB, rL.1 = some (vA, vB) ∧
          SPM phase1₀ q { g := { st := partyPair (vA, vB), b := false }, h := rL.2 } r₀.1 tbl0 tbl0) ∧
        r₁.1 = r₀.1 ∧ r₀.2 = st0 ∧ r₁.2 = st0)
      (simulateQ pKS ((initSlotLocal (dhScheme Dh) (rootPRNG C.F encPt) pFS lam pMo M_sess).run {}))
      (pMRun false (initFSMultiRaw (dhScheme Dh) (rootPRNG C.F encPt) pFS lam pMo false) tbl0)
      (pMRun true (initFSMultiRaw (dhScheme Dh) (rootPRNG C.F encPt) pFS lam pMo false) tbl0) := by
  intro tbl0 st0 phase1₀
  suffices hU : UnifCoupled (Pt := Pt) (ℓ := ℓ)
      (fun (rL : Option (pSlotVP × pSlotVP) × pHStL) (esM : pESM) =>
        ∃ vA vB, rL.1 = some (vA, vB) ∧
          SPM phase1₀ q { g := { st := partyPair (vA, vB), b := false }, h := rL.2 } esM tbl0 tbl0)
      (simulateQ pKS ((initSlotLocal (dhScheme Dh) (rootPRNG C.F encPt) pFS lam pMo M_sess).run {}))
      (initFSMultiRaw (dhScheme Dh) (rootPRNG C.F encPt) pFS lam pMo false) by
    exact hU true _ _ st0 st0
  have hbk0 : pHBInv (q + 1) ({} : pHStL) ({} : pHStM) :=
    ⟨rfl, List.nodup_nil, by simpa using hM, fun _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  simp only [initSlotLocal, initFSMultiRaw, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    pure_bind, bind_assoc]
  rw [simulateQ_keySlotFixedImpl_sampleT]
  refine UnifCoupled.sampleT_same.bind fun kr _ hkr => ?_
  subst hkr
  rw [simulateQ_keySlotFixedImpl_sampleT]
  refine UnifCoupled.sampleT_same.bind fun kc _ hkc => ?_
  subst hkc
  refine root_regSessOpt_bind hbk0 (fun _ _ => rfl) lam ((rootPRNG C.F encPt).init kr) _ _ ?_ ?_
  · intro ht0 sIdx σ' kM _ hL' _ hM' ⟨hbk', hcL, hcM, hbM, hlfM, _⟩ hsIdx_lt
    subst ht0
    simp only [simulateQ_pure]
    refine UnifCoupled.pure ⟨_, _, rfl,
      { habL := rfl
        habM := rfl
        hwinL := rfl
        hbL := rfl
        herase := rfl
        htrans_ep := fun _ h => (nomatch h)
        hlf := fun _ => hlfM
        hhealed := id
        hbk := hbk'
        hp := fun P => by
          cases P with
          | A =>
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ep => ?_⟩
            by_cases hep : ep = 0
            · subst hep
              refine ⟨le_rfl, rfl, ?_⟩
              simp only [↓reduceIte]
              exact ⟨sIdx, rfl, rfl, hsIdx_lt⟩
            · simp [partyPair, mkParties, VRR, hep]
          | B => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, hsIdx_lt, rfl, le_rfl⟩, fun _ => rfl⟩
        hcache := ⟨fun _ hlt => by simp [partyPair, mkParties, Party.senderOf] at hlt,
          fun _ => by simp [CacheEntryR, hcL, hcM]⟩
        hbook :=
          { out := fun _ _ => ⟨by simp [hbM], rfl, fun _ => rfl⟩
            in_ := fun i _ => by
              dsimp only [rsAt, partyPair, mkParties]
              rw [show (hM'.book i).getD {} = {} by simp [hbM]]
              simp only [show Party.receiverOf 0 = .A from rfl, ↓reduceIte]
              have hrs : (if sIdx = i then (pFS).initReceiver (ks sIdx)
                  else (pFS).initReceiver (ks i)) = (pFS).initReceiver (ks i) := by
                split_ifs with hsi
                · rw [hsi]
                · rfl
              rw [hrs]
              exact ⟨(pFS).initSender (ks i), activeSessInv_init C ℓ encT idOf phase1₀ (ks i) (bs i),
                fun _ => rfl, fun
                  | .A, _, hv => nomatch hv
                  | .B, _, hv => by
                    simp only [Option.some.injEq, Prod.mk.injEq] at hv
                    exact hv.2 ▸ hv.1⟩ } }⟩
  · intro ht0 σ' k
    simp only [simulateQ_pure]
    refine UnifCoupled.pure ⟨_, _, rfl,
      { habL := rfl
        habM := rfl
        hwinL := rfl
        hbL := rfl
        herase := rfl
        htrans_ep := fun _ h => (nomatch h)
        hlf := fun _ => rfl
        hhealed := id
        hbk := hbk0.mono_rem (Nat.le_succ q)
        hp := fun P => by
          cases P with
          | A =>
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ep => ?_⟩
            by_cases hep : ep = 0
            · subst hep
              exact ⟨le_rfl, rfl, by simp [ht0, partyPair, mkParties]⟩
            · simp [partyPair, mkParties, VRR, hep]
          | B => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        hcache := ⟨fun _ _ => rfl, fun _ => rfl⟩
        hbook := ⟨fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, fun _ hi => by simp at hi⟩ }⟩

private theorem startRecv_coupled3 {ep rem' tcurS : ℕ}
    (ctxL : pCtxL) (ctxM : pCtxM) (P : Party) {hL : pHStL} {hM : pHStM}
    (hbk : pHBInv (rem' + 1) hL hM)
    (hce : CacheEntryR t hM.sessions.length ks tcurS ep (hL.loc.cache ep) (hM.cache ep))
    (γ : pCka) (σ : RootKey) (Tn : Pt) :
    let Post : Option (Option (pCka × RootKey × (pRS × Option ℕ))) × pHStL →
        Option (Option (pCka × RootKey × (pRS ⊕ ℕ))) × pHStM → Prop :=
      fun rL rM =>
        pHFrame rem' hL rL.2 hM rM.2 ∧
        ((tL.isSome && decide (t = pTH)) = true → rM.2.sessions = hM.sessions) ∧
        ((rL.1 = none ∧ rM.1 = none ∧ rL.2 = hL ∧ rM.2 = hM) ∨
         (rL.1 = some none ∧ rM.1 = some none ∧ rL.2 = hL ∧ rM.2 = hM) ∨
         (ep = t ∧ ∃ γ' σ' sIdx,
            rL.1 = some (some (γ', σ', ((pFS).initReceiver (ks sIdx), some sIdx))) ∧
            rM.1 = some (some (γ', σ', .inr sIdx)) ∧ sIdx < rM.2.sessions.length) ∨
         (ep ≠ t ∧ ∃ γ' σ' k,
            rL.1 = some (some (γ', σ', ((pFS).initReceiver k, none))) ∧
            rM.1 = some (some (γ', σ', .inl ((pFS).initReceiver k))) ∧ rL.2 = hL ∧ rM.2 = hM))
    UnifCoupled (Pt := Pt) (ℓ := ℓ) Post
      (simulateQ pKS (((pHkL).startRecv ctxL P ep γ σ Tn).run hL))
      (((pHkM false).startRecv ctxM P ep γ σ Tn).run hM) := by
  intro Post
  have hbk' := hbk.mono_rem (Nat.le_succ rem')
  dsimp only [hooksSlotLocal, hooksFSMulti]
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmiss :
      UnifCoupled (Pt := Pt) (ℓ := ℓ) Post
        (simulateQ pKS
          ((if (pMo).auth && decide (ep = (pMo).tStar) then
              if tL.isSome && decide ((pMo).tStar = pTH) then pure none
              else do
                let kk := (dhScheme Dh).receive γ Tn
                let (k', idx) ← allocSlot M_sess kk.2
                pure (some (some (kk.1, ((rootPRNG C.F encPt).up σ kk.2).1,
                  ((pFS).initReceiver k', some idx))))
            else pure (some none) :
            SlotHM Pt RootKey (BitVec 256) Pt _).run hL))
        ((if (pMo).auth && decide (ep = (pMo).tStar) then
            if tL.isSome && decide ((pMo).tStar = pTH) then pure none
            else do
              let kk := (dhScheme Dh).receive γ Tn
              let _ ← lookupMultiF (SS := pSS) (RS := pRS) (M := pMsg) kk.2
              let sIdx ← regSessMulti kk.2
              pure (some (some (kk.1, ((rootPRNG C.F encPt).up σ kk.2).1,
                (Sum.inr sIdx : pRS ⊕ ℕ))))
          else pure (some none) :
          HM (FSMultiSpec pSS pRS Pt pMsg pCt) pHStM _).run hM) := by
    by_cases hep : ep = t
    · rcases hep.symm with rfl
      by_cases htH : (tL.isSome && decide (t = pTH)) = true
      · simp only [Bool.true_and, decide_true, Bool.false_eq_true, ↓reduceIte, htH,
          StateT.run_pure, simulateQ_pure]
        exact UnifCoupled.pure ⟨HookFrame.refl hbk', fun _ => rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · have htH_f : (tL.isSome && decide (t = pTH)) = false := Bool.eq_false_iff.mpr htH
        let kk := (dhScheme Dh).receive γ Tn
        simp only [Bool.true_and, decide_true, Bool.false_eq_true, ↓reduceIte, htH_f,
          StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc]
        refine lookup_regSess_bind hbk htH_f kk.2 _ _ fun sIdx kM hL' _ hM' hf hsIdx => ?_
        simp only [simulateQ_pure]
        exact UnifCoupled.pure ⟨hf, fun h => by
            rw [htH_f] at h
            exact Bool.noConfusion h,
          Or.inr (Or.inr (Or.inl ⟨rfl, kk.1, ((rootPRNG C.F encPt).up σ kk.2).1, sIdx,
            rfl, rfl, hsIdx⟩))⟩
    · simp only [hep, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        StateT.run_pure, simulateQ_pure]
      exact UnifCoupled.pure ⟨HookFrame.refl hbk', fun _ => rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  cases hcL : hL.loc.cache ep with
  | none =>
    rw [hcL] at hce
    simp only [CacheEntryR] at hce
    rw [hce]
    exact hmiss
  | some entry =>
    rcases entry with ⟨Tc, σc, k, idx?⟩
    rw [hcL] at hce
    dsimp only [CacheEntryR] at hce
    by_cases hep : ep = t
    · simp only [hep, ↓reduceIte] at hce
      rcases hce with ⟨_, sIdx, kM, rfl, rfl, hsIdx_lt, hcM⟩
      rw [show hM.cache ep = some (Tc, σc, kM, some sIdx) from hep.symm ▸ hcM]
      by_cases hT : Tc = Tn
      · simp only [hT, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact UnifCoupled.pure ⟨HookFrame.refl hbk', fun _ => rfl,
          Or.inr (Or.inr (Or.inl ⟨hep, ((dhScheme Dh).receive γ Tn).1, σc, sIdx, rfl, rfl, hsIdx_lt⟩))⟩
      · simp only [hT, ↓reduceIte]
        exact hmiss
    · simp only [hep, ↓reduceIte] at hce
      rcases hce with ⟨rfl, hcM⟩
      rw [hcM]
      by_cases hT : Tc = Tn
      · simp only [hT, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact UnifCoupled.pure ⟨HookFrame.refl hbk', fun _ => rfl,
          Or.inr (Or.inr (Or.inr ⟨hep, ((dhScheme Dh).receive γ Tn).1, σc, k, rfl, rfl, rfl, rfl⟩))⟩
      · simp only [hT, ↓reduceIte]
        exact hmiss

private theorem startSend_coupled {ep rem' : ℕ} (la : Bool) (ctxL : pCtxL) (ctxM : pCtxM)
    (P : Party) {hL : pHStL} {hM : pHStM} (hbk : pHBInv (rem' + 1) hL hM)
    (hempty : ep = t → (tL.isSome && decide (t = pTH)) = true → hL.loc.sessions = [])
    (γ : pCka) (σ : RootKey) (r : Option (BitVec 256)) :
    let Post : Option (pCka × Pt × RootKey × (pSS × Option ℕ)) × pHStL →
        Option (pCka × Pt × RootKey × (pSS ⊕ ℕ)) × pHStM → Prop :=
      fun rL rM =>
        ∃ coins : BitVec 256,
          let cc := (dhScheme Dh).send γ coins
          if ep = t then
            ∃ sIdx σ' kM hL₁ hM₁, pHFrame rem' hL hL₁ hM hM₁ ∧
              sIdx < hM₁.sessions.length ∧
              rL = (some (cc.1, cc.2.1, σ', ((pFS).initSender (ks sIdx), some sIdx)),
                { hL₁ with loc := { hL₁.loc with
                    cache := Function.update hL₁.loc.cache t
                      (some (cc.2.1, σ', ks sIdx, some sIdx)) } }) ∧
              rM = (some (cc.1, cc.2.1, σ', .inr sIdx),
                { hM₁ with
                  cache := Function.update hM₁.cache t (some (cc.2.1, σ', kM, some sIdx)) })
          else
            ∃ σ' k,
              rL = (some (cc.1, cc.2.1, σ', ((pFS).initSender k, none)),
                { hL with loc := { hL.loc with
                    cache := Function.update hL.loc.cache ep (some (cc.2.1, σ', k, none)) } }) ∧
              rM = (some (cc.1, cc.2.1, σ', .inl ((pFS).initSender k)),
                { hM with cache := Function.update hM.cache ep (some (cc.2.1, σ', k, none)) })
    UnifCoupled (Pt := Pt) (ℓ := ℓ) Post
      (simulateQ pKS (((pHkL).startSend ctxL P ep γ σ r).run hL))
      (((pHkM la).startSend ctxM P ep γ σ r).run hM) := by
  intro Post
  have hsome : ∀ coins : BitVec 256,
      UnifCoupled (Pt := Pt) (ℓ := ℓ) Post
        (simulateQ pKS (((pHkL).startSend ctxL P ep γ σ (some coins)).run hL))
        (((pHkM la).startSend ctxM P ep γ σ (some coins)).run hM) := fun coins => by
    simp only [hooksSlotLocal, hooksFSMulti, StateT.run_bind, StateT.run_modify, StateT.run_pure,
      pure_bind, bind_assoc]
    refine root_regSessOpt_bind hbk hempty ((dhScheme Dh).send γ coins).2.2 σ _ _ ?_ ?_
    · intro hep sIdx σ' kM _ hL₁ _ hM₁ hf hsIdx
      rcases hep.symm with rfl
      simp only [simulateQ_pure]
      exact UnifCoupled.pure ⟨coins, by
        simp only [↓reduceIte]
        exact ⟨sIdx, σ', kM, hL₁, hM₁, hf, hsIdx, rfl, rfl⟩⟩
    · intro hne σ' k
      simp only [simulateQ_pure]
      exact UnifCoupled.pure ⟨coins, by
        simp only [hne, ↓reduceIte]
        exact ⟨σ', k, rfl, rfl⟩⟩
  cases r with
  | some c => exact hsome c
  | none =>
    simp only [hooksSlotLocal, hooksFSMulti, StateT.run_bind, StateT.run_lift, StateT.run_pure,
      pure_bind, bind_assoc]
    rw [simulateQ_keySlotFixedImpl_sampleT]
    refine UnifCoupled.sampleT_same.bind fun c _ hc => ?_
    subst hc
    simpa only [hooksSlotLocal, hooksFSMulti, StateT.run_bind, StateT.run_pure, pure_bind,
      bind_assoc] using hsome c

/-! ### 6. `StepPost`, `corrEPaper`, `fsRecv_inr_eval`, and `transmitE` Couplings -/

private def StepPost {R : Type} (phase1 : Bool) (rem : ℕ) (rL : R × pESL)
    (r₀ r₁ : (R × pESM) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) : Prop :=
  rL.2.abort = true ∨
  (phase1 = true ∧ (r₁.1.2.abort || r₁.1.2.g.win) = true ∧ r₁.1.2.h.lfWin = true) ∨
  (r₀.1.1 = rL.1 ∧ (phase1 = true → r₁.1.1 = rL.1 ∧ r₁.1.2 = r₀.1.2) ∧
    r₀.2.1 = (fun _ => false) ∧ (phase1 = true → r₁.2.1 = fun _ => false) ∧
    EpochQepInv qep rL.2.g ∧
    ((rL.2.g.win = true ∧ r₀.1.2.g.win = true ∧ rL.2.abort = false ∧ r₀.1.2.abort = false ∧
        eraseSt rL.2.g = eraseSt r₀.1.2.g) ∨
      SPM phase1 rem rL.2 r₀.1.2 r₀.2.2 r₁.2.2))

local notation "SPP" =>
  StepPost (ℓ := ℓ) (C := C) (encT := encT) (idOf := idOf)
    (Δcka := Δcka) (qep := qep) (M_sess := M_sess) (t := t) (tL := tL) (ks := ks) (bs := bs)

private theorem stepPost_eq {R : Type} {phase1 : Bool} {rem : ℕ}
    {vL vM : R} {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ} {gQep : pCtxL}
    (hqep : EpochQepInv qep gQep)
    (hsync : SPM phase1 rem esL esM tblM tblL)
    (hv : vM = vL := by rfl) (hg : esL.g.epoch = gQep.epoch := by rfl) :
    SPP phase1 rem (vL, esL) ((vM, esM), (fun _ => false, tblM)) ((vM, esM), (fun _ => false, tblL)) :=
  Or.inr (Or.inr ⟨hv, fun _ => ⟨hv, rfl⟩, rfl, fun _ => rfl, fun Q => by
    rw [hg]
    exact hqep Q, Or.inr hsync⟩)

private theorem corrEOpt_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS' : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] (shift? : Option ℕ)
    (hk : Hooks tspec H Γ T Sig SS RS M E CCoins Γ' Sig' SS' RS')
    (pol : Policy) (P : Party) (es : EState (VP Γ' T Sig' SS' RS') M (Header T × E) H) :
    (corrEOpt shift? hk pol P).run es =
      if es.abort || es.g.win || !es.g.corrAllowedPaper P then pure (none, es)
      else
        let s₁ := afterCorrOpt shift? es.g P
        if pol.leakDoom es.g s₁ || pol.corrDoom es.g P then pure (none, { es with abort := true })
        else
          (liftH (hk.reveal es.g P (es.g.st P))).run es >>= fun p =>
            match p.1 with
            | none => pure (none, { p.2 with abort := true })
            | some rp => pure (some rp, { p.2 with g := s₁ }) := by
  have hdef : (corrEOpt shift? hk pol P).run es =
      ((do
        let s₁ := afterCorrOpt shift? es.g P
        if es.abort || es.g.win || !es.g.corrAllowedPaper P then return none
        if pol.leakDoom es.g s₁ || pol.corrDoom es.g P then
          abortE
          return none
        match ← liftH (hk.reveal es.g P (es.g.st P)) with
        | none =>
          abortE
          return none
        | some rp =>
          modify fun es => { es with g := s₁ }
          return some rp :
        StateT (EState (VP Γ' T Sig' SS' RS') M (Header T × E) H) (TComp tspec)
          (Option (PartyState Γ T Sig SS RS))).run es) := by
    cases shift?
    all_goals unfold corrEOpt corrEPaper corrEShiftedPaper afterCorrOpt
    all_goals rw [StateT.run_bind, StateT.run_get, pure_bind]
    all_goals rfl
  rw [hdef]
  by_cases h1 : (es.abort || es.g.win || !es.g.corrAllowedPaper P) = true
  · simp [h1, StateT.run_pure]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : (pol.leakDoom es.g (afterCorrOpt shift? es.g P) || pol.corrDoom es.g P) = true
    · simp [h3, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
    · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftH_run_eq]
      refine bind_congr fun ⟨out, _⟩ => ?_
      cases out
      all_goals simp [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]

private theorem corrEPaper_coupled (shift? : Option ℕ)
    (hshift : ∀ l, shift? = some l → l < t) {phase1 : Bool} {rem : ℕ}
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true) (P : Party)
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    ∃ phase1' : Bool, (phase1' = true → phase1 = true) ∧
      CoupledP phase1' (SPP phase1' rem)
        (simulateQ pKS ((corrEOpt shift? pHkL pPol P).run esL))
        (pMRun false ((corrEOpt shift? (pHkM false) pPol P).run esM) tblM)
        (pMRun phase1 ((corrEOpt shift? (pHkM phase1) pPol P).run esM) tblL) := by
  rw [corrEOpt_run, corrEOpt_run, corrEOpt_run]
  have hca_eq : esL.g.corrAllowedPaper P = esM.g.corrAllowedPaper P :=
    eraseSt_corrAllowedPaper hsync.herase P
  simp only [hsync.habL, hsync.habM, hsync.hwinL, hsync.hwinM, Bool.false_or]
  by_cases hca : esL.g.corrAllowedPaper P = true
  · have hcaM := hca_eq.symm.trans hca
    simp only [hca, hcaM, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have herase1 := eraseSt_afterCorrOpt shift? hsync.herase P
    have hdoom_eq :
        (Policy.leakDoom pPol esL.g (afterCorrOpt shift? esL.g P) || Policy.corrDoom pPol esL.g P) =
        (Policy.leakDoom pPol esM.g (afterCorrOpt shift? esM.g P) || Policy.corrDoom pPol esM.g P) := by
      rw [eraseSt_leakDoom hsync.herase herase1 pPol, eraseSt_corrDoom hsync.herase pPol P]
    by_cases hdoom :
        (Policy.leakDoom pPol esL.g (afterCorrOpt shift? esL.g P) ||
          Policy.corrDoom pPol esL.g P) = true
    · simp only [hdoom, hdoom_eq.symm.trans hdoom, ↓reduceIte, StateT.run_pure, simulateQ_pure]
      exact ⟨phase1, id, CoupledP.pure (Or.inl rfl)⟩
    · simp only [Bool.not_eq_true] at hdoom
      simp only [hdoom, hdoom_eq.symm.trans hdoom, Bool.false_eq_true, ↓reduceIte]
      let phase1_out := healedBy (afterCorrOpt shift? esL.g P).tL (2 + Δcka) t
      have hph : phase1_out = true → phase1 = true := fun hp => by
        cases hph0 : phase1 with
        | true => rfl
        | false =>
          rw [hph0] at hheal
          dsimp only [phase1_out] at hp
          rw [healedBy_afterCorrOpt_false_of_false shift? P hheal] at hp
          cases hp
      refine ⟨phase1_out, hph, ?_⟩
      have hvRt_L : (esL.g.st P).vR t = none := by
        cases hP : (esL.g.st P).vR t with
        | none => rfl
        | some _ =>
          have hv := (hsync.hp P).hvR t
          rw [hP] at hv
          have hP_rec := (not_sendsIn_iff_receiverOf P t).mp hv.2.1
          have hle_ep : t ≤ esL.g.epoch P := (hsync.hp P).htcurL ▸ hv.1
          have hlt : ltOpt tL (esL.g.epoch P) = true := by
            cases tL with
            | none => rfl
            | some l =>
              simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at hvg
              simp only [ltOpt, decide_eq_true_eq]
              omega
          have hcd_f := (Bool.or_eq_false_iff.mp hdoom).2
          simp only [Mode.policy, Policy.corrDoom, hP_rec, beq_self_eq_true, ↓reduceIte] at hcd_f
          rw [← hP_rec, hlt] at hcd_f
          cases hcd_f
      have hvRt_M : (esM.g.st P).vR t = none := by
        have hv := (hsync.hp P).hvR t
        rwa [hvRt_L] at hv
      have hrealParty_eq : ∀ (vS : Option pSS) (fM : ℕ → Option pRS),
          (∀ ep r, (esM.g.st P).vR ep = some (.inl r) → fM ep = some r) →
          (∀ ep, (esM.g.st P).vR ep = none → fM ep = none) →
          some (realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root vS fM) =
          some (realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root vS
            (fun ep => ((esL.g.st P).vR ep).map Prod.fst)) := fun vS fM h_inl h_none => by
        have hpP := hsync.hp P
        refine congrArg some ?_
        dsimp only [realParty]
        rw [hpP.hidM.trans hpP.hidL.symm, hpP.hroot, hpP.hγ, hpP.hckaMsg, hpP.htcurM]
        congr 1
        funext ep
        have hv := hpP.hvR ep
        by_cases hep : ep = t
        · rcases hep.symm with rfl
          rw [hvRt_L, h_none t hvRt_M]
          rfl
        · cases hP : (esL.g.st P).vR ep with
          | none =>
            rw [hP] at hv
            rw [h_none ep hv]
            rfl
          | some ro =>
            rw [hP] at hv
            simp only [VRR, hep, ↓reduceIte] at hv
            rw [h_inl ep ro.1 hv.2.2.2]
            rfl
      have hpL := afterCorrOpt_props shift? esL.g P
      have hpM := afterCorrOpt_props shift? esM.g P
      have hqep' : EpochQepInv qep (afterCorrOpt shift? esL.g P) := fun Q => by
        rw [hpL.2.2.2.1]
        exact hqep Q
      have hsync_ac := hsync.with_g_same_st (tblL' := tblL) (Nat.le_succ rem) hph (fun _ => rfl)
        herase1 hpL.1 hpM.1 (hpL.2.1.trans hsync.hwinL) (hpL.2.2.1.trans hsync.hbL)
        hpL.2.2.2.1 hpL.2.2.2.2 id
      have hvS_sync := (hsync.hp P).hvS
      cases hvSL : (esL.g.st P).vS with
      | none =>
        rw [hvSL] at hvS_sync
        dsimp only [VSR] at hvS_sync
        simp only [hooksSlotLocal, hooksFSMulti, liftH_run_eq, hvSL, hvS_sync, hvRt_M,
          Option.map_none, StateT.run_bind, StateT.run_pure, pure_bind, Bool.false_eq_true,
          ↓reduceIte, simulateQ_pure]
        exact CoupledP.pure (stepPost_eq hqep' hsync_ac
          (hrealParty_eq none _ (fun _ _ h => by simp [h]) (fun _ h => by simp [h])))
      | some so =>
        rcases so with ⟨ss, (_ | sIdx)⟩
        · rw [hvSL] at hvS_sync
          dsimp only [VSR] at hvS_sync
          simp only [hooksSlotLocal, hooksFSMulti, liftH_run_eq, hvSL, hvS_sync, hvRt_M,
            Option.map_some, StateT.run_bind, StateT.run_pure, pure_bind, Bool.false_eq_true,
            ↓reduceIte, simulateQ_pure]
          exact CoupledP.pure (stepPost_eq hqep' hsync_ac
            (hrealParty_eq (some ss) _ (fun _ _ h => by simp [h]) (fun _ h => by simp [h])))
        · rw [hvSL] at hvS_sync
          dsimp only [VSR] at hvS_sync
          rcases hvS_sync with ⟨hvSM, hsIdx_lt, _, hle⟩
          have hph_f : phase1_out = false := by
            rw [(hsync.hp P).htcurL] at hle
            exact healedBy_afterCorrOpt_false shift? esL.g P Δcka t hshift hle
          rw [hph_f] at hsync_ac ⊢
          rcases hsync.hbook.in_ sIdx hsIdx_lt with ⟨ss_sIdx, hinv_sIdx, hss1, hss2⟩
          have hss_eq : ss_sIdx = ss := hss2 P ss hvSL
          subst hss_eq
          have hinv_f := activeSessInv_mono_phase (phase1' := false) (sL' := tblM sIdx) C ℓ encT idOf
            (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hinv_sIdx
          rcases activeSessInv_corruptSender C ℓ encT idOf hinv_f with ⟨sM', hcs_eval, hinv'⟩
          let bk_opt := some { (esM.h.book sIdx).getD {} with sCorr := true }
          simp only [hooksSlotLocal, hooksFSMulti, liftH_run_eq, hvSL, hvSM, StateT.run_bind,
            StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure, bind_assoc,
            Bool.false_eq_true, ↓reduceIte, Option.map_some]
          rw [liftFSMulti_corruptSender_eval C encT idOf sIdx esM.h tblM hcs_eval]
          simp only [hvRt_M, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            simulateQ_pure, pure_bind, Bool.false_eq_true, ↓reduceIte]
          exact CoupledP.pure_false (stepPost_eq (tblL := Function.update tblL sIdx sM') hqep'
            { hsync_ac with
              hbk := hsync_ac.hbk.with_eq
              hcache := hsync_ac.hcache.mono
              hbook := hsync_ac.hbook.update_slot (bkOpt := bk_opt) (sM' := sM') (sL' := sM')
                hsIdx_lt (hsIdx_in := ⟨ss_sIdx, by
                  rw [hpL.1]
                  exact activeSessInv_false_set_sL hinv',
                  by simpa [hpL.1] using hss1, by simpa [hpL.1] using hss2⟩) }
            (hrealParty_eq (some ss_sIdx) _ (fun _ _ h => by simp [h]) (fun _ h => by simp [h])))
  · simp only [Bool.not_eq_true] at hca
    simp only [hca, hca_eq.symm.trans hca, Bool.not_false, ↓reduceIte, StateT.run_pure,
      simulateQ_pure]
    exact ⟨phase1, id, CoupledP.pure (stepPost_eq hqep (hsync.mono_rem (Nat.le_succ rem)))⟩

private theorem hdr_ct_beq_eq (x y : Header Pt × pCt) :
    @BEq.beq _ (@instBEqProd (Header Pt) pCt inferInstance instBEqOfDecidableEq) x y =
      (x == y) := by
  rw [hdr_ct_beq_eq_decide, hdr_ct_beq_eq_decide]

private theorem fsRecv_inr_eval {phase1 : Bool}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (ctxM : pCtxM) (P : Party) (hheal : healedBy ctxM.tL (2 + Δcka) t = phase1)
    (hM : pHStM) (tblM tblL : ℕ → SessHSt Pt ℓ) (rsLoc : pRS) (sIdx : ℕ) (ssLoc : pSS)
    (hdr : Header Pt) (e : pCt) (recM : Option (Record pMsg (Header Pt × pCt)))
    (hinv : pASI phase1 (ks sIdx) ssLoc rsLoc ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)) :
    let recOut := (pFS).receive rsLoc hdr e
    let Out : Prop :=
      (phase1 = true ∧ ∃ sL',
        pMRun true (((pHkM true).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM) tblL =
          pPure (none, { hM with lfWin := true }) (Function.update tblL sIdx sL')) ∨
      (∃ (bkOpt : Option (FSMultiBook Pt pCt)) (sM' sL' : SessHSt Pt ℓ),
        let hM' : pHStM := { hM with book := Function.update hM.book sIdx bkOpt }
        pMRun false (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM) tblM =
          pPure (some (recOut.map fun (_, i, m) => (.inr sIdx, i, m)), hM')
            (Function.update tblM sIdx sM') ∧
        (phase1 = true →
          pMRun true (((pHkM true).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM) tblL =
            pPure (some (recOut.map fun (_, i, m) => (.inr sIdx, i, m)), hM')
              (Function.update tblL sIdx sL')) ∧
        pASI phase1 (ks sIdx) ssLoc
          (match recOut with
           | none => rsLoc
           | some (r', _, _) => r')
          (bkOpt.getD {}) sM' sL')
    Out := by
  intro recOut Out
  have hpre : ∃ (bk₁ : Option (FSMultiBook Pt pCt)) (sM₁ : SessHSt Pt ℓ),
      let hM₁ : pHStM := { hM with book := Function.update hM.book sIdx bk₁ }
      (((bk₁.getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isNone &&
        !(healedBy ctxM.tL (2 + Δcka) t) && !(bk₁.getD {}).sCorr) = false ∧
      (phase1 = true → bk₁ = hM.book sIdx ∧ sM₁ = tblM sIdx) ∧
      pASI phase1 (ks sIdx) ssLoc rsLoc (bk₁.getD {}) sM₁ (tblL sIdx) ∧
      pMRun false (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM) tblM =
      pMRun false (((pHkM false).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM₁)
        (Function.update tblM sIdx sM₁) := by
    by_cases hcond :
        ((((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isNone &&
          !(healedBy ctxM.tL (2 + Δcka) t) && !((hM.book sIdx).getD {}).sCorr) = false
    · exact ⟨hM.book sIdx, tblM sIdx, hcond, fun _ => ⟨rfl, rfl⟩, hinv, by
        simp [Function.update_eq_self]⟩
    · simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true',
        Option.isNone_iff_eq_none] at hcond
      rcases hcond with ⟨⟨hmatch, hhf⟩, hsc⟩
      have hpf : phase1 = false := by rw [← hheal, hhf]
      subst hpf
      rcases activeSessInv_corruptSender C ℓ encT idOf hinv with ⟨sM₁, hcs_eval, hinv₁⟩
      refine ⟨some { (hM.book sIdx).getD {} with sCorr := true }, sM₁, by simp,
        fun h => Bool.noConfusion h, activeSessInv_false_set_sL hinv₁, ?_⟩
      dsimp only [hooksFSMulti]
      rw [StateT.run_bind, StateT.run_get, StateT.run_bind, StateT.run_get]
      simp only [pure_bind, hdr_ct_beq_eq, hmatch, hhf, hsc, Function.update_self,
        Option.getD_some, Option.isNone_none, Option.isSome_none, Bool.not_false, Bool.not_true,
        Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
      rw [liftFSMulti_corruptSender_eval C encT idOf sIdx hM tblM hcs_eval]
      simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_bind,
        simulateQ_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hpre with ⟨bk₁, sM₁, hcond1', hp1_eq, hinv₁, hpre_eq⟩
  let hM₁ : pHStM := { hM with book := Function.update hM.book sIdx bk₁ }
  let tblM₁ := Function.update tblM sIdx sM₁
  have hbk1 : hM₁.book sIdx = bk₁ := Function.update_self sIdx bk₁ hM.book
  have hp1_hM : phase1 = true → hM₁ = hM := fun hp => by
    simp [hM₁, (hp1_eq hp).1, Function.update_eq_self]
  let matched := (bk₁.getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))
  let q := if matched.isSome
    then deliverQuery (SenderState := pSS) (ReceiverState := pRS) (Message := pMsg) hdr e
    else injectQuery (SenderState := pSS) (ReceiverState := pRS) (Message := pMsg) hdr e
  let liftRun (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) := pMRun la ((liftFSMulti sIdx q).run hM₁) tbl
  have hstep_m : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) {res : ReceiveResult pMsg}
      {s' : SessHSt Pt ℓ},
      liftRun la tbl = pPure (some res, hM₁) (Function.update tbl sIdx s') →
      (∀ i, res ≠ .accepted i none) →
      pMRun la (((pHkM la).fsRecv ctxM P t (.inr sIdx) hdr e recM).run hM₁) tbl =
      match res with
      | .rejected => pPure (some none, hM₁) (Function.update tbl sIdx s')
      | .accepted i (some m') =>
        if la && matched.isNone && !(bk₁.getD {}).sCorr && (bk₁.getD {}).fsCount < i then
          pPure (none, { hM₁ with lfWin := true }) (Function.update tbl sIdx s')
        else
          let bk' : FSMultiBook Pt pCt :=
            { bk₁.getD {} with
              fsTrans := (bk₁.getD {}).fsTrans.filter (·.1 != (matched.map (·.1)).getD i) }
          pPure (some (some (.inr sIdx, i, m')),
            { hM₁ with book := Function.update hM₁.book sIdx (some bk') })
            (Function.update tbl sIdx s')
      | .accepted _ none => pPure (some none, hM₁) (Function.update tbl sIdx s') := by
    intro la tbl res s' hres hmo
    dsimp only [hooksFSMulti]
    rw [StateT.run_bind, StateT.run_get]
    simp only [pure_bind, hdr_ct_beq_eq, hbk1, hcond1', Bool.false_eq_true, ↓reduceIte,
      Bool.not_true]
    rcases Bool.eq_false_or_eq_true matched.isSome with hm | hm
    all_goals
      simp only [liftRun, q, matched] at hres
      simp only [matched, hm, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hres]
      cases res with
      | rejected => simp [StateT.run_pure, simulateQ_pure]
      | accepted i mo =>
        cases mo with
        | none => exact absurd rfl (hmo i)
        | some m' =>
          simp only [pure_bind, StateT.run_bind, StateT.run_get, StateT.run_modify,
            StateT.run_pure, simulateQ_pure, hbk1]
          split_ifs
          all_goals simp [hbk1, matched]
  have hfin_none : ∀ (sM' sL' : SessHSt Pt ℓ), recOut = none →
      liftRun false tblM₁ = pPure (some .rejected, hM₁) (Function.update tblM₁ sIdx sM') →
      (phase1 = true → liftRun true tblL = pPure (some .rejected, hM₁) (Function.update tblL sIdx sL')) →
      pASI phase1 (ks sIdx) ssLoc rsLoc (bk₁.getD {}) sM' sL' → Out := fun sM' sL' hrec hq0 hq1 hinv' =>
    Or.inr ⟨bk₁, sM', sL',
      hpre_eq.trans (by
        have h := hstep_m false tblM₁ hq0 (fun _ h => by cases h)
        rw [hrec, Option.map_none]
        simpa only [tblM₁, Function.update_idem] using h),
      fun hp => by
        rw [hrec, Option.map_none]
        change pMRun true _ tblL = pPure (some none, hM₁) _
        rw [← hp1_hM hp]
        exact hstep_m true tblL (hq1 hp) (fun _ h => by cases h),
      by simpa [hrec] using hinv'⟩
  have hfin_some : ∀ (rsLoc' : pRS) (idxOut : ℕ) (pmOut : pMsg) (sM' sL' : SessHSt Pt ℓ)
      (p : LibsignalMsgPublicPart), pmOut.1 = p → recOut = some (rsLoc', idxOut, pmOut) →
      liftRun false tblM₁ =
        pPure (some (withPub p (.accepted idxOut (some pmOut.2))), hM₁) (Function.update tblM₁ sIdx sM') →
      (phase1 = true → liftRun true tblL =
        pPure (some (withPub p (.accepted idxOut (some pmOut.2))), hM₁) (Function.update tblL sIdx sL')) →
      (phase1 = true → (true && matched.isNone && !(bk₁.getD {}).sCorr &&
        (bk₁.getD {}).fsCount < idxOut) = false) →
      pASI phase1 (ks sIdx) ssLoc rsLoc'
        { bk₁.getD {} with
          fsTrans := (bk₁.getD {}).fsTrans.filter (·.1 != (matched.map (·.1)).getD idxOut) }
        sM' sL' → Out := fun rsLoc' idxOut pmOut sM' sL' p hpm1 hrec hq0 hq1 hnlf hinv' => by
    have hpm_eq : (p, pmOut.2) = pmOut := Prod.ext hpm1.symm rfl
    let bk' : FSMultiBook Pt pCt :=
      { bk₁.getD {} with
        fsTrans := (bk₁.getD {}).fsTrans.filter (·.1 != (matched.map (·.1)).getD idxOut) }
    refine Or.inr ⟨some bk', sM', sL',
      hpre_eq.trans (by
        have h := hstep_m false tblM₁ (res := .accepted idxOut (some pmOut))
          (by simpa only [withPub, Option.map_some, hpm_eq] using hq0) fun _ h => by cases h
        rw [hrec, Option.map_some]
        simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hM₁, tblM₁, bk',
          Function.update_idem] using h),
      fun hp => by
        have h := hstep_m true tblL (res := .accepted idxOut (some pmOut))
          (by simpa only [withPub, Option.map_some, hpm_eq] using hq1 hp) fun _ h => by cases h
        rw [hrec, Option.map_some, ← hp1_hM hp]
        simpa only [hnlf hp, Bool.false_eq_true, ↓reduceIte, hM₁, bk', Function.update_idem] using h,
      by simpa [hrec, bk'] using hinv'⟩
  cases hmatch : matched with
  | some mEntry =>
    rcases activeSessInv_deliver C hD signalRoundTripShort_proto ℓ (hrt_and_len_check ℓ hℓ).2
      encT idOf hinv₁ hdr e hmatch with ⟨p, hpub, hdeliv⟩
    have hdel_q : ∀ la tbl (r : ReceiveResult (Plain ℓ)) s',
        (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
          (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
          ((hdr, p), e)).run (tbl sIdx) = Pure.pure (some r, s') →
        liftRun la tbl = pPure (some (withPub p r), hM₁) (Function.update tbl sIdx s') :=
      fun la tbl r s' hd => by
        have h := liftFSMulti_deliver_some_eval C encT idOf la sIdx hdr e p hpub hM₁ tbl hd
        dsimp only [Option.map] at h
        simpa [liftRun, q, hmatch] using h
    rcases hrec : (pFS).receive rsLoc hdr e with _ | ⟨rsLoc', idxOut, pmOut⟩
    · rw [hrec] at hdeliv
      rcases hdeliv with ⟨sM', sL', hdelM, hdelL_fn, hinv'⟩
      exact hfin_none sM' sL' hrec
        (hdel_q false tblM₁ .rejected sM' (by simpa [tblM₁, Function.update_self] using hdelM))
        (fun hp => hdel_q true tblL .rejected sL' (hdelL_fn hp)) hinv'
    · rw [hrec] at hdeliv
      rcases hdeliv with ⟨_, sM', sL', hdelM, hdelL_fn, hpm1, hinv'⟩
      exact hfin_some rsLoc' idxOut pmOut sM' sL' p hpm1 hrec
        (hdel_q false tblM₁ _ _ (by simpa [tblM₁, Function.update_self] using hdelM))
        (fun hp => hdel_q true tblL _ _ (hdelL_fn hp))
        (fun _ => by simp [hmatch]) (by simpa [hmatch] using hinv')
  | none =>
    cases hpub : lPubOf protoSignalCodec e.2 with
    | none =>
      exact hfin_none sM₁ (tblL sIdx) (by
          dsimp only [recOut]
          rw [lFS_receive_eq, hpub])
        (by
          simpa [liftRun, q, hmatch, tblM₁, Function.update_idem, Function.update_eq_self] using
            liftFSMulti_inject_none_eval C encT idOf false sIdx hdr e hpub hM₁ tblM₁)
        (fun _ => by
          simpa [liftRun, q, hmatch, Function.update_eq_self] using
            liftFSMulti_inject_none_eval C encT idOf true sIdx hdr e hpub hM₁ tblL) hinv₁
    | some p =>
      have hinj_q : ∀ la tbl (r : ReceiveResult (Plain ℓ)) s',
          (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
            (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
            ((hdr, p), e)).run (tbl sIdx) = Pure.pure (some r, s') →
          liftRun la tbl = pPure (some (withPub p r), hM₁) (Function.update tbl sIdx s') :=
        fun la tbl r s' hi => by
          have h := liftFSMulti_inject_some_eval C encT idOf la sIdx hdr e p hpub hM₁ tbl hi
          dsimp only [Option.map] at h
          simpa [liftRun, q, hmatch] using h
      cases phase1 with
      | false =>
        have hsc1 : (bk₁.getD {}).sCorr = true := by
          have hm1 : (bk₁.getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none := hmatch
          simpa only [hm1, Option.isNone_none, hheal, Bool.not_false, Bool.true_and,
            Bool.not_eq_false'] using hcond1'
        have hinj := activeSessInv_inject_phase2 C ℓ encT idOf hinv₁ hsc1 hdr e hmatch p hpub
        rcases hrec : (pFS).receive rsLoc hdr e with _ | ⟨rsLoc', idxOut, pmOut⟩
        · rw [hrec] at hinj
          rcases hinj with ⟨sM₂, hinjM, hinv₂⟩
          exact hfin_none sM₂ sM₂ hrec
            (hinj_q false tblM₁ .rejected sM₂ (by simpa [tblM₁, Function.update_self] using hinjM))
            (fun h => Bool.noConfusion h) (activeSessInv_false_set_sL hinv₂)
        · rw [hrec] at hinj
          rcases hinj with ⟨sM₂, hinjM, hpm1, hinv₂⟩
          exact hfin_some rsLoc' idxOut pmOut sM₂ sM₂ p hpm1 hrec
            (hinj_q false tblM₁ _ _ (by simpa [tblM₁, Function.update_self] using hinjM))
            (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
            (by simpa [hmatch] using activeSessInv_false_set_sL hinv₂)
      | true =>
        rcases activeSessInv_inject_phase1 C ℓ encT idOf hinv₁ hdr e hmatch p hpub with
          ⟨msg, sL', hsc_f, hcnt_lt, hinjL⟩ | hinj2
        · refine Or.inl ⟨rfl, sL', ?_⟩
          have hstep := hstep_m true tblL (res := .accepted e.1 (some (p, msg)))
            (by simpa only [q, matched, hmatch, withPub, Option.map_some] using
              hinj_q true tblL _ _ hinjL)
            fun _ h => by cases h
          simp only [hmatch, hsc_f, hcnt_lt, Option.isNone_none, Bool.not_false,
            Bool.true_and, decide_true, ↓reduceIte] at hstep
          rw [← hp1_hM rfl]
          exact hstep
        · rcases hrec : (pFS).receive rsLoc hdr e with _ | ⟨rsLoc', idxOut, pmOut⟩
          · rw [hrec] at hinj2
            rcases hinj2 with ⟨sM', sL', hinjM, hinjL, hinv'⟩
            exact hfin_none sM' sL' hrec
              (hinj_q false tblM₁ .rejected sM' (by simpa [tblM₁, Function.update_self] using hinjM))
              (fun _ => hinj_q true tblL .rejected sL' hinjL) hinv'
          · rw [hrec] at hinj2
            rcases hinj2 with ⟨sM', sL', hinjM, hinjL, hcnt_le, hpm1, hinv'⟩
            exact hfin_some rsLoc' idxOut pmOut sM' sL' p hpm1 hrec
              (hinj_q false tblM₁ _ _ (by simpa [tblM₁, Function.update_self] using hinjM))
              (fun _ => hinj_q true tblL _ _ hinjL)
              (fun _ => by
                cases hsc : (bk₁.getD {}).sCorr with
                | true => simp
                | false =>
                  have := hcnt_le hsc
                  simp only [hmatch, Option.isNone_none, Bool.not_false, Bool.and_true,
                    Bool.true_and, decide_eq_false_iff_not]
                  omega)
              (by simpa [hmatch] using hinv')

private theorem transmitE_coupled {phase1 : Bool} {rem : ℕ} (hℓ : ℓ < 10 ^ 6)
    (qry : Party × pMsg × Option (BitVec 256)) (hshort : qry.2.1.1.shortB = true)
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    ∃ phase1' : Bool, (phase1' = true → phase1 = true) ∧
      CoupledP phase1' (SPP phase1' rem)
        (simulateQ pKS ((transmitE pHkL (2 + Δcka) qep pPol qry).run esL))
        (pMRun false ((transmitE (pHkM false) (2 + Δcka) qep pPol qry).run esM) tblM)
        (pMRun phase1 ((transmitE (pHkM phase1) (2 + Δcka) qep pPol qry).run esM) tblL) := by
  rcases qry with ⟨P, m, r⟩
  dsimp only at hshort
  unfold transmitE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habL, hsync.habM,
    hsync.hwinL, hsync.hwinM, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hep_sync := eraseSt_epMgmt_sync hsync.herase (2 + Δcka) qep P r.isSome
  cases hepL : esL.g.epMgmt (2 + Δcka) qep P r.isSome with
  | none =>
    rw [hepL, Option.map_none] at hep_sync
    simp only [Option.map_eq_none_iff.mp hep_sync.symm, StateT.run_pure, simulateQ_pure]
    exact ⟨phase1, id, CoupledP.pure (stepPost_eq hqep (hsync.mono_rem (Nat.le_succ rem)))⟩
  | some s₁L =>
    rw [hepL, Option.map_some] at hep_sync
    rcases Option.map_eq_some_iff.mp hep_sync.symm with ⟨s₁M, hepM, herase1'⟩
    have herase1 : eraseSt s₁L = eraseSt s₁M := herase1'.symm
    simp only [hepM]
    have hdoom_eq := eraseSt_leakDoom hsync.herase herase1 pPol
    by_cases hdoom : Policy.leakDoom pPol esL.g s₁L = true
    · simp only [hdoom, hdoom_eq.symm.trans hdoom, ↓reduceIte, abortE, StateT.run_bind,
        StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]
      exact ⟨phase1, id, CoupledP.pure (Or.inl rfl)⟩
    · simp only [Bool.not_eq_true] at hdoom
      simp only [hdoom, hdoom_eq.symm.trans hdoom, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hs₁_stL, hs₁_wL, hs₁_bL, hs₁_trL, hs₁_heal⟩ := epMgmt_props hepL
      have hs₁_stM := epMgmt_st_eq hepM
      let phase1_out := healedBy s₁L.tL (2 + Δcka) t
      have hph : phase1_out = true → phase1 = true := fun hp => by
        cases hph0 : phase1 with
        | true => rfl
        | false =>
          rw [hph0] at hheal
          dsimp only [phase1_out] at hp
          rw [hs₁_heal t hheal] at hp
          cases hp
      refine ⟨phase1_out, hph, ?_⟩
      have hfs_send : ∀ {ep_fs sIdx : ℕ} {ssLoc : pSS} {rsLoc : pRS} (hM : pHStM),
          t ≤ s₁L.epoch P →
          pASI phase1 (ks sIdx) ssLoc rsLoc ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx) →
          ∀ (hdr : Header Pt),
          let o := (pFS).send ssLoc hdr m
          ∃ (bk' : FSMultiBook Pt pCt) (sM' sL' : SessHSt Pt ℓ),
            pMRun false (((pHkM false).fsSend s₁M P ep_fs (.inr sIdx) hdr m none).run hM) tblM =
              pPure (some (.inr sIdx, o.2), { hM with book := Function.update hM.book sIdx (some bk') })
                (Function.update tblM sIdx sM') ∧
            (phase1_out = true →
              pMRun true (((pHkM true).fsSend s₁M P ep_fs (.inr sIdx) hdr m none).run hM) tblL =
                pPure (some (.inr sIdx, o.2), { hM with book := Function.update hM.book sIdx (some bk') })
                  (Function.update tblL sIdx sL')) ∧
            pASI phase1_out (ks sIdx) o.1 rsLoc bk' sM' sL' := by
        intro ep_fs sIdx ssLoc rsLoc hM hle_t hinv hdr o
        have hsafe : phase1_out = true → s₁M.safeCh (2 + Δcka) P = true := fun hp1 => by
          rw [← eraseSt_safeCh herase1 (2 + Δcka) P]
          cases hs : s₁L.safeCh (2 + Δcka) P with
          | true => rfl
          | false =>
            unfold GameState.safeCh at hs
            cases htL : s₁L.tL with
            | none => simp [htL, healedBy] at hs
            | some l =>
              dsimp only [phase1_out] at hp1
              rw [htL] at hs hp1
              simp only [healedBy, decide_eq_false_iff_not, decide_eq_true_eq] at hs hp1
              omega
        have hstep : ∀ (la : Bool) (hM₀ : pHStM) (tbl : ℕ → SessHSt Pt ℓ) {ct : pCt} {s' : SessHSt Pt ℓ},
            (!(s₁M.safeCh (2 + Δcka) P) && !((hM₀.book sIdx).getD {}).sCorr) = false →
            (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
              (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
              (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, m.1), m.2)).run (tbl sIdx) =
              Pure.pure (some ct, s') →
            let bk₀ := (hM₀.book sIdx).getD {}
            let bk' : FSMultiBook Pt pCt :=
              { bk₀ with fsCount := bk₀.fsCount + 1, fsTrans := (bk₀.fsCount + 1, hdr, ct) :: bk₀.fsTrans }
            pMRun la (((pHkM la).fsSend s₁M P ep_fs (.inr sIdx) hdr m none).run hM₀) tbl =
              pPure (some (.inr sIdx, ct), { hM₀ with book := Function.update hM₀.book sIdx (some bk') })
                (Function.update tbl sIdx s') := fun la hM₀ tbl _ _ hcond htx => by
          dsimp only [hooksFSMulti]
          rw [StateT.run_bind, StateT.run_get]
          simp only [pure_bind, hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
            StateT.run_bind, simulateQ_bind]
          rw [liftFSMulti_transmit_eval C encT idOf la sIdx hdr m hM₀ tbl htx]
          simp [StateT.run_modify, StateT.run_pure, simulateQ_pure]
        have hinv_out := activeSessInv_mono_phase (sL' := tblL sIdx) C ℓ encT idOf hph
          (fun _ => rfl) hinv
        have hpre : ∃ (bk₁ : Option (FSMultiBook Pt pCt)) (sM₁ : SessHSt Pt ℓ),
            let hM₁ : pHStM := { hM with book := Function.update hM.book sIdx bk₁ }
            (!(s₁M.safeCh (2 + Δcka) P) && !(bk₁.getD {}).sCorr) = false ∧
            (phase1_out = true → bk₁ = hM.book sIdx ∧ sM₁ = tblM sIdx) ∧
            pASI phase1_out (ks sIdx) ssLoc rsLoc (bk₁.getD {}) sM₁ (tblL sIdx) ∧
            pMRun false (((pHkM false).fsSend s₁M P ep_fs (.inr sIdx) hdr m none).run hM) tblM =
            pMRun false (((pHkM false).fsSend s₁M P ep_fs (.inr sIdx) hdr m none).run hM₁)
              (Function.update tblM sIdx sM₁) := by
          by_cases hcond : (!(s₁M.safeCh (2 + Δcka) P) && !((hM.book sIdx).getD {}).sCorr) = true
          · cases hpo : phase1_out with
            | true => simp [hsafe hpo] at hcond
            | false =>
              rw [hpo] at hinv_out
              rcases activeSessInv_corruptSender C ℓ encT idOf hinv_out with ⟨sM₁, hcs_eval, hinv₁⟩
              refine ⟨some { (hM.book sIdx).getD {} with sCorr := true }, sM₁, by simp,
                fun h => Bool.noConfusion h, activeSessInv_false_set_sL hinv₁, ?_⟩
              dsimp only [hooksFSMulti]
              rw [StateT.run_bind, StateT.run_get, StateT.run_bind, StateT.run_get]
              simp only [pure_bind, hcond, ↓reduceIte, Bool.false_eq_true, StateT.run_bind,
                simulateQ_bind, Function.update_self, Option.getD_some, Bool.not_true, Bool.and_false]
              rw [liftFSMulti_corruptSender_eval C encT idOf sIdx hM tblM hcs_eval]
              simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure,
                simulateQ_bind, simulateQ_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          · exact ⟨hM.book sIdx, tblM sIdx, Bool.eq_false_iff.mpr hcond, fun _ => ⟨rfl, rfl⟩,
              hinv_out, by simp [Function.update_eq_self]⟩
        rcases hpre with ⟨bk₁, sM₁, hcond1, hp1_eq, hinv₁, hpre_eq⟩
        let hM₁ : pHStM := { hM with book := Function.update hM.book sIdx bk₁ }
        let tblM₁ := Function.update tblM sIdx sM₁
        rcases activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2
          encT idOf hinv₁ hdr m hshort with ⟨sM', sL', htxM, htxL_fn, hinv_tx⟩
        let bk' : FSMultiBook Pt pCt :=
          { bk₁.getD {} with
            fsCount := (bk₁.getD {}).fsCount + 1
            fsTrans := ((bk₁.getD {}).fsCount + 1, hdr, o.2) :: (bk₁.getD {}).fsTrans }
        have h0 : pMRun false (((pHkM false).fsSend s₁M P ep_fs (.inr sIdx) hdr m none).run hM) tblM =
            pPure (some (.inr sIdx, o.2), { hM with book := Function.update hM.book sIdx (some bk') })
              (Function.update tblM sIdx sM') :=
          hpre_eq.trans (by
            have h := hstep false hM₁ tblM₁ (by simpa [hM₁, Function.update_self] using hcond1)
              (by simpa [tblM₁, Function.update_self] using htxM)
            dsimp only [hM₁, tblM₁, bk'] at h ⊢
            simpa only [Function.update_self, Function.update_idem] using h)
        refine ⟨bk', sM', sL', h0, fun hp => ?_, hinv_tx⟩
        rcases hp1_eq hp with ⟨hbk_eq, _⟩
        rw [hbk_eq] at hcond1
        simpa only [bk', hbk_eq] using hstep true hM tblL hcond1 (htxL_fn hp)
      let recGoal (stL' : pSlotVP) (stM' : pMultiVP) (hL' : pHStL) (hM' : pHStM)
          (tblM' : ℕ → SessHSt Pt ℓ) (ct : Header Pt × pCt)
          (m₂ : ProbComp ((Option (Header Pt × pCt) × pESM) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ)))) :
          Prop :=
        let gL' := s₁L.record (2 + Δcka) P stL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, ct⟩ false
        let gM' := s₁M.record (2 + Δcka) P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false
        CoupledP phase1_out (SPP phase1_out rem) (Pure.pure (some ct, { esL with g := gL', h := hL' }))
          (pPure (some ct, { esM with g := gM', h := hM' }) tblM') m₂
      have hrec : ∀ {stL' : pSlotVP} {stM' : pMultiVP} {hL' : pHStL} {hM' : pHStM}
          {tblM' tblL' : ℕ → SessHSt Pt ℓ} {ct : Header Pt × pCt} {m₂},
          (∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q) → s₁L.epoch P = ct.1.1 →
          PartySync t hM'.sessions.length P (s₁L.epoch P) stL' stM' →
          esM.h.sessions.length ≤ hM'.sessions.length → hM'.lfWin = esM.h.lfWin →
          pHBInv rem hL' hM' → pCInv (Function.update esL.g.st P stL') hL' hM' →
          pBookInv phase1_out (Function.update esL.g.st P stL') hM' tblM' tblL' →
          (phase1_out = true → m₂ = pPure (some ct, { esM with
            g := s₁M.record (2 + Δcka) P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false
            h := hM' }) tblL') →
          recGoal stL' stM' hL' hM' tblM' ct m₂ :=
        fun hs₁_ep_other hct_ep hP hsess_le hlfM hbk' hcache' hbook' hm2 =>
        CoupledP.of_pure hm2 (stepPost_eq (epochQepInv_epMgmt hqep hepL)
          { habL := hsync.habL
            habM := hsync.habM
            hwinL := hs₁_wL.trans hsync.hwinL
            hbL := hs₁_bL.trans hsync.hbL
            herase := by
              rw [congrFun (eraseSt_epoch herase1).symm P, congrFun (eraseSt_idx herase1).symm P]
              exact eraseSt_record herase1 (2 + Δcka) P _ _ _ false
            htrans_ep := fun r hr => by
              dsimp only [GameState.record] at hr ⊢
              rcases List.mem_cons.mp hr with rfl | hr_old
              · exact hct_ep
              · exact hsync.htrans_ep r (hs₁_trL ▸ hr_old)
            hlf := fun hp => by
              rw [hlfM]
              exact hsync.hlf (hph hp)
            hhealed := fun hp => by simpa [GameState.record] using hp
            hp := by
              dsimp only [GameState.record]
              rw [hs₁_stL, hs₁_stM]
              exact partySync_update hsync.hp hsess_le hs₁_ep_other hP
            hbk := hbk'
            hcache := by simpa [GameState.record, hs₁_stL] using hcache'
            hbook := by simpa [GameState.record, hs₁_stL] using hbook' })
      have hrec_noslot : ∀ {stL' : pSlotVP} {stM' : pMultiVP} {hL' : pHStL} {hM' : pHStM}
          {ct : Header Pt × pCt},
          (∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q) → s₁L.epoch P = ct.1.1 →
          PartySync t hM'.sessions.length P (s₁L.epoch P) stL' stM' →
          pHBInv rem hL' hM' → pCInv (Function.update esL.g.st P stL') hL' hM' →
          (esL.g.st P).tcur ≤ stL'.tcur →
          (∀ ss sIdx, stL'.vS ≠ some (ss, some sIdx)) →
          (hsessM : hM'.sessions = esM.h.sessions := by rfl) →
          (hbookM : hM'.book = esM.h.book := by rfl) →
          (hlfM : hM'.lfWin = esM.h.lfWin := by rfl) →
          (hvR : stL'.vR = (esL.g.st P).vR := by rfl) →
          recGoal stL' stM' hL' hM' tblM ct
            (pPure (some ct, { esM with
              g := s₁M.record (2 + Δcka) P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ct⟩ false
              h := hM' }) tblL) :=
        fun hs₁_ep_other hct_ep hP hbk' hcache' htc_le hvS_none hsessM hbookM hlfM hvR =>
        have hb := (hsync.hbook.mono_phase (tblL' := tblL) hph (fun _ => rfl)).with_stL
          (fun i _ => rsAt_update_vR_eq (fun _ => by rw [hvR]) i)
          (htcur_sender_mono_update htc_le)
          (fun i _ Q ss hq => by
            by_cases hQP : Q = P
            · subst hQP
              exact absurd (by simpa [Function.update_self] using hq) (hvS_none ss i)
            · rwa [Function.update_of_ne hQP] at hq)
        hrec hs₁_ep_other hct_ep hP (by rw [hsessM]) hlfM hbk' hcache'
          ⟨fun i hi => by
            rw [hbookM]
            exact hb.out i (hsessM ▸ hi),
           fun i hi => by
            rw [hbookM]
            exact hb.in_ i (hsessM ▸ hi)⟩
          fun _ => rfl
      have hrec_slot : ∀ {sIdx : ℕ} {ssLoc : pSS} {hdr : Header Pt}
          {hL₁ : pHStL} {hM₁ : pHStM} {stL' : pSlotVP} {stM' : pMultiVP}
          {bk_sIdx : FSMultiBook Pt pCt} {sM' sL' : SessHSt Pt ℓ} {m₂},
          (∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q) → esL.g.epoch P ≤ s₁L.epoch P →
          s₁L.epoch P = hdr.1 → P = Party.senderOf t → t ≤ s₁L.epoch P →
          pHBInv rem hL₁ hM₁ → esM.h.sessions.length ≤ hM₁.sessions.length →
          sIdx < hM₁.sessions.length → hM₁.lfWin = esM.h.lfWin →
          pBookInv phase1 esL.g.st hM₁ tblM tblL →
          PartySync t hM₁.sessions.length P (s₁L.epoch P) stL' stM' →
          stL'.vS = some (((pFS).send ssLoc hdr m).1, some sIdx) →
          pCInv (Function.update esL.g.st P stL') hL₁ hM₁ →
          pASI phase1_out (ks sIdx) ((pFS).send ssLoc hdr m).1
            (pRsAt esL.g.st sIdx) bk_sIdx sM' sL' →
          let o := (pFS).send ssLoc hdr m
          (phase1_out = true → m₂ = pPure (some (hdr, o.2), { esM with
            g := s₁M.record (2 + Δcka) P stM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, (hdr, o.2)⟩ false
            h := { hM₁ with book := Function.update hM₁.book sIdx (some bk_sIdx) } })
            (Function.update tblL sIdx sL')) →
          recGoal stL' stM' hL₁ { hM₁ with book := Function.update hM₁.book sIdx (some bk_sIdx) }
            (Function.update tblM sIdx sM') (hdr, o.2) m₂ :=
        fun {sIdx ssLoc hdr hL₁ hM₁ stL' stM' bk_sIdx sM' sL' _} hs₁_ep_other hs₁_ep_mono hhdr_ep
          hPs hle_t hbk1 hsess_le hsIdx_lt hlf1 hbook1 hP hvSL' hcache1 hinv_after hm2 => by
        let o := (pFS).send ssLoc hdr m
        have hrs_eq : ∀ i, pRsAt (Function.update esL.g.st P stL') i = pRsAt esL.g.st i :=
          rsAt_update_vR_eq fun hPr => absurd (hPs.symm.trans hPr) (senderOf_ne_receiverOf t)
        have htcur_mono : (esL.g.st (Party.senderOf t)).tcur ≤
            (Function.update esL.g.st P stL' (Party.senderOf t)).tcur := by
          rw [← hPs, Function.update_self, hP.htcurL, (hsync.hp P).htcurL]
          exact hs₁_ep_mono
        exact hrec hs₁_ep_other hhdr_ep hP hsess_le hlf1 hbk1.with_eq hcache1.mono
          ((hbook1.mono_phase (tblL' := tblL) hph (fun _ => rfl)).update_slot
            hsIdx_lt (fun i _ _ => hrs_eq i) htcur_mono
            (fun i _ hi_ne Q ss hq => by
              by_cases hQP : Q = P
              · subst hQP
                simp [hvSL'] at hq
                exact absurd hq.2.symm hi_ne
              · rwa [Function.update_of_ne hQP] at hq)
            ⟨o.1, by
              rw [hrs_eq sIdx]
              exact hinv_after,
              fun hlt => by
                rw [← hPs, Function.update_self, hP.htcurL] at hlt
                omega,
              fun Q ss hq => by
                by_cases hQP : Q = P
                · subst hQP
                  simpa [hvSL'] using hq
                · rw [Function.update_of_ne hQP] at hq
                  have hv := (hsync.hp Q).hvS
                  rw [hq] at hv
                  exact absurd (hv.2.2.1.trans hPs.symm) hQP⟩)
          hm2
      unfold vSend
      simp only [hs₁_stL, hs₁_stM, (hsync.hp P).hidL, (hsync.hp P).hidM, (hsync.hp P).htcurM,
        (hsync.hp P).htcurL, (hsync.hp P).hγ, (hsync.hp P).hroot]
      by_cases hsends : P.sendsIn (esL.g.epoch P + 1) = true
      · obtain ⟨_, hs₁_ep, _⟩ := epMgmt_some_sendsIn hepL hsends
        let ep' := esL.g.epoch P + 1
        have hep'_eq : ep' = s₁L.epoch P := by rw [hs₁_ep, Function.update_self]
        have hs₁_ep_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q := fun Q hQ => by
          rw [hs₁_ep, Function.update_of_ne hQ]
        have hempty_arg : ep' = t → (tL.isSome && decide (t = pTH)) = true →
            esL.h.loc.sessions = [] := fun hep_t htH => by
          have hPs := (sendsIn_iff_senderOf P t).mp (by simpa [ep', hep_t] using hsends)
          apply hsync.hcache.htH_empty htH
          rw [← hPs, (hsync.hp P).htcurL]
          omega
        simp only [hsends, ↓reduceIte, liftH_run_eq, StateT.run_bind, simulateQ_bind, bind_assoc]
        have hss_la : (pHkM phase1).startSend s₁M P ep' (esL.g.st P).γ (esL.g.st P).root r =
            (pHkM false).startSend s₁M P ep' (esL.g.st P).γ (esL.g.st P).root r := rfl
        rw [hss_la]
        refine (startSend_coupled false s₁L s₁M P hsync.hbk hempty_arg
          (esL.g.st P).γ (esL.g.st P).root r phase1_out _ _ (fun _ => false, tblM)
          (fun _ => false, tblL)).bind ?_
        rintro rL ⟨rM0, s0⟩ ⟨rM1, s1⟩ ⟨⟨coins, hbranch⟩, rfl, rfl, rfl⟩
        dsimp only at hbranch
        let cc := (dhScheme Dh).send (esL.g.st P).γ coins
        by_cases hep_t : ep' = t
        · simp only [hep_t, ↓reduceIte] at hbranch
          rcases hbranch with ⟨sIdx, σ', kM, hL₁, hM₁, hf1, hsIdx_lt, rfl, rfl⟩
          have hPs := (sendsIn_iff_senderOf P t).mp (by simpa [ep', hep_t] using hsends)
          have htcur_lt : (esL.g.st (Party.senderOf t)).tcur < t := by
            rw [← hPs, (hsync.hp P).htcurL]
            omega
          have hs₁_ep_t : s₁L.epoch P = t := hep'_eq.symm.trans hep_t
          have hbook1 := hsync.extend_book hf1.hbookM hf1.hsess_le
          rcases hbook1.in_ sIdx hsIdx_lt with ⟨ss_i, hinv1, hss1, _⟩
          have hss_init : ss_i = (pFS).initSender (ks sIdx) := hss1 htcur_lt
          subst hss_init
          let hL₂ : pHStL :=
            { hL₁ with loc := { hL₁.loc with
                cache := Function.update hL₁.loc.cache t (some (cc.2.1, σ', ks sIdx, some sIdx)) } }
          let hM₂ : pHStM :=
            { hM₁ with cache := Function.update hM₁.cache t (some (cc.2.1, σ', kM, some sIdx)) }
          let hdr : Header Pt := (t, some cc.2.1)
          rcases hfs_send (ep_fs := t) hM₂ (by omega) hinv1 hdr with
            ⟨bk_sIdx, sM', sL', hfs0, hfs1, hinv_after⟩
          simp only [show esL.g.epoch P + 1 = t from hep_t, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure, bind_assoc]
          dsimp only [hM₂, hdr, cc] at hfs0 hfs1
          rw [hfs0]
          simp only [hooksSlotLocal, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            pure_bind, simulateQ_pure]
          let stL' : pSlotVP :=
            { esL.g.st P with
              id := P, tcur := t, γ := cc.1, curCkaMsg := some cc.2.1
              root := σ', vS := some (((pFS).send ((pFS).initSender (ks sIdx)) hdr m).1, some sIdx) }
          let stM' : pMultiVP :=
            { esM.g.st P with
              id := P, tcur := t, γ := cc.1, curCkaMsg := some cc.2.1
              root := σ', vS := some (.inr sIdx) }
          exact hrec_slot (hL₁ := hL₂) (hM₁ := hM₂) (stL' := stL') (stM' := stM')
            hs₁_ep_other (by omega) hs₁_ep_t hPs (by omega)
            hf1.hbk.with_eq hf1.hsess_le hsIdx_lt hf1.hlfM ⟨hbook1.out, hbook1.in_⟩
            ⟨rfl, rfl, hs₁_ep_t.symm, rfl, rfl, rfl, rfl, ⟨rfl, hsIdx_lt, hPs, le_rfl⟩,
              fun ep => ((hsync.hp P).hvR ep).mono hf1.hsess_le (by
                simp only [stL', (hsync.hp P).htcurL]
                omega)⟩
            rfl
            (hsync.hcache.update (ep' := t)
              (eL := some (cc.2.1, σ', ks sIdx, some sIdx))
              (eM := some (cc.2.1, σ', kM, some sIdx))
              (fun _ hlt => by
                simp only [← hPs, Function.update_self, stL'] at hlt
                omega)
              hf1.hsess_le
              (by
                simp only [← hPs, Function.update_self, (hsync.hp P).htcurL, stL']
                omega)
              (by simp [hL₂, hf1.hcacheL]) (by simp [hM₂, hf1.hcacheM])
              (by
                simp only [CacheEntryR, ↓reduceIte]
                exact ⟨by rw [← hPs, Function.update_self], sIdx, kM, rfl, rfl, hsIdx_lt, rfl⟩))
            hinv_after
            fun hp => by
              rw [hph hp, hfs1 hp]
              simp [stM', hM₂, hdr, cc]
        · simp only [hep_t, ↓reduceIte] at hbranch
          rcases hbranch with ⟨σ', kL, rfl, rfl⟩
          let hdr : Header Pt := (ep', some cc.2.1)
          let o := (pFS).send ((pFS).initSender kL) hdr m
          let stL' : pSlotVP :=
            { esL.g.st P with
              id := P, tcur := ep', γ := cc.1, curCkaMsg := some cc.2.1
              root := σ', vS := some (o.1, none) }
          let stM' : pMultiVP :=
            { esM.g.st P with
              id := P, tcur := ep', γ := cc.1, curCkaMsg := some cc.2.1
              root := σ', vS := some (.inl o.1) }
          have htc_le : (esL.g.st P).tcur ≤ stL'.tcur := by
            simp only [stL', ep', (hsync.hp P).htcurL]
            exact Nat.le_succ _
          dsimp only [hooksSlotLocal, hooksFSMulti]
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_bind, simulateQ_pure, bind_assoc]
          exact hrec_noslot (stL' := stL') (stM' := stM') (ct := (hdr, o.2))
            hs₁_ep_other hep'_eq.symm
            ⟨rfl, rfl, hep'_eq, rfl, rfl, rfl, rfl, rfl,
              fun ep => ((hsync.hp P).hvR ep).mono le_rfl htc_le⟩
            (hsync.hbk.mono_rem (Nat.le_succ rem)).with_eq
            (hsync.hcache.update (fun _ _ => rfl) le_rfl (htcur_sender_mono_update htc_le) rfl rfl
              (by simp [CacheEntryR, hep_t]))
            htc_le fun _ _ h => by simp [stL'] at h
      · simp only [Bool.not_eq_true] at hsends
        have hs₁L_eq := (epMgmt_some_not_sendsIn hepL hsends).2
        have hs₁M_eq := (epMgmt_some_not_sendsIn hepM (by
          rwa [congrFun (eraseSt_epoch hsync.herase).symm P])).2
        subst hs₁L_eq
        subst hs₁M_eq
        simp only [hsends, Bool.false_eq_true, ↓reduceIte, pure_bind]
        have hvS_sync := (hsync.hp P).hvS
        let hdr : Header Pt := ((esL.g.st P).tcur, (esL.g.st P).curCkaMsg)
        have hhdrM : ((esM.g.st P).tcur, (esM.g.st P).curCkaMsg) = hdr := by
          simp [hdr, (hsync.hp P).htcurM, (hsync.hp P).hckaMsg]
        cases hvSL : (esL.g.st P).vS with
        | none =>
          rw [hvSL] at hvS_sync
          dsimp only [VSR] at hvS_sync
          simp only [liftH_run_eq, hvSL, hvS_sync, hhdrM, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, pure_bind, simulateQ_pure]
          exact hrec_noslot (ct := (hdr, default)) (fun _ _ => rfl) (hsync.hp P).htcurL.symm
            (hsync.hp P) (hsync.hbk.mono_rem (Nat.le_succ rem))
            (by simpa [Function.update_eq_self] using hsync.hcache)
            le_rfl fun _ _ h => by
              rw [hvSL] at h
              cases h
        | some so =>
          rcases so with ⟨ss, (_ | sIdx)⟩
          · rw [hvSL] at hvS_sync
            dsimp only [VSR] at hvS_sync
            let o := (pFS).send ss hdr m
            let stL' : pSlotVP := { esL.g.st P with vS := some (o.1, none) }
            let stM' : pMultiVP := { esM.g.st P with vS := some (.inl o.1) }
            dsimp only [hooksSlotLocal, hooksFSMulti]
            simp only [liftH_run_eq, hvSL, hvS_sync, hhdrM, StateT.run_bind, StateT.run_modify,
              StateT.run_pure, pure_bind, simulateQ_pure]
            exact hrec_noslot (stL' := stL') (stM' := stM') (ct := (hdr, o.2)) (fun _ _ => rfl)
              (hsync.hp P).htcurL.symm { hsync.hp P with hvS := rfl }
              (hsync.hbk.mono_rem (Nat.le_succ rem))
              (hsync.hcache.mono (htcur_le := htcur_sender_mono_update le_rfl))
              le_rfl fun _ _ h => by simp [stL'] at h
          · rw [hvSL] at hvS_sync
            dsimp only [VSR] at hvS_sync
            rcases hvS_sync with ⟨hvSM, hsIdx_lt, hPs, hle_t⟩
            rcases hsync.hbook.in_ sIdx hsIdx_lt with ⟨ss_sIdx, hinv_sIdx, _, hss2⟩
            have hss_eq : ss_sIdx = ss := hss2 P ss hvSL
            subst hss_eq
            rcases hfs_send (ep_fs := (esM.g.st P).tcur) esM.h (by rwa [← (hsync.hp P).htcurL])
                hinv_sIdx hdr with ⟨bk_sIdx, sM', sL', hfs0, hfs1, hinv_after⟩
            let stL' : pSlotVP := { esL.g.st P with vS := some (((pFS).send ss_sIdx hdr m).1, some sIdx) }
            let stM' : pMultiVP := { esM.g.st P with vS := some (.inr sIdx) }
            simp only [liftH_run_eq, hvSL, hvSM, hhdrM, StateT.run_bind, StateT.run_pure,
              pure_bind, bind_assoc, simulateQ_bind]
            rw [hfs0]
            simp only [hooksSlotLocal, StateT.run_pure, pure_bind, simulateQ_pure]
            exact hrec_slot (stL' := stL') (stM' := stM') (fun _ _ => rfl) le_rfl
              (hsync.hp P).htcurL.symm hPs (by rwa [← (hsync.hp P).htcurL])
              (hsync.hbk.mono_rem (Nat.le_succ rem)) le_rfl hsIdx_lt rfl hsync.hbook
              { hsync.hp P with hvS := ⟨rfl, hsIdx_lt, hPs, hle_t⟩ }
              rfl (hsync.hcache.mono (htcur_le := htcur_sender_mono_update le_rfl))
              hinv_after
              fun hp => by
                rw [hph hp, hfs1 hp]
                simp [stM', hdr]

/-! ### 7. `vRecv`, `deliverE`, `injectE`, `deliverForgeE`, `challE`, and `run_coupled` -/

private abbrev wrapVRecvOut {Γv T Sv SSv RSv M : Type} (s : VP Γv T Sv SSv RSv) (ep : ℕ)
    (out : Option (Option (RSv × ℕ × M))) :
    Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M)) :=
  out.map fun r => r.map fun (rsv', i, m) =>
    ({ s with vR := Function.update s.vR ep (some rsv') }, ep, i, m)

private theorem vRecv_reuse_some_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type} [DecidableEq T]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (g : Ctx Γv T Sv SSv RSv M E) (P : Party) (s : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (rsv : RSv)
    (hguard : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = false)
    (hfresh : c.1.1 ≠ s.tcur + 1) (hvR : s.vR c.1.1 = some rsv) (h : HS) :
    (vRecv hk g P s c rec).run h =
      ((hk.fsRecv g P c.1.1 rsv c.1 c.2 rec).run h >>= fun r =>
        pure (wrapVRecvOut s c.1.1 r.1, r.2)) := by
  unfold vRecv
  simp only [hguard, hfresh, hvR, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
    pure_bind, bind_assoc]
  refine bind_congr fun ⟨out, h'⟩ => ?_
  rcases out with _ | (_ | ⟨rsv', i, m⟩)
  all_goals simp [wrapVRecvOut]

private theorem vRecv_fresh_some_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type} [DecidableEq T]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (g : Ctx Γv T Sv SSv RSv M E) (P : Party) (s : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (Tn : T)
    (hguard : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = false)
    (hfresh : c.1.1 = s.tcur + 1) (hTn : c.1.2 = some Tn) (h : HS) :
    (vRecv hk g P s c rec).run h =
      ((hk.startRecv g P c.1.1 s.γ s.root Tn).run h >>= fun r1 =>
        match r1.1 with
        | none => pure (none, r1.2)
        | some none => pure (some none, r1.2)
        | some (some (γ', σ', rsv)) =>
          ((hk.fsRecv g P c.1.1 rsv c.1 c.2 rec).run r1.2 >>= fun r2 =>
            pure (wrapVRecvOut { s with tcur := c.1.1, γ := γ', root := σ' } c.1.1 r2.1, r2.2))) := by
  unfold vRecv
  dsimp only
  rw [hguard]
  simp only [hfresh, hTn, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
    pure_bind, bind_assoc]
  refine bind_congr fun ⟨r1, h1⟩ => ?_
  rcases r1 with _ | (_ | ⟨γ', σ', rsv⟩)
  · simp [StateT.run_pure]
  · simp [StateT.run_pure]
  · simp only [Function.update_self, StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc]
    refine bind_congr fun ⟨out, h2⟩ => ?_
    rcases out with _ | (_ | ⟨rsv', i, m⟩)
    all_goals simp [wrapVRecvOut, Function.update_idem]

private def VRecvPost (phase1 : Bool) (rem : ℕ) (P : Party) (ep : ℕ)
    (esL : pESL) (esM : pESM)
    (rL : Option (Option (pSlotVP × ℕ × ℕ × pMsg)) × pHStL)
    (r₀ r₁ : (Option (Option (pMultiVP × ℕ × ℕ × pMsg)) × pHStM) ×
      ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) : Prop :=
  rL.1 = none ∨
  (phase1 = true ∧ r₁.1.1 = none ∧ r₁.1.2.lfWin = true) ∨
  (rL.1 = some none ∧ r₀.1.1 = some none ∧ (phase1 = true → r₁.1.1 = some none ∧ r₁.1.2 = r₀.1.2) ∧
    r₀.2.1 = (fun _ => false) ∧ (phase1 = true → r₁.2.1 = fun _ => false) ∧
    SPM phase1 rem { esL with h := rL.2 } { esM with h := r₀.1.2 } r₀.2.2 r₁.2.2) ∨
  (∃ stL' stM' i m,
    rL.1 = some (some (stL', ep, i, m)) ∧ r₀.1.1 = some (some (stM', ep, i, m)) ∧
    (phase1 = true → r₁.1.1 = some (some (stM', ep, i, m)) ∧ r₁.1.2 = r₀.1.2) ∧
    r₀.2.1 = (fun _ => false) ∧ (phase1 = true → r₁.2.1 = fun _ => false) ∧
    P.sendsIn ep = false ∧ ep ≤ qep + 1 ∧
    (∀ pos : Pos, pos.epoch = ep →
      SPM phase1 rem { esL with g := esL.g.accept P stL' pos, h := rL.2 }
        { esM with g := esM.g.accept P stM' pos, h := r₀.1.2 } r₀.2.2 r₁.2.2) ∧
    (ep ≠ t → SPM phase1 rem { esL with h := rL.2 } { esM with h := r₀.1.2 } r₀.2.2 r₁.2.2))

local notation "VRP" =>
  VRecvPost (ℓ := ℓ) (C := C) (encT := encT) (idOf := idOf)
    (Δcka := Δcka) (qep := qep) (M_sess := M_sess) (t := t) (tL := tL) (ks := ks) (bs := bs)

private theorem vRecv_coupled {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (P : Party) (c : Fig8C Pt)
    (recL recM : Option (Record pMsg (Fig8C Pt)))
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    CoupledP phase1 (VRP phase1 rem P c.1.1 esL esM)
      (simulateQ pKS ((vRecv pHkL esL.g P (esL.g.st P) c recL).run esL.h))
      (pMRun false ((vRecv (pHkM false) esM.g P (esM.g.st P) c recM).run esM.h) tblM)
      (pMRun phase1 ((vRecv (pHkM phase1) esM.g P (esM.g.st P) c recM).run esM.h) tblL) := by
  have hheal_M : healedBy esM.g.tL (2 + Δcka) t = phase1 := by
    rw [← eraseSt_tL hsync.herase]
    exact hheal
  have hrej_pure : CoupledP phase1 (VRP phase1 rem P c.1.1 esL esM)
      (Pure.pure (some none, esL.h)) (pPure (some none, esM.h) tblM) (pPure (some none, esM.h) tblL) :=
    CoupledP.pure (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl,
      fun _ => rfl, hsync.mono_rem (Nat.le_succ rem)⟩)))
  by_cases hgL : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = true
  · have hgM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = true := by
      simpa [(hsync.hp P).hidL, (hsync.hp P).hidM, (hsync.hp P).htcurM] using hgL
    simp only [vRecv, hgL, hgM, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact hrej_pure
  · simp only [Bool.not_eq_true] at hgL
    have hgM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false := by
      simpa [(hsync.hp P).hidL, (hsync.hp P).hidM, (hsync.hp P).htcurM] using hgL
    have ⟨hsends_id, hnot_lt⟩ := Bool.or_eq_false_iff.mp hgL
    have hsends_f : P.sendsIn c.1.1 = false := by rwa [(hsync.hp P).hidL] at hsends_id
    have hle_tcur : c.1.1 ≤ (esL.g.st P).tcur + 1 := by
      simp only [decide_eq_false_iff_not] at hnot_lt
      omega
    have hle_qep : c.1.1 ≤ qep + 1 := by
      obtain ⟨h1, h2⟩ := hqep P
      have hle_ep : c.1.1 ≤ esL.g.epoch P + 1 := by rwa [(hsync.hp P).htcurL] at hle_tcur
      by_cases heq : esL.g.epoch P = qep + 1
      · by_cases hep2 : c.1.1 = qep + 2
        · have hst := (sendsIn_of_not_sendsIn_succ P (qep + 1) (hep2 ▸ hsends_f)).1
          rw [h2 heq] at hst
          cases hst
        · omega
      · omega
    let mkSL (γ' : pCka) (σ' : RootKey) : pSlotVP :=
      { esL.g.st P with tcur := max (esL.g.st P).tcur c.1.1, γ := γ', root := σ' }
    let mkSM (γ' : pCka) (σ' : RootKey) : pMultiVP :=
      { esM.g.st P with tcur := max (esL.g.st P).tcur c.1.1, γ := γ', root := σ' }
    have haccept_post : ∀ {hL' : pHStL} {hM' : pHStM} {tblM' tblL' : ℕ → SessHSt Pt ℓ}
        {γ' : pCka} {σ' : RootKey} {rsvL' : pRS × Option ℕ} {rsvM' : pRS ⊕ ℕ}
        {idxOut : ℕ} {pmOut : pMsg},
        let stL_acc : pSlotVP :=
          { mkSL γ' σ' with vR := Function.update (mkSL γ' σ').vR c.1.1 (some rsvL') }
        let stM_acc : pMultiVP :=
          { mkSM γ' σ' with vR := Function.update (mkSM γ' σ').vR c.1.1 (some rsvM') }
        pHBInv rem hL' hM' → esM.h.sessions.length ≤ hM'.sessions.length →
        ((tL.isSome && decide (t = pTH)) = true → hM'.sessions = esM.h.sessions) →
        hL'.loc.cache = esL.h.loc.cache → hM'.cache = esM.h.cache → hM'.lfWin = esM.h.lfWin →
        VRR t hM'.sessions.length P stL_acc.tcur c.1.1 (some rsvL') (some rsvM') →
        pBookInv phase1 (Function.update esL.g.st P stL_acc) hM' tblM' tblL' →
        (c.1.1 ≠ t → SPM phase1 rem { esL with h := hL' } { esM with h := hM' } tblM' tblL') →
        VRP phase1 rem P c.1.1 esL esM
          (some (some (stL_acc, c.1.1, idxOut, pmOut)), hL')
          ((some (some (stM_acc, c.1.1, idxOut, pmOut)), hM'), (fun _ => false, tblM'))
          ((some (some (stM_acc, c.1.1, idxOut, pmOut)), hM'), (fun _ => false, tblL')) := by
      intro hL' hM' tblM' tblL' γ' σ' rsvL' rsvM' idxOut pmOut stL_acc stM_acc
        hbk' hsess_le htH_sess hcacheL hcacheM hlfM hrsv hbook' hne_spm
      refine Or.inr (Or.inr (Or.inr ⟨stL_acc, stM_acc, idxOut, pmOut,
        rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, fun _ => rfl, hsends_f, hle_qep, fun pos hpos_ep => ?_,
        hne_spm⟩))
      have hP_acc : PartySync t hM'.sessions.length P (max (esL.g.epoch P) c.1.1) stL_acc stM_acc :=
        { hidL := (hsync.hp P).hidL
          hidM := (hsync.hp P).hidM
          htcurL := by simp [stL_acc, mkSL, (hsync.hp P).htcurL]
          htcurM := rfl
          hγ := rfl
          hroot := rfl
          hckaMsg := (hsync.hp P).hckaMsg
          hvS := (hsync.hp P).hvS.mono hsess_le (Nat.le_max_left _ _)
          hvR := fun ep' => by
            dsimp only [stL_acc, stM_acc, mkSL, mkSM]
            by_cases heq : ep' = c.1.1
            · subst heq
              simpa [Function.update_self] using hrsv
            · rw [Function.update_of_ne heq, Function.update_of_ne heq]
              exact ((hsync.hp P).hvR ep').mono hsess_le (Nat.le_max_left _ _) }
      have htcur_mono :=
        htcur_sender_mono_update (t := t) (P := P) (stL' := stL_acc) (Nat.le_max_left _ _)
      exact
        { habL := hsync.habL
          habM := hsync.habM
          hwinL := hsync.hwinL
          hbL := hsync.hbL
          herase := eraseSt_accept hsync.herase P stL_acc stM_acc pos
          htrans_ep := fun r hr => hsync.htrans_ep r (List.mem_of_mem_filter hr)
          hlf := fun hp => by
            dsimp only
            rw [hlfM]
            exact hsync.hlf hp
          hhealed := hsync.hhealed
          hp := by
            dsimp only [GameState.accept, GameState.delete]
            exact partySync_update hsync.hp hsess_le (fun Q hQ => Function.update_of_ne hQ _ _)
              (by simpa [Function.update_self, hpos_ep] using hP_acc)
          hbk := hbk'
          hcache := by
            simpa [GameState.accept, GameState.delete] using
              hsync.hcache.mono (fun htH _ => by rw [← hbk'.hsess, htH_sess htH, hsync.hbk.hsess])
                hsess_le htcur_mono hcacheL hcacheM
          hbook := by simpa [GameState.accept, GameState.delete] using hbook' }
    have hcont_at_t : ∀ (hep_t : c.1.1 = t) (rsLoc : pRS) (sIdx : ℕ) (γ' : pCka) (σ' : RootKey)
        (hL₁ : pHStL) (hM₁ : pHStM) (hf1 : pHFrame rem esL.h hL₁ esM.h hM₁)
        (htH_sess1 : (tL.isSome && decide (t = pTH)) = true → hM₁.sessions = esM.h.sessions)
        (hsIdx_lt : sIdx < hM₁.sessions.length)
        (hbook1 : pBookInv phase1 esL.g.st hM₁ tblM tblL)
        (hrs_eq : ∀ i, pRsAt esL.g.st i = if sIdx = i then rsLoc else (pFS).initReceiver (ks i)),
        CoupledP phase1 (VRP phase1 rem P c.1.1 esL esM)
          (simulateQ pKS (((pHkL).fsRecv esL.g P c.1.1 (rsLoc, some sIdx) c.1 c.2 recL).run hL₁) >>=
            fun r => Pure.pure (wrapVRecvOut (mkSL γ' σ') c.1.1 r.1, r.2))
          (pMRun false (((pHkM false).fsRecv esM.g P c.1.1 (.inr sIdx) c.1 c.2 recM).run hM₁) tblM >>=
            fun r => Pure.pure ((wrapVRecvOut (mkSM γ' σ') c.1.1 r.1.1, r.1.2), r.2))
          (pMRun phase1 (((pHkM phase1).fsRecv esM.g P c.1.1 (.inr sIdx) c.1 c.2 recM).run hM₁) tblL >>=
            fun r => Pure.pure ((wrapVRecvOut (mkSM γ' σ') c.1.1 r.1.1, r.1.2), r.2)) := by
      intro hep_t rsLoc sIdx γ' σ' hL₁ hM₁ hf1 htH_sess1 hsIdx_lt hbook1 hrs_eq
      have hPr := (not_sendsIn_iff_receiverOf P t).mp (hep_t ▸ hsends_f)
      have hcur_eq : pRsAt esL.g.st sIdx = rsLoc := by simpa using hrs_eq sIdx
      rcases hbook1.in_ sIdx hsIdx_lt with ⟨ssLoc, hinv1, hss1, hss2⟩
      rw [hcur_eq] at hinv1
      rcases fsRecv_inr_eval hD hℓ esM.g P hheal_M hM₁ tblM tblL rsLoc sIdx ssLoc c.1 c.2 recM hinv1 with
        ⟨hp1, _, hlf_ev⟩ | ⟨bkOpt, sM_st, sL_st, h0_ev, h1_ev, hinv2⟩
      · subst hp1
        rw [hep_t, hlf_ev]
        simp only [pure_bind, wrapVRecvOut, Option.map_none]
        exact CoupledP.of_pure_r fun _ _ => Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · let hM' : pHStM := { hM₁ with book := Function.update hM₁.book sIdx bkOpt }
        let tblM' := Function.update tblM sIdx sM_st
        let tblL' := Function.update tblL sIdx sL_st
        have h0_ev' : pMRun false (((pHkM false).fsRecv esM.g P c.1.1 (.inr sIdx) c.1 c.2 recM).run hM₁) tblM = _ :=
          hep_t.symm ▸ h0_ev
        have h1_ev' : phase1 = true →
            pMRun true (((pHkM true).fsRecv esM.g P c.1.1 (.inr sIdx) c.1 c.2 recM).run hM₁) tblL = _ :=
          fun hp => hep_t.symm ▸ h1_ev hp
        rcases hrec : (pFS).receive rsLoc c.1 c.2 with _ | ⟨rsLoc', idxOut, pmOut⟩
        · simp only [hrec, Option.map_none] at h0_ev' h1_ev' hinv2
          rw [h0_ev']
          simp only [hooksSlotLocal, hrec, Option.map_some, Option.map_none, StateT.run_pure,
            simulateQ_pure, pure_bind, wrapVRecvOut]
          refine CoupledP.of_pure (b₂ := ((some none, hM'), (fun _ => false, tblL'))) (fun hp => by
              subst hp
              rw [h1_ev' rfl]
              simp [wrapVRecvOut, hM', tblL'])
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, fun _ => rfl,
              { hsync with
                hlf := fun hp => by
                  dsimp only [hM']
                  rw [hf1.hlfM]
                  exact hsync.hlf hp
                hp := fun Q => { hsync.hp Q with
                  hvS := (hsync.hp Q).hvS.mono hf1.hsess_le le_rfl
                  hvR := fun ep => ((hsync.hp Q).hvR ep).mono hf1.hsess_le le_rfl }
                hbk := hf1.hbk.with_eq
                hcache := hsync.hcache.mono
                  (fun htH _ => by rw [← hf1.hbk.hsess, htH_sess1 htH, hsync.hbk.hsess])
                  hf1.hsess_le le_rfl hf1.hcacheL hf1.hcacheM
                hbook := hbook1.update_slot hsIdx_lt
                  (hsIdx_in := ⟨ssLoc, hcur_eq.symm ▸ hinv2, hss1, hss2⟩) }⟩)))
        · simp only [hrec, Option.map_some] at h0_ev' h1_ev' hinv2
          rw [h0_ev']
          let stL_acc : pSlotVP :=
            { mkSL γ' σ' with vR := Function.update (mkSL γ' σ').vR c.1.1 (some (rsLoc', some sIdx)) }
          let stM_acc : pMultiVP :=
            { mkSM γ' σ' with vR := Function.update (mkSM γ' σ').vR c.1.1 (some (.inr sIdx)) }
          have htcur_s_eq : (Function.update esL.g.st P stL_acc (Party.senderOf t)).tcur =
              (esL.g.st (Party.senderOf t)).tcur := by
            rw [Function.update_of_ne (hPr ▸ senderOf_ne_receiverOf t)]
          simp only [hooksSlotLocal, hrec, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            pure_bind, simulateQ_pure, wrapVRecvOut, Option.map_some]
          refine CoupledP.of_pure (fun hp => by
              subst hp
              rw [h1_ev' rfl]
              simp [wrapVRecvOut, stM_acc, hM', tblL'])
            (haccept_post (hL' := { hL₁ with loc := { hL₁.loc with lastIdx := some sIdx } }) (hM' := hM')
              (tblM' := tblM') (tblL' := tblL') (rsvL' := (rsLoc', some sIdx)) (rsvM' := .inr sIdx)
              hf1.hbk.with_eq hf1.hsess_le htH_sess1 hf1.hcacheL hf1.hcacheM hf1.hlfM
              ⟨Nat.le_max_right _ _, hsends_f, by
                simp only [hep_t, ↓reduceIte]
                exact ⟨sIdx, rfl, rfl, hsIdx_lt⟩⟩
              (hbook1.update_slot hsIdx_lt
                (fun i _ hne => by
                  rw [rsAt_update_vR_some (stL' := stL_acc) (rs' := rsLoc') (sIdx := sIdx) hPr
                      (by simp [stL_acc, hep_t]), hrs_eq i]
                  simp [Ne.symm hne])
                (by rw [htcur_s_eq])
                (fun _ _ _ Q _ hq => by rwa [vS_update_eq (stL' := stL_acc) rfl Q] at hq)
                ⟨ssLoc, by
                  rw [rsAt_update_vR_some (stL' := stL_acc) (rs' := rsLoc') (sIdx := sIdx) hPr
                    (by simp [stL_acc, hep_t])]
                  simpa only [↓reduceIte] using hinv2,
                  fun hlt => hss1 (htcur_s_eq ▸ hlt),
                  fun Q ss hq => hss2 Q ss (by rwa [vS_update_eq (stL' := stL_acc) rfl Q] at hq)⟩)
              fun hne => absurd hep_t hne)
    have hcont_ne_t : ∀ (hep_ne : c.1.1 ≠ t) (rs : pRS) (γ' : pCka) (σ' : RootKey),
        CoupledP phase1 (VRP phase1 rem P c.1.1 esL esM)
          (simulateQ pKS (((pHkL).fsRecv esL.g P c.1.1 (rs, none) c.1 c.2 recL).run esL.h) >>=
            fun r => Pure.pure (wrapVRecvOut (mkSL γ' σ') c.1.1 r.1, r.2))
          (pMRun false (((pHkM false).fsRecv esM.g P c.1.1 (.inl rs) c.1 c.2 recM).run esM.h) tblM >>=
            fun r => Pure.pure ((wrapVRecvOut (mkSM γ' σ') c.1.1 r.1.1, r.1.2), r.2))
          (pMRun phase1 (((pHkM phase1).fsRecv esM.g P c.1.1 (.inl rs) c.1 c.2 recM).run esM.h) tblL >>=
            fun r => Pure.pure ((wrapVRecvOut (mkSM γ' σ') c.1.1 r.1.1, r.1.2), r.2)) := by
      intro hep_ne rs γ' σ'
      dsimp only [hooksSlotLocal, hooksFSMulti]
      rcases hrec : (pFS).receive rs c.1 c.2 with _ | ⟨rs', idxOut, pmOut⟩
      · simp only [hrec, Option.map_none, StateT.run_pure, simulateQ_pure, pure_bind, wrapVRecvOut]
        exact hrej_pure
      · simp only [hrec, Option.map_some, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          simulateQ_pure, pure_bind, wrapVRecvOut]
        exact CoupledP.pure (haccept_post (hL' := { esL.h with loc := { esL.h.loc with lastIdx := none } })
          (hM' := esM.h) (tblM' := tblM) (tblL' := tblL) (rsvL' := (rs', none)) (rsvM' := .inl rs')
          (hsync.hbk.mono_rem (Nat.le_succ rem)).with_eq le_rfl (fun _ => rfl) rfl rfl rfl
          ⟨Nat.le_max_right _ _, hsends_f, by simp [hep_ne]⟩
          (hsync.hbook.with_stL
            (fun i _ => rsAt_update_vR_eq (fun _ => by
              simp [mkSL, Function.update_of_ne (Ne.symm hep_ne)]) i)
            (htcur_sender_mono_update (Nat.le_max_left _ _))
            (fun _ _ Q _ hq => by
              rwa [vS_update_eq (stL' := { mkSL γ' σ' with
                vR := Function.update (mkSL γ' σ').vR c.1.1 (some (rs', none)) }) rfl Q] at hq))
          fun _ =>
            let hr := hsync.mono_rem (Nat.le_succ rem)
            { hr with
              hbk := hr.hbk.with_eq
              hcache := hr.hcache.mono })
    by_cases hfresh : c.1.1 = (esL.g.st P).tcur + 1
    · have hfreshM : c.1.1 = (esM.g.st P).tcur + 1 := (hsync.hp P).htcurM.symm ▸ hfresh
      have hmaxR : max (esL.g.st P).tcur c.1.1 = c.1.1 := Nat.max_eq_right (by omega)
      cases hTn : c.1.2 with
      | none =>
        unfold vRecv
        dsimp only
        rw [hgL, hgM]
        simp only [(hsync.hp P).htcurM, hfresh, hTn, eq_self, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_pure, pure_bind, simulateQ_pure]
        exact hfresh ▸ hrej_pure
      | some Tn =>
        rw [vRecv_fresh_some_run _ _ _ _ _ _ _ hgL hfresh hTn,
          vRecv_fresh_some_run _ _ _ _ _ _ _ hgM hfreshM hTn,
          vRecv_fresh_some_run _ _ _ _ _ _ _ hgM hfreshM hTn,
          (hsync.hp P).hγ, (hsync.hp P).hroot,
          simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
        have hsr_la : ((pHkM phase1).startRecv esM.g P c.1.1 (esL.g.st P).γ (esL.g.st P).root Tn) =
            ((pHkM false).startRecv esM.g P c.1.1 (esL.g.st P).γ (esL.g.st P).root Tn) := rfl
        rw [hsr_la]
        refine (startRecv_coupled3 esL.g esM.g P hsync.hbk (hsync.hcache.hcache c.1.1)
          (esL.g.st P).γ (esL.g.st P).root Tn phase1 _ _
          (fun _ => false, tblM) (fun _ => false, tblL)).bind ?_
        rintro ⟨r1L_val, hL₁⟩ ⟨⟨r1₀_val, hM₁⟩, s₀⟩ ⟨⟨r1₁_val, hM₁'⟩, s₁⟩
          ⟨⟨hf1, htH_sess1, hcases1⟩, hr1, rfl, rfl⟩
        rcases Prod.mk.inj hr1 with ⟨hr1_eq, rfl⟩
        subst hr1_eq
        rcases hcases1 with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨hep_t, γ', σ', sIdx, rfl, rfl, hsIdx_lt⟩ |
            ⟨hep_ne, γ', σ', k, rfl, rfl, rfl, rfl⟩
        · simp only [simulateQ_pure, StateT.run_pure]
          exact CoupledP.pure (Or.inl rfl)
        · simp only [simulateQ_pure, StateT.run_pure]
          exact hfresh ▸ hrej_pure
        · simp only [simulateQ_bind, StateT.run_bind]
          have hPr := (not_sendsIn_iff_receiverOf P t).mp (by simpa [hep_t] using hsends_f)
          have hvR_none : (esL.g.st (Party.receiverOf t)).vR t = none := by
            have hv := (hsync.hp (Party.receiverOf t)).hvR t
            cases hvr : (esL.g.st (Party.receiverOf t)).vR t with
            | none => rfl
            | some _ =>
              rw [hvr] at hv
              have := hv.1
              rw [← hPr] at this
              omega
          simpa only [mkSL, mkSM, hmaxR, simulateQ_pure, StateT.run_pure] using
            hcont_at_t hep_t ((pFS).initReceiver (ks sIdx)) sIdx γ' σ' hL₁ hM₁'
              hf1 htH_sess1 hsIdx_lt (hsync.extend_book hf1.hbookM hf1.hsess_le)
              fun i => by
                simp only [rsAt, hvR_none]
                split_ifs with h
                · rw [h]
                · rfl
        · simp only [simulateQ_bind, StateT.run_bind]
          simpa only [mkSL, mkSM, hmaxR, simulateQ_pure, StateT.run_pure] using
            hcont_ne_t hep_ne ((pFS).initReceiver k) γ' σ'
    · have hfreshM : c.1.1 ≠ (esM.g.st P).tcur + 1 := (hsync.hp P).htcurM.symm ▸ hfresh
      have hmaxL : max (esL.g.st P).tcur c.1.1 = (esL.g.st P).tcur := Nat.max_eq_left (by omega)
      have hsL_id : mkSL (esL.g.st P).γ (esL.g.st P).root = esL.g.st P := by simp [mkSL, hmaxL]
      have hsM_id : mkSM (esL.g.st P).γ (esL.g.st P).root = esM.g.st P := by
        dsimp only [mkSM]
        rw [hmaxL, ← (hsync.hp P).htcurM, ← (hsync.hp P).hγ, ← (hsync.hp P).hroot]
      have hvR_sync := (hsync.hp P).hvR c.1.1
      cases hvRL : (esL.g.st P).vR c.1.1 with
      | none =>
        rw [hvRL] at hvR_sync
        dsimp only [VRR] at hvR_sync
        unfold vRecv
        dsimp only
        rw [hgL, hgM]
        simp only [hfresh, hfreshM, hvRL, hvR_sync, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_pure, pure_bind, simulateQ_pure]
        exact hrej_pure
      | some rsvL =>
        rcases rsvL with ⟨rsLoc, optIdx⟩
        rw [hvRL] at hvR_sync
        by_cases hep_t : c.1.1 = t
        · simp only [VRR, hep_t, ↓reduceIte] at hvR_sync
          rcases hvR_sync with ⟨_, _, sIdx, rfl, hvRM, hsIdx_lt⟩
          have hPr := (not_sendsIn_iff_receiverOf P t).mp (by simpa [hep_t] using hsends_f)
          have hvRL_t : (esL.g.st P).vR t = some (rsLoc, some sIdx) := hep_t ▸ hvRL
          rw [vRecv_reuse_some_run _ _ _ _ _ _ _ hgL hfresh hvRL,
            vRecv_reuse_some_run _ _ _ _ _ _ _ hgM hfreshM (hep_t.symm ▸ hvRM),
            vRecv_reuse_some_run _ _ _ _ _ _ _ hgM hfreshM (hep_t.symm ▸ hvRM),
            simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
          simpa only [hsL_id, hsM_id, simulateQ_pure, StateT.run_pure] using
            hcont_at_t hep_t rsLoc sIdx (esL.g.st P).γ (esL.g.st P).root esL.h esM.h
              (HookFrame.refl (hsync.hbk.mono_rem (Nat.le_succ rem))) (fun _ => rfl) hsIdx_lt
              hsync.hbook fun i => by
                unfold rsAt
                rw [← hPr, hvRL_t]
        · simp only [VRR, hep_t, ↓reduceIte] at hvR_sync
          rcases hvR_sync with ⟨_, _, rfl, hvRM⟩
          rw [vRecv_reuse_some_run _ _ _ _ _ _ _ hgL hfresh hvRL,
            vRecv_reuse_some_run _ _ _ _ _ _ _ hgM hfreshM hvRM,
            vRecv_reuse_some_run _ _ _ _ _ _ _ hgM hfreshM hvRM,
            simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
          simpa only [hsL_id, hsM_id, simulateQ_pure, StateT.run_pure] using
            hcont_ne_t hep_t rsLoc (esL.g.st P).γ (esL.g.st P).root

private theorem vRecv_match_coupled {phase1 : Bool} {rem : ℕ}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (P : Party) (c : Fig8C Pt)
    (recL recM : Option (Record pMsg (Fig8C Pt)))
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1)
    (hsync : SPM phase1 (rem + 1) esL esM tblM tblL)
    {fL : Option (Option (pSlotVP × ℕ × ℕ × pMsg)) →
      StateT pESL (TComp (multiSessSpec (keySlotSpec (BitVec 256)))) (Option (RecvResult pMsg))}
    {fM0 fM1 : Option (Option (pMultiVP × ℕ × ℕ × pMsg)) →
      StateT pESM (TComp (FSMultiSpec pSS pRS Pt pMsg pCt)) (Option (RecvResult pMsg))}
    (hf_acc : ∀ stL' stM' i m hL' hM' tblM' tblL',
      P.sendsIn c.1.1 = false → c.1.1 ≤ qep + 1 →
      (∀ pos : Pos, pos.epoch = c.1.1 →
        SPM phase1 rem { esL with g := esL.g.accept P stL' pos, h := hL' }
          { esM with g := esM.g.accept P stM' pos, h := hM' } tblM' tblL') →
      (c.1.1 ≠ t → SPM phase1 rem { esL with h := hL' } { esM with h := hM' } tblM' tblL') →
      CoupledP phase1 (SPP phase1 rem)
        (simulateQ pKS ((fL (some (some (stL', c.1.1, i, m)))).run { esL with h := hL' }))
        (pMRun false ((fM0 (some (some (stM', c.1.1, i, m)))).run { esM with h := hM' }) tblM')
        (pMRun phase1 ((fM1 (some (some (stM', c.1.1, i, m)))).run { esM with h := hM' }) tblL'))
    (hfL_none : fL none = (abortE >>= fun _ => pure none) := by rfl)
    (hfL_rej : fL (some none) = pure (some .rejected) := by rfl)
    (hf0_rej : fM0 (some none) = pure (some .rejected) := by rfl)
    (hf1_none : fM1 none = (abortE >>= fun _ => pure none) := by rfl)
    (hf1_rej : fM1 (some none) = pure (some .rejected) := by rfl) :
    CoupledP phase1 (SPP phase1 rem)
      (simulateQ pKS ((liftH (vRecv pHkL esL.g P (esL.g.st P) c recL) >>= fL).run esL))
      (pMRun false ((liftH (vRecv (pHkM false) esM.g P (esM.g.st P) c recM) >>= fM0).run esM) tblM)
      (pMRun phase1 ((liftH (vRecv (pHkM phase1) esM.g P (esM.g.st P) c recM) >>= fM1).run esM)
        tblL) := by
  simp only [StateT.run_bind, liftH_run_eq, simulateQ_bind, bind_assoc]
  refine (vRecv_coupled hD hℓ P c recL recM hqep hheal hsync).bind ?_
  rintro ⟨rL_v, hL'⟩ ⟨⟨r0_v, hM0⟩, f0, tblM'⟩ ⟨⟨r1_v, hM1⟩, f1, tblL'⟩ hv
  dsimp only [VRecvPost] at hv
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  rcases hv with hL_none | ⟨rfl, hr1_none, hlf1⟩ |
      ⟨rfl, rfl, h1eq, rfl, hf1, hsync'⟩ |
      ⟨stL', stM', i, m, rfl, rfl, h1eq, rfl, hf1, hsends_f, hle_qep, hacc, hrej_ne⟩
  · rw [hL_none, hfL_none]
    simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
    exact CoupledP.of_pure_l fun _ _ => Or.inl rfl
  · rw [hr1_none, hf1_none]
    simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
    exact CoupledP.of_pure_r fun _ _ => Or.inr (Or.inl ⟨rfl, rfl, hlf1⟩)
  · rw [hfL_rej, hf0_rej]
    simp only [StateT.run_pure, simulateQ_pure]
    exact CoupledP.of_pure (fun hp => by
        subst hp
        rcases h1eq rfl with ⟨rfl, rfl⟩
        rw [hf1 rfl, hf1_rej]
        simp only [StateT.run_pure, simulateQ_pure])
      (stepPost_eq hqep hsync')
  · cases phase1 with
    | false =>
      exact (hf_acc stL' stM' i m hL' hM0 tblM' tblL' hsends_f hle_qep hacc hrej_ne).swap_r_false
    | true =>
      rcases h1eq rfl with ⟨rfl, rfl⟩
      rw [hf1 rfl]
      exact hf_acc stL' stM' i m hL' hM1 tblM' tblL' hsends_f hle_qep hacc hrej_ne

private theorem implEDFPaper_inr_coupled (shift? : Option ℕ)
    (hshift : ∀ l, shift? = some l → l < t)
    {phase1 : Bool} {rem : ℕ} (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (qry : (specDF (Fig8St Pt) pMsg (BitVec 256) (Fig8C Pt)).Domain)
    (hbad : badSendMsgDF (St := Fig8St Pt) (fun m : pMsg => atomicShortPubB m.1) (.inr qry) = false)
    {esL : pESL} {esM : pESM} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hqep : EpochQepInv qep esL.g) (hsync : SPM phase1 (rem + 1) esL esM tblM tblL) :
    ∃ phase1' : Bool, (phase1' = true → phase1 = true) ∧
      CoupledP phase1' (SPP phase1' rem)
        (simulateQ pKS
          ((implEDFOpt shift? pHkL (2 + Δcka) qep maxForwardJumps pCfg pPol (.inr qry)).run esL))
        (pMRun false
          ((implEDFOpt shift? (pHkM false) (2 + Δcka) qep maxForwardJumps pCfg pPol
            (.inr qry)).run esM) tblM)
        (pMRun phase1
          ((implEDFOpt shift? (pHkM phase1) (2 + Δcka) qep maxForwardJumps pCfg pPol
            (.inr qry)).run esM) tblL) := by
  have hcase : ∀ (phase1_eff : Bool)
      (hsync_eff : SPM phase1_eff (rem + 1) esL esM tblM tblL)
      (hheal : healedBy esL.g.tL (2 + Δcka) t = phase1_eff),
      ∃ phase1' : Bool, (phase1' = true → phase1_eff = true) ∧
        CoupledP phase1' (SPP phase1' rem)
          (simulateQ pKS
            ((implEDFOpt shift? pHkL (2 + Δcka) qep maxForwardJumps pCfg pPol (.inr qry)).run esL))
          (pMRun false
            ((implEDFOpt shift? (pHkM false) (2 + Δcka) qep maxForwardJumps pCfg pPol
              (.inr qry)).run esM) tblM)
          (pMRun phase1_eff
            ((implEDFOpt shift? (pHkM phase1_eff) (2 + Δcka) qep maxForwardJumps pCfg pPol
              (.inr qry)).run esM) tblL) := by
    intro phase1_eff hsync_eff hheal
    have hhaltL : (esL.abort || esL.g.win) = false := by simp [hsync_eff.habL, hsync_eff.hwinL]
    have hhaltM : (esM.abort || esM.g.win) = false := by simp [hsync_eff.habM, hsync_eff.hwinM]
    have hnoop : ∀ {R : Type} (v : R),
        CoupledP phase1_eff (SPP phase1_eff rem) (Pure.pure (v, esL)) (pPure (v, esM) tblM)
          (pPure (v, esM) tblL) :=
      fun _ => CoupledP.pure (stepPost_eq hqep (hsync_eff.mono_rem (Nat.le_succ rem)))
    let mkInj {ι' : Type} {S' : OracleSpec ι'} {H' Γv' Sv' SSv' RSv' : Type}
        (hk : Hooks S' H' pCka Pt RootKey pSS pRS pMsg pCt (BitVec 256) Γv' Sv' SSv' RSv')
        (es : EState (VP Γv' Pt Sv' SSv' RSv') pMsg (Fig8C Pt) H')
        (P : Party) (ep i : ℕ) (bad : Prop) [Decidable bad] (st' : VP Γv' Pt Sv' SSv' RSv')
        (g : Option (Ctx Γv' Pt Sv' SSv' RSv' pMsg pCt) →
          StateT (EState (VP Γv' Pt Sv' SSv' RSv') pMsg (Fig8C Pt) H') (TComp S')
            (Option (RecvResult pMsg))) :=
      if bad then pure (some .rejected)
      else if es.g.trivial (2 + Δcka) ⟨P.other, ep, i⟩ then
        commitE hk es.g P (es.g.st P) st' ⟨P.other, ep, i⟩ >>= g
      else if Config.injectFull (Msg := pMsg) pCfg ep then
        (modify fun es => { es with g := { es.g with win := true } }) >>= fun _ =>
          pure (some .rejected)
      else pure (some .rejected)
    have hinj_tail : ∀ (P : Party) (ep i : ℕ) (m : pMsg) (bad : Prop) [Decidable bad] (_ : ¬ bad)
        (stL' : pSlotVP) (stM' : pMultiVP) (hL' : pHStL) (hM' : pHStM)
        (tblM' tblL' : ℕ → SessHSt Pt ℓ) (_ : P.sendsIn ep = false) (_ : ep ≤ qep + 1)
        (_ : ∀ pos : Pos, pos.epoch = ep →
          SPM phase1_eff rem { esL with g := esL.g.accept P stL' pos, h := hL' }
            { esM with g := esM.g.accept P stM' pos, h := hM' } tblM' tblL')
        (_ : ep ≠ t → SPM phase1_eff rem { esL with h := hL' } { esM with h := hM' } tblM' tblL')
        {gL : Option pCtxL →
          StateT pESL (TComp (multiSessSpec (keySlotSpec (BitVec 256)))) (Option (RecvResult pMsg))}
        {g0 g1 : Option pCtxM →
          StateT pESM (TComp (FSMultiSpec pSS pRS Pt pMsg pCt)) (Option (RecvResult pMsg))}
        (_ : ∀ s₁, gL (some s₁) = (do
          modify fun es => { es with g := s₁ }
          return some (.accepted ep i (some m))) := by exact fun _ => rfl)
        (_ : ∀ s₁, g0 (some s₁) = (do
          modify fun es => { es with g := s₁ }
          return some (.accepted ep i (some m))) := by exact fun _ => rfl)
        (_ : ∀ s₁, g1 (some s₁) = (do
          modify fun es => { es with g := s₁ }
          return some (.accepted ep i (some m))) := by exact fun _ => rfl),
        CoupledP phase1_eff (SPP phase1_eff rem)
          (simulateQ pKS ((mkInj pHkL esL P ep i bad stL' gL).run { esL with h := hL' }))
          (pMRun false ((mkInj (pHkM false) esM P ep i bad stM' g0).run { esM with h := hM' }) tblM')
          (pMRun phase1_eff ((mkInj (pHkM phase1_eff) esM P ep i bad stM' g1).run
            { esM with h := hM' }) tblL') := by
      intro P ep i m bad _ hbad stL' stM' hL' hM' tblM' tblL' hsends_f hle_qep hacc hnocommit
        gL g0 g1 hgL hg0 hg1
      let pos : Pos := ⟨P.other, ep, i⟩
      dsimp only [mkInj]
      simp only [hbad, ↓reduceIte]
      have htriv_eq := eraseSt_trivial hsync_eff.herase (2 + Δcka) pos
      by_cases htriv : esL.g.trivial (2 + Δcka) pos = true
      · dsimp only [pos] at htriv htriv_eq
        simp only [htriv, htriv_eq.symm.trans htriv, ↓reduceIte, StateT.run_bind]
        rw [commitE_trivial_run _ (fun _ _ _ _ => rfl), commitE_trivial_run _ (fun _ _ _ _ => rfl),
          commitE_trivial_run _ (fun _ _ _ _ => rfl)]
        simp only [pure_bind, hgL, hg0, hg1, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          simulateQ_pure]
        exact CoupledP.pure (stepPost_eq (epochQepInv_accept P stL' pos hqep hsends_f hle_qep)
          (hacc pos rfl))
      · simp only [Bool.not_eq_true] at htriv
        dsimp only [pos] at htriv htriv_eq
        simp only [htriv, htriv_eq.symm.trans htriv, Bool.false_eq_true, ↓reduceIte]
        by_cases hep_t : ep = t
        · simp only [show Config.injectFull (Msg := pMsg) pCfg ep = true by
              simp [Mode.cfg, Config.auth, hep_t],
            ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
          exact CoupledP.pure (Or.inr (Or.inr ⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl, fun _ => rfl, hqep,
            Or.inl ⟨rfl, rfl, hsync_eff.habL, hsync_eff.habM,
              congrArg (fun g => { g with win := true }) hsync_eff.herase⟩⟩))
        · simp only [show Config.injectFull (Msg := pMsg) pCfg ep = false by
              simp [Mode.cfg, Config.auth, hep_t],
            Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
          exact CoupledP.pure (stepPost_eq hqep (hnocommit hep_t))
    rw [implEDFOpt_inr_eq, implEDFOpt_inr_eq, implEDFOpt_inr_eq]
    rcases qry with ((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
    · have hsh : m.1.shortB = true := atomicShortPubB_imp_shortB (by
        simpa [badSendMsgDF] using hbad)
      exact transmitE_coupled hℓ (P, m, rc) hsh hqep hheal hsync_eff
    · rw [challE_auth_run_gen, challE_auth_run_gen, challE_auth_run_gen]
      simp only [simulateQ_pure, StateT.run_pure]
      exact ⟨phase1_eff, id, hnoop none⟩
    · refine ⟨phase1_eff, id, ?_⟩
      have hit_eq := eraseSt_inTransit hsync_eff.herase P.other c
      cases hitL : esL.g.inTransit P.other c with
      | none =>
        simp only [deliverE, StateT.run_bind, StateT.run_get, pure_bind, hhaltL, hhaltM, hitL,
          hit_eq.symm.trans hitL, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact hnoop none
      | some r =>
        have hr_ep : r.pos.epoch = c.1.1 := hsync_eff.inTransit_ep hitL
        unfold deliverE
        rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind,
          StateT.run_bind, StateT.run_get, pure_bind]
        simp only [hhaltL, hhaltM, hitL, hit_eq.symm.trans hitL,
          show Config.deliverWin (Msg := pMsg) pCfg = false from rfl,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine vRecv_match_coupled hD hℓ P c (some r) (some r) hqep hheal hsync_eff
          fun stL' stM' i m hL' hM' tblM' tblL' hsends_f hle_qep hacc _ => ?_
        dsimp only
        simp only [StateT.run_bind]
        rw [commitE_trivial_run _ (fun _ _ _ _ => rfl), commitE_trivial_run _ (fun _ _ _ _ => rfl),
          commitE_trivial_run _ (fun _ _ _ _ => rfl)]
        simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
          eraseSt_chall hsync_eff.herase]
        exact CoupledP.pure (stepPost_eq
          (epochQepInv_accept P stL' r.pos hqep (by rwa [hr_ep]) (by rwa [hr_ep])) (hacc r.pos hr_ep))
    · refine ⟨phase1_eff, id, ?_⟩
      have hg_eq : (esL.abort || esL.g.win || (esL.g.inTransit P.other c).isSome ||
            !(esL.g.safeInj (2 + Δcka))) =
          (esM.abort || esM.g.win || (esM.g.inTransit P.other c).isSome ||
            !(esM.g.safeInj (2 + Δcka))) := by
        rw [hsync_eff.habL, hsync_eff.habM, hsync_eff.hwinL, hsync_eff.hwinM,
          eraseSt_inTransit hsync_eff.herase P.other c, eraseSt_safeInj hsync_eff.herase (2 + Δcka)]
      by_cases hgL : (esL.abort || esL.g.win || (esL.g.inTransit P.other c).isSome ||
          !(esL.g.safeInj (2 + Δcka))) = true
      · simp only [injectE, StateT.run_bind, StateT.run_get, pure_bind, hgL, hg_eq.symm.trans hgL,
          ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact hnoop none
      · simp only [Bool.not_eq_true] at hgL
        unfold injectE
        rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind,
          StateT.run_bind, StateT.run_get, pure_bind]
        simp only [hgL, hg_eq.symm.trans hgL, Bool.false_eq_true, ↓reduceIte]
        refine vRecv_match_coupled hD hℓ P c none none hqep hheal hsync_eff fun
            stL' stM' i m hL' hM' tblM' tblL' hsends_f hle_qep hacc hnocommit =>
          hinj_tail P c.1.1 i m (qep + 1 < c.1.1) (by omega) stL' stM' hL' hM' tblM' tblL'
            hsends_f hle_qep hacc hnocommit
    · exact corrEPaper_coupled shift? hshift hvg P hqep hheal hsync_eff
    · refine ⟨phase1_eff, id, ?_⟩
      have htr_eq := eraseSt_inTransit hsync_eff.herase P.other c
      cases htrL : esL.g.inTransit P.other c with
      | none =>
        simp only [deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, hhaltL, hhaltM,
          Bool.false_eq_true, ↓reduceIte, htrL, htr_eq.symm.trans htrL, StateT.run_pure,
          simulateQ_pure]
        exact hnoop none
      | some r =>
        have hr_ep : r.pos.epoch = c.1.1 := hsync_eff.inTransit_ep htrL
        have hg_eq : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos || c.1 != c'.1) =
            ((esM.g.inTransit P.other c').isSome || esM.g.comp.contains r.pos || c.1 != c'.1) := by
          rw [eraseSt_inTransit hsync_eff.herase P.other c', eraseSt_comp hsync_eff.herase]
        by_cases hgL : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos ||
            c.1 != c'.1) = true
        · simp only [deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, hhaltL, hhaltM,
            Bool.false_eq_true, ↓reduceIte, htrL, htr_eq.symm.trans htrL, hgL,
            hg_eq.symm.trans hgL, StateT.run_pure, simulateQ_pure]
          exact hnoop none
        · simp only [Bool.not_eq_true] at hgL
          have hc1_eq : c.1 = c'.1 := bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp hgL).2
          have hc'_ep : c'.1.1 = r.pos.epoch := by rw [← hc1_eq, hr_ep]
          unfold deliverForgeE
          rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind,
            StateT.run_bind, StateT.run_get, pure_bind]
          simp only [hhaltL, hhaltM, Bool.false_eq_true, ↓reduceIte, htrL, htr_eq.symm.trans htrL,
            hgL, hg_eq.symm.trans hgL]
          refine vRecv_match_coupled hD hℓ P c' none none hqep hheal hsync_eff fun
              stL' stM' i m hL' hM' tblM' tblL' hsends_f hle_qep hacc hnocommit =>
            hinj_tail P c'.1.1 i m ((decide (qep + 1 < c'.1.1) || c'.1.1 != r.pos.epoch) = true)
              (by simp [hc'_ep, show ¬ (qep + 1 < r.pos.epoch) by omega]) stL' stM' hL' hM' tblM'
              tblL' hsends_f hle_qep hacc hnocommit
  cases phase1 with
  | false => exact hcase false hsync (hsync.hhealed rfl)
  | true =>
    cases hhl : healedBy esL.g.tL (2 + Δcka) t with
    | true => exact hcase true hsync hhl
    | false =>
      rcases hcase false (hsync.with_g_same_st le_rfl (fun h => Bool.noConfusion h)
          (fun h => Bool.noConfusion h) hsync.herase rfl rfl hsync.hwinL hsync.hbL rfl rfl
          fun _ => hhl) hhl with ⟨phase1', hmono, hc⟩
      cases phase1' with
      | false => exact ⟨false, fun h => Bool.noConfusion h, hc.swap_r_false⟩
      | true => cases hmono rfl

local notation:max "pRunL " shift:arg oa:arg esL:arg =>
  simulateQ pKS
    (StateT.run (simulateQ (implEDFOpt shift pHkL (2 + Δcka) qep maxForwardJumps pCfg pPol) oa) esL >>=
      fun r => Pure.pure (authOut (2 + Δcka) pPol (Prod.snd r)))

local notation:max "pRunM " shift:arg la:arg oa:arg esM:arg stM:arg =>
  Prod.fst <$> StateT.run (simulateQ (pImpl la)
    (StateT.run (simulateQ (implEDFOpt shift (pHkM la) (2 + Δcka) qep maxForwardJumps pCfg pPol) oa) esM >>=
      fun r => Pure.pure (ite (la = true) (FSMultiState.lfWin (EState.h (Prod.snd r)))
        (authOut (2 + Δcka) pPol (Prod.snd r))))) stM

private theorem run_coupled (shift? : Option ℕ) (hshift : ∀ l, shift? = some l → l < t)
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true) :
    ∀ (oa : AdversaryDF (Fig8St Pt) pMsg (BitVec 256) (Fig8C Pt))
      (q : ℕ), oa.IsQueryBoundP (fun x => x.isRight = true) q →
      oa.IsQueryBoundP (fun x => badSendMsgDF (St := Fig8St Pt)
        (fun m : pMsg => atomicShortPubB m.1) x = true) 0 →
      ∀ (phase1 : Bool) (esL : pESL) (esM : pESM) (tblM tblL : ℕ → SessHSt Pt ℓ),
        EpochQepInv qep esL.g → SPM phase1 q esL esM tblM tblL →
      LePhase phase1 (pRunL shift? oa esL) (pRunM shift? false oa esM (fun _ => false, tblM))
        (pRunM shift? true oa esM (fun _ => false, tblL)) := by
  have hhaltSlot : ∀ (oa' : AdversaryDF (Fig8St Pt) pMsg (BitVec 256) (Fig8C Pt))
      (es : pESL), (es.abort || es.g.win) = true →
      𝒟[pRunL shift? oa' es] {true} =
        𝒟[(Pure.pure (authOut (2 + Δcka) pPol es) : ProbComp Bool)] {true} :=
    fun oa' es hh => evalDist_sim_halt shift? _ _ _ _ _ _ _ (simulateQ pKS) (fun _ => rfl)
      (fun n k => by
        rw [simulateQ_query_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
          keySlotFixedImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
        rfl) oa' es hh
  have hhaltMulti : ∀ (la : Bool) (oa' : AdversaryDF (Fig8St Pt) pMsg (BitVec 256) (Fig8C Pt))
      (es : pESM) (st : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)), (es.abort || es.g.win) = true →
      𝒟[pRunM shift? la oa' es st] {true} =
        𝒟[(Pure.pure (if la then es.h.lfWin else authOut (2 + Δcka) pPol es) : ProbComp Bool)] {true} :=
    fun la oa' es st hh => evalDist_sim_halt shift? (pHkM la) (2 + Δcka) qep maxForwardJumps
      pCfg pPol (fun es => if la then es.h.lfWin else authOut (2 + Δcka) pPol es)
      (fun c => Prod.fst <$> (simulateQ (pImpl la) c).run st)
      (fun _ => by simp only [simulateQ_pure, StateT.run_pure, map_pure])
      (fun n k => by
        rw [simulateQ_query_bind]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
          pubFsImplOpt, pubFsMultiImpl_inl_run, StateT.run_bind, StateT.run_pure, map_bind,
          bind_assoc, pure_bind]) oa' es hh
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro q _ _ phase1 esL esM tblM tblL _ hsync
    refine lePhase_of_leOne ?_
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, Bool.false_eq_true, ↓reduceIte, map_pure]
    unfold LeOne authOut
    rw [hsync.habL, hsync.habM, hsync.hwinL, hsync.hwinM, eraseSt_authOK hsync.herase]
  | query_bind query cont ih =>
    intro q hq hsh phase1 esL esM tblM tblL hqep hsync
    have hL_step : pRunL shift? (liftM (OracleSpec.query query) >>= cont) esL =
        (simulateQ pKS
          ((implEDFOpt shift? pHkL (2 + Δcka) qep maxForwardJumps pCfg pPol query).run esL) >>=
          fun r => pRunL shift? (cont r.1) r.2) := by
      rw [simulateQ_query_bind]
      dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
      rw [StateT.run_bind, bind_assoc, simulateQ_bind]
    have hM_step : ∀ la st, pRunM shift? la (liftM (OracleSpec.query query) >>= cont) esM st =
        ((simulateQ (pImpl la)
          ((implEDFOpt shift? (pHkM la) (2 + Δcka) qep maxForwardJumps pCfg pPol query).run
            esM)).run st >>= fun r => pRunM shift? la (cont r.1.1) r.1.2 r.2) := fun la st => by
      rw [simulateQ_query_bind]
      dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
      rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
    rw [hL_step, hM_step false, hM_step true]
    rw [isQueryBoundP_query_bind_iff] at hq hsh
    rcases query with n | qry
    · have hsimL : simulateQ pKS
          ((implEDFOpt shift? pHkL (2 + Δcka) qep maxForwardJumps pCfg pPol (.inl n)).run esL) =
          ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
            fun u => Pure.pure (u, esL)) := by
        rw [implEDFPaper_inl_run, simulateQ_bind]
        simp only [simulateQ_query, simulateQ_pure, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, keySlotFixedImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
        rfl
      have hsimM : ∀ la st,
          (simulateQ (pImpl la)
            ((implEDFOpt shift? (pHkM la) (2 + Δcka) qep maxForwardJumps pCfg pPol
              (.inl n)).run esM)).run st =
          ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
            fun u => Pure.pure ((u, esM), st)) := fun la st => by
        rw [implEDFPaper_inl_run, simulateQ_bind, StateT.run_bind]
        simp only [simulateQ_query, simulateQ_pure, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, pubFsImplOpt, pubFsMultiImpl_inl_run, StateT.run_pure, bind_assoc, pure_bind]
      rw [hsimL, hsimM false, hsimM true]
      simp only [bind_assoc, pure_bind]
      exact lePhase_bind _ fun u _ => ih u q (by simpa using hq.2 u)
        (by simpa [badSendMsgDF] using hsh.2 u) phase1 esL esM tblM tblL hqep hsync
    · have hq_pos : 0 < q := by simpa using hq.1
      have hq' : ∀ u, (cont u).IsQueryBoundP (fun x => x.isRight = true) (q - 1) := fun u => by
        simpa using hq.2 u
      have hbad : badSendMsgDF (St := Fig8St Pt)
          (fun m : pMsg => atomicShortPubB m.1) (.inr qry) = false :=
        Bool.eq_false_iff.mpr fun hb => by simpa [hb] using hsh.1
      have hsh' : ∀ u, (cont u).IsQueryBoundP (fun x => badSendMsgDF (St := Fig8St Pt)
          (fun m : pMsg => atomicShortPubB m.1) x = true) 0 :=
        fun u => by simpa [hbad] using hsh.2 u
      rcases implEDFPaper_inr_coupled shift? hshift hD hℓ hvg qry hbad hqep
          ((show (q - 1) + 1 = q by omega) ▸ hsync) with ⟨phase1', hmono, hstep⟩
      refine hstep.to_lePhase (k₂ := fun r => pRunM shift? true (cont r.1.1) r.1.2 r.2)
        hmono (fun hp => by rw [hmono hp]) ?_
      rintro ⟨vL, esL'⟩ ⟨⟨v0, esM0⟩, f0, tblM'⟩ ⟨⟨v1, esM1⟩, f1, tblL'⟩ hpost
      dsimp only [StepPost] at hpost
      dsimp only at hpost ⊢
      rcases hpost with habL | ⟨rfl, hhalt1, hlf1⟩ |
          ⟨rfl, h1eq, rfl, hf1, hqep', ⟨hwL, hwM, habL, habM, her'⟩ | hsync''⟩
      · exact lePhase_of_lhs_zero (by
          rw [hhaltSlot _ _ (by simp [habL])]
          simp [authOut, habL])
      · exact leAdd_of_la_one (by
          rw [hhaltMulti true _ _ _ hhalt1]
          simp [hlf1])
      · refine lePhase_of_leOne ?_
        unfold LeOne
        rw [hhaltSlot _ _ (by simp [hwL]), hhaltMulti false _ _ _ (by simp [hwM])]
        simp [authOut, habL, habM, hwL, hwM, eraseSt_authOK her']
      · cases phase1' with
        | false =>
          exact ih v0 (q - 1) (hq' v0) (hsh' v0) false esL' esM0 tblM' tblL' hqep' hsync''
        | true =>
          rcases h1eq rfl with ⟨rfl, rfl⟩
          rw [hf1 rfl]
          exact ih v1 (q - 1) (hq' v1) (hsh' v1) true esL' esM1 tblM' tblL' hqep' hsync''

private def redFSAuthDFOptMulti {KC KR Γ T RSt SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K] (shift? : Option ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δcka qep : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    TComp (FSMultiSpec SS RS T M E) Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let es0 ← initFSMultiRaw cka prng fs lam mo false
  let (_, es) ← (simulateQ (implEDFOpt shift?
    (hooksFSMulti cka prng fs Δcka mo false la)
    (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) A).run es0
  return (if la then es.h.lfWin else authOut (2 + Δcka) mo.policy es)

private theorem localAuthDFPaper_perKey_coupling (shift? : Option ℕ)
    (hD : ∀ k x, C.D k (C.E k x) = x) (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q : ℕ)
    (hM : q + 1 ≤ M_sess) (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (hshift : ∀ l, shift? = some l → l < t)
    (A : AdversaryDF (Fig8St Pt) pMsg (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : pMsg => atomicShortPubB m.1) A) :
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    let st0 := (fun (_ : ℕ) => false, tbl0)
    LeAdd
      (simulateQ pKS
        (localAuthDFPaperSlot shift? (dhScheme Dh) (rootPRNG C.F encPt) pFS lam Δcka qep M_sess tL t A))
      (Prod.fst <$> (simulateQ (pImpl false)
        (redFSAuthDFOptMulti shift? (dhScheme Dh) (rootPRNG C.F encPt) pFS lam Δcka qep false tL t A)).run st0)
      (Prod.fst <$> (simulateQ (pImpl true)
        (redFSAuthDFOptMulti shift? (dhScheme Dh) (rootPRNG C.F encPt) pFS lam Δcka qep true tL t A)).run st0) := by
  intro tbl0 st0
  have hA : A.IsQueryBoundP (fun x => x.isRight = true) q :=
    hq.of_imp fun
      | .inl _, h => nomatch h
      | .inr _, _ => rfl
  have hL_eq : simulateQ pKS
      (localAuthDFPaperSlot shift? (dhScheme Dh) (rootPRNG C.F encPt) pFS lam Δcka qep M_sess tL t A) =
      (simulateQ pKS ((initSlotLocal (dhScheme Dh) (rootPRNG C.F encPt) pFS lam pMo M_sess).run {}) >>=
        fun r =>
          match r.1 with
          | none => pure false
          | some (vA, vB) =>
            pRunL shift? A { g := { st := partyPair (vA, vB), b := false }, h := r.2 }) := by
    simp only [localAuthDFPaperSlot]
    rw [simulateQ_bind]
    refine bind_congr fun ⟨vs, _⟩ => ?_
    rcases vs with _ | ⟨_, _⟩
    · simp
    · rfl
  have hM_eq : ∀ la,
      Prod.fst <$> (simulateQ (pImpl la)
        (redFSAuthDFOptMulti shift? (dhScheme Dh) (rootPRNG C.F encPt) pFS lam Δcka qep la tL t A)).run st0 =
      ((simulateQ (pImpl la) (initFSMultiRaw (dhScheme Dh) (rootPRNG C.F encPt) pFS lam pMo false)).run st0 >>=
        fun r => pRunM shift? la A r.1 r.2) := fun la => by
    unfold redFSAuthDFOptMulti
    rw [simulateQ_bind, StateT.run_bind, map_bind]
    rfl
  rw [hL_eq, hM_eq false, hM_eq true]
  refine (init_coupled3 (C := C) (Dh := Dh) (ℓ := ℓ) (encPt := encPt) (encT := encT) (idOf := idOf)
      (Δcka := Δcka) (M_sess := M_sess) (t := t) (tL := tL) (ks := ks) (bs := bs)
      lam q hM) _ _ _ ?_
  rintro ⟨_, hL⟩ ⟨esM0, st0'⟩ ⟨esM1, st1'⟩ ⟨⟨vA, vB, rfl, hsync0⟩, rfl, rfl, rfl⟩
  have hrun := run_coupled (Dh := Dh) (encPt := encPt) (qep := qep) shift? hshift hD hℓ hvg A q hA hsh
    (healedBy (none : Option ℕ) (2 + Δcka) t)
    { g := { st := partyPair (vA, vB), b := false }, h := hL } esM1 tbl0 tbl0
    (fun _ => ⟨Nat.zero_le _, fun h => Nat.noConfusion h⟩) hsync0
  cases hph : healedBy (none : Option ℕ) (2 + Δcka) t with
  | false =>
    rw [hph] at hrun
    exact leAdd_of_le_main hrun
  | true =>
    rw [hph] at hrun
    exact hrun

end PaperStepCoupling

/-! ### 8. Slot-Local Equivalence and Outer Multi-Session Bridges -/

section SlotLocalEquiv

variable {T Sig K I : Type}

private theorem off_bind {α β : Type} {M_sess : ℕ} {m : SlotHM T Sig K I α}
    {f : α → SlotHM T Sig K I β} {st : LocalSlotState T Sig K I}
    {P : β × LocalSlotState T Sig K I → Prop}
    (hm : OffZeroBound (sessOffRange M_sess) (fun _ => True) (m.run st))
    (hf : ∀ a s, OffZeroBound (sessOffRange M_sess) P ((f a).run s)) :
    OffZeroBound (sessOffRange M_sess) P ((m >>= f).run st) := by
  rw [StateT.run_bind]
  exact hm.bind fun p _ => hf p.1 p.2

private theorem off_sampleT_st {α : Type} [SampleableType α] (M_sess : ℕ)
    (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True)
      ((StateT.lift (sampleT (tspec := multiSessSpec (keySlotSpec K)) α)).run st) :=
  off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) α (fun _ => True) st trivial

private theorem off_sampleOrSlot [SampleableType K] (M_sess sIdx : ℕ)
    (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True) ((sampleOrSlot M_sess sIdx).run st) := by
  dsimp only [sampleOrSlot]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hc : (decide (sIdx < M_sess) && !st.usedSlot sIdx) = true
  · have hlt : sIdx < M_sess := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hc).1
    have hoff : sessOffRange M_sess
        (.inr ⟨sIdx, ()⟩ : (unifSpec + multiSessSpec (keySlotSpec K)).Domain) = false := by
      simp [sessOffRange, Nat.not_le.mpr hlt]
    simp only [hc, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_lift, pure_bind]
    exact (OffZeroBound.query_false hoff).bind fun _ _ => OffZeroBound.pure trivial
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact off_sampleT_st M_sess st

private theorem off_regSessSlot [DecidableEq I] (M_sess : ℕ) (Ik : I)
    (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True) ((regSessSlot Ik).run st) := by
  dsimp only [regSessSlot]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact OffZeroBound.pure trivial
  · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
    exact OffZeroBound.pure trivial

private theorem off_allocSlot [DecidableEq I] [SampleableType K] (M_sess : ℕ) (Ik : I)
    (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True) ((allocSlot M_sess Ik).run st) := by
  dsimp only [allocSlot]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.loc.table.lookup Ik with
  | some _ =>
    simp only [StateT.run_bind, StateT.run_pure, pure_bind]
    exact (off_regSessSlot M_sess Ik st).bind fun _ _ => OffZeroBound.pure trivial
  | none =>
    simp only [bind_assoc]
    exact off_bind (off_sampleOrSlot M_sess _ st) fun _ s => by
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact (off_regSessSlot M_sess Ik _).bind fun _ _ => OffZeroBound.pure trivial

private theorem off_rootSlotL {KR : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (mo : Mode) (M_sess ep : ℕ) (Ik : I) (σ : Sig)
    (st : LocalSlotState T Sig K I) :
    OffZeroBound (sessOffRange M_sess) (fun _ => True)
      ((rootSlotL prng mo M_sess ep Ik σ).run st) := by
  dsimp only [rootSlotL]
  split
  · exact OffZeroBound.pure trivial
  · split
    · split
      · exact off_bind (off_sampleT_st M_sess st) fun Ir s => by
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          exact (off_sampleOrSlot M_sess _ s).bind fun p _ =>
            (off_regSessSlot M_sess Ir p.2).bind fun _ _ => OffZeroBound.pure trivial
      · exact off_bind (off_allocSlot M_sess Ik st) fun _ _ => OffZeroBound.pure trivial
    · split
      · exact off_bind (off_sampleT_st M_sess st) fun _ _ => OffZeroBound.pure trivial
      · exact OffZeroBound.pure trivial

private def LazySlotSyncPaper (hLoc : LState T Sig K I) (st : LocalSlotState T Sig K I)
    (tbl : ℕ → Option K) : Prop :=
  st.loc = hLoc ∧ ∀ i, st.usedSlot i = false → tbl i = none

local notation:max "SlotEq " mL:arg mR:arg tbl:arg =>
  EqDistRel (fun z₁ z₂ => Prod.fst z₁ = Prod.fst (Prod.fst z₂) ∧
    LazySlotSyncPaper (Prod.snd z₁) (Prod.snd (Prod.fst z₂)) (Prod.snd z₂))
    (simulateQ lImpl mL) (StateT.run (simulateQ (lazyKeyImpl K) mR) tbl)

private theorem eqDist_pure {α : Type} [SampleableType K] {a : α}
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl) :
    SlotEq ((pure a : HM nilSpec (LState T Sig K I) α).run hLoc)
      ((pure a : SlotHM T Sig K I α).run st) tbl := by
  simp only [StateT.run_pure, simulateQ_pure]
  exact EqDistRel.pure ⟨rfl, hsync⟩

private theorem eqDist_bind {α β : Type} [SampleableType K]
    {mL : HM nilSpec (LState T Sig K I) α} {mR : SlotHM T Sig K I α}
    {fL : α → HM nilSpec (LState T Sig K I) β} {fR : α → SlotHM T Sig K I β}
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hm : SlotEq (mL.run hLoc) (mR.run st) tbl)
    (hf : ∀ a s₁ s₂ t', LazySlotSyncPaper s₁ s₂ t' → SlotEq ((fL a).run s₁) ((fR a).run s₂) t') :
    SlotEq ((mL >>= fL).run hLoc) ((mR >>= fR).run st) tbl := by
  simp only [StateT.run_bind, simulateQ_bind]
  refine hm.bind ?_
  rintro ⟨a₁, s₁⟩ ⟨⟨a₂, s₂⟩, t'⟩ ⟨ha, hs⟩
  dsimp only at ha hs ⊢
  subst ha
  exact hf a₁ s₁ s₂ t' hs

private theorem eqDist_sampleOrSlot [SampleableType K] (M_sess sIdx : ℕ)
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl) :
    SlotEq ((StateT.lift (sampleT (tspec := nilSpec) K)).run hLoc)
      ((sampleOrSlot M_sess sIdx).run st) tbl := by
  by_cases hc : (decide (sIdx < M_sess) && !st.usedSlot sIdx) = true
  · have hus : st.usedSlot sIdx = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hc.2
    rw [show simulateQ lImpl ((StateT.lift (sampleT (tspec := nilSpec) K)).run hLoc) =
        (($ᵗ K : ProbComp K) >>= fun k => pure (k, hLoc)) by
          simp [StateT.run_lift, simulateQ_bind, simulateQ_pure, simulateQ_lImpl_sampleT],
      show (sampleOrSlot M_sess sIdx).run st =
        (liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) >>=
          fun k => pure ((k : K), { st with usedSlot := Function.update st.usedSlot sIdx true })) by
          simp only [sampleOrSlot, hc, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_modify,
            pure_bind]
          rfl]
    refine eqDist_keySlot_fresh (R := LazySlotSyncPaper) (hsync.2 sIdx hus)
      fun _ => ⟨hsync.1, fun i hi => ?_⟩
    by_cases his : i = sIdx
    · subst his
      simp at hi
    · simp only [Function.update_of_ne his] at hi ⊢
      exact hsync.2 i hi
  · simp only [sampleOrSlot, hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind]
    exact eqDist_sampleT_lazyKey hsync

private theorem eqDist_regSessSlot [DecidableEq I] [SampleableType K] (Ik : I)
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl) :
    SlotEq ((regSess Ik).run hLoc) ((regSessSlot Ik).run st) tbl := by
  dsimp only [regSess, regSessSlot]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.1]
  split_ifs
  · exact EqDistRel.pure ⟨rfl, hsync⟩
  · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
    exact EqDistRel.pure ⟨rfl, by simp [hsync.1], hsync.2⟩

private theorem eqDist_allocSlot {α : Type} [DecidableEq I] [SampleableType K] (M_sess : ℕ) (Ik : I)
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl)
    (fL : K → ℕ → HM nilSpec (LState T Sig K I) α)
    (fR : (K × ℕ) → SlotHM T Sig K I α)
    (hf : ∀ k idx s₁ s₂ t', LazySlotSyncPaper s₁ s₂ t' →
      SlotEq ((fL k idx).run s₁) ((fR (k, idx)).run s₂) t') :
    SlotEq ((lookupFL Ik >>= fun k => regSess Ik >>= fun idx => fL k idx).run hLoc)
      ((allocSlot M_sess Ik >>= fR).run st) tbl := by
  dsimp only [lookupFL, allocSlot]
  conv_lhs => rw [bind_assoc, StateT.run_bind, StateT.run_get, pure_bind]
  conv_rhs => rw [bind_assoc, StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [hsync.1]
  cases hLoc.table.lookup Ik with
  | some k =>
    simp only [bind_assoc, pure_bind]
    exact eqDist_bind (eqDist_regSessSlot Ik hsync) fun idx s₁ s₂ t' hs => hf k idx s₁ s₂ t' hs
  | none =>
    simp only [bind_assoc]
    refine eqDist_bind (eqDist_sampleOrSlot M_sess hLoc.sessions.length hsync) fun k _ _ _ hs₁ => ?_
    conv_lhs => rw [StateT.run_bind, StateT.run_modify, pure_bind]
    conv_rhs => rw [StateT.run_bind, StateT.run_modify, pure_bind]
    simp only [bind_assoc, pure_bind]
    exact eqDist_bind (eqDist_regSessSlot Ik ⟨by simp [hs₁.1], hs₁.2⟩) fun idx s₁ s₂ t' hs₂ =>
      hf k idx s₁ s₂ t' hs₂

private theorem eqDist_rootSlotL {KR α : Type} [DecidableEq I] [SampleableType I]
    [SampleableType K] (prng : PRFPRNG KR Sig I K) (mo : Mode) (M_sess ep : ℕ) (Ik : I) (σ : Sig)
    {hLoc : LState T Sig K I} {st : LocalSlotState T Sig K I} {tbl : ℕ → Option K}
    (hsync : LazySlotSyncPaper hLoc st tbl)
    (fL : (Sig × K × Option I) → Option ℕ → HM nilSpec (LState T Sig K I) α)
    (fR : (Sig × K × Option ℕ) → SlotHM T Sig K I α)
    (hf : ∀ σ' k sid idx? s₁ s₂ t', LazySlotSyncPaper s₁ s₂ t' →
      SlotEq ((fL (σ', k, sid) idx?).run s₁) ((fR (σ', k, idx?)).run s₂) t') :
    SlotEq
      ((rootL prng mo ep Ik σ >>= fun r => regSessOf r.2.2 >>= fun idx? => fL r idx?).run hLoc)
      ((rootSlotL prng mo M_sess ep Ik σ >>= fR).run st) tbl := by
  dsimp only [rootL, rootSlotL]
  split
  · simp only [pure_bind, regSessOf]
    exact hf _ _ none none hLoc st tbl hsync
  · split
    · split
      · simp only [bind_assoc]
        refine eqDist_bind (eqDist_sampleT_lazyKey hsync) fun Ir _ _ _ hs₁ => ?_
        conv_rhs => rw [StateT.run_bind, StateT.run_get, pure_bind]
        rw [hs₁.1]
        refine eqDist_bind (eqDist_sampleOrSlot M_sess _ hs₁) fun k _ _ _ hs₂ => ?_
        simp only [pure_bind, regSessOf, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
        exact eqDist_bind (eqDist_regSessSlot Ir hs₂) fun idx s₁ s₂ t' hs₃ =>
          hf _ k (some Ir) (some idx) s₁ s₂ t' hs₃
      · simp only [bind_assoc, pure_bind, regSessOf, map_eq_bind_pure_comp, Function.comp_apply]
        exact eqDist_allocSlot M_sess Ik hsync _ _ fun k idx s₁ s₂ t' hs =>
          hf _ k (some Ik) (some idx) s₁ s₂ t' hs
    · split
      · simp only [bind_assoc]
        refine eqDist_bind (eqDist_sampleT_lazyKey hsync) fun _ s₁ s₂ t' hs₁ => ?_
        simp only [pure_bind, regSessOf]
        exact hf _ _ none none s₁ s₂ t' hs₁
      · simp only [pure_bind, regSessOf]
        exact hf _ _ none none hLoc st tbl hsync

section SlotLocalScheme

variable {KC KR Γ SS RS M E CCoins : Type}
  [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)

private theorem hooksSlotLocal_inRange (mo : Mode) (M_sess : ℕ) :
    HooksInRange (sessOffRange M_sess) (fun _ _ => True) (fun _ => True) (fun _ => True)
      (hooksSlotLocal cka prng fs mo M_sess) where
  hInl _ := rfl
  mono _ _ := trivial
  startSend _ ctx P ep γ σ r0 st _ _ := by
    have hsome : ∀ (c : CCoins) (s1 : LocalSlotState T Sig K I),
        OffZeroBound (sessOffRange M_sess)
          (fun z => True ∧ ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → True)
          (((hooksSlotLocal cka prng fs mo M_sess).startSend ctx P ep γ σ (some c)).run s1) :=
      fun c s1 => by
        dsimp only [hooksSlotLocal]
        rw [StateT.run_bind, StateT.run_pure, pure_bind]
        exact off_bind (off_rootSlotL prng mo M_sess ep _ σ s1) fun _ _ => by
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ _ => trivial⟩
    cases r0 with
    | some c => exact hsome c st
    | none =>
      dsimp only [hooksSlotLocal]
      refine off_bind (off_sampleT_st M_sess st) fun c s1 => ?_
      simpa [hooksSlotLocal, StateT.run_bind, StateT.run_pure, pure_bind] using hsome c s1
  startRecv _ _ _ ep γ σ Tn st _ _ := by
    dsimp only [hooksSlotLocal]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    cases (match st.loc.cache ep with
      | some (Tc, σc, k, idx?) => if Tc = Tn then some (σc, k, idx?) else none
      | none => none) with
    | some _ => exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
    | none =>
      dsimp only
      split
      · split
        · exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
        · exact off_bind (off_allocSlot M_sess _ st) fun _ _ =>
            OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
      · exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
  fsSend _ _ _ _ _ _ _ _ _ _ _ := OffZeroBound.pure ⟨trivial, fun _ _ _ => trivial⟩
  fsRecv _ _ _ _ rsv hdr e _ _ _ _ := by
    dsimp only [hooksSlotLocal]
    cases fs.receive rsv.1 hdr e with
    | none => exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
    | some _ =>
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
  commit _ _ _ _ _ _ _ _ _ :=
    OffZeroBound.pure ⟨trivial, fun _ _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩⟩
  reveal _ _ _ _ _ _ _ _ := OffZeroBound.pure trivial

private theorem hooksSlotLocal_eqDist (mo : Mode) (M_sess : ℕ) :
    HooksEqDist (fun _ => LazySlotSyncPaper) (hooksLocal cka prng fs mo)
      (hooksSlotLocal cka prng fs mo M_sess) where
  mono _ h := h
  startSend _ ctx P ep γ σ r0 h₁ h₂ tbl _ hR := by
    have hsome : ∀ (c : CCoins) s₁ s₂ tbl₁, LazySlotSyncPaper s₁ s₂ tbl₁ →
        SlotEq (((hooksLocal cka prng fs mo).startSend ctx P ep γ σ (some c)).run s₁)
          (((hooksSlotLocal cka prng fs mo M_sess).startSend ctx P ep γ σ (some c)).run s₂) tbl₁ :=
      fun c _ _ _ hs₁ => by
        dsimp only [hooksLocal, hooksSlotLocal]
        conv_lhs => rw [StateT.run_bind, StateT.run_pure, pure_bind]
        conv_rhs => rw [StateT.run_bind, StateT.run_pure, pure_bind]
        exact eqDist_rootSlotL prng mo M_sess ep _ σ hs₁ _ _ fun _ _ _ _ _ _ _ hs₂ => by
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
          exact EqDistRel.pure ⟨rfl, by simp [hs₂.1], hs₂.2⟩
    cases r0 with
    | some c => exact hsome c h₁ h₂ tbl hR
    | none =>
      dsimp only [hooksLocal, hooksSlotLocal]
      refine eqDist_bind (eqDist_sampleT_lazyKey hR) fun c s₁ s₂ tbl₁ hs₁ => ?_
      simpa [hooksLocal, hooksSlotLocal, StateT.run_bind, StateT.run_pure, pure_bind] using
        hsome c s₁ s₂ tbl₁ hs₁
  startRecv _ _ _ ep γ σ Tn h₁ h₂ tbl _ hR := by
    dsimp only [hooksLocal, hooksSlotLocal]
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [hR.1]
    have hmiss : SlotEq
        ((if mo.auth && decide (ep = mo.tStar) then
            if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
            else do
              let kk := cka.receive γ Tn
              let k' ← lookupFL kk.2
              let idx ← regSess kk.2
              return some (some (kk.1, (prng.up σ kk.2).1, fs.initReceiver k', some idx))
          else pure (some none) : HM nilSpec (LState T Sig K I) _).run h₁)
        ((if mo.auth && decide (ep = mo.tStar) then
            if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
            else do
              let kk := cka.receive γ Tn
              let (k', idx) ← allocSlot M_sess kk.2
              return some (some (kk.1, (prng.up σ kk.2).1, fs.initReceiver k', some idx))
          else pure (some none) : SlotHM T Sig K I _).run h₂) tbl := by
      split
      · split
        · exact eqDist_pure hR
        · exact eqDist_allocSlot M_sess _ hR _ _ fun _ _ _ _ _ hs => eqDist_pure hs
      · exact eqDist_pure hR
    cases h₁.cache ep with
    | none => exact hmiss
    | some entry =>
      rcases entry with ⟨Tc, σc, k, idx?⟩
      by_cases hT : Tc = Tn
      · simp only [hT, ↓reduceIte]
        exact eqDist_pure hR
      · simp only [hT, ↓reduceIte]
        exact hmiss
  fsSend _ _ _ _ _ _ _ _ _ _ _ hR := EqDistRel.pure ⟨rfl, hR⟩
  fsRecv _ _ _ _ rsv hdr e _ h₁ h₂ tbl hR := by
    dsimp only [hooksLocal, hooksSlotLocal]
    cases fs.receive rsv.1 hdr e with
    | none => exact EqDistRel.pure ⟨rfl, hR⟩
    | some _ =>
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
      exact EqDistRel.pure ⟨rfl, by simp [hR.1], hR.2⟩
  commit_pure _ _ _ new := ⟨some new, rfl, rfl⟩
  reveal _ _ _ _ _ _ _ hR := EqDistRel.pure ⟨rfl, hR⟩

variable [DecidableEq M] [DecidableEq E] [Inhabited E] [SampleableType KR] [SampleableType KC]

private def localAuthDFOpt (shift? : Option ℕ) (lam : I) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := partyPair (vA, vB), b := false }
    let r ← simulateQ lImpl
      ((simulateQ (implEDFOpt shift? (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip
        mo.cfg mo.policy) A).run { g, h })
    pure (authOut (2 + Δcka) mo.policy r.2)

end SlotLocalScheme

end SlotLocalEquiv

private theorem outer_slot_and_multiSessReal_bridge
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (shift? : Option ℕ)
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (hshift : ∀ l, shift? = some l → l < t)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (locGame : ProbComp Bool)
    (redMulti : Bool → TComp (FSMultiSpec pSS pRS Pt (LibsignalMsgPublicPart × Plain ℓ) pCt) Bool)
    (hLoc : localAuthDFOpt (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) shift? lam Δcka qep tL t A = locGame)
    (hRed : ∀ la, redFSAuthDFOptMulti shift? (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A = redMulti la)
    (hRedOff : ∀ la, (redMulti la).IsQueryBoundP (fun u => sessOffRange (2 * q + 2) u = true) 0) :
    let Adv := fun la => multiSessPubToAD protoSignalCodec (redMulti la)
    𝒟[locGame] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  let M_sess := 2 * q + 2
  let cka := dhScheme Dh
  let prng := rootPRNG C.F encPt
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  let mo : Mode := ⟨true, tL, t⟩
  have hAdv : (fun la => multiSessPubToAD protoSignalCodec
      (redFSAuthDFOptMulti shift? cka prng fs lam Δcka qep la tL t A)) = Adv :=
    funext fun la => congrArg (multiSessPubToAD protoSignalCodec) (hRed la)
  have hEager : 𝒟[localAuthDFOpt cka prng fs shift? lam Δcka qep tL t A] =
      𝒟[sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) 0 M_sess >>= fun ks =>
          simulateQ (keySlotFixedImpl ks)
            (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A)] := by
    have hOff : (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A).IsQueryBoundP
        (fun u => sessOffRange M_sess u = true) 0 := by
      have hA : A.IsQueryBoundP (fun x => x.isRight = true) q :=
        hq.of_imp fun
          | .inl _, h => nomatch h
          | .inr _, _ => rfl
      apply OffZeroBound.to_isQueryBoundP (post := fun _ => True)
      have hInitOff : OffZeroBound (sessOffRange M_sess) (fun _ => True)
          ((initSlotLocal cka prng fs lam mo M_sess).run {}) :=
        off_bind (off_sampleT_st M_sess {}) fun kr s1 =>
          off_bind (off_sampleT_st M_sess s1) fun _ s2 =>
            off_bind (off_rootSlotL prng mo M_sess 0 lam (prng.init kr) s2) fun _ _ =>
              OffZeroBound.pure trivial
      dsimp only [localAuthDFPaperSlot]
      refine hInitOff.bind fun r _ => ?_
      rcases r with ⟨_ | ⟨vA, vB⟩, h⟩
      · exact OffZeroBound.pure trivial
      · exact (hooksInRange_implEDFOpt_ok (hooksSlotLocal_inRange cka prng fs mo M_sess) shift?
          (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q A hA _
          ⟨fun _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩, trivial⟩).bind
            fun _ _ => OffZeroBound.pure trivial
    have hInit : EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotSyncPaper z₁.2 z₂.1.2 z₂.2)
        (simulateQ lImpl ((initLocal cka prng fs lam mo).run {}))
        ((simulateQ (lazyKeyImpl (BitVec 256)) ((initSlotLocal cka prng fs lam mo M_sess).run {})).run
          (fun _ => none)) :=
      eqDist_bind (eqDist_sampleT_lazyKey (K := BitVec 256) (α := BitVec 256) (R := LazySlotSyncPaper)
          (⟨rfl, fun _ _ => rfl⟩ : LazySlotSyncPaper ({} : LState Pt RootKey (BitVec 256) Pt)
            ({} : LocalSlotState Pt RootKey (BitVec 256) Pt) (fun _ => none))) fun kr _ _ _ hs₁ =>
        eqDist_bind (eqDist_sampleT_lazyKey (K := BitVec 256) (α := BitVec 256) hs₁) fun _ _ _ _ hs₂ =>
          eqDist_rootSlotL prng mo M_sess 0 lam (prng.init kr) hs₂ _ _ fun _ _ _ _ _ _ _ hs₃ =>
            EqDistRel.pure ⟨rfl, hs₃⟩
    have hLazy : 𝒟[localAuthDFOpt cka prng fs shift? lam Δcka qep tL t A] =
        𝒟[Prod.fst <$> (simulateQ (lazyKeyImpl (BitVec 256))
          (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A)).run
          (fun _ => none)] := by
      dsimp only [localAuthDFOpt, localAuthDFPaperSlot]
      rw [map_eq_bind_pure_comp]
      simp only [Function.comp_def, simulateQ_bind, StateT.run_bind, bind_assoc]
      refine hInit _ _ ?_
      rintro ⟨vsL, hL⟩ ⟨⟨vsR, st0⟩, tbl0⟩ ⟨hvs, hs0⟩
      dsimp only at hvs hs0
      subst hvs
      rcases vsL with _ | ⟨vA, vB⟩
      · simp
      · simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
        exact implEDFOpt_eqDist (hooksSlotLocal_eqDist cka prng fs mo M_sess) shift?
          (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy A
          { st := partyPair (vA, vB), b := false } false hL st0 tbl0 hs0
          _ _ fun ⟨_, esL⟩ ⟨⟨_, esR⟩, _⟩ h => by
            dsimp only at h
            simp [authOut, h.2.1, h.2.2.1]
    rw [hLazy, keySlot_lazy_eq_eager 0 M_sess
        (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A) hOff]
    exact evalDist_bind_congr _ _ _ fun ks => by rw [simulateQ_sessLift_keySlotImpl_fst]
  rw [← hLoc, ← hAdv]
  refine le_multiSessRealWinProb_of_perKey C ℓ encT idOf _ _
    (fun ks => simulateQ (keySlotFixedImpl ks)
      (localAuthDFPaperSlot shift? cka prng fs lam Δcka qep M_sess tL t A))
    M_sess 0 (by rw [hEager])
    (fun la => multiSessPubToAD_offRange protoSignalCodec _ M_sess (by
      rw [hRed la]
      exact hRedOff la))
    fun ks bs => by
      rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl,
        simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]
      exact localAuthDFPaper_perKey_coupling (C := C) (Dh := Dh) (ℓ := ℓ) (encPt := encPt)
        (encT := encT) (idOf := idOf) (Δcka := Δcka) (qep := qep) (M_sess := M_sess) (t := t)
        (tL := tL) (ks := ks) (bs := bs) shift? hD lam hℓ q (by omega) hvg hshift A hq hsh

end

end Computational.Proofs.E2E.SessionAuthMultiRealPaper

namespace Computational.Proofs.E2E.SessionAuthMultiReal

public section

open scoped ENNReal MeasureTheory
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart dummyKey lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (healedBy lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Construction (redFSAuthDFPaperMulti runFSMultiDFPaper)
open _root_.CryptoGames.SM.Construction.AuthL11 (localAuthDFPaper runLocDFPaper)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF
  localAuthDFShiftedPaper runLocDFShiftedPaper)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthMultiRealPaper (
  localAuthDFOpt outer_slot_and_multiSessReal_bridge redFSAuthDFOptMulti)
open Computational.Proofs.E2E.SessionAuthMultiRealPaperAux (
  implEDFOpt localAuthDFPaper_eq_zero_of_not_validGuess redFSAuthDFPaperMulti_offRange_gen
  redFSAuthDFShiftedPaperMulti_offRange_gen)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (redFSAuthDFShiftedPaperMulti
  redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- Unshifted single-epoch (`AuthL11.localAuthDFPaper`) post-PRNG local game bounded by the two-mode
(`la = false` + `la = true`) `multiSessRealWinProb` of `redFSAuthDFPaperMulti`. -/
theorem localAuthDFPaper_le_multiSessRealWinProb (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la tL t A)
    𝒟[_root_.CryptoGames.SM.Construction.AuthL11.localAuthDFPaper (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep tL t A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  cases hvg : lastLeakGuessAdmissible (2 + Δcka) tL t with
  | false =>
    rw [localAuthDFPaper_eq_zero_of_not_validGuess
      (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep tL t hvg A]
    exact zero_le
  | true =>
    exact outer_slot_and_multiSessReal_bridge none ℓ C Dh hD encPt encT idOf lam hℓ
      q Δcka qep tL t hvg (fun _ h => by cases h) A hq hsh _ _
      (by
        unfold localAuthDFOpt localAuthDFPaper runLocDFPaper implEDFOpt
        dsimp only
        refine bind_congr fun ⟨vs, _⟩ => ?_
        rcases vs with _ | ⟨_, _⟩
        · rfl
        · rfl)
      (fun _ => by
        unfold redFSAuthDFOptMulti redFSAuthDFPaperMulti runFSMultiDFPaper
        simp only [bind_assoc]
        rfl)
      (fun la => redFSAuthDFPaperMulti_offRange_gen _ _ _ lam q (2 * q + 2) (by omega)
        Δcka qep la tL t A hq)

/-- Shifted single-epoch (`localAuthDFShiftedPaper`, `B2`) post-PRNG local game bounded by the two-mode
(`la = false` + `la = true`) `multiSessRealWinProb` of `redFSAuthDFShiftedPaperMulti`. -/
theorem localAuthDFShiftedPaper_le_multiSessRealWinProb_impl (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka qep l t : ℕ) (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka))
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFShiftedPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t la A)
    𝒟[localAuthDFShiftedPaper (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l (some (l - 1)) t A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  have hvg : lastLeakGuessAdmissible (2 + Δcka) (some (l - 1)) t = true := by
    simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq]
    omega
  have hshift : ∀ l', some l = some l' → l' < t := fun l' h => by
    cases h
    omega
  exact outer_slot_and_multiSessReal_bridge (some l) ℓ C Dh hD encPt encT idOf lam hℓ
    q Δcka qep (some (l - 1)) t hvg hshift A hq hsh _ _
    (by
      unfold localAuthDFOpt localAuthDFShiftedPaper runLocDFShiftedPaper implEDFOpt
      dsimp only
      refine bind_congr fun ⟨vs, _⟩ => ?_
      rcases vs with _ | ⟨_, _⟩
      · rfl
      · rfl)
    (fun _ => by
      unfold redFSAuthDFOptMulti redFSAuthDFShiftedPaperMulti redFSAuthDFShiftedPaperMultiGen
        runFSMultiDFShiftedPaper
      simp only [Bool.not_true, bind_assoc]
      rfl)
    (fun la => redFSAuthDFShiftedPaperMulti_offRange_gen _ _ _ lam q (2 * q + 2) Δcka qep l t
      (by omega) (by omega) la A hq)

end LibsignalBridges

end

end Computational.Proofs.E2E.SessionAuthMultiReal
