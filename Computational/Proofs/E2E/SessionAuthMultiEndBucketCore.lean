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
# Core Bucket Engine & Invariant Proofs for `DeliverForgePaperMultiBucket`

Consolidates the `la = true`, `q = 0`, and `la = false` (`1 ≤ q`, `2 ≤ Δbucket`) ideal-cutoff
invariant preservation proofs for both `redFSAuthDFPaperMultiBucket` and
`redFSAuthDFPaperMultiBucketMode`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiEndBucketCore

public section

open OracleComp (isQueryBoundP_query_bind_iff)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.CKA.DDH (State)
open _root_.CryptoGames.FSAEAD (ReceiveResult challengeQuery corruptSenderQuery deliverQuery
  injectQuery transmitQuery withPub)
open _root_.CryptoGames.FSAEAD.Thm5 (HState corruptSenderH hInit)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (lChainPRG)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult authLosingConditionsAvoided
  healedBy lastLeakGuessAdmissible ltOpt maxOpt)
open _root_.CryptoGames.SM.Construction (
  FSMultiBook FSMultiDFBucketState FSMultiSpec Header bucketAuthCfgGen healEpoch
  hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode inStage2BucketGen
  initFSMultiDFBucketPaper isHonestHdrFSMultiDFBucket liftFSMultiDFBucket lookupMultiDFBucketF
  postLeakDFBucket redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketGen
  redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen regSessMultiDFBucket
  regSessOptMultiDFBucket rootFSMultiDFBucketPaper sampleT)
open _root_.CryptoGames.SM.Construction.DeliverForge (
  MakesAtMostQueriesDF authOutBucket challEBucket corrEPaperBucket deliverForgeE deliverForgeEB1
  dfQueryTargetEpoch engRunDFPaperBucket engRunDFPaperBucketMode implEDFPaperBucket
  implEDFPaperBucketMode implEDFPaperBucketRaw injectEB1 specDF transmitEBucket trivB1
  withWinEpDF withWinEpDFMode)
open _root_.CryptoGames.SM.Engine (
  EState HM Hooks abortE authOut coinsE commitE deliverE injectE liftH vRecv vSend)
open _root_.CryptoVerification.E2E.Signed.SessionWire (hpIdeal)
open Computational.Proofs.E2E.SessionAuthMultiEnd (
  BucketEState BucketHState CT32 CoinOnly EndAdv EndCtx EndDFSpec EndFS EndVP FSPubSpec IdealHSt
  IdleSessInv IdleSessInv.of_hInit MsgPub PubLaSafe PubMultiSpec RS256 SS256 SessStInv
  SessStInv.of_accept_ne SessStInv.of_corruptSender SessStInv.of_idle SessStInv.of_leak_comp
  SessStInv.of_meta_eq SessStInv.of_record_ne SessStInv.of_transmit_record
  corruptSenderH_hpIdeal_false_step_spec deliverH_hpIdeal_false_step_spec healedBy_of_leak
  healedBy_of_safeInj_next idealLazyImpl idealLazyImpl_support_cases inTransit_isSome_of_mem
  injectH_hpIdeal_false_step_spec isCompromised_of_senderCorruptedAt_none
  liftFSMultiDFBucket_run_query_eq liftH_run_eq pubQuery_inject_not_accepted_la runPubIdeal
  runPubIdeal_bind_support_false runPubIdeal_coinsE_support runPubIdeal_liftH_bind_support
  runPubIdeal_query_bind_cs runPubIdeal_query_bind_dl runPubIdeal_query_bind_ij
  runPubIdeal_query_bind_tr tL_mem_of_leak transmitHWith_hpIdeal_false_step_spec)

abbrev BucketHooks (Pt : Type) (ℓ : ℕ) :=
  Hooks (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) (BucketHState Pt)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) SS256 RS256
    (MsgPub ℓ) CT32 (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
    (SS256 ⊕ ℕ) (RS256 ⊕ ℕ)

section BucketCore

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

abbrev mkBucketHk (L Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    BucketHooks Pt ℓ :=
  hooksFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (EndFS Pt C ℓ encT idOf) Δcka Δbucket qep tL par la

abbrev mkBucketModeHk (L Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par la : Bool) : BucketHooks Pt ℓ :=
  hooksFSMultiDFBucketPaperMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (EndFS Pt C ℓ encT idOf) Δcka Δbucket qep gMain tL par la

abbrev hkOfMode (L Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ)
    (par la : Bool) : BucketHooks Pt ℓ :=
  match mode with
  | none => mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par la
  | some gMain => mkBucketModeHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep gMain tL par la

abbrev mkBucketImpl (q Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ)
    (par la : Bool) : QueryImpl (EndDFSpec Pt ℓ)
      (StateT (BucketEState Pt ℓ × Option ℕ) (OracleComp (PubMultiSpec Pt ℓ))) :=
  match mode with
  | none =>
    implEDFPaperBucket (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par la)
      (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par)
  | some gMain =>
    implEDFPaperBucketMode (mkBucketModeHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep gMain tL par la)
      (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) gMain isHonestHdrFSMultiDFBucket

local notation "DDHSt" => State (BitVec 256) Pt
local notation "bPRNG" => rootPRNG C.F encPt
local notation "bFS" => EndFS Pt C ℓ encT idOf
local notation "bHk" => mkBucketHk C ℓ Dh encPt encT idOf
local notation "bModeHk" => mkBucketModeHk C ℓ Dh encPt encT idOf
local notation "bRun" => runPubIdeal C ℓ encT idOf
local notation "bLa" => PubLaSafe C ℓ encT idOf
local notation "bLazy" => idealLazyImpl C ℓ encT idOf

private theorem mem_bRun_pure {N : ℕ} {α : Type} {a : α} {rc σ w}
    (hw : w ∈ support (bRun N false (pure a) rc σ)) : w = ((a, rc), σ) := by
  simpa only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] using hw

private theorem mem_bRun_state_pure {N : ℕ} {α β : Type} {a : α} {s : β} {rc σ w}
    (hw : w ∈ support (bRun N false ((pure a : StateT β (OracleComp (PubMultiSpec Pt ℓ)) α).run s) rc σ)) :
    w = (((a, s), rc), σ) :=
  mem_bRun_pure C ℓ encT idOf (by simpa only [StateT.run_pure] using hw)

private theorem upd_proj_eq {α β γ : Type} [DecidableEq α] (f : α → β) (a : α) (v : β)
    (p : β → γ) (hp : p v = p (f a)) (x : α) :
    p (Function.update f a v x) = p (f x) := by
  by_cases h : x = a
  · subst h
    simpa [Function.update_self] using hp
  · simp [Function.update_of_ne h]

private theorem receiverOf_ne_senderOf (t : ℕ) : Party.receiverOf t ≠ Party.senderOf t := by
  cases h : Party.senderOf t
  all_goals simp [Party.receiverOf, Party.other, h]

/-- If `Q` sends in `(g.accept P st' pos).epoch Q` while `P` does not send in `pos.epoch`,
then `accept` did not advance `Q`'s epoch. -/
theorem accept_epoch_eq_of_sendsIn {St Msg C : Type} {g : GameState St Msg C}
    {P Q : Party} {st' : St} {pos : Pos} {u : ℕ}
    (hpos : pos.epoch = u) (hns : P.sendsIn u = false)
    (hs : Q.sendsIn ((g.accept P st' pos).epoch Q) = true) :
    (g.accept P st' pos).epoch Q = g.epoch Q := by
  by_cases hQ : Q = P
  · subst hQ
    simp only [GameState.accept, GameState.delete, Function.update_self, hpos] at hs ⊢
    by_cases hle : u ≤ g.epoch Q
    · exact Nat.max_eq_left hle
    · rw [Nat.max_eq_right (by omega)] at hs
      exact Bool.noConfusion (hns.symm.trans hs)
  · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ]

/-- Unified structural properties of a successful `GameState.epMgmt` transition. -/
theorem epMgmt_step_props {St Msg C : Type} {Δ qep : ℕ} {P : Party} {bad : Bool}
    {g s₁ : GameState St Msg C} (hep : g.epMgmt Δ qep P bad = some s₁)
    (htL_mem : ∀ cur, g.tL = some cur → cur ∈ g.leaks) :
    s₁.win = g.win ∧ s₁.st = g.st ∧ s₁.trans = g.trans ∧ s₁.comp = g.comp ∧
    (∀ Q, Q ≠ P → s₁.epoch Q = g.epoch Q) ∧ (∀ Q, g.epoch Q ≤ s₁.epoch Q) ∧
    s₁.epoch P ≤ g.epoch P + 1 ∧ (∀ Q, Q ≠ P → s₁.idx Q = g.idx Q) ∧
    (s₁.epoch P = g.epoch P → s₁.idx P = g.idx P) ∧
    (∀ cur, s₁.tL = some cur → cur ∈ s₁.leaks) ∧
    ((s₁.leaks = g.leaks ∧ s₁.tL = g.tL) ∨
      (s₁.leaks = maxOpt g.tL (s₁.epoch P) :: g.leaks ∧
        s₁.tL = some (maxOpt g.tL (s₁.epoch P)))) ∧
    (∀ t0, healedBy s₁.tL Δ t0 = true → healedBy g.tL Δ t0 = true) ∧
    ((P.sendsIn (g.epoch P + 1) = true ∧ s₁.epoch P = g.epoch P + 1 ∧ s₁.idx P = 0 ∧
        s₁.epoch P ≤ qep) ∨
     (P.sendsIn (g.epoch P + 1) = false ∧ s₁ = g ∧ s₁.epoch P = g.epoch P)) := by
  unfold GameState.epMgmt at hep
  split_ifs at hep with hs1 hq1 hlk1 hq2
  all_goals cases hep
  on_goal 3 =>
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => le_rfl, Nat.le_succ _, fun _ _ => rfl,
      fun _ => rfl, htL_mem, Or.inl ⟨rfl, rfl⟩, fun _ hh => hh, Or.inr ⟨by grind, rfl, rfl⟩⟩
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, fun Q hQ => by simp [GameState.leak, Function.update_of_ne hQ],
      fun Q => by grind [GameState.leak, Function.update], by simp [GameState.leak],
      fun Q hQ => by simp [GameState.leak, Function.update_of_ne hQ],
      fun h => by simp [GameState.leak] at h, ?_, ?_, ?_,
      Or.inl ⟨hs1, by simp [GameState.leak], by simp [GameState.leak], by grind [GameState.leak]⟩⟩
    · first
        | exact tL_mem_of_leak _
        | exact htL_mem
    · first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr ⟨by simp [GameState.leak], by simp [GameState.leak]⟩
    · first
        | exact fun t0 hh => healedBy_of_leak g _ Δ t0 hh
        | exact fun _ hh => hh

/-- Pure `GameState`/`SessStInv` core for FS-AEAD `deliver`/`inject` acceptance at epoch `t`:
derives `healedBy = false` and `GameState.trivial = true` for unrecorded deliveries, and
preserves `SessStInv` across both no-accept and `GameState.accept` transitions. -/
theorem sessStInv_fsRecv_accept_core {ℓ Δcka t i' : ℕ}
    {g : EndCtx Pt ℓ} {c : Fig8C Pt} {rec : Option (Record (MsgPub ℓ) (Fig8C Pt))}
    {st₀ st' : IdealHSt Pt ℓ}
    (h5₀ : SessStInv Δcka t g st₀)
    (hct_idx : ∀ r ∈ g.trans, r.pos.epoch = t → r.ct.2.1 = r.pos.idx)
    (hend' : st'.1.ended = st₀.1.ended) (hsc' : st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt)
    (hls' : st'.1.lastSentIdx = st₀.1.lastSentIdx)
    (hsub' : ∀ r_fs ∈ st'.1.inTransit, r_fs ∈ st₀.1.inTransit)
    (hcor_or_hit : st₀.1.isCompromised i' = true ∨
      ∃ r_hit ∈ st₀.1.inTransit, r_hit.ad.1 = c.1 ∧ r_hit.ct = c.2 ∧ r_hit.idx = i' ∧
        ∀ r_fs ∈ st'.1.inTransit, r_fs.idx ≠ i') :
    SessStInv Δcka t g st' ∧
    ((g.inTransit (Party.senderOf t) c).isSome = false →
      healedBy g.tL (2 + Δcka) t = false ∧
      (⟨Party.senderOf t, t, i'⟩ ∈ g.comp ∨
        g.trans.any (·.pos == ⟨Party.senderOf t, t, i'⟩) = false) ∧
      g.trivial (2 + Δcka) ⟨Party.senderOf t, t, i'⟩ = true) ∧
    (∀ st_vp pos, pos.epoch = t →
      ((rec = none ∧ (g.inTransit (Party.senderOf t) c).isSome = false) ∨
        ∃ r ∈ g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c) →
      SessStInv Δcka t (g.accept (Party.receiverOf t) st_vp pos) st') := by
  have hmk : ∀ {g' : EndCtx Pt ℓ}, (∀ r ∈ g'.trans, r ∈ g.trans) →
      (∀ r ∈ g'.trans, r.pos ∉ g'.comp → r.pos ∉ g.comp) →
      (healedBy g'.tL (2 + Δcka) t = true → st'.1.senderCorruptedAt = none ∧
        ∀ r_fs ∈ st'.1.inTransit,
          ∃ m, ⟨⟨Party.senderOf t, t, r_fs.idx⟩, m, (r_fs.ad.1, r_fs.ct)⟩ ∈ g'.trans) →
      SessStInv Δcka t g' st' := fun htr hcp hheal =>
    ⟨hend'.trans h5₀.1,
      fun r_fs hr => ⟨(h5₀.2.1 r_fs (hsub' r_fs hr)).1, hls' ▸ (h5₀.2.1 r_fs (hsub' r_fs hr)).2⟩,
      fun r hr he => hls' ▸ h5₀.2.2.1 r (htr r hr) he, hheal,
      fun r hr he hnc =>
        let hs := h5₀.2.2.2.2 r (htr r hr) he (hcp r hr hnc)
        ⟨by simpa [HState.isCompromised, hsc'] using hs.1,
          fun r_fs hr_fs => hs.2 r_fs (hsub' r_fs hr_fs)⟩⟩
  have hhealed_f : (g.inTransit (Party.senderOf t) c).isSome = false →
      healedBy g.tL (2 + Δcka) t = false := fun hnot_tr => by
    cases hh : healedBy g.tL (2 + Δcka) t
    · rfl
    · obtain ⟨hsc0, hit0⟩ := h5₀.2.2.2.1 hh
      rcases hcor_or_hit with hcor | ⟨r_hit, hr_hit, had, hct, _, _⟩
      · grind [isCompromised_of_senderCorruptedAt_none st₀.1 hsc0 i']
      · obtain ⟨_, hm⟩ := hit0 r_hit hr_hit
        grind [inTransit_isSome_of_mem hm rfl (Prod.ext had hct)]
  refine ⟨hmk (fun _ h => h) (fun _ _ h => h)
      (fun hh => ⟨hsc'.trans (h5₀.2.2.2.1 hh).1,
        fun r_fs hr => (h5₀.2.2.2.1 hh).2 r_fs (hsub' r_fs hr)⟩),
    fun hnot_tr => ?_, fun st_vp pos hpos_ep hcase => ?_⟩
  · have hnheal := hhealed_f hnot_tr
    set pos₀ : Pos := ⟨Party.senderOf t, t, i'⟩
    by_cases hcomp : pos₀ ∈ g.comp
    · exact ⟨hnheal, Or.inl hcomp, by simp [GameState.trivial, hcomp]⟩
    · have hany : g.trans.any (·.pos == pos₀) = false := Bool.eq_false_iff.mpr fun hany => by
        rcases List.any_eq_true.mp hany with ⟨r, hr, hpos_beq⟩
        have hpos_eq : r.pos = pos₀ := beq_iff_eq.mp hpos_beq
        obtain ⟨hnc_fs, hct_m⟩ := h5₀.2.2.2.2 r hr (by rw [hpos_eq]) (hpos_eq ▸ hcomp)
        rcases hcor_or_hit with hcor | ⟨r_hit, hr_hit, had, hct, _, _⟩
        · grind
        · have hrc := hct_m r_hit hr_hit (by grind)
          grind [inTransit_isSome_of_mem hr (by rw [hpos_eq]) (hrc.symm.trans (Prod.ext had hct))]
      exact ⟨hnheal, Or.inr hany, by simp [GameState.trivial, pos₀, hany, hnheal]⟩
  · refine hmk (fun _ hr => (List.mem_filter.mp hr).1)
      (fun r hr hnc hc0 => hnc (by
        simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr ⊢
        exact ⟨hc0, hr.2⟩))
      (fun hh => ?_)
    obtain ⟨hsc0, htr0⟩ := h5₀.2.2.2.1 hh
    refine ⟨hsc'.trans hsc0, fun r_fs hr_fs => ?_⟩
    rcases htr0 r_fs (hsub' r_fs hr_fs) with ⟨m0, hm0⟩
    refine ⟨m0, List.mem_filter.mpr ⟨hm0, bne_iff_ne.mpr fun hp_eq => ?_⟩⟩
    rcases hcase with ⟨_, hnot_tr⟩ | ⟨r_d, hr_d, _, rfl, hct_d⟩
    · exact Bool.noConfusion ((hhealed_f hnot_tr).symm.trans hh)
    · rcases hcor_or_hit with hcor | ⟨r_hit, hr_hit, _, hct_h, hidx_h, hdel⟩
      · exact Bool.noConfusion ((isCompromised_of_senderCorruptedAt_none st₀.1 hsc0 i').symm.trans hcor)
      · have hidx_eq : r_hit.idx = r_d.pos.idx :=
          (h5₀.2.1 r_hit hr_hit).1.symm.trans
            ((congrArg Prod.fst (hct_h.trans (congrArg Prod.snd hct_d.symm))).trans
              (hct_idx r_d hr_d hpos_ep))
        exact hdel r_fs hr_fs (by
          have h3 := congrArg Pos.idx hp_eq
          dsimp only at h3
          rw [← hidx_h, hidx_eq, ← h3])

private theorem accept_update_st_self {St Msg C : Type} (g : GameState St Msg C) (P : Party)
    (st' : St) (pos : Pos) :
    { g.accept P st' pos with st := Function.update (g.accept P st' pos).st P st' } =
      g.accept P st' pos := by
  cases g
  simp [GameState.accept, Function.update_idem]

/-- `vRecv` post-condition obligation for `forge_tail_spec` / `engine_deliver_forge_step`. -/
abbrev ForgeVRecvObl {HS : Type} {ℓ : ℕ}
    (P_out : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS → (ℕ → Option (IdealHSt Pt ℓ)) → Prop)
    (capCond : ℕ → Prop) (trivFn : Pos → Bool) (cfg : Config (MsgPub ℓ))
    (P : Party) (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS)
    (w_vr : ((Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) × HS) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  (w_vr.1.1.1 = none → P_out { es with h := w_vr.1.1.2, abort := true } w_vr.2) ∧
  (w_vr.1.1.1 = some none → P_out { es with h := w_vr.1.1.2 } w_vr.2) ∧
  (∀ st' t' i' m', w_vr.1.1.1 = some (some (st', t', i', m')) →
    ((capCond t' ∨ (trivFn ⟨P.other, t', i'⟩ = false ∧ cfg.injectFull t' = false)) →
      P_out { es with h := w_vr.1.1.2 } w_vr.2) ∧
    (¬ capCond t' → trivFn ⟨P.other, t', i'⟩ = true →
      P_out { es with g := es.g.accept P st' ⟨P.other, t', i'⟩, h := w_vr.1.1.2 } w_vr.2) ∧
    (¬ capCond t' → trivFn ⟨P.other, t', i'⟩ = false → cfg.injectFull t' = true →
      P_out { es with g := { es.g with win := true }, h := w_vr.1.1.2 } w_vr.2))

private abbrev ForgeTailK {HS : Type} {ℓ : ℕ}
    (hk : Hooks (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS
      DDHSt Pt (BitVec 256) SS256 RS256 (MsgPub ℓ) CT32 (BitVec 256) DDHSt (BitVec 256)
      (SS256 ⊕ ℕ) (RS256 ⊕ ℕ))
    (Q : Party) (capCond : ℕ → Prop) [DecidablePred capCond]
    (trivFn : Pos → Bool) (cfg : Config (MsgPub ℓ))
    (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS)
    (k : Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) →
      StateT (EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS) (OracleComp (PubMultiSpec Pt ℓ))
        (Option (RecvResult (MsgPub ℓ)))) : Prop :=
  k none = (do
    abortE
    return none) ∧
  k (some none) = pure (some .rejected) ∧
  ∀ st' t' i' m',
    ∃ kc, k (some (some (st', t', i', m'))) =
        (if capCond t' then pure (some .rejected)
         else if trivFn ⟨Q.other, t', i'⟩ then
           commitE hk es.g Q (es.g.st Q) st' ⟨Q.other, t', i'⟩ >>= kc
         else if cfg.injectFull t' then (do
           modify fun es => { es with g := { es.g with win := true } }
           return some .rejected)
         else pure (some .rejected)) ∧
      kc none = pure none ∧
      ∀ s₁, kc (some s₁) = (do
        modify fun es => { es with g := s₁ }
        return some (.accepted t' i' (some m')))

private theorem forge_tail_spec {HS : Type} {N : ℕ}
    {P_out : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS → (ℕ → Option (IdealHSt Pt ℓ)) → Prop}
    (hk : Hooks (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS
      DDHSt Pt (BitVec 256) SS256 RS256 (MsgPub ℓ) CT32 (BitVec 256) DDHSt (BitVec 256)
      (SS256 ⊕ ℕ) (RS256 ⊕ ℕ))
    (hcm : ∀ ctx Q vp vp', hk.commit ctx Q vp vp' = pure (some vp'))
    (P : Party) (c_f : Fig8C Pt) (capCond : ℕ → Prop) [DecidablePred capCond]
    (trivFn : Pos → Bool) (cfg : Config (MsgPub ℓ))
    (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (k : Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) →
      StateT (EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS) (OracleComp (PubMultiSpec Pt ℓ))
        (Option (RecvResult (MsgPub ℓ))))
    (w_f : _)
    (hw_f : w_f ∈ support (bRun N false
      ((liftH (vRecv hk es.g P (es.g.st P) c_f none) >>= k).run es) rc σ))
    (hk_spec : ForgeTailK hk P capCond trivFn cfg es k)
    (hvr : ∀ w_vr ∈ support (bRun N false ((vRecv hk es.g P (es.g.st P) c_f none).run es.h) rc σ),
      ForgeVRecvObl P_out capCond trivFn cfg P es w_vr) :
    P_out w_f.1.1.2 w_f.2 := by
  obtain ⟨hk_none, hk_rej, hk_acc⟩ := hk_spec
  rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw_f with ⟨w_vr, hw_vr, hw_fin⟩
  obtain ⟨hNone, hRej, hAcc⟩ := hvr w_vr hw_vr
  rcases hvr_eq : w_vr.1.1.1 with _ | (_ | ⟨st', t', i', m'⟩)
  · rw [hvr_eq, hk_none] at hw_fin
    obtain rfl := mem_bRun_state_pure C ℓ encT idOf
      (by simpa only [abortE, StateT.run_bind, StateT.run_modify, pure_bind] using hw_fin)
    exact hNone hvr_eq
  · rw [hvr_eq, hk_rej] at hw_fin
    obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw_fin
    exact hRej hvr_eq
  · obtain ⟨hStay, hCommit, hWin⟩ := hAcc st' t' i' m' hvr_eq
    obtain ⟨kc, hkeq, _, hkc_some⟩ := hk_acc st' t' i' m'
    rw [hvr_eq, hkeq] at hw_fin
    by_cases hcap : capCond t'
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hcap, ↓reduceIte] using hw_fin)
      exact hStay (Or.inl hcap)
    cases htriv : trivFn ⟨P.other, t', i'⟩ with
    | true =>
      simp only [hcap, htriv, ↓reduceIte, commitE, hcm, liftH_run_eq, StateT.run_bind, StateT.run_pure,
        pure_bind, hkc_some, StateT.run_modify] at hw_fin
      obtain rfl := mem_bRun_pure C ℓ encT idOf hw_fin
      rw [accept_update_st_self]
      exact hCommit hcap htriv
    | false =>
      cases hinj : cfg.injectFull t' with
      | false =>
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf
          (by simpa only [hcap, htriv, hinj, Bool.false_eq_true, ↓reduceIte] using hw_fin)
        exact hStay (Or.inr ⟨htriv, hinj⟩)
      | true =>
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf
          (by simpa only [hcap, htriv, hinj, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            StateT.run_modify, pure_bind] using hw_fin)
        exact hWin hcap htriv hinj

/-- Direct-style invariant preservation for `deliverE`, `injectE`, `deliverForgeE`, `injectEB1`,
and `deliverForgeEB1` when `es.abort = false`, `es.g.win = false`, and `hk.commit` is identity. -/
theorem engine_deliver_forge_step {HS : Type} {N Δ qep maxSkip : ℕ}
    {P_out : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS → (ℕ → Option (IdealHSt Pt ℓ)) → Prop}
    (hk : Hooks (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS
      DDHSt Pt (BitVec 256) SS256 RS256 (MsgPub ℓ) CT32 (BitVec 256) DDHSt (BitVec 256)
      (SS256 ⊕ ℕ) (RS256 ⊕ ℕ))
    (hcm : ∀ ctx Q vp vp', hk.commit ctx Q vp vp' = pure (some vp'))
    (cfg : Config (MsgPub ℓ)) (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS)
    (hab : es.abort = false) (hwin : es.g.win = false)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (hstay : P_out es σ) :
    (∀ P c w, cfg.deliverWin = false →
      w ∈ support (bRun N false ((deliverE hk maxSkip cfg (P, c)).run es) rc σ) →
      (∀ r_del, es.g.inTransit P.other c = some r_del →
        ∀ w_vr ∈ support (bRun N false ((vRecv hk es.g P (es.g.st P) c (some r_del)).run es.h) rc σ),
          (w_vr.1.1.1 = none → P_out { es with h := w_vr.1.1.2, abort := true } w_vr.2) ∧
          (w_vr.1.1.1 = some none → P_out { es with h := w_vr.1.1.2 } w_vr.2) ∧
          (∀ st' t' i' m', w_vr.1.1.1 = some (some (st', t', i', m')) →
            P_out { es with g := es.g.accept P st' r_del.pos, h := w_vr.1.1.2 } w_vr.2)) →
      P_out w.1.1.2 w.2) ∧
    (∀ P c w,
      w ∈ support (bRun N false ((injectE hk Δ qep cfg (P, c)).run es) rc σ) →
      ((es.g.inTransit P.other c).isSome = false → es.g.safeInj Δ = true →
        ∀ w_vr ∈ support (bRun N false ((vRecv hk es.g P (es.g.st P) c none).run es.h) rc σ),
          ForgeVRecvObl P_out (fun t' => qep + 1 < t') (es.g.trivial Δ) cfg P es w_vr) →
      P_out w.1.1.2 w.2) ∧
    (∀ P c c' w,
      w ∈ support (bRun N false ((deliverForgeE hk Δ qep cfg (P, c, c')).run es) rc σ) →
      (∀ r_ref, es.g.inTransit P.other c = some r_ref →
        (es.g.inTransit P.other c').isSome = false → es.g.comp.contains r_ref.pos = false → c.1 = c'.1 →
        ∀ w_vr ∈ support (bRun N false ((vRecv hk es.g P (es.g.st P) c' none).run es.h) rc σ),
          ForgeVRecvObl P_out (fun t' => (decide (qep + 1 < t') || t' != r_ref.pos.epoch) = true)
            (es.g.trivial Δ) cfg P es w_vr) →
      P_out w.1.1.2 w.2) ∧
    (∀ tStar P c w,
      w ∈ support (bRun N false ((injectEB1 hk qep tStar cfg (P, c)).run es) rc σ) →
      ((es.g.inTransit P.other c).isSome = false → es.g.safeInj 2 = true →
        ∀ w_vr ∈ support (bRun N false ((vRecv hk es.g P (es.g.st P) c none).run es.h) rc σ),
          ForgeVRecvObl P_out (fun t' => qep + 1 < t') (trivB1 tStar es.g) cfg P es w_vr) →
      P_out w.1.1.2 w.2) ∧
    (∀ tStar P c c' w,
      w ∈ support (bRun N false ((deliverForgeEB1 hk qep tStar cfg (P, c, c')).run es) rc σ) →
      (∀ r_ref, es.g.inTransit P.other c = some r_ref →
        (es.g.inTransit P.other c').isSome = false → es.g.comp.contains r_ref.pos = false → c.1 = c'.1 →
        ∀ w_vr ∈ support (bRun N false ((vRecv hk es.g P (es.g.st P) c' none).run es.h) rc σ),
          ForgeVRecvObl P_out (fun t' => (decide (qep + 1 < t') || t' != r_ref.pos.epoch) = true)
            (trivB1 tStar es.g) cfg P es w_vr) →
      P_out w.1.1.2 w.2) := by
  refine ⟨fun P c w hdw hw hvr => ?_, fun P c w hw hvr => ?_, fun P c c' w hw hvr => ?_,
    fun tStar P c w hw hvr => ?_, fun tStar P c c' w hw hvr => ?_⟩
  on_goal 1 =>
    simp only [deliverE, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
    cases hit : es.g.inTransit P.other c with
    | none =>
      obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hit] using hw)
      exact hstay
    | some r_del =>
      simp only [hit] at hw
      rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_vr, hw_vr, hw_fin⟩
      obtain ⟨hNone, hRej, hAcc⟩ := hvr r_del hit w_vr hw_vr
      rcases hvr_eq : w_vr.1.1.1 with _ | (_ | ⟨st', t', i', m'⟩)
      · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
          (by simpa only [hvr_eq, abortE, StateT.run_bind, StateT.run_modify, pure_bind] using hw_fin)
        exact hNone hvr_eq
      · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
          (by simpa only [hvr_eq, hdw, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hw_fin)
        exact hRej hvr_eq
      · simp only [hvr_eq, hdw, Bool.false_and, Bool.false_eq_true, ↓reduceIte, commitE, hcm,
          liftH_run_eq, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify] at hw_fin
        obtain rfl := mem_bRun_pure C ℓ encT idOf hw_fin
        simpa only [accept_update_st_self] using hAcc st' t' i' m' hvr_eq
  on_goal 1 =>
    simp only [injectE, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, Bool.false_or] at hw
  on_goal 3 =>
    simp only [injectEB1, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, Bool.false_or] at hw
  on_goal 2 =>
    simp only [deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
  on_goal 4 =>
    simp only [deliverForgeEB1, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
  on_goal 1 =>
    split_ifs at hw with hguard
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw
      exact hstay
    exact forge_tail_spec C ℓ encT idOf hk hcm P c (fun t' => qep + 1 < t') (es.g.trivial Δ) cfg
      es rc σ _ w hw ⟨rfl, rfl, fun _ _ _ _ => ⟨_, rfl, rfl, fun _ => rfl⟩⟩ (hvr (by grind) (by grind))
  on_goal 2 =>
    split_ifs at hw with hguard
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw
      exact hstay
    exact forge_tail_spec C ℓ encT idOf hk hcm P c (fun t' => qep + 1 < t') (trivB1 tStar es.g) cfg
      es rc σ _ w hw ⟨rfl, rfl, fun _ _ _ _ => ⟨_, rfl, rfl, fun _ => rfl⟩⟩ (hvr (by grind) (by grind))
  all_goals
    rcases hit_c : es.g.inTransit P.other c with _ | r_ref
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hit_c] using hw)
      exact hstay
    simp only [hit_c] at hw
    split_ifs at hw with hguard
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw
      exact hstay
    exact forge_tail_spec C ℓ encT idOf hk hcm P c'
      (fun t' => (decide (qep + 1 < t') || t' != r_ref.pos.epoch) = true) _ cfg
      es rc σ _ w hw ⟨rfl, rfl, fun _ _ _ _ => ⟨_, rfl, rfl, fun _ => rfl⟩⟩
      (hvr r_ref hit_c (by grind) (by grind) (by grind))

private theorem ideal_corruptSender_guard {HS : Type} {N sIdx : ℕ} {α : Type}
    (book : HS → ℕ → Option (FSMultiBook Pt CT32))
    (updBook : HS → (ℕ → Option (FSMultiBook Pt CT32)) → HS)
    (hupd_upd : ∀ s b₁ b₂, updBook (updBook s b₁) b₂ = updBook s b₂)
    (liftQ : ℕ → ∀ {β : Type}, OracleComp (unifSpec + FSPubSpec Pt ℓ) β →
      HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS β)
    (hliftQ : ∀ idx (q₀ : (FSPubSpec Pt ℓ).Domain) h,
      (liftQ idx (query (spec := unifSpec + FSPubSpec Pt ℓ) (Sum.inr q₀))).run h =
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨idx, q₀⟩) >>= fun a => pure (a, h)))
    (cond : Bool) (hs₁ : HS) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (k_cs : Option SS256 → HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS (Option α))
    (comp_no : HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS (Option α))
    (w) (hw : w ∈ support (bRun N false
      ((if cond then
          liftQ sIdx (corruptSenderQuery (ReceiverState := RS256)
            (AssocData := Header Pt) (Message := MsgPub ℓ) (Ciphertext := CT32)) >>= k_cs
        else comp_no).run hs₁) rc σ))
    (hk_cs_none : k_cs none = pure none)
    (hk_cs_some : ∀ ss, k_cs (some ss) = (do
      modify fun s =>
        updBook s (Function.update (book s) sIdx (some { (book s sIdx).getD {} with sCorr := true }))
      comp_no)) :
    (w.1.1.1 = none ∧ w.1.1.2 = hs₁ ∧ ∀ j, j ≠ sIdx → w.2 j = σ j) ∨
    ∃ hs_c σ_c, (hs_c = hs₁ ∨ ∃ b', hs_c = updBook hs₁ b') ∧ (∀ b, updBook hs_c b = updBook hs₁ b) ∧
      (∀ j, j ≠ sIdx → σ_c j = σ j) ∧
      ((cond = false ∧ hs_c = hs₁ ∧ σ_c = σ) ∨
       (cond = true ∧ ∃ st₀ st₁ ss, σ_c = Function.update σ sIdx (some st₁) ∧
         ((σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ sIdx = some st₀) ∧
         (some ss, st₁) ∈ support ((corruptSenderH (lChainPRG C.F) (hpIdeal N false) () :
           StateT (IdealHSt Pt ℓ) ProbComp _).run st₀))) ∧
      w ∈ support (bRun N false (comp_no.run hs_c) rc σ_c) := by
  cases cond with
  | false =>
    exact Or.inr ⟨hs₁, σ, Or.inl rfl, fun _ => rfl, fun _ _ => rfl, Or.inl ⟨rfl, rfl, rfl⟩,
      by simpa only [Bool.false_eq_true, ↓reduceIte] using hw⟩
  | true =>
    simp only [↓reduceIte, StateT.run_bind, corruptSenderQuery] at hw
    rw [hliftQ] at hw
    rcases runPubIdeal_query_bind_cs C ℓ encT idOf N sIdx hs₁ _ rc σ hw with ⟨u_cs, hu_cs, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu_cs with
      ⟨st₀, st₁, hu2, hst₀, hu_spec⟩
    rw [hu2] at hwu
    rcases hu1 : u_cs.1 with _ | ss
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hu1, hk_cs_none] using hwu)
      exact Or.inl ⟨rfl, rfl, fun j hj => Function.update_of_ne hj _ _⟩
    · simp only [hu1, hk_cs_some, StateT.run_bind, StateT.run_modify, pure_bind] at hwu
      exact Or.inr ⟨_, Function.update σ sIdx (some st₁), Or.inr ⟨_, rfl⟩, fun b => hupd_upd hs₁ _ b,
        fun j hj => Function.update_of_ne hj _ _,
        Or.inr ⟨rfl, st₀, st₁, ss, rfl, hst₀, hu1 ▸ hu_spec⟩, hwu⟩

/-- Unified `runPubIdeal` (`la = false`) step preservation for `.inr s₀` `fsSend` across
`hooksFSMultiDFBucketPaper` and `hooksFSMulti`. -/
theorem ideal_fsSend_book_step {HS : Type} {N Δcka u s₀ : ℕ}
    (book : HS → ℕ → Option (FSMultiBook Pt CT32))
    (updBook : HS → (ℕ → Option (FSMultiBook Pt CT32)) → HS)
    (hupd_upd : ∀ s b₁ b₂, updBook (updBook s b₁) b₂ = updBook s b₂)
    (liftQ : ℕ → ∀ {α : Type}, OracleComp (unifSpec + FSPubSpec Pt ℓ) α →
      HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS α)
    (hliftQ : ∀ idx (q₀ : (FSPubSpec Pt ℓ).Domain) h,
      (liftQ idx (query (spec := unifSpec + FSPubSpec Pt ℓ) (Sum.inr q₀))).run h =
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨idx, q₀⟩) >>= fun a => pure (a, h)))
    (P : Party) (s₁ : EndCtx Pt ℓ) (hdr : Header Pt) (pm : MsgPub ℓ)
    (hs₁ : HS) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (k_cs : Option SS256 →
      HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS (Option ((SS256 ⊕ ℕ) × CT32)))
    (comp_no : HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS (Option ((SS256 ⊕ ℕ) × CT32)))
    (k_tr : Option CT32 →
      HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS (Option ((SS256 ⊕ ℕ) × CT32)))
    (w) (hw : w ∈ support (bRun N false
      ((if !(s₁.safeCh (2 + Δcka) P) && !((book hs₁ s₀).getD {}).sCorr then
          liftQ s₀ (corruptSenderQuery (ReceiverState := RS256)
            (AssocData := Header Pt) (Message := MsgPub ℓ) (Ciphertext := CT32)) >>= k_cs
        else comp_no).run hs₁) rc σ))
    (hk_cs_none : k_cs none = pure none)
    (hk_cs_some : ∀ ss, k_cs (some ss) = (do
      modify fun s =>
        updBook s (Function.update (book s) s₀ (some { (book s s₀).getD {} with sCorr := true }))
      comp_no))
    (hcomp_no : comp_no =
      (liftQ s₀ (transmitQuery (SenderState := SS256) (ReceiverState := RS256) hdr pm) >>= k_tr))
    (hk_tr_none : k_tr none = pure none)
    (hk_tr_some : ∀ e, k_tr (some e) = (do
      modify fun s =>
        let b := (book s s₀).getD {}
        updBook s (Function.update (book s) s₀
          (some { b with fsCount := b.fsCount + 1, fsTrans := (b.fsCount + 1, hdr, e) :: b.fsTrans }))
      return some (.inr s₀, e))) :
    (w.1.1.2 = hs₁ ∨ ∃ b', w.1.1.2 = updBook hs₁ b') ∧ (∀ j, j ≠ s₀ → w.2 j = σ j) ∧
    (w.1.1.1 = none ∨
     ∃ e, w.1.1.1 = some (.inr s₀, e) ∧
       (P = Party.senderOf u → s₁.epoch (Party.senderOf u) = u →
         ((σ s₀ = none ∧ s₁.idx (Party.senderOf u) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ u)) ∨
           ∃ st₀, σ s₀ = some st₀ ∧ st₀.1.lastSentIdx = s₁.idx (Party.senderOf u) ∧
             SessStInv Δcka u s₁ st₀) →
         ∃ st₂, w.2 = Function.update σ s₀ (some st₂) ∧ e.1 = s₁.idx (Party.senderOf u) + 1 ∧
           st₂.1.lastSentIdx = s₁.idx (Party.senderOf u) + 1 ∧
           ∀ st', SessStInv Δcka u (s₁.record (2 + Δcka) (Party.senderOf u) st'
             ⟨⟨Party.senderOf u, u, s₁.idx (Party.senderOf u) + 1⟩, pm, (hdr, e)⟩ false) st₂)) := by
  let Pre (σ_m : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
    P = Party.senderOf u ∧ s₁.epoch (Party.senderOf u) = u ∧
    ((σ_m s₀ = none ∧ s₁.idx (Party.senderOf u) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ u)) ∨
      ∃ st₁, σ_m s₀ = some st₁ ∧ st₁.1.lastSentIdx = s₁.idx (Party.senderOf u) ∧ SessStInv Δcka u s₁ st₁)
  have hpre_st : ∀ {σ_m st₀}, Pre σ_m →
      ((σ_m s₀ = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ_m s₀ = some st₀) →
      st₀.1.lastSentIdx = s₁.idx (Party.senderOf u) ∧ SessStInv Δcka u s₁ st₀ := by
    rintro σ_m st₀ ⟨_, _, hpre⟩ (⟨_, b, rfl⟩ | hsm')
    · rcases hpre with ⟨_, hidx0, hno_t⟩ | ⟨_, hsm, _⟩
      · exact ⟨hidx0.symm, SessStInv.of_idle (IdleSessInv.of_hInit b) hno_t⟩
      · grind
    · rcases hpre with ⟨hn, _⟩ | ⟨_, hsm, hls, hinv⟩
      · grind
      · exact Option.some.inj (hsm.symm.trans hsm') ▸ ⟨hls, hinv⟩
  rcases ideal_corruptSender_guard C ℓ encT idOf book updBook hupd_upd liftQ hliftQ _ hs₁ rc σ k_cs comp_no
      w hw hk_cs_none hk_cs_some with
    ⟨h1, h2, h3⟩ | ⟨hs_m, σ_m, hhs_m, hhs_upd, hσ_ne, hcs_cases, hw_tr⟩
  · exact ⟨Or.inl h2, h3, Or.inl h1⟩
  · have hpre_m : Pre σ → Pre σ_m := fun hP => by
      rcases hcs_cases with ⟨_, _, rfl⟩ | ⟨hcond, st₀, st₁, ss, rfl, hst₀, hu_spec⟩
      · exact hP
      · obtain ⟨hls₀, hinv₀⟩ := hpre_st hP hst₀
        obtain ⟨_, hend₁, hsc₁, hls₁, hit₁⟩ :=
          corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st₁ (some ss) hinv₀.1 hu_spec
        exact ⟨hP.1, hP.2.1, Or.inr ⟨st₁, Function.update_self _ _ _, hls₁.trans hls₀,
          hinv₀.of_corruptSender rfl (fun _ h => h) (by grind [GameState.safeCh]) hend₁ hsc₁ hls₁ hit₁⟩⟩
    rw [hcomp_no, StateT.run_bind] at hw_tr
    simp only [transmitQuery] at hw_tr
    rw [hliftQ] at hw_tr
    rcases runPubIdeal_query_bind_tr C ℓ encT idOf N s₀ hdr pm hs_m _ rc σ_m hw_tr with ⟨u_t, hu_t, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ_m s₀) hu_t with
      ⟨st₁, st₂, hu2, hst₁, hu_spec⟩
    rw [hu2] at hwu
    have hne : ∀ j, j ≠ s₀ → Function.update σ_m s₀ (some st₂) j = σ j := fun j hj =>
      (Function.update_of_ne hj _ _).trans (hσ_ne j hj)
    rcases hu1 : u_t.1 with _ | e
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hu1, hk_tr_none] using hwu)
      exact ⟨hhs_m, hne, Or.inl rfl⟩
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
        (by simpa only [hu1, hk_tr_some, StateT.run_bind, StateT.run_modify, pure_bind] using hwu)
      refine ⟨Or.inr ⟨_, hhs_upd _⟩, hne, Or.inr ⟨e, rfl, fun hPs hep_s₁ hpre₀ => ?_⟩⟩
      obtain ⟨hls₁, hinv₁⟩ := hpre_st (hpre_m ⟨hPs, hep_s₁, hpre₀⟩) hst₁
      obtain ⟨rawCt, hu1', hend₂, hsc₂, hls₂, hit₂⟩ :=
        transmitHWith_hpIdeal_false_step_spec _ _ _ N ((hdr, pm.1), pm.2) st₁ st₂ u_t.1 hinv₁.1 hu_spec
      have he_eq : e = (s₁.idx (Party.senderOf u) + 1, rawCt) :=
        Option.some.inj (hu1.symm.trans (by simpa only [hls₁] using hu1'))
      exact ⟨st₂, funext fun j => by grind [hne j, Function.update], congrArg Prod.fst he_eq,
        hls₂.trans (congrArg (· + 1) hls₁),
        fun st' => he_eq ▸ hinv₁.of_transmit_record hep_s₁ hls₁ hend₂ hsc₂ hls₂ hit₂ st'⟩

/-- Postcondition of `ideal_fsRecv_book_step` for `.inr sIdx` `fsRecv`. -/
abbrev IdealFsRecvOut {HS : Type} {ℓ : ℕ}
    (updBook : HS → (ℕ → Option (FSMultiBook Pt CT32)) → HS)
    (sIdx : ℕ) (c : Fig8C Pt) (hs₁ : HS) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (Inv : (ℕ → Option (IdealHSt Pt ℓ)) → Prop)
    (w : ((Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × HS) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  (w.1.1.2 = hs₁ ∨ ∃ b', w.1.1.2 = updBook hs₁ b') ∧ (∀ j, j ≠ sIdx → w.2 j = σ j) ∧
  (w.1.1.1 = none ∨ (w.1.1.1 = some none ∧ (Inv σ → Inv w.2)) ∨
   ∃ i' m', w.1.1.1 = some (some (.inr sIdx, i', m')) ∧
     (Inv σ → ∃ σc st₀ st', Inv σc ∧ w.2 = Function.update σc sIdx (some st') ∧
       ((σc sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σc sIdx = some st₀) ∧
       st'.1.ended = st₀.1.ended ∧ st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt ∧
       st'.1.lastSentIdx = st₀.1.lastSentIdx ∧ (∀ r ∈ st'.1.inTransit, r ∈ st₀.1.inTransit) ∧
       (st₀.1.isCompromised i' = true ∨
         ∃ r_hit ∈ st₀.1.inTransit, r_hit.ad.1 = c.1 ∧ r_hit.ct = c.2 ∧ r_hit.idx = i' ∧
           ∀ r ∈ st'.1.inTransit, r.idx ≠ i')))

/-- Unified `runPubIdeal` (`la = false`) step preservation for `.inr sIdx` `fsRecv` across
`hooksFSMultiDFBucketPaper` and `hooksFSMulti`. -/
theorem ideal_fsRecv_book_step {HS : Type} {N Δcka t sIdx : ℕ}
    (book : HS → ℕ → Option (FSMultiBook Pt CT32))
    (updBook : HS → (ℕ → Option (FSMultiBook Pt CT32)) → HS)
    (hupd_upd : ∀ s b₁ b₂, updBook (updBook s b₁) b₂ = updBook s b₂)
    (liftQ : ℕ → ∀ {α : Type}, OracleComp (unifSpec + FSPubSpec Pt ℓ) α →
      HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS α)
    (hliftQ : ∀ idx (q₀ : (FSPubSpec Pt ℓ).Domain) h,
      (liftQ idx (query (spec := unifSpec + FSPubSpec Pt ℓ) (Sum.inr q₀))).run h =
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨idx, q₀⟩) >>= fun a => pure (a, h)))
    (ctx : EndCtx Pt ℓ) (c : Fig8C Pt) (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (hs₁ : HS) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (Inv : (ℕ → Option (IdealHSt Pt ℓ)) → Prop)
    (hct_idx : Inv σ → ∀ st₀, σ sIdx = some st₀ → ∀ r ∈ st₀.1.inTransit, r.ct.1 = r.idx)
    (hcs : Inv σ → healedBy ctx.tL (2 + Δcka) t = false →
      ∀ st₀ st₁ ss, ((σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ sIdx = some st₀) →
        (some ss, st₁) ∈ support ((corruptSenderH (lChainPRG C.F) (hpIdeal N false) () :
          StateT (IdealHSt Pt ℓ) ProbComp _).run st₀) →
        Inv (Function.update σ sIdx (some st₁)))
    (hmeta : ∀ σc st₀ st', Inv σc →
      ((σc sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σc sIdx = some st₀) →
      st'.1.ended = st₀.1.ended → st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt →
      st'.1.lastSentIdx = st₀.1.lastSentIdx → st'.1.inTransit = st₀.1.inTransit →
      Inv (Function.update σc sIdx (some st')))
    (matched : Option (ℕ × Header Pt × CT32))
    (k_cs : Option SS256 →
      HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS
        (Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ))))
    (comp_no : HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS
      (Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ))))
    (k_dl k_ij : Option (ReceiveResult (MsgPub ℓ)) →
      HM (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS
        (Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ))))
    (w) (hw : w ∈ support (bRun N false
      ((if matched.isNone && !(healedBy ctx.tL (2 + Δcka) t) && !((book hs₁ sIdx).getD {}).sCorr then
          liftQ sIdx (corruptSenderQuery (ReceiverState := RS256)
            (AssocData := Header Pt) (Message := MsgPub ℓ) (Ciphertext := CT32)) >>= k_cs
        else comp_no).run hs₁) rc σ))
    (hk_cs_none : k_cs none = pure none)
    (hk_cs_some : ∀ ss, k_cs (some ss) = (do
      modify fun s =>
        updBook s (Function.update (book s) sIdx (some { (book s sIdx).getD {} with sCorr := true }))
      comp_no))
    (hcomp_dl : matched.isSome = true →
      comp_no = (liftQ sIdx (deliverQuery (SenderState := SS256) (ReceiverState := RS256) c.1 c.2) >>= k_dl))
    (hcomp_ij : matched.isSome = false →
      comp_no = (liftQ sIdx (injectQuery (SenderState := SS256) (ReceiverState := RS256) c.1 c.2) >>= k_ij))
    (hk_res : ∀ k, (k = k_dl ∨ k = k_ij) →
      k none = pure none ∧ k (some .rejected) = pure (some none) ∧
      ∀ i mo', k (some (.accepted i mo')) = (do
        let _ ← get
        let drop := (matched.map (·.1)).getD i
        modify fun s =>
          let b := (book s sIdx).getD {}
          updBook s (Function.update (book s) sIdx
            (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }))
        match mo', rec with
        | some m, _ => return some (some (.inr sIdx, i, m))
        | none, some r => return some (some (.inr sIdx, i, r.msg))
        | none, none => return none)) :
    IdealFsRecvOut updBook sIdx c hs₁ σ Inv w := by
  have hAfterQ : ∀ {hs_q σ_q k_q u_res p_pub st₀ st'},
      (hs_q = hs₁ ∨ ∃ b', hs_q = updBook hs₁ b') → (∀ b, updBook hs_q b = updBook hs₁ b) →
      (∀ j, j ≠ sIdx → σ_q j = σ j) → (Inv σ → Inv σ_q) →
      ((σ_q sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ_q sIdx = some st₀) →
      (k_q = k_dl ∨ k_q = k_ij) →
      w ∈ support (bRun N false ((k_q (u_res.map (withPub p_pub))).run hs_q) rc
        (Function.update σ_q sIdx (some st'))) →
      (u_res = some .rejected → Inv σ_q → Inv (Function.update σ_q sIdx (some st'))) →
      (∀ i mo', u_res = some (.accepted i mo') → Inv σ_q →
        st'.1.ended = st₀.1.ended ∧ st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt ∧
        st'.1.lastSentIdx = st₀.1.lastSentIdx ∧ (∀ r ∈ st'.1.inTransit, r ∈ st₀.1.inTransit) ∧
        (st₀.1.isCompromised i = true ∨
          ∃ r_hit ∈ st₀.1.inTransit, r_hit.ad.1 = c.1 ∧ r_hit.ct = c.2 ∧ r_hit.idx = i ∧
            ∀ r ∈ st'.1.inTransit, r.idx ≠ i)) →
      IdealFsRecvOut updBook sIdx c hs₁ σ Inv w := by
    intro hs_q σ_q k_q u_res p_pub st₀ st' hhs_q hupd_q hσ_q hInv_q hst₀ hkq hwu hRej hAcc
    obtain ⟨hk_n, hk_r, hk_a⟩ := hk_res k_q hkq
    have hne : ∀ j, j ≠ sIdx → Function.update σ_q sIdx (some st') j = σ j := fun j hj =>
      (Function.update_of_ne hj _ _).trans (hσ_q j hj)
    rcases hu1 : u_res with _ | (_ | ⟨i, mo'⟩)
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hu1, Option.map_none, hk_n] using hwu)
      exact ⟨hhs_q, hne, Or.inl rfl⟩
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
        (by simpa only [hu1, Option.map_some, withPub, hk_r] using hwu)
      exact ⟨hhs_q, hne, Or.inr (Or.inl ⟨rfl, fun hI => hRej hu1 (hInv_q hI)⟩)⟩
    · simp only [hu1, Option.map_some, withPub, hk_a, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_modify] at hwu
      rcases mo' with _ | _
      on_goal 1 =>
        rcases rec with _ | _
        · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [Option.map_none] using hwu)
          exact ⟨Or.inr ⟨_, hupd_q _⟩, hne, Or.inl rfl⟩
      all_goals
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf
          (by simpa only [Option.map_none, Option.map_some] using hwu)
        exact ⟨Or.inr ⟨_, hupd_q _⟩, hne, Or.inr (Or.inr ⟨i, _, rfl, fun hI =>
          let ⟨h1, h2, h3, h4, h5⟩ := hAcc i _ hu1 (hInv_q hI)
          ⟨σ_q, st₀, st', hInv_q hI, rfl, hst₀, h1, h2, h3, h4, h5⟩⟩)⟩
  cases matched with
  | some _ =>
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hcomp_dl Option.isSome_some, StateT.run_bind, deliverQuery] at hw
    rw [hliftQ] at hw
    rcases runPubIdeal_query_bind_dl C ℓ encT idOf N sIdx c.1 c.2 hs₁ _ rc σ hw with
      ⟨_, hw_none⟩ | ⟨p, _, u, hu, hwu⟩
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
        (by simpa only [(hk_res k_dl (Or.inl rfl)).1] using hw_none)
      exact ⟨Or.inl rfl, fun _ _ => rfl, Or.inl rfl⟩
    · rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu with ⟨st₀, st', hu2, hst₀, hu_dl⟩
      rw [hu2] at hwu
      have hdl : Inv σ → _ := fun hI =>
        deliverH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((c.1, p), c.2) st₀ st' u.1
          (hst₀.elim (fun ⟨_, _, h⟩ => by
            subst h
            exact fun _ hr => nomatch hr) (hct_idx hI st₀)) hu_dl
      refine hAfterQ (Or.inl rfl) (fun _ => rfl) (fun _ _ => rfl) id hst₀ (Or.inl rfl) hwu
        (fun hu1 hI => by
          rcases hdl hI with ⟨h1, _⟩ | ⟨_, _, _, _, hsc, hls, hend, ⟨_, hit⟩ | ⟨_, h1, _⟩⟩
          on_goal 2 => exact hmeta σ st₀ st' hI hst₀ hend hsc hls hit
          all_goals cases hu1.symm.trans h1)
        (fun i _ hu1 hI => by
          rcases hdl hI with ⟨h1, _⟩ | ⟨r_fs, hr_fs, had, hct, hsc, hls, hend, ⟨h1, _⟩ | ⟨_, h1, hit_f⟩⟩
          on_goal 3 =>
            cases hu1.symm.trans h1
            exact ⟨hend, hsc, hls, fun r' hr' => (List.mem_filter.mp (hit_f ▸ hr')).1,
              Or.inr ⟨r_fs, hr_fs, congrArg Prod.fst had, hct, rfl, fun r' hr' => by
                rw [hit_f] at hr'
                exact bne_iff_ne.mp (List.mem_filter.mp hr').2⟩⟩
          all_goals cases hu1.symm.trans h1)
  | none =>
    simp only [Option.isNone_none, Bool.true_and] at hw
    rcases ideal_corruptSender_guard C ℓ encT idOf book updBook hupd_upd liftQ hliftQ _ hs₁ rc σ k_cs comp_no
        w hw hk_cs_none hk_cs_some with
      ⟨h1, h2, h3⟩ | ⟨hs_c, σ_c, hhs_c, hhs_upd, hσ_ne, hcs_cases, hw_q⟩
    · exact ⟨Or.inl h2, h3, Or.inl h1⟩
    · have hInv_c : Inv σ → Inv σ_c := fun hI => by
        rcases hcs_cases with ⟨_, _, rfl⟩ | ⟨hcond, st_c0, st_c1, ss, rfl, hstc0, huc_spec⟩
        · exact hI
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          exact hcs hI hcond.1 st_c0 st_c1 ss hstc0 huc_spec
      rw [hcomp_ij Option.isSome_none, StateT.run_bind] at hw_q
      simp only [injectQuery] at hw_q
      rw [hliftQ] at hw_q
      rcases runPubIdeal_query_bind_ij C ℓ encT idOf N sIdx c.1 c.2 hs_c _ rc σ_c hw_q with
        ⟨_, hw_none⟩ | ⟨p, _, u, hu, hwu⟩
      · cases hrc : rc sIdx
        · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
            (by simpa only [hrc, Bool.false_eq_true, ↓reduceIte, (hk_res k_ij (Or.inr rfl)).2.1] using hw_none)
          exact ⟨hhs_c, hσ_ne, Or.inr (Or.inl ⟨rfl, hInv_c⟩)⟩
        · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
            (by simpa only [hrc, ↓reduceIte, (hk_res k_ij (Or.inr rfl)).1] using hw_none)
          exact ⟨hhs_c, hσ_ne, Or.inl rfl⟩
      · rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ_c sIdx) hu with ⟨st₀, st', hu2, hst₀, hu_ij⟩
        rw [hu2] at hwu
        have hspec := injectH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((c.1, p), c.2) st₀ st' u.1 hu_ij
        exact hAfterQ hhs_c hhs_upd hσ_ne hInv_c hst₀ (Or.inr rfl) hwu
          (fun hu1 hI => hmeta σ_c st₀ st' hI hst₀ hspec.2.2.1 hspec.1 hspec.2.1
            (hspec.2.2.2.2.2 fun _ _ h => nomatch (hu1.symm.trans h)))
          (fun i _ hu1 _ => ⟨hspec.2.2.1, hspec.1, hspec.2.1, hspec.2.2.2.1,
            Or.inl (hspec.2.2.2.2.1 i _ hu1).2⟩)

/-- Generic `runPubIdeal` (`la = false`) support invariant preservation for `simulateQ` over a
stateful `QueryImpl` whose steps preserve `P` on non-`bad` queries. -/
theorem simulateQ_runPubIdeal_inv {ι : Type} {spec : OracleSpec ι} {S α : Type} {N : ℕ}
    {bad : spec.Domain → Prop} [DecidablePred bad] {P : S → (ℕ → Option (IdealHSt Pt ℓ)) → Prop}
    (impl : QueryImpl spec (StateT S (OracleComp (PubMultiSpec Pt ℓ))))
    (hstep : ∀ q st rc σ u, ¬ bad q → P st σ →
      u ∈ support (bRun N false ((impl q).run st) rc σ) → P u.1.1.2 u.2)
    (m : OracleComp spec α) (hm : (∀ q, ¬ bad q) ∨ m.IsQueryBoundP bad 0)
    (st : S) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (hp : P st σ)
    (z) (hz : z ∈ support (bRun N false ((simulateQ impl m).run st) rc σ)) :
    P z.1.1.2 z.2 := by
  induction m using OracleComp.inductionOn generalizing st rc σ with
  | pure _ =>
    obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [simulateQ_pure] using hz)
    exact hp
  | query_bind q _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind] at hz
    rcases runPubIdeal_bind_support_false _ _ rc σ hz with ⟨u, hu, hzu⟩
    rcases hm with hall | hqb
    · exact ih u.1.1.1 (Or.inl hall) u.1.1.2 u.1.2 u.2 (hstep q st rc σ u (hall q) hp hu) hzu
    · rw [isQueryBoundP_query_bind_iff] at hqb
      have hnb : ¬ bad q := fun hb => by simp [hb] at hqb
      exact ih u.1.1.1 (Or.inr (by simpa [hnb] using hqb.2 u.1.1.1)) u.1.1.2 u.1.2 u.2
        (hstep q st rc σ u hnb hp hu) hzu

/-! ## 1. `la = true` and `q = 0` Zero-Output Helpers (`Bucket` and `BucketMode`) -/

section BucketLaAndQZero

attribute [local irreducible] PubLaSafe

/-- Generic `PubLaSafe` preservation for `simulateQ` over any step-preserving stateful `QueryImpl`. -/
theorem simulateQ_la_safe {ι : Type} {spec : OracleSpec ι} {S α : Type} {N : ℕ} {P : S → Prop}
    (impl : QueryImpl spec (StateT S (OracleComp (PubMultiSpec Pt ℓ))))
    (hstep : ∀ q st, P st → bLa N (fun p => P p.2) ((impl q).run st))
    (m : OracleComp spec α) (st : S) (hp : P st) :
    bLa N (fun p => P p.2) ((simulateQ impl m).run st) := by
  induction m using OracleComp.inductionOn generalizing st with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact PubLaSafe.pure hp
  | query_bind q _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    exact (hstep q st hp).bind fun ⟨a, st'⟩ hp' => ih a st' hp'

private theorem vRecv_forge_tail_la_safe {HS : Type} {N : ℕ} {P : HS → Prop}
    (hk : Hooks (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS
      DDHSt Pt (BitVec 256) SS256 RS256 (MsgPub ℓ) CT32 (BitVec 256) DDHSt (BitVec 256)
      (SS256 ⊕ ℕ) (RS256 ⊕ ℕ))
    (hvr : ∀ s₁ Q vp c rec hs, P hs → bLa N (fun p => P p.2) ((vRecv hk s₁ Q vp c rec).run hs))
    (hcm : ∀ ctx Q vp vp' hs, P hs → bLa N (fun p => P p.2) ((hk.commit ctx Q vp vp').run hs))
    (Q : Party) (c : Fig8C Pt) (capCond : ℕ → Prop) [DecidablePred capCond]
    (trivFn : Pos → Bool) (cfg : Config (MsgPub ℓ))
    (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS) (hp : P es.h)
    (k : Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) →
      StateT (EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS) (OracleComp (PubMultiSpec Pt ℓ))
        (Option (RecvResult (MsgPub ℓ))))
    (hk_spec : ForgeTailK hk Q capCond trivFn cfg es k) :
    bLa N (fun p => P p.2.h)
      ((liftH (vRecv hk es.g Q (es.g.st Q) c none) >>= k).run es) := by
  obtain ⟨hk_none, hk_rej, hk_acc⟩ := hk_spec
  rw [StateT.run_bind, liftH_run_eq, bind_assoc]
  refine (hvr es.g Q (es.g.st Q) c none es.h hp).bind fun ⟨res, h'⟩ hp₁ => ?_
  simp only [pure_bind]
  rcases res with _ | (_ | ⟨st', t', i', m'⟩)
  · simp only [hk_none, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
    exact PubLaSafe.pure hp₁
  · simp only [hk_rej, StateT.run_pure]
    exact PubLaSafe.pure hp₁
  · obtain ⟨kc, hkeq, hkc_none, hkc_some⟩ := hk_acc st' t' i' m'
    rw [hkeq]
    split_ifs
    · simp only [StateT.run_pure]
      exact PubLaSafe.pure hp₁
    · unfold commitE
      simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
      exact (hcm (es.g.accept Q st' ⟨Q.other, t', i'⟩) Q (es.g.st Q) st' h' hp₁).bind fun ⟨o, _⟩ hp₂ => by
        cases o
        all_goals
          simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            hkc_none, hkc_some]
          exact PubLaSafe.pure hp₂
    all_goals
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
      exact PubLaSafe.pure hp₁

/-- Generic `PubLaSafe` preservation for `deliverE`, `injectE`, `deliverForgeE`, `injectEB1`,
and `deliverForgeEB1` whenever `vRecv` and `commit` preserve `P : HS → Prop`. -/
theorem engine_vRecv_ops_la_safe {HS : Type} {N Δ qep maxSkip : ℕ} {P : HS → Prop}
    (hk : Hooks (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS
      DDHSt Pt (BitVec 256) SS256 RS256 (MsgPub ℓ) CT32 (BitVec 256) DDHSt (BitVec 256)
      (SS256 ⊕ ℕ) (RS256 ⊕ ℕ))
    (hvr : ∀ s₁ Q vp c rec hs, P hs → bLa N (fun p => P p.2) ((vRecv hk s₁ Q vp c rec).run hs))
    (hcm : ∀ ctx Q vp vp' hs, P hs → bLa N (fun p => P p.2) ((hk.commit ctx Q vp vp').run hs)) :
    (∀ cfg Q c (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS), P es.h →
      bLa N (fun p => P p.2.h) ((deliverE hk maxSkip cfg (Q, c)).run es)) ∧
    (∀ cfg Q c (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS), P es.h →
      bLa N (fun p => P p.2.h) ((injectE hk Δ qep cfg (Q, c)).run es)) ∧
    (∀ cfg Q c c' (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS), P es.h →
      bLa N (fun p => P p.2.h) ((deliverForgeE hk Δ qep cfg (Q, c, c')).run es)) ∧
    (∀ tStar cfg Q c (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS), P es.h →
      bLa N (fun p => P p.2.h) ((injectEB1 hk qep tStar cfg (Q, c)).run es)) ∧
    (∀ tStar cfg Q c c' (es : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS), P es.h →
      bLa N (fun p => P p.2.h) ((deliverForgeEB1 hk qep tStar cfg (Q, c, c')).run es)) := by
  have hPure : ∀ {α : Type} {a : α} {e : EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) HS}, P e.h →
      bLa N (fun p => P p.2.h) ((pure a : StateT _ _ α).run e) := fun h => by
    simp only [StateT.run_pure]
    exact PubLaSafe.pure h
  refine ⟨fun cfg Q c es hp => ?_, fun cfg Q c es hp => ?_, fun cfg Q c c' es hp => ?_,
    fun tStar cfg Q c es hp => ?_, fun tStar cfg Q c c' es hp => ?_⟩
  on_goal 1 =>
    simp only [deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact hPure hp
    · cases es.g.inTransit Q.other c with
      | none => exact hPure hp
      | some r_del =>
        rw [StateT.run_bind, liftH_run_eq, bind_assoc]
        refine (hvr es.g Q (es.g.st Q) c (some r_del) es.h hp).bind fun ⟨res, h'⟩ hp₁ => ?_
        simp only [pure_bind]
        rcases res with _ | (_ | ⟨st', _, _, _⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
          exact PubLaSafe.pure hp₁
        · dsimp only
          split_ifs
          all_goals
            simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
            exact PubLaSafe.pure hp₁
        · unfold commitE
          simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
          exact (hcm (es.g.accept Q st' r_del.pos) Q (es.g.st Q) st' h' hp₁).bind fun ⟨o, _⟩ hp₂ => by
            cases o
            all_goals
              simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
              exact PubLaSafe.pure hp₂
  on_goal 1 => simp only [injectE, StateT.run_bind, StateT.run_get, pure_bind]
  on_goal 3 => simp only [injectEB1, StateT.run_bind, StateT.run_get, pure_bind]
  on_goal 2 => simp only [deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind]
  on_goal 4 => simp only [deliverForgeEB1, StateT.run_bind, StateT.run_get, pure_bind]
  on_goal 1 =>
    split_ifs
    · exact hPure hp
    · exact vRecv_forge_tail_la_safe C ℓ encT idOf hk hvr hcm Q c (fun t' => qep + 1 < t')
        (es.g.trivial Δ) cfg es hp _ ⟨rfl, rfl, fun _ _ _ _ => ⟨_, rfl, rfl, fun _ => rfl⟩⟩
  on_goal 2 =>
    split_ifs
    · exact hPure hp
    · exact vRecv_forge_tail_la_safe C ℓ encT idOf hk hvr hcm Q c (fun t' => qep + 1 < t')
        (trivB1 tStar es.g) cfg es hp _ ⟨rfl, rfl, fun _ _ _ _ => ⟨_, rfl, rfl, fun _ => rfl⟩⟩
  all_goals
    split_ifs
    · exact hPure hp
    · cases es.g.inTransit Q.other c with
      | none => exact hPure hp
      | some r_ref =>
        dsimp only
        split_ifs
        · exact hPure hp
        · exact vRecv_forge_tail_la_safe C ℓ encT idOf hk hvr hcm Q c'
            (fun t' => (decide (qep + 1 < t') || t' != r_ref.pos.epoch) = true)
            _ cfg es hp _ ⟨rfl, rfl, fun _ _ _ _ => ⟨_, rfl, rfl, fun _ => rfl⟩⟩

private theorem pubQuery_bucket_any_eq_hs_la (N sIdx : ℕ) (q₀ : (FSPubSpec Pt ℓ).Domain)
    {Sig K I : Type} (hs : FSMultiDFBucketState Pt Sig K I CT32) :
    bLa N (fun p => p.2 = hs)
      ((liftFSMultiDFBucket sIdx (query (spec := unifSpec + FSPubSpec Pt ℓ) (Sum.inr q₀))).run hs) := by
  erw [liftFSMultiDFBucket_run_query_eq]
  exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => PubLaSafe.pure rfl

private theorem lookupMultiDFBucketF_coins
    {R : ∀ {α : Type}, (α → Prop) → OracleComp (PubMultiSpec Pt ℓ) α → Prop}
    (hpure : ∀ {α : Type} {P : α → Prop} {a : α}, P a → R P (Pure.pure a))
    (hbind : ∀ {α β : Type} {P : α → Prop} {Q : β → Prop} {oa f},
      R P oa → (∀ a, P a → R Q (f a)) → R Q (oa >>= f))
    (hsamp : ∀ {α : Type} [SampleableType α],
      R (fun _ => True) (sampleT (tspec := FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) α))
    (t0 : ℕ) (ik : Pt) (hs : BucketHState Pt) :
    R (fun p => p.2.cache = hs.cache ∧ p.2.sessions = hs.sessions ∧ p.2.book = hs.book ∧ p.2.lfWin = hs.lfWin)
      ((lookupMultiDFBucketF (T := Pt) (RSt := BitVec 256) (K := BitVec 256)
        (SS := SS256) (RS := RS256) (M := MsgPub ℓ) (E := CT32) t0 ik).run hs) := by
  unfold lookupMultiDFBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (hs.fTable t0).lookup ik with
  | some _ => simpa only [StateT.run_pure] using hpure ⟨rfl, rfl, rfl, rfl⟩
  | none =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    exact hbind hsamp fun _ _ => by
      simpa only [StateT.run_modify, pure_bind, StateT.run_pure] using hpure ⟨rfl, rfl, rfl, rfl⟩

private theorem rootFSMultiDFBucketPaper_coins
    {R : ∀ {α : Type}, (α → Prop) → OracleComp (PubMultiSpec Pt ℓ) α → Prop}
    (hpure : ∀ {α : Type} {P : α → Prop} {a : α}, P a → R P (Pure.pure a))
    (hbind : ∀ {α β : Type} {P : α → Prop} {Q : β → Prop} {oa f},
      R P oa → (∀ a, P a → R Q (f a)) → R Q (oa >>= f))
    (hsamp : ∀ {α : Type} [SampleableType α],
      R (fun _ => True) (sampleT (tspec := FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) α))
    (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) (pl : Bool)
    (ik0 : Pt) (σ0 : BitVec 256) (hs : BucketHState Pt) :
    R (fun p =>
      p.2.cache = hs.cache ∧ p.2.sessions = hs.sessions ∧ p.2.book = hs.book ∧ p.2.lfWin = hs.lfWin ∧
      ((pl = false ∧ t0 ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t0 = true ∧ p.1.2.2.isSome = true) ∨
       ((pl = true ∨ qep + 1 < t0 ∨ inStage2BucketGen Δbucket tL par t0 = false) ∧ p.1.2.2 = none)))
      ((rootFSMultiDFBucketPaper (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
        bPRNG Δbucket qep tL par t0 pl ik0 σ0).run hs) := by
  unfold rootFSMultiDFBucketPaper
  dsimp only
  split_ifs with h1 h2 h3 h4
  · simpa only [StateT.run_pure] using hpure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨by grind, rfl⟩⟩
  · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    exact hbind hsamp fun _ _ => hbind hsamp fun _ _ => by
      simpa only [StateT.run_pure] using hpure ⟨rfl, rfl, rfl, rfl, Or.inl ⟨by grind, by grind, h2, rfl⟩⟩
  · rw [StateT.run_bind]
    exact hbind (lookupMultiDFBucketF_coins ℓ hpure hbind hsamp t0 ik0 hs)
      fun ⟨_, _⟩ ⟨hc, hse, hbk, hlf⟩ => by
        simpa only [StateT.run_pure] using hpure ⟨hc, hse, hbk, hlf, Or.inl ⟨by grind, by grind, h2, rfl⟩⟩
  · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    exact hbind hsamp fun _ _ => hbind hsamp fun _ _ => by
      simpa only [StateT.run_pure] using
        hpure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨Or.inr (Or.inr (by grind)), rfl⟩⟩
  · simpa only [StateT.run_pure] using hpure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨Or.inr (Or.inr (by grind)), rfl⟩⟩

private theorem regSessMultiDFBucket_spec {T RSt K I E : Type} [DecidableEq I]
    {L u : ℕ} {tL : Option ℕ} {ik : I} {hs : FSMultiDFBucketState T RSt K I E} :
    let p := regSessMultiDFBucket L tL u ik hs
    p.2.cache = hs.cache ∧ p.2.book = hs.book ∧ p.2.lfWin = hs.lfWin ∧
    (p.2.sessions u).length ≤ (hs.sessions u).length + 1 ∧
    (∀ u', u' ≠ u → p.2.sessions u' = hs.sessions u') ∧
    (∀ q, L = q + 1 → 1 ≤ q → (hs.sessions u).length < q → p.1 / q = u - healEpoch tL) := by
  have hdiv : ∀ {q b r : ℕ}, 1 ≤ q → r < q → (q * b + r) / q = b := fun hq hr => by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  dsimp only [regSessMultiDFBucket]
  split_ifs with hmem
  · exact ⟨rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
      fun q hL hq hlen => by
        subst hL
        exact hdiv hq (Nat.lt_trans (List.idxOf_lt_length_iff.mpr hmem) hlen)⟩
  · exact ⟨rfl, rfl, rfl, by simp [Function.update_self],
      fun u' hu' => Function.update_of_ne hu' _ _,
      fun q hL hq hlen => by
        subst hL
        exact hdiv hq hlen⟩

private theorem startSend_bucket_coins
    {R : ∀ {α : Type}, (α → Prop) → OracleComp (PubMultiSpec Pt ℓ) α → Prop}
    (hpure : ∀ {α : Type} {P : α → Prop} {a : α}, P a → R P (Pure.pure a))
    (hbind : ∀ {α β : Type} {P : α → Prop} {Q : β → Prop} {oa f},
      R P oa → (∀ a, P a → R Q (f a)) → R Q (oa >>= f))
    (hsamp : ∀ {α : Type} [SampleableType α],
      R (fun _ => True) (sampleT (tspec := FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) α))
    (L Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par la : Bool) (t_next : ℕ) (P : Party)
    (ctx : EndCtx Pt ℓ) (γ : DDHSt) (σr : BitVec 256) (r : Option (BitVec 256)) (hs : BucketHState Pt) :
    R (fun p =>
      p.2.lfWin = hs.lfWin ∧
      ∃ γ' T' σr' ssv,
        p.1 = some (γ', T', σr', ssv) ∧ p.2.book = hs.book ∧
        (p.2.sessions t_next).length ≤ (hs.sessions t_next).length + 1 ∧
        (∀ u', u' ≠ t_next → p.2.sessions u' = hs.sessions u') ∧
        (∀ u', u' ≠ t_next → p.2.cache u' = hs.cache u') ∧
        ((postLeakDFBucket tL ctx = false ∧ t_next ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t_next = true ∧
          ∃ s₀ k, ssv = .inr s₀ ∧
            (∀ q, L = q + 1 → 1 ≤ q → (hs.sessions t_next).length < q → s₀ / q = t_next - healEpoch tL) ∧
            p.2.cache t_next = some (T', σr', k, some s₀)) ∨
         ((postLeakDFBucket tL ctx = true ∨ qep + 1 < t_next ∨ inStage2BucketGen Δbucket tL par t_next = false) ∧
          (∃ ss, ssv = .inl ss) ∧ ∃ k, p.2.cache t_next = some (T', σr', k, none))))
      (((bHk L Δcka Δbucket qep tL par la).startSend ctx P t_next γ σr r).run hs) := by
  dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
  rcases r with _ | coins
  on_goal 1 =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    refine hbind hsamp fun coins _ => ?_
  on_goal 2 => simp only [StateT.run_bind, pure_bind]
  all_goals
    set cOut := (dhScheme Dh).send γ coins
    refine hbind (rootFSMultiDFBucketPaper_coins C ℓ encPt hpure hbind hsamp
        Δbucket qep tL par t_next (postLeakDFBucket tL ctx) cOut.2.2 σr hs)
      fun ⟨⟨σ', kVal, sid⟩, hs₁⟩ ⟨hc₁, hse₁, hbk₁, hlf₁, hsid⟩ => ?_
    dsimp only at hc₁ hse₁ hbk₁ hlf₁ hsid
    simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
    rcases hsid with ⟨hpl, hle, hbuck, hsome⟩ | ⟨hnot, rfl⟩
    · rcases Option.isSome_iff_exists.mp hsome with ⟨ik, rfl⟩
      rcases regSessMultiDFBucket_spec (L := L) (u := t_next) (tL := tL) (ik := ik) (hs := hs₁) with
        ⟨hc₂, hbk₂, hlf₂, hlen₂, hse₂, hdiv⟩
      dsimp only [regSessOptMultiDFBucket]
      exact hpure ⟨hlf₂.trans hlf₁, cOut.1, cOut.2.1, σ',
        .inr (regSessMultiDFBucket L tL t_next ik hs₁).1, rfl, hbk₂.trans hbk₁, hse₁ ▸ hlen₂,
        fun u' hu' => (hse₂ u' hu').trans (congrFun hse₁ u'),
        fun u' hu' => by simp [Function.update_of_ne hu', hc₂, hc₁],
        Or.inl ⟨hpl, hle, hbuck, _, kVal, rfl, fun q hL hq hlen => hdiv q hL hq (hse₁ ▸ hlen), by simp⟩⟩
    · dsimp only [regSessOptMultiDFBucket]
      exact hpure ⟨hlf₁, cOut.1, cOut.2.1, σ', .inl _, rfl, hbk₁, by
          rw [hse₁]
          exact Nat.le_succ _,
        fun u' _ => congrFun hse₁ u', fun u' hu' => by simp [Function.update_of_ne hu', hc₁],
        Or.inr ⟨hnot, ⟨_, rfl⟩, kVal, by simp⟩⟩

private abbrev StartRecvPost {ℓ : ℕ} (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t_recv : ℕ) (ctx : EndCtx Pt ℓ) (Tn : Pt) (hs : BucketHState Pt)
    (p : Option (Option (DDHSt × BitVec 256 × (RS256 ⊕ ℕ))) × BucketHState Pt) : Prop :=
  p.2.lfWin = hs.lfWin ∧ p.2.cache = hs.cache ∧ p.2.book = hs.book ∧
  (p.2.sessions t_recv).length ≤ (hs.sessions t_recv).length + 1 ∧
  (∀ u', u' ≠ t_recv → p.2.sessions u' = hs.sessions u') ∧
  (p.1 = none ∨ p.1 = some none ∨
    ∃ γ' σr' rsv, p.1 = some (some (γ', σr', rsv)) ∧
      ((∃ σc k optIdx, hs.cache t_recv = some (Tn, σc, k, optIdx) ∧
          ((optIdx = none ∧ ∃ rs, rsv = .inl rs) ∨ (∃ s₀, optIdx = some s₀ ∧ rsv = .inr s₀))) ∨
       ((∀ σc k optIdx, hs.cache t_recv ≠ some (Tn, σc, k, optIdx)) ∧
          t_recv ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t_recv = true ∧
          ((postLeakDFBucket tL ctx = true ∧ ∃ rs, rsv = .inl rs) ∨
           (postLeakDFBucket tL ctx = false ∧ ∃ sIdx, rsv = .inr sIdx ∧
             ∀ q, L = q + 1 → 1 ≤ q → (hs.sessions t_recv).length < q → sIdx / q = t_recv - healEpoch tL)))))

private theorem startRecv_bucketAny_coins
    {R : ∀ {α : Type}, (α → Prop) → OracleComp (PubMultiSpec Pt ℓ) α → Prop}
    (hpure : ∀ {α : Type} {P : α → Prop} {a : α}, P a → R P (Pure.pure a))
    (hbind : ∀ {α β : Type} {P : α → Prop} {Q : β → Prop} {oa f},
      R P oa → (∀ a, P a → R Q (f a)) → R Q (oa >>= f))
    (hsamp : ∀ {α : Type} [SampleableType α],
      R (fun _ => True) (sampleT (tspec := FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) α))
    (L Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par la : Bool)
    (t_recv : ℕ) (P : Party) (ctx : EndCtx Pt ℓ) (γ : DDHSt) (σr : BitVec 256) (Tn : Pt)
    (hs : BucketHState Pt) :
    R (StartRecvPost L Δbucket qep tL par t_recv ctx Tn hs)
      (((hkOfMode C ℓ Dh encPt encT idOf L Δcka Δbucket qep mode tL par la).startRecv
        ctx P t_recv γ σr Tn).run hs) := by
  have hPure : ∀ {o}, StartRecvPost L Δbucket qep tL par t_recv ctx Tn hs (o, hs) →
      R (StartRecvPost L Δbucket qep tL par t_recv ctx Tn hs)
        ((pure o : HM _ (BucketHState Pt) _).run hs) := fun h => by
    simpa only [StateT.run_pure] using hpure h
  have hCacheHit : ∀ {σc kVal optIdx}, hs.cache t_recv = some (Tn, σc, kVal, optIdx) →
      R (StartRecvPost L Δbucket qep tL par t_recv ctx Tn hs)
        ((pure (some (some (((dhScheme Dh).receive γ Tn).1, σc,
          match optIdx with
          | none => .inl ((bFS).initReceiver kVal)
          | some s₀ => .inr s₀))) : HM _ (BucketHState Pt) _).run hs) := fun {σc kVal optIdx} hct => by
    cases optIdx
    · exact hPure ⟨rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
        Or.inr (Or.inr ⟨_, σc, _, rfl, Or.inl ⟨σc, kVal, none, hct, Or.inl ⟨rfl, _, rfl⟩⟩⟩)⟩
    · exact hPure ⟨rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
        Or.inr (Or.inr ⟨_, σc, _, rfl, Or.inl ⟨σc, kVal, some _, hct, Or.inr ⟨_, rfl, rfl⟩⟩⟩)⟩
  rcases mode with _ | (_ | _)
  on_goal 3 =>
    dsimp only [hkOfMode, mkBucketModeHk, hooksFSMultiDFBucketPaperMode]
    simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    rcases hct : hs.cache t_recv with _ | ⟨Tc, _, _, _⟩
    on_goal 2 =>
      by_cases hT : Tc = Tn
      · subst hT
        simp only [↓reduceIte]
        exact hCacheHit hct
      simp only [hT, ↓reduceIte]
    all_goals
      try dsimp only
      split_ifs
      all_goals exact hPure ⟨rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl, by grind⟩
  all_goals
    dsimp only [hkOfMode, mkBucketHk, mkBucketModeHk, hooksFSMultiDFBucketPaper,
      hooksFSMultiDFBucketPaperMode]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    rcases hct : hs.cache t_recv with _ | ⟨Tc, _, _, _⟩
    on_goal 1 =>
      have hne_c : ∀ σc k optIdx, hs.cache t_recv ≠ some (Tn, σc, k, optIdx) := fun _ _ _ h => by simp [hct] at h
    on_goal 2 =>
      by_cases hT : Tc = Tn
      · subst hT
        simp only [↓reduceIte]
        exact hCacheHit hct
      simp only [hT, ↓reduceIte]
      have hne_c : ∀ σc' k' optIdx', hs.cache t_recv ≠ some (Tn, σc', k', optIdx') := fun _ _ _ h => hT (by grind)
    all_goals
      try dsimp only
      by_cases hcond : (!(decide (qep + 1 < t_recv)) && inStage2BucketGen Δbucket tL par t_recv) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨hle, hbuck⟩ : t_recv ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t_recv = true := by grind
        split_ifs with htH hpl
        · exact hPure ⟨rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl, Or.inl rfl⟩
        · exact hPure ⟨rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
            Or.inr (Or.inr ⟨_, _, _, rfl, Or.inr ⟨hne_c, hle, hbuck, Or.inl ⟨hpl, _, rfl⟩⟩⟩)⟩
        · simp only [Bool.not_eq_true] at hpl
          simp only [StateT.run_bind]
          set kk := (dhScheme Dh).receive γ Tn
          refine hbind (lookupMultiDFBucketF_coins ℓ hpure hbind hsamp t_recv kk.2 hs)
            fun ⟨_, hs₁⟩ ⟨hc₁, hse₁, hbk₁, hlf₁⟩ => ?_
          simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
          rcases regSessMultiDFBucket_spec (L := L) (u := t_recv) (tL := tL) (ik := kk.2) (hs := hs₁) with
            ⟨hc₂, hbk₂, hlf₂, hlen₂, hse₂, hdiv⟩
          exact hpure ⟨hlf₂.trans hlf₁, hc₂.trans hc₁, hbk₂.trans hbk₁, hse₁ ▸ hlen₂,
            fun u' hu' => (hse₂ u' hu').trans (congrFun hse₁ u'),
            Or.inr (Or.inr ⟨_, _, _, rfl,
              Or.inr ⟨hne_c, hle, hbuck, Or.inr ⟨hpl, _, rfl, fun q hL hq hlen => hdiv q hL hq (hse₁ ▸ hlen)⟩⟩⟩)⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact hPure ⟨rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl, Or.inr (Or.inl rfl)⟩

private theorem hkOfMode_lfWin_la
    (L N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (hs : BucketHState Pt) (hlf : hs.lfWin = false) :
    let hk := hkOfMode C ℓ Dh encPt encT idOf L Δcka Δbucket qep mode tL par true
    (∀ ctx P t0 γ σr r, bLa N (fun p => p.2.lfWin = false) ((hk.startSend ctx P t0 γ σr r).run hs)) ∧
    (∀ ctx P t0 γ σr Tn, bLa N (fun p => p.2.lfWin = false) ((hk.startRecv ctx P t0 γ σr Tn).run hs)) ∧
    (∀ ctx P t0 ssv hdr m pair, bLa N (fun p => p.2.lfWin = false) ((hk.fsSend ctx P t0 ssv hdr m pair).run hs)) ∧
    (∀ ctx P t0 rsv hdr e rec, bLa N (fun p => p.2.lfWin = false) ((hk.fsRecv ctx P t0 rsv hdr e rec).run hs)) ∧
    (∀ ctx P vp, bLa N (fun p => p.2.lfWin = false) ((hk.reveal ctx P vp).run hs)) := by
  have hPure : ∀ {α : Type} {a : α} {h : BucketHState Pt}, h.lfWin = false →
      bLa N (fun p => p.2.lfWin = false) ((pure a : HM _ (BucketHState Pt) α).run h) := fun h => by
    simp only [StateT.run_pure]
    exact PubLaSafe.pure h
  have hmode : (hkOfMode C ℓ Dh encPt encT idOf L Δcka Δbucket qep mode tL par true).startSend =
        (bHk L Δcka Δbucket qep tL par true).startSend ∧
      (hkOfMode C ℓ Dh encPt encT idOf L Δcka Δbucket qep mode tL par true).fsSend =
        (bHk L Δcka Δbucket qep tL par true).fsSend ∧
      (hkOfMode C ℓ Dh encPt encT idOf L Δcka Δbucket qep mode tL par true).fsRecv =
        (bHk L Δcka Δbucket qep tL par true).fsRecv := by
    rcases mode with _ | _
    all_goals exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ctx P t0 γ σr r
    rw [hmode.1]
    exact (startSend_bucket_coins C ℓ Dh encPt encT idOf (R := fun P x => bLa N P x)
      (fun ha => PubLaSafe.pure ha) (fun h1 h2 => h1.bind h2) (fun {_} _ => PubLaSafe.any C ℓ encT idOf N _)
      L Δcka Δbucket qep tL par true t0 P ctx γ σr r hs).mono fun _ h => h.1.trans hlf
  · intro ctx P t0 γ σr Tn
    exact (startRecv_bucketAny_coins C ℓ Dh encPt encT idOf (R := fun P x => bLa N P x)
      (fun ha => PubLaSafe.pure ha) (fun h1 h2 => h1.bind h2) (fun {_} _ => PubLaSafe.any C ℓ encT idOf N _)
      L Δcka Δbucket qep mode tL par true t0 P ctx γ σr Tn hs).mono fun _ h => h.1.trans hlf
  · intro ctx P t0 ssv hdr m pair
    rw [hmode.2.1]
    dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
    rcases ssv with _ | sIdx
    · exact hPure hlf
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split
      on_goal 1 =>
        simp only [StateT.run_bind, corruptSenderQuery]
        refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs).bind ?_
        rintro ⟨_ | _, _⟩ rfl
        · simpa only [StateT.run_pure, pure_bind, Bool.not_false, ↓reduceIte] using hPure hlf
        simp only [StateT.run_bind, StateT.run_modify, pure_bind]
      all_goals
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases pair with _ | ⟨_, _⟩
        all_goals
          simp only [StateT.run_bind, transmitQuery, challengeQuery]
          refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx _ _).bind ?_
          rintro ⟨_ | _, _⟩ rfl
          all_goals
            simp only [StateT.run_bind, StateT.run_modify, pure_bind]
            exact hPure hlf
  · intro ctx P t0 rsv hdr e rec
    rw [hmode.2.2]
    dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
    rcases rsv with _ | sIdx
    · exact hPure hlf
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      generalize List.find? _ _ = matched
      split
      on_goal 1 =>
        simp only [StateT.run_bind, corruptSenderQuery]
        refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs).bind ?_
        rintro ⟨_ | _, _⟩ rfl
        · simpa only [StateT.run_pure, pure_bind, Bool.not_false, ↓reduceIte] using hPure hlf
        simp only [StateT.run_bind, StateT.run_modify, pure_bind]
      all_goals
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases matched with
        | some _ =>
          simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind, deliverQuery]
          refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inr (hdr, e))) _).bind ?_
          rintro ⟨_ | (_ | ⟨_, _ | _⟩), _⟩ rfl
          all_goals
            simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind,
              Option.isNone_some, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            cases rec
            all_goals exact hPure hlf
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, injectQuery]
          erw [liftFSMultiDFBucket_run_query_eq]
          refine (pubQuery_inject_not_accepted_la C ℓ encT idOf N sIdx hdr e _).bind ?_
          rintro ⟨_ | (_ | ⟨i, mo'⟩), _⟩ ⟨rfl, hnotacc⟩
          on_goal 3 => exact (hnotacc i mo' rfl).elim
          all_goals exact hPure hlf
  · intro ctx P vp
    rcases mode with _ | (_ | _)
    on_goal 2 =>
      dsimp only [hkOfMode, mkBucketModeHk, hooksFSMultiDFBucketPaperMode]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      on_goal 1 => exact hPure hlf
    on_goal 3 =>
      dsimp only [hkOfMode, mkBucketModeHk, hooksFSMultiDFBucketPaperMode]
      simp only [↓reduceIte]
    all_goals
      dsimp only [hkOfMode, mkBucketHk, hooksFSMultiDFBucketPaper]
      rcases vp.vS with _ | (_ | sIdx)
      on_goal 3 =>
        simp only [StateT.run_bind, corruptSenderQuery]
        refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs).bind ?_
        rintro ⟨_ | _, _⟩ rfl
        · exact hPure hlf
        simp only [StateT.run_bind, StateT.run_modify, pure_bind]
      all_goals
        try simp only [pure_bind]
        split_ifs
        all_goals exact hPure hlf

private theorem implEDFPaperBucketRaw_step_lfWin_la
    (L N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (q_in : _) (es : BucketEState Pt ℓ) (hlf : es.h.lfWin = false) :
    bLa N (fun p => p.2.h.lfWin = false)
      ((implEDFPaperBucketRaw (hkOfMode C ℓ Dh encPt encT idOf L Δcka Δbucket qep mode tL par true)
        (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) q_in).run es) := by
  have hhk := hkOfMode_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep mode tL par
  have hPureH : ∀ {α : Type} {a : α} {h : BucketHState Pt}, h.lfWin = false →
      bLa N (fun p => p.2.lfWin = false) ((pure a : HM _ (BucketHState Pt) α).run h) := fun h => by
    simp only [StateT.run_pure]
    exact PubLaSafe.pure h
  have hPureE : ∀ {α : Type} {a : α} {e : BucketEState Pt ℓ}, e.h.lfWin = false →
      bLa N (fun p => p.2.h.lfWin = false) ((pure a : StateT _ _ α).run e) := fun h => by
    simp only [StateT.run_pure]
    exact PubLaSafe.pure h
  have hvr : ∀ s₁ Q vp c rec hs, hs.lfWin = false → bLa N (fun p => p.2.lfWin = false)
      ((vRecv (hkOfMode C ℓ Dh encPt encT idOf L Δcka Δbucket qep mode tL par true) s₁ Q vp c rec).run hs) :=
    fun s₁ Q vp c rec hs hlf₀ => by
      unfold vRecv
      dsimp only
      split_ifs
      · exact hPureH hlf₀
      · rcases c.1.2 with _ | Tn
        · simpa only [pure_bind] using hPureH hlf₀
        · simp only [StateT.run_bind, pure_bind]
          refine ((hhk hs hlf₀).2.1 s₁ Q c.1.1 vp.γ vp.root Tn).bind fun ⟨o, h₁⟩ hlf₁ => ?_
          rcases o with _ | (_ | ⟨_, _, rs⟩)
          on_goal 3 =>
            simp only [Function.update_self, StateT.run_bind]
            exact ((hhk h₁ hlf₁).2.2.2.1 s₁ Q c.1.1 rs c.1 c.2 rec).bind fun ⟨res, _⟩ hlf₂ => by
              rcases res with _ | (_ | ⟨_, _, _⟩)
              all_goals exact hPureH hlf₂
          all_goals exact hPureH hlf₁
      · simp only [pure_bind]
        rcases vp.vR c.1.1 with _ | v
        · exact hPureH hlf₀
        · rw [StateT.run_bind]
          exact ((hhk hs hlf₀).2.2.2.1 s₁ Q c.1.1 v c.1 c.2 rec).bind fun ⟨res, _⟩ hlf₂ => by
            rcases res with _ | (_ | ⟨_, _, _⟩)
            all_goals exact hPureH hlf₂
  have hcm : ∀ ctx Q vp vp' hs, hs.lfWin = false → bLa N (fun p => p.2.lfWin = false)
      (((hkOfMode C ℓ Dh encPt encT idOf L Δcka Δbucket qep mode tL par true).commit ctx Q vp vp').run hs) :=
    fun _ _ _ _ _ h => by
      rcases mode with _ | _
      all_goals exact hPureH h
  obtain ⟨hDel, hInj, hDF, _, _⟩ := engine_vRecv_ops_la_safe C ℓ encT idOf (Δ := 2 + Δcka) (qep := qep)
    (maxSkip := maxForwardJumps) _ hvr hcm
  rcases q_in with n | ((((⟨P, m, r⟩ | _) | ⟨P, c⟩) | ⟨P, c⟩) | q5) | ⟨P, c, c'⟩
  · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply, coinsE, StateT.run_lift]
    exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => PubLaSafe.pure hlf
  · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply, transmitEBucket,
      StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact hPureE hlf
    · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => exact hPureE hlf
      | some s₁ =>
        dsimp only
        rw [StateT.run_bind, liftH_run_eq, bind_assoc]
        refine (by
          unfold vSend
          dsimp only
          split_ifs
          · simp only [StateT.run_bind, pure_bind]
            refine ((hhk es.h hlf).1 s₁ P _ _ _ r).bind fun ⟨o, h₁⟩ hlf₁ => ?_
            rcases o with _ | ⟨_, _, _, ss⟩
            · exact hPureH hlf₁
            · rw [StateT.run_bind]
              exact ((hhk h₁ hlf₁).2.2.1 s₁ P _ ss _ m none).bind fun ⟨res, _⟩ h2 => by
                rcases res with _ | ⟨_, _⟩
                all_goals exact hPureH h2
          · simp only [pure_bind]
            rcases (s₁.st P).vS with _ | v
            · exact hPureH hlf
            · rw [StateT.run_bind]
              exact ((hhk es.h hlf).2.2.1 s₁ P _ v _ m none).bind fun ⟨res, _⟩ h2 => by
                rcases res with _ | ⟨_, _⟩
                all_goals exact hPureH h2 :
          bLa N (fun p => p.2.lfWin = false) _).bind fun ⟨res, _⟩ hlf₁ => ?_
        simp only [pure_bind]
        cases res
        all_goals
          simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
          exact PubLaSafe.pure hlf₁
  · exact hPureE hlf
  · exact hDel _ P c es hlf
  · exact hInj _ P c es hlf
  · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply, corrEPaperBucket,
      StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact hPureE hlf
    · rw [StateT.run_bind, liftH_run_eq, bind_assoc]
      refine ((hhk es.h hlf).2.2.2.2 es.g q5 (es.g.st q5)).bind fun ⟨res, _⟩ hlf₁ => ?_
      simp only [pure_bind]
      cases res
      all_goals
        simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
        exact PubLaSafe.pure hlf₁
  · exact hDF _ P c c' es hlf

theorem redFSAuthDFPaperMultiBucketAny_la_true_zero
    (lam : Pt) (L N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (A : EndAdv Pt ℓ) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N true
      (match mode with
        | none => redFSAuthDFPaperMultiBucket L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep true tL par A
        | some gMain => redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep gMain true tL par A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hinit : bLa N (fun p => p.2.lfWin = false)
      ((initFSMultiDFBucketPaper L (dhScheme Dh) bPRNG bFS lam Δbucket qep tL par).run {}) := by
    unfold initFSMultiDFBucketPaper
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    refine (PubLaSafe.any C ℓ encT idOf N _).bind fun kr _ =>
      (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ =>
        (rootFSMultiDFBucketPaper_coins C ℓ encPt (R := fun P x => bLa N P x)
          (fun ha => PubLaSafe.pure ha) (fun h1 h2 => h1.bind h2)
          (fun {_} _ => PubLaSafe.any C ℓ encT idOf N _) Δbucket qep tL par 0 false lam
          ((bPRNG).init kr) {}).bind fun ⟨⟨_, _, sid⟩, _⟩ ⟨_, _, _, hlf₁, _⟩ => ?_
    simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
    cases sid with
    | none => exact PubLaSafe.pure hlf₁
    | some _ =>
      dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]
      split_ifs
      all_goals exact PubLaSafe.pure hlf₁
  have hfull : bLa N (fun b => b = false)
      (match mode with
        | none => redFSAuthDFPaperMultiBucket L (dhScheme Dh) bPRNG bFS lam Δcka Δbucket qep true tL par A
        | some gMain =>
          redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) bPRNG bFS lam Δcka Δbucket qep gMain true tL par A) := by
    have hms : (bFS).maxSkip = maxForwardJumps := rfl
    rcases mode with _ | (_ | _)
    on_goal 1 => let m_opt : Option Bool := none
    on_goal 2 => let m_opt : Option Bool := some false
    on_goal 3 => let m_opt : Option Bool := some true
    all_goals
      dsimp only [redFSAuthDFPaperMultiBucket, redFSAuthDFPaperMultiBucketGen,
        redFSAuthDFPaperMultiBucketMode, redFSAuthDFPaperMultiBucketModeGen,
        engRunDFPaperBucket, engRunDFPaperBucketMode]
      rw [hms, bind_assoc]
      refine hinit.bind fun ⟨vs, h₁⟩ hlf₁ => ?_
      rcases vs with _ | ⟨vA, vB⟩
      · exact PubLaSafe.pure rfl
      · dsimp only
        simp only [bind_assoc, pure_bind]
        let st0 : Party → EndVP Pt := fun P =>
          match P with
          | .A => vA
          | .B => vB
        refine (simulateQ_la_safe C ℓ encT idOf (P := fun st : BucketEState Pt ℓ × Option ℕ => st.1.h.lfWin = false) _
            (fun q ⟨es, _⟩ hlf => by
              dsimp only [implEDFPaperBucket, implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF]
              simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_mk]
              exact (implEDFPaperBucketRaw_step_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep
                m_opt tL par q es hlf).bind fun ⟨_, _⟩ hlf' => PubLaSafe.pure hlf')
            A ({ g := { st := st0, b := false }, h := h₁ }, none) hlf₁).bind
          fun ⟨_, _⟩ hlf' => by
            simp only [↓reduceIte]
            exact PubLaSafe.pure hlf'
  intro w hw
  unfold PubLaSafe at hfull
  exact (hfull (fun _ => false) (fun _ => none) (fun _ _ h => nomatch h) w hw).1

theorem redFSAuthDFPaperMultiBucketAny_la_false_q_zero
    (lam : Pt) (L N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (A : EndAdv Pt ℓ) (hq0 : MakesAtMostQueriesDF A 0) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N false
      (match mode with
        | none => redFSAuthDFPaperMultiBucket L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep false tL par A
        | some gMain => redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep gMain false tL par A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hq0' : A.IsQueryBoundP (fun x => x.isRight = true) 0 := by
    unfold MakesAtMostQueriesDF at hq0
    convert hq0 using 1
    funext x
    rcases x with _ | _
    all_goals rfl
  have hms : (bFS).maxSkip = maxForwardJumps := rfl
  intro w hw
  rcases mode with _ | (_ | _)
  all_goals
    dsimp only [redFSAuthDFPaperMultiBucket, redFSAuthDFPaperMultiBucketGen,
      redFSAuthDFPaperMultiBucketMode, redFSAuthDFPaperMultiBucketModeGen,
      engRunDFPaperBucket, engRunDFPaperBucketMode] at hw
    rw [hms, bind_assoc] at hw
    rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw with
      ⟨⟨⟨⟨vs, h₀⟩, rc₀⟩, σ₀⟩, _, hw₁⟩
    rcases vs with _ | ⟨vA, vB⟩
    · obtain rfl := mem_bRun_pure C ℓ encT idOf (by simpa only [pure_bind] using hw₁)
      rfl
    · simp only [bind_assoc, pure_bind] at hw₁
      rcases runPubIdeal_bind_support_false _ _ rc₀ σ₀ hw₁ with ⟨z₁, hz₁, hw₂⟩
      let st0 : Party → EndVP Pt := fun P =>
        match P with
        | .A => vA
        | .B => vB
      have hnone := simulateQ_runPubIdeal_inv C ℓ encT idOf (bad := fun x => x.isRight = true)
        (P := fun (st : BucketEState Pt ℓ × Option ℕ) _ => st.2 = none) _ (fun q st rc σ u hnb h2 hu => by
          rcases q with n | _
          · have hnw : (!st.1.g.win && st.1.g.win) = false := by
              cases st.1.g.win
              all_goals rfl
            simp only [implEDFPaperBucket, implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF,
              Bool.false_eq_true, ↓reduceIte, StateT.run_mk] at hu
            rcases runPubIdeal_bind_support_false _ _ rc σ hu with ⟨v, hv, huv⟩
            rcases runPubIdeal_coinsE_support C ℓ encT idOf N n st.1 rc σ hv with ⟨hve, _, _⟩
            rw [hve] at huv
            obtain rfl := mem_bRun_pure C ℓ encT idOf
              (by simpa only [hnw, Bool.false_eq_true, ↓reduceIte] using huv)
            exact h2
          · exact (hnb rfl).elim)
        A (Or.inr hq0') ({ g := { st := st0, b := false }, h := h₀ }, none) rc₀ σ₀ rfl z₁ hz₁
      obtain rfl := mem_bRun_pure C ℓ encT idOf
        (by simpa only [authOutBucket, hnone, Bool.false_eq_true, ↓reduceIte] using hw₂)
      rfl

end BucketLaAndQZero

/-! ## 2. Bucket Arithmetic, Coin-Only `startSend`/`startRecv`, & Global/Epoch Invariants -/

section BucketStepsAndInvs

theorem healEpoch_le_of_inStage2BucketGen {Δbucket u : ℕ} {tL : Option ℕ} {par : Bool}
    (hΔb : 2 ≤ Δbucket) (hb : inStage2BucketGen Δbucket tL par u = true) :
    healEpoch tL ≤ u := by
  simp only [inStage2BucketGen, Bool.and_eq_true] at hb
  have h1 := hb.1
  cases tL with
  | none => exact Nat.zero_le _
  | some _ => simp only [healEpoch, lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at h1 ⊢; omega

theorem block_eq_imp_epoch_eq {q Δbucket : ℕ} {tL : Option ℕ} {par : Bool} {u t sIdx : ℕ}
    (hΔb : 2 ≤ Δbucket) (hb_u : inStage2BucketGen Δbucket tL par u = true)
    (hb_t : inStage2BucketGen Δbucket tL par t = true)
    (hdiv_u : sIdx / q = u - healEpoch tL) (hdiv_t : sIdx / q = t - healEpoch tL) : u = t := by
  have := healEpoch_le_of_inStage2BucketGen hΔb hb_u
  have := healEpoch_le_of_inStage2BucketGen hΔb hb_t
  omega

@[expose] def IsTargetEpoch (Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) : Prop :=
  inStage2BucketGen Δbucket tL par t = true ∧ lastLeakGuessAdmissible (2 + Δcka) tL t = true ∧ t ≤ qep + 1

@[expose] def EpochBad {St Msg C : Type} (tL : Option ℕ) (t : ℕ) (g : GameState St Msg C) : Prop :=
  ∃ lk ∈ g.leaks, ltOpt tL lk = true ∧ lk < t

private theorem EpochBad.of_sub_leaks {St₁ St₂ Msg C₁ C₂ : Type}
    {tL : Option ℕ} {t : ℕ} {g₁ : GameState St₁ Msg C₁} {g₂ : GameState St₂ Msg C₂}
    (h : EpochBad tL t g₁) (hsub : ∀ lk ∈ g₁.leaks, lk ∈ g₂.leaks) : EpochBad tL t g₂ :=
  let ⟨lk, hlk, hlt, hlt_t⟩ := h; ⟨lk, hsub lk hlk, hlt, hlt_t⟩

@[expose] def EpochCompEntry {ℓ : ℕ} (q : ℕ) (tL : Option ℕ) (t : ℕ) (es : BucketEState Pt ℓ) : Prop :=
  t ≤ es.g.epoch (Party.senderOf t) ∧ (∃ cur, es.g.tL = some cur ∧ t ≤ cur) ∧
  (∀ r ∈ es.g.trans, r.pos.epoch = t → r.pos ∈ es.g.comp) ∧
  (∀ P sIdx, sIdx / q = t - healEpoch tL → (es.g.st P).vS ≠ some (.inr sIdx)) ∧
  (∀ P sIdx, (es.g.st P).vR t ≠ some (.inr sIdx)) ∧
  (∀ Tc σc k optIdx, es.h.cache t = some (Tc, σc, k, optIdx) → optIdx = none)

@[expose] def EpochPre {ℓ : ℕ} (q : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  (∀ P, es.g.epoch P < t) ∧ (∀ cur, es.g.tL = some cur → cur < t) ∧
  postLeakDFBucket tL es.g = false ∧ (∀ P, (es.g.st P).vR t = none) ∧
  (∀ P sIdx, sIdx / q = t - healEpoch tL → (es.g.st P).vS ≠ some (.inr sIdx)) ∧
  es.h.cache t = none ∧
  (∀ sIdx st, sIdx / q = t - healEpoch tL → σ sIdx = some st → IdleSessInv st)

@[expose] def EpochIdealAt {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t s₀ : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  s₀ / q = t - healEpoch tL ∧ t ≤ es.g.epoch (Party.senderOf t) ∧
  (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.2.1 = r.pos.idx) ∧
  (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
  (∀ P sIdx, sIdx / q = t - healEpoch tL → (es.g.st P).vS = some (.inr sIdx) →
    P = Party.senderOf t ∧ sIdx = s₀ ∧
    ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
      es.g.epoch (Party.senderOf t) = t ∧
      ((σ s₀ = none ∧ es.g.idx (Party.senderOf t) = 0) ∨
        ∃ st, σ s₀ = some st ∧ st.1.lastSentIdx = es.g.idx (Party.senderOf t)))) ∧
  (∀ sIdx st, sIdx / q = t - healEpoch tL → sIdx ≠ s₀ → σ sIdx = some st → IdleSessInv st) ∧
  (σ s₀ = none → ∀ r ∈ es.g.trans, r.pos.epoch ≠ t) ∧
  (∀ st, σ s₀ = some st → SessStInv Δcka t es.g st) ∧
  (∀ P v, (es.g.st P).vR t = some v → v = .inr s₀) ∧
  (t ≤ es.g.epoch (Party.receiverOf t) → (es.g.st (Party.receiverOf t)).vR t = some (.inr s₀)) ∧
  (0 < t → ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some s₀) ∧
    (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).curCkaMsg = some Tc) ∧
    (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.1.2 = some Tc))

@[expose] def EpochIdeal {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  ∃ s₀, EpochIdealAt q Δcka tL t s₀ es σ

@[expose] def EpochInv {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  EpochBad tL t es.g ∨ EpochCompEntry q tL t es ∨ EpochPre q tL t es σ ∨ EpochIdeal q Δcka tL t es σ

private theorem EpochIdealAt.congr_block {ℓ : ℕ} {q Δcka : ℕ} {tL : Option ℕ} {t s₀ : ℕ}
    {es : BucketEState Pt ℓ} {hs' : BucketHState Pt} {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (h : EpochIdealAt q Δcka tL t s₀ es σ) (hc : hs'.cache t = es.h.cache t)
    (hσ : ∀ sIdx, sIdx / q = t - healEpoch tL → σ' sIdx = σ sIdx) :
    EpochIdealAt q Δcka tL t s₀ { es with h := hs' } σ' := by
  rcases h with ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
  have hs₀_eq : σ' s₀ = σ s₀ := hσ s₀ hdiv
  exact ⟨hdiv, hep, hct_idx, hvS_eq,
    fun P sIdx hblk hvS => let ⟨hP, hsIdx, hsends⟩ := hvS_all P sIdx hblk hvS; ⟨hP, hsIdx, hs₀_eq ▸ hsends⟩,
    fun sIdx st hblk hne hst => hunused sIdx st hblk hne ((hσ sIdx hblk) ▸ hst),
    hs₀_eq ▸ hnone_tr, hs₀_eq ▸ hsome, hvR, hvR_ge, fun hpos => by simpa only [hc] using hpin hpos⟩

private theorem EpochInv.congr_block {ℓ : ℕ} {q Δcka : ℕ} {tL : Option ℕ} {t : ℕ}
    {es : BucketEState Pt ℓ} {hs' : BucketHState Pt} {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (h : EpochInv q Δcka tL t es σ) (hc : hs'.cache t = es.h.cache t)
    (hσ : ∀ sIdx, sIdx / q = t - healEpoch tL → σ' sIdx = σ sIdx) :
    EpochInv q Δcka tL t { es with h := hs' } σ' := by
  rcases h with hbad | hcomp | hpre | ⟨s₀, hidl⟩
  · exact Or.inl hbad
  · exact Or.inr (Or.inl ⟨hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1, hcomp.2.2.2.2.1,
      by simpa only [hc] using hcomp.2.2.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1,
      hc.trans hpre.2.2.2.2.2.1, fun sIdx st hblk hst => hpre.2.2.2.2.2.2 sIdx st hblk ((hσ sIdx hblk) ▸ hst)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s₀, hidl.congr_block hc hσ⟩))

private theorem healedBy_iff_postLeakDFBucket_false {St Msg C : Type} {Δcka t : ℕ}
    {tL : Option ℕ} {g : GameState St Msg C}
    (hadm : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (htL_mem : ∀ cur, g.tL = some cur → cur ∈ g.leaks) (hnot_bad : ¬ EpochBad tL t g) :
    healedBy g.tL (2 + Δcka) t = true ↔ postLeakDFBucket tL g = false := by
  unfold postLeakDFBucket
  cases hcur : g.tL with
  | none => simp [healedBy]
  | some cur =>
    dsimp only
    constructor
    · intro hheal
      by_contra hlt_ne
      simp only [Bool.not_eq_false] at hlt_ne
      simp only [healedBy, decide_eq_true_eq] at hheal
      exact hnot_bad ⟨cur, htL_mem cur hcur, hlt_ne, by omega⟩
    · intro hlt_f
      cases tL with
      | none => simp [ltOpt] at hlt_f
      | some _ =>
        simp only [ltOpt, decide_eq_false_iff_not, not_lt] at hlt_f
        simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at hadm ⊢
        omega

structure GlobalBucketWF {ℓ : ℕ} (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (es : BucketEState Pt ℓ) : Prop where
  habort : es.abort = false
  hwin : es.g.win = false
  hid : ∀ P, (es.g.st P).id = P
  htcur : ∀ P, (es.g.st P).tcur = es.g.epoch P
  htL_mem : ∀ cur, es.g.tL = some cur → cur ∈ es.g.leaks
  hsess_zero : ∀ ik ∈ es.h.sessions 0, inStage2BucketGen Δbucket tL par 0 = true ∧ (es.h.sessions 0).length = 1
  hsess_pos : ∀ u, 1 ≤ u → (es.h.sessions u).length + rem ≤ q
  hcache_blk : ∀ u Tc σc k sIdx, es.h.cache u = some (Tc, σc, k, some sIdx) →
    1 ≤ u ∧ inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL
  hvR_blk : ∀ P u sIdx, (es.g.st P).vR u = some (.inr sIdx) →
    inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL
  hvS_blk : ∀ P sIdx, (es.g.st P).vS = some (.inr sIdx) →
    ∃ u, u ≤ es.g.epoch P ∧ (P.sendsIn (es.g.epoch P) = true → u = es.g.epoch P) ∧
      P = Party.senderOf u ∧ inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL
  htrans_wf : ∀ r ∈ es.g.trans,
    r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ es.g.epoch r.pos.sender ∧ (r.pos.epoch = es.g.epoch r.pos.sender → r.pos.idx ≤ es.g.idx r.pos.sender)

private theorem GlobalBucketWF.mono_rem {ℓ q Δbucket qep rem₁ rem₂ : ℕ} {tL : Option ℕ} {par : Bool}
    {es : BucketEState Pt ℓ} (h : GlobalBucketWF q Δbucket qep tL par rem₂ es) (hle : rem₁ ≤ rem₂) :
    GlobalBucketWF q Δbucket qep tL par rem₁ es :=
  { h with hsess_pos := fun u hu => by have := h.hsess_pos u hu; omega }

private theorem GlobalBucketWF.of_h_eq {ℓ q Δbucket qep rem : ℕ} {tL : Option ℕ} {par : Bool}
    {es : BucketEState Pt ℓ} {hs₁ hs₂ : BucketHState Pt}
    (h : GlobalBucketWF q Δbucket qep tL par rem { es with h := hs₁ })
    (hc : hs₂.cache = hs₁.cache) (hse : hs₂.sessions = hs₁.sessions) :
    GlobalBucketWF q Δbucket qep tL par rem { es with h := hs₂ } :=
  { h with
    hsess_zero := hse ▸ h.hsess_zero
    hsess_pos := fun u hu => hse ▸ h.hsess_pos u hu
    hcache_blk := fun u Tc σc k idx h1 => h.hcache_blk u Tc σc k idx (hc ▸ h1) }

@[expose] def BucketWon {ℓ : ℕ} (Δcka : ℕ) (tL : Option ℕ) (es : BucketEState Pt ℓ) (winEp : Option ℕ) : Prop :=
  es.g.win = true ∧ ∀ tWin, winEp = some tWin → lastLeakGuessAdmissible (2 + Δcka) tL tWin = false ∨ EpochBad tL tWin es.g

@[expose] def BucketActive {ℓ : ℕ} (q Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (st : BucketEState Pt ℓ × Option ℕ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  st.2 = none ∧ GlobalBucketWF q Δbucket qep tL par rem st.1 ∧
  (∀ t, IsTargetEpoch Δcka Δbucket qep tL par t → EpochInv q Δcka tL t st.1 σ)

@[expose] def BucketInv {ℓ : ℕ} (q Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (st : BucketEState Pt ℓ × Option ℕ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  st.1.abort = true ∨ BucketWon Δcka tL st.1 st.2 ∨ BucketActive q Δcka Δbucket qep tL par rem st σ

theorem authOutBucket_eq_false_of_bucketInv {ℓ : ℕ} {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool} {rem : ℕ}
    {st : BucketEState Pt ℓ × Option ℕ} {σ : ℕ → Option (IdealHSt Pt ℓ)}
    (hinv : BucketInv q Δcka Δbucket qep tL par rem st σ) :
    authOutBucket (2 + Δcka) tL st = false := by
  rcases st with ⟨es, winEp⟩
  dsimp only [BucketInv, BucketWon, BucketActive] at hinv
  rcases hinv with hab | ⟨_, hbad_win⟩ | ⟨rfl, _, _⟩
  · cases winEp <;> simp [authOutBucket, authOut, hab]
  · cases winEp with
    | none => rfl
    | some tWin =>
      rcases hbad_win tWin rfl with hadm_f | ⟨lk, hlk_mem, hlt, hlt_t⟩
      · simp [authOutBucket, authOut, authLosingConditionsAvoided, hadm_f]
      · have hall_f : (es.g.leaks.all fun l => !(ltOpt tL l && decide (l < tWin))) = false :=
          Bool.eq_false_iff.mpr fun hall => by
            have := List.all_eq_true.mp hall lk hlk_mem; simp [hlt, hlt_t] at this
        simp only [authOutBucket, authOut, authLosingConditionsAvoided, hall_f, Bool.and_false, Bool.false_and]
  · rfl

theorem initFSMultiDFBucketPaper_bucketInv
    (lam : Pt) (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket) :
    CoinOnly (fun p =>
      ∀ vA vB, p.1 = some (vA, vB) →
        BucketInv q Δcka Δbucket qep tL par q
          ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := p.2 }, none)
          (fun _ => (none : Option (IdealHSt Pt ℓ))))
      C ℓ encT idOf N
      ((initFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (EndFS Pt C ℓ encT idOf) lam Δbucket qep tL par).run {}) := by
  unfold initFSMultiDFBucketPaper
  simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
  refine (CoinOnly.sampleT C ℓ encT idOf N).bind fun kr _ =>
    (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ =>
      (rootFSMultiDFBucketPaper_coins C ℓ encPt (R := fun P x => CoinOnly P C ℓ encT idOf N x)
        (fun ha => CoinOnly.pure ha) (fun h1 h2 => h1.bind h2) (fun {_} _ => CoinOnly.sampleT C ℓ encT idOf N)
        Δbucket qep tL par 0 false lam ((bPRNG).init kr) {}).bind
        fun ⟨⟨σ0, k0, sid⟩, hs₁⟩ ⟨hc₁, hse₁, _, _, hsid⟩ => ?_
  have hs1_s : ∀ u, hs₁.sessions u = [] := congrFun hse₁
  have hs1_c : ∀ u, hs₁.cache u = none := congrFun hc₁
  simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
  rcases hsid with ⟨_, _, hbuck0, hsome⟩ | ⟨hnot0, rfl⟩
  · rcases Option.isSome_iff_exists.mp hsome with ⟨ik, rfl⟩
    have htH0 : healEpoch tL = 0 := Nat.eq_zero_of_le_zero (healEpoch_le_of_inStage2BucketGen hΔb hbuck0)
    have hdiv0 : 0 / q = 0 := Nat.div_eq_of_lt (by omega)
    dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]
    simp only [hs1_s, List.not_mem_nil, ↓reduceIte, List.length_nil, Nat.add_zero, htH0, Nat.sub_self, Nat.mul_zero]
    refine CoinOnly.pure fun vA vB hv => ?_
    injection hv with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine Or.inr (Or.inr ⟨rfl,
      { habort := rfl, hwin := rfl, hid := fun P => by cases P <;> rfl, htcur := fun P => by cases P <;> rfl,
        htL_mem := fun _ h => by simp at h, hsess_zero := fun _ _ => ⟨hbuck0, rfl⟩,
        hsess_pos := fun u hu => by simp [Function.update_of_ne (show u ≠ 0 by omega), hs1_s],
        hcache_blk := fun _ _ _ _ _ h => by simp [hs1_c] at h,
        hvR_blk := fun P _ _ hvR => by cases P <;> simp at hvR; rcases hvR with ⟨rfl, rfl⟩; exact ⟨hbuck0, Nat.zero_le _, by rw [hdiv0, htH0]⟩,
        hvS_blk := fun P _ hvS => by cases P <;> simp at hvS; subst hvS; exact ⟨0, le_rfl, fun _ => rfl, rfl, hbuck0, Nat.zero_le _, by rw [hdiv0, htH0]⟩,
        htrans_wf := fun _ h => by simp at h }, fun t ht => ?_⟩)
    by_cases ht0 : t = 0
    · subst ht0
      exact Or.inr (Or.inr (Or.inr ⟨0, by rw [hdiv0, htH0], le_rfl, fun _ h => by simp at h, fun _ => rfl,
        fun P _ _ hvS => by cases P <;> simp at hvS; subst hvS; exact ⟨rfl, rfl, fun _ => ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
        fun _ _ _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h,
        fun P _ hvR => by cases P <;> simp at hvR; exact hvR.symm, fun _ => rfl, fun h => by omega⟩))
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      exact Or.inr (Or.inr (Or.inl ⟨fun _ => hpos, fun _ h => by simp at h, rfl, fun P => by cases P <;> simp [Nat.ne_of_gt hpos],
        fun P _ hblk hvS => by cases P <;> simp at hvS; subst hvS; rw [hdiv0, htH0, Nat.sub_zero] at hblk; omega,
        by simp [hs1_c], fun _ _ _ h => by simp at h⟩))
  · dsimp only [regSessOptMultiDFBucket]
    refine CoinOnly.pure fun vA vB hv => ?_
    injection hv with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine Or.inr (Or.inr ⟨rfl,
      { habort := rfl, hwin := rfl, hid := fun P => by cases P <;> rfl, htcur := fun P => by cases P <;> rfl,
        htL_mem := fun _ h => by simp at h, hsess_zero := fun _ h => by simp [hs1_s] at h,
        hsess_pos := fun _ _ => by simp [hs1_s], hcache_blk := fun _ _ _ _ _ h => by simp [hs1_c] at h,
        hvR_blk := fun P _ _ hvR => by cases P <;> simp at hvR, hvS_blk := fun P _ hvS => by cases P <;> simp at hvS,
        htrans_wf := fun _ h => by simp at h }, fun t ht => ?_⟩)
    have hpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · rcases hnot0 with hpl | hgt | hfb <;> [cases hpl; omega; (rw [ht.1] at hfb; cases hfb)]
      · exact hpos
    exact Or.inr (Or.inr (Or.inl ⟨fun _ => hpos, fun _ h => by simp at h, rfl, fun P => by cases P <;> simp [Nat.ne_of_gt hpos],
      fun P _ _ hvS => by cases P <;> simp at hvS, by simp [hs1_c], fun _ _ _ h => by simp at h⟩))

end BucketStepsAndInvs

/-! ## 3. Bucket Hook Step Lemmas (`fsSend`, `fsRecv`, `corruptSender`) -/

section BucketHookSteps

private abbrev SafeOrPinBucket {ℓ : ℕ} (Δcka t sIdx : ℕ) (es : BucketEState Pt ℓ) : Prop :=
  healedBy es.g.tL (2 + Δcka) t = true ∨ (∃ Q, (es.g.st Q).vR t = some (.inr sIdx)) ∨
  (0 < t ∧ (∃ r_hdr ∈ es.g.trans, r_hdr.pos.epoch = t) ∧
    ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some sIdx))

private abbrev EpochCleanAt {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  EpochPre q tL t es σ ∨ EpochIdeal q Δcka tL t es σ

private theorem EpochCleanAt.congr_h {ℓ q Δcka t : ℕ} {tL : Option ℕ}
    {es : BucketEState Pt ℓ} {hs' : BucketHState Pt} {σ : ℕ → Option (IdealHSt Pt ℓ)}
    (hcl : EpochCleanAt q Δcka tL t es σ) (hc : hs'.cache t = es.h.cache t) :
    EpochCleanAt q Δcka tL t { es with h := hs' } σ :=
  hcl.imp
    (fun hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hc.trans hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩)
    fun ⟨s₀, hidl⟩ => ⟨s₀, hidl.congr_block hc fun _ _ => rfl⟩

private theorem EpochIdealAt.upd_s0 {ℓ q Δcka t s₀ : ℕ} {tL : Option ℕ}
    {es : BucketEState Pt ℓ} {g' : EndCtx Pt ℓ} {hs' : BucketHState Pt}
    {σ : ℕ → Option (IdealHSt Pt ℓ)} {st₀ st' : IdealHSt Pt ℓ}
    (hidl : EpochIdealAt q Δcka tL t s₀ es σ)
    (hst_g : g'.st = es.g.st) (hep_g : g'.epoch = es.g.epoch)
    (hidx_g : g'.idx = es.g.idx) (htr_g : g'.trans = es.g.trans)
    (hc : hs'.cache t = es.h.cache t)
    (hst₀ : (σ s₀ = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ s₀ = some st₀)
    (hls : st'.1.lastSentIdx = st₀.1.lastSentIdx)
    (hinv' : SessStInv Δcka t g' st') :
    EpochIdealAt q Δcka tL t s₀ { es with g := g', h := hs' } (Function.update σ s₀ (some st')) := by
  rcases hidl with ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, _, _, hvR, hvR_ge, hpin⟩
  refine ⟨hdiv, hep_g ▸ hep, htr_g ▸ hct_idx, fun he => hst_g ▸ hvS_eq (hep_g ▸ he),
    fun Q idx hblk hvSQ => ?_,
    fun idx st hblk hne hst => hunused idx st hblk hne (by grind [Function.update_of_ne]),
    fun h => by simp at h, fun st hst => by
      simp only [Function.update_self, Option.some.injEq] at hst
      exact hst ▸ hinv',
    fun P v hv => hvR P v (hst_g ▸ hv), fun hle => hst_g ▸ hvR_ge (hep_g ▸ hle),
    fun hpos => by simpa only [hc, hep_g, hst_g, htr_g] using hpin hpos⟩
  rcases hvS_all Q idx hblk (hst_g ▸ hvSQ) with ⟨rfl, rfl, hsendQ⟩
  exact ⟨rfl, rfl, fun hsIn => ⟨hep_g ▸ (hsendQ (hep_g ▸ hsIn)).1,
    Or.inr ⟨st', Function.update_self _ _ _, by grind [hInit]⟩⟩⟩

private theorem epochCleanAt_of_meta_eq {ℓ q Δcka t sIdx : ℕ} {tL : Option ℕ}
    {es : BucketEState Pt ℓ} {hs' : BucketHState Pt}
    {σ : ℕ → Option (IdealHSt Pt ℓ)} {st₀ st' : IdealHSt Pt ℓ}
    (hcl : EpochCleanAt q Δcka tL t es σ) (hblk : sIdx / q = t - healEpoch tL)
    (hst₀ : (σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ sIdx = some st₀)
    (hsc : st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt)
    (hls : st'.1.lastSentIdx = st₀.1.lastSentIdx)
    (hend : st'.1.ended = st₀.1.ended) (hit : st'.1.inTransit = st₀.1.inTransit)
    (hc : hs'.cache t = es.h.cache t) :
    EpochCleanAt q Δcka tL t { es with h := hs' } (Function.update σ sIdx (some st')) := by
  have hidle_upd : (∀ h : σ sIdx = some st₀, IdleSessInv st₀) → IdleSessInv st' := fun hi => by
    rcases hst₀ with ⟨_, b, rfl⟩ | hsm
    · exact ⟨hend, hsc, hit, hls⟩
    · have hi0 := hi hsm
      exact ⟨hend.trans hi0.1, hsc.trans hi0.2.1, hit.trans hi0.2.2.1, hls.trans hi0.2.2.2⟩
  rcases hcl with hpre | ⟨s₀, hidl⟩
  · refine Or.inl ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hc.trans hpre.2.2.2.2.2.1,
      fun j st hjb hst => ?_⟩
    by_cases hj : j = sIdx
    · grind [hidle_upd (hpre.2.2.2.2.2.2 sIdx st₀ hblk), Function.update_self]
    · exact hpre.2.2.2.2.2.2 j st hjb (by grind [Function.update_of_ne])
  · by_cases heq : s₀ = sIdx
    · subst heq
      have hst0_inv : SessStInv Δcka t es.g st₀ := by
        rcases hst₀ with ⟨hnone, b, rfl⟩ | hsome
        · exact SessStInv.of_idle (IdleSessInv.of_hInit b) (hidl.2.2.2.2.2.2.1 hnone)
        · exact hidl.2.2.2.2.2.2.2.1 st₀ hsome
      exact Or.inr ⟨s₀, hidl.upd_s0 rfl rfl rfl rfl hc hst₀ hls (hst0_inv.of_meta_eq hsc hls hend hit)⟩
    · rcases hidl with ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome_s₀, hvR, hvR_ge, hpin⟩
      refine Or.inr ⟨s₀, hdiv, hep, hct_idx, hvS_eq,
        fun Q idx hj_blk hvS => by
          simpa only [Function.update_of_ne heq] using hvS_all Q idx hj_blk hvS,
        fun j st hjb hne hst => by
          by_cases hj : j = sIdx
          · grind [hidle_upd (hunused sIdx st₀ hblk (hj ▸ hne)), Function.update_self]
          · exact hunused j st hjb hne (by grind [Function.update_of_ne]),
        fun hnone => hnone_tr (by grind [Function.update_of_ne]),
        fun st hst => hsome_s₀ st (by grind [Function.update_of_ne]),
        hvR, hvR_ge, fun hpos => by simpa only [hc] using hpin hpos⟩

private theorem epochIdealAt_of_corruptSender {ℓ q N Δcka t s₀ : ℕ} {tL : Option ℕ}
    {es : BucketEState Pt ℓ} {g' : EndCtx Pt ℓ} {hs' : BucketHState Pt}
    {σ : ℕ → Option (IdealHSt Pt ℓ)} {st₀ st₁ : IdealHSt Pt ℓ} {res : Option SS256}
    (hidl : EpochIdealAt q Δcka tL t s₀ es σ)
    (hst_g : g'.st = es.g.st) (hep_g : g'.epoch = es.g.epoch)
    (hidx_g : g'.idx = es.g.idx) (htr_g : g'.trans = es.g.trans)
    (hcomp_g : ∀ p ∈ es.g.comp, p ∈ g'.comp) (hnh : healedBy g'.tL (2 + Δcka) t = false)
    (hc : hs'.cache t = es.h.cache t)
    (hst₀ : (σ s₀ = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ s₀ = some st₀)
    (hu_cs : (res, st₁) ∈ support ((corruptSenderH (lChainPRG C.F) (hpIdeal N false) () :
      StateT (IdealHSt Pt ℓ) ProbComp _).run st₀)) :
    res.isSome = true ∧
      EpochIdealAt q Δcka tL t s₀ { es with g := g', h := hs' } (Function.update σ s₀ (some st₁)) := by
  have hst0_inv : SessStInv Δcka t es.g st₀ := by
    rcases hst₀ with ⟨hn, b, rfl⟩ | hsm
    · exact SessStInv.of_idle (IdleSessInv.of_hInit b) (hidl.2.2.2.2.2.2.1 hn)
    · exact hidl.2.2.2.2.2.2.2.1 st₀ hsm
  rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st₁ res hst0_inv.1 hu_cs with
    ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
  exact ⟨hsome_res, hidl.upd_s0 hst_g hep_g hidx_g htr_g hc hst₀ hls₁
    (hst0_inv.of_corruptSender htr_g hcomp_g hnh hend₁ hsc₁ hls₁ hit₁)⟩

private theorem fsRecv_bucket_accept_post {ℓ q Δcka t sIdx i' : ℕ} {tL : Option ℕ}
    {es : BucketEState Pt ℓ} {hs' : BucketHState Pt}
    {σc : ℕ → Option (IdealHSt Pt ℓ)} {c : Fig8C Pt}
    {rec : Option (Record (MsgPub ℓ) (Fig8C Pt))} {st₀ st' : IdealHSt Pt ℓ}
    (hblk : sIdx / q = t - healEpoch tL) (hcl : EpochCleanAt q Δcka tL t es σc)
    (hc : hs'.cache t = es.h.cache t)
    (hst₀ : (σc sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σc sIdx = some st₀)
    (hend' : st'.1.ended = st₀.1.ended) (hsc' : st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt)
    (hls' : st'.1.lastSentIdx = st₀.1.lastSentIdx)
    (hsub' : ∀ r_fs ∈ st'.1.inTransit, r_fs ∈ st₀.1.inTransit)
    (hcor_or_hit : st₀.1.isCompromised i' = true ∨
      ∃ r_hit ∈ st₀.1.inTransit, r_hit.ad.1 = c.1 ∧ r_hit.ct = c.2 ∧ r_hit.idx = i' ∧
        ∀ r_fs ∈ st'.1.inTransit, r_fs.idx ≠ i') :
    (rec = none → (es.g.inTransit (Party.senderOf t) c).isSome = false →
      es.g.trivial (2 + Δcka) ⟨Party.senderOf t, t, i'⟩ = true ∧
      EpochCleanAt q Δcka tL t { es with h := hs' } (Function.update σc sIdx (some st'))) ∧
    (∀ st_vp pos, pos.epoch = t → st_vp.id = Party.receiverOf t →
      st_vp.vS = (es.g.st (Party.receiverOf t)).vS → st_vp.vR t = some (.inr sIdx) →
      ((rec = none ∧ (es.g.inTransit (Party.senderOf t) c).isSome = false) ∨
        ∃ r ∈ es.g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c) →
      EpochCleanAt q Δcka tL t
        { es with g := es.g.accept (Party.receiverOf t) st_vp pos, h := hs' }
        (Function.update σc sIdx (some st'))) := by
  have hnot_idle : IdleSessInv st₀ → False := fun hi0 => by
    rcases hcor_or_hit with hcor | ⟨_, hr, _⟩
    · grind [isCompromised_of_senderCorruptedAt_none st₀.1 hi0.2.1 i']
    · simp [hi0.2.2.1] at hr
  rcases hst₀ with ⟨_, b, rfl⟩ | hσ
  · exact (hnot_idle (IdleSessInv.of_hInit b)).elim
  rcases hcl with hpre | ⟨s₀, hidl⟩
  · exact (hnot_idle (hpre.2.2.2.2.2.2 sIdx st₀ hblk hσ)).elim
  have hsx : sIdx = s₀ := by
    by_contra hne
    exact hnot_idle (hidl.2.2.2.2.2.1 sIdx st₀ hblk hne hσ)
  subst hsx
  have hne_rs := receiverOf_ne_senderOf t
  obtain ⟨h5_noacc, htriv_core, h5_acc⟩ :=
    sessStInv_fsRecv_accept_core (rec := rec) (hidl.2.2.2.2.2.2.2.1 st₀ hσ) hidl.2.2.1
      hend' hsc' hls' hsub' hcor_or_hit
  have hnoacc := hidl.upd_s0 rfl rfl rfl rfl hc (Or.inr hσ) hls' h5_noacc
  refine ⟨fun _ hnot_tr => ⟨(htriv_core hnot_tr).2.2, Or.inr ⟨sIdx, hnoacc⟩⟩,
    fun st_vp pos hpos_ep _ hvS' hvRt' hcase => ?_⟩
  rcases hnoacc with ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, _, _, hvR, _, hpin⟩
  have hep_s : (es.g.accept (Party.receiverOf t) st_vp pos).epoch (Party.senderOf t) =
      es.g.epoch (Party.senderOf t) := by
    simp [GameState.accept, GameState.delete, Function.update_of_ne hne_rs.symm]
  have hvS_acc := upd_proj_eq es.g.st (Party.receiverOf t) st_vp (·.vS) hvS'
  refine Or.inr ⟨sIdx, hdiv, hep_s ▸ hep, fun r hr he => hct_idx r (List.mem_filter.mp hr).1 he,
    fun he => (hvS_acc _).trans (hvS_eq (hep_s ▸ he)),
    fun Q idx hb hvSQ => by
      rcases hvS_all Q idx hb (hvS_acc Q ▸ hvSQ) with ⟨rfl, rfl, hsend⟩
      exact ⟨rfl, rfl, fun hsIn => ⟨hep_s.trans (hsend (hep_s ▸ hsIn)).1, (hsend (hep_s ▸ hsIn)).2⟩⟩,
    hunused, fun h => by simp at h,
    fun st hst => by
      simp only [Function.update_self, Option.some.injEq] at hst
      exact hst ▸ h5_acc st_vp pos hpos_ep hcase,
    fun Q v hv => by
      by_cases hQ : Q = Party.receiverOf t
      · subst hQ
        simp only [GameState.accept, GameState.delete, Function.update_self] at hv
        exact Option.some.inj (hv.symm.trans hvRt')
      · exact hvR Q v (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hv),
    fun _ => by simp [GameState.accept, GameState.delete, hvRt'],
    fun hpos => by
      rcases hpin hpos with ⟨Tc, σc_i, k_i, hc_Tc, hcur_Tc, htr_Tc⟩
      exact ⟨Tc, σc_i, k_i, hc_Tc,
        fun he => by
          simp only [GameState.accept, GameState.delete, Function.update_of_ne hne_rs.symm]
          exact hcur_Tc (hep_s ▸ he),
        fun r hr he => htr_Tc r (List.mem_filter.mp hr).1 he⟩⟩

end BucketHookSteps

/-! ## 4. Oracle-Step Preservation (`vRecv`, `corrEPaperBucket`, `transmitEBucket`) -/

section BucketOracleSteps

private theorem EpochInv.accept_ne {ℓ q Δcka : ℕ} {tL : Option ℕ} {t u : ℕ} {P : Party}
    {es : BucketEState Pt ℓ} {st' : EndVP Pt} {pos : Pos} {hs' : BucketHState Pt}
    {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (hne : t ≠ u) (hpos_ep : pos.epoch = u) (hle_ep1 : u ≤ es.g.epoch P + 1) (hnot_sends : P.sendsIn u = false)
    (hvS : st'.vS = (es.g.st P).vS) (hvR_t : st'.vR t = (es.g.st P).vR t)
    (hcur : u ≤ es.g.epoch P → st'.curCkaMsg = (es.g.st P).curCkaMsg)
    (hc : hs'.cache t = es.h.cache t) (hσ : ∀ j, j / q = t - healEpoch tL → σ' j = σ j)
    (hinv : EpochInv q Δcka tL t es σ) :
    EpochInv q Δcka tL t { es with g := es.g.accept P st' pos, h := hs' } σ' := by
  have hvS_acc := upd_proj_eq es.g.st P st' (·.vS) hvS
  have hvR_acc := upd_proj_eq es.g.st P st' (fun s => s.vR t) hvR_t
  have hep_mono : ∀ Q, es.g.epoch Q ≤ (es.g.accept P st' pos).epoch Q := fun Q => by
    by_cases hQ : Q = P
    · simp [hQ, GameState.accept, GameState.delete]
    · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ]
  have hep_eq : ∀ Q, (es.g.accept P st' pos).epoch Q = t → es.g.epoch Q = t := fun Q heq => by
    by_cases hQ : Q = P
    · simp only [hQ, GameState.accept, GameState.delete, Function.update_self, hpos_ep] at heq ⊢
      omega
    · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using heq
  rcases hinv.congr_block hc hσ with hbad | hcomp | hpre |
      ⟨s₀, hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
  · exact Or.inl hbad
  · exact Or.inr (Or.inl ⟨le_trans hcomp.1 (hep_mono _), hcomp.2.1, fun r hr hep0 => by
        simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr ⊢
        exact ⟨hcomp.2.2.1 r hr.1 hep0, fun h => hne (hep0.symm.trans (h ▸ hpos_ep))⟩,
      fun Q idx hblk => hvS_acc Q ▸ hcomp.2.2.2.1 Q idx hblk,
      fun Q idx => hvR_acc Q ▸ hcomp.2.2.2.2.1 Q idx, hcomp.2.2.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨fun Q => by
        by_cases hQ : Q = P
        · have hlt := hpre.1 P
          simp only [hQ, GameState.accept, GameState.delete, Function.update_self, hpos_ep] at hlt ⊢
          omega
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hpre.1 Q,
      hpre.2.1, hpre.2.2.1, fun Q => hvR_acc Q ▸ hpre.2.2.2.1 Q,
      fun Q idx hblk => hvS_acc Q ▸ hpre.2.2.2.2.1 Q idx hblk, hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s₀, hdiv, le_trans hep (hep_mono _),
      fun r hr hr_ep => hct_idx r (List.mem_filter.mp hr).1 hr_ep,
      fun he => (hvS_acc _).trans (hvS_eq (hep_eq _ he)),
      fun Q idx hblk hvSQ => by
        rcases hvS_all Q idx hblk (hvS_acc Q ▸ hvSQ) with ⟨rfl, rfl, hsend⟩
        exact ⟨rfl, rfl, fun hsIn => by
          have hep_same := accept_epoch_eq_of_sendsIn hpos_ep hnot_sends hsIn
          rw [hep_same] at hsIn ⊢
          exact hsend hsIn⟩,
      hunused, fun hnone r hr hr_ep => hnone_tr hnone r (List.mem_filter.mp hr).1 hr_ep,
      fun st hst => (hsome st hst).of_accept_ne (hpos_ep.symm ▸ hne.symm),
      fun Q v0 hv0 => hvR Q v0 (hvR_acc Q ▸ hv0),
      fun hge => (hvR_acc _).trans (hvR_ge (by
        by_cases hQ : Party.receiverOf t = P
        · simp only [hQ, GameState.accept, GameState.delete, Function.update_self, hpos_ep] at hge ⊢
          omega
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hge)),
      fun ht_pos => by
        rcases hpin ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
        refine ⟨Tc, σc, k, hc_Tc, fun hep_acc => ?_, fun r hr hr_ep => htr_Tc r (List.mem_filter.mp hr).1 hr_ep⟩
        have hcur0 := hcur_Tc (hep_eq _ hep_acc)
        by_cases hQ : Party.senderOf t = P
        · simp only [hQ, GameState.accept, GameState.delete, Function.update_self, hpos_ep] at hep_acc ⊢
          exact (hcur (by omega)).trans (hQ ▸ hcur0)
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hcur0⟩))

private theorem GlobalBucketWF.of_accept {ℓ q Δbucket qep rem u : ℕ} {tL : Option ℕ} {par : Bool}
    {P : Party} {es : BucketEState Pt ℓ} {st' : EndVP Pt} {pos : Pos} {hs' : BucketHState Pt}
    (hwf : GlobalBucketWF q Δbucket qep tL par rem { es with h := hs' })
    (hpos_ep : pos.epoch = u) (hnot_sends : P.sendsIn u = false)
    (hid' : st'.id = P) (htcur' : st'.tcur = max (es.g.epoch P) u) (hvS' : st'.vS = (es.g.st P).vS)
    (hvR_ne' : ∀ u', u' ≠ u → st'.vR u' = (es.g.st P).vR u')
    (hvR_u' : ∀ sIdx, st'.vR u = some (.inr sIdx) →
      inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL) :
    GlobalBucketWF q Δbucket qep tL par rem { es with g := es.g.accept P st' pos, h := hs' } :=
  { hwf with
    hid := fun Q => (upd_proj_eq es.g.st P st' (·.id) (hid'.trans (hwf.hid P).symm) Q).trans (hwf.hid Q)
    htcur := fun Q => by
      by_cases hQ : Q = P
      · simp [hQ, GameState.accept, GameState.delete, htcur', hpos_ep]
      · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hwf.htcur Q
    hvR_blk := fun Q u' sIdx hvR => by
      by_cases hQ : Q = P
      · simp only [hQ, GameState.accept, GameState.delete, Function.update_self] at hvR
        by_cases hu' : u' = u
        · exact hu' ▸ hvR_u' sIdx (hu' ▸ hvR)
        · exact hwf.hvR_blk P u' sIdx (hvR_ne' u' hu' ▸ hvR)
      · exact hwf.hvR_blk Q u' sIdx (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hvR)
    hvS_blk := fun Q sIdx hvSQ => by
      rcases hwf.hvS_blk Q sIdx ((upd_proj_eq es.g.st P st' (·.vS) hvS' Q).symm.trans hvSQ) with
        ⟨u0, hle0, hsends0, hP0, hbk0, hqep0, hdiv0⟩
      refine ⟨u0, ?_, fun hsIn => by
        have hep_same := accept_epoch_eq_of_sendsIn hpos_ep hnot_sends hsIn
        rw [hep_same] at hsIn ⊢
        exact hsends0 hsIn, hP0, hbk0, hqep0, hdiv0⟩
      by_cases hQ : Q = P
      · simp only [hQ, GameState.accept, GameState.delete, Function.update_self, hpos_ep] at hle0 ⊢
        omega
      · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hle0]
    htrans_wf := fun r hr => by
      rcases hwf.htrans_wf r (List.mem_filter.mp hr).1 with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, ?_, fun hmax => ?_⟩
      · by_cases hS : r.pos.sender = P
        · simp only [hS, GameState.accept, GameState.delete, Function.update_self, hpos_ep] at h3 ⊢
          omega
        · simp [GameState.accept, GameState.delete, Function.update_of_ne hS, h3]
      · by_cases hS : r.pos.sender = P
        · simp only [hS, GameState.accept, GameState.delete, Function.update_self, hpos_ep] at h3 hmax
          have hne : r.pos.epoch ≠ u := fun he => by
            cases P
            all_goals grind [Party.senderOf, Party.sendsIn]
          exact h4 (by
            dsimp only
            rw [hS]
            omega)
        · exact h4 (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hmax) }

private theorem vRecv_bucket_step
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket)
    (hk : BucketHooks Pt ℓ)
    (hfr_eq : hk.fsRecv = (bHk (q + 1) Δcka Δbucket qep tL par false).fsRecv)
    (hsr_spec : ∀ t_recv P ctx γ σr Tn hs,
      CoinOnly (StartRecvPost (q + 1) Δbucket qep tL par t_recv ctx Tn hs) C ℓ encT idOf N
        ((hk.startRecv ctx P t_recv γ σr Tn).run hs))
    (rem' : ℕ) (P : Party) (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (c : Fig8C Pt) (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (hcall : es.g.safeInj (2 + Δcka) = true ∨ ∃ r_hdr ∈ es.g.trans, r_hdr.ct.1 = c.1)
    (w : ((Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) × BucketHState Pt) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (bRun N false ((vRecv hk es.g P (es.g.st P) c rec).run es.h) rc σ)) :
    (w.1.1.1 = some none →
      BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := w.1.1.2 }, none) w.2) ∧
    ∀ st' t' i' m', w.1.1.1 = some (some (st', t', i', m')) →
      t' = c.1.1 ∧
      (rec = none → (es.g.inTransit P.other c).isSome = false →
        IsTargetEpoch Δcka Δbucket qep tL par c.1.1 → ¬ EpochBad tL c.1.1 es.g →
        es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true) ∧
      (rec = none → (es.g.inTransit P.other c).isSome = false →
        BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := w.1.1.2 }, none) w.2) ∧
      (∀ pos : Pos, pos.epoch = c.1.1 →
        ((rec = none ∧ (es.g.inTransit P.other c).isSome = false) ∨
          ∃ r ∈ es.g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c) →
        BucketActive q Δcka Δbucket qep tL par rem'
          ({ es with g := es.g.accept P st' pos, h := w.1.1.2 }, none) w.2) := by
  rcases hact with ⟨_, hwf, hep_inv⟩
  dsimp only at hwf hep_inv
  unfold vRecv at hw
  set u := c.1.1
  by_cases hguard : (P.sendsIn u || decide (es.g.epoch P + 1 < u)) = true
  · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
      (by simpa only [hwf.hid P, hwf.htcur P, hguard, ↓reduceIte] using hw)
    exact ⟨fun _ => ⟨rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩, fun _ _ _ _ h => nomatch h⟩
  simp only [hwf.hid P, hwf.htcur P, hguard, Bool.false_eq_true, ↓reduceIte] at hw
  have hnot_sends : P.sendsIn u = false := by grind
  have hle_ep1 : u ≤ es.g.epoch P + 1 := by grind
  have hP_recv : P = Party.receiverOf u ∧ P.other = Party.senderOf u := by
    cases P
    all_goals grind [Party.sendsIn, Party.receiverOf, Party.senderOf, Party.other]
  have hCleanOf : IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u es.g →
      ¬ EpochCompEntry q tL u es → EpochCleanAt q Δcka tL u es σ := fun ht hnb hnc => by
    rcases hep_inv u ht with hbad | hcomp | hpre | hidl
    · exact (hnb hbad).elim
    · exact (hnc hcomp).elim
    · exact Or.inl hpre
    · exact Or.inr hidl
  let VRecvMid (s₁ : EndVP Pt) (hs₁ : BucketHState Pt) (v : RS256 ⊕ ℕ) : Prop :=
    GlobalBucketWF q Δbucket qep tL par rem' { es with h := hs₁ } ∧ hs₁.cache = es.h.cache ∧
    s₁.id = P ∧ s₁.tcur = max (es.g.epoch P) u ∧ s₁.vS = (es.g.st P).vS ∧
    (u ≤ es.g.epoch P → s₁.curCkaMsg = (es.g.st P).curCkaMsg) ∧
    (∀ u', u' ≠ u → s₁.vR u' = (es.g.st P).vR u') ∧
    (∀ rs, v = .inl rs → IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u es.g →
      EpochCompEntry q tL u es) ∧
    (∀ sIdx, v = .inr sIdx →
      inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL ∧
      (IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u es.g →
        EpochCleanAt q Δcka tL u es σ ∧ SafeOrPinBucket Δcka u sIdx es))
  by_cases hnext : u = es.g.epoch P + 1
  on_goal 1 =>
    simp only [hnext, ↓reduceIte] at hw
    rcases hc2 : c.1.2 with _ | Tn
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hc2, pure_bind] using hw)
      exact ⟨fun _ => ⟨rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩, fun _ _ _ _ h => nomatch h⟩
    simp only [hc2, StateT.run_bind] at hw
    rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨w_sr, hw_sr, hw_tail⟩
    have hlen_u : (es.h.sessions (es.g.epoch P + 1)).length < q := by
      have := hwf.hsess_pos (es.g.epoch P + 1) (Nat.succ_pos _)
      omega
    rcases hsr_spec (es.g.epoch P + 1) P es.g (es.g.st P).γ (es.g.st P).root Tn es.h rc σ w_sr hw_sr with
      ⟨⟨_, hc_sr, _, _, hse_sr, hres_sr⟩, hrc_sr, hσ_sr⟩
    rw [hrc_sr, hσ_sr] at hw_tail
    have hwf₁ : GlobalBucketWF q Δbucket qep tL par rem' { es with h := w_sr.1.1.2 } :=
      { hwf with
        hsess_zero := (hse_sr 0 (by omega)).symm ▸ hwf.hsess_zero
        hsess_pos := fun u' hu' => by grind [hwf.hsess_pos u' hu', hse_sr u']
        hcache_blk := fun u' Tc σc k idx hc => hwf.hcache_blk u' Tc σc k idx (hc_sr ▸ hc) }
    rcases hres_sr with hr_none | hr_snone | ⟨γ', σr', v, hr_ok, hr_cases⟩
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hr_none, pure_bind] using hw_tail)
      exact ⟨(fun h => nomatch h), fun _ _ _ _ h => nomatch h⟩
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hr_snone, pure_bind] using hw_tail)
      exact ⟨fun _ => ⟨rfl, hwf₁, fun t ht => (hep_inv t ht).congr_block (congrFun hc_sr t) (fun _ _ => rfl)⟩,
        fun _ _ _ _ h => nomatch h⟩
    simp only [hr_ok, ← hnext, pure_bind] at hw_tail
    set s₁ : EndVP Pt := { es.g.st P with
      id := P, tcur := u, γ := γ', root := σr', vR := Function.update (es.g.st P).vR u (some v) }
    set hs₁ := w_sr.1.1.2
    have hmid : VRecvMid s₁ hs₁ v :=
      ⟨hwf₁, hc_sr, rfl, by grind, rfl, by grind, fun _ hu => Function.update_of_ne hu _ _,
        (fun rs hveq htarg_u hnbad_u => by
          subst hveq
          rcases hep_inv u htarg_u with hbad | hcomp | hpre | ⟨s₀, hidl⟩
          · exact (hnbad_u hbad).elim
          · exact hcomp
          · rcases hr_cases with ⟨_, _, _, hc_hit, _⟩ | ⟨_, _, _, ⟨hpl_t, _⟩ | ⟨_, _, h_eq, _⟩⟩
            · grind [hpre.2.2.2.2.2.1]
            · grind [hpre.2.2.1]
            · cases h_eq
          · rcases hidl.2.2.2.2.2.2.2.2.2.2 (by omega) with ⟨Tc, σc_i, k_i, hc_Tc, _, htr_Tc⟩
            rcases hr_cases with ⟨_, _, _, hc_hit, ⟨_, _⟩ | ⟨_, _, h_eq⟩⟩ |
                ⟨hne_c, _, _, ⟨hpl_t, _⟩ | ⟨_, _, h_eq, _⟩⟩
            · grind
            · cases h_eq
            · rcases hcall with hsafe | ⟨r_hdr, hr_mem, hr_ct1⟩
              · have := (healedBy_iff_postLeakDFBucket_false htarg_u.2.1 hwf.htL_mem hnbad_u).mp
                  (hnext ▸ healedBy_of_safeInj_next hsafe)
                grind
              · have hr_ep : r_hdr.pos.epoch = u := (hwf.htrans_wf r_hdr hr_mem).1.trans (congrArg Prod.fst hr_ct1)
                have := htr_Tc r_hdr hr_mem hr_ep
                exact (hne_c σc_i k_i (some s₀) (by grind)).elim
            · cases h_eq),
        (fun sIdx hveq => by
          subst hveq
          rcases hr_cases with ⟨σc, k, _, hc_hit, ⟨_, _, h_eq⟩ | ⟨_, rfl, h_eq⟩⟩ |
              ⟨_, hle_q, hbk_q, ⟨_, _, h_eq⟩ | ⟨hpl_f, _, h_eq, hdiv_q⟩⟩
          · cases h_eq
          · cases Sum.inr.inj h_eq
            rcases hwf.hcache_blk (es.g.epoch P + 1) Tn σc k sIdx hc_hit with ⟨_, hbk_c, hqep_c, hdiv_c⟩
            refine ⟨hnext ▸ hbk_c, hnext ▸ hqep_c, hnext ▸ hdiv_c, fun htarg_u hnbad_u =>
              ⟨hCleanOf htarg_u hnbad_u (fun hcomp => by cases hcomp.2.2.2.2.2 Tn σc k (some sIdx) (hnext ▸ hc_hit)),
               ?_⟩⟩
            rcases hcall with hsafe | ⟨r_hdr, hr_mem, hr_ct1⟩
            · exact Or.inl (hnext ▸ healedBy_of_safeInj_next hsafe)
            · exact Or.inr (Or.inr ⟨by omega,
                ⟨r_hdr, hr_mem, (hwf.htrans_wf r_hdr hr_mem).1.trans (congrArg Prod.fst hr_ct1)⟩,
                Tn, σc, k, hnext ▸ hc_hit⟩)
          · cases h_eq
          · cases Sum.inr.inj h_eq
            refine ⟨hnext ▸ hbk_q, hnext ▸ hle_q, hnext ▸ hdiv_q q rfl hq hlen_u, fun htarg_u hnbad_u => ?_⟩
            have hheal_u := (healedBy_iff_postLeakDFBucket_false htarg_u.2.1 hwf.htL_mem hnbad_u).mpr hpl_f
            exact ⟨hCleanOf htarg_u hnbad_u (fun hcomp => by
                rcases hcomp.2.1 with ⟨_, htL_cur, _⟩
                simp only [healedBy, htL_cur, decide_eq_true_eq] at hheal_u
                omega),
              Or.inl hheal_u⟩)⟩
    simp only [Function.update_self, StateT.run_bind] at hw_tail
    have hw_m := hw_tail
  on_goal 2 =>
    have hmax : max (es.g.epoch P) u = es.g.epoch P := Nat.max_eq_left (by omega)
    simp only [hnext, ↓reduceIte, pure_bind] at hw
    rcases hvRu : (es.g.st P).vR u with _ | v
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hvRu] using hw)
      exact ⟨fun _ => ⟨rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩, fun _ _ _ _ h => nomatch h⟩
    simp only [hvRu, StateT.run_bind] at hw
    set s₁ : EndVP Pt := es.g.st P
    set hs₁ := es.h
    have hmid : VRecvMid s₁ hs₁ v :=
      ⟨hwf.mono_rem (Nat.le_succ rem'), rfl, hwf.hid P, (hwf.htcur P).trans hmax.symm, rfl,
        fun _ => rfl, fun _ _ => rfl,
        (fun rs hveq htarg_u hnbad_u => by
          subst hveq
          rcases hep_inv u htarg_u with hbad | hcomp | hpre | ⟨_, hidl⟩
          · exact (hnbad_u hbad).elim
          · exact hcomp
          · grind [hpre.2.2.2.1 P]
          · cases hidl.2.2.2.2.2.2.2.2.1 P (.inl rs) hvRu),
        (fun sIdx hveq => by
          subst hveq
          rcases hwf.hvR_blk P u sIdx hvRu with ⟨hbk_u, hqep_u, hdiv_u⟩
          exact ⟨hbk_u, hqep_u, hdiv_u, fun htarg_u hnbad_u =>
            ⟨hCleanOf htarg_u hnbad_u fun hcomp => hcomp.2.2.2.2.1 P sIdx hvRu, Or.inr (Or.inl ⟨P, hvRu⟩)⟩⟩)⟩
    have hw_m := hw
  all_goals
    obtain ⟨hwf₁, hc₁, hid₁, htcur₁, hvS₁, hcur₁, hvR₁_ne, hvR₁_inl, hvR₁_inr⟩ := hmid
    have hact₁ : BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := hs₁ }, none) σ :=
      ⟨rfl, hwf₁, fun t ht => (hep_inv t ht).congr_block (congrFun hc₁ t) (fun _ _ => rfl)⟩
    have hAccept : ∀ {v' : RS256 ⊕ ℕ} {hs' : BucketHState Pt} {σ' : ℕ → Option (IdealHSt Pt ℓ)} {pos : Pos},
        pos.epoch = u → hs'.cache = es.h.cache → hs'.sessions = hs₁.sessions →
        (∀ sIdx, v' = .inr sIdx →
          inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL) →
        (∀ t, IsTargetEpoch Δcka Δbucket qep tL par t → t ≠ u →
          ∀ j, j / q = t - healEpoch tL → σ' j = σ j) →
        (IsTargetEpoch Δcka Δbucket qep tL par u →
          EpochInv q Δcka tL u
            { es with g := es.g.accept P { s₁ with vR := Function.update s₁.vR u (some v') } pos, h := hs' } σ') →
        BucketActive q Δcka Δbucket qep tL par rem'
          ({ es with g := es.g.accept P { s₁ with vR := Function.update s₁.vR u (some v') } pos, h := hs' },
            none) σ' := fun hpos_ep hc' hse' hvR_u' hσ_ne hu_inv =>
      ⟨rfl, (hwf₁.of_h_eq (hc'.trans hc₁.symm) hse').of_accept hpos_ep hnot_sends hid₁ htcur₁ hvS₁
          (fun u' hu' => (Function.update_of_ne hu' _ _).trans (hvR₁_ne u' hu'))
          (fun idx h => hvR_u' idx (Option.some.inj (by simpa only [Function.update_self] using h))),
        fun t ht => by
          by_cases htu : t = u
          · exact htu ▸ hu_inv (htu ▸ ht)
          · exact EpochInv.accept_ne htu hpos_ep hle_ep1 hnot_sends hvS₁
              ((Function.update_of_ne htu _ _).trans (hvR₁_ne t htu))
              hcur₁ (congrFun hc' t) (hσ_ne t ht htu) (hep_inv t ht)⟩
    rcases runPubIdeal_bind_support_false _ _ rc σ hw_m with ⟨w_r, hw_r, hw_f⟩
    rw [hfr_eq] at hw_r
    rcases v with rs | sIdx
    · dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_r
      cases hdec : (bFS).receive rs c.1 c.2 with
      | none =>
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hdec, Option.map_none] using hw_r)
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw_f
        exact ⟨fun _ => hact₁, fun _ _ _ _ h => nomatch h⟩
      | some out =>
        rcases out with ⟨rs', i', m'⟩
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hdec, Option.map_some] using hw_r)
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [s₁] using hw_f)
        refine ⟨(fun h => nomatch h), fun st' t' i₀ m₀ hv => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, ?_, fun _ _ => hact₁, fun pos hpos_ep _ =>
          hAccept hpos_ep hc₁ rfl (fun _ h => nomatch h) (fun _ _ _ _ _ => rfl) fun ht => ?_⟩
        · intro _ _ htarg hnbad
          have hcomp := hvR₁_inl rs rfl htarg hnbad
          rcases hcomp.2.1 with ⟨cur, htL_cur, _⟩
          have hnot_heal : healedBy es.g.tL (2 + Δcka) u = false := by
            simp only [healedBy, htL_cur, decide_eq_false_iff_not]
            omega
          by_cases hany : (es.g.trans.any (fun r => r.pos == ⟨P.other, u, i'⟩)) = true
          · rcases List.any_eq_true.mp hany with ⟨r, hr_mem, hr_eq⟩
            rw [beq_iff_eq] at hr_eq
            simp [GameState.trivial, hr_eq ▸ hcomp.2.2.1 r hr_mem (congrArg Pos.epoch hr_eq)]
          · simp [GameState.trivial, Bool.eq_false_iff.mpr hany, hnot_heal]
        · by_cases hbad : EpochBad tL u es.g
          · exact Or.inl hbad
          · have hcomp := hvR₁_inl rs rfl ht hbad
            have hP_ne_s : P ≠ Party.senderOf u := hP_recv.1 ▸ receiverOf_ne_senderOf u
            refine Or.inr (Or.inl ⟨by
                simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_s.symm] using hcomp.1,
              hcomp.2.1, fun r hr hr_ep => by
                simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr ⊢
                exact ⟨hcomp.2.2.1 r hr.1 hr_ep, hr.2⟩,
              fun Q idx hblk =>
                (upd_proj_eq es.g.st P { s₁ with vR := Function.update s₁.vR u (some (.inl rs')) }
                  (·.vS) hvS₁ Q).symm ▸ hcomp.2.2.2.1 Q idx hblk,
              fun Q idx => by
                by_cases hQ : Q = P
                · simp [hQ, GameState.accept, GameState.delete]
                · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using
                    hcomp.2.2.2.2.1 Q idx,
              fun Tc σc k optIdx hc => hcomp.2.2.2.2.2 Tc σc k optIdx (hc₁ ▸ hc)⟩)
    · rcases hvR₁_inr sIdx rfl with ⟨hbuck_u, hqep_u, hdiv_u, hclean_u⟩
      have hblk_ne : ∀ t, IsTargetEpoch Δcka Δbucket qep tL par t → t ≠ u →
          ∀ (σ' : ℕ → Option (IdealHSt Pt ℓ)), (∀ j, j ≠ sIdx → σ' j = σ j) →
          ∀ j, j / q = t - healEpoch tL → σ' j = σ j := fun t ht htu σ' hσ_ne j hj_div =>
        hσ_ne j fun hjeq => htu (block_eq_imp_epoch_eq hΔb ht.1 hbuck_u (hjeq ▸ hj_div) hdiv_u)
      have hAt_u : ∀ {g' : EndCtx Pt ℓ} {hs' : BucketHState Pt} {σ' : ℕ → Option (IdealHSt Pt ℓ)},
          g'.leaks = es.g.leaks →
          (IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u es.g →
            EpochCleanAt q Δcka tL u { es with g := g', h := hs' } σ') →
          IsTargetEpoch Δcka Δbucket qep tL par u → EpochInv q Δcka tL u { es with g := g', h := hs' } σ' :=
        fun hlk hcl ht => by
          by_cases hbad : EpochBad tL u es.g
          · exact Or.inl (EpochBad.of_sub_leaks hbad (by simp [hlk]))
          · exact (hcl ht hbad).elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))
      let Inv (σ' : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
        IsTargetEpoch Δcka Δbucket qep tL par u ∧ ¬ EpochBad tL u es.g ∧ EpochCleanAt q Δcka tL u es σ'
      dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_r
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw_r
      rcases ideal_fsRecv_book_step C ℓ encT idOf (HS := BucketHState Pt) (·.book)
          (fun s b => { s with book := b }) (fun _ _ _ => rfl) liftFSMultiDFBucket
          (fun idx q₀ h => liftFSMultiDFBucket_run_query_eq idx q₀ h)
          es.g c rec hs₁ rc σ Inv
          (fun ⟨_, _, hcl⟩ st₀ hsm => by
            rcases hcl with hpre | ⟨s₀, hidl⟩
            · simp [(hpre.2.2.2.2.2.2 sIdx st₀ hdiv_u hsm).2.2.1]
            · by_cases heq : sIdx = s₀
              · subst heq
                exact fun r hr => ((hidl.2.2.2.2.2.2.2.1 st₀ hsm).2.1 r hr).1
              · simp [(hidl.2.2.2.2.2.1 sIdx st₀ hdiv_u heq hsm).2.2.1])
          (fun ⟨ht, hnb, hcl⟩ hnh st_c0 st_c1 _ hstc0 huc_spec => by
            refine ⟨ht, hnb, ?_⟩
            have hsp := (hclean_u ht hnb).2
            rcases hcl with hpre | ⟨s₀, hidl⟩
            · rcases hsp with hheal | ⟨Q, hvR⟩ | ⟨_, _, _, _, _, hcache⟩
              · exact Bool.noConfusion (hheal.symm.trans hnh)
              · exact absurd hvR (by simp [hpre.2.2.2.1 Q])
              · exact absurd hcache (by simp [hpre.2.2.2.2.2.1])
            · have hsx : sIdx = s₀ := by
                rcases hsp with hheal | ⟨Q, hvRp⟩ | ⟨hpos, _, _, _, _, hcache⟩
                · exact Bool.noConfusion (hheal.symm.trans hnh)
                · exact Sum.inr.inj (hidl.2.2.2.2.2.2.2.2.1 Q (.inr sIdx) hvRp)
                · rcases hidl.2.2.2.2.2.2.2.2.2.2 hpos with ⟨_, _, _, hcache', _⟩
                  grind
              subst hsx
              exact Or.inr ⟨sIdx, (epochIdealAt_of_corruptSender C hidl rfl rfl rfl rfl (fun _ h => h)
                hnh rfl hstc0 huc_spec).2⟩)
          (fun σc st₀ st' ⟨ht, hnb, hcl⟩ hst₀ hend hsc hls hit =>
            ⟨ht, hnb, epochCleanAt_of_meta_eq hcl hdiv_u hst₀ hsc hls hend hit rfl⟩)
          _ _ _ _ _ w_r hw_r
          (by simp only [Bool.not_false, ↓reduceIte])
          (fun _ => rfl)
          (fun h => by
            simp only [Bool.not_true, Bool.false_eq_true, h, ↓reduceIte]
            rfl)
          (fun h => by
            simp only [Bool.not_true, Bool.false_eq_true, h, ↓reduceIte]
            rfl)
          (by
            rintro _ (rfl | rfl)
            all_goals
              refine ⟨rfl, rfl, fun _ mo' => ?_⟩
              rcases mo' with _ | _
              on_goal 1 => rcases rec with _ | _
              all_goals simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]) with
        ⟨hhs_r, hσ_ne_r, hr_res⟩
      have hc_r : w_r.1.1.2.cache = hs₁.cache := hhs_r.elim (fun h => h ▸ rfl) fun ⟨_, h⟩ => h ▸ rfl
      have hse_r : w_r.1.1.2.sessions = hs₁.sessions := hhs_r.elim (fun h => h ▸ rfl) fun ⟨_, h⟩ => h ▸ rfl
      have hc_fin : w_r.1.1.2.cache = es.h.cache := hc_r.trans hc₁
      have hAllEp : (IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u es.g →
            EpochCleanAt q Δcka tL u { es with h := w_r.1.1.2 } w_r.2) →
          BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := w_r.1.1.2 }, none) w_r.2 := fun hcl =>
        ⟨rfl, hwf₁.of_h_eq hc_r hse_r, fun t ht => by
          by_cases htu : t = u
          · exact htu ▸ hAt_u rfl hcl (htu ▸ ht)
          · exact (hep_inv t ht).congr_block (congrFun hc_fin t) (hblk_ne t ht htu w_r.2 hσ_ne_r)⟩
      rcases hr_res with hr_none | ⟨hr_rej, hr_cl⟩ | ⟨i', m', hr_acc, hr_post⟩
      · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hr_none] using hw_f)
        exact ⟨(fun h => nomatch h), fun _ _ _ _ h => nomatch h⟩
      · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hr_rej] using hw_f)
        exact ⟨fun _ => hAllEp fun ht hnb =>
            (hr_cl ⟨ht, hnb, (hclean_u ht hnb).1⟩).2.2.congr_h (congrFun hc_fin u),
          fun _ _ _ _ h => nomatch h⟩
      · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hr_acc, s₁] using hw_f)
        have hAccPost (ht : IsTargetEpoch Δcka Δbucket qep tL par u) (hnb : ¬ EpochBad tL u es.g) :=
          match hr_post ⟨ht, hnb, (hclean_u ht hnb).1⟩ with
          | ⟨_, _, _, ⟨_, _, hcl_c⟩, hσ_upd, hst₀, hend, hsc, hls, hsub, hcor⟩ =>
            hσ_upd.symm ▸ fsRecv_bucket_accept_post (rec := rec) hdiv_u hcl_c (congrFun hc_fin u)
              hst₀ hend hsc hls hsub hcor
        refine ⟨(fun h => nomatch h), fun st' t' i₀ m₀ hv => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl,
          fun hrec hntr ht hnb => hP_recv.2 ▸ ((hAccPost ht hnb).1 hrec (hP_recv.2 ▸ hntr)).1,
          fun hrec hntr => hAllEp fun ht hnb => ((hAccPost ht hnb).1 hrec (hP_recv.2 ▸ hntr)).2,
          fun pos hpos_ep hcase_u => hAccept hpos_ep hc_fin hse_r
            (fun idx h => Sum.inr.inj h ▸ ⟨hbuck_u, hqep_u, hdiv_u⟩)
            (fun t ht htu => hblk_ne t ht htu w_r.2 hσ_ne_r)
            (hAt_u rfl fun ht hnb => by
              rw [hP_recv.1] at hid₁ hvS₁ ⊢
              exact (hAccPost ht hnb).2 _ pos hpos_ep hid₁ hvS₁ (Function.update_self u _ _)
                (by simpa only [hP_recv.2] using hcase_u))⟩

private theorem corrEPaperBucket_bucket_step
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket)
    (hk : BucketHooks Pt ℓ)
    (hrv_spec : ∀ ctx P vp hs rc σ w,
      w ∈ support (bRun N false ((hk.reveal ctx P vp).run hs) rc σ) →
      w.1.1.1 = none ∨
      w ∈ support (bRun N false
        (((bHk (q + 1) Δcka Δbucket qep tL par false).reveal ctx P vp).run hs) rc σ))
    (rem' : ℕ) (P : Party) (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (w : ((Option (Fig8St Pt) × BucketEState Pt ℓ) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (bRun N false ((corrEPaperBucket hk P).run es) rc σ)) :
    w.1.1.2.abort = true ∨
    (w.1.1.2.g.win = false ∧ BucketActive q Δcka Δbucket qep tL par rem' (w.1.1.2, none) w.2) := by
  let _ := hq
  rcases hact with ⟨_, hwf, hep_inv⟩
  dsimp only at hwf hep_inv
  simp only [corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind] at hw
  split_ifs at hw with hguard
  · obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw
    exact Or.inr ⟨hwf.hwin, rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩
  rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_h, hw_h, hw_fin⟩
  have hAbort : w_h.1.1.1 = none → w.1.1.2.abort = true := fun hnone => by
    obtain rfl := mem_bRun_state_pure C ℓ encT idOf
      (by simpa only [hnone, abortE, StateT.run_bind, StateT.run_modify, pure_bind] using hw_fin)
    rfl
  rcases hrv_spec es.g P (es.g.st P) es.h rc σ w_h hw_h with hnone_rv | hw_h_std
  · exact Or.inl (hAbort hnone_rv)
  dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_h_std
  let l_corr := max (es.g.epoch .A) (es.g.epoch .B)
  have hwf_after : ∀ hs' : BucketHState Pt, hs'.cache = es.h.cache → hs'.sessions = es.h.sessions →
      GlobalBucketWF q Δbucket qep tL par rem' { es with g := es.g.afterCorr P, h := hs' } := fun hs' hc hse =>
    { hwf with
      htL_mem := fun cur hcur => tL_mem_of_leak l_corr cur hcur
      hsess_zero := hse ▸ hwf.hsess_zero
      hsess_pos := fun u hu => by grind [hwf.hsess_pos u hu]
      hcache_blk := fun u Tc σc k idx h1 => hwf.hcache_blk u Tc σc k idx (hc ▸ h1) }
  have hpres_untouched : ∀ (hs' : BucketHState Pt) (σ' : ℕ → Option (IdealHSt Pt ℓ)) (t : ℕ),
      IsTargetEpoch Δcka Δbucket qep tL par t → hs'.cache = es.h.cache →
      (∀ sIdx, sIdx / q = t - healEpoch tL → σ' sIdx = σ sIdx) →
      EpochInv q Δcka tL t { es with g := es.g.afterCorr P, h := hs' } σ' := by
    intro hs' σ' t ht hc_eq hσ_blk
    rcases hep_inv t ht with hbad | hcomp | hpre | ⟨s₀, hidl⟩
    · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by simp [GameState.afterCorr, GameState.leak, hlk])
    · rcases hcomp.2.1 with ⟨cur0, hcur0, hle0⟩
      exact Or.inr (Or.inl ⟨hcomp.1,
        ⟨max cur0 l_corr, by simp [GameState.afterCorr, GameState.leak, maxOpt, hcur0, l_corr],
          le_trans hle0 (Nat.le_max_left _ _)⟩,
        fun r0 hr0 hep0 => by simp [GameState.afterCorr, GameState.leak, hcomp.2.2.1 r0 hr0 hep0],
        hcomp.2.2.2.1, hcomp.2.2.2.2.1, by simpa only [hc_eq] using hcomp.2.2.2.2.2⟩)
    · have hlk'_lt_t : maxOpt es.g.tL l_corr < t := by
        have := hpre.1 .A
        have := hpre.1 .B
        cases htL_es : es.g.tL with
        | none => grind [maxOpt]
        | some cur => grind [hpre.2.1 cur htL_es, maxOpt]
      cases hlt_c : ltOpt tL (maxOpt es.g.tL l_corr) with
      | true =>
        exact Or.inl ⟨maxOpt es.g.tL l_corr, by simp [GameState.afterCorr, GameState.leak, l_corr], hlt_c, hlk'_lt_t⟩
      | false =>
        exact Or.inr (Or.inr (Or.inl ⟨hpre.1,
          fun cur' hcur' => by
            simp only [GameState.afterCorr, GameState.leak, Option.some.injEq] at hcur'
            exact hcur' ▸ hlk'_lt_t,
          by simpa [postLeakDFBucket, GameState.afterCorr, GameState.leak, l_corr] using hlt_c,
          hpre.2.2.2.1, hpre.2.2.2.2.1, by simpa only [hc_eq] using hpre.2.2.2.2.2.1,
          fun sIdx st hblk hst => hpre.2.2.2.2.2.2 sIdx st hblk ((hσ_blk sIdx hblk) ▸ hst)⟩))
    · rcases hidl.congr_block (congrFun hc_eq t) hσ_blk with
        ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
      exact Or.inr (Or.inr (Or.inr ⟨s₀, hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr,
        fun st hst => (hsome st hst).of_leak_comp rfl
          (fun _ hc => by simp [GameState.afterCorr, GameState.leak, hc])
          (fun hh => healedBy_of_leak _ l_corr (2 + Δcka) t hh),
        hvR, hvR_ge, hpin⟩))
  rcases hvSP : (es.g.st P).vS with _ | (_ | sIdx)
  on_goal 3 =>
    rcases hwf.hvS_blk P sIdx hvSP with ⟨u_P, huP_le, _, _, hbuck_uP, _, hdiv_uP⟩
    simp only [hvSP, StateT.run_bind] at hw_h_std
    erw [liftFSMultiDFBucket_run_query_eq] at hw_h_std
    rcases runPubIdeal_query_bind_cs C ℓ encT idOf N sIdx es.h _ rc σ hw_h_std with ⟨u, hu, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu with ⟨st₀, st_new, hu2, hst₀, hu_cs⟩
    rcases u with ⟨_ | _, st_cs⟩
    · dsimp only at hu2
      obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [pure_bind] using hwu)
      exact Or.inl (hAbort rfl)
    dsimp only at hu2
    subst hu2
    simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hwu
    have hw_tail := hwu
  on_goal 1 =>
    simp only [hvSP, pure_bind] at hw_h_std
    have hw_tail := hw_h_std
  on_goal 2 =>
    simp only [hvSP, pure_bind] at hw_h_std
    have hw_tail := hw_h_std
  all_goals
    split at hw_tail
    · obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw_tail
      exact Or.inl (hAbort rfl)
    obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw_tail
    obtain rfl := mem_bRun_state_pure C ℓ encT idOf
      (by simpa only [StateT.run_bind, StateT.run_modify, pure_bind] using hw_fin)
    refine Or.inr ⟨hwf.hwin, rfl, hwf_after _ rfl rfl, fun t ht => ?_⟩
  on_goal 3 =>
    by_cases heq_ut : u_P = t
    · subst heq_ut
      rcases hep_inv u_P ht with hbad | hcomp | hpre | ⟨s₀, hidl⟩
      · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by simp [GameState.afterCorr, GameState.leak, hlk])
      · exact (hcomp.2.2.2.1 P sIdx hdiv_uP hvSP).elim
      · exact (hpre.2.2.2.2.1 P sIdx hdiv_uP hvSP).elim
      · rcases hidl.2.2.2.2.1 P sIdx hdiv_uP hvSP with ⟨_, rfl, _⟩
        have hnot_heal_after : healedBy (es.g.afterCorr P).tL (2 + Δcka) u_P = false := by
          simp only [GameState.afterCorr, GameState.leak, maxOpt, healedBy, decide_eq_false_iff_not]
          cases P
          all_goals
            cases es.g.tL
            all_goals
              dsimp only
              omega
        exact Or.inr (Or.inr (Or.inr ⟨sIdx, (epochIdealAt_of_corruptSender C (g' := es.g.afterCorr P)
          hidl rfl rfl rfl rfl (fun _ hc => by simp [GameState.afterCorr, GameState.leak, hc])
          hnot_heal_after rfl hst₀ hu_cs).2⟩))
    · exact hpres_untouched _ _ t ht rfl fun j hj_blk =>
        Function.update_of_ne
          (fun h : j = sIdx => heq_ut (block_eq_imp_epoch_eq hΔb hbuck_uP ht.1 hdiv_uP (h ▸ hj_blk))) _ _
  all_goals exact hpres_untouched es.h σ t ht rfl (fun _ _ => rfl)

private theorem record_bucket_active_of_epMgmt
    {ℓ q Δcka Δbucket qep rem' : ℕ} {tL : Option ℕ} {par bad : Bool} {P : Party}
    {es : BucketEState Pt ℓ} {s₁ : EndCtx Pt ℓ} {st' : EndVP Pt} {pm : MsgPub ℓ} {c : Fig8C Pt}
    {hs' : BucketHState Pt} {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (hΔb : 2 ≤ Δbucket) (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (hep : es.g.epMgmt (2 + Δcka) qep P bad = some s₁)
    (hc_ep : c.1.1 = s₁.epoch P) (hid' : st'.id = P) (htcur' : st'.tcur = s₁.epoch P)
    (hvR' : st'.vR = (es.g.st P).vR)
    (hvS' : ∀ sIdx, st'.vS = some (.inr sIdx) →
      inStage2BucketGen Δbucket tL par (s₁.epoch P) = true ∧ s₁.epoch P ≤ qep + 1 ∧
      sIdx / q = s₁.epoch P - healEpoch tL)
    (hse0 : hs'.sessions 0 = es.h.sessions 0)
    (hse_pos : ∀ u', 1 ≤ u' → (hs'.sessions u').length ≤ (es.h.sessions u').length + 1)
    (hcache' : ∀ u' Tc σc k sIdx, hs'.cache u' = some (Tc, σc, k, some sIdx) →
      1 ≤ u' ∧ inStage2BucketGen Δbucket tL par u' = true ∧ u' ≤ qep + 1 ∧ sIdx / q = u' - healEpoch tL)
    (hc_ne : ∀ t, t ≠ s₁.epoch P → hs'.cache t = es.h.cache t)
    (hσ_ne : ∀ t, IsTargetEpoch Δcka Δbucket qep tL par t → t ≠ s₁.epoch P →
      ∀ sIdx, sIdx / q = t - healEpoch tL → σ' sIdx = σ sIdx)
    (hu_inv : IsTargetEpoch Δcka Δbucket qep tL par (s₁.epoch P) →
      EpochInv q Δcka tL (s₁.epoch P)
        { es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, pm, c⟩ false, h := hs' } σ') :
    s₁.win = false ∧ BucketActive q Δcka Δbucket qep tL par rem'
      ({ es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, pm, c⟩ false, h := hs' },
        none) σ' := by
  rcases hact with ⟨_, hwf, hep_inv⟩
  dsimp only at hwf hep_inv
  obtain ⟨hs₁_win, hs₁_st, hs₁_tr, hs₁_cp, hs₁_epQ, hs₁_ep_mono, hs₁_ep_le, hs₁_idxQ, hs₁_idxP,
    hs₁_tL_mem, hs₁_leak_cases, hs₁_heal, hbranch⟩ := epMgmt_step_props hep hwf.htL_mem
  have hs₁_win_f : s₁.win = false := hs₁_win.trans hwf.hwin
  set u := s₁.epoch P
  have hP_sender : P = Party.senderOf u := by
    cases P
    all_goals grind [Party.senderOf, Party.sendsIn]
  let g' := s₁.record (2 + Δcka) P st' ⟨⟨P, u, s₁.idx P + 1⟩, pm, c⟩ false
  have hvR_g : ∀ Q, (g'.st Q).vR = (es.g.st Q).vR := fun Q =>
    (upd_proj_eq s₁.st P st' (·.vR) (hs₁_st ▸ hvR') Q).trans (by rw [hs₁_st])
  refine ⟨hs₁_win_f, rfl,
    { hwf with
      hwin := hs₁_win_f
      hid := fun Q => (upd_proj_eq s₁.st P st' (·.id) (by simp [hid', hs₁_st, hwf.hid P]) Q).trans
        (hs₁_st ▸ hwf.hid Q)
      htcur := fun Q => by
        by_cases hQ : Q = P
        · simp [hQ, GameState.record, htcur', u]
        · simp [GameState.record, Function.update_of_ne hQ, hs₁_st, hs₁_epQ Q hQ, hwf.htcur Q]
      htL_mem := hs₁_tL_mem
      hsess_zero := hse0 ▸ hwf.hsess_zero
      hsess_pos := fun u' hu' => by linarith [hwf.hsess_pos u' hu', hse_pos u' hu']
      hcache_blk := hcache'
      hvR_blk := fun Q u' sIdx hvR => hwf.hvR_blk Q u' sIdx (hvR_g Q ▸ hvR)
      hvS_blk := fun Q sIdx hvS => by
        by_cases hQ : Q = P
        · subst hQ
          obtain ⟨hb, hq, hd⟩ := hvS' sIdx (by simpa [GameState.record] using hvS)
          exact ⟨u, by simp [GameState.record, u], fun _ => by simp [GameState.record, u], hP_sender, hb, hq, hd⟩
        · rcases hwf.hvS_blk Q sIdx (by simpa [GameState.record, Function.update_of_ne hQ, hs₁_st] using hvS) with
            ⟨u0, hle0, hs0, hP0, hb0, hq0, hd0⟩
          exact ⟨u0, by simp [GameState.record, hs₁_epQ Q hQ, hle0],
            fun hsIn => by
              simpa [GameState.record, hs₁_epQ Q hQ] using
                hs0 (by simpa [GameState.record, hs₁_epQ Q hQ] using hsIn),
            hP0, hb0, hq0, hd0⟩
      htrans_wf := fun r0 hr0 => by
        rcases (by simpa [GameState.record] using hr0) with rfl | hr_old
        · exact ⟨hc_ep.symm, hP_sender, le_rfl, fun _ => by simp [GameState.record]⟩
        · rcases hwf.htrans_wf r0 (hs₁_tr ▸ hr_old) with ⟨h1, h2, h3, h4⟩
          refine ⟨h1, h2, le_trans h3 (hs₁_ep_mono _), fun hEq => ?_⟩
          by_cases hS : r0.pos.sender = P
          · simp only [hS, GameState.record, Function.update_self] at hEq ⊢
            rcases hbranch with ⟨_, hu_eq, _, _⟩ | ⟨_, _, hu_eq⟩
            · rw [hS] at h3
              omega
            · exact Nat.le_succ_of_le (hs₁_idxP hu_eq ▸ hS ▸ h4 (hS ▸ hEq.trans hu_eq))
          · simpa [GameState.record, Function.update_of_ne hS, hs₁_idxQ _ hS] using
              h4 (by simpa [GameState.record, Function.update_of_ne hS, hs₁_epQ _ hS] using hEq) },
    fun t ht => ?_⟩
  by_cases heq_ut : u = t
  · exact heq_ut ▸ hu_inv (heq_ut ▸ ht)
  have hne_ep : s₁.epoch P ≠ t := heq_ut
  have hc_t := hc_ne t (Ne.symm heq_ut)
  have hσ_t := hσ_ne t ht (Ne.symm heq_ut)
  have hvS'_blk : ∀ sIdx, sIdx / q = t - healEpoch tL → st'.vS ≠ some (.inr sIdx) := fun sIdx hblk hvS =>
    let ⟨hbu, _, hdu⟩ := hvS' sIdx hvS
    heq_ut (block_eq_imp_epoch_eq hΔb hbu ht.1 hdu hblk)
  have hvS_ne_of : (∀ Q sIdx, sIdx / q = t - healEpoch tL → (es.g.st Q).vS ≠ some (.inr sIdx)) →
      ∀ Q sIdx, sIdx / q = t - healEpoch tL → (g'.st Q).vS ≠ some (.inr sIdx) := fun h0 Q sIdx hblk => by
    by_cases hQ : Q = P
    · simpa [hQ, g', GameState.record] using hvS'_blk sIdx hblk
    · simpa [g', GameState.record, Function.update_of_ne hQ, hs₁_st] using h0 Q sIdx hblk
  rcases hep_inv t ht with hbad | hcomp | hpre | ⟨s₀, hidl⟩
  · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by
      rcases hs₁_leak_cases with ⟨hL, _⟩ | ⟨hL, _⟩
      all_goals simp [GameState.record, hL, hlk])
  · refine Or.inr (Or.inl ⟨le_trans hcomp.1 (hs₁_ep_mono _), ?_, ?_,
      hvS_ne_of hcomp.2.2.2.1, fun Q sIdx => hvR_g Q ▸ hcomp.2.2.2.2.1 Q sIdx,
      by simpa only [hc_t] using hcomp.2.2.2.2.2⟩)
    · rcases hcomp.2.1 with ⟨cur0, hcur0, hle0⟩
      rcases hs₁_leak_cases with ⟨_, htL_eq⟩ | ⟨_, htL_eq⟩
      · exact ⟨cur0, by simp [GameState.record, htL_eq, hcur0], hle0⟩
      · exact ⟨max cur0 u, by simp [GameState.record, htL_eq, maxOpt, hcur0], le_trans hle0 (Nat.le_max_left _ _)⟩
    · intro r0 hr0 hep0
      rcases (by simpa [GameState.record] using hr0) with rfl | hr_old
      · exact (hne_ep hep0).elim
      · have hc_old := hcomp.2.2.1 r0 (hs₁_tr ▸ hr_old) hep0
        simp only [GameState.record, hs₁_cp]
        split_ifs
        all_goals simp [hc_old]
  · have hep'_lt : ∀ Q, g'.epoch Q < t := fun Q => by
      by_cases hQ : Q = P
      · have := hpre.1 P
        simp only [hQ, g', GameState.record]
        omega
      · simpa [g', GameState.record, hs₁_epQ Q hQ] using hpre.1 Q
    have hvR'_none : ∀ Q, (g'.st Q).vR t = none := fun Q => (hvR_g Q).symm ▸ hpre.2.2.2.1 Q
    have hσ'_clean : ∀ sIdx st, sIdx / q = t - healEpoch tL → σ' sIdx = some st → IdleSessInv st :=
      fun sIdx st hblk hst => hpre.2.2.2.2.2.2 sIdx st hblk ((hσ_t sIdx hblk) ▸ hst)
    rcases hs₁_leak_cases with ⟨_, htL_eq⟩ | ⟨hL_eq, htL_eq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hep'_lt, by simpa only [GameState.record, htL_eq] using hpre.2.1,
        by simpa only [postLeakDFBucket, GameState.record, htL_eq] using hpre.2.2.1,
        hvR'_none, hvS_ne_of hpre.2.2.2.2.1, hc_t.trans hpre.2.2.2.2.2.1, hσ'_clean⟩))
    · have hu_lt : u < t := by simpa [g', GameState.record, u] using hep'_lt P
      have hmax_lt : maxOpt es.g.tL u < t := by
        cases htL_es : es.g.tL with
        | none => simpa [maxOpt] using hu_lt
        | some cur => grind [hpre.2.1 cur htL_es, maxOpt]
      cases hlt_u : ltOpt tL u with
      | true =>
        refine Or.inl ⟨maxOpt es.g.tL u, by simp [GameState.record, hL_eq], ?_, hmax_lt⟩
        cases tL
        all_goals
          cases es.g.tL
          all_goals grind [ltOpt, maxOpt]
      | false =>
        refine Or.inr (Or.inr (Or.inl ⟨hep'_lt, fun cur' hcur' => by
            simp only [GameState.record, htL_eq, Option.some.injEq] at hcur'
            exact hcur' ▸ hmax_lt,
          ?_, hvR'_none, hvS_ne_of hpre.2.2.2.2.1, hc_t.trans hpre.2.2.2.2.2.1, hσ'_clean⟩))
        have hpl0 := hpre.2.2.1
        cases tL
        all_goals
          cases es.g.tL
          all_goals grind [postLeakDFBucket, GameState.record, maxOpt, ltOpt]
  · rcases hidl with ⟨hdiv, hep0, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
    have hs₀_eq : σ' s₀ = σ s₀ := hσ_t s₀ hdiv
    have hmem_old : ∀ r0 ∈ g'.trans, r0.pos.epoch = t → r0 ∈ es.g.trans := fun r0 hr0 hrep => by
      rcases (by simpa [g', GameState.record] using hr0) with rfl | hr_old
      · exact (hne_ep hrep).elim
      · exact hs₁_tr ▸ hr_old
    have hsnd_eq : g'.epoch (Party.senderOf t) = t →
        es.g.epoch (Party.senderOf t) = t ∧ g'.st (Party.senderOf t) = es.g.st (Party.senderOf t) :=
      fun hep_rec =>
        have hS : Party.senderOf t ≠ P := fun h => hne_ep (h ▸ hep_rec)
        ⟨(hs₁_epQ _ hS).symm.trans hep_rec, by simp [g', GameState.record, Function.update_of_ne hS, hs₁_st]⟩
    refine Or.inr (Or.inr (Or.inr ⟨s₀, hdiv, le_trans hep0 (hs₁_ep_mono _),
      fun r0 hr0 hrep => hct_idx r0 (hmem_old r0 hr0 hrep) hrep,
      fun hep_rec => (congrArg (·.vS) (hsnd_eq hep_rec).2).trans (hvS_eq (hsnd_eq hep_rec).1),
      fun Q sIdx hblk hvS => by
        have hQ : Q ≠ P := fun h => hvS'_blk sIdx hblk (by simpa [h, GameState.record] using hvS)
        rcases hvS_all Q sIdx hblk (by simpa [GameState.record, Function.update_of_ne hQ, hs₁_st] using hvS) with
          ⟨rfl, rfl, hsends⟩
        exact ⟨rfl, rfl, fun hsIn => by
          simpa [GameState.record, Function.update_of_ne hQ, hs₁_epQ _ hQ, hs₁_idxQ _ hQ, hs₀_eq] using
            hsends (by simpa [GameState.record, hs₁_epQ _ hQ] using hsIn)⟩,
      fun sIdx st hblk hne hst => hunused sIdx st hblk hne ((hσ_t sIdx hblk) ▸ hst),
      fun hnone r0 hr0 hrep => hnone_tr (hs₀_eq ▸ hnone) r0 (hmem_old r0 hr0 hrep) hrep,
      fun st hst => (hsome st (hs₀_eq ▸ hst)).of_record_ne hne_ep hs₁_tr hs₁_cp (hs₁_heal t),
      fun Q v0 hv0 => hvR Q v0 (hvR_g Q ▸ hv0),
      fun hle_rec => by
        rw [hvR_g]
        by_cases hR : Party.receiverOf t = P
        · simp only [hR, GameState.record] at hle_rec ⊢
          exact hR ▸ hvR_ge (by
            rw [hR]
            omega)
        · exact hvR_ge (by simpa [GameState.record, hs₁_epQ _ hR] using hle_rec),
      fun ht_pos => by
        rcases hpin ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
        exact ⟨Tc, σc, k, hc_t ▸ hc_Tc,
          fun hep_rec => (congrArg (·.curCkaMsg) (hsnd_eq hep_rec).2).trans (hcur_Tc (hsnd_eq hep_rec).1),
          fun r0 hr0 hrep => htr_Tc r0 (hmem_old r0 hr0 hrep) hrep⟩⟩))

private theorem transmitEBucket_bucket_step
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket)
    (hk : BucketHooks Pt ℓ)
    (hss_eq : hk.startSend = (bHk (q + 1) Δcka Δbucket qep tL par false).startSend)
    (hfs_eq : hk.fsSend = (bHk (q + 1) Δcka Δbucket qep tL par false).fsSend)
    (rem' : ℕ) (P : Party) (pm : MsgPub ℓ) (r : Option (BitVec 256))
    (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (w : ((Option (Fig8C Pt) × BucketEState Pt ℓ) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (bRun N false ((transmitEBucket hk (2 + Δcka) qep ⟨P, pm, r⟩).run es) rc σ)) :
    w.1.1.2.abort = true ∨
    (w.1.1.2.g.win = false ∧ BucketActive q Δcka Δbucket qep tL par rem' (w.1.1.2, none) w.2) := by
  rcases hact with ⟨_, hwf, hep_inv⟩
  dsimp only at hwf hep_inv
  simp only [transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind,
    hwf.habort, hwf.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
  cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
  | none =>
    obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hep] using hw)
    exact Or.inr ⟨hwf.hwin, rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩
  | some s₁ =>
    simp only [hep] at hw
    set u := s₁.epoch P
    obtain ⟨_, hs₁_st, hs₁_tr, _, hs₁_epQ, _, _, _, _, _, hs₁_leak_cases, _, hbranch⟩ :=
      epMgmt_step_props hep hwf.htL_mem
    have hP_sender : P = Party.senderOf u := by
      cases P
      all_goals grind [Party.senderOf, Party.sendsIn]
    have hCompRec : ∀ {st' : EndVP Pt} {c : Fig8C Pt} {hs' : BucketHState Pt} {cur_u : ℕ},
        s₁.tL = some cur_u → u ≤ cur_u → (∀ r0 ∈ s₁.trans, r0.pos.epoch = u → r0.pos ∈ s₁.comp) →
        (∀ idx, st'.vS ≠ some (.inr idx)) →
        (∀ Q idx, Q ≠ P → idx / q = u - healEpoch tL → (es.g.st Q).vS ≠ some (.inr idx)) →
        st'.vR = (es.g.st P).vR → (∀ Q idx, (es.g.st Q).vR u ≠ some (.inr idx)) →
        (∀ Tc σc k optIdx, hs'.cache u = some (Tc, σc, k, optIdx) → optIdx = none) →
        EpochCompEntry q tL u
          { es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, u, s₁.idx P + 1⟩, pm, c⟩ false, h := hs' } :=
      fun {st' c hs' cur_u} hcur_u hu_le htr_c hvS_st hvS_ne hvR_st hvR_ne hc_u => by
        have hnot_heal_u : healedBy s₁.tL (2 + Δcka) u = false := by
          simp only [hcur_u, healedBy, decide_eq_false_iff_not]
          omega
        refine ⟨by simp [GameState.record, ← hP_sender, u], ⟨cur_u, by simp [GameState.record, hcur_u], hu_le⟩,
          fun r0 hr0 hep0 => by
            rcases (by simpa [GameState.record] using hr0) with rfl | hr_old
            · simp [GameState.record, GameState.safeCh, u, hnot_heal_u]
            · have hc0 := htr_c r0 hr_old hep0
              simp only [GameState.record]
              split_ifs
              all_goals simp [hc0],
          fun Q idx hblk => by
            by_cases hQ : Q = P
            · simpa [hQ, GameState.record] using hvS_st idx
            · simpa [GameState.record, Function.update_of_ne hQ, hs₁_st] using hvS_ne Q idx hQ hblk,
          fun Q idx => ((upd_proj_eq s₁.st P st' (·.vR) (hs₁_st ▸ hvR_st) Q).trans (by rw [hs₁_st])) ▸ hvR_ne Q idx,
          hc_u⟩
    rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_v, hw_v, hw_fin⟩
    unfold vSend at hw_v
    rw [hss_eq, hfs_eq, hs₁_st, hwf.hid P, hwf.htcur P] at hw_v
    let StPre (st₁ : EndVP Pt) (hs₁ : BucketHState Pt) : Prop :=
      st₁.id = P ∧ st₁.tcur = u ∧ st₁.vR = (es.g.st P).vR ∧
      hs₁.sessions 0 = es.h.sessions 0 ∧
      (∀ u', 1 ≤ u' → (hs₁.sessions u').length ≤ (es.h.sessions u').length + 1) ∧
      (∀ u' Tc σc k sIdx, hs₁.cache u' = some (Tc, σc, k, some sIdx) →
        1 ≤ u' ∧ inStage2BucketGen Δbucket tL par u' = true ∧ u' ≤ qep + 1 ∧ sIdx / q = u' - healEpoch tL) ∧
      (∀ t, t ≠ u → hs₁.cache t = es.h.cache t) ∧ u ≤ qep + 1
    let CleanPre (st₁ : EndVP Pt) (hs₁ : BucketHState Pt) (s₀ : ℕ) : Prop :=
      IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u s₁ →
        ((σ s₀ = none ∧ s₁.idx (Party.senderOf u) = 0 ∧ (∀ r0 ∈ s₁.trans, r0.pos.epoch ≠ u)) ∨
          ∃ st₀, σ s₀ = some st₀ ∧ st₀.1.lastSentIdx = s₁.idx (Party.senderOf u) ∧ SessStInv Δcka u s₁ st₀) ∧
        (∀ r0 ∈ es.g.trans, r0.pos.epoch = u → r0.ct.2.1 = r0.pos.idx) ∧
        (∀ Q idx, Q ≠ P → idx / q = u - healEpoch tL → (es.g.st Q).vS ≠ some (.inr idx)) ∧
        (∀ idx st, idx / q = u - healEpoch tL → idx ≠ s₀ → σ idx = some st → IdleSessInv st) ∧
        (∀ Q v0, (es.g.st Q).vR u = some v0 → v0 = .inr s₀) ∧
        (u ≤ s₁.epoch (Party.receiverOf u) → (es.g.st (Party.receiverOf u)).vR u = some (.inr s₀)) ∧
        (0 < u → ∃ Tc σc k, hs₁.cache u = some (Tc, σc, k, some s₀) ∧ st₁.curCkaMsg = some Tc ∧
          (∀ r0 ∈ es.g.trans, r0.pos.epoch = u → r0.ct.1.2 = some Tc))
    rcases hbranch with ⟨hsIn1, hu_eq, hs₁_idxP, hu_le_qep⟩ | ⟨hsIn1, hs₁_eq, hu_eq⟩
    on_goal 1 =>
      simp only [hsIn1, ↓reduceIte, StateT.run_bind] at hw_v
      rcases runPubIdeal_bind_support_false _ _ rc σ hw_v with ⟨w_ss, hw_ss, hw_fs⟩
      have hlen_u : (es.h.sessions u).length < q := by
        have := hwf.hsess_pos u (by omega)
        omega
      rcases startSend_bucket_coins C ℓ Dh encPt encT idOf (R := fun P x => CoinOnly P C ℓ encT idOf N x)
          (fun ha => CoinOnly.pure ha) (fun h1 h2 => h1.bind h2) (fun {_} _ => CoinOnly.sampleT C ℓ encT idOf N)
          (q + 1) Δcka Δbucket qep tL par false u P s₁ (es.g.st P).γ (es.g.st P).root r es.h rc σ w_ss
          (by simpa only [← hu_eq] using hw_ss) with
        ⟨⟨_, γ', T', σr', ssv, hss_ok, _, hse_u_ss, hse_ne_ss, hc_ne_ss, hss_branch⟩, hrc_ss, hσ_ss⟩
      rw [hrc_ss, hσ_ss] at hw_fs
      simp only [hss_ok, ← hu_eq, pure_bind] at hw_fs
      set st₁ : EndVP Pt := { es.g.st P with
        id := P, tcur := u, γ := γ', curCkaMsg := some T', root := σr', vS := some ssv }
      set hs₁ := w_ss.1.1.2
      have hse_pos_ss : ∀ u', 1 ≤ u' → (hs₁.sessions u').length ≤ (es.h.sessions u').length + 1 := fun u' _ => by
        by_cases hEq : u' = u
        · exact hEq ▸ hse_u_ss
        · rw [hse_ne_ss u' hEq]
          exact Nat.le_succ _
      have hno_u_tr : ∀ (hpre : EpochPre q tL u es σ) r0, r0 ∈ es.g.trans → r0.pos.epoch ≠ u :=
        fun hpre r0 hr0 hep0 => by grind [(hwf.htrans_wf r0 hr0).2.2.1, hpre.1 r0.pos.sender]
      rcases hss_branch with ⟨_, _, hbuck_u, s₀, k_u, rfl, hdiv_s₀_fn, hc_u_ss⟩ |
          ⟨hnot_buck, ⟨ss, rfl⟩, _, hc_u_ss⟩
      swap
      · dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_fs
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [pure_bind] using hw_fs)
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf
          (by simpa only [pure_bind, StateT.run_bind, StateT.run_modify] using hw_fin)
        exact Or.inr (record_bucket_active_of_epMgmt hΔb ⟨rfl, hwf, hep_inv⟩ hep rfl rfl rfl rfl
          (fun _ h => by simp at h) (hse_ne_ss 0 (by omega)) hse_pos_ss
          (fun u' Tc σc k idx hc => by
            by_cases hEq : u' = u
            · grind
            · exact hwf.hcache_blk u' Tc σc k idx (hc_ne_ss u' hEq ▸ hc))
          hc_ne_ss (fun _ _ _ _ _ => rfl) fun ht => by
            have hpl_true : postLeakDFBucket tL s₁ = true := by grind [ht.1]
            rcases hep_inv u ht with hbad | hcomp | hpre | ⟨_, hidl⟩
            · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by
                rcases hs₁_leak_cases with ⟨hL, _⟩ | ⟨hL, _⟩
                all_goals simp [GameState.record, hL, hlk])
            · grind [hcomp.1]
            · rcases hs₁_leak_cases with ⟨_, htL_eq⟩ | ⟨_, htL_eq⟩
              · grind [hpre.2.2.1, postLeakDFBucket]
              · exact Or.inr (Or.inl (hCompRec htL_eq (by
                    cases es.g.tL
                    all_goals simp [maxOpt, u])
                  (fun r0 hr0 hep0 => (hno_u_tr hpre r0 (hs₁_tr ▸ hr0) hep0).elim)
                  (fun _ => by simp) (fun Q idx _ hblk => hpre.2.2.2.2.1 Q idx hblk) rfl
                  (fun Q _ => by simp [hpre.2.2.2.1 Q]) (fun _ _ _ _ hc => by grind)))
            · grind [hidl.2.1])
      have hdiv_s₀ := hdiv_s₀_fn q rfl hq hlen_u
      simp only [StateT.run_bind] at hw_fs
      have hst₁ : StPre st₁ hs₁ :=
        ⟨rfl, rfl, rfl, hse_ne_ss 0 (by omega), hse_pos_ss, fun u' Tc σc k sIdx hc => by
            by_cases hEq : u' = u
            · grind
            · exact hwf.hcache_blk u' Tc σc k sIdx (hc_ne_ss u' hEq ▸ hc),
          hc_ne_ss, by omega⟩
      have hclean_pre : CleanPre st₁ hs₁ s₀ := fun ht_u hnb_s₁ => by
        have hpre_u : EpochPre q tL u es σ := by
          have hnb_es : ¬ EpochBad tL u es.g := fun hb =>
            hnb_s₁ (EpochBad.of_sub_leaks hb fun lk hlk => by
              rcases hs₁_leak_cases with ⟨hL, _⟩ | ⟨hL, _⟩
              all_goals simp [hL, hlk])
          rcases hep_inv u ht_u with hbad | hcomp | hpre | ⟨_, hidl⟩
          · exact (hnb_es hbad).elim
          · grind [hcomp.1]
          · exact hpre
          · grind [hidl.2.1]
        refine ⟨?_, fun r0 hr0 hep0 => (hno_u_tr hpre_u r0 hr0 hep0).elim,
          fun Q idx _ hblkQ => hpre_u.2.2.2.2.1 Q idx hblkQ,
          fun idx st hblk_i _ hst_i => hpre_u.2.2.2.2.2.2 idx st hblk_i hst_i,
          fun Q v0 hv0 => by grind [hpre_u.2.2.2.1 Q],
          fun hle => by
            have := hs₁_epQ (Party.receiverOf u) (hP_sender ▸ (receiverOf_ne_senderOf u))
            have := hpre_u.1 (Party.receiverOf u)
            omega,
          fun _ => ⟨T', σr', k_u, hc_u_ss, rfl, fun r0 hr0 hep0 => (hno_u_tr hpre_u r0 hr0 hep0).elim⟩⟩
        cases hσ0 : σ s₀ with
        | none => exact Or.inl ⟨rfl, hP_sender ▸ hs₁_idxP, fun r0 hr0 => hno_u_tr hpre_u r0 (hs₁_tr ▸ hr0)⟩
        | some st₀ =>
          have hidle := hpre_u.2.2.2.2.2.2 s₀ st₀ hdiv_s₀ hσ0
          exact Or.inr ⟨st₀, rfl, hidle.2.2.2.trans (hP_sender ▸ hs₁_idxP).symm,
            SessStInv.of_idle hidle (fun r0 hr0 => hno_u_tr hpre_u r0 (hs₁_tr ▸ hr0))⟩
      have hw_m := hw_fs
    on_goal 2 =>
      simp only [hsIn1, Bool.false_eq_true, ↓reduceIte, pure_bind] at hw_v
      have hsIn0 : P.sendsIn u = true := by
        cases P
        all_goals grind [Party.sendsIn]
      by_cases h_inr : ∃ s₀, (es.g.st P).vS = some (.inr s₀)
      on_goal 2 =>
        rcases hvSP : (es.g.st P).vS with _ | (_ | s₀)
        on_goal 3 => exact (h_inr ⟨s₀, hvSP⟩).elim
        all_goals
          dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_v
          obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hvSP, pure_bind] using hw_v)
          obtain rfl := mem_bRun_state_pure C ℓ encT idOf
            (by simpa only [pure_bind, StateT.run_bind, StateT.run_modify] using hw_fin)
          exact Or.inr (record_bucket_active_of_epMgmt hΔb ⟨rfl, hwf, hep_inv⟩ hep
            (hwf.htcur P |>.trans hu_eq.symm) (hwf.hid P) (hwf.htcur P |>.trans hu_eq.symm) rfl
            (fun _ h => by simp [hvSP] at h) rfl (fun _ _ => Nat.le_succ _) hwf.hcache_blk
            (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) fun ht => by
              rcases hep_inv u ht with hbad | hcomp | hpre | ⟨_, hidl⟩
              · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by simp [GameState.record, hs₁_eq, hlk])
              · rcases hcomp.2.1 with ⟨cur_u, hcur_u, hu_le_cur⟩
                exact Or.inr (Or.inl (hCompRec (hs₁_eq ▸ hcur_u) hu_le_cur (hs₁_eq ▸ hcomp.2.2.1)
                  (fun _ => by simp [hvSP]) (fun Q idx _ hblk => hcomp.2.2.2.1 Q idx hblk)
                  rfl hcomp.2.2.2.2.1 hcomp.2.2.2.2.2))
              · grind [hpre.1 P]
              · have := hidl.2.2.2.1 (hP_sender ▸ hu_eq.symm)
                rw [← hP_sender, hvSP] at this
                cases this)
      obtain ⟨s₀, hvSP⟩ := h_inr
      rcases hwf.hvS_blk P s₀ hvSP with ⟨u0, _, hs0, _, hbuck_u, hu_le_qep', hdiv_s₀⟩
      have hu0_eq : u0 = u := (hs0 (hu_eq ▸ hsIn0)).trans hu_eq.symm
      subst u0
      simp only [hvSP, hwf.htcur P, ← hu_eq, StateT.run_bind] at hw_v
      set st₁ : EndVP Pt := { es.g.st P with tcur := u }
      set hs₁ := es.h
      have hst₁ : StPre st₁ hs₁ :=
        ⟨hwf.hid P, rfl, rfl, rfl, fun _ _ => Nat.le_succ _, hwf.hcache_blk, fun _ _ => rfl, hu_le_qep'⟩
      have hclean_pre : CleanPre st₁ hs₁ s₀ := fun ht_u hnb_u => by
        rcases hep_inv u ht_u with hbad | hcomp | hpre |
            ⟨s₁', _, _, hct_idx, _, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
        · exact (hnb_u (hs₁_eq ▸ hbad)).elim
        · exact (hcomp.2.2.2.1 P s₀ hdiv_s₀ hvSP).elim
        · grind [hpre.1 P]
        · rcases hvS_all P s₀ hdiv_s₀ hvSP with ⟨_, rfl, hsends⟩
          rcases hsends (hP_sender ▸ hu_eq ▸ hsIn0) with ⟨_, hpre_idx⟩
          refine ⟨hs₁_eq ▸ hpre_idx.elim (fun ⟨hnone, hidx0⟩ => Or.inl ⟨hnone, hidx0, hnone_tr hnone⟩)
              (fun ⟨st₀, hsome0, hls0⟩ => Or.inr ⟨st₀, hsome0, hls0, hsome st₀ hsome0⟩),
            hct_idx, fun Q idx hQ hblkQ hvSQ => hQ ((hvS_all Q idx hblkQ hvSQ).1.trans hP_sender.symm),
            hunused, hvR, hs₁_eq ▸ hvR_ge,
            fun ht_pos => by
              rcases hpin ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
              exact ⟨Tc, σc, k, hc_Tc, by
                simpa only [st₁, hP_sender] using hcur_Tc (hP_sender ▸ hu_eq.symm), htr_Tc⟩⟩
      have hw_m := hw_v
    all_goals
      obtain ⟨hid₁, htcur₁, hvR₁, hse0, hse_pos, hcache_pre, hc_ne, hu_le_qep'⟩ := hst₁
      rcases runPubIdeal_bind_support_false _ _ rc σ hw_m with ⟨w_fs, hw_fs', hw_ret⟩
      dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_fs'
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw_fs'
      rcases ideal_fsSend_book_step C ℓ encT idOf (HS := BucketHState Pt) (u := u) (·.book)
          (fun s b => { s with book := b }) (fun _ _ _ => rfl) liftFSMultiDFBucket
          (fun idx q₀ h => liftFSMultiDFBucket_run_query_eq idx q₀ h)
          P s₁ (u, st₁.curCkaMsg) pm hs₁ rc σ _ _ _ w_fs hw_fs'
          (by simp only [Bool.not_false, ↓reduceIte])
          (fun _ => rfl)
          (by
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl)
          rfl (fun _ => rfl) with
        ⟨hhs_sd, hσ_ne, hsd_none | ⟨e, hsd_ok, hsd_clean⟩⟩
      · obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hsd_none] using hw_ret)
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf
          (by simpa only [pure_bind, abortE, StateT.run_bind, StateT.run_modify] using hw_fin)
        exact Or.inl rfl
      · have hc_sd : w_fs.1.1.2.cache = hs₁.cache := hhs_sd.elim (fun h => h ▸ rfl) fun ⟨_, h⟩ => h ▸ rfl
        have hse_sd : w_fs.1.1.2.sessions = hs₁.sessions := hhs_sd.elim (fun h => h ▸ rfl) fun ⟨_, h⟩ => h ▸ rfl
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by simpa only [hsd_ok, st₁] using hw_ret)
        obtain rfl := mem_bRun_state_pure C ℓ encT idOf
          (by simpa only [pure_bind, StateT.run_bind, StateT.run_modify] using hw_fin)
        refine Or.inr (record_bucket_active_of_epMgmt hΔb ⟨rfl, hwf, hep_inv⟩ hep rfl hid₁ htcur₁ hvR₁
          (fun idx h => by
            simp only [Option.some.injEq, Sum.inr.injEq] at h
            exact h ▸ ⟨hbuck_u, hu_le_qep', hdiv_s₀⟩)
          (hse_sd ▸ hse0) (fun u' hu' => hse_sd ▸ hse_pos u' hu')
          (fun u' Tc σc k idx hc => hcache_pre u' Tc σc k idx (hc_sd ▸ hc))
          (fun t htu => (congrFun hc_sd t).trans (hc_ne t htu))
          (fun t ht htu idx hblk_t =>
            hσ_ne idx fun h : idx = s₀ => htu (block_eq_imp_epoch_eq hΔb ht.1 hbuck_u (h ▸ hblk_t) hdiv_s₀))
          fun ht_u => by
            by_cases hbad_s₁ : EpochBad tL u s₁
            · exact Or.inl (EpochBad.of_sub_leaks hbad_s₁ fun lk hlk => by simp [GameState.record, hlk])
            · obtain ⟨hpre_idx, hct_idx, hvS_neP, hunused, hvR_u, hvR_ge, hpin_u⟩ := hclean_pre ht_u hbad_s₁
              obtain ⟨st₂, hσ_upd, he1_eq, hls₂, hrec₂⟩ := hsd_clean hP_sender (hP_sender ▸ rfl) hpre_idx
              have hPs : P = Party.senderOf (s₁.epoch P) := hP_sender
              rw [hσ_upd]
              refine Or.inr (Or.inr (Or.inr ⟨s₀, hdiv_s₀, by simp [GameState.record, ← hPs],
                fun r0 hr0 hep0 => by
                  rcases (by simpa [GameState.record] using hr0) with rfl | hr_old
                  · exact he1_eq.trans (congrArg (· + 1) (congrArg s₁.idx hP_sender.symm))
                  · exact hct_idx r0 (hs₁_tr ▸ hr_old) hep0,
                fun _ => by simp [GameState.record, ← hPs],
                fun Q idx hblkQ hvSQ => by
                  by_cases hQ : Q = P
                  · subst hQ
                    simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hvSQ
                    exact hvSQ ▸ ⟨hP_sender, rfl, fun _ =>
                      ⟨by simp [GameState.record, ← hPs],
                       Or.inr ⟨st₂, Function.update_self _ _ _,
                         by simp [GameState.record, ← hPs, hls₂, ← hP_sender]⟩⟩⟩
                  · exact (hvS_neP Q idx hQ hblkQ (by
                      simpa [GameState.record, Function.update_of_ne hQ, hs₁_st] using hvSQ)).elim,
                fun idx st hblk_i hne_i hst_i =>
                  hunused idx st hblk_i hne_i (by grind [Function.update_of_ne]),
                fun h => by simp at h,
                fun st hst => by
                  simp only [Function.update_self, Option.some.injEq] at hst
                  simpa only [hst, ← hP_sender, u] using hrec₂ { st₁ with vS := some (.inr s₀) },
                fun Q v0 hv0 => hvR_u Q v0
                  (((upd_proj_eq s₁.st P { st₁ with vS := some (.inr s₀) } (·.vR)
                    (hs₁_st ▸ hvR₁) Q).trans (by rw [hs₁_st])) ▸ hv0),
                fun hle_rec => by
                  have hne_rp : Party.receiverOf (s₁.epoch P) ≠ P := fun h =>
                    receiverOf_ne_senderOf u (h.trans hP_sender)
                  simpa [GameState.record, Function.update_of_ne hne_rp, hs₁_st] using hvR_ge hle_rec,
                fun ht_pos => by
                  rcases hpin_u ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  dsimp only [st₁] at hcur_Tc
                  exact ⟨Tc, σc, k, (congrFun hc_sd u).trans hc_Tc,
                    fun _ => by simp [GameState.record, ← hPs, hcur_Tc],
                    fun r0 hr0 hep0 => by
                      rcases (by simpa [GameState.record] using hr0) with rfl | hr_old
                      · exact hcur_Tc
                      · exact htr_Tc r0 (hs₁_tr ▸ hr_old) hep0⟩⟩)))

end BucketOracleSteps

/-! ## 5. Unified 6-Oracle Step & `Bucket`/`BucketMode` Wrapper -/

section BucketEngineStep

private theorem implEDFPaperBucketRaw_inr_step
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket)
    (hk : BucketHooks Pt ℓ)
    (hss_eq : hk.startSend = (bHk (q + 1) Δcka Δbucket qep tL par false).startSend)
    (hfs_eq : hk.fsSend = (bHk (q + 1) Δcka Δbucket qep tL par false).fsSend)
    (hfr_eq : hk.fsRecv = (bHk (q + 1) Δcka Δbucket qep tL par false).fsRecv)
    (hcm_eq : hk.commit = (bHk (q + 1) Δcka Δbucket qep tL par false).commit)
    (hsr_spec : ∀ t_recv P ctx γ σr Tn hs,
      CoinOnly (StartRecvPost (q + 1) Δbucket qep tL par t_recv ctx Tn hs) C ℓ encT idOf N
        ((hk.startRecv ctx P t_recv γ σr Tn).run hs))
    (hrv_spec : ∀ ctx P vp hs rc σ w,
      w ∈ support (bRun N false ((hk.reveal ctx P vp).run hs) rc σ) →
      w.1.1.1 = none ∨
      w ∈ support (bRun N false
        (((bHk (q + 1) Δcka Δbucket qep tL par false).reveal ctx P vp).run hs) rc σ))
    (rem' : ℕ) (qdf : (specDF (Fig8St Pt) (MsgPub ℓ) (BitVec 256) (Fig8C Pt)).Domain)
    (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (w : _)
    (hw : w ∈ support (bRun N false
      ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxForwardJumps
        (bucketAuthCfgGen Δbucket tL par) (.inr qdf)).run es) rc σ)) :
    let StepOut (es' : BucketEState Pt ℓ) (σ' : ℕ → Option (IdealHSt Pt ℓ)) :=
      es'.abort = true ∨
      (es'.g.win = false ∧ BucketActive q Δcka Δbucket qep tL par rem' (es', none) σ') ∨
      (es'.g.win = true ∧
        ∀ tWin, dfQueryTargetEpoch (St := Fig8St Pt) (fun c : Fig8C Pt => c.1.1) (.inr qdf) = some tWin →
          lastLeakGuessAdmissible (2 + Δcka) tL tWin = false ∨ EpochBad tL tWin es'.g)
    StepOut w.1.1.2 w.2 := by
  intro StepOut
  have hwf := hact.2.1
  have hwin_f : es.g.win = false := hwf.hwin
  have hact_mono : BucketActive q Δcka Δbucket qep tL par rem' (es, none) σ :=
    ⟨rfl, hwf.mono_rem (Nat.le_succ rem'), hact.2.2⟩
  have hcm_id : ∀ ctx Q vp vp', hk.commit ctx Q vp vp' = pure (some vp') := fun _ _ _ _ => by
    rw [hcm_eq]
    rfl
  obtain ⟨hDel, hInj, hDF, _, _⟩ := engine_deliver_forge_step C ℓ encT idOf (N := N) (P_out := StepOut)
    (Δ := 2 + Δcka) (qep := qep) (maxSkip := maxForwardJumps) hk hcm_id
    (bucketAuthCfgGen Δbucket tL par) es hwf.habort hwin_f rc σ (Or.inr (Or.inl ⟨hwin_f, hact_mono⟩))
  have hForgeVr : ∀ (P : Party) (c_f : Fig8C Pt) (cond : ℕ → Prop),
      dfQueryTargetEpoch (St := Fig8St Pt) (fun c : Fig8C Pt => c.1.1) (.inr qdf) = some c_f.1.1 →
      (¬ cond c_f.1.1 → c_f.1.1 ≤ qep + 1) →
      (es.g.safeInj (2 + Δcka) = true ∨ ∃ r_hdr ∈ es.g.trans, r_hdr.ct.1 = c_f.1) →
      (es.g.inTransit P.other c_f).isSome = false →
      ∀ w_vr ∈ support (bRun N false ((vRecv hk es.g P (es.g.st P) c_f none).run es.h) rc σ),
        ForgeVRecvObl StepOut cond (es.g.trivial (2 + Δcka)) (bucketAuthCfgGen Δbucket tL par) P es w_vr := by
    intro P c_f cond htarg_eq hcond_le hcall hnot_tr w_vr hw_vr
    obtain ⟨hrej, hacc⟩ := vRecv_bucket_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
      hq hΔb hk hfr_eq hsr_spec rem' P es rc σ hact c_f none hcall w_vr hw_vr
    refine ⟨fun _ => Or.inl rfl, fun h => Or.inr (Or.inl ⟨hwin_f, hrej h⟩), fun st' t' i' m' hvr => ?_⟩
    obtain ⟨rfl, htriv_target, hnoacc_inv, hacc_inv⟩ := hacc st' t' i' m' hvr
    refine ⟨fun _ => Or.inr (Or.inl ⟨hwin_f, hnoacc_inv rfl hnot_tr⟩),
      fun _ _ =>
        let hact' := hacc_inv ⟨P.other, c_f.1.1, i'⟩ rfl (Or.inl ⟨rfl, hnot_tr⟩)
        Or.inr (Or.inl ⟨hact'.2.1.hwin, hact'⟩),
      fun hcd htriv hbuck_c => Or.inr (Or.inr ⟨rfl, fun tWin htWin => ?_⟩)⟩
    rw [htarg_eq, Option.some.injEq] at htWin
    subst htWin
    cases hadm : lastLeakGuessAdmissible (2 + Δcka) tL c_f.1.1 with
    | false => exact Or.inl rfl
    | true =>
      exact Or.inr (Classical.byContradiction fun hnb =>
        Bool.false_ne_true (htriv.symm.trans (htriv_target rfl hnot_tr ⟨hbuck_c, hadm, hcond_le hcd⟩ hnb)))
  rcases qdf with ((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · exact (transmitEBucket_bucket_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par hq hΔb
      hk hss_eq hfs_eq rem' P pm r es rc σ hact w hw).imp id Or.inl
  · obtain rfl := mem_bRun_state_pure C ℓ encT idOf
      (by simpa only [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket] using hw)
    exact Or.inr (Or.inl ⟨hwin_f, hact_mono⟩)
  · refine hDel P c w rfl hw fun r_del hit_find w_vr hw_vr => ?_
    have hr_mem := List.mem_of_find?_eq_some hit_find
    have hr_pred := List.find?_some hit_find
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
    have hr_ep : r_del.pos.epoch = c.1.1 := (hwf.htrans_wf r_del hr_mem).1.trans (congrArg (fun x => x.1.1) hr_pred.2)
    obtain ⟨hrej, hacc⟩ := vRecv_bucket_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par hq hΔb
      hk hfr_eq hsr_spec rem' P es rc σ hact c (some r_del)
      (Or.inr ⟨r_del, hr_mem, congrArg Prod.fst hr_pred.2⟩) w_vr hw_vr
    exact ⟨fun _ => Or.inl rfl, fun h => Or.inr (Or.inl ⟨hwin_f, hrej h⟩), fun st' t' i' m' h => by
      obtain ⟨rfl, _, _, hacc_inv⟩ := hacc st' t' i' m' h
      have hact' := hacc_inv r_del.pos hr_ep (Or.inr ⟨r_del, hr_mem, rfl, rfl, hr_pred.2⟩)
      exact Or.inr (Or.inl ⟨hact'.2.1.hwin, hact'⟩)⟩
  · exact hInj P c w hw fun hntr hsafe =>
      hForgeVr P c (fun t' => qep + 1 < t') rfl (by omega) (Or.inl hsafe) hntr
  · exact (corrEPaperBucket_bucket_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par hq hΔb
      hk hrv_spec rem' P es rc σ hact w hw).imp id Or.inl
  · refine hDF P c c' w hw fun r_ref hit_c hntr _ hhdr => ?_
    have hr_ref_mem := List.mem_of_find?_eq_some hit_c
    have hr_ref_pred := List.find?_some hit_c
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_ref_pred
    exact hForgeVr P c' (fun t' => (decide (qep + 1 < t') || t' != r_ref.pos.epoch) = true) rfl (by grind)
      (Or.inr ⟨r_ref, hr_ref_mem, (congrArg Prod.fst hr_ref_pred.2).trans hhdr⟩) hntr

theorem implEDFPaperBucketAny_coins_bucketInv
    (q N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (rem n : ℕ) (st : BucketEState Pt ℓ × Option ℕ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hinv : BucketInv q Δcka Δbucket qep tL par rem st σ) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((mkBucketImpl C ℓ Dh encPt encT idOf q Δcka Δbucket qep mode tL par false (.inl n)).run st) rc σ)) :
    BucketInv q Δcka Δbucket qep tL par rem w.1.1.2 w.2 := by
  rcases st with ⟨es, winEp⟩
  have hnw : (!es.g.win && es.g.win) = false := by
    cases es.g.win
    all_goals rfl
  rcases mode with _ | (_ | _)
  all_goals
    simp only [mkBucketImpl, implEDFPaperBucket, implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF,
      Bool.false_eq_true, ↓reduceIte, StateT.run_mk] at hw
    rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨v, hv, hw'⟩
    rcases runPubIdeal_coinsE_support C ℓ encT idOf N n es rc σ hv with ⟨hve, hvrc, hvσ⟩
    rw [hve, hvrc, hvσ] at hw'
    obtain rfl := mem_bRun_pure C ℓ encT idOf (by simpa only [hnw, Bool.false_eq_true, ↓reduceIte] using hw')
    exact hinv

theorem implEDFPaperBucketAny_inr_bucketInv
    (q N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket) (rem' : ℕ)
    (qdf : (CryptoGames.SM.Construction.DeliverForge.specDF (Fig8St Pt) (MsgPub ℓ) (BitVec 256) (Fig8C Pt)).Domain)
    (st : BucketEState Pt ℓ × Option ℕ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hinv : BucketInv q Δcka Δbucket qep tL par (rem' + 1) st σ) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((mkBucketImpl C ℓ Dh encPt encT idOf q Δcka Δbucket qep mode tL par false (.inr qdf)).run st) rc σ)) :
    BucketInv q Δcka Δbucket qep tL par rem' w.1.1.2 w.2 := by
  rcases st with ⟨es, winEp⟩
  let hk : BucketHooks Pt ℓ := hkOfMode C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep mode tL par false
  have hmode : hk.startSend = (bHk (q + 1) Δcka Δbucket qep tL par false).startSend ∧
      hk.fsSend = (bHk (q + 1) Δcka Δbucket qep tL par false).fsSend ∧
      hk.fsRecv = (bHk (q + 1) Δcka Δbucket qep tL par false).fsRecv ∧
      hk.commit = (bHk (q + 1) Δcka Δbucket qep tL par false).commit := by
    rcases mode with _ | (_ | _)
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  have hrv_spec : ∀ ctx P vp hs rc0 σ0 w0,
      w0 ∈ support (bRun N false ((hk.reveal ctx P vp).run hs) rc0 σ0) →
      w0.1.1.1 = none ∨
      w0 ∈ support (bRun N false
        (((bHk (q + 1) Δcka Δbucket qep tL par false).reveal ctx P vp).run hs) rc0 σ0) := by
    intro ctx P vp hs rc0 σ0 w0 hw0
    rcases mode with _ | (_ | _)
    on_goal 2 =>
      dsimp only [hk, hkOfMode, mkBucketModeHk, hooksFSMultiDFBucketPaperMode] at hw0
      simp only [Bool.false_eq_true, ↓reduceIte] at hw0
      split_ifs at hw0
      · obtain rfl := mem_bRun_state_pure C ℓ encT idOf hw0
        exact Or.inl rfl
    all_goals exact Or.inr hw0
  have hraw_wrap : ∃ z ∈ support (bRun N false
        ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxForwardJumps
          (bucketAuthCfgGen Δbucket tL par) (.inr qdf)).run es) rc σ),
      w.2 = z.2 ∧ w.1.1.2.1 = z.1.1.2 ∧
      ((!es.g.win && z.1.1.2.g.win) = false → w.1.1.2.2 = winEp) ∧
      (∀ tWin, (!es.g.win && z.1.1.2.g.win) = true → w.1.1.2.2 = some tWin →
        w.1.1.2.2 = winEp ∨
          dfQueryTargetEpoch (St := Fig8St Pt) (fun c : Fig8C Pt => c.1.1) (.inr qdf) = some tWin) := by
    rcases mode with _ | (_ | _)
    all_goals
      simp only [mkBucketImpl, implEDFPaperBucket, implEDFPaperBucketMode, withWinEpDFMode,
        withWinEpDF, Bool.false_eq_true, ↓reduceIte, StateT.run_mk] at hw
      rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨z, hz, hwz⟩
      obtain rfl := mem_bRun_pure C ℓ encT idOf hwz
      refine ⟨z, hz, rfl, rfl, fun hnw => by simp [hnw], fun tWin hw_t htWin => ?_⟩
    on_goal 2 =>
      rcases qdf with ((((q1 | q2) | q3) | ⟨_, _⟩) | q5) | q6
      on_goal 4 =>
        simp only [hw_t, ↓reduceIte] at htWin ⊢
        split_ifs at htWin ⊢
        · exact Or.inr htWin
        · exact Or.inl rfl
      all_goals
        simp only [hw_t, ↓reduceIte]
        exact Or.inl trivial
    all_goals
      simp only [hw_t, ↓reduceIte] at htWin
      exact Or.inr htWin
  rcases hraw_wrap with ⟨z, hz, hw_σ, hw_es, hno_flip, hon_flip⟩
  have hfrozen : es.abort = true ∨ es.g.win = true → z.1.1.2 = es := fun hf => by
    have hcond : (es.abort || es.g.win) = true := hf.elim (fun h => by simp [h]) (fun h => by simp [h])
    rcases qdf with ((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
    all_goals
      dsimp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      obtain rfl := mem_bRun_state_pure C ℓ encT idOf (by
        simpa only [transmitEBucket, challEBucket, deliverE, injectE, corrEPaperBucket, deliverForgeE,
          StateT.run_bind, StateT.run_get, pure_bind, hcond, Bool.true_or, ↓reduceIte] using hz)
      rfl
  rw [hw_σ]
  dsimp only [BucketInv, BucketWon, BucketActive] at hinv
  rcases hinv with hab | hwon | hact
  · exact Or.inl ((congrArg EState.abort hw_es).trans ((hfrozen (Or.inl hab)).symm ▸ hab))
  · have hnw : (!es.g.win && z.1.1.2.g.win) = false := by simp [hwon.1]
    have hst_eq : w.1.1.2 = (es, winEp) := Prod.ext (hw_es.trans (hfrozen (Or.inr hwon.1))) (hno_flip hnw)
    rw [hst_eq]
    exact Or.inr (Or.inl hwon)
  · have hwin_f : es.g.win = false := hact.2.1.hwin
    have hwinEp_none : winEp = none := hact.1
    rcases implEDFPaperBucketRaw_inr_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
        hq hΔb hk hmode.1 hmode.2.1 hmode.2.2.1 hmode.2.2.2
        (fun t_recv P ctx γ σr Tn hs =>
          startRecv_bucketAny_coins C ℓ Dh encPt encT idOf (R := fun P x => CoinOnly P C ℓ encT idOf N x)
            (fun ha => CoinOnly.pure ha) (fun h1 h2 => h1.bind h2) (fun {_} _ => CoinOnly.sampleT C ℓ encT idOf N)
            (q + 1) Δcka Δbucket qep mode tL par false t_recv P ctx γ σr Tn hs)
        hrv_spec rem' qdf es rc σ ⟨rfl, hact.2.1, hact.2.2⟩ z hz with hab' | ⟨hwin'_f, hact'⟩ | ⟨hwin'_t, hbad_win⟩
    · exact Or.inl ((congrArg EState.abort hw_es).trans hab')
    · have hnw : (!es.g.win && z.1.1.2.g.win) = false := by simp [hwin_f, hwin'_f]
      have hst_eq : w.1.1.2 = (z.1.1.2, none) := Prod.ext hw_es ((hno_flip hnw).trans hwinEp_none)
      rw [hst_eq]
      exact Or.inr (Or.inr hact')
    · have hw_t : (!es.g.win && z.1.1.2.g.win) = true := by simp [hwin_f, hwin'_t]
      refine Or.inr (Or.inl ⟨(congrArg (fun x => x.g.win) hw_es).trans hwin'_t, fun tWin htWin => ?_⟩)
      rw [hw_es]
      rcases hon_flip tWin hw_t htWin with hEq | htarget
      · grind
      · exact hbad_win tWin htarget

end BucketEngineStep

end BucketCore

end

end Computational.Proofs.E2E.SessionAuthMultiEndBucketCore
