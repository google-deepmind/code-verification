/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.PotOKEngine
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core

/-!
# Potential-based CKA query bounds

Proves `min (2 * q) (q + 2)` CKA query bounds for the four CKA reductions in `RedCKA` using a
two-credit party-externalization potential on encoded engine states via `PotOKEngine`.
-/

namespace Computational.Proofs.ReductionDsl.SM.RedCKAPotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl
  (Sig Ty Ops Iface Env Expr Comp GameCodec CostedReduction isGameQuery)
open _root_.CryptoGames.CKA
  (CKASamp CKATag CKAOp ckaSig ckaOps ckaIface ckaSMCodec ckaSMQ ckaHdrTy ckaHdrCtTy)
open _root_.CryptoGames.SM
  (MakesAtMostQueries posTy pGet orE isSomeE letE_eval pair_eval orE_eval)
open _root_.CryptoGames.SM.Engine
  (HooksC ConfigEC Policy modeCfgEC cRecTy cGsTy esTy
   esG esH esAbort esMk cGsSt cGsMk cGsSetStP
   cEpMgmtE cAcceptE cRecordE cAfterCorrE
   vpMk vpId vpTcur vpTcurNat vpΓ vpRoot vpVS vpVR vpSetΓ vpSetVS
   vSendStep1C vSendC vRecvStep1C vRecvC commitEC
   transmitEC challEC deliverEC injectEC corrEC implEC privOutC
   eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction
  (Header PartyState Mode
   ckaVpTy ckaHsTy ckaEsTy
   ckaStartSendC ckaStartRecvC ckaFsSendC ckaFsRecvC ckaCommitC ckaRevealC
   hooksCKAC initCKAEStateC initCKAEStateC_queries
   redCKAAuthProg redCKAAuthProg_totalQueries
   hooksCKABucketC bucketAuthCfgEC ckaBucketEsTy redCKAAuthBucketProg
   redCKAPrivProg redCKAPrivProg_totalQueries
   ckaUHsTy ckaUEsTy ckaStartSendUC hooksCKAUC redCKAPrivUProg)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv potInv_ret potInv_ite potInv_caseOpt potInv_caseSum potInv_comp_const
   isQueryBoundP_min fwdU_inl_zero costedReduction_potOKInv_isQueryBoundP
   pGet_eval_st cEpMgmtE_some_st cAcceptE_st cGsSetStP_st cRecordE_st cAfterCorrE_st
   esVpPot otherVpPot otherVpPot_add_pGet esVpPot_pSet_eq
   vpVSendPost vpVRecvPost vpCommitPost EngineVpPotSpec
   deliverEC_vpPot_potOKInv injectEC_vpPot_potOKInv implEC_vpPot_potOKInv)

section CkaPotOK

variable
  {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "II" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

local notation "P_cka" => isGameQuery (G := CryptoGames.CKA.spec Γ CCoins T I)

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

private def ckaVpPot (vp : (@ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E).denote) : ℕ :=
  if vp.2.2.2.2.1.isNone then 1 else 0

private def ckaCommitNeed (old _new : (@ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E).denote) : ℕ :=
  1 + ckaVpPot old

private theorem ckaVpPot_le_one (vp : (@ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E).denote) :
    ckaVpPot vp ≤ 1 := by
  unfold ckaVpPot; split <;> omega

private theorem ckaPotGen_le_two {hsTy : Ty S}
    (es : (esTy (@ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E) hsTy).denote) :
    esVpPot ckaVpPot es ≤ 2 := by
  unfold esVpPot
  have hA := ckaVpPot_le_one es.1.1.1; have hB := ckaVpPot_le_one es.1.1.2
  split <;> omega

private theorem ckaIface_fwdU_zero (n : ℕ) : ((II).fwdU n).IsQueryBoundP P_cka 0 :=
  fwdU_inl_zero (fun _ => by simp [isGameQuery]) n

private theorem potInv_bind_cka {Γ' : List (Ty S)} {τ₁ τ₂ : Ty S} {B : τ₂.denote → ℕ}
    {m : Comp OO II Γ' τ₁} {k : Comp OO II (τ₁ :: Γ') τ₂} {env : Env Γ'} (r : ℕ) {n : ℕ}
    (hmn : m.queries (fun _ => 1) (fun _ => 0) + r ≤ n)
    (hk : ∀ x, PotOKInv P_cka (fun _ => True) B (k.eval (.cons x env)) r) :
    PotOKInv P_cka (fun _ => True) B ((Comp.bind m k).eval env) n :=
  PotOKInv.bind'
    (Comp.queryBound_eval P_cka (fun _ => 1) (fun _ => 0) (fun _ _ _ => Nat.le_refl 1) ckaIface_fwdU_zero m env)
    hk hmn

private def ckaStartSendPostGen {hsTy : Ty S} (m m_other : ℕ)
    (res : (Ty.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss)))))
      hsTy : Ty S).denote) : ℕ :=
  match res.1 with | none => m | some (γ', _, _, _) => m + m_other + (if γ'.isNone then 1 else 0)

private def ckaVpOptPostGen {hsTy : Ty S} (m m_other : ℕ)
    (res : (Ty.prod (.opt ckaVpTy) hsTy : Ty S).denote) : ℕ :=
  match res.1 with | none => m | some vp' => m + m_other + ckaVpPot vp'

private structure CkaHooksPotOK {hsTy : Ty S}
    (hk : HooksC OO II (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsTy) : Prop where
  startSend_pot : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γvE : Expr OO Γ' (.opt (.base .γ)))
    (σE : Expr OO Γ' (.base .sig)) (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m m_other : ℕ),
    PotOKInv P_cka (fun _ => True) (ckaStartSendPostGen m m_other) ((hk.startSend hE ctxE pE tE γvE σE rE).eval ρ)
      (1 + m + m_other + (if (γvE.eval ρ).isNone then 1 else 0))
  startRecv_queries : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γvE : Expr OO Γ' (.opt (.base .γ)))
    (σE : Expr OO Γ' (.base .sig)) (tnE : Expr OO Γ' (.base .t)),
    (hk.startRecv hE ctxE pE tE γvE σE tnE).queries (fun _ => 1) (fun _ => 0) = 0
  fsSend_queries : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (ssE : Expr OO Γ' (.base .ss))
    (hdrE : Expr OO Γ' hdrTy) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg)))),
    (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE).queries (fun _ => 1) (fun _ => 0) = 0
  fsRecv_queries : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (rsE : Expr OO Γ' (.base .rs))
    (hdrE : Expr OO Γ' hdrTy) (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt cRecTy)),
    (hk.fsRecv hE ctxE pE tE rsE hdrE eE recE).queries (fun _ => 1) (fun _ => 0) = 0
  commit_pot : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' ckaVpTy) (ρ : Env Γ') (m m_other : ℕ),
    PotOKInv P_cka (fun _ => True) (ckaVpOptPostGen m m_other) ((hk.commit hE ctxE pE oldE newE).eval ρ)
      (1 + m + m_other + ckaVpPot (oldE.eval ρ))
  reveal_queries : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' ckaVpTy),
    (hk.reveal hE ctxE pE vpE).queries (fun _ => 1) (fun _ => 0) ≤ 1

private theorem CkaHooksPotOK.toEngine {hsTy : Ty S}
    {hk : HooksC OO II (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsTy}
    (hhk : CkaHooksPotOK hk) : EngineVpPotSpec P_cka hk ckaVpPot ckaCommitNeed where
  vSendC_pot hE ctxE pE sE mE pairE rE ρ m m_other := by
    unfold vSendC; rw [eval_bind_ret, eval_bind]
    set ρ₁ := Env.cons ((hE.pair (ctxE.pair (pE.pair (sE.pair (mE.pair (pairE.pair rE)))))).eval ρ) ρ
    have hStep1 : PotOKInv P_cka (fun _ => True) (ckaVpOptPostGen m m_other)
        ((vSendStep1C hk (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))).eval ρ₁)
        (1 + m + m_other + ckaVpPot (sE.eval ρ)) := by
      unfold vSendStep1C; rw [eval_bind_ret]
      refine potInv_ite (fun _ => ?_) (fun _ => potInv_ret trivial (by simp only [ckaVpOptPostGen, Expr.eval, Expr.v0, Env.get_cons_zero, ρ₁]; omega))
      rw [eval_bind]
      refine PotOKInv.bindPot
        ((hhk.startSend_pot _ _ _ _ _ _ _ _ m m_other).mono (by
          simp only [ckaVpPot, vpΓ, Expr.eval, Expr.v0, Env.get_cons_zero, ρ₁]; omega))
        (fun _ _ => potInv_caseOpt
        (fun hNone => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
                         exact potInv_ret trivial (by simp [ckaStartSendPostGen, ckaVpOptPostGen, hNone, Expr.eval]))
        (fun ⟨_, _, _, _⟩ hSome => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
                                      exact potInv_ret trivial (by simp [ckaStartSendPostGen, ckaVpOptPostGen, ckaVpPot, vpMk, hSome, Expr.eval, Expr.v0, Expr.v1])))
    refine PotOKInv.bindPot hStep1 (fun stepOut _ => potInv_caseOpt
      (fun hNone => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
                       exact potInv_ret trivial (by simp [ckaVpOptPostGen, vpVSendPost, hNone, Expr.eval]))
      (fun s1 hSome => by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
        refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaVpOptPostGen, vpVSendPost, hSome, Expr.eval, Expr.v0, Expr.v1]))
          (fun v _ => ?_)
        rw [eval_bind]
        have hStepEq : ckaVpOptPostGen m m_other stepOut = m + m_other + ckaVpPot s1 := by simp [ckaVpOptPostGen, hSome]
        rw [hStepEq]
        refine PotOKInv.bindPot
          (potInv_comp_const ckaIface_fwdU_zero _ _ (m + m_other + ckaVpPot s1) (m + m_other + ckaVpPot s1)
            (fun _ => le_rfl) (by rw [hhk.fsSend_queries]; omega))
          (fun _ _ => potInv_caseOpt
            (fun _ => potInv_ret trivial (by simp only [vpVSendPost, Expr.eval]; omega))
            (fun ⟨_, _⟩ _ => potInv_ret trivial (by simp [vpVSendPost, ckaVpPot, vpSetVS, vpMk, vpΓ, letE_eval, Expr.eval, Expr.v0, Expr.v3])))))
  vRecvC_pot hE ctxE pE sE cE recE ρ m m_other :=
    potInv_comp_const ckaIface_fwdU_zero _ _ (1 + m + m_other + ckaVpPot (sE.eval ρ)) _
      (fun res => by
        rcases res with ⟨_ | (_ | ⟨_, _, _, _⟩), _⟩ <;> simp only [vpVRecvPost, ckaCommitNeed] <;> omega)
      (by simp [vRecvC, vRecvStep1C, hhk.startRecv_queries, hhk.fsRecv_queries, Comp.queries])
  commitEC_pot L _ esE sE pE oldE newE posE ρ m hab _ := by
    unfold commitEC; rw [eval_bind_ret, eval_bind]
    set m_other := otherVpPot ckaVpPot (sE.eval ρ).1 (pE.eval ρ)
    have hCom := hhk.commit_pot (esH (.fst (Expr.v0 (O := OO)))) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
      (.cons ((esE.pair ((cAcceptE L sE pE newE posE).pair (pE.pair (oldE.pair newE)))).eval ρ) ρ) m m_other
    rw [show m + m_other + ckaCommitNeed (oldE.eval ρ) (newE.eval ρ) = 1 + m + m_other + ckaVpPot (oldE.eval ρ) by
      unfold ckaCommitNeed; omega]
    refine PotOKInv.bindPot hCom (fun _ _ => potInv_caseOpt
      (fun hNone => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
                       exact potInv_ret trivial (by simp [ckaVpOptPostGen, vpCommitPost, esVpPot, esMk, hNone, Expr.eval]))
      (fun new' hSome => by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
        refine potInv_ret trivial ?_
        simp only [ckaVpOptPostGen, vpCommitPost, hSome, esVpPot, esMk, esAbort, pair_eval,
          cGsSetStP_st, cAcceptE_st, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
          Env.get_cons_zero, Env.get_cons_succ, hab, Bool.false_eq_true, ↓reduceIte]
        have hEq := esVpPot_pSet_eq ckaVpPot (sE.eval ρ).1 (pE.eval ρ) new'; dsimp only at hEq
        cases hp : (pE.eval ρ : Bool) <;> (simp only [hp, Bool.false_eq_true, ↓reduceIte, otherVpPot, m_other]; omega)))
  reveal_pot hE ctxE pE vpE ρ r :=
    potInv_comp_const ckaIface_fwdU_zero _ _ r (1 + r) (fun _ => le_rfl) (by have := hhk.reveal_queries hE ctxE pE vpE; omega)

/-! ## Hook instances -/

private theorem ckaStartSendC_potOK (Δcka : ℕ) (mo : Mode) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' ckaHsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γvE : Expr OO Γ' (.opt (.base .γ))) (σE : Expr OO Γ' (.base .sig))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m m_other : ℕ) :
    PotOKInv P_cka (fun _ => True) (ckaStartSendPostGen m m_other)
      ((ckas! ckaStartSendC Δcka mo hE ctxE pE tE γvE σE rE).eval ρ)
      (1 + m + m_other + (if (γvE.eval ρ).isNone then 1 else 0)) := by
  unfold ckaStartSendC; rw [eval_bind_ret]
  refine potInv_caseOpt (fun hNone => ?_) (fun _ _ => ?_)
  · have hγ : (γvE.eval ρ).isNone = true := by simp [Expr.eval, Expr.v0] at hNone; simp [hNone]
    refine potInv_bind_cka (1 + m + m_other) (by simp [hγ, Comp.queries]; omega) (fun _ => ?_)
    refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]; omega)) (fun ⟨_, _⟩ _ => ?_)
    refine potInv_ite
      (fun _ => potInv_bind_cka (m + m_other) (by simp [Comp.queries]; omega) fun _ =>
        potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]))
          (fun _ _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval])))
      (fun _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]))
  · exact potInv_bind_cka (m + m_other) (by simp [Comp.queries]; omega) fun _ =>
      potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval])

private theorem ckaCommitC_potOK (Δcka : ℕ) (mo : Mode) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' ckaHsTy) (ctxE : Expr OO Γ' (cGsTy ckaVpTy))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' ckaVpTy)
    (ρ : Env Γ') (m m_other : ℕ) :
    PotOKInv P_cka (fun _ => True) (ckaVpOptPostGen m m_other)
      ((ckas! ckaCommitC Δcka mo hE ctxE pE oldE newE).eval ρ)
      (1 + m + m_other + ckaVpPot (oldE.eval ρ)) := by
  unfold ckaCommitC; rw [eval_bind_ret]
  refine potInv_ite (fun hc => ?_) (fun _ => potInv_ret trivial (by
    simp only [ckaVpOptPostGen, Expr.eval, Expr.v0, Env.get_cons_zero]; have := ckaVpPot_le_one (newE.eval ρ); omega))
  have hOldPot : ckaVpPot (oldE.eval ρ) = 1 := by
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero, isSomeE, vpΓ] at hc
    rcases hγ : (oldE.eval ρ).2.2.2.2.1 with _ | γ <;> [simp [ckaVpPot, hγ]; simp [hγ] at hc]
  refine potInv_bind_cka (1 + m + m_other) (by simp [hOldPot, Comp.queries]; omega) (fun _ => ?_)
  refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaVpOptPostGen, Expr.eval]; omega)) (fun _ _ => ?_)
  refine potInv_ite
    (fun _ => potInv_bind_cka (m + m_other) (by simp [Comp.queries]; omega) fun _ =>
      potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaVpOptPostGen, Expr.eval]))
        (fun _ _ => potInv_ret trivial (by
          simp [ckaVpOptPostGen, ckaVpPot, vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.eval, Expr.v0, Expr.v4])))
    (fun _ => potInv_ret trivial (by
      simp only [ckaVpOptPostGen, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; have := ckaVpPot_le_one (newE.eval ρ); omega))

private theorem hooksCKAC_potOK (B Δcka : ℕ) (mo : Mode) : CkaHooksPotOK (ckas! hooksCKAC B Δcka mo) where
  startSend_pot := ckaStartSendC_potOK Δcka mo
  startRecv_queries _ _ _ _ _ _ _ := by simp [hooksCKAC, ckaStartRecvC, Comp.queries]
  fsSend_queries _ _ _ _ _ _ _ _ := by simp [hooksCKAC, ckaFsSendC, Comp.queries]
  fsRecv_queries _ _ _ _ _ _ _ _ := by simp [hooksCKAC, ckaFsRecvC, Comp.queries]
  commit_pot := ckaCommitC_potOK Δcka mo
  reveal_queries _ _ _ _ := by simp [hooksCKAC, ckaRevealC, Comp.queries]

private theorem hooksCKABucketC_potOK (B Δcka : ℕ) (tL : Option ℕ) : CkaHooksPotOK (ckas! hooksCKABucketC B Δcka tL) where
  startSend_pot := ckaStartSendC_potOK Δcka ⟨true, tL, 0⟩
  startRecv_queries _ _ _ _ _ _ _ := by simp [hooksCKABucketC, Comp.queries]
  fsSend_queries _ _ _ _ _ _ _ _ := by simp [hooksCKABucketC, ckaFsSendC, Comp.queries]
  fsRecv_queries _ _ _ _ _ _ _ _ := by simp [hooksCKABucketC, ckaFsRecvC, Comp.queries]
  commit_pot := ckaCommitC_potOK Δcka ⟨true, tL, 0⟩
  reveal_queries _ _ _ _ := by simp [hooksCKABucketC, ckaRevealC, Comp.queries]

private theorem hooksCKAUC_potOK (B Δcka : ℕ) (mo : Mode) : CkaHooksPotOK (ckas! hooksCKAUC B Δcka mo) where
  startSend_pot hE ctxE pE tE γvE σE rE ρ m m_other := by
    dsimp only [hooksCKAUC]; unfold ckaStartSendUC; rw [eval_bind_ret]
    refine potInv_caseOpt (fun hNone => ?_) (fun _ _ => ?_)
    · have hγ : (γvE.eval ρ).isNone = true := by simp [Expr.eval, Expr.v0] at hNone; simp [hNone]
      refine potInv_bind_cka (1 + m + m_other) (by simp [hγ, Comp.queries]; omega) fun _ =>
        potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]; omega)) fun ⟨_, _⟩ _ =>
          potInv_bind_cka (1 + m + m_other) (by simp [Comp.queries]) fun _ =>
            potInv_ite
              (fun _ => potInv_bind_cka (m + m_other) (by simp [Comp.queries]; omega) fun _ =>
                potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]))
                  (fun _ _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval])))
              (fun _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]))
    · exact potInv_bind_cka (m + m_other) (by simp [Comp.queries]; omega) fun _ =>
        potInv_bind_cka (m + m_other) (by simp [Comp.queries]) fun _ =>
          potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval])
  startRecv_queries _ _ _ _ _ _ _ := by simp [hooksCKAUC, Comp.queries]
  fsSend_queries _ _ _ _ _ _ _ _ := by simp [hooksCKAUC, Comp.queries]
  fsRecv_queries _ _ _ _ _ _ _ _ := by simp [hooksCKAUC, Comp.queries]
  commit_pot hE ctxE pE oldE newE ρ m m_other := by
    dsimp only [hooksCKAUC]; rw [eval_bind_ret]
    refine potInv_ite (fun hc => ?_) (fun _ => potInv_ret trivial (by
      simp only [ckaVpOptPostGen, Expr.eval, Expr.v0, Env.get_cons_zero]; have := ckaVpPot_le_one (newE.eval ρ); omega))
    have hOldPot : ckaVpPot (oldE.eval ρ) = 1 := by
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero, isSomeE, vpΓ] at hc
      rcases hγ : (oldE.eval ρ).2.2.2.2.1 with _ | γ <;> [simp [ckaVpPot, hγ]; simp [hγ] at hc]
    refine potInv_bind_cka (1 + m + m_other) (by simp [hOldPot, Comp.queries]; omega) fun _ =>
      potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaVpOptPostGen, Expr.eval]; omega)) fun _ _ =>
        potInv_ite
          (fun _ => potInv_bind_cka (m + m_other) (by simp [Comp.queries]; omega) fun _ =>
            potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaVpOptPostGen, Expr.eval]))
              (fun _ _ => potInv_ret trivial (by
                simp [ckaVpOptPostGen, ckaVpPot, vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.eval, Expr.v0, Expr.v4])))
          (fun _ => potInv_ret trivial (by
            simp only [ckaVpOptPostGen, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; have := ckaVpPot_le_one (newE.eval ρ); omega))
  reveal_queries _ _ _ _ := by simp [hooksCKAUC, Comp.queries]

private def ckaBucketPot (st : (@ckaBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E).denote) : ℕ :=
  esVpPot ckaVpPot st.1

private theorem redCKAAuthBucketProg_handle_potOK (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ)
    (m : ℕ) (qv : (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E).denote)
    (sv : (@ckaBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E).denote) :
    PotOKInv P_cka (fun _ => True) (fun x => m + ckaBucketPot x.2)
      (((ckas! redCKAAuthBucketProg L B Δcka qep maxSkip tL).handle).eval (.cons sv (.cons qv .nil)))
      (1 + m + ckaBucketPot sv) := by
  have hEng := (hooksCKABucketC_potOK (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
    (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) B Δcka tL).toEngine
  dsimp only [redCKAAuthBucketProg]; rw [eval_bind_ret]
  refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
  · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
    · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
      · refine potInv_caseSum (fun x _ => ?_) (fun _ _ => potInv_ret trivial (by
            simp only [ckaBucketPot, Expr.eval, Expr.v0, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]; omega))
        rw [eval_bind_ret]
        refine potInv_ite (fun _ => potInv_ret trivial (by
            simp only [ckaBucketPot, Expr.eval, Expr.v0, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]; omega)) (fun hNotOr => ?_)
        have hab : sv.1.2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0, Expr.v5] at hNotOr; exact hNotOr.1
        refine potInv_caseOpt (fun _ => potInv_ret trivial (by
            simp only [ckaBucketPot, Expr.eval, Expr.v0, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]; omega)) (fun s1 hs1 => ?_)
        have hs1St : s1.1 = sv.1.1.1 := cEpMgmtE_some_st (2 + Δcka) qep _ _ _ _ hs1
        rw [eval_bind]; set p0 := x.1; set m_other := otherVpPot ckaVpPot s1.1 p0
        have hPreEq : 1 + m + ckaBucketPot sv = 1 + m + m_other + ckaVpPot (if p0 then s1.1.2 else s1.1.1) := by
          have hp := otherVpPot_add_pGet ckaVpPot s1.1 p0
          simp only [ckaBucketPot, esVpPot, hab, Bool.false_eq_true, ↓reduceIte, ← hs1St]; omega
        rw [hPreEq]
        refine PotOKInv.bindPot (B₁ := vpVSendPost ckaVpPot m m_other)
          (by convert hEng.vSendC_pot _ _ _ _ _ _ _ _ m m_other using 2; rw [pGet_eval_st]; rfl) (fun _ _ => ?_)
        refine potInv_caseOpt
          (fun hNone => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
                           exact potInv_ret trivial (by simp [vpVSendPost, ckaBucketPot, esVpPot, esMk, hNone, Expr.eval]))
          (fun stCt hSome => by
            simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
            refine potInv_ret trivial ?_
            simp only [vpVSendPost, hSome, ckaBucketPot, esVpPot, esMk, esAbort, pair_eval, cRecordE_st,
              Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab, Bool.false_eq_true, ↓reduceIte]
            have hEq := esVpPot_pSet_eq ckaVpPot s1.1 x.1 stCt.1
            dsimp only [m_other, p0] at hEq ⊢
            by_cases hp : x.1 = true <;> (simp only [hp, Bool.false_eq_true, ↓reduceIte, otherVpPot]; omega))
      · rw [eval_bind]
        exact PotOKInv.bindPot
          (deliverEC_vpPot_potOKInv hEng L maxSkip (bucketAuthCfgEC Δcka tL) (.fst (Expr.v3 (O := OO))) .v0 _ m)
          (fun _ _ => potInv_ret trivial (by simp [ckaBucketPot, Expr.eval, Expr.v0, Expr.v4]))
    · rw [eval_bind]
      exact PotOKInv.bindPot
        (injectEC_vpPot_potOKInv hEng L (2 + Δcka) qep (bucketAuthCfgEC Δcka tL) (.fst (Expr.v2 (O := OO))) .v0 _ m)
        (fun _ _ => potInv_ret trivial (by simp [ckaBucketPot, Expr.eval, Expr.v0, Expr.v3]))
  · refine potInv_ite (fun _ => potInv_ret trivial (by
        simp only [ckaBucketPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; omega)) (fun hNotRef => ?_)
    have hab : sv.1.2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0, Expr.v1] at hNotRef; exact hNotRef.1
    refine potInv_bind_cka (m + ckaBucketPot sv) (by simp [ckaRevealC, Comp.queries]; omega) fun _ =>
      potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaBucketPot, esVpPot, esMk, Expr.eval])) fun _ _ =>
        potInv_ret trivial (by
          simp only [ckaBucketPot, esVpPot, esMk, esAbort, pair_eval, cAfterCorrE_st, esG,
            Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab, Bool.false_eq_true, ↓reduceIte]; rfl)

/-! ## Top-level query bounds -/

private theorem ckaRed_makesAtMostQueries
    (R : CostedReduction OO II
      (CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (ckaSMCodec KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool)
    (pot : R.σ.denote → ℕ) (hPot : ∀ s, pot s ≤ 2) (q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q)
    (hTot : R.totalQueries (fun _ => 1) (fun _ => 0) q = 2 * q)
    (hInitQ : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hStep : ∀ (m : ℕ) qv sv, PotOKInv P_cka (fun _ => True) (fun x => m + pot x.2)
      (R.handle.eval (.cons sv (.cons qv .nil))) (1 + m + pot sv))
    (hFinQ : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (R.eval (fun _ => A) ()).IsQueryBoundP (· matches .inr _) (min (2 * q) (q + 2)) := by
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) q :=
    hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl])
  refine (isQueryBoundP_min
    (by have hSyn := CostedReduction.queryBound_eval R P_cka (fun _ => 1) (fun _ => 0)
          (fun _ _ _ => Nat.le_refl 1) ckaIface_fwdU_zero (fun _ => A) q (fun _ => hA') ()
        rwa [hTot] at hSyn)
    (costedReduction_potOKInv_isQueryBoundP ckaIface_fwdU_zero R (fun _ => True) pot q 2 A hA'
      (potInv_comp_const ckaIface_fwdU_zero R.init (.cons () .nil) (q + 2) (q + 2)
        (fun as => by have := hPot as.2; omega) (by omega))
      (fun m qv sv _ => hStep m qv sv) hFinQ)).of_imp
    (fun x hx => by cases x <;> [cases hx; trivial])

theorem redCKAAuthProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    (((ckas! redCKAAuthProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 * q) (q + 2)) :=
  ckaRed_makesAtMostQueries _ (esVpPot ckaVpPot) ckaPotGen_le_two q A hA
    (by rw [redCKAAuthProg_totalQueries, Nat.mul_comm]) (by simp [redCKAAuthProg, Comp.queries])
    (fun m qv sv => implEC_vpPot_potOKInv (hooksCKAC_potOK B Δcka ⟨true, tL, t⟩).toEngine
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨true, tL, t⟩) (⟨true, tL, t⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m)
    (by simp [redCKAAuthProg, Comp.queries])

theorem redCKAAuthBucketProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    (((ckas! redCKAAuthBucketProg L B Δcka qep maxSkip tL).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 * q) (q + 2)) :=
  ckaRed_makesAtMostQueries _ ckaBucketPot (fun (s : ckaBucketEsTy.denote) => ckaPotGen_le_two s.1) q A hA
    (by simp [CostedReduction.totalQueries, redCKAAuthBucketProg, deliverEC, injectEC,
          vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksCKABucketC, Comp.queries, Nat.mul_comm])
    (by simp [redCKAAuthBucketProg, Comp.queries])
    (redCKAAuthBucketProg_handle_potOK L B Δcka qep maxSkip tL)
    (by simp [redCKAAuthBucketProg, Comp.queries])

theorem redCKAPrivProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    (((ckas! redCKAPrivProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 * q) (q + 2)) :=
  ckaRed_makesAtMostQueries _ (esVpPot ckaVpPot) ckaPotGen_le_two q A hA
    (by rw [redCKAPrivProg_totalQueries, Nat.mul_comm]) (by simp [redCKAPrivProg, Comp.queries])
    (fun m qv sv => implEC_vpPot_potOKInv (hooksCKAC_potOK B Δcka ⟨false, tL, t⟩).toEngine
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨false, tL, t⟩) (⟨false, tL, t⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m)
    (by simp [redCKAPrivProg, privOutC, Comp.queries])

theorem redCKAPrivUProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    (((ckas! redCKAPrivUProg L B Δcka qep maxSkip tL i).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 * q) (q + 2)) :=
  ckaRed_makesAtMostQueries _ (esVpPot ckaVpPot) ckaPotGen_le_two q A hA
    (by simp [CostedReduction.totalQueries, redCKAPrivUProg, privOutC, implEC, transmitEC, challEC,
          deliverEC, injectEC, corrEC, vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC,
          hooksCKAUC, ckaStartSendUC, Comp.queries, Nat.mul_comm])
    (by simp [redCKAPrivUProg, initCKAEStateC_queries, Comp.queries])
    (fun m qv sv => implEC_vpPot_potOKInv (hooksCKAUC_potOK B Δcka ⟨false, tL, i⟩).toEngine
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨false, tL, i⟩) (⟨false, tL, i⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m)
    (by simp [redCKAPrivUProg, privOutC, Comp.queries])

end CkaPotOK

end

end Computational.Proofs.ReductionDsl.SM.RedCKAPotOK
