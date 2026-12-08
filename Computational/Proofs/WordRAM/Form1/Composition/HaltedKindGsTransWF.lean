/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF`, `compKindAnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`GsTransWF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
-- proof-setup: allow-public-import (`drOO` in exported helper signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`DrSendWireHyp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
-- proof-setup: allow-public-import (`e2eGsTy`, `e2eEpMgmtE`, `e2eRecordE`, `e2eDeleteE`, `e2eAcceptE` in exported helper signatures)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
-- proof-setup: allow-public-import (`liftE2EExpr`, `liftE2ECoinComp` in exported helper signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`finishHaltedSendBodyC`, `sendJoinedTy`, `haltedDrTrArmC`, `haltedDrChArmC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
-- proof-setup: allow-public-import (`gsAtomicTy`, `haltedDrDlArmC`, `haltedDrIjArmC`, `haltedDrCrArmC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl

/-!
# `gs.trans` ciphertext bound across the halted DR arms (`HaltedKindGsTransWF`, #66 Track B)

Untrusted, proofs only. Proves that each of the five halted DR arms (`trArmGsTransWF`,
`chArmGsTransWF`, `dlArmGsTransWF`, `ijArmGsTransWF`, `crArmGsTransWF`) preserves `GsTransWF ℓ`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWF

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open _root_.CryptoGames.SM (otherE pGet posTy)
open ReductionDsl.OpQuery (qFree)
open ReductionDsl.OpQueryE2EBij (modelRawTbl)
open WordRAM.Compile.Interface (AnsPred)
open WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar renComp wk1Comp)
open E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE e2eDeleteE e2eEpMgmtE e2eGsB
  e2eGsEpoch e2eGsIdx e2eGsMk e2eGsSetWin e2eGsTrans e2eGsTy e2eLeakE e2eRecCt e2eRecMk e2eRecPos
  e2eRecTy e2eRecordE)
open E2E.Dsl.DrSessionSim (drDlArmC drIjArmC drCrArmC)
open E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open E2E.Dsl.HaltedDrSessionSimAux (appLiftC)
open E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrDlArmC haltedDrIjArmC haltedDrCrArmC
  dlCoreUnlifted ijCoreUnlifted crCoreUnlifted e2eDlArgT e2eTTop e2eR1T e2eR2T e2eR3T
  dummySmQE dummyR1E dummyR2E dummyR3E wk6Ren)
open E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrTrArmC haltedDrChArmC
  sendJoinedTy)
open E2E.Dsl.HaltedDrSessionSimStepsAux (drTrSendStageC drChSendStageC drSendStageCallC e2eTrInTy
  e2eChInTy e2eCoinsBadT e2eSendCallInTy)
open E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open CompQuerySer (compKindAnsPred)
open Inst1 (compKindIface hwPos)
open HaltedKindGsTransWFDef (GsTransWF)
open HaltedKindKSupp (KESuppNF KESuppNF.conseq KSuppNF KSuppNF.bind KSuppNF.conseq)
open HaltedKindKSuppCong (KESuppNF.caseOpt KESuppNF.ite KESuppNF.pair KSuppNF.caseOpt
  KSuppNF.ite KSuppNF.ret)
open HaltedKindKSuppExpr (KESuppNF.fst KESuppNF.mem KESuppNF.of_qFree KESuppNF.snd
  KESuppNF.some)
open HaltedKindKSuppLift (KSuppNF.appLiftC liftE2ECoinComp_wk1Comp)
open HaltedKindKSuppRen (KSuppNF.wk1Comp)
open HaltedKindDrRecvSem (drIe drOO env_get_succ env_get_zero eval_lift_letE_pair ite_some
  kePairL kePairR ksBindT ksCaseOptT ksIteT ksRetNone qFree_lift_noOp)
open HaltedKindDrSendSem (drSend_wire)
open HaltedKindDrTrFinishSem (DrSendWireHyp drSendStageCall_wire)
open HaltedKindDrRecvTailSem (runCore5_ksupp runCore6_ksupp)
open HaltedKindStepShpDl (KESuppNF.pair_reassoc)

section Helpers

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "AT" => Ty (atomicSig ℓ Pt)
set_option hygiene false in
local notation "EB" => CryptoVerification.E2E.Costed.B
set_option hygiene false in
local notation "EG" => CryptoVerification.E2E.Costed.GhostStT
set_option hygiene false in
local notation "EP" => CryptoVerification.E2E.Costed.PlainT
set_option hygiene false in
local notation "SMR" => _root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt)
  (_root_.ReductionDsl.GhostStT (ℓ := ℓ) (Pt := Pt))

private theorem foldr_filter_mem {α : Type} (p : α → List α → Bool) :
    ∀ ys : List α, ∀ z ∈ ys.foldr (fun x acc => if p x acc = true then x :: acc else acc) [], z ∈ ys
  | [] => fun _ h => nomatch h
  | x :: ys => by
    have ih := foldr_filter_mem p ys
    dsimp only [List.foldr]; split_ifs
    · exact fun z hz => (List.mem_cons.1 hz).elim (fun h => h ▸ List.mem_cons_self)
        (fun hz => List.mem_cons_of_mem x (ih z hz))
    · exact fun z hz => List.mem_cons_of_mem x (ih z hz)

omit [BitCodec Pt] in
private theorem gsTransWF_epMgmt {Γ : List (Ty (e2eSig ℓ))} (Δ qep : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p bad : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hs : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) s).eval ρ))
    (s1 : (gsAtomicTy ℓ Pt).denote)
    (h : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad)).eval ρ = some s1) :
    GsTransWF ℓ s1 := by
  unfold e2eEpMgmtE at h; rw [eval_lift_letE_pair] at h
  generalize (liftE2EExpr (Pt := Pt) s).eval ρ = s0 at hs h
  generalize (liftE2EExpr (Pt := Pt) (.pair p bad)).eval ρ = pb0 at h
  dsimp only [liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero] at h
  rcases ite_some h with h | h <;> rcases ite_some h with h | h
  · cases h
  · obtain rfl := Option.some.inj h.symm
    dsimp only [e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero]
    have hif : ∀ (c : Bool) (a b : (gsAtomicTy ℓ Pt).denote),
        GsTransWF ℓ a → GsTransWF ℓ b → GsTransWF ℓ (if c = true then a else b) := by
      intro c a b ha hb; cases c <;> assumption
    refine hif _ _ _ ?_ hs
    dsimp only [e2eLeakE, e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar,
      env_get_zero, env_get_succ]
    exact hs
  · cases h
  · obtain rfl := Option.some.inj h.symm; exact hs

omit [BitCodec Pt] in
private theorem gsTransWF_record {Γ : List (Ty (e2eSig ℓ))} (q Δ : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p : Expr (drOO ℓ MP) Γ .bool)
    (st' : Expr (drOO ℓ MP) Γ EG) (pos : Expr (drOO ℓ MP) Γ posTy)
    (msg : Expr (drOO ℓ MP) Γ EP) (ct : Expr (drOO ℓ MP) Γ (EB 32))
    (isChall : Expr (drOO ℓ MP) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) s).eval ρ))
    (hct : ((liftE2EExpr (Pt := Pt) ct).eval ρ).length ≤ 2 * ℓ + 130000) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ s p st' pos msg ct isChall)).eval ρ) := by
  unfold e2eRecordE
  dsimp only [e2eRecMk, e2eRecCt, e2eGsMk, e2eGsTrans, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr,
    liftVar, Expr.eval, Env.get]
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hct
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr; exact hs r0 (List.mem_of_mem_take hr0)

omit [BitCodec Pt] in
private theorem gsTransWF_accept (q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (stE : Expr (drOO ℓ MP) Γ EG) (posE : Expr (drOO ℓ MP) Γ posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ) := by
  unfold e2eAcceptE e2eDeleteE
  dsimp only [e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, liftVar, Env.get]
  exact fun r hr => hgs0 r (List.mem_of_mem_take (foldr_filter_mem _ _ r hr))

omit [BitCodec Pt] in
private theorem gsTransWF_setWin {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (wE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eGsSetWin sE wE)).eval ρ) := by
  unfold e2eGsSetWin
  dsimp only [e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero]
  exact hgs0

omit [BitCodec Pt] in
private theorem gsTransWF_afterCorr {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eAfterCorrAllowedE sE pE)).eval ρ) := by
  unfold e2eAfterCorrAllowedE e2eLeakE
  dsimp only [e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar,
    env_get_zero, env_get_succ]
  exact hgs0

private theorem finishHaltedSendBody_gsTransWF {hw : 0 < w}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw)} (q : ℕ) {Δctx : List AT}
    {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ →
      (∀ v, (envHd ρ).1 = some v → GsTransWF ℓ v.2.2) ∧ GsTransWF ℓ (envHd ρ).2.1) :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl)
    (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact (hPre _ hp.1).2)
    (ksBindT (ksIteT
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact (hPre _ hp.1).2)
      (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨v, _ | ⟨_, _⟩⟩⟩; exact (hPre _ hp.1).1 v hp.2.symm)))

private theorem sendArm_gsTransWF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)} (q : ℕ)
    {inRest : Ty (e2eSig ℓ)} {argRest : AT} {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (.prod .bool argRest))
    (inE : Expr KO (.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool argRest)) :: Γ)
      (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)))
    (hqIn : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) inE = true)
    (hinFst : ∀ ρ, (inE.eval ρ).1 = (envHd ρ).1)
    (stageC : Comp (drOO ℓ MP) (drIe ℓ) [.prod (e2eGsTy ℓ) inRest]
      (.opt (.prod CryptoVerification.E2E.Costed.BV512 (.prod (EB 32) (e2eGsTy ℓ)))))
    (hStage : KSuppNF S ℓ MP w hw A
      (fun (ρ : Env [liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)]) => GsTransWF ℓ (envHd ρ).1)
      (liftE2ECoinComp KI rfl stageC) (fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2))
    (hin : KESuppNF S ℓ MP w hw A P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w hw A P
      (.bind (.ret (.pair gsE (.pair shE argE)))
        (.bind (appLiftC KI rfl stageC inE)
          (.bind (.ret (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
              (encT := MP.sp.encT) KI q))))
      (fun _ y => GsTransWF ℓ y.2.1) := by
  refine KSuppNF.bind (KESuppNF.pair_reassoc argE hin) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2)
    (KSuppNF.appLiftC (Ra := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)).denote) =>
        GsTransWF ℓ x.1)
      (KESuppNF.of_qFree hqIn fun ρ hp => by
        cases ρ
        rw [hinFst]
        exact hp.2)
      (hStage.conseq (fun _ ⟨_, _, hx⟩ => hx) fun _ _ _ h => h) fun _ _ _ _ _ h => h) ?_
  refine KSuppNF.bind (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      (∀ v, j.1 = some v → GsTransWF ℓ v.2.2) ∧ GsTransWF ℓ j.2.1)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.2, hp.1.2⟩)
    (finishHaltedSendBody_gsTransWF q fun _ hp => hp.2)

private theorem sendStageTail_gsTransWF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (e2eGsTy ℓ :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → GsTransWF ℓ (envHd ρ))
    (argE : Expr (drOO ℓ MP) (e2eGsTy ℓ :: Γ) (e2eSendCallInTy ℓ))
    (pE : Expr (drOO ℓ MP) (.prod EG (EB 32) :: e2eSendCallInTy ℓ :: e2eGsTy ℓ :: Γ) .bool)
    (posE : Expr (drOO ℓ MP) _ posTy) (msgE : Expr (drOO ℓ MP) _ EP)
    (chE : Expr (drOO ℓ MP) _ .bool)
    (coinsE : Expr (drOO ℓ MP) _ CryptoVerification.E2E.Costed.BV512)
    (hqOut : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (.some (.pair coinsE (.pair (.snd .v0)
        (e2eRecordE q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE))))) = true) :
    KSuppNF S ℓ MP w hw A P
      (liftE2ECoinComp KI rfl (.bind (.ret argE) (.bind
        (wk1Comp (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
        (.ret (.some (.pair coinsE (.pair (.snd .v0)
          (e2eRecordE q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE))))))))
      (fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2) := by
  refine ksBindT (KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod EG (EB 32))).denote) =>
      y.2.length ≤ 2 * ℓ + 130000) ?_ ?_)
  · rw [liftE2ECoinComp_wk1Comp _ rfl]
    exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
      (fun _ _ => trivial) fun _ _ _ h => h
  · refine KESuppNF.of_qFree hqOut fun ρ hp v hv => ?_
    have hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.v2 : Expr (drOO ℓ MP) (.prod EG (EB 32) :: e2eSendCallInTy ℓ :: e2eGsTy ℓ :: Γ)
          (e2eGsTy ℓ))).eval ρ) := by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hP _ hp.1
    have hct : ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.snd (.v0 : Expr (drOO ℓ MP) (.prod EG (EB 32) :: e2eSendCallInTy ℓ :: e2eGsTy ℓ :: Γ) _))).eval
        ρ).length ≤ 2 * ℓ + 130000 := by
      cases ρ; exact hp.2
    obtain rfl := (Option.some.inj hv).symm
    exact gsTransWF_record q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE ρ hgs0 hct

end Helpers

section Arms

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
set_option hygiene false in
local notation "AT" => Ty (atomicSig ℓ Pt)
set_option hygiene false in
local notation "EB" => CryptoVerification.E2E.Costed.B
set_option hygiene false in
local notation "EG" => CryptoVerification.E2E.Costed.GhostStT
set_option hygiene false in
local notation "EP" => CryptoVerification.E2E.Costed.PlainT
set_option hygiene false in
local notation "SMR" => _root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt)
  (_root_.ReductionDsl.GhostStT (ℓ := ℓ) (Pt := Pt))

private theorem epMgmt_of_qFree {R : Ty (e2eSig ℓ)} (qep : ℕ) :
    KESuppNF S ℓ MP w (hwPos hWin) KA
      (fun ρ : Env (liftCtx (Pt := Pt) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) =>
        GsTransWF ℓ (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) (e2eEpMgmtE (O' := drOO ℓ MP)
        (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)])
        (2 + 1) qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)))
      (fun _ o => ∀ s1, o = some s1 → GsTransWF ℓ s1) :=
  KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp s1 h => by
    have hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.fst (.v1 : Expr (drOO ℓ MP) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)] _))).eval
        ρ) := by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp
    exact gsTransWF_epMgmt (MP := MP) (2 + 1) qep
      (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)])
      (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hgs0 s1 h

/-- **Transmit arm**: `haltedDrTrArmC` preserves `GsTransWF`. -/
theorem trArmGsTransWF (q qep : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.trArgAtomicTy ℓ Pt))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrTrArmC KI rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrTrArmC
  refine sendArm_gsTransWF q argE _ rfl (fun ρ => by cases ρ; rfl) _ ?_ hin
  unfold drTrSendStageC
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt (epMgmt_of_qFree (hWin := hWin) qep) ksRetNone ?_))
  dsimp only
  exact sendStageTail_gsTransWF (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w)
    (hw := hwPos hWin) (A := KA) (Γ := [e2eCoinsBadT ℓ, e2eTrInTy ℓ])
    (fun P e => @drSend_wire S ℓ Pt _ MP w ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ hWin cap _ P e)
    q (2 + 1) (fun ρ hp => by cases ρ; exact hp.2 _ rfl)
    (.pair .v0 (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.fst .v1))))
    (.fst (.snd .v4))
    (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
      (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
    (.fst (.snd (.snd .v4))) (.bool false) (.fst .v3) (qFree_lift_noOp _ rfl)

/-- **Challenge arm**: `haltedDrChArmC` preserves `GsTransWF`. -/
theorem chArmGsTransWF (q qep : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrChArmC KI rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrChArmC
  refine sendArm_gsTransWF q argE _ rfl (fun ρ => by cases ρ; rfl) _ ?_ hin
  unfold drChSendStageC
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt (epMgmt_of_qFree (hWin := hWin) qep) ksRetNone
    (ksIteT ksRetNone ?_)))
  dsimp only
  exact sendStageTail_gsTransWF (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w)
    (hw := hwPos hWin) (A := KA) (Γ := [e2eCoinsBadT ℓ, e2eChInTy ℓ])
    (fun P e => @drSend_wire S ℓ Pt _ MP w ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ hWin cap _ P e)
    q (2 + 1) (fun ρ hp => by cases ρ; exact hp.2 _ rfl)
    (.pair .v0 (.pair (.fst (.snd .v2)) (.pair (.ite (e2eGsB (.fst .v2))
      (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1))))
    (.fst (.snd .v4))
    (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
      (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
    (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd .v4))))
    (.bool true) (.fst .v3) (qFree_lift_noOp _ rfl)

/-- **Deliver arm**: `haltedDrDlArmC` preserves `GsTransWF`. -/
theorem dlArmGsTransWF (q : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (.prod .bool (_root_.ReductionDsl.B 32)))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrDlArmC KI rfl q gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrDlArmC
  refine KSuppNF.bind (KESuppNF.pair_reassoc argE hin) (ksBindT ?_)
  refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod SMR (gsAtomicTy ℓ Pt)).denote) => GsTransWF ℓ y.2)
    ?_ (kePairR (kePairL (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2)))
  refine runCore5_ksupp _ _ _
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2) ?_
  dsimp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2) ?_
  refine ksCaseOptT (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2) (ksBindT (ksBindT ?_))
  let Γd : List (Ty (e2eSig ℓ)) :=
    [.prod EG (.prod .nat (.prod .nat EP)), drRecvOutT ℓ, CryptoVerification.E2E.Costed.BV256,
      e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ,
      e2eTTop ℓ, e2eTTop ℓ]
  exact ksCaseOptT
    (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp => by
      have hhx : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γd) (.fst .v4)).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp.2
      exact gsTransWF_accept (MP := MP) q (Γ := Γd) (.fst .v4) (.fst (.snd .v4)) (.fst .v0)
        (e2eRecPos .v3) ρ hhx)

private theorem arm6_gsTransWF {argT : Ty (e2eSig ℓ)} {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (liftTy (Pt := Pt) argT))
    (core : Comp KO KI
      (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod SMR (gsAtomicTy ℓ Pt)))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1))
    (hCore : KSuppNF S ℓ MP w (hwPos hWin) KA
      (fun ρ6 : Env (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsTransWF ℓ (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      core (fun _ y => GsTransWF ℓ y.2)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (.bind (.ret (.pair gsE (.pair shE argE)))
        (.bind (.bind (.ret (.pair (.fst .v0) (.snd (.snd .v0))))
          (.bind (.ret (.pair (.fst .v0) (dummySmQE (ℓ := ℓ) (Pt := Pt))))
            (.bind (.ret .v0) (.bind (.ret (dummyR1E (ℓ := ℓ) (Pt := Pt)))
              (.bind (.ret (dummyR2E (ℓ := ℓ) (Pt := Pt)))
                (.bind (.ret (dummyR3E (ℓ := ℓ) (Pt := Pt)))
                  (.bind (.ret (.snd .v5)) (renComp wk6Ren core))))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.fst (.snd .v1)))))))
      (fun _ y => GsTransWF ℓ y.2.1) :=
  KSuppNF.bind (KESuppNF.pair_reassoc argE hin)
    (KSuppNF.bind (runCore6_ksupp (argT := argT) _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2) hCore)
      (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2))

/-- **Inject arm**: `haltedDrIjArmC` preserves `GsTransWF`. -/
theorem ijArmGsTransWF (q qep : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (.prod .bool (_root_.ReductionDsl.B 32)))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrIjArmC KI rfl q qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  refine arm6_gsTransWF (hWin := hWin) (argT := e2eDlArgT ℓ) argE _ hin ?_
  dsimp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2) (ksBindT (ksBindT ?_))
  let Γi : List (Ty (e2eSig ℓ)) :=
    [.prod EG (.prod .nat (.prod .nat EP)), drRecvOutT ℓ, CryptoVerification.E2E.Costed.BV256,
      .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ,
      e2eTTop ℓ, e2eTTop ℓ]
  refine ksCaseOptT
    (KESuppNF.of_qFree rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.2)
    (ksIteT
      (KESuppNF.of_qFree rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h.2)
      (ksIteT
        (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp => by
          have hhx : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v3)).eval ρ) := by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2
          exact gsTransWF_accept (MP := MP) q (Γ := Γi) (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
            (.pair (otherE (.fst (.snd .v3)))
              (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))) ρ hhx)
        (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp => by
          have hhx : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v3)).eval ρ) := by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2
          exact gsTransWF_setWin (MP := MP) (Γ := Γi) (.fst .v3) (.bool true) ρ hhx)))

/-- **Corr arm**: `haltedDrCrArmC` preserves `GsTransWF`. -/
theorem crArmGsTransWF (q : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ .bool)
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrCrArmC KI rfl q gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  refine arm6_gsTransWF (hWin := hWin) (argT := .bool) argE _ hin ?_
  dsimp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact h) ?_
  let Γc : List (Ty (e2eSig ℓ)) :=
    [.prod (e2eGsTy ℓ) .bool, .bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  exact ksIteT (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp => by
      have hhx : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γc) (.fst .v0)).eval ρ) := by
        cases ρ; exact hp.2
      exact gsTransWF_afterCorr (MP := MP) (Γ := Γc) (.fst .v0) (.snd .v0) ρ hhx)

end Arms

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWF
