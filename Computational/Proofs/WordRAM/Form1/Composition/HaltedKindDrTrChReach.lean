/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`compKindAnsPred` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`haltedDrTrArmC`, `haltedDrChArmC` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
-- proof-setup: allow-public-import (`GhostSnapWFW` in exported signatures)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
-- proof-setup: allow-public-import (`SessCl5` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
-- proof-setup: allow-public-import (`liftDrC`, `drOO` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`haltedDrStepOps` in exported signatures)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter

/-!
# KindReach facts for the DR transmit / challenge arms (`HaltedKindDrTrChReach`, P3b-2, `#66`)

Untrusted, proofs only. Proves `epMgmt_st`, `drChSendStage_wire`, `haltedDrTrStep_gs_cl5`, and
`haltedDrChStep_gs_cl5`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open _root_.CryptoGames.SM (pGet pSet posTy)
open ReductionDsl.OpQuery (qFree)
open ReductionDsl.OpQueryE2EBij (modelRawTbl)
open WordRAM.Compile.Interface (AnsPred)
open WordRAM.Session.Fig8LiftSOK (envHd envTl)
open WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar renComp wk1Comp)
open E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open E2E.Dsl.DrSessionSimBookkeeping (e2eEpMgmtE e2eGsB e2eGsEpoch e2eGsIdx e2eGsMk e2eGsSt
  e2eGsTy e2eLeakE e2eRecordE)
open E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC haltedDrChStepC
  haltedDrTrArmC sendJoinedTy)
open E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendStageCallC drTrSendStageC
  e2eChInTy e2eCoinsBadT e2eOracleSendCtx e2eSendCallInTy e2eTrInTy wkSend6Ren)
open E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open E2E.Dsl.HaltedDrSessionSim (mkHaltedDrStepOps)
open Inst1 (compKindIface hwPos)
open CompQuerySer (compKindAnsPred)
open HaltedKindKSupp (KESuppNF KESuppNF.and KESuppNF.conseq KESuppNF.true_post KSuppNF
  KSuppNF.and KSuppNF.bind KSuppNF.conseq KSuppNF.true_post)
open HaltedKindSimExpr (KindReach ghostSnapWFW_mono)
open HaltedKindDrRecvSem (drIe drOO env_get_succ env_get_zero ite_some kePairL kePairR ksBindT
  ksCaseOptT ksIteT ksRetNone liftDrC qFree_lift_noOp)
open HaltedKindKSuppExpr (KESuppNF.fst KESuppNF.letE KESuppNF.of_qFree KESuppNF.snd
  KESuppNF.some)
open HaltedKindKSuppCong (KESuppNF.caseOpt KESuppNF.ite KESuppNF.pair KSuppNF.caseOpt
  KSuppNF.ite KSuppNF.ret)
open HaltedKindKSuppLift (KSuppNF.appLiftC liftE2ECoinComp_renComp liftE2ECoinComp_wk1Comp)
open HaltedKindKSuppRen (KSuppNF.renComp KSuppNF.wk1Comp)
open HaltedKindDrSendSem (drSend_ghost drSend_wire)
open HaltedKindDrTrFinishSem (DrSendWireHyp SessCl5 drSendStageCall_wire drTrSendStage_wire
  finishHaltedSendBody_cl5 haltedDrTrArm_cl5')

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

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
local notation "EBV512" => CryptoVerification.E2E.Costed.BV512

/-- Both party ghosts of a (lifted) game state satisfy `GhostSnapWFW k`. -/
@[expose] def GsWFW (k : ℕ) (g : (gsAtomicTy ℓ Pt).denote) : Prop :=
  GhostSnapWFW k g.1.1 ∧ GhostSnapWFW k g.1.2

omit [BitCodec Pt] in
/-- Epoch management leaves the party ghost states unchanged. -/
theorem epMgmt_st {Γ : List (Ty (e2eSig ℓ))} (Δ qep : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p bad : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (s1 : (gsAtomicTy ℓ Pt).denote)
    (h : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad)).eval ρ = some s1) :
    s1.1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 := by
  unfold e2eEpMgmtE at h; dsimp only [liftE2EExpr, Expr.eval] at h
  rcases ite_some h with h | h <;> rcases ite_some h with h | h
  · cases h
  · obtain rfl := Option.some.inj h.symm
    dsimp only [e2eGsMk, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero]
    have hif : ∀ (c : Bool) (a b : (gsAtomicTy ℓ Pt).denote),
        a.1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 →
        b.1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 →
        (if c = true then a else b).1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 := by
      intro c a b ha hb; cases c <;> assumption
    refine hif _ _ _ ?_ rfl
    dsimp only [e2eLeakE, e2eGsMk, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar,
      env_get_zero, env_get_succ]
  · cases h
  · obtain rfl := Option.some.inj h.symm; rfl

private abbrev recTopTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (.prod EG (.prod posTy (.prod EP (.prod (EB 32) .bool)))))

private abbrev gsRestTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  match e2eGsTy ℓ with | .prod _ b => b | _ => .unit

omit [BitCodec Pt] in
private theorem record_gs {k : ℕ} {Γ : List (Ty (e2eSig ℓ))} (q Δ : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p : Expr (drOO ℓ MP) Γ .bool)
    (st' : Expr (drOO ℓ MP) Γ EG) (pos : Expr (drOO ℓ MP) Γ posTy)
    (msg : Expr (drOO ℓ MP) Γ EP) (ct2 : Expr (drOO ℓ MP) Γ (EB 32))
    (ch : Expr (drOO ℓ MP) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsWFW k ((liftE2EExpr (Pt := Pt) s).eval ρ))
    (hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) st').eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ s p st' pos msg ct2 ch)).eval ρ) := by
  have hshape : ∃ (T : Expr (drOO ℓ MP) Γ (.prod posTy (.prod EP (.prod (EB 32) .bool))))
      (Y : Expr (drOO ℓ MP) (recTopTy ℓ :: Γ) (.prod .bool .bool))
      (R : Expr (drOO ℓ MP) (.prod .bool .bool :: recTopTy ℓ :: Γ) (gsRestTy ℓ)),
      e2eRecordE q Δ s p st' pos msg ct2 ch =
        .letE (.pair s (.pair p (.pair st' T)))
          (.letE Y (.pair (pSet (.fst (.fst .v1)) (.fst (.snd .v1))
            (.fst (.snd (.snd .v1)))) R)) := ⟨_, _, _, rfl⟩
  obtain ⟨T, Y, R, h⟩ := hshape; rw [h]
  dsimp only [liftE2EExpr, pSet, Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero,
    env_get_succ, GsWFW]
  cases (liftE2EExpr (Pt := Pt) p).eval ρ
  · exact ⟨hst, ghostSnapWFW_mono (Nat.le_succ k) hs.2⟩
  · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hs.1, hst⟩

section Stage

variable {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KS" => KSuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "KES" => KESuppNF S ℓ MP w hw A

private theorem drSendStageCall_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) :
    KS (fun (ρ : Env (liftCtx (Pt := Pt) [e2eSendCallInTy ℓ])) => GsWFW k (envHd ρ).1)
      (liftE2ECoinComp KI rfl (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  unfold drSendStageCallC
  refine ksBindT (ksBindT (ksBindT (ksBindT (ksBindT
    (KSuppNF.bind (Ra := fun _ (g : (gsAtomicTy ℓ Pt).denote) => GsWFW k g)
      (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩; exact hp) ?_)))))
  rw [liftE2ECoinComp_renComp _ rfl _ wkSend6Ren wkSend6Ren fun v => by
    rcases v with _ | _ | _ | _ | _ | _ | v <;> first | rfl | nomatch v]
  refine KSuppNF.renComp wkSend6Ren (P := fun ρ6 => GsWFW k (envHd ρ6))
    (R := fun _ (y : (liftTy (Pt := Pt) (.prod EG (EB 32))).denote) => GhostSnapWFW (k + 1) y.1)
    (drSend_ghost (Γ := e2eOracleSendCtx ℓ) hk _ (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨c, _⟩⟩⟩
      dsimp only [pGet, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, Expr.v2, liftVar,
        env_get_zero, env_get_succ]
      by_cases hc : c.2.1 = true <;> simp only [hc, ↓reduceIte]
      · exact hp.2
      · exact hp.1)) fun ρ' hp => ?_
  rcases ρ' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _⟩⟩⟩⟩⟩⟩
  exact ⟨.cons a (.cons b (.cons c (.cons d (.cons e (.cons f .nil))))), hp.2,
    (fun {_} v => by rcases v with _ | _ | _ | _ | _ | _ | v <;> first | rfl | nomatch v),
    fun _ h => h⟩

private theorem drSendStage_tail_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q Δ : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) (e2eGsTy ℓ :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → GsWFW k (envHd ρ))
    (argE : Expr (drOO ℓ MP) (e2eGsTy ℓ :: Γ) (e2eSendCallInTy ℓ))
    (hqArg : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) argE) = true)
    (harg : ∀ ρ, P ρ → ((liftE2EExpr (Pt := Pt) argE).eval ρ).1 = envHd ρ)
    (pE : Expr (drOO ℓ MP) (.prod EG (EB 32) :: e2eSendCallInTy ℓ :: e2eGsTy ℓ :: Γ) .bool)
    (posE : Expr (drOO ℓ MP) _ posTy) (msgE : Expr (drOO ℓ MP) _ EP)
    (chE : Expr (drOO ℓ MP) _ .bool) (coinsE : Expr (drOO ℓ MP) _ EBV512)
    (hqOut : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (.some (.pair coinsE (.pair (.snd .v0)
        (e2eRecordE q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE))))) = true) :
    KS P (liftE2ECoinComp KI rfl (.bind (.ret argE)
      (.bind (wk1Comp (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
        (.ret (.some (.pair coinsE (.pair (.snd .v0)
          (e2eRecordE q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE))))))))
      (fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2) := by
  refine KSuppNF.bind (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eSendCallInTy ℓ)).denote) => GsWFW k x.1)
    (KESuppNF.of_qFree hqArg fun ρ hp => by rw [harg ρ hp]; exact hP ρ hp) ?_
  refine KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod EG (EB 32))).denote) =>
      GhostSnapWFW (k + 1) y.1) ?_
    (KESuppNF.of_qFree hqOut fun ρ hp v hv => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      obtain rfl := (Option.some.inj hv).symm
      exact record_gs _ _ _ _ _ _ _ _ _ _ (hP _ hp.1.1) hp.2)
  rw [liftE2ECoinComp_wk1Comp _ rfl]
  exact (KSuppNF.wk1Comp (drSendStageCall_ghost hk)).conseq
    (fun ρ hp => by cases ρ; exact hp.2) (fun _ _ _ h => h)

private theorem finishHaltedSendBody_gs {k q : ℕ} {Δctx : List AT}
    {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → GsWFW k (envHd ρ).2.1 ∧ ∀ v, (envHd ρ).1 = some v → GsWFW k v.2.2) :
    KS Pre (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => GsWFW k y.2.1) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl)
    (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact (hPre _ hp.1).1)
    (ksBindT (ksIteT
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact (hPre _ hp.1).1)
      (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨v, _ | ⟨_, _⟩⟩⟩; exact (hPre _ hp.1).2 v hp.2.symm)))

private theorem haltedSendArm_ghost {k : ℕ} (q : ℕ) {inRest : Ty (e2eSig ℓ)} {argRest : AT}
    {Γ : List AT} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool argRest))
    (inE : Expr KO (.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool argRest)) :: Γ)
      (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)))
    (hqIn : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) inE = true)
    (hinFst : ∀ ρ, (inE.eval ρ).1 = (envHd ρ).1)
    (stageC : Comp (drOO ℓ MP) (drIe ℓ) [.prod (e2eGsTy ℓ) inRest]
      (.opt (.prod EBV512 (.prod (EB 32) (e2eGsTy ℓ)))))
    (hStage : KS (fun (ρ : Env [liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)]) => GsWFW k (envHd ρ).1)
      (liftE2ECoinComp KI rfl stageC) (fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2))
    (hgs : KES Pre gsE (fun _ g => GsWFW k g)) :
    KS Pre (.bind (.ret (.pair gsE (.pair shE argE)))
      (.bind (appLiftC KI rfl stageC inE)
        (.bind (.ret (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
          (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
            (encT := MP.sp.encT) KI q))))
      (fun _ y => GsWFW (k + 1) y.2.1) := by
  refine KSuppNF.bind (kePairL hgs) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2)
    (KSuppNF.appLiftC (Ra := fun _ (z : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)).denote) => GsWFW k z.1)
      (KESuppNF.of_qFree hqIn fun ρ hp => by
        cases ρ
        rw [hinFst]
        exact hp.2)
      (hStage.conseq (fun _ ⟨_, _, h⟩ => h) fun _ _ _ h => h) (fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      GsWFW (k + 1) j.2.1 ∧ ∀ v, j.1 = some v → GsWFW (k + 1) v.2.2)
    (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
      exact ⟨⟨ghostSnapWFW_mono (Nat.le_succ k) hp.1.2.1, ghostSnapWFW_mono (Nat.le_succ k) hp.1.2.2⟩, hp.2⟩)
    (finishHaltedSendBody_gs (q := q) fun ρ hp => by cases ρ; exact hp.2)

/-- **Wire bound of the lifted `drChSendStageC`** (as `drTrSendStage_wire`). -/
theorem drChSendStage_wire (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep : ℕ)
    {P : Env _ → Prop} :
    KS P (liftE2ECoinComp KI rfl (drChSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000) := by
  unfold drChSendStageC
  refine ksIteT ksRetNone (ksBindT (ksCaseOptT ksRetNone (ksIteT ksRetNone (ksBindT ?_))))
  refine KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod EG (EB 32))).denote) =>
      y.2.length ≤ 2 * ℓ + 130000) ?_
    (KESuppNF.of_qFree rfl fun ρ hp v hv => by
      cases ρ
      cases hv
      exact hp.2)
  rw [liftE2ECoinComp_wk1Comp _ rfl]
  exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
    (fun _ _ => trivial) (fun _ _ _ h => h)

private theorem epMgmt_gsWFW {R : Ty (e2eSig ℓ)} (k qep : ℕ) :
    KES (fun ρ : Env (liftCtx (Pt := Pt) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) =>
        GsWFW k (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) (e2eEpMgmtE (O' := drOO ℓ MP)
        (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)])
        (2 + 1) qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)))
      (fun _ o => ∀ s1, o = some s1 → GsWFW k s1) :=
  KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp s1 h => by
    rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
    have hst := epMgmt_st (2 + 1) qep _ _ _ _ _ h
    unfold GsWFW
    rw [hst]
    exact hp

end Stage

/-- **Combined `transmit` arm triple** in the `hTr` shape of `stepGenC_KSuppNF_of_arms`. -/
theorem haltedDrTrStep_gs_cl5 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {k : ℕ}
    (hk : k + 1 ≤ 2 ^ 144) (q qep : ℕ) {Γ : List AT} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (trArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.opt _root_.ReductionDsl.BV512))))
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre gsE
      (fun _ g => GsWFW k g))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre shE
      (fun _ sh => SessCl5 sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      ((haltedDrStepOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).trArmC KI rfl q qep
        gsE shE trArg)
      (fun _ y => GsWFW (k + 1) y.2.1 ∧ SessCl5 y.2.2) := by
  refine KSuppNF.and ?_ (haltedDrTrArm_cl5' hWin rfl q (2 + 1) qep gsE shE trArg hsh)
  refine haltedSendArm_ghost q gsE shE trArg _ rfl (fun ρ => by cases ρ; rfl) _ ?_ hgs
  unfold drTrSendStageC
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt (epMgmt_gsWFW k qep) ksRetNone ?_))
  dsimp only
  exact drSendStage_tail_ghost (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w)
    (hw := hwPos hWin) (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
    (Γ := [e2eCoinsBadT ℓ, e2eTrInTy ℓ]) hk q (2 + 1) (fun ρ hp => by cases ρ; exact hp.2 _ rfl)
    (.pair .v0 (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.fst .v1))))
    rfl (fun ρ _ => by cases ρ; rfl) (.fst (.snd .v4))
    (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
      (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
    (.fst (.snd (.snd .v4))) (.bool false) (.fst .v3) (qFree_lift_noOp _ rfl)

/-- **Combined `chall` arm triple** in the `hCh` shape of `stepGenC_KSuppNF_of_arms`. -/
theorem haltedDrChStep_gs_cl5 [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {k : ℕ}
    (hk : k + 1 ≤ 2 ^ 144) (q qep : ℕ) {Γ : List AT} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (chArg : Expr KO Γ (.prod .bool (.prod _root_.ReductionDsl.PlainT
      (.prod _root_.ReductionDsl.PlainT (.opt _root_.ReductionDsl.BV512)))))
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre gsE
      (fun _ g => GsWFW k g))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre shE
      (fun _ sh => SessCl5 sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      ((haltedDrStepOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).chArmC KI rfl q qep
        gsE shE chArg)
      (fun _ y => GsWFW (k + 1) y.2.1 ∧ SessCl5 y.2.2) := by
  refine KSuppNF.and ?_ ?_
  · refine haltedSendArm_ghost q gsE shE chArg _ rfl (fun ρ => by cases ρ; rfl) _ ?_ hgs
    unfold drChSendStageC
    refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt (epMgmt_gsWFW k qep) ksRetNone
      (ksIteT ksRetNone ?_)))
    dsimp only
    exact drSendStage_tail_ghost (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w)
      (hw := hwPos hWin) (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := [e2eCoinsBadT ℓ, e2eChInTy ℓ]) hk q (2 + 1) (fun ρ hp => by cases ρ; exact hp.2 _ rfl)
      (.pair .v0 (.pair (.fst (.snd .v2)) (.pair (.ite (e2eGsB (.fst .v2))
        (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1))))
      rfl (fun ρ _ => by cases ρ; rfl) (.fst (.snd .v4))
      (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
        (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
      (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd .v4))))
      (.bool true) (.fst .v3) (qFree_lift_noOp _ rfl)
  · dsimp only [haltedDrStepOps, mkHaltedDrStepOps]
    unfold haltedDrChStepC haltedDrChArmC
    refine KSuppNF.bind (kePairR (kePairL hsh)) ?_
    refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000)
      (KSuppNF.appLiftC (Ra := fun _ _ => True) (KSuppNF.true_post _)
        (drChSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep)
        fun _ _ _ _ _ h => h) ?_
    refine KSuppNF.bind (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
        SessCl5 j.2.2.1 ∧ ∀ v, j.1 = some v → v.2.1.length ≤ 2 * ℓ + 130000)
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.2, hp.2⟩)
      (finishHaltedSendBody_cl5 hWin q fun ρ hp => by cases ρ; exact hp.2)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach
