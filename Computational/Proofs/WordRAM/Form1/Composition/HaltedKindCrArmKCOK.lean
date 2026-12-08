/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`CrArmKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
-- proof-setup: allow-public-import (`shpOf` in exported defs)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base

/-!
# Corr arm `KCOK` (`HaltedKindCrArmKCOK`, #66 GENERIC-KOK H3b)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCrArmKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open _root_.CryptoGames.SM (orE boolEq leN maxN otherE sendsInE pGet posSender maxOptE)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicSig atomicE2EOps e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK KCOK.ite
  kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.ret KCOK.bind
  KCOK.renComp KCOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf
  KEOK.pure_aExpr_cost_dep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (CrArmKCOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessPureHooks sessPureHooks_sound)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr liftE2EExpr_cost)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrCrArmC
  crCoreUnlifted runLiftedCrCore wk6Ren e2eTTop e2eR1T e2eR2T e2eR3T)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsWin e2eGsSt e2eCorrAllowedE
  e2eInWindowE e2eCorrOKE e2eAfterCorrAllowedE e2eLeakE e2eRecPos e2eRecComp e2eGsChall e2eGsTrans
  e2eGsMk e2eGsB e2eGsEpoch e2eGsIdx e2eGsTL e2eGsComp e2eGsMaxAcc e2eGsLeaks e2eGsCorrs smRCorrE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx liftVar)

section Core

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- The six-slot frame of the lifted corr core. -/
abbrev crCtx (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]

/-- Abstract environment of the core frame: symbolic `gsShpK k` on the two game-state copies,
exact shapes on every other (table-free) slot. -/
@[expose] def crEps6 (k : ℕ) (ρ6 : Env (crCtx ℓ Pt)) : AEnv (crCtx ℓ Pt) :=
  .cons () (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ6)))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ6))))
      (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl ρ6)))))
        (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl (envTl ρ6))))).2)
          (.cons (gsShpK ℓ Pt k,
              shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2)
            .nil)))))

/-- Pre of the core frame: both game-state copies have shape `gsShpK k`. -/
@[expose] def CrCorePre (k : ℕ) (ρ6 : Env (crCtx ℓ Pt)) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1

omit [DecidableEq Pt] [Zero Pt] in
theorem envSat_crEps6 (k : ℕ) (ρ6 : Env (crCtx ℓ Pt)) (h : CrCorePre k ρ6) :
    EnvSat (aEnc ℓ Pt) (crEps6 k ρ6) ρ6 := by
  match ρ6, h with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨h4, h5⟩ =>
    exact ⟨trivial, sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl,
      ⟨h4, sat_shpOf _ _ _ rfl⟩, ⟨h5, sat_shpOf _ _ _ rfl⟩, trivial⟩

local macro "cr_unfold_ops" : tactic =>
  `(tactic| simp only [ExprOps, liftE2EExpr, orE, boolEq, leN, maxN, otherE, sendsInE, pGet,
    posSender, maxOptE, e2eGsWin, e2eGsSt, e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE,
    e2eAfterCorrAllowedE, e2eLeakE, e2eRecPos, e2eRecComp, e2eGsChall, e2eGsTrans, e2eGsMk, e2eGsB,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, smRCorrE,
    Expr.v0, Expr.v1, and_self])

omit [DecidableEq Pt] [Zero Pt] in
private theorem kBind0 {Γ a b B} {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → b.denote → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {k : _root_.ReductionDsl.Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Qa 0)
    (hk : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      k (fun ρ' y => Q (envTl ρ') y) B) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind (.ret e) k) Q B :=
  KCOK.conseq (KCOK.bind (KCOK.ret he) hk) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))

/-- **Corr core `KCOK`.** The lifted `crCoreUnlifted q` under `CrCorePre k`. -/
theorem crCore_kcok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KCOK S ℓ w cap MP hWin qc Q_dom (CrCorePre k)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ _ => True) (27200 * (75 * q + 1000)) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KCOK.conseq (KCOK.bind (Bc := 0) (Qb := fun _ _ => True)
      (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .bool)).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1)
      (KCOK.ret (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨h4, _⟩ => h4))
      (KCOK.ite (Qb := fun _ _ => True) (Q := fun _ _ => True)
        (KEOK.pure_aExpr_cost_dep hWin 16000 0 3839 0 27200 (sessPureHooks ℓ Pt)
          (sessPureHooks_sound ℓ Pt hPt) (fun ρ => .cons (gsShpK ℓ Pt k, ()) (crEps6 k (envTl ρ)))
          _ ?pr ?er ?okr ?cwr le_rfl (fun _ _ _ _ => trivial))
        (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.ret (KEOK.pure_aExpr_cost_dep hWin 16000 0 3839 0 27200 (sessPureHooks ℓ Pt)
          (sessPureHooks_sound ℓ Pt hPt) (fun ρ => .cons (gsShpK ℓ Pt k, ()) (crEps6 k (envTl ρ)))
          _ ?pb ?eb ?okb ?cwb le_rfl (fun _ _ _ _ => trivial)))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) ?hB
  case pr | pb => cr_unfold_ops
  case cwr | cwb =>
    exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base.exprOps_pureifyExpr_of
      _ _ _ (by cr_unfold_ops)
  case er => intro | .cons _ ρ6, ⟨h, hg⟩, _ => exact ⟨⟨hg, trivial⟩, envSat_crEps6 k ρ6 h⟩
  case eb => intro | .cons _ ρ6, ⟨⟨h, hg⟩, _⟩, _ => exact ⟨⟨hg, trivial⟩, envSat_crEps6 k ρ6 h⟩
  case okr | okb =>
    intro ρ _ _
    dsimp only [orE, boolEq, leN, maxN, otherE, sendsInE, pGet, posSender, maxOptE, e2eGsWin,
      e2eGsSt, e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE, e2eAfterCorrAllowedE, e2eLeakE,
      e2eRecPos, e2eRecComp, e2eGsChall, e2eGsTrans, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx,
      e2eGsTL, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, smRCorrE, Expr.v0, Expr.v1]
    dsimp only [liftE2EExpr]
    dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr,
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl]
    dsimp only [aExpr, AEnv.get, crEps6, gsShpK, kindUniformShp, liftVar, liftTy]
    and_intros
    all_goals first | trivial | (simp only [Fits] at hFq ⊢; omega) |
      (simp only [AEnv.get, Shp.max, Fits, max_self] at hFq ⊢; omega)
  case hB =>
    rw [liftE2EExpr_cost, liftE2EExpr_cost]
    have hb0 : ReductionDsl.bits 0 = 1 := by decide
    have hb1 : ReductionDsl.bits 1 = 1 := by decide
    have hb2 : ReductionDsl.bits 2 = 2 := by decide
    have hb10 : ReductionDsl.bits 10 = 4 := by decide
    simp only [orE, boolEq, leN, maxN, otherE, sendsInE, pGet, posSender, maxOptE, e2eGsWin,
      e2eGsSt, e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE, e2eAfterCorrAllowedE, e2eLeakE,
      e2eRecPos, e2eRecComp, e2eGsChall, e2eGsTrans, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx,
      e2eGsTL, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, smRCorrE, Expr.v0, Expr.v1,
      Expr.cost, hb0, hb1, hb2, hb10, Nat.reduceAdd, (by decide : max 3 4 = 4)]
    omega

/-- `runLiftedCrCore`: the dummy-frame `ret` chain, then the `wk6Ren` transport of
`crCore_kcok`. -/
theorem runLiftedCrCore_kcok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt)}
    {crArgE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool} {B0 : ℕ}
    (hgs : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE crArgE)
      (fun _ x => Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1) B0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (runLiftedCrCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE crArgE)
      (fun _ _ => True) (B0 + 27200 * (75 * q + 1000)) := by
  unfold runLiftedCrCore
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1)
    (KCOK.ret hgs) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.le_refl _)
  refine kBind0 (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1) (KEOK.struct _ rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  refine kBind0 (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1) (KEOK.struct _ rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  refine kBind0 (Qa := fun _ _ => True) (KEOK.struct _ rfl fun _ _ => trivial) ?_
  refine kBind0 (Qa := fun _ _ => True) (KEOK.struct _ rfl fun _ _ => trivial) ?_
  refine kBind0 (Qa := fun _ _ => True) (KEOK.struct _ rfl fun _ _ => trivial) ?_
  refine kBind0 (Qa := fun _ _ => True) (KEOK.struct _ rfl fun _ _ => trivial) ?_
  refine KCOK.renComp wk6Ren (crCore_kcok k q hPt hFq) fun ρ' h hf => ?_
  match ρ', h, hf with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, hf =>
    exact ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), ⟨h3, h2⟩,
      ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, trivial⟩,
      HaltedKindDrRecvTailSem.get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

/-- **Corr arm `KCOK`** (under the plaintext-length bound `hPt`). -/
theorem crArmKCOK_of_hPt (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    CrArmKCOK S ℓ Pt MP w hWin cap qc Q_dom (fun _ q => 27200 * (75 * q + 1000)) := by
  intro k q _ _ hFq Γ P gsE shE argE Bin hin
  unfold haltedDrCrArmC
  refine KCOK.conseq (KCOK.bind (Qb := fun _ _ => True)
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) .bool)).denote) =>
      ArmShpIn ℓ k x.1 x.2.1)
    (KCOK.ret hin)
    (KCOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (runLiftedCrCore_kcok k q hPt hFq (B0 := 0) (KEOK.struct _ rfl fun | .cons _ _, ⟨_, hx⟩ => hx.1.1))
      (KCOK.ret (KEOK.struct (B := 0) _ rfl fun _ _ => trivial))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by dsimp only; omega)

end Core

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCrArmKCOK
