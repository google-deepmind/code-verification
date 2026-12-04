/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`haltedDrStepOps` in exported statements)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge

/-!
# Shared support walk of the halted DR step (`HaltedKindStepWalk`, #66 Track B)

Untrusted, proofs only. `stepGenC_KSuppNF_of_arms` reduces a `KSuppNF` triple of the concrete
halted DR step

  `haltedStepLocalSmGenC (haltedDrStepOps …) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep
     .v1 (.fst .v0) (.snd .v0)`

(the `stepC` call inside `kindHandleHalted`, context `stepCtx Γ'`) for an arbitrary post `R` and
answer predicate `A` to:

* `hInl`: the post on the `prep = inl` early-return value;
* `hTr` / `hCh` / `hTail`: one `KSuppNF` triple per DR arm (`trArmC` / `chArmC` / `recvTailC`),
  each under `StepArmPre P` (plus the arm's case tag) with a common arm post `QA`;
* `hFin`: from `QA`, the post on the final `ret` (answer `y.1`, `finish`, `listSet`).

The prefix (`top` tuple, lifted `prepLocalSmE2EE`, tracker `caseOpt`) and the final `ret` are
tabled-op free, so they are discharged by `KESuppNF.of_qFree`. `stepArmPre_cons` restates the
arm pre in cons form.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ops Sig Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy renExpr)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT
  prepLocalSmE2EE prepLocalSmOutTy prepLocalSmCtxTy finishLocalSmE2EE finishLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF KSuppNF.bind
  KSuppNF.caseSum_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl envHd_cons envTl_cons)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB exprOps_of_exprOpsB ExprOps.mono)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl e2eRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w}

/-- The atomic op set of the step. -/
abbrev KO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- The concrete step ops. -/
abbrev stOps (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- Step call context `(idx, sq) :: (σ, sess) :: Γ'` (= `AutoCompHaltedKindReachSem.stCtx`). -/
abbrev stepCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  .prod .nat (atomicSmQT ℓ Pt) :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ'

/-- The `top` tuple type `((σ, sess), (idx, sq))`. -/
abbrev topT (S : Setup) (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))

/-- The lifted `prep` output type. -/
abbrev prepOutAT (S : Setup) (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  liftTy (Pt := Pt) (prepLocalSmOutTy S ℓ)

/-- The `prep = inr` payload type `(gs, (sq, prepCtx))`. -/
abbrev activeT (S : Setup) (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (gsAtomicTy ℓ Pt) (.prod (atomicSmQT ℓ Pt) (liftTy (Pt := Pt) (prepLocalSmCtxTy S ℓ)))

/-- Arm output type `(ans, (gs', sh'))`. -/
abbrev stepOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (atomicSmRT ℓ Pt) (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))

/-- Step result type `(ans, (σ', sess'))`. -/
abbrev outT (S : Setup) (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (atomicSmRT ℓ Pt) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))

/-- Arm context `sh :: act :: prepOut :: top :: stepCtx Γ'`. -/
abbrev armCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  sessHTy ℓ Pt :: activeT S ℓ Pt :: prepOutAT S ℓ Pt :: topT S ℓ Pt :: stepCtx S ℓ Pt Γ'

/-- The session-instance bound `nInst` of the step. -/
abbrev nInstOf (S : Setup) (b : QueryBudget) (qSt : ℕ) : ℕ := min qSt (min b.q_total S.N_send_tot)

/-- `top := ((σ, sess), (idx, sq))`. -/
@[expose] def topE (Γ' : List (Ty (atomicSig ℓ Pt))) :
    Expr (KO ℓ MP) (stepCtx S ℓ Pt Γ') (topT S ℓ Pt) :=
  .pair .v1 (.pair (.fst .v0) (.snd .v0))

/-- The lifted `prepLocalSmE2EE` call on `((σ, sess), (idx, sq))`. -/
@[expose] def prepE (Γ' : List (Ty (atomicSig ℓ Pt))) (b : QueryBudget) (qSt : ℕ) :
    Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (prepOutAT S ℓ Pt) :=
  (stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) (nInstOf S b qSt) b.q_total b.q_total)
    (.pair (.fst (.fst .v0)) (.snd .v0))

/-- The tracker lookup `getOpt sess idx |>.getD initTrackZero`. -/
@[expose] def trackE (Γ' : List (Ty (atomicSig ℓ Pt))) (b : QueryBudget) (qSt : ℕ) :
    Expr (KO ℓ MP) (activeT S ℓ Pt :: prepOutAT S ℓ Pt :: topT S ℓ Pt :: stepCtx S ℓ Pt Γ')
      (sessHTy ℓ Pt) :=
  .caseOpt ((stOps ℓ MP).listGetOptE (nInstOf S b qSt) (.snd (.fst .v2)) (.fst (.snd .v2)))
    (stOps ℓ MP).initTrackZeroE .v0

/-- The `prep = inl` early-return value `(ans, (σ', sess))`. -/
@[expose] def inlRetE (Γ' : List (Ty (atomicSig ℓ Pt))) :
    Expr (KO ℓ MP)
      (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT
        CryptoVerification.E2E.Costed.GhostStT)
        (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)) ::
        prepOutAT S ℓ Pt :: topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (outT S ℓ Pt) :=
  .pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2)))

/-- The final `ret` value `(y.1, (finish …, listSet sess idx y.2.2))`. -/
@[expose] def finRetE (Γ' : List (Ty (atomicSig ℓ Pt))) (b : QueryBudget) (qSt : ℕ) :
    Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') (outT S ℓ Pt) :=
  .pair (.fst .v0)
    (.pair ((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) (nInstOf S b qSt))
        (.pair (.fst (.fst .v4))
          (.pair (.fst (.snd .v4))
            (.pair (.snd (.snd .v2))
              (.pair (.fst (.snd .v2))
                (.pair (.fst .v0) (.fst (.snd .v0))))))))
      ((stOps ℓ MP).listSetE (nInstOf S b qSt) (.snd (.fst .v4)) (.fst (.snd .v4))
        (.snd (.snd .v0))))

/-- The tracker-lookup context `act :: prepOut :: top :: stepCtx Γ'`. -/
abbrev trkCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  activeT S ℓ Pt :: prepOutAT S ℓ Pt :: topT S ℓ Pt :: stepCtx S ℓ Pt Γ'

/-- **Arm pre**: the env facts established by the step prefix, in the nested shape produced by
`KSuppNF.bind` / `KSuppNF.caseSum_pure` (see `stepArmPre_cons` for the cons form). The tracker
lookup `trackE` contains tabled ops (`initTrackZeroE`), so its value is only known through a
user-chosen support post `RT` (proved with `hTrack`; `RT := fun _ _ => True` always works). -/
@[expose] def StepArmPre {Γ' : List (Ty (atomicSig ℓ Pt))} (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (RT : Env (trkCtx S ℓ Pt Γ') → (sessHTy ℓ Pt).denote → Prop)
    (b : QueryBudget) (qSt : ℕ) (ρ4 : Env (armCtx S ℓ Pt Γ')) : Prop :=
  (((P (envTl (envTl (envTl (envTl ρ4)))) ∧
      envHd (envTl (envTl (envTl ρ4))) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl (envTl ρ4))))) ∧
    envHd (envTl (envTl ρ4)) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl (envTl ρ4)))) ∧
   envHd (envTl (envTl ρ4)) = .inr (envHd (envTl ρ4))) ∧
  RT (envTl ρ4) (envHd ρ4)

omit [BitCodec Pt] in
/-- Cons form of `StepArmPre`. -/
theorem stepArmPre_cons {Γ' : List (Ty (atomicSig ℓ Pt))} (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (RT : Env (trkCtx S ℓ Pt Γ') → (sessHTy ℓ Pt).denote → Prop) (b : QueryBudget) (qSt : ℕ) (sh : (sessHTy ℓ Pt).denote) (act : (activeT S ℓ Pt).denote)
    (po : (prepOutAT S ℓ Pt).denote) (top : (topT S ℓ Pt).denote) (ρ : Env (stepCtx S ℓ Pt Γ')) :
    StepArmPre (MP := MP) P RT b qSt (.cons sh (.cons act (.cons po (.cons top ρ)))) ↔
      P ρ ∧ top = (topE (MP := MP) Γ').eval ρ ∧
        po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ) ∧ po = .inr act ∧
        RT (.cons act (.cons po (.cons top ρ))) sh := by
  simp only [StepArmPre, envHd_cons, envTl_cons, and_assoc]

/-- The arm case tag `act.2.1` (the `sq` sum: `tr | (ch | recv)`). -/
@[expose] def tagE (Γ' : List (Ty (atomicSig ℓ Pt))) :
    Expr (KO ℓ MP) (armCtx S ℓ Pt Γ') (atomicSmQT ℓ Pt) :=
  .fst (.snd .v1)

/-! ### Tabled-op freedom of the step prefix / final `ret` -/

omit [BitCodec Pt] in
private theorem qFree_of_isPure {ιW : Type} (W : OracleSpec ιW) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      ExprOps IsPureE2EOp e → qFree (modelRawTbl ℓ Pt W MP) e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro h
      rcases o with (opPure | _) | _
      · dsimp only [qFree, modelRawTbl, e2eRawTbl]
        exact iha h.2
      all_goals exact nomatch h.1
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2]; rfl
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2.1, ihc h.2.2]; rfl

private theorem exprOps_renExpr' {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    ExprOps P (renExpr f e) ↔ ExprOps P e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih f
  | op _ _ ih => exact and_congr Iff.rfl (ih f)
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 => exact and_congr (ih1 f) (ih2 f)
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    exact and_congr (ih1 f) (ih2 _)
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 f))
  | caseOpt _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))
  | caseSum _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 _) (ih3 _))
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))

omit [BitCodec Pt] in
/-- `appLiftE f argE` is pure when `argE` is pure and `f` uses only left (pure) `e2eOps`. -/
private theorem isPure_appLiftE {a b' : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b')
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (hf : ExprOps IsInlE2EOp f) (ha : ExprOps IsPureE2EOp argE) :
    ExprOps IsPureE2EOp ((stOps ℓ MP).appLiftE f argE) :=
  ⟨ha, (exprOps_renExpr' _ _).2 (isPure_liftE2E _ hf)⟩

/-- Boolean "left (pure) `e2eOps` op" checker. -/
private def inlB : (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op → Bool
  | .inl _ => true
  | .inr _ => false

omit [BitCodec Pt] in
private theorem isInl_of_inlB {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (h : exprOpsB (inlB (MP := MP)) e = true) : ExprOps IsInlE2EOp e :=
  ExprOps.mono (fun o ho => by rcases o with o | o <;> simp_all [inlB, IsInlE2EOp]) e
    (exprOps_of_exprOpsB _ e h)

omit [BitCodec Pt] in
private theorem isInl_prepLocalSmE2EE (nInst q1 q2 : ℕ) :
    ExprOps IsInlE2EOp
      (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) nInst q1 q2) :=
  isInl_of_inlB _ (by rfl)

omit [BitCodec Pt] in
private theorem isInl_finishLocalSmE2EE (nInst : ℕ) :
    ExprOps IsInlE2EOp
      (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) nInst) :=
  isInl_of_inlB _ (by rfl)

omit [BitCodec Pt] in
private theorem qFree_topE (Γ' : List (Ty (atomicSig ℓ Pt))) :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (topE (S := S) (MP := MP) Γ') = true := rfl

omit [BitCodec Pt] in
private theorem qFree_prepE (Γ' : List (Ty (atomicSig ℓ Pt))) (b : QueryBudget) (qSt : ℕ) :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (prepE (S := S) (MP := MP) Γ' b qSt) = true :=
  qFree_of_isPure (keyIndSpec S) _
    (isPure_appLiftE _ _ (isInl_prepLocalSmE2EE _ _ _) (by constructor <;> trivial))

omit [BitCodec Pt] in
private theorem qFree_inlRetE (Γ' : List (Ty (atomicSig ℓ Pt))) :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (inlRetE (S := S) (MP := MP) Γ') = true := rfl

omit [BitCodec Pt] in
private theorem qFree_finRetE (Γ' : List (Ty (atomicSig ℓ Pt))) (b : QueryBudget) (qSt : ℕ) :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (finRetE (S := S) (MP := MP) Γ' b qSt) = true := by
  rfl

/-- The trivial tracker post `RT := fun _ _ => True` (default `hTrack`). -/
theorem trackE_KESuppNF_true {Γ' : List (Ty (atomicSig ℓ Pt))}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw)} (b : QueryBudget) (qSt : ℕ)
    (Q : Env (trkCtx S ℓ Pt Γ') → Prop) :
    KESuppNF S ℓ MP w hw A Q (trackE (MP := MP) Γ' b qSt) (fun _ _ => True) :=
  fun _ _ _ _ => trivial

/-- **Shared walk of the halted DR step.** `KSuppNF` of the concrete `stepC` from the `inl`
early-return post, three per-arm triples (common arm post `QA`) and the final-`ret` post. -/
theorem stepGenC_KSuppNF_of_arms {Γ' : List (Ty (atomicSig ℓ Pt))}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw)} (b : QueryBudget) (qSt qI qep : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (R : Env (stepCtx S ℓ Pt Γ') → (outT S ℓ Pt).denote → Prop)
    (RT : Env (trkCtx S ℓ Pt Γ') → (sessHTy ℓ Pt).denote → Prop)
    (QA : Env (armCtx S ℓ Pt Γ') → (stepOutT ℓ Pt).denote → Prop)
    (hInl : ∀ ans po top (ρ : Env (stepCtx S ℓ Pt Γ')), P ρ → top = (topE (MP := MP) Γ').eval ρ →
      po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ) → po = .inl ans →
      R ρ ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))))
    (hTrack : KESuppNF S ℓ MP w hw A
      (fun ρ3 => ((P (envTl (envTl (envTl ρ3))) ∧
          envHd (envTl (envTl ρ3)) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
        envHd (envTl ρ3) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl ρ3))) ∧
        envHd (envTl ρ3) = .inr (envHd ρ3))
      (trackE (MP := MP) Γ' b qSt) RT)
    (hTr : KSuppNF S ℓ MP w hw A
      (fun ρ5 => StepArmPre (MP := MP) P RT b qSt (envTl ρ5) ∧
        (tagE (MP := MP) Γ').eval (envTl ρ5) = .inl (envHd ρ5))
      ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qI (min qep (qI + 4))
        (.fst .v2) .v1 .v0)
      (fun ρ5 y => QA (envTl ρ5) y))
    (hCh : KSuppNF S ℓ MP w hw A
      (fun ρ6 => (StepArmPre (MP := MP) P RT b qSt (envTl (envTl ρ6)) ∧
          (tagE (MP := MP) Γ').eval (envTl (envTl ρ6)) = .inr (envHd (envTl ρ6))) ∧
        envHd (envTl ρ6) = .inl (envHd ρ6))
      ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qI (min qep (qI + 4))
        (.fst .v3) .v2 .v0)
      (fun ρ6 y => QA (envTl (envTl ρ6)) y))
    (hTail : KSuppNF S ℓ MP w hw A
      (fun ρ6 => (StepArmPre (MP := MP) P RT b qSt (envTl (envTl ρ6)) ∧
          (tagE (MP := MP) Γ').eval (envTl (envTl ρ6)) = .inr (envHd (envTl ρ6))) ∧
        envHd (envTl ρ6) = .inr (envHd ρ6))
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qI (min qep (qI + 4))
        (.fst .v3) .v2 .v0)
      (fun ρ6 y => QA (envTl (envTl ρ6)) y))
    (hFin : ∀ y (ρ4 : Env (armCtx S ℓ Pt Γ')), StepArmPre (MP := MP) P RT b qSt ρ4 → QA ρ4 y →
      R (envTl (envTl (envTl (envTl ρ4)))) ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4))) :
    KSuppNF S ℓ MP w hw A P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep
        (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
      R := by
  refine KSuppNF.bind (Ra := fun ρ y => y = (topE (MP := MP) Γ').eval ρ)
    (KESuppNF.of_qFree (qFree_topE Γ') fun _ _ => rfl) ?_
  refine KSuppNF.bind (Ra := fun ρ y => y = (prepE (MP := MP) Γ' b qSt).eval ρ)
    (KESuppNF.of_qFree (qFree_prepE Γ' b qSt) fun _ _ => rfl) ?_
  refine KSuppNF.caseSum_pure _ (by trivial) ?_ ?_
  · refine KESuppNF.of_qFree (qFree_inlRetE Γ') ?_
    intro ρ3 h
    rcases ρ3 with _ | ⟨ans, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩
    simp only [envHd_cons, envTl_cons] at h
    obtain ⟨⟨⟨hP, htop⟩, hpo⟩, htag⟩ := h
    exact hInl ans po top ρ hP htop hpo htag
  · refine KSuppNF.bind (Ra := RT) (hTrack.conseq (fun ρ h => by rcases ρ with _ | ⟨x, _ | ⟨y, ρ⟩⟩; exact h) fun _ _ _ h => h) ?_
    refine KSuppNF.bind (Ra := QA)
      ((KSuppNF.caseSum_pure (P := StepArmPre (MP := MP) P RT b qSt) _ (by trivial) hTr
        (KSuppNF.caseSum_pure _ (by trivial) (hCh.conseq (fun ρ h => by rcases ρ with _ | ⟨x, _ | ⟨y, ρ⟩⟩; exact h) fun _ _ _ h => h)
          (hTail.conseq (fun ρ h => by rcases ρ with _ | ⟨x, _ | ⟨y, ρ⟩⟩; exact h) fun _ _ _ h => h))).conseq ?_
        fun _ _ _ h => h) ?_
    · intro ρ4 h
      rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨⟨hP, htop⟩, hpo⟩, htag⟩, hsh⟩ := h
      exact (stepArmPre_cons P RT b qSt sh act po top ρ).2 ⟨hP, htop, hpo, htag, hsh⟩
    · refine KESuppNF.of_qFree (qFree_finRetE Γ' b qSt) ?_
      intro ρ5 h
      rcases ρ5 with _ | ⟨y, ρ4⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨h4, hQ⟩ := h
      rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h4
      obtain ⟨⟨⟨⟨hP, htop⟩, hpo⟩, htag⟩, hsh⟩ := h4
      exact hFin y _ ((stepArmPre_cons P RT b qSt sh act po top ρ).2 ⟨hP, htop, hpo, htag, hsh⟩) hQ

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
