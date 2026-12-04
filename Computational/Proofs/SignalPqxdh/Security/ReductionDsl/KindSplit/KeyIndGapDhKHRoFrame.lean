/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec -- proof-setup: allow-public-import

/-!
# Frame Lemma for the Shadow-Indexed Gap-DH RO Handler (E8 lane A1)

`roParsedShadowAtomicC gl f` never reads the base `keyIndStateTy` of its simulator state: the base
is only copied through `smUpd` (which rewrites `fgL`/`raw`/`log`). Hence lifting the base by
`liftSt P` commutes with the handler, exactly, for every atomic lift `gl`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRoFrame

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Bytes)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT simTy keyIndStateTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy embedVal projVal mapExpr compRename
  compRename_eval AtomicIface exprRename exprRename_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlSearchB192C avlInsertAtPathC avlRootE avlShapeE avlKvE aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec (
  avlInsertAtPathC_eval_congr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (emptyVarRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  runAt2_eval runAt3_eval runAt4_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  GdhAtomicLift KeyIndKFuels simShadowAtomicTy fgShadowAtomicTy roPosPackTy runAt1 ren1 sampleDrKey96LiftC
  rawMissRespSimE roHitRespSimE parsedMissRespSimE roRawFallbackShadowAtomicC
  roParsedPostPosShadowAtomicC roParsedShadowAtomicC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (liftSt)

variable (P : Primitives)

/-- `liftSt P` on the base of an embedded simulator state, componentwise. -/
@[expose] def liftSmA (m : (embedTy simTy).denote) : (embedTy simTy).denote :=
  (embedVal keyIndStateTy (liftSt P (projVal keyIndStateTy m.1)), m.2)

/-- `liftSmA` on the simulator half of a shadow state. -/
@[expose] def liftSh (s : simShadowAtomicTy.denote) : simShadowAtomicTy.denote :=
  (liftSmA P s.1, s.2)

/-! ## Environment normalization -/

section Norm

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

theorem runAt1_eval' {Γ : List (Ty pqAtomicSig)} {A R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (c : Comp pqAtomicOps I [A] R) (env : Env Γ) :
    (runAt1 aE c).eval env = c.eval (.cons (aE.eval env) .nil) := by
  simp only [runAt1, Comp.eval, pure_bind]
  exact compRename_eval c ren1 (.cons (aE.eval env) .nil) (.cons (aE.eval env) env)
    (fun {a} x => by cases x with | zero => rfl | succ y => nomatch y)

theorem avlSearchB192C_eval_nil (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ
      (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy
        (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) (ρ : Env Γ) :
    (avlSearchB192C (I := I) cap tblE keyE).eval ρ =
      (avlSearchB192C (I := I) cap (.var .zero) (.var (.succ .zero))).eval
        (.cons (tblE.eval ρ) (.cons (keyE.eval ρ) .nil)) := by
  simp only [avlSearchB192C, Comp.eval, Expr.eval, pure_bind, Env.get,
    Expr.v0, Expr.v1, Expr.v2, avlRootE, avlShapeE, avlKvE, aop]

theorem sampleDrKey96LiftC_eval_nil {A : AtomicIface T} (gl : GdhAtomicLift A)
    {Γ : List (Ty pqAtomicSig)} (env : Env Γ) :
    (sampleDrKey96LiftC gl).eval env = (sampleDrKey96LiftC gl (Γ := [])).eval .nil := by
  unfold sampleDrKey96LiftC
  rw [compRename_eval _ emptyVarRen .nil env (fun {a} x => nomatch x),
    compRename_eval _ emptyVarRen .nil .nil (fun {a} x => nomatch x)]

end Norm

/-! ## Response expressions commute with the lift -/

theorem rawMiss_lift (dk : _) (m : (embedTy simTy).denote) (sec : _) :
    (mapExpr rawMissRespSimE).eval (.cons dk (.cons (liftSmA P m) (.cons sec .nil))) =
      (((mapExpr rawMissRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).1,
        liftSmA P ((mapExpr rawMissRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).2) :=
  rfl

theorem roHit_lift (dk : _) (m : (embedTy simTy).denote) (sec : _) :
    (mapExpr roHitRespSimE).eval (.cons dk (.cons (liftSmA P m) (.cons sec .nil))) =
      (((mapExpr roHitRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).1,
        liftSmA P ((mapExpr roHitRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).2) :=
  rfl

theorem parsedMiss_lift (dk pk : _) (m : (embedTy simTy).denote) (sec : _) :
    (mapExpr parsedMissRespSimE).eval
        (.cons dk (.cons pk (.cons (liftSmA P m) (.cons sec .nil)))) =
      (((mapExpr parsedMissRespSimE).eval (.cons dk (.cons pk (.cons m (.cons sec .nil))))).1,
        liftSmA P ((mapExpr parsedMissRespSimE).eval
          (.cons dk (.cons pk (.cons m (.cons sec .nil))))).2) :=
  rfl

/-! ## The handler legs -/

section Legs

variable {ι : Type} {T : OracleSpec ι} {A : AtomicIface T} (gl : GdhAtomicLift A) (f : KeyIndKFuels)

section Gen

variable (L : (embedTy simTy).denote → (embedTy simTy).denote)
  (hRaw : ∀ dk m sec, (mapExpr rawMissRespSimE).eval (.cons dk (.cons (L m) (.cons sec .nil))) =
    (((mapExpr rawMissRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).1,
      L ((mapExpr rawMissRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).2))
  (hHit : ∀ dk m sec, (mapExpr roHitRespSimE).eval (.cons dk (.cons (L m) (.cons sec .nil))) =
    (((mapExpr roHitRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).1,
      L ((mapExpr roHitRespSimE).eval (.cons dk (.cons m (.cons sec .nil)))).2))
  (hPM : ∀ dk pk m sec, (mapExpr parsedMissRespSimE).eval
      (.cons dk (.cons pk (.cons (L m) (.cons sec .nil)))) =
    (((mapExpr parsedMissRespSimE).eval (.cons dk (.cons pk (.cons m (.cons sec .nil))))).1,
      L ((mapExpr parsedMissRespSimE).eval (.cons dk (.cons pk (.cons m (.cons sec .nil))))).2))

include hRaw hHit in
theorem roRawFallback_liftG (m : (embedTy simTy).denote) (rest : fgShadowAtomicTy.denote)
    (sec : (PB 192).denote) :
    (roRawFallbackShadowAtomicC gl f).eval (.cons ((L m, rest) : simShadowAtomicTy.denote) (.cons sec .nil)) =
      Prod.map id (fun s : simShadowAtomicTy.denote => (L s.1, s.2)) <$>
        (roRawFallbackShadowAtomicC gl f).eval (.cons ((m, rest) : simShadowAtomicTy.denote) (.cons sec .nil)) := by
  rcases rest with ⟨fgS, cnt, roT, rawT⟩
  unfold roRawFallbackShadowAtomicC
  rw [Comp.eval, Comp.eval]
  conv_lhs => rw [avlSearchB192C_eval_nil]
  conv_rhs => rw [avlSearchB192C_eval_nil]
  rw [map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | hit, path⟩
  · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, Expr.v3, runAt3_eval]
    conv_lhs => rw [sampleDrKey96LiftC_eval_nil gl]
    conv_rhs => rw [sampleDrKey96LiftC_eval_nil gl]
    rw [map_bind]
    refine bind_congr fun dk => ?_
    conv_lhs => rw [avlInsertAtPathC_eval_congr]
    conv_rhs => rw [avlInsertAtPathC_eval_congr]
    simp only [Expr.eval, Env.get, map_bind]
    refine bind_congr fun t => ?_
    simp only [pure_bind, map_pure, hRaw, Prod.map, id]
  · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v2, Expr.v3, runAt3_eval, pure_bind,
      map_pure, hHit, Prod.map, id]

include hHit hPM in
theorem roParsedPostPos_liftG (pack : (embedTy roPosPackTy).denote) (m : (embedTy simTy).denote)
    (rest : fgShadowAtomicTy.denote) (sec : (PB 192).denote) :
    (roParsedPostPosShadowAtomicC gl f).eval
        (.cons pack (.cons ((L m, rest) : simShadowAtomicTy.denote) (.cons sec .nil))) =
      Prod.map id (fun s : simShadowAtomicTy.denote => (L s.1, s.2)) <$>
        (roParsedPostPosShadowAtomicC gl f).eval
          (.cons pack (.cons ((m, rest) : simShadowAtomicTy.denote) (.cons sec .nil))) := by
  rcases rest with ⟨fgS, cnt, roT, rawT⟩
  unfold roParsedPostPosShadowAtomicC
  rw [Comp.eval, Comp.eval]
  conv_lhs => rw [avlSearchB192C_eval_nil]
  conv_rhs => rw [avlSearchB192C_eval_nil]
  rw [map_bind]
  refine bind_congr fun r => ?_
  simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, runAt3_eval, map_bind]
  refine bind_congr fun sc => ?_
  rcases sc with _ | scHit
  · rcases r with ⟨_ | hit, path⟩
    · simp only [Comp.eval, Expr.eval, Env.get, runAt4_eval]
      conv_lhs => rw [sampleDrKey96LiftC_eval_nil gl]
      conv_rhs => rw [sampleDrKey96LiftC_eval_nil gl]
      rw [map_bind]
      refine bind_congr fun dk => ?_
      conv_lhs => rw [avlInsertAtPathC_eval_congr]
      conv_rhs => rw [avlInsertAtPathC_eval_congr]
      simp only [Expr.eval, Env.get, map_bind]
      refine bind_congr fun t => ?_
      simp only [pure_bind, map_pure, hPM, Prod.map, id]
    · simp only [pure_bind, map_pure, hHit, Prod.map, id]
  · simp only [pure_bind, map_pure, hHit, Prod.map, id]
    rw [exprRename_eval _ (fun {_} => ren1) (.cons scHit .nil) _
        (fun v => by cases v with | zero => rfl | succ v' => nomatch v'),
      exprRename_eval _ (fun {_} => ren1) (.cons scHit .nil) _
        (fun v => by cases v with | zero => rfl | succ v' => nomatch v')]

end Gen

theorem roRawFallback_lift (sK : simShadowAtomicTy.denote) (sec : (PB 192).denote) :
    (roRawFallbackShadowAtomicC gl f).eval (.cons (liftSh P sK) (.cons sec .nil)) =
      Prod.map id (liftSh P) <$>
        (roRawFallbackShadowAtomicC gl f).eval (.cons sK (.cons sec .nil)) := by
  rcases sK with ⟨m, rest⟩
  exact roRawFallback_liftG gl f (liftSmA P) (rawMiss_lift P) (roHit_lift P) m rest sec

theorem roParsedPostPos_lift (pack : _) (sK : simShadowAtomicTy.denote) (sec : (PB 192).denote) :
    (roParsedPostPosShadowAtomicC gl f).eval (.cons pack (.cons (liftSh P sK) (.cons sec .nil))) =
      Prod.map id (liftSh P) <$>
        (roParsedPostPosShadowAtomicC gl f).eval (.cons pack (.cons sK (.cons sec .nil))) := by
  rcases sK with ⟨m, rest⟩
  exact roParsedPostPos_liftG gl f (liftSmA P) (roHit_lift P) (parsedMiss_lift P) pack m rest sec

/-- **RO frame lemma.** -/
theorem roParsedShadowAtomicC_lift (sK : simShadowAtomicTy.denote) (sec : (PB 192).denote) :
    (roParsedShadowAtomicC gl f).eval (.cons (liftSh P sK) (.cons sec .nil)) =
      Prod.map id (liftSh P) <$>
        (roParsedShadowAtomicC gl f).eval (.cons sK (.cons sec .nil)) := by
  simp only [roParsedShadowAtomicC, Comp.eval]
  have hc : ∀ (e : Expr pqAtomicOps [simShadowAtomicTy, PB 192] .bool),
      (∀ s s' : simShadowAtomicTy.denote, e.eval (.cons s (.cons sec .nil)) =
        e.eval (.cons s' (.cons sec .nil))) →
      e.eval (.cons (liftSh P sK) (.cons sec .nil)) = e.eval (.cons sK (.cons sec .nil)) :=
    fun e he => he _ _
  rw [hc _ (fun _ _ => rfl), hc _ (fun _ _ => rfl), hc _ (fun _ _ => rfl)]
  split_ifs
  · exact roRawFallback_lift P gl f sK sec
  · simp only [runAt1_eval', runAt3_eval, Expr.eval, Env.get, Expr.v0, Expr.v1,
      Expr.v2, map_bind]
    exact bind_congr fun pack => roParsedPostPos_lift P gl f pack sK sec
  · simp only [runAt1_eval', runAt3_eval, Expr.eval, Env.get, Expr.v0, Expr.v1,
      Expr.v2, map_bind]
    exact bind_congr fun pack => roParsedPostPos_lift P gl f pack sK sec
  · exact roRawFallback_lift P gl f sK sec

end Legs

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRoFrame
