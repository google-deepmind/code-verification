/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 unified engine)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 unified engine)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe
-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 unified engine)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.MasterCert
-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 unified engine)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker

/-!
# End-to-End Smoke Suite for `Compile/AutoAbsIntV2`

Barrel module for the additive Wave 3A unified Word-RAM compilation verification engine:
1. `RelAbsDomain`: relational-refinement abstract certificates (`AutoExprOKRel`, `AutoOKRel`,
   `AutoOKRelAcc`), `RelOpHooks`, `shpBaseAbs` / `levBaseAbs` bridges, and complete 32+-`Expr` /
   13-`Comp` soundness rules.
2. `LoweringPipe`: generalized `PipeBundle` with 1-shot dynamic (`compFitsW`, `gsupp`,
   `compQFit`/`WireQDom`, `dynX`/`exactX`, `AutoOKRel`) and static (`astCompM`, `compLen`,
   `compReq`, `compOpW`, `compLitW`, `compNodes`, `cDepth`, `Comp.queries`, `(qSites, hSites)`)
   transport across E2E, Session, and PQXDH pipelines.
3. `MasterCert`: single master soundness theorems `ramPhaseBundle_of_autoCert`,
   `ramPhaseBundle_of_pipeCert`, `ramRed1Bundle_of_autoCert`, and `ramRed2Bundle_of_autoCert`.
4. `UnifiedWalker`: proof-producing `MetaM` walkers `auto_expr_v2`, `auto_comp_v2`, and
   `auto_static_v2` with explicit `@`-argument emission, `(op, absVal)` / `(tag, absVal)` /
   `(samp, absVal)` memoization, large-constant-safe `solveArithV2`, transparent `PipeBundle`
   unwrapping, and clean `+residual` subgoal mode.

This module also executes real end-to-end smoke checks exercising every tactic, lowering pipeline,
relational invariant mode, and master certificate theorem (`std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.SmokeTests

open OracleComp OracleSpec
open _root_.MainSecurity (Fits restrictAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Samplers Sig Ty Var bits)
open Computational.Proofs.ReductionDsl.OpQuery (Iface.addRest RestQ)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK IfAbsHooks OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe (CompSiteBound ExtLenDom
  PipeBundle SampSuppSub compLitWSpec compNodesSpec compOpWSpec hSitesSpec inlRPipe qSitesSpec
  reSampPipe)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.MasterCert (answersIn_restrictAnsAt
  eqOnAnsAt_wireIso pipe_wireEval_isQueryBoundP ramPhaseBundle_of_autoCert
  ramPhaseBundle_of_pipeCert ramRed1Bundle_of_autoCert ramRed2Bundle_of_autoCert
  wireEval_isQueryBoundP_right)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel AutoOKRel
  PostTrue RelOpHooks RelTrue)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth)

/-! ## End-to-End Smoke Suite Fixture (`SmokeModel`) -/

section SmokeTests

abbrev smokeSig : Sig where
  Base := Unit
  den _ := Bool
  sz _ _ := 1

@[expose] def smokeEnc : (b : smokeSig.Base) → smokeSig.den b → List Bool
  | (), b => [b]

inductive SmokeOp where
  | bump
  | tagBit
  deriving DecidableEq

abbrev smokeOps : Ops smokeSig where
  Op := SmokeOp
  dom
    | .bump => .nat
    | .tagBit => .base ()
  cod
    | .bump => .nat
    | .tagBit => .nat
  eval
    | .bump, n => n + 1
    | .tagBit, b => if (b : Bool) then 1 else 0
  cost
    | .bump => 3
    | .tagBit => 2

@[expose] def smokeOpW : (o : smokeOps.Op) → (smokeOps.dom o).denote → Nat
  | .bump, _ => 3
  | .tagBit, _ => 2

abbrev smokeT : OracleSpec Unit := fun _ => Bool

noncomputable abbrev smokeSamplers : Samplers smokeSig where
  Samp := Unit
  sDom _ := .unit
  sTy _ := .bool
  samp _ _ := do
    let c : Fin 2 ← liftM (OracleSpec.query (spec := unifSpec) 1)
    pure (c.val == 0)
  sCost _ := 1

noncomputable abbrev smokeIface : Iface smokeSig smokeT where
  fwdU n := pure ⟨0, Nat.succ_pos n⟩
  uCost := 1
  Tag := Unit
  dom _ := .nat
  cod _ := .bool
  enc _ _ := ()
  dec _ _ b := b
  qCost _ := 2
  smp := smokeSamplers

abbrev smokeRest : RestQ smokeSig smokeT where
  R := Unit
  dom _ := .nat
  cod _ := .bool
  q _ _ := ()
  dec _ _ b := b
  cost _ := 2

noncomputable abbrev smokeReSampFn : SampFn smokeIface := smokeSamplers.samp

theorem smokeReSampSub : SampSuppSub smokeReSampFn :=
  fun _ _ _ h => h

theorem smokeGsuppFin : ∀ A : AnsPred smokeIface, GsuppFiniteAll smokeIface A :=
  fun A => gsupp_finite_of_ansFinite A fun () _ => Set.toFinite _

/-- Two-stage composed lowering pipeline: `reSampPipe` followed by `inlRPipe`. -/
noncomputable abbrev smokePipe :=
  (reSampPipe (O := smokeOps) smokeReSampFn smokeReSampSub smokeGsuppFin).comp
    (inlRPipe (O := smokeOps) (reSampI smokeIface smokeReSampFn) smokeRest)

@[expose] def smokeBaseAbs : BaseAbs smokeSig smokeEnc where
  Dom _ := Unit
  bot _ := ()
  join _ _ _ := ()
  sub _ _ _ := ()
  addMul _ _ _ _ := ()
  Le _ _ _ := True
  encCap _ _ := 1
  Sat _ _ _ := True
  le_refl _ _ := trivial
  le_trans _ _ _ _ _ _ := trivial
  le_join_left _ _ _ := trivial
  le_join_right _ _ _ := trivial
  addMul_mono _ _ _ _ _ _ := trivial
  le_addMul _ _ _ _ := trivial
  sat_mono _ _ _ _ _ _ := trivial
  enc_le b _ v _ := by cases b; simp [smokeEnc]

@[expose] def smokeOpHooks : OpAbsHooks smokeOps smokeBaseAbs where
  opVal
    | .bump, a => NatAbs.mk (a.cap + 1) false
    | .tagBit, _ => NatAbs.mk 1 false
  opIo
    | .bump, _ => 4
    | .tagBit, _ => 4
  opWork
    | .bump, _ => 3
    | .tagBit, _ => 2
  opCond
    | .bump, a => Fits 64 (a.cap + 1)
    | .tagBit, _ => True

private theorem bits_le_of_lt_pow64 {n : Nat} (hn : n < 2 ^ 64) : bits n ≤ 64 := by
  dsimp only [bits]
  by_cases h0 : n = 0
  · subst h0; decide
  · have hlt : Nat.log 2 n < 64 := (Nat.log_lt_iff_lt_pow (by decide) h0).2 hn
    omega

theorem smokeOpHooks_sound : smokeOpHooks.Sound 64 smokeOpW := by
  intro o a x _ hsat hcond
  cases o with
  | bump =>
      dsimp only [smokeOpHooks, smokeOps, smokeOpW, AbsVal.Sat] at hsat hcond ⊢
      have hx1 : x + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hsat 1) hcond
      have hx0 : x < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_succ x) hx1
      have hb0 := bits_le_of_lt_pow64 hx0
      have hb1 := bits_le_of_lt_pow64 hx1
      refine ⟨Nat.add_le_add_right hsat 1, ?_, le_rfl⟩
      dsimp only [Ops.ioW, _root_.ReductionDsl.Ty.io]; omega
  | tagBit =>
      dsimp only [smokeOpHooks, smokeOps, smokeOpW, AbsVal.Sat] at hsat ⊢
      refine ⟨by cases x <;> decide, ?_, le_rfl⟩
      dsimp only [Ops.ioW, _root_.ReductionDsl.Ty.io, smokeSig]
      cases x <;> decide

@[expose] def smokeRelOpHooks : RelOpHooks smokeOps smokeBaseAbs where
  toOpAbsHooks := smokeOpHooks
  opRelPre _ _ := True
  opRelPost
    | .bump, x, y => y = x + 1
    | .tagBit, _, y => y ≤ 1

theorem smokeRelOpHooks_sound : smokeRelOpHooks.Sound 64 smokeOpW := by
  intro o a x hfx hsat hcond _
  obtain ⟨h1, h2, h3⟩ := smokeOpHooks_sound o a x hfx hsat hcond
  cases o with
  | bump => exact ⟨h1, rfl, h2, h3⟩
  | tagBit =>
      refine ⟨h1, ?_, h2, h3⟩
      dsimp only [smokeRelOpHooks, smokeOps]
      cases x <;> decide

abbrev smokeAns : AnsPred smokeIface := fun _ _ _ => True

abbrev smokeQDom : ∀ g : smokeIface.Tag, (smokeIface.dom g).denote → Prop :=
  fun _ x => x ≤ 20

abbrev smokeSiteD : SiteD smokeOps smokeIface where
  f := smokeOpW
  s _ _ := 1
  q _ _ := 2

@[expose] def smokeIfHooks : IfAbsHooks smokeIface smokeBaseAbs where
  smpVal _ _ := BoolAbs.top
  smpWork _ _ := 1
  ansVal _ _ := BoolAbs.top
  qDomCond _ a := a.cap ≤ 20
  qWork _ _ := 2

theorem smokeIfHooks_smpSound : smokeIfHooks.SmpSound 64 smokeSiteD.s := by
  intro () a () _ _ _
  exact ⟨fun _ _ => trivial, le_rfl⟩

theorem smokeIfHooks_querySound :
    smokeIfHooks.QuerySound 64 smokeAns smokeQDom smokeSiteD.q := by
  intro () a x _ hsat hcond
  exact ⟨Nat.le_trans hsat hcond, le_rfl, fun _ _ => trivial⟩

/-! ### Smoke 1–3: `auto_expr_v2` covering 32+-`Expr`, memoized `.op`, dead branches, `≥ 10^9` / `2^64`, `RelOpHooks`, and legacy `AutoExprOK` -/

@[expose] def smokeRichExpr : Expr smokeOps [.nat, .list .nat] .nat :=
  .letE (.op SmokeOp.bump (.var .zero)) <|
  .letE (.op SmokeOp.bump (.var (.succ .zero))) <| -- hits `(op, absVal)` memo cache!
  .letE (.add (.var .zero) (.var (.succ .zero))) <|
  .letE (.sub (.mulK 3 (.var .zero)) (.divK 2 (.var .zero))) <|
  .letE (.modK 5 (.add (.var .zero) (.nat 1000000000000))) <| -- `10^12 ≥ 10^9`!
  .letE (.tset (.tconst (.nat 1000000001000)) (.nat 2) (.var .zero)) <|
  .letE (.tget (.var .zero) (.nat 2)) <|
  .letE (.cons (.var .zero)
    (.take (.nat 2) (.appendL 2
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) .nil))) <|
  .letE (.mapB 3 (.var .zero) (.add (.var .zero) (.nat 1))) <|
  .letE (.anyB 3 (.var .zero) (.lt (.var .zero) (.nat 10))) <|
  .letE (.findB 3 (.var (.succ .zero)) (.eqN (.var .zero) (.nat 1))) <|
  .caseOpt (.some (.var (.succ (.succ (.succ .zero))))) -- dead `none` branch pruned!
    (.nat 999)
    (.caseSum (.inl (u := .unit) (.var .zero)) -- dead `inr` branch pruned!
      (.ite (.and (.not (.bool false)) (.var (.succ (.succ (.succ .zero)))))
        (.foldrB 3 (.var (.succ (.succ (.succ (.succ .zero))))) (.nat 2000000000000)
          (.sub (.var (.succ .zero)) (.var .zero)))
        (.len (.var (.succ (.succ (.succ (.succ .zero)))))))
      (.fst (.pair (.nat 0) .unit)))

/-- Smoke 1: `auto_expr_v2` discharges 32+-`Expr` AST with large `10^12` literal (`2^64` Fits),
dead-branch pruning, loops (`mapB`/`anyB`/`findB`/`foldrB`), tables, and memoized `.op`. -/
theorem smoke_expr_all_ops_memo_large :
    AutoExprOKRel 64 smokeEnc smokeBaseAbs smokeOpW
      (.cons (NatAbs.mk 10 false) (.cons (2, NatAbs.mk 1000000001000 false) .nil))
      RelTrue smokeRichExpr (NatAbs.mk 4000000000000 false) PostTrue 100 := by
  auto_expr_v2 smokeOpHooks smokeOpHooks_sound

/-- Smoke 2: `auto_expr_v2` with `RelOpHooks` proving an exact relational postcondition. -/
theorem smoke_expr_rel_hooks :
    AutoExprOKRel 64 smokeEnc smokeBaseAbs smokeOpW
      (.cons (NatAbs.mk 10 false) .nil)
      (fun ρ => ρ.get .zero ≤ 7)
      (.op SmokeOp.bump (.var .zero))
      (NatAbs.mk 11 false)
      (fun ρ v => v = ρ.get .zero + 1 ∧ v ≤ 8) 10 := by
  auto_expr_v2 smokeRelOpHooks smokeRelOpHooks_sound
    rel:= exact ⟨rfl, by omega⟩

/-- Smoke 3: `auto_expr_v2` legacy `AutoExprOK` compatibility. -/
theorem smoke_expr_legacy :
    AutoExprOK 64 smokeEnc smokeBaseAbs smokeOpW
      (.cons (NatAbs.mk 5 false) .nil)
      (.add (.op (O := smokeOps) SmokeOp.bump (.var .zero)) (.nat 2))
      (NatAbs.mk 10 false) 10 := by
  auto_expr_v2 smokeOpHooks smokeOpHooks_sound

/-! ### Smoke 4–7: `auto_comp_v2` relational invariants, `+residual`, loops, general `bind`, `.lt` refinement, and legacy `AutoOK` -/

@[expose] def smokeRelComp : Comp smokeOps smokeIface [.prod .nat .nat] .nat :=
  .ret (.add (.fst (.var .zero)) (.snd (.var .zero)))

@[expose] def smokeRelPost (k : Nat) (y : Nat) : Prop := y ≤ k

/-- Smoke 4: `auto_comp_v2` threads a relational invariant `RelInv` and closes a custom domain
predicate `smokeRelPost` via `rel:=`. -/
theorem smoke_comp_rel_inv_auto :
    AutoOKRel 64 smokeEnc smokeBaseAbs smokeAns smokeQDom smokeSiteD
      (.cons (NatAbs.mk 10 false, NatAbs.mk 10 false) .nil)
      (fun (ρ : Env [.prod .nat .nat]) => (ρ.get .zero).1 + (ρ.get .zero).2 ≤ 12)
      smokeRelComp
      (NatAbs.mk 20 false)
      (fun _ y => smokeRelPost 12 y) 10 := by
  auto_comp_v2 smokeOpHooks smokeIfHooks smokeOpHooks_sound smokeIfHooks_smpSound
    smokeIfHooks_querySound
    rel:= (dsimp only [smokeRelPost]; omega)

/-- Smoke 5: `auto_comp_v2 ... +residual` cleanly returns the simplified relational leaf as a
residual subgoal closed in one line right after the tactic. -/
theorem smoke_comp_rel_residual :
    AutoOKRel 64 smokeEnc smokeBaseAbs smokeAns smokeQDom smokeSiteD
      (.cons (NatAbs.mk 10 false, NatAbs.mk 10 false) .nil)
      (fun (ρ : Env [.prod .nat .nat]) => (ρ.get .zero).1 + (ρ.get .zero).2 ≤ 12)
      smokeRelComp
      (NatAbs.mk 20 false)
      (fun _ y => smokeRelPost 15 y) 10 := by
  auto_comp_v2 smokeOpHooks smokeIfHooks smokeOpHooks_sound smokeIfHooks_smpSound
    smokeIfHooks_querySound +residual
  dsimp only [smokeRelPost]
  omega

@[expose] noncomputable def smokeLoopsBindComp :
    Comp smokeOps smokeIface [.prod .nat (.list .nat)] .nat :=
  -- General non-`ret`/non-`query` `.bind` wrapping path-sensitive `.ite (.lt (.fst var) (.nat 5))`:
  .bind
    (.ite (.lt (.fst (.var .zero)) (.nat 5))
      (.query () (.fst (.var .zero)))
      (.sample () .unit)) <|
  .bind (.iter 2 (.nat 2) (.ret (.sub (.var .zero) (.nat 1)))) <|
  .bind (.findM 2 (.snd (.var (.succ (.succ .zero)))) (.query () (.var .zero))) <|
  .bind (.anyM 2 (.snd (.var (.succ (.succ (.succ .zero))))) (.sample () .unit)) <|
  .bind (.mapM 2 (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
    (.ret (.op (O := smokeOps) SmokeOp.bump (.var .zero)))) <|
  .bind (.consumeFirstM 2 (.var .zero) (.sample () .unit) (.var .zero)) <|
  .foldM 2 (.var (.succ .zero)) (.nat 0)
    (.ret (.ite (.lt (.var (.succ .zero)) (.nat 10)) (.var .zero) (.var (.succ .zero))))

/-- Smoke 6: `auto_comp_v2` covering general `.bind`, path-sensitive `.lt`, `query`, `sample`,
and all 6 monadic loops (`iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`, `foldM`). -/
theorem smoke_comp_loops_and_general_bind :
    AutoOKRel 64 smokeEnc smokeBaseAbs smokeAns smokeQDom smokeSiteD
      (.cons (NatAbs.mk 8 false, (2, NatAbs.mk 4 false)) .nil)
      RelTrue smokeLoopsBindComp (NatAbs.mk 20 false) PostTrue 100 := by
  auto_comp_v2 smokeOpHooks smokeIfHooks smokeOpHooks_sound smokeIfHooks_smpSound
    smokeIfHooks_querySound

/-- Smoke 7: `auto_comp_v2` legacy `AutoOK` compatibility. -/
theorem smoke_comp_legacy :
    AutoOK 64 smokeEnc smokeBaseAbs smokeAns smokeQDom smokeSiteD
      (.cons (NatAbs.mk 5 false) .nil)
      (.bind (.query () (.var .zero)) (.ret (.ite (.var .zero) (.nat 1) (.nat 2))))
      (NatAbs.mk 2 false) 20 := by
  auto_comp_v2 smokeOpHooks smokeIfHooks smokeOpHooks_sound smokeIfHooks_smpSound
    smokeIfHooks_querySound

/-! ### Smoke 8–9: Transparent 2-Stage `PipeBundle.liftComp` Unwrapping (`auto_comp_v2` & `auto_static_v2`) -/

abbrev smokePipeAns :
    AnsPred (Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest) :=
  fun _ _ _ => True

abbrev smokePipeQDom :
    ∀ g : (Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest).Tag,
      ((Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest).dom g).denote → Prop
  | .inl (), x => Nat.le x 20
  | .inr (), x => Nat.le x 20

abbrev smokePipeSiteD :
    SiteD smokeOps (Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest) where
  f := smokeOpW
  s _ _ := 1
  q _ _ := 2

@[expose] noncomputable def smokePipeSrcComp : Comp smokeOps smokeIface [.nat] .nat :=
  .bind (.sample () .unit) <|
  .bind (.query () (.op (O := smokeOps) SmokeOp.bump (.var (.succ .zero)))) <|
  .ret (.ite (.var .zero) (.op (O := smokeOps) SmokeOp.bump (.var (.succ (.succ .zero)))) (.nat 0))

theorem smokePipePre : smokePipe.Pre smokePipeSrcComp := ⟨trivial, trivial⟩

/-- Smoke 8: `auto_comp_v2` transparently unwraps 2-stage composed `smokePipe.liftComp`
(`reSampPipe.comp inlRPipe`) directly in one tactic call with source-level hooks! -/
theorem smoke_comp_pipe_unwrap :
    AutoOKRel 64 smokeEnc smokeBaseAbs smokePipeAns smokePipeQDom smokePipeSiteD
      (.cons (NatAbs.mk 10 false) .nil) RelTrue
      (smokePipe.liftComp smokePipeSrcComp smokePipePre)
      (NatAbs.mk 12 false) PostTrue 30 := by
  auto_comp_v2 smokeOpHooks smokeIfHooks smokeOpHooks_sound smokeIfHooks_smpSound
    smokeIfHooks_querySound

/-- Smoke 9a: `auto_static_v2` transparently unwraps 2-stage `smokePipe.liftComp` on `compNodes`. -/
theorem smoke_static_pipe_compNodes :
    compNodes (smokePipe.liftComp smokePipeSrcComp smokePipePre) ≤ 30 := by
  auto_static_v2

/-- Smoke 9b: `auto_static_v2` transparently unwraps 2-stage `smokePipe.liftComp` on `compOpW`. -/
theorem smoke_static_pipe_compOpW :
    compOpW (fun _ => 4) (smokePipe.liftComp smokePipeSrcComp smokePipePre) ≤ 20 := by
  auto_static_v2

/-- Smoke 9c: `auto_static_v2` transparently unwraps 2-stage `smokePipe.liftComp` on `compLitW`. -/
theorem smoke_static_pipe_compLitW :
    compLitW (smokePipe.liftComp smokePipeSrcComp smokePipePre) ≤ 20 := by
  auto_static_v2

/-- Smoke 9d: `auto_static_v2` transparently unwraps 2-stage `smokePipe.liftComp` on `cDepth`. -/
theorem smoke_static_pipe_cDepth :
    cDepth (smokePipe.liftComp smokePipeSrcComp smokePipePre) ≤ 10 := by
  auto_static_v2

/-- Smoke 9e: `auto_static_v2` transparently unwraps 2-stage `smokePipe.liftComp` on `Comp.queries`. -/
theorem smoke_static_pipe_queries :
    (smokePipe.liftComp smokePipeSrcComp smokePipePre).queries
      (fun _ => 1) (fun _ => 0) ≤ 2 := by
  auto_static_v2

/-- Smoke 9f: `auto_static_v2` transparently unwraps 2-stage `smokePipe.liftComp` on `astCompM`. -/
theorem smoke_static_pipe_astCompM :
    astCompM (compNodesSpec (S := smokeSig) (O := smokeOps)
        (I := Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest))
      (smokePipe.liftComp smokePipeSrcComp smokePipePre) ≤ 30 := by
  auto_static_v2

/-! ### Smoke 10: `MasterCert` End-to-End Instantiations -/

/-- Smoke 10a: `wireEval_isQueryBoundP_right` combines with `smoke_static_pipe_queries`
to certify an exact `IsQueryBoundP` bound on the 2-stage lowered computation! -/
theorem smoke_master_pipe_queryBound (ρ : Env [.nat]) :
    (wireEval (smokePipe.liftComp smokePipeSrcComp smokePipePre)
        (smokePipe.mapEnv ρ)).IsQueryBoundP
      (fun q => q.isRight = true) 2 :=
  (wireEval_isQueryBoundP_right (smokePipe.liftComp smokePipeSrcComp smokePipePre)
    (smokePipe.mapEnv ρ)).mono smoke_static_pipe_queries

/-- Smoke 10b: `wireEval_isQueryBoundP_right` and `answersIn_restrictAnsAt` instantiated cleanly
(parametric over any `BitCodec` on the wire query-answer pair). -/
theorem smoke_master_queryBound_and_restrict
    [_root_.MainSecurity.BitCodec
      (Σ q : (wireSpec smokeIface).Domain, (wireSpec smokeIface).Range q)]
    (ρ : Env [.nat]) :
    (wireEval smokePipeSrcComp ρ).IsQueryBoundP (fun q => q.isRight = true)
      (smokePipeSrcComp.queries (fun _ => 1) (fun _ => 0)) ∧
    AnswersIn (restrictAnsAt (spec := wireSpec smokeIface) (fun _ => 1)) smokeAns :=
  ⟨wireEval_isQueryBoundP_right smokePipeSrcComp ρ,
    answersIn_restrictAnsAt smokeIface (fun _ => 1) smokeAns fun _ _ _ _ => trivial⟩

/-- Smoke 10c: type-level liveness check ensuring all exported master bundle theorems remain live
(`ramPhaseBundle_of_autoCert`, `ramPhaseBundle_of_pipeCert`, `ramRed1Bundle_of_autoCert`,
`ramRed2Bundle_of_autoCert`, `pipe_wireEval_isQueryBoundP`, `eqOnAnsAt_wireIso`). -/
theorem smoke_master_exports_live : Nonempty Unit := by
  have _ := @ramPhaseBundle_of_autoCert.{0}
  have _ := @ramPhaseBundle_of_pipeCert.{0, 0}
  have _ := @ramRed1Bundle_of_autoCert
  have _ := @ramRed2Bundle_of_autoCert
  have _ := @pipe_wireEval_isQueryBoundP.{0, 0}
  have _ := @eqOnAnsAt_wireIso
  exact ⟨()⟩

/-! ### Smoke 11–15: Regression Tests for PR #1673 Review Fixes (`416779`–`416783`) -/

/-- Smoke 11 (Fix `416779`): `.ite (.lt ...)` preserves BOTH `< k` in the `then` branch AND
`¬ (< k)` in the `else` branch alongside a non-trivial `RelInv`. -/
theorem smoke_reg_ite_lt_rel_branches :
    AutoOKRel 64 smokeEnc smokeBaseAbs smokeAns smokeQDom smokeSiteD
      (.cons (NatAbs.mk 20 false) .nil)
      (fun (ρ : Env [.nat]) => 1 ≤ ρ.get .zero ∧ ρ.get .zero ≤ 20)
      (.ite (.lt (.var .zero) (.nat 10))
        (.ret (.add (.var .zero) (.nat 10)))
        (.ret (.var .zero)))
      (NatAbs.mk 20 false)
      (fun _ y => 10 ≤ y ∧ y ≤ 20) 10 := by
  auto_comp_v2 smokeOpHooks smokeIfHooks smokeOpHooks_sound smokeIfHooks_smpSound
    smokeIfHooks_querySound

/-- `RelOpHooks` variant with a non-trivial `opRelPre` (`x ≤ 7` for `bump`) to verify `RelInv`
preservation into pruned `caseOpt`/`caseSum` synth branches. -/
@[expose] def smokeRelOpHooksPre : RelOpHooks smokeOps smokeBaseAbs where
  toOpAbsHooks := smokeOpHooks
  opRelPre
    | .bump, x => x ≤ 7
    | .tagBit, _ => True
  opRelPost
    | .bump, x, y => y = x + 1
    | .tagBit, _, y => y ≤ 1

theorem smokeRelOpHooksPre_sound : smokeRelOpHooksPre.Sound 64 smokeOpW := by
  intro o a x hfx hsat hcond _
  exact smokeRelOpHooks_sound o a x hfx hsat hcond trivial

/-- Smoke 12a (Fix `416780`): unpruned `Expr.caseOpt` in checking mode preserves non-trivial
`RelInv` and scrutinee equality (`none` and `some x`) across both branches. -/
theorem smoke_reg_expr_caseOpt_rel_check :
    AutoExprOKRel 64 smokeEnc smokeBaseAbs smokeOpW
      (.cons (.any, NatAbs.mk 20 false) (.cons (NatAbs.mk 20 false) .nil))
      (fun (ρ : Env [.opt .nat, .nat]) =>
        (∀ x, ρ.get .zero = some x → x ≤ 5) ∧ ρ.get (.succ .zero) ≤ 5)
      (.caseOpt (.var .zero) (.var (.succ .zero)) (.add (.var .zero) (.nat 1)))
      (NatAbs.mk 21 false)
      (fun _ y => y ≤ 6) 10 := by
  auto_expr_v2 smokeOpHooks smokeOpHooks_sound
    rel:= (rename_i hR _ _; first | omega | (have := hR.1.1 _ hR.2; omega))

/-- Smoke 12b (Fix `416780`): unpruned `Expr.caseSum` in checking mode preserves non-trivial
`RelInv` and scrutinee equality (`inl x` and `inr y`) across both branches. -/
theorem smoke_reg_expr_caseSum_rel_check :
    AutoExprOKRel 64 smokeEnc smokeBaseAbs smokeOpW
      (.cons (.any, NatAbs.mk 20 false, NatAbs.mk 20 false) .nil)
      (fun (ρ : Env [.sum .nat .nat]) =>
        (∀ x, ρ.get .zero = .inl x → x ≤ 4) ∧ (∀ y, ρ.get .zero = .inr y → y ≤ 4))
      (.caseSum (.var .zero) (.add (.var .zero) (.nat 2)) (.add (.var .zero) (.nat 1)))
      (NatAbs.mk 22 false)
      (fun _ y => y ≤ 6) 10 := by
  auto_expr_v2 smokeOpHooks smokeOpHooks_sound
    rel:= (rename_i hR _ _; first | (have := hR.1.1 _ hR.2; omega) | (have := hR.1.2 _ hR.2; omega))

/-- Smoke 12c (Fix `416780`): pruned `caseOpt.some` and `caseSum.inl` in `stepExprRelSynth`
preserve non-trivial `RelInv` into a nested `.op` requiring `opRelPre (x ≤ 7)`. -/
theorem smoke_reg_expr_pruned_synth_rel :
    AutoExprOKRel 64 smokeEnc smokeBaseAbs smokeOpW
      (.cons (NatAbs.mk 10 false) .nil)
      (fun (ρ : Env [.nat]) => ρ.get .zero ≤ 7)
      (.add
        (.caseOpt (.some (.var .zero)) (.nat 0)
          (.caseSum (.inl (u := .nat) (.var .zero))
            (.op (O := smokeOps) SmokeOp.bump (.var .zero))
            (.nat 0)))
        (.nat 0))
      (NatAbs.mk 11 false) PostTrue 10 := by
  auto_expr_v2 smokeRelOpHooksPre smokeRelOpHooksPre_sound
    rel:= (simp_all; omega)

/-- Smoke 13 (Fix `416781`): `+residual` on an `And` leaf (`AbsVal.Le` on `.prod .nat .nat`)
returns BOTH residual subgoals simultaneously with zero dropped metavariables. -/
theorem smoke_reg_residual_multi_and (n m : Nat) (hn : smokeRelPost n 5) (hm : smokeRelPost m 7) :
    AutoExprOKRel (t := .prod .nat .nat) 64 smokeEnc smokeBaseAbs smokeOpW
      (.cons (NatAbs.mk 5 false) (.cons (NatAbs.mk 7 false) .nil))
      RelTrue (.pair (.var .zero) (.var (.succ .zero)))
      (NatAbs.mk n false, NatAbs.mk m false) PostTrue 10 := by
  auto_expr_v2 smokeOpHooks smokeOpHooks_sound +residual
  · exact hn
  · exact hm

/-- Smoke 14a (Fix `416782`): `auto_static_v2 [hDom]` closes direct (non-pipe) `compLen` bounds. -/
theorem smoke_reg_static_compLen_direct
    {E : ExtCode smokeOps} {EC : ExtCodeC smokeOps smokeIface}
    (hDom : ExtLenDom E EC (compNodesSpec (S := smokeSig) (O := smokeOps) (I := smokeIface))) :
    compLen E EC smokePipeSrcComp ≤ 30 := by
  auto_static_v2 [hDom]

/-- Smoke 14b (Fix `416782`): `auto_static_v2 [hDom]` closes `PipeBundle`-lowered `compLen`. -/
theorem smoke_reg_static_compLen_pipe
    {E : ExtCode smokeOps}
    {EC : ExtCodeC smokeOps (Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest)}
    (hDom : ExtLenDom E EC
      (compNodesSpec (S := smokeSig) (O := smokeOps)
        (I := Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest))) :
    compLen E EC (smokePipe.liftComp smokePipeSrcComp smokePipePre) ≤ 30 := by
  auto_static_v2 [hDom]

/-- Minimal empty-wrapper `PhaseCode` fixture for `qSites`/`hSites` static-bound smoke tests. -/
@[expose] def smokePhaseCode : PhaseCode where
  pre := []
  suf := []
  ptr := ⟨0, by decide⟩
  len := ⟨0, by decide⟩
  offs := []
  dst := 0
  room := 0
  tPre := 0
  tSuf := 0
  xMax := 0

/-- Smoke 14c (Fix `416782`): `auto_static_v2 [hSB]` closes `PipeBundle`-lowered `qSites`. -/
theorem smoke_reg_static_qSites_pipe
    {E : ExtCode smokeOps}
    {EC : ExtCodeC smokeOps (Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest)}
    (hSB : CompSiteBound 64 E EC
      (qSitesSpec (S := smokeSig) (O := smokeOps)
        (I := Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest) (fun _ => 1))
      (hSitesSpec (S := smokeSig) (O := smokeOps)
        (I := Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest) (fun _ => 0))) :
    (advQuerySitesAux 0
      (compilePhase 64 E EC smokePhaseCode
        (smokePipe.liftComp smokePipeSrcComp smokePipePre))).length ≤ 2 := by
  auto_static_v2 [hSB]

/-- Smoke 14d (Fix `416782`): `auto_static_v2 [hSB]` closes `PipeBundle`-lowered `hSites`. -/
theorem smoke_reg_static_hSites_pipe
    {E : ExtCode smokeOps}
    {EC : ExtCodeC smokeOps (Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest)}
    (hSB : CompSiteBound 64 E EC
      (qSitesSpec (S := smokeSig) (O := smokeOps)
        (I := Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest) (fun _ => 1))
      (hSitesSpec (S := smokeSig) (O := smokeOps)
        (I := Iface.addRest (reSampI smokeIface smokeReSampFn) smokeRest) (fun _ => 0))) :
    (advHaltSitesAux 0
      (compilePhase 64 E EC smokePhaseCode
        (smokePipe.liftComp smokePipeSrcComp smokePipePre))).length ≤ 2 := by
  auto_static_v2 [hSB]

/-- Smoke 15 (Fix `416783`): `Nat.pow 2 64` (both closed and open) is guarded by `hasLargeNatLit`
and handled cleanly without `omega` Peano/simplex blowup. -/
theorem smoke_reg_nat_pow_large (n : Nat) (hn : smokeRelPost (Nat.pow 2 64) n) :
    AutoExprOKRel (t := .nat) 64 smokeEnc smokeBaseAbs smokeOpW
      (.cons (NatAbs.mk n false) .nil)
      RelTrue (.var .zero)
      (NatAbs.mk (Nat.pow 2 64) false) PostTrue (Nat.pow 2 64) := by
  auto_expr_v2 smokeOpHooks smokeOpHooks_sound +residual
  exact hn

end SmokeTests

end Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.SmokeTests
