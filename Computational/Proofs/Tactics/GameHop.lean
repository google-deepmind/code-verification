/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.Ring
public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.EvalDist.Monad.Bool
public import VCVio.OracleComp.EvalDist.Measure
public meta import Lean.Elab.Tactic

/-!
# Cryptographic Game-Hop and Bind-Coupling Tactics (`game_trans` and `peel_binds`)

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.GameHop`) for VCVio (`Measure.boolDist`,
`measureETVDist`, `measureTVDist`, `EvalDistEq`, `𝒟[·]`) and Mathlib `PMF`:

* `game_trans [g₁, g₂, ...] (using [h₀, h₁, ...])?`: chains triangle inequalities across
  intermediate games/measures for `Measure.boolDist`, `(Measure.boolDist).toReal`,
  `measureETVDist`, `measureTVDist`, and `μ {true} ≤ ν {true} + B` / `μ {true} ≤ B`, automatically
  orienting symmetric hops, converting equalities (`μ = ν`, `𝒟[mx] = 𝒟[my]`, `mx =ᵈ my`) into
  zero-error hops, and closing ground sum bounds.
* `peel_binds (x₁ x₂ ...)?`: normalizes outer `bind_assoc` / `pure_bind` / `bind_map_left` at the
  head and peels shared leading bind stages (with 1-step adjacent independent bind swapping) on
  `𝒟[mx] = 𝒟[my]`, `mx =ᵈ my`, `𝒟[mx].boolDist 𝒟[my] ≤ B`, and `PMF` equality goals, introducing
  each draw `x` together with its support membership `x_mem`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.GameHop

open OracleSpec OracleComp
open scoped ENNReal
open MeasureTheory (Measure IsFiniteMeasure)

/-! ### Core bridge lemmas -/

/-- Support-restricted congruence for `PMF.bind`. -/
theorem pmf_bind_congr_on_support {α β : Type*} (μ : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ μ.support, f a = g a) :
    μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff μ a).mpr ha)]

/-- `boolDist` against `Measure.dirac false` equals the `true` mass. -/
theorem boolDist_dirac_false (μ : Measure Bool) :
    μ.boolDist (Measure.dirac false) = μ {true} := by
  have h0 : (Measure.dirac false : Measure Bool) {true} = 0 := by simp
  rw [Measure.boolDist, h0, ENNReal.absDiff_zero_right]

/-- One-sided `true` probability bound from `boolDist` to `Measure.dirac false`. -/
theorem apply_true_le_of_boolDist_dirac_false {μ : Measure Bool} {B : ℝ≥0∞}
    (h : μ.boolDist (Measure.dirac false) ≤ B) :
    μ {true} ≤ B :=
  (boolDist_dirac_false μ) ▸ h

/-- One-sided `true` probability hop from a `boolDist` bound. -/
theorem apply_true_le_add_of_boolDist_le {μ ν : Measure Bool} {B : ℝ≥0∞}
    (h : μ.boolDist ν ≤ B) :
    μ {true} ≤ ν {true} + B :=
  (Measure.apply_true_le_add_boolDist μ ν).trans (add_le_add le_rfl h)

/-- Real-valued triangle inequality for `Measure.boolDist` on finite measures. -/
theorem toReal_boolDist_triangle (μ ν ρ : Measure Bool)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    (μ.boolDist ρ).toReal ≤ (μ.boolDist ν).toReal + (ν.boolDist ρ).toReal := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Measure.boolDist_ne_top μ ν, Measure.boolDist_ne_top ν ρ⟩)
    (Measure.boolDist_triangle μ ν ρ)
  rwa [ENNReal.toReal_add (Measure.boolDist_ne_top μ ν) (Measure.boolDist_ne_top ν ρ)] at h1

/-- Combine two `ℝ≥0∞` `boolDist` hop bounds. -/
theorem boolDist_triangle_add (μ ν ρ : Measure Bool) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : μ.boolDist ν ≤ ε₁) (h₂ : ν.boolDist ρ ≤ ε₂) :
    μ.boolDist ρ ≤ ε₁ + ε₂ :=
  (Measure.boolDist_triangle μ ν ρ).trans (add_le_add h₁ h₂)

/-- Combine two real-valued `boolDist` hop bounds. -/
theorem toReal_boolDist_triangle_add (μ ν ρ : Measure Bool)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {ε₁ ε₂ : ℝ} (h₁ : (μ.boolDist ν).toReal ≤ ε₁) (h₂ : (ν.boolDist ρ).toReal ≤ ε₂) :
    (μ.boolDist ρ).toReal ≤ ε₁ + ε₂ :=
  (toReal_boolDist_triangle μ ν ρ).trans (add_le_add h₁ h₂)

/-- Combine two `measureETVDist` hop bounds. -/
theorem measureETVDist_triangle_add {m : Type → Type _} [EvalDistSemantics m]
    {α : Type} [MeasurableSpace α] (mx my mz : m α) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : measureETVDist mx my ≤ ε₁) (h₂ : measureETVDist my mz ≤ ε₂) :
    measureETVDist mx mz ≤ ε₁ + ε₂ :=
  (measureETVDist_triangle mx my mz).trans (add_le_add h₁ h₂)

/-- Combine two `measureTVDist` hop bounds. -/
theorem measureTVDist_triangle_add {m : Type → Type _} [EvalDistSemantics m]
    {α : Type} [MeasurableSpace α] (mx my mz : m α) {ε₁ ε₂ : ℝ}
    (h₁ : measureTVDist mx my ≤ ε₁) (h₂ : measureTVDist my mz ≤ ε₂) :
    measureTVDist mx mz ≤ ε₁ + ε₂ :=
  (measureTVDist_triangle mx my mz).trans (add_le_add h₁ h₂)

private theorem evalDist_bind_apply_le_add_const_of_support
    {ι : Type _} {α β : Type} {spec : OracleSpec.{_, 0} ι}
    [OracleSpec.AnswerMeasure spec] [MeasurableSpace β]
    (mx : OracleComp spec α) (f g : α → OracleComp spec β)
    {event : Set β} (hevent : MeasurableSet event) {ε : ℝ≥0∞}
    (hfg : ∀ a ∈ support mx, 𝒟[f a] event ≤ 𝒟[g a] event + ε) :
    𝒟[mx >>= f] event ≤ 𝒟[mx >>= g] event + ε := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simpa only [pure_bind] using hfg a (by simp)
  | query_bind t k ih =>
    let : MeasurableSpace (spec.Range t) := ⊤
    simp only [bind_assoc, evalDist_bind_of_discrete,
      Measure.bind_apply hevent Measurable.of_discrete.aemeasurable]
    calc
      ∫⁻ u, 𝒟[k u >>= f] event ∂𝒟[query t]
        ≤ ∫⁻ u, (𝒟[k u >>= g] event + ε) ∂𝒟[query t] :=
          MeasureTheory.lintegral_mono fun u => ih u fun a ha =>
            hfg a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)
      _ = (∫⁻ u, 𝒟[k u >>= g] event ∂𝒟[query t]) + ∫⁻ _u, ε ∂𝒟[query t] :=
          MeasureTheory.lintegral_add_right _ Measurable.of_discrete
      _ = (∫⁻ u, 𝒟[k u >>= g] event ∂𝒟[query t]) + ε := by
          rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- Support-restricted `boolDist` bind bound for `OracleComp`: requires no `MeasurableSpace`
instance on the intermediate result type `α`. -/
theorem boolDist_evalDist_bind_le_of_support
    {ι : Type _} {α : Type} {spec : OracleSpec.{_, 0} ι}
    [OracleSpec.AnswerMeasure spec]
    (mx : OracleComp spec α) (f g : α → OracleComp spec Bool) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, 𝒟[f a].boolDist 𝒟[g a] ≤ ε) :
    𝒟[mx >>= f].boolDist 𝒟[mx >>= g] ≤ ε := by
  refine ENNReal.absDiff_le_iff.mpr ⟨?_, ?_⟩
  · exact evalDist_bind_apply_le_add_const_of_support mx f g (measurableSet_singleton true)
      fun a ha => (ENNReal.absDiff_le_iff.mp (h a ha)).1
  · exact evalDist_bind_apply_le_add_const_of_support mx g f (measurableSet_singleton true)
      fun a ha => (ENNReal.absDiff_le_iff.mp (h a ha)).2

/-! ### `peel_binds` implementation -/

open Lean Meta Elab Tactic

private meta def isOracleCompHead (e : Expr) : MetaM Bool := do
  let c := e.cleanupAnnotations
  if c.isAppOf ``OracleComp then return true
  return (← whnfR c).isAppOf ``PFunctor.FreeM

private meta partial def stripSpineLetsM (e : Expr) : MetaM Expr := do
  match e.cleanupAnnotations.headBeta with
  | .letE _ _ val body _ => stripSpineLetsM (body.instantiate1 val)
  | .fvar fvarId =>
    let decl ← fvarId.getDecl
    if let some val := decl.value? then
      let ty ← whnfR decl.type
      if ty.isAppOf ``PMF || (← isOracleCompHead decl.type) then
        return ← stripSpineLetsM val
    return e.cleanupAnnotations.headBeta
  | e' => return e'

private meta def castEqProof (a b h : Expr) : MetaM Expr := do
  mkExpectedTypeHint h (← mkEq a b)

private meta def chainEqOpt (e₀ e₂ : Expr) (h₁? h₂? : Option Expr) : MetaM (Option Expr) := do
  match h₁?, h₂? with
  | none, none => return none
  | some h₁, none => return some (← castEqProof e₀ e₂ h₁)
  | none, some h₂ => return some (← castEqProof e₀ e₂ h₂)
  | some h₁, some h₂ => return some (← castEqProof e₀ e₂ (← mkEqTrans h₁ h₂))

/-- Normalize outer `PMF.bind` / `PMF.pure` / `PMF.map` at the head of a `PMF` expression. -/
private meta partial def normalizePMFHead (e : Expr) : MetaM (Expr × Option Expr) := do
  let e0 ← stripSpineLetsM e
  if e0.isAppOfArity ``Bind.bind 6 then
    let args := e0.getAppArgs
    if args[0]!.cleanupAnnotations.isConstOf ``PMF then
      let eBind ← mkAppM ``PMF.bind #[args[4]!, args[5]!]
      let (eFinal, h?) ← normalizePMFHead eBind
      let h? ← match h? with
        | some h => pure (some (← castEqProof e eFinal h))
        | none =>
          if e == eFinal then pure none
          else pure (some (← castEqProof e eFinal (← mkEqRefl eFinal)))
      return (eFinal, h?)
  if e0.isAppOfArity ``PMF.bind 4 then
    let args := e0.getAppArgs
    let p := args[2]!
    let f := args[3]!
    let (p', hp?) ← normalizePMFHead p
    let mut cur := e0
    let mut hCur? : Option Expr := none
    if let some hp := hp? then
      let cur' ← mkAppM ``PMF.bind #[p', f]
      let hCongr ← mkCongrArg (mkApp2 e0.getAppFn args[0]! args[1]!) hp
      let hStep ← mkCongrFun hCongr f
      hCur? := some (← castEqProof e cur' hStep)
      cur := cur'
    let p0 ← stripSpineLetsM p'
    if p0.isAppOfArity ``PMF.bind 4 then
      let pargs := p0.getAppArgs
      let q := pargs[2]!
      let g := pargs[3]!
      let hAssoc ← mkAppM ``PMF.bind_bind #[q, g, f]
      let xName := match g.cleanupAnnotations with | .lam n _ _ _ => n | _ => `x
      let α₀ := pargs[0]!
      let newLam ← withLocalDecl xName .default α₀ fun x => do
        let gx := (mkApp g x).headBeta
        mkLambdaFVars #[x] (← mkAppM ``PMF.bind #[gx, f])
      let rhs ← mkAppM ``PMF.bind #[q, newLam]
      let hAssoc ← castEqProof cur rhs hAssoc
      let hTot? ← chainEqOpt e rhs hCur? (some hAssoc)
      let (eFinal, hRest?) ← normalizePMFHead rhs
      return (eFinal, ← chainEqOpt e eFinal hTot? hRest?)
    if p0.isAppOfArity ``PMF.pure 2 then
      let a := p0.getAppArgs[1]!
      let hPure ← mkAppM ``PMF.pure_bind #[a, f]
      let rhs := (mkApp f a).headBeta
      let hPure ← castEqProof cur rhs hPure
      let hTot? ← chainEqOpt e rhs hCur? (some hPure)
      let (eFinal, hRest?) ← normalizePMFHead rhs
      return (eFinal, ← chainEqOpt e eFinal hTot? hRest?)
    if p0.isAppOfArity ``PMF.map 4 then
      let margs := p0.getAppArgs
      let α₀ := margs[0]!
      let g := margs[2]!
      let q := margs[3]!
      let hMap ← mkAppM ``PMF.bind_map #[q, g, f]
      let xName := match g.cleanupAnnotations with | .lam n _ _ _ => n | _ => `x
      let compName := if xName.isAnonymous then `x else xName
      let newLam ← withLocalDecl compName .default α₀ fun x => do
        let gx := (mkApp g x).headBeta
        mkLambdaFVars #[x] ((mkApp f gx).headBeta)
      let rhs ← mkAppM ``PMF.bind #[q, newLam]
      let hMap ← castEqProof cur rhs hMap
      let hTot? ← chainEqOpt e rhs hCur? (some hMap)
      let (eFinal, hRest?) ← normalizePMFHead rhs
      return (eFinal, ← chainEqOpt e eFinal hTot? hRest?)
    if cur != e && hCur?.isNone then
      return (cur, some (← castEqProof e cur (← mkEqRefl cur)))
    return (cur, hCur?)
  return (e, none)

/-- Normalize outer `Bind.bind` / `Pure.pure` / `Functor.map` at the head of an `OracleComp`. -/
private meta partial def normalizeOCHead (e : Expr) : MetaM (Expr × Option Expr) := do
  let e0 ← stripSpineLetsM e
  if e0.isAppOfArity ``Bind.bind 6 then
    let args := e0.getAppArgs
    if ← isOracleCompHead args[0]! then
      let p := args[4]!
      let f := args[5]!
      let (p', hp?) ← normalizeOCHead p
      let mut cur := e0
      let mut hCur? : Option Expr := none
      if let some hp := hp? then
        let cur' ← mkAppM ``Bind.bind #[p', f]
        let bindPref := mkApp4 e0.getAppFn args[0]! args[1]! args[2]! args[3]!
        let hStep ← mkCongrFun (← mkCongrArg bindPref hp) f
        hCur? := some (← castEqProof e cur' hStep)
        cur := cur'
      let p0 ← stripSpineLetsM p'
      if p0.isAppOfArity ``Bind.bind 6 then
        let pargs := p0.getAppArgs
        if ← isOracleCompHead pargs[0]! then
          let q := pargs[4]!
          let g := pargs[5]!
          let hAssoc ← mkAppM ``bind_assoc #[q, g, f]
          let xName := match g.cleanupAnnotations with | .lam n _ _ _ => n | _ => `x
          let α₀ := pargs[2]!
          let newLam ← withLocalDecl xName .default α₀ fun x => do
            let gx := (mkApp g x).headBeta
            mkLambdaFVars #[x] (← mkAppM ``Bind.bind #[gx, f])
          let rhs ← mkAppM ``Bind.bind #[q, newLam]
          let hAssoc ← castEqProof cur rhs hAssoc
          let hTot? ← chainEqOpt e rhs hCur? (some hAssoc)
          let (eFinal, hRest?) ← normalizeOCHead rhs
          return (eFinal, ← chainEqOpt e eFinal hTot? hRest?)
      if p0.isAppOfArity ``Pure.pure 4 then
        let a := p0.getAppArgs[3]!
        let hPure ← mkAppM ``pure_bind #[a, f]
        let rhs := (mkApp f a).headBeta
        let hPure ← castEqProof cur rhs hPure
        let hTot? ← chainEqOpt e rhs hCur? (some hPure)
        let (eFinal, hRest?) ← normalizeOCHead rhs
        return (eFinal, ← chainEqOpt e eFinal hTot? hRest?)
      if p0.isAppOfArity ``Functor.map 6 then
        let margs := p0.getAppArgs
        let α₀ := margs[2]!
        let g := margs[4]!
        let q := margs[5]!
        let hMap ← mkAppM ``bind_map_left #[g, q, f]
        let xName := match g.cleanupAnnotations with | .lam n _ _ _ => n | _ => `x
        let compName := if xName.isAnonymous then `x else xName
        let newLam ← withLocalDecl compName .default α₀ fun x => do
          let gx := (mkApp g x).headBeta
          mkLambdaFVars #[x] ((mkApp f gx).headBeta)
        let rhs ← mkAppM ``Bind.bind #[q, newLam]
        let hMap ← castEqProof cur rhs hMap
        let hTot? ← chainEqOpt e rhs hCur? (some hMap)
        let (eFinal, hRest?) ← normalizeOCHead rhs
        return (eFinal, ← chainEqOpt e eFinal hTot? hRest?)
      if cur != e && hCur?.isNone then
        return (cur, some (← castEqProof e cur (← mkEqRefl cur)))
      return (cur, hCur?)
  return (e, none)

private meta inductive PeelTarget where
  | pmfEq (T L R : Expr)
  | evalDistEq (L R : Expr)
  | evalDistMeasEq (L R : Expr)
  | boolDistEvalLe (L R B : Expr)

private meta def classifyPeel? (prop : Expr) : MetaM (Option PeelTarget) := do
  let p := prop.cleanupAnnotations
  if p.isAppOfArity ``EvalDistEq 9 then
    let args := p.getAppArgs
    let L := args[7]!
    let R := args[8]!
    if (← isOracleCompHead (← inferType L)) && (← isOracleCompHead (← inferType R)) then
      return some (.evalDistEq L R)
  if p.isAppOfArity ``Eq 3 then
    let args := p.getAppArgs
    let T := args[0]!
    let L := args[1]!
    let R := args[2]!
    if (← whnfR T).isAppOf ``PMF then
      return some (.pmfEq T L R)
    let Lc := L.cleanupAnnotations
    let Rc := R.cleanupAnnotations
    if Lc.isAppOf ``evalDist && Rc.isAppOf ``evalDist then
      let mx := Lc.appArg!
      let my := Rc.appArg!
      if (← isOracleCompHead (← inferType mx)) && (← isOracleCompHead (← inferType my)) then
        return some (.evalDistMeasEq mx my)
  if p.isAppOfArity ``LE.le 4 then
    let args := p.getAppArgs
    let lhsLe := args[2]!.cleanupAnnotations
    let B := args[3]!
    if lhsLe.isAppOfArity ``Measure.boolDist 2 then
      let bargs := lhsLe.getAppArgs
      let Lc := bargs[0]!.cleanupAnnotations
      let Rc := bargs[1]!.cleanupAnnotations
      if Lc.isAppOf ``evalDist && Rc.isAppOf ``evalDist then
        let mx := Lc.appArg!
        let my := Rc.appArg!
        if (← isOracleCompHead (← inferType mx)) && (← isOracleCompHead (← inferType my)) then
          return some (.boolDistEvalLe mx my B)
  return none

private meta def parseOCBind? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Name)) := do
  let e0 ← stripSpineLetsM e
  if e0.isAppOfArity ``Bind.bind 6 then
    let args := e0.getAppArgs
    if ← isOracleCompHead args[0]! then
      let α := args[2]!
      let mx := args[4]!
      let f := args[5]!
      let bName := match f.cleanupAnnotations with | .lam n _ _ _ => n | _ => .anonymous
      return some (α, mx, f, bName)
  return none

private meta def parsePMFBind? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Name)) := do
  let e0 ← stripSpineLetsM e
  if e0.isAppOfArity ``PMF.bind 4 then
    let args := e0.getAppArgs
    let bName := match args[3]!.cleanupAnnotations with | .lam n _ _ _ => n | _ => .anonymous
    return some (args[0]!, args[2]!, args[3]!, bName)
  return none

private meta def chooseBinderNames (reqName? : Option Name) (nL nR : Name) : Name × Name :=
  let chosenName : Name := match reqName? with
    | some n => if n == `_ then `x else n
    | none =>
      if !nL.isAnonymous && !nL.isInternal then nL
      else if !nR.isAnonymous && !nR.isInternal then nR
      else `x
  let memName : Name :=
    if reqName? == some `_ then `_
    else Name.appendAfter chosenName "_mem"
  (chosenName, memName)

private meta def tryOCSwap? (targetMx : Expr) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (α₀, mx₀, f₀, n₀) ← parseOCBind? e | return none
  let yName := if n₀.isAnonymous then `y else n₀
  let ok ← withLocalDecl yName .default α₀ fun y => do
    let (innerNorm, _) ← normalizeOCHead ((mkApp f₀ y).headBeta)
    let some (_, mx₁, _, _) ← parseOCBind? innerNorm | return false
    if mx₁.containsFVar y.fvarId! then return false
    withNewMCtxDepth <| withReducibleAndInstances (isDefEq targetMx mx₁)
  unless ok do return none
  withLocalDecl yName .default α₀ fun y => do
    let innerRaw := (mkApp f₀ y).headBeta
    let (innerNorm, hNorm?) ← normalizeOCHead innerRaw
    let some (α₁, mx₁, f₁, n₁) ← parseOCBind? innerNorm | return none
    let xName := if n₁.isAnonymous then `x else n₁
    let mut hPre? : Option Expr := none
    if let some hN := hNorm? then
      let hFun ← mkFunExt (← mkLambdaFVars #[y] hN)
      let lamNorm ← mkLambdaFVars #[y] innerNorm
      let origBind := e
      let midBind ← mkAppM ``Bind.bind #[mx₀, lamNorm]
      let hEq ← mkCongrArg (← withLocalDeclD `k (← inferType f₀) fun k => do
        mkLambdaFVars #[k] (← mkAppM ``Bind.bind #[mx₀, k])) hFun
      hPre? := some (← mkAppM ``EvalDistEq.of_evalDist_eq #[← mkCongrArg (← withLocalDeclD `z
        (← inferType origBind) fun z => do mkLambdaFVars #[z] (← mkAppM ``evalDist #[z]))
        (← castEqProof origBind midBind hEq)])
    let f2 ← withLocalDecl xName .default α₁ fun x => do
      mkLambdaFVars #[y, x] ((mkApp f₁ x).headBeta)
    let swapped ← mkAppM ``Bind.bind #[mx₁, ← withLocalDecl xName .default α₁ fun x => do
      let innerAfter ← withLocalDecl yName .default α₀ fun y' => do
        mkLambdaFVars #[y'] ((f2.beta #[y', x]).headBeta)
      mkLambdaFVars #[x] (← mkAppM ``Bind.bind #[mx₀, innerAfter])]
    let hSwap ← mkAppM ``OracleComp.EvalDistEq.bind_bind_swap #[mx₀, mx₁, f2]
    let hTot ← match hPre? with
      | none => pure hSwap
      | some hp => mkAppM ``EvalDistEq.trans #[hp, hSwap]
    return some (swapped, hTot)

private meta def peelOneCore? (goal : MVarId) (reqName? : Option Name) : MetaM (Option MVarId) :=
  goal.withContext do
    let origTarget ← instantiateMVars (← goal.getType)
    let some kind ← classifyPeel? origTarget | return none
    match kind with
    | .pmfEq T L R =>
      let (LNorm, hL?) ← normalizePMFHead L
      let (RNorm, hR?) ← normalizePMFHead R
      let mut g := goal
      if hL?.isSome || hR?.isSome then
        let newT ← mkEq LNorm RNorm
        let hEq ← do
          let mut cur ← mkEq L R
          let mut acc? : Option Expr := none
          if let some hl := hL? then
            let fL ← withLocalDeclD `_L T fun x => do mkLambdaFVars #[x] (← mkEq x R)
            acc? := some (← mkCongrArg fL hl)
            cur ← mkEq LNorm R
          if let some hr := hR? then
            let fR ← withLocalDeclD `_R T fun x => do mkLambdaFVars #[x] (← mkEq LNorm x)
            acc? ← chainEqOpt origTarget newT acc? (some (← mkCongrArg fR hr))
          pure (acc?.getD (← mkEqRefl newT))
        g ← g.replaceTargetEq newT hEq
      let some (_, μL, fL, nL) ← parsePMFBind? LNorm | return none
      let some (_, μR, fR, nR) ← parsePMFBind? RNorm | return none
      unless ← withNewMCtxDepth <| withReducibleAndInstances (isDefEq μL μR) do return none
      let (chosenName, memName) := chooseBinderNames reqName? nL nR
      let lem ← mkAppM ``pmf_bind_congr_on_support #[μL, fL, fR]
      let .forallE _ premiseTy _ _ ← whnf (← inferType lem) | return none
      let m ← mkFreshExprSyntheticOpaqueMVar premiseTy (← g.getTag)
      g.assign (mkApp lem m)
      let (_, g2) ← m.mvarId!.intro chosenName
      let (_, g3) ← g2.intro memName
      return some g3
    | .evalDistEq L R =>
      let (LNorm, hL?) ← normalizeOCHead L
      let (RNorm, hR?) ← normalizeOCHead R
      let mut g := goal
      let mut curL := LNorm
      let mut curR := RNorm
      if let some hl := hL? then
        let newT ← mkAppM ``EvalDistEq #[LNorm, R]
        let fL ← withLocalDeclD `_L (← inferType L) fun x => do
          mkLambdaFVars #[x] (← mkAppM ``EvalDistEq #[x, R])
        g ← g.replaceTargetEq newT (← mkCongrArg fL hl)
      if let some hr := hR? then
        let newT ← mkAppM ``EvalDistEq #[curL, RNorm]
        let fR ← withLocalDeclD `_R (← inferType R) fun x => do
          mkLambdaFVars #[x] (← mkAppM ``EvalDistEq #[curL, x])
        g ← g.replaceTargetEq newT (← mkCongrArg fR hr)
      let some (_, mxL, fL, nL) ← parseOCBind? curL | return none
      let some (_, mxR, fR, nR) ← parseOCBind? curR | return none
      let mut mx := mxL; let mut f1 := fL; let mut f2 := fR; let mut b1 := nL; let mut b2 := nR
      if !(← withNewMCtxDepth <| withReducibleAndInstances (isDefEq mxL mxR)) then
        if let some (RSwapped, hRSwap) ← tryOCSwap? mxL curR then
          let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EvalDistEq #[curL, RSwapped]) (← g.getTag)
          g.assign (← mkAppM ``EvalDistEq.trans #[m, ← mkAppM ``EvalDistEq.symm #[hRSwap]])
          g := m.mvarId!
          let some (_, _, fR', nR') ← parseOCBind? RSwapped | return none
          f2 := fR'; b2 := nR'
        else if let some (LSwapped, hLSwap) ← tryOCSwap? mxR curL then
          let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EvalDistEq #[LSwapped, curR]) (← g.getTag)
          g.assign (← mkAppM ``EvalDistEq.trans #[hLSwap, m])
          g := m.mvarId!
          let some (_, mxL', fL', nL') ← parseOCBind? LSwapped | return none
          mx := mxL'; f1 := fL'; b1 := nL'
        else return none
      let (chosenName, memName) := chooseBinderNames reqName? b1 b2
      let [sub] ← g.apply (← mkConstWithFreshMVarLevels ``OracleComp.EvalDistEq.bind_congr_of_support)
        | return none
      let (_, g2) ← sub.intro chosenName
      let (_, g3) ← g2.intro memName
      return some g3
    | .evalDistMeasEq L R =>
      let (LNorm, hL?) ← normalizeOCHead L
      let (RNorm, hR?) ← normalizeOCHead R
      let mut g := goal
      let mut curL := LNorm
      let mut curR := RNorm
      let edFn := (← g.getType).cleanupAnnotations.getAppArgs[1]!.cleanupAnnotations.appFn!
      if let some hl := hL? then
        let newT ← mkEq (mkApp edFn LNorm) (mkApp edFn R)
        let fL ← withLocalDeclD `_L (← inferType L) fun x => do
          mkLambdaFVars #[x] (← mkEq (mkApp edFn x) (mkApp edFn R))
        g ← g.replaceTargetEq newT (← mkCongrArg fL hl)
      if let some hr := hR? then
        let newT ← mkEq (mkApp edFn curL) (mkApp edFn RNorm)
        let fR ← withLocalDeclD `_R (← inferType R) fun x => do
          mkLambdaFVars #[x] (← mkEq (mkApp edFn curL) (mkApp edFn x))
        g ← g.replaceTargetEq newT (← mkCongrArg fR hr)
      let some (_, mxL, fL, nL) ← parseOCBind? curL | return none
      let some (_, mxR, fR, nR) ← parseOCBind? curR | return none
      let mut mx := mxL; let mut f1 := fL; let mut f2 := fR; let mut b1 := nL; let mut b2 := nR
      if !(← withNewMCtxDepth <| withReducibleAndInstances (isDefEq mxL mxR)) then
        if let some (RSwapped, hRSwap) ← tryOCSwap? mxL curR then
          let hSwapEq ← mkAppM ``EvalDistEq.evalDist_eq #[hRSwap]
          let newT ← mkEq (mkApp edFn curL) (mkApp edFn RSwapped)
          let fR ← withLocalDeclD `_R (← inferType (mkApp edFn curR)) fun x => do
            mkLambdaFVars #[x] (← mkEq (mkApp edFn curL) x)
          g ← g.replaceTargetEq newT (← mkCongrArg fR hSwapEq)
          let some (_, _, fR', nR') ← parseOCBind? RSwapped | return none
          f2 := fR'; b2 := nR'
        else if let some (LSwapped, hLSwap) ← tryOCSwap? mxR curL then
          let hSwapEq ← mkAppM ``EvalDistEq.evalDist_eq #[hLSwap]
          let newT ← mkEq (mkApp edFn LSwapped) (mkApp edFn curR)
          let fL ← withLocalDeclD `_L (← inferType (mkApp edFn curL)) fun x => do
            mkLambdaFVars #[x] (← mkEq x (mkApp edFn curR))
          g ← g.replaceTargetEq newT (← mkCongrArg fL hSwapEq)
          let some (_, mxL', fL', nL') ← parseOCBind? LSwapped | return none
          mx := mxL'; f1 := fL'; b1 := nL'
        else return none
      let (chosenName, memName) := chooseBinderNames reqName? b1 b2
      let lem ← mkAppM ``OracleComp.evalDist_bind_congr_of_support #[mx, f1, f2]
      let .forallE _ premiseTy _ _ ← whnf (← inferType lem) | return none
      let m ← mkFreshExprSyntheticOpaqueMVar premiseTy (← g.getTag)
      g.assign (mkApp lem m)
      let (_, g2) ← m.mvarId!.intro chosenName
      let (_, g3) ← g2.intro memName
      return some g3
    | .boolDistEvalLe L R B =>
      let (LNorm, hL?) ← normalizeOCHead L
      let (RNorm, hR?) ← normalizeOCHead R
      let mut g := goal
      let mut curL := LNorm
      let mut curR := RNorm
      let mkGoalProp (x y : Expr) : MetaM Expr := do
        let bd ← mkAppM ``Measure.boolDist #[← mkAppM ``evalDist #[x], ← mkAppM ``evalDist #[y]]
        mkAppM ``LE.le #[bd, B]
      if let some hl := hL? then
        let newT ← mkGoalProp LNorm R
        let fL ← withLocalDeclD `_L (← inferType L) fun x => do mkLambdaFVars #[x] (← mkGoalProp x R)
        g ← g.replaceTargetEq newT (← mkCongrArg fL hl)
      if let some hr := hR? then
        let newT ← mkGoalProp curL RNorm
        let fR ← withLocalDeclD `_R (← inferType R) fun x => do mkLambdaFVars #[x] (← mkGoalProp curL x)
        g ← g.replaceTargetEq newT (← mkCongrArg fR hr)
      let some (_, mxL, fL, nL) ← parseOCBind? curL | return none
      let some (_, mxR, fR, nR) ← parseOCBind? curR | return none
      let mut mx := mxL; let mut f1 := fL; let mut f2 := fR; let mut b1 := nL; let mut b2 := nR
      if !(← withNewMCtxDepth <| withReducibleAndInstances (isDefEq mxL mxR)) then
        if let some (RSwapped, hRSwap) ← tryOCSwap? mxL curR then
          let hSwapEq ← mkAppM ``EvalDistEq.evalDist_eq #[hRSwap]
          let newT ← mkGoalProp curL RSwapped
          let fR ← withLocalDeclD `_R (← inferType (← mkAppM ``evalDist #[curR])) fun x => do
            let bd ← mkAppM ``Measure.boolDist #[← mkAppM ``evalDist #[curL], x]
            mkLambdaFVars #[x] (← mkAppM ``LE.le #[bd, B])
          g ← g.replaceTargetEq newT (← mkCongrArg fR hSwapEq)
          let some (_, _, fR', nR') ← parseOCBind? RSwapped | return none
          f2 := fR'; b2 := nR'
        else if let some (LSwapped, hLSwap) ← tryOCSwap? mxR curL then
          let hSwapEq ← mkAppM ``EvalDistEq.evalDist_eq #[hLSwap]
          let newT ← mkGoalProp LSwapped curR
          let fL ← withLocalDeclD `_L (← inferType (← mkAppM ``evalDist #[curL])) fun x => do
            let bd ← mkAppM ``Measure.boolDist #[x, ← mkAppM ``evalDist #[curR]]
            mkLambdaFVars #[x] (← mkAppM ``LE.le #[bd, B])
          g ← g.replaceTargetEq newT (← mkCongrArg fL hSwapEq)
          let some (_, mxL', fL', nL') ← parseOCBind? LSwapped | return none
          mx := mxL'; f1 := fL'; b1 := nL'
        else return none
      let (chosenName, memName) := chooseBinderNames reqName? b1 b2
      let lem ← mkAppOptM ``boolDist_evalDist_bind_le_of_support
        #[none, none, none, none, some mx, some f1, some f2, some B]
      let .forallE _ premiseTy _ _ ← whnf (← inferType lem) | return none
      let m ← mkFreshExprSyntheticOpaqueMVar premiseTy (← g.getTag)
      g.assign (mkApp lem m)
      let (_, g2) ← m.mvarId!.intro chosenName
      let (_, g3) ← g2.intro memName
      return some g3

private meta def peelOne? (goal : MVarId) (reqName? : Option Name) : MetaM (Option MVarId) := do
  let saved ← saveState
  match ← peelOneCore? goal reqName? with
  | some newGoal => return some newGoal
  | none =>
    saved.restore
    return none

/-- Binder name or `_` placeholder accepted by `peel_binds`. -/
syntax peelBinder := ident <|> "_"

/-- Peel shared leading bind stages on `𝒟[mx] = 𝒟[my]`, `mx =ᵈ my`,
`𝒟[mx].boolDist 𝒟[my] ≤ B`, or `PMF` equality goals, introducing each draw `x` and its support
hypothesis `x_mem`. Performs a 1-step adjacent independent bind swap when needed. -/
syntax (name := peelBinds) "peel_binds" (ppSpace colGt peelBinder)* : tactic

@[inherit_doc peelBinds]
elab_rules : tactic
  | `(tactic| peel_binds $binders*) => withMainContext do
    let mut goal ← getMainGoal
    let origTarget ← instantiateMVars (← goal.getType)
    unless (← classifyPeel? origTarget).isSome do
      throwError "peel_binds: expected a `𝒟[·] = 𝒟[·]`, `EvalDistEq` (`=ᵈ`), \
        `𝒟[·].boolDist 𝒟[·] ≤ B`, or `PMF` equality goal{indentExpr origTarget}"
    if binders.isEmpty then
      let mut count := 0
      while true do
        match ← peelOne? goal none with
        | some g' => goal := g'; count := count + 1
        | none => break
      if count == 0 then
        throwError "peel_binds: leading bind stages do not match and cannot be aligned by a \
          single independent swap{indentExpr (← goal.getType)}"
      replaceMainGoal [goal]
    else
      for bStx in binders do
        let bName : Name ← match bStx with
          | `(peelBinder| $id:ident) => pure id.getId
          | `(peelBinder| _) => pure `_
          | _ => throwUnsupportedSyntax
        match ← peelOne? goal (some bName) with
        | some g' => goal := g'
        | none =>
          throwError "peel_binds: could not peel stage `{bName}`{indentExpr (← goal.getType)}"
      replaceMainGoal [goal]

/-! ### `game_trans` implementation -/

private meta inductive HopMode where
  | boolDist
  | boolDistReal
  | etvDist (itemTy : Expr)
  | tvDist (itemTy : Expr)

private meta structure ParsedHopGoal where
  mode : HopMode
  start : Expr
  stop : Expr
  bound : Expr
  converted : Bool

private meta def isTrueSingleton (e : Expr) : Bool :=
  match_expr e.cleanupAnnotations with
  | Singleton.singleton _ _ _ t => t.cleanupAnnotations.isConstOf ``Bool.true
  | _ => false

private meta def prepareGameTransGoal (goal : MVarId) : MetaM (MVarId × ParsedHopGoal) :=
  goal.withContext do
    let orig ← instantiateMVars (← goal.getType)
    let p := orig.cleanupAnnotations
    if p.isAppOfArity ``LE.le 4 then
      let args := p.getAppArgs
      let lhsLe := args[2]!.cleanupAnnotations
      let rhsLe := args[3]!.cleanupAnnotations
      if lhsLe.isAppOfArity ``Measure.boolDist 2 then
        let bargs := lhsLe.getAppArgs
        return (goal, { mode := .boolDist, start := bargs[0]!, stop := bargs[1]!,
                        bound := rhsLe, converted := false })
      if lhsLe.isAppOfArity ``ENNReal.toReal 1 then
        let inner := lhsLe.getAppArgs[0]!.cleanupAnnotations
        if inner.isAppOfArity ``Measure.boolDist 2 then
          let bargs := inner.getAppArgs
          return (goal, { mode := .boolDistReal, start := bargs[0]!, stop := bargs[1]!,
                          bound := rhsLe, converted := false })
      if lhsLe.isAppOf ``measureETVDist && lhsLe.getAppNumArgs ≥ 2 then
        let margs := lhsLe.getAppArgs
        let a := margs[margs.size - 2]!
        let b := margs[margs.size - 1]!
        return (goal, { mode := .etvDist (← inferType a), start := a, stop := b,
                        bound := rhsLe, converted := false })
      if lhsLe.isAppOf ``measureTVDist && lhsLe.getAppNumArgs ≥ 2 then
        let margs := lhsLe.getAppArgs
        let a := margs[margs.size - 2]!
        let b := margs[margs.size - 1]!
        return (goal, { mode := .tvDist (← inferType a), start := a, stop := b,
                        bound := rhsLe, converted := false })
      -- `μ {true} ≤ ν {true} + B` or `μ {true} ≤ B`
      if lhsLe.isAppOfArity ``DFunLike.coe 6 && isTrueSingleton lhsLe.getAppArgs[5]! then
        let μ := lhsLe.getAppArgs[4]!
        if (← whnfR (← inferType μ)).isAppOf ``Measure then
          if rhsLe.isAppOfArity ``HAdd.hAdd 6 then
            let hargs := rhsLe.getAppArgs
            let s1 := hargs[4]!.cleanupAnnotations
            let s2 := hargs[5]!.cleanupAnnotations
            if s1.isAppOfArity ``DFunLike.coe 6 && isTrueSingleton s1.getAppArgs[5]! then
              let ν := s1.getAppArgs[4]!
              let [g'] ← goal.apply (← mkAppOptM ``apply_true_le_add_of_boolDist_le
                #[some μ, some ν, some s2])
                | throwError "game_trans: failed reducing `μ {true} ≤ ν {true} + B`"
              return (g', { mode := .boolDist, start := μ, stop := ν, bound := s2,
                            converted := true })
            if s2.isAppOfArity ``DFunLike.coe 6 && isTrueSingleton s2.getAppArgs[5]! then
              let ν := s2.getAppArgs[4]!
              let hComm ← mkAppM ``add_comm #[s2, s1]
              let newRhs := (← inferType hComm).getAppArgs[1]!
              let hEq ← mkCongrArg (mkApp3 p.getAppFn args[0]! args[1]! lhsLe) (← mkEqSymm hComm)
              let gSwap ← goal.replaceTargetEq
                (mkApp4 p.getAppFn args[0]! args[1]! lhsLe newRhs) hEq
              let [g'] ← gSwap.apply (← mkAppOptM ``apply_true_le_add_of_boolDist_le
                #[some μ, some ν, some s1])
                | throwError "game_trans: failed reducing `μ {true} ≤ B + ν {true}`"
              return (g', { mode := .boolDist, start := μ, stop := ν, bound := s1,
                            converted := true })
          let [g'] ← goal.apply (← mkAppOptM ``apply_true_le_of_boolDist_dirac_false
            #[some μ, some rhsLe])
            | throwError "game_trans: failed reducing `μ {true} ≤ B`"
          let diracFalse ← mkAppM ``Measure.dirac #[mkConst ``Bool.false]
          return (g', { mode := .boolDist, start := μ, stop := diracFalse, bound := rhsLe,
                        converted := true })
    throwError "game_trans: expected a `Measure.boolDist`, `(Measure.boolDist).toReal`, \
      `measureETVDist`, `measureTVDist`, or `μ {true} ≤ ...` goal{indentExpr orig}"

private meta def HopMode.itemType (m : HopMode) : MetaM Expr :=
  match m with
  | .boolDist | .boolDistReal => mkAppOptM ``Measure #[some (mkConst ``Bool), none]
  | .etvDist ty | .tvDist ty => pure ty

private meta def HopMode.boundType (m : HopMode) : Expr :=
  match m with
  | .boolDist | .etvDist _ => mkConst ``ENNReal
  | .boolDistReal | .tvDist _ => mkConst ``Real

private meta def HopMode.mkHopProp (m : HopMode) (a b ε : Expr) : MetaM Expr := do
  match m with
  | .boolDist => mkAppM ``LE.le #[← mkAppM ``Measure.boolDist #[a, b], ε]
  | .boolDistReal =>
    let bd ← mkAppM ``Measure.boolDist #[a, b]
    mkAppM ``LE.le #[← mkAppM ``ENNReal.toReal #[bd], ε]
  | .etvDist _ => mkAppM ``LE.le #[← mkAppM ``measureETVDist #[a, b], ε]
  | .tvDist _ => mkAppM ``LE.le #[← mkAppM ``measureTVDist #[a, b], ε]

private meta def runCleanProbe? {α : Type} (check : α → MetaM Bool) (act : TacticM α) :
    TacticM (Option α) := do
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let res ← Term.withoutErrToSorry act
    let probeMsgs ← Core.getMessageLog
    if probeMsgs.hasErrors || !(← check res) then
      saved.restore
      Core.setMessageLog savedMsgs
      return none
    Core.setMessageLog (savedMsgs ++ probeMsgs)
    return some res
  catch _ =>
    saved.restore
    Core.setMessageLog savedMsgs
    return none

private meta def tryElabTyped? (stx : Syntax) (ty : Expr) : TacticM (Option Expr) :=
  runCleanProbe?
    (fun e => do
      let tyInst ← instantiateMVars ty
      return !e.hasSorry && !tyInst.hasSorry && !e.hasExprMVar && !tyInst.hasExprMVar)
    do
      let v ← Term.elabTermEnsuringType stx (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v

private meta def matchEndpoints (x y a b : Expr) : MetaM Bool := do
  let saved ← saveState
  let ok ← withReducibleAndInstances (isDefEq x a <&&> isDefEq y b)
  unless ok do saved.restore
  return ok

private meta def assignZeroEqHop (hopGoal : MVarId) (mode : HopMode)
    (a εMVar hEq : Expr) : MetaM Unit := do
  let zeroExpr ← mkNumeral mode.boundType 0
  let _ ← isDefEq εMVar zeroExpr
  let reflHop ← match mode with
    | .boolDist => mkAppM ``le_of_eq #[← mkAppM ``Measure.boolDist_self #[a]]
    | .boolDistReal =>
      let hSelf ← mkAppM ``Measure.boolDist_self #[a]
      let hToReal ← mkCongrArg (mkConst ``ENNReal.toReal) hSelf
      mkAppM ``le_of_eq #[← mkEqTrans hToReal (mkConst ``ENNReal.toReal_zero)]
    | .etvDist _ => mkAppM ``le_of_eq #[← mkAppM ``measureETVDist_self #[a]]
    | .tvDist _ => mkAppM ``le_of_eq #[← mkAppM ``measureTVDist_self #[a]]
  let itemTy ← mode.itemType
  let motive ← withLocalDeclD `_X itemTy fun x => do
    mkLambdaFVars #[x] (← mode.mkHopProp a x zeroExpr)
  hopGoal.assign (← mkEqNDRec motive reflHop hEq)

private meta def mkCommEq (mode : HopMode) (a b : Expr) : MetaM Expr :=
  match mode with
  | .boolDist => mkAppM ``Measure.boolDist_comm #[a, b]
  | .boolDistReal => do mkCongrArg (mkConst ``ENNReal.toReal) (← mkAppM ``Measure.boolDist_comm #[a, b])
  | .etvDist _ => mkAppM ``measureETVDist_comm #[a, b]
  | .tvDist _ => mkAppM ``measureTVDist_comm #[a, b]

private meta def tryAssignElaboratedHop (hopGoal : MVarId) (mode : HopMode)
    (a b εMVar uExpr uTy : Expr) : MetaM Bool := do
  let tc := (← whnfR uTy).cleanupAnnotations
  -- `EvalDistEq` (`mx =ᵈ my`) as zero-error hop
  if tc.isAppOfArity ``EvalDistEq 9 then
    let args := tc.getAppArgs
    let mx := args[7]!; let my := args[8]!
    match mode with
    | .boolDist | .boolDistReal =>
      if a.cleanupAnnotations.isAppOf ``evalDist && b.cleanupAnnotations.isAppOf ``evalDist then
        let ma := a.cleanupAnnotations.appArg!; let mb := b.cleanupAnnotations.appArg!
        if ← matchEndpoints mx my ma mb then
          assignZeroEqHop hopGoal mode a εMVar (← mkAppM ``EvalDistEq.evalDist_eq #[uExpr])
          return true
        if ← matchEndpoints mx my mb ma then
          let hSym ← mkAppM ``EvalDistEq.symm #[uExpr]
          assignZeroEqHop hopGoal mode a εMVar (← mkAppM ``EvalDistEq.evalDist_eq #[hSym])
          return true
    | .etvDist _ | .tvDist _ =>
      if ← matchEndpoints mx my a b then
        let hZero ← match mode with
          | .etvDist _ =>
            let hEq ← mkAppM ``EvalDistEq.evalDist_eq #[uExpr]
            let hIff ← mkAppM ``measureETVDist_eq_zero_iff #[a, b]
            mkAppM ``le_of_eq #[← mkAppM ``Iff.mpr #[hIff, hEq]]
          | .tvDist _ =>
            let hEq ← mkAppM ``EvalDistEq.evalDist_eq #[uExpr]
            let hIff ← mkAppM ``measureTVDist_eq_zero_iff #[a, b]
            mkAppM ``le_of_eq #[← mkAppM ``Iff.mpr #[hIff, hEq]]
          | _ => unreachable!
        let zeroExpr ← mkNumeral mode.boundType 0
        let _ ← isDefEq εMVar zeroExpr
        hopGoal.assign hZero
        return true
      if ← matchEndpoints mx my b a then
        let uSym ← mkAppM ``EvalDistEq.symm #[uExpr]
        let hEq ← mkAppM ``EvalDistEq.evalDist_eq #[uSym]
        let hZero ← match mode with
          | .etvDist _ =>
            let hIff ← mkAppM ``measureETVDist_eq_zero_iff #[a, b]
            mkAppM ``le_of_eq #[← mkAppM ``Iff.mpr #[hIff, hEq]]
          | .tvDist _ =>
            let hIff ← mkAppM ``measureTVDist_eq_zero_iff #[a, b]
            mkAppM ``le_of_eq #[← mkAppM ``Iff.mpr #[hIff, hEq]]
          | _ => unreachable!
        let zeroExpr ← mkNumeral mode.boundType 0
        let _ ← isDefEq εMVar zeroExpr
        hopGoal.assign hZero
        return true
    return false
  -- Plain equality `x = y` as zero-error hop
  if tc.isAppOfArity ``Eq 3 then
    let args := tc.getAppArgs
    let x := args[1]!; let y := args[2]!
    if ← matchEndpoints x y a b then
      assignZeroEqHop hopGoal mode a εMVar uExpr
      return true
    if ← matchEndpoints x y b a then
      assignZeroEqHop hopGoal mode a εMVar (← mkEqSymm uExpr)
      return true
    return false
  -- Direct or reversed distance bound `d x y ≤ ε`
  if tc.isAppOfArity ``LE.le 4 then
    let args := tc.getAppArgs
    let lhs := args[2]!.cleanupAnnotations
    let epsRhs := args[3]!
    match mode with
    | .boolDist =>
      if lhs.isAppOfArity ``Measure.boolDist 2 then
        let x := lhs.getAppArgs[0]!; let y := lhs.getAppArgs[1]!
        if ← matchEndpoints x y a b then
          let _ ← isDefEq εMVar epsRhs; hopGoal.assign uExpr; return true
        if ← matchEndpoints x y b a then
          let _ ← isDefEq εMVar epsRhs
          hopGoal.assign (← mkAppM ``Eq.trans_le #[← mkCommEq mode a b, uExpr])
          return true
    | .boolDistReal =>
      if lhs.isAppOfArity ``ENNReal.toReal 1 then
        let inner := lhs.getAppArgs[0]!.cleanupAnnotations
        if inner.isAppOfArity ``Measure.boolDist 2 then
          let x := inner.getAppArgs[0]!; let y := inner.getAppArgs[1]!
          if ← matchEndpoints x y a b then
            let _ ← isDefEq εMVar epsRhs; hopGoal.assign uExpr; return true
          if ← matchEndpoints x y b a then
            let _ ← isDefEq εMVar epsRhs
            hopGoal.assign (← mkAppM ``Eq.trans_le #[← mkCommEq mode a b, uExpr])
            return true
    | .etvDist _ =>
      if lhs.isAppOf ``measureETVDist && lhs.getAppNumArgs ≥ 2 then
        let ma := lhs.getAppArgs
        let x := ma[ma.size - 2]!; let y := ma[ma.size - 1]!
        if ← matchEndpoints x y a b then
          let _ ← isDefEq εMVar epsRhs; hopGoal.assign uExpr; return true
        if ← matchEndpoints x y b a then
          let _ ← isDefEq εMVar epsRhs
          hopGoal.assign (← mkAppM ``Eq.trans_le #[← mkCommEq mode a b, uExpr])
          return true
    | .tvDist _ =>
      if lhs.isAppOf ``measureTVDist && lhs.getAppNumArgs ≥ 2 then
        let ma := lhs.getAppArgs
        let x := ma[ma.size - 2]!; let y := ma[ma.size - 1]!
        if ← matchEndpoints x y a b then
          let _ ← isDefEq εMVar epsRhs; hopGoal.assign uExpr; return true
        if ← matchEndpoints x y b a then
          let _ ← isDefEq εMVar epsRhs
          hopGoal.assign (← mkAppM ``Eq.trans_le #[← mkCommEq mode a b, uExpr])
          return true
  return false

private meta def solveHopGoalWith (hopGoal : MVarId) (mode : HopMode)
    (a b εMVar : Expr) (uStx : Syntax) : TacticM Unit := hopGoal.withContext do
  let hopTy ← instantiateMVars (← hopGoal.getType)
  let rawElab? ← runCleanProbe?
    (fun (e, ty) => pure (!e.hasSorry && !ty.hasSorry && !e.hasExprMVar && !ty.hasExprMVar))
    do
      let v ← Term.elabTerm uStx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars v
      let ty ← instantiateMVars (← inferType e)
      return (e, ty)
  if let some (uExpr, uTy) := rawElab? then
    if ← tryAssignElaboratedHop hopGoal mode a b εMVar uExpr uTy then
      return
    throwErrorAt uStx "game_trans: hop proof has type{indentExpr uTy}\n\
      which does not match expected hop{indentExpr hopTy}"
  if let some prf ← tryElabTyped? uStx hopTy then
    hopGoal.assign prf; return
  let revTy ← mode.mkHopProp b a εMVar
  if let some prfRev ← tryElabTyped? uStx revTy then
    hopGoal.assign (← mkAppM ``Eq.trans_le #[← mkCommEq mode a b, prfRev])
    return
  let eqAB ← mkEq a b
  let eqBA ← mkEq b a
  let hEq? ← match ← tryElabTyped? uStx eqAB with
    | some h => pure (some h)
    | none =>
      match ← tryElabTyped? uStx eqBA with
      | some hRev => pure (some (← mkEqSymm hRev))
      | none => pure none
  if let some hEq := hEq? then
    assignZeroEqHop hopGoal mode a εMVar hEq
    return
  let prf ← Term.elabTermEnsuringType uStx (some hopTy)
  Term.synthesizeSyntheticMVarsNoPostponing
  hopGoal.assign prf

private meta def tryAutoCloseBound (boundGoal : MVarId) (mode : HopMode)
    (sumExpr B : Expr) : TacticM Bool := boundGoal.withContext do
  let s ← instantiateMVars sumExpr
  let b ← instantiateMVars B
  if s.hasExprMVar || b.hasExprMVar then return false
  let saved ← saveState
  if ← withNewMCtxDepth (withReducibleAndInstances (isDefEq s b)) then
    let _ ← withReducibleAndInstances (isDefEq s b)
    boundGoal.assign (← mkAppM ``le_refl #[s])
    return true
  try
    Term.withoutErrToSorry do
      let instTy ← instantiateMVars (← boundGoal.getType)
      let bGoal ← boundGoal.replaceTargetDefEq instTy
      setGoals [bGoal]
      match mode with
      | .boolDistReal | .tvDist _ =>
        evalTactic (← `(tactic| apply le_of_eq; ring))
      | .boolDist | .etvDist _ =>
        evalTactic (← `(tactic|
          (try simp only [add_zero, zero_add]);
          (try exact le_rfl);
          (try (apply le_of_eq; with_reducible_and_instances ac_rfl))))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ =>
    saved.restore
    return false

/-- Bracketed or comma-separated list of intermediate games/measures for `game_trans`. -/
syntax gameTransMids := ("[" term,* "]") <|> (term,+)
/-- Bracketed list or single hop proof term for `game_trans ... using ...`. -/
syntax gameTransUsing := ("[" term,* "]") <|> term

/-- Chain triangle-inequality game hops across explicit intermediate measures/computations for
`Measure.boolDist`, `(Measure.boolDist).toReal`, `measureETVDist`, `measureTVDist`, and
`μ {true} ≤ ...`. Optional `using [h₀, h₁, ...]` discharges hops directly (use `_` to leave a hop
open), automatically handling symmetry and zero-error equalities (`=`, `=ᵈ`). -/
syntax (name := gameTrans) "game_trans" (ppSpace colGt gameTransMids)?
  (colGt " using " gameTransUsing)? : tactic

private meta def extractTermArrayMids (stx? : Option (TSyntax ``gameTransMids)) :
    TacticM (Array Syntax) := do
  let some stx := stx? | return #[]
  match stx with
  | `(gameTransMids| [$ts,*]) => return ts.getElems.map (·.raw)
  | `(gameTransMids| $ts:term,*) => return ts.getElems.map (·.raw)
  | _ => throwUnsupportedSyntax

private meta def extractTermArrayUsing (stx? : Option (TSyntax ``gameTransUsing)) :
    TacticM (Option (Array Syntax)) := do
  let some stx := stx? | return none
  match stx with
  | `(gameTransUsing| [$ts,*]) => return some (ts.getElems.map (·.raw))
  | `(gameTransUsing| $t:term) => return some #[t.raw]
  | _ => throwUnsupportedSyntax

@[inherit_doc gameTrans]
elab_rules : tactic
  | `(tactic| game_trans $[$mids?]? $[using $using?]?) => withMainContext do
    let origGoals ← getUnsolvedGoals
    let mainGoal ← getMainGoal
    let siblingGoals := origGoals.drop 1
    let midStxs ← extractTermArrayMids mids?
    let usingStxs? ← extractTermArrayUsing using?
    let (curGoal, info) ← prepareGameTransGoal mainGoal
    if midStxs.isEmpty && usingStxs?.isNone then
      unless info.converted do
        throwError "game_trans: supply at least one intermediate game/measure or `using [h]`"
      setGoals (curGoal :: siblingGoals)
      return
    curGoal.withContext do
      let itemTy ← info.mode.itemType
      let mut pts : Array Expr := #[info.start]
      for mStx in midStxs do
        let gExpr ← Term.elabTermEnsuringType mStx (some itemTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        pts := pts.push (← instantiateMVars gExpr)
      pts := pts.push info.stop
      let numHops := pts.size - 1
      if let some uArr := usingStxs? then
        if uArr.size != numHops then
          throwError "game_trans: {midStxs.size} intermediate item(s) produce {numHops} hop(s), \
            but `using` supplied {uArr.size} term(s)"
      let boundTy := info.mode.boundType
      let mut epsMVars : Array Expr := #[]
      let mut hopGoals : Array MVarId := #[]
      let mut hopProofs : Array Expr := #[]
      for i in [0:numHops] do
        let eps ← mkFreshExprMVar boundTy .natural (Name.mkSimple s!"ε_{i}")
        let hopProp ← info.mode.mkHopProp pts[i]! pts[i + 1]! eps
        let hopMVar ← mkFreshExprSyntheticOpaqueMVar hopProp (Name.mkSimple s!"hop_{i}")
        epsMVars := epsMVars.push eps
        hopGoals := hopGoals.push hopMVar.mvarId!
        hopProofs := hopProofs.push hopMVar
      let mut sumExpr := epsMVars[0]!
      for i in [1:numHops] do
        sumExpr ← mkAppM ``HAdd.hAdd #[sumExpr, epsMVars[i]!]
      let boundProp ← mkAppM ``LE.le #[sumExpr, info.bound]
      let boundMVar ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
      let mut accPrf := hopProofs[0]!
      for i in [1:numHops] do
        accPrf ← match info.mode with
          | .boolDist =>
            mkAppM ``boolDist_triangle_add #[pts[0]!, pts[i]!, pts[i + 1]!, accPrf, hopProofs[i]!]
          | .boolDistReal =>
            mkAppM ``toReal_boolDist_triangle_add
              #[pts[0]!, pts[i]!, pts[i + 1]!, accPrf, hopProofs[i]!]
          | .etvDist _ =>
            mkAppM ``measureETVDist_triangle_add
              #[pts[0]!, pts[i]!, pts[i + 1]!, accPrf, hopProofs[i]!]
          | .tvDist _ =>
            mkAppM ``measureTVDist_triangle_add
              #[pts[0]!, pts[i]!, pts[i + 1]!, accPrf, hopProofs[i]!]
      let fullPrf ← mkAppM ``le_trans #[accPrf, boundMVar]
      curGoal.assign fullPrf
      let mut remainingHops : List MVarId := []
      if let some uArr := usingStxs? then
        for i in [0:numHops] do
          let uStx := uArr[i]!
          if uStx.isOfKind ``Lean.Parser.Term.hole then
            remainingHops := remainingHops ++ [hopGoals[i]!]
          else
            solveHopGoalWith hopGoals[i]! info.mode pts[i]! pts[i + 1]! epsMVars[i]! uStx
      else
        remainingHops := hopGoals.toList
      let boundClosed ← if remainingHops.isEmpty then
          tryAutoCloseBound boundMVar.mvarId! info.mode sumExpr info.bound
        else
          pure false
      let mut finalNewGoals := remainingHops
      if !boundClosed then
        let instBoundTy ← instantiateMVars (← boundMVar.mvarId!.getType)
        let bGoal ← boundMVar.mvarId!.replaceTargetDefEq instBoundTy
        finalNewGoals := finalNewGoals ++ [bGoal]
      setGoals (finalNewGoals ++ siblingGoals)

end Computational.Proofs.Tactics.GameHop
