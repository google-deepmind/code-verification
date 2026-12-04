/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.AdvTransfer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSize -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2On -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFSampR -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import

/-!
# Type-Directed `.pbytesTakeK` Challenger-Input Clamping for Canonical PQXDH Reductions (`PqCanonClampIn`)

Untrusted proof module (`std3` axioms only). Normalizes fixed-width `PB k` and `PB k₁ × PB k₂`
challenger inputs (`rIn` on `.init`, and `rIn2` on Stage-2 `.resume` and `.finish`) using
`AtomicPureOp.pbytesTakeK k k` (`bs.take k`), while acting as literal syntactic identity on `.unit`
and `.opt _`:

1. **Worst-case `chain_halts` safety at `w = 192, n = 2 ^ 130` (`SR-03` Flag `(e)`):**
   For every input `x` with `|encode x| ≤ nIO` (including unhonest `~2^130`-bit byte strings),
   `(clampIn1 R).init` evaluates `R.init` on `clampFixedVal rIn x`, whose byte-string components
   have length `≤ k` (`32`, `(32, 32)`, `(1568, 3168)`), and `(clampIn2 R).resume` and
   `(clampIn2 R).finish` evaluate `R.resume` and `R.finish` on `clampFixedVal rIn2 y`, whose
   byte-string components have length `≤ k` (`(32, 1568)`).
2. **Exact observational identity under `*InHonest` (`SigInHonest`, `GdhInHonest`, `CkInHonest`,
   `ShcrIn₁Honest`, `ShcrIn₂Honest`, `UnitInHonest`):**
   Whenever `clampFixedHonest rIn x` holds (`bs.length ≤ k`), `clampFixedVal rIn x = x`, so
   `(clampIn1 R).eval Adv x = R.eval Adv x`, `(clampIn2 R).eval1 Adv x = R.eval1 Adv x`, and
   `(clampIn2 R).eval2 m y = R.eval2 m y`.
3. **Static compiler-table & size preservation:**
   `clampFixedE` uses only `.pbytesTakeK k k` (`pqMFOpB = true`, `pqAuthMFOpB = true`, `0` literal
   bytes, `0` queries, `0` samples), preserving `redOpsB pqMFOpB`, `redOps2B pqMFOpB`,
   `redOpsB pqAuthMFOpB`, `RedQueriesIn`, `RedQueriesIn2`, `compSamps`, `compQueries`, and
   `totalQueries`, while adding at most constant AST nodes/cost/size (`≤ 25` nodes, `≤ 10000` cost).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn

open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Mid Ops PB Sig
  Ty TwoStageCostedReduction Var pqAtomicOps pqAtomicSig pqPrimIface pqSigAndDdhIface)
open _root_.SignalPqxdh (Bytes CryptoWellFormedPrimitivesδ Primitives)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 shcrYOK)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security.RAM (ramWireMin)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_cost compRename_eval
  compRename_queries exprRename exprRename_cost exprRename_eval liftRen)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampR reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps pqTightExprLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2
  pqSigDdhQueryToAuth pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CkInHonest GdhInHonest
  ShcrIn₁Honest ShcrIn₂Honest SigInHonest UnitInHonest keyIndNIO authNIO)
open _root_.MainSecurity (BitCodec RAMWordWindow RAMWidthOK)

/-! ## 1. Type-Directed Fixed-Width `PB` Normalizer (`needsClamp`, `clampFixedE`, `clampFixedVal`) -/

/-- Decides whether `t : Ty pqAtomicSig` contains fixed-width `.base (.pbytes k)` leaves to clamp
(`true` on `PB k` and `PB k₁ × PB k₂`; `false` on `.unit` and `.opt _`). -/
@[expose] def needsClamp : Ty pqAtomicSig → Bool
  | .base (.pbytes _) => true
  | .prod a b => needsClamp a || needsClamp b
  | _ => false

/-- Type-directed expression normalizer clamping `.base (.pbytes k)` via `.pbytesTakeK k k` and
recursing through `.prod a b`. -/
@[expose] def clampFixedE {Γ : List (Ty pqAtomicSig)} :
    (t : Ty pqAtomicSig) → Expr pqAtomicOps Γ t → Expr pqAtomicOps Γ t
  | .base (.pbytes k), e => @Expr.op pqAtomicSig pqAtomicOps Γ (AtomicPureOp.pbytesTakeK k k) e
  | .prod a b, e => .pair (clampFixedE a (.fst e)) (clampFixedE b (.snd e))
  | _, e => e

/-- Semantic value-level counterpart of `clampFixedE`. -/
@[expose] def clampFixedVal : (t : Ty pqAtomicSig) → t.denote → t.denote
  | .base (.pbytes k), x => x.take k
  | .prod a b, x => (clampFixedVal a x.1, clampFixedVal b x.2)
  | _, x => x

/-- Pointwise fixed-width length bound satisfied unconditionally by `clampFixedVal t x` and
equivalent to `*InHonest` on all fixed-width `PB` challenger inputs. -/
@[expose] def clampFixedBounded : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base (.pbytes k), x => x.length ≤ k
  | .prod a b, x => clampFixedBounded a x.1 ∧ clampFixedBounded b x.2
  | _, _ => True

@[simp] theorem clampFixedE_eval {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig)
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) :
    (clampFixedE t e).eval ρ = clampFixedVal t (e.eval ρ) := by
  induction t with
  | base s =>
      cases s <;>
        simp [clampFixedE, clampFixedVal, Expr.eval, pqAtomicOps, ReductionDsl.atomicPureOps,
          AtomicPureOp.eval]
  | prod a b iha ihb =>
      simp only [clampFixedE, clampFixedVal, Expr.eval]
      exact Prod.ext (iha (.fst e)) (ihb (.snd e))
  | _ => rfl

theorem clampFixedVal_bounded (t : Ty pqAtomicSig) (x : t.denote) :
    clampFixedBounded t (clampFixedVal t x) := by
  induction t with
  | base s =>
      cases s with
      | pbytes k => exact List.length_take_le k x
      | _ => trivial
  | prod a b iha ihb =>
      exact ⟨iha x.1, ihb x.2⟩
  | _ => trivial

theorem clampFixedVal_eq_self {t : Ty pqAtomicSig} {x : t.denote}
    (hx : clampFixedBounded t x) :
    clampFixedVal t x = x := by
  induction t with
  | base s =>
      cases s with
      | pbytes k => exact List.take_of_length_le hx
      | _ => rfl
  | prod a b iha ihb =>
      rcases x with ⟨x₁, x₂⟩
      exact Prod.ext (iha hx.1) (ihb hx.2)
  | _ => rfl

theorem clampFixedBounded_sig {pk : Bytes} (h : SigInHonest pk) :
    clampFixedBounded (PB 32) pk := h

theorem clampFixedBounded_gdh {uv : Bytes × Bytes} (h : GdhInHonest uv) :
    clampFixedBounded (.prod (PB 32) (PB 32)) uv := h

theorem clampFixedBounded_ck {mc : Bytes × Bytes} (h : CkInHonest mc) :
    clampFixedBounded (.prod (PB 32) (PB 32)) mc := h

theorem clampFixedBounded_shcr1 {ps : Bytes × Bytes} (h : ShcrIn₁Honest ps) :
    clampFixedBounded (.prod (PB 1568) (PB 3168)) ps := h

theorem clampFixedBounded_of_shcrYOK {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {y : Bytes × Bytes} (hy : shcrYOK P y) :
    clampFixedBounded (.prod (PB 32) (PB 1568)) y := by
  obtain ⟨pk, r, he⟩ := hy
  have h := hP.kemEncaps_len pk r y.1 y.2 he
  exact ⟨h.1.le, h.2.le⟩

/-! ## 2. Phase & Reduction Clamping Combinators (`clampPhase1`, `clampPhase3`, `clampIn1`, `clampIn2`) -/

/-- Variable renaming mapping `[t₀]` to the newly bound clamped variable `.zero` in `[t₀, t₀]`. -/
@[expose] def renClamp1 {t₀ : Ty pqAtomicSig} :
    ∀ {u : Ty pqAtomicSig}, Var [t₀] u → Var [t₀, t₀] u
  | _, .zero => .zero

/-- Variable renaming mapping `[t₀, t₁, t₂]` to `[t₂, t₀, t₁, t₂]` with `t₂` redirected to the
newly bound clamped variable `.zero`. -/
@[expose] def renClamp3 {t₀ t₁ t₂ : Ty pqAtomicSig} :
    ∀ {u : Ty pqAtomicSig}, Var [t₀, t₁, t₂] u → Var [t₂, t₀, t₁, t₂] u
  | _, .zero => .succ .zero
  | _, .succ .zero => .succ (.succ .zero)
  | _, .succ (.succ .zero) => .zero

/-- Clamps the sole argument of a `[rIn]` phase (`init`) when `needsClamp rIn = true`; literal
identity when `needsClamp rIn = false` (`.unit`). -/
@[expose] def clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    Comp pqAtomicOps I [rIn] out :=
  if needsClamp rIn then
    .bind (.ret (clampFixedE rIn (.var .zero))) (compRename renClamp1 c)
  else
    c

/-- Clamps the 3rd argument (`rIn2`) of a `[t₀, t₁, rIn2]` phase (`resume` / `finish`) when
`needsClamp rIn2 = true`; literal identity when `needsClamp rIn2 = false` (`.opt _`). -/
@[expose] def clampPhase3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    Comp pqAtomicOps I [t₀, t₁, rIn2] out :=
  if needsClamp rIn2 then
    .bind (.ret (clampFixedE rIn2 (.var (.succ (.succ .zero))))) (compRename renClamp3 c)
  else
    c

/-- **1-stage challenger-input clamping wrapper (`clampIn1`):** normalizes `R.init` via
`clampPhase1`, leaving `R.σ`, `R.handle`, and `R.finish` definitionally unchanged (`rfl`). -/
@[reducible, expose] def clampIn1 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps I G Cd rIn aIn aOut out where
  σ := R.σ
  init := clampPhase1 R.init
  handle := R.handle
  finish := R.finish

/-- **2-stage challenger-input clamping wrapper (`clampIn2`):** normalizes `R.init` on `rIn` via
`clampPhase1` and both `R.resume` and `R.finish` on `rIn2` via `clampPhase3`, leaving `R.σ`, `R.π`,
`R.handlePre`, `R.chDone`, and `R.handlePost` definitionally unchanged (`rfl`). -/
@[reducible, expose] def clampIn2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out where
  σ := R.σ
  π := R.π
  init := clampPhase1 R.init
  handlePre := R.handlePre
  chDone := R.chDone
  resume := clampPhase3 R.resume
  handlePost := R.handlePost
  finish := clampPhase3 R.finish

/-! ## 3. Exact Evaluation Semantics (`clampPhase1_eval`, `clampPhase3_eval`, `clampIn1_eval`, `clampIn2_eval*`) -/

theorem clampFixedVal_of_not_needsClamp {t : Ty pqAtomicSig} (hn : needsClamp t = false)
    (x : t.denote) :
    clampFixedVal t x = x := by
  induction t with
  | base s =>
      cases s with
      | pbytes _ => simp [needsClamp] at hn
      | _ => rfl
  | prod a b iha ihb =>
      simp only [needsClamp, Bool.or_eq_false_iff] at hn
      rcases x with ⟨x₁, x₂⟩
      exact Prod.ext (iha hn.1 x₁) (ihb hn.2 x₂)
  | _ => rfl

@[simp] theorem clampPhase1_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) (x : rIn.denote) :
    (clampPhase1 c).eval (.cons x .nil) = c.eval (.cons (clampFixedVal rIn x) .nil) := by
  unfold clampPhase1
  by_cases hn : needsClamp rIn = true
  · simp only [hn, ↓reduceIte, Comp.eval, pure_bind, clampFixedE_eval, Expr.eval, Env.get]
    exact compRename_eval c renClamp1 (.cons (clampFixedVal rIn x) .nil)
      (.cons (clampFixedVal rIn x) (.cons x .nil)) fun {u} v => by
        cases v with
        | zero => rfl
        | succ v' => cases v'
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn]

@[simp] theorem clampPhase3_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : rIn2.denote) :
    (clampPhase3 c).eval (.cons v₀ (.cons v₁ (.cons y .nil))) =
      c.eval (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil))) := by
  unfold clampPhase3
  by_cases hn : needsClamp rIn2 = true
  · simp only [hn, ↓reduceIte, Comp.eval, pure_bind, clampFixedE_eval, Expr.eval, Env.get]
    exact compRename_eval c renClamp3
      (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil)))
      (.cons (clampFixedVal rIn2 y) (.cons v₀ (.cons v₁ (.cons y .nil))))
      fun {u} v => by
        cases v with
        | zero => rfl
        | succ v' =>
          cases v' with
          | zero => rfl
          | succ v'' =>
            cases v'' with
            | zero => rfl
            | succ v''' => cases v'''
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn]

theorem clampIn1_eval_eq_clamped {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (clampIn1 R).eval Adv x = R.eval Adv (clampFixedVal rIn x) := by
  unfold CostedReduction.eval CostedReduction.impl clampIn1
  dsimp only
  rw [clampPhase1_eval]

theorem clampIn1_eval {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) {x : rIn.denote}
    (hx : clampFixedBounded rIn x) :
    (clampIn1 R).eval Adv x = R.eval Adv x := by
  rw [clampIn1_eval_eq_clamped, clampFixedVal_eq_self hx]

theorem clampIn2_run1 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : Nat)
    (s0 : R.σ.denote) :
    (clampIn2 R).run1 dflt oa fuel s0 = R.run1 dflt oa fuel s0 := by
  induction oa using OracleComp.inductionOn generalizing fuel s0 with
  | pure _ => rfl
  | query_bind q k ih =>
      rcases q with u | t
      · simp only [TwoStageCostedReduction.run1, construct_query_bind]
        exact bind_congr fun v => ih v fuel s0
      · cases fuel with
        | zero => rfl
        | succ f' =>
            unfold TwoStageCostedReduction.run1
            rw [construct_query_bind, construct_query_bind]
            dsimp only [clampIn2]
            refine bind_congr fun r => ?_
            rcases r with ⟨v, s'⟩ | ⟨_, _, _⟩
            · exact ih (Cd.rdec t v) f' s'
            · rfl

theorem clampIn2_eval1_eq_clamped {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (fuel : Nat) (dflt : aOut.denote) :
    (clampIn2 R).eval1 Adv x fuel dflt = R.eval1 Adv (clampFixedVal rIn x) fuel dflt := by
  have hr := fun (p : (aIn.prod R.σ).denote) => clampIn2_run1 R dflt (Adv p.1) fuel p.2
  cases R
  unfold TwoStageCostedReduction.eval1 clampIn2
  dsimp only at hr ⊢
  rw [clampPhase1_eval]
  refine bind_congr fun p => ?_
  rw [hr p]
  refine bind_congr fun m => ?_
  cases m <;> rfl

theorem clampIn2_eval1 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) {x : rIn.denote}
    (hx : clampFixedBounded rIn x) (fuel : Nat) (dflt : aOut.denote) :
    (clampIn2 R).eval1 Adv x fuel dflt = R.eval1 Adv x fuel dflt := by
  rw [clampIn2_eval1_eq_clamped, clampFixedVal_eq_self hx]

theorem clampIn2_eval2_eq_clamped {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote)
    (fuel : Nat) (dflt : aOut.denote) :
    (clampIn2 R).eval2 m y fuel dflt = R.eval2 m (clampFixedVal rIn2 y) fuel dflt := by
  unfold TwoStageCostedReduction.eval2 clampIn2
  dsimp only
  cases m with
  | done b s =>
      simp only [pure_bind, clampPhase3_eval]
  | paused t c p s k =>
      simp only [clampPhase3_eval]

theorem clampIn2_eval2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) {y : rIn2.denote}
    (hy : clampFixedBounded rIn2 y) (fuel : Nat) (dflt : aOut.denote) :
    (clampIn2 R).eval2 m y fuel dflt = R.eval2 m y fuel dflt := by
  rw [clampIn2_eval2_eq_clamped, clampFixedVal_eq_self hy]

theorem runEqD2_clampIn2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {Good₁ : QueryImpl T ProbComp → Prop} {Good₂ : ImplClass T}
    {YOK : rIn2.denote → Prop} (hYOK : ∀ y, YOK y → clampFixedBounded rIn2 y)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) {x : rIn.denote}
    (hx : clampFixedBounded rIn x) (fuel₁ fuel₂ : Nat) (dflt : aOut.denote) :
    RunEqD2 Good₁ Good₂ YOK
      ((clampIn2 R).eval1 Adv x fuel₁ dflt)
      (fun m y => (clampIn2 R).eval2 m y fuel₂ dflt)
      (R.eval1 Adv x fuel₁ dflt)
      (fun m y => R.eval2 m y fuel₂ dflt) := by
  intro impl _ β Φ hΦ
  rw [clampIn2_eval1 R Adv hx fuel₁ dflt]
  refine EvalDistEq.bind_right _ fun o => hΦ o.1 _ _ fun y hy => ?_
  dsimp only
  rw [clampIn2_eval2 R o.2 (hYOK y hy) fuel₂ dflt]
  exact RunEqD.refl _

/-! ## 4. Operator Filters, Query Predicates, Query Counts, Size & Cost Preservation -/

@[simp] theorem exprRename_size {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    (exprRename ξ e).size = e.size := by
  induction e generalizing Δ <;> simp [exprRename, Expr.size, *]

@[simp] theorem compRename_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (compRename ξ c).size = c.size := by
  induction c generalizing Δ <;> simp [compRename, Comp.size, *]

@[simp] theorem exprRename_opsB {S : Sig} {O : Ops S} (p : O.Op → Bool)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    exprOpsB p (exprRename ξ e) = exprOpsB p e := by
  induction e generalizing Δ <;> simp [exprRename, exprOpsB, *]

@[simp] theorem compRename_opsB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compOpsB p (compRename ξ c) = compOpsB p c := by
  induction c generalizing Δ <;> simp [compRename, compOpsB, exprRename_opsB, *]

@[simp] theorem compRename_samps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compSamps (compRename ξ c) = compSamps c := by
  induction c generalizing Δ <;> simp [compRename, compSamps, *]

@[simp] theorem compRename_compQueries {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compQueries (compRename ξ c) = compQueries c := by
  induction c generalizing Δ <;> simp [compRename, compQueries, *]

@[simp] theorem exprRename_opW {S : Sig} {O : Ops S} (W : O.Op → Nat)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    exprOpW W (exprRename ξ e) = exprOpW W e := by
  induction e generalizing Δ <;> simp [exprRename, exprOpW, *]

@[simp] theorem compRename_opW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (W : O.Op → Nat) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compOpW W (compRename ξ c) = compOpW W c := by
  induction c generalizing Δ <;> simp [compRename, compOpW, exprRename_opW, *]

@[simp] theorem exprRename_pqTightLen {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    pqTightExprLen (exprRename ξ e) = pqTightExprLen e := by
  induction e generalizing Δ <;> simp [exprRename, pqTightExprLen, *]

theorem compRename_queriesIn {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (Q : I.Tag → Prop) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps I Γ t) :
    QueriesIn Q (compRename ξ c) ↔ QueriesIn Q c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => simp [compRename, QueriesIn]
  | query _ _ => simp [compRename, QueriesIn]
  | bind _ _ ih1 ih2 => simp [compRename, QueriesIn, ih1, ih2]
  | ite _ _ _ ih1 ih2 => simp [compRename, QueriesIn, ih1, ih2]
  | caseOpt _ _ _ ih1 ih2 => simp [compRename, QueriesIn, ih1, ih2]
  | caseSum _ _ _ ih1 ih2 => simp [compRename, QueriesIn, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [compRename, QueriesIn, ih]

theorem exprOpsB_clampFixedE {p : AtomicPureOp → Bool}
    (hp : ∀ k : ℕ+, p (.pbytesTakeK k k) = true) {Γ : List (Ty pqAtomicSig)}
    (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t) :
    exprOpsB p (clampFixedE t e) = exprOpsB p e := by
  induction t with
  | base s =>
      cases s with
      | pbytes k => simp [clampFixedE, exprOpsB, hp k]
      | _ => rfl
  | prod a b iha ihb =>
      simp [clampFixedE, exprOpsB, iha (.fst e), ihb (.snd e), Bool.and_self]
  | _ => rfl

@[simp] theorem compOpsB_clampPhase1 {p : AtomicPureOp → Bool}
    (hp : ∀ k : ℕ+, p (.pbytesTakeK k k) = true) {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    compOpsB p (clampPhase1 c) = compOpsB p c := by
  unfold clampPhase1
  split_ifs
  · simp [compOpsB, exprOpsB_clampFixedE hp, exprOpsB]
  · rfl

@[simp] theorem compOpsB_clampPhase3 {p : AtomicPureOp → Bool}
    (hp : ∀ k : ℕ+, p (.pbytesTakeK k k) = true) {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    compOpsB p (clampPhase3 c) = compOpsB p c := by
  unfold clampPhase3
  split_ifs
  · simp [compOpsB, exprOpsB_clampFixedE hp, exprOpsB]
  · rfl

theorem redOpsB_pqMFOpB_clampIn1 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (clampIn1 R) = redOpsB pqMFOpB R := by
  simp [redOpsB, clampIn1, compOpsB_clampPhase1 (p := pqMFOpB) (fun _ => rfl)]

theorem redOpsB_pqAuthMFOpB_clampIn1 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    redOpsB pqAuthMFOpB (clampIn1 R) = redOpsB pqAuthMFOpB R := by
  simp [redOpsB, clampIn1, compOpsB_clampPhase1 (p := pqAuthMFOpB) (fun _ => rfl)]

theorem redOps2B_pqMFOpB_clampIn2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqMFOpB (clampIn2 R) = redOps2B pqMFOpB R := by
  simp [redOps2B, clampIn2, compOpsB_clampPhase1 (p := pqMFOpB) (fun _ => rfl),
    compOpsB_clampPhase3 (p := pqMFOpB) (fun _ => rfl)]

theorem redOps2B_pqAuthMFOpB_clampIn2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqAuthMFOpB (clampIn2 R) = redOps2B pqAuthMFOpB R := by
  simp [redOps2B, clampIn2, compOpsB_clampPhase1 (p := pqAuthMFOpB) (fun _ => rfl),
    compOpsB_clampPhase3 (p := pqAuthMFOpB) (fun _ => rfl)]

theorem queriesIn_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (Q : I.Tag → Prop) {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    QueriesIn Q (clampPhase1 c) ↔ QueriesIn Q c := by
  unfold clampPhase1
  split_ifs <;> simp [QueriesIn, compRename_queriesIn]

theorem queriesIn_clampPhase3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (Q : I.Tag → Prop) {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    QueriesIn Q (clampPhase3 c) ↔ QueriesIn Q c := by
  unfold clampPhase3
  split_ifs <;> simp [QueriesIn, compRename_queriesIn]

theorem redQueriesIn_clampIn1 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (Q : I.Tag → Prop) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (h : RedQueriesIn Q R) :
    RedQueriesIn Q (clampIn1 R) :=
  ⟨(queriesIn_clampPhase1 Q R.init).mpr h.init, h.handle, h.finish⟩

theorem redQueriesIn2_clampIn2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (Q : I.Tag → Prop) (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (h : RedQueriesIn2 Q R) :
    RedQueriesIn2 Q (clampIn2 R) :=
  ⟨(queriesIn_clampPhase1 Q R.init).mpr h.init, h.handlePre, h.chDone,
   (queriesIn_clampPhase3 Q R.resume).mpr h.resume, h.handlePost,
   (queriesIn_clampPhase3 Q R.finish).mpr h.finish⟩

@[simp] theorem compSamps_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    compSamps (clampPhase1 c) = compSamps c := by
  unfold clampPhase1; split_ifs <;> simp [compSamps]

@[simp] theorem compSamps_clampPhase3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    compSamps (clampPhase3 c) = compSamps c := by
  unfold clampPhase3; split_ifs <;> simp [compSamps]

@[simp] theorem compQueries_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    compQueries (clampPhase1 c) = compQueries c := by
  unfold clampPhase1; split_ifs <;> simp [compQueries]

@[simp] theorem compQueries_clampPhase3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    compQueries (clampPhase3 c) = compQueries c := by
  unfold clampPhase3; split_ifs <;> simp [compQueries]

@[simp] theorem queries_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wt : I.Tag → Nat) (ws : I.smp.Samp → Nat) {rIn out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [rIn] out) :
    (clampPhase1 c).queries wt ws = c.queries wt ws := by
  unfold clampPhase1; split_ifs <;> simp [Comp.queries, compRename_queries]

@[simp] theorem queries_clampPhase3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wt : I.Tag → Nat) (ws : I.smp.Samp → Nat) {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    (clampPhase3 c).queries wt ws = c.queries wt ws := by
  unfold clampPhase3; split_ifs <;> simp [Comp.queries, compRename_queries]

@[simp] theorem totalQueries_clampIn1 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (wt : I.Tag → Nat) (ws : I.smp.Samp → Nat)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (q : Nat) :
    (clampIn1 R).totalQueries wt ws q = R.totalQueries wt ws q := by
  simp [CostedReduction.totalQueries, clampIn1]

@[simp] theorem totalQueries_clampIn2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (wt : I.Tag → Nat) (ws : I.smp.Samp → Nat)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) (q : Nat) :
    (clampIn2 R).totalQueries wt ws q = R.totalQueries wt ws q := by
  simp [TwoStageCostedReduction.totalQueries, clampIn2]

/-- Exact syntactic commutation of `reSampC`, `pqSigDdhToAuthC`, and `pqPrimToAuthC` with
`compRename`, `clampPhase1`, `clampPhase3`, `clampIn1`, and `clampIn2`. -/
@[simp] theorem reSampC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps I Γ t) :
    reSampC f (compRename ξ c) = compRename ξ (reSampC f c) := by
  induction c generalizing Δ <;> simp [reSampC, compRename, *] <;> rfl

@[simp] theorem reSampC_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    reSampC f (clampPhase1 c) = clampPhase1 (reSampC f c) := by
  unfold clampPhase1
  split_ifs <;> simp [reSampC, reSampC_compRename]

@[simp] theorem reSampC_clampPhase3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    reSampC f (clampPhase3 c) = clampPhase3 (reSampC f c) := by
  unfold clampPhase3
  split_ifs <;> simp [reSampC, reSampC_compRename]

@[simp] theorem pqSigDdhToAuthC_compRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    pqSigDdhToAuthC (compRename ξ c) = compRename ξ (pqSigDdhToAuthC c) := by
  induction c generalizing Δ with
  | query g e => rcases g with _ | (_ | ⟨⟩) <;> rfl
  | _ => simp [pqSigDdhToAuthC, compRename, *]

@[simp] theorem pqSigDdhToAuthC_clampPhase1 {rIn out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface [rIn] out) :
    pqSigDdhToAuthC (clampPhase1 c) = clampPhase1 (pqSigDdhToAuthC c) := by
  unfold clampPhase1
  split_ifs <;> simp [pqSigDdhToAuthC, pqSigDdhToAuthC_compRename]

theorem pqSigDdhToAuthR_clampIn1 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out) :
    pqSigDdhToAuthR (clampIn1 R) = clampIn1 (pqSigDdhToAuthR R) := by
  simp [pqSigDdhToAuthR, clampIn1, pqSigDdhToAuthC_clampPhase1]

@[simp] theorem pqPrimToAuthC_compRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp pqAtomicOps pqPrimIface Γ t) :
    pqPrimToAuthC (compRename ξ c) = compRename ξ (pqPrimToAuthC c) := by
  induction c generalizing Δ <;> simp [pqPrimToAuthC, compRename, *]

@[simp] theorem pqPrimToAuthC_clampPhase1 {rIn out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface [rIn] out) :
    pqPrimToAuthC (clampPhase1 c) = clampPhase1 (pqPrimToAuthC c) := by
  unfold clampPhase1
  split_ifs <;> simp [pqPrimToAuthC, pqPrimToAuthC_compRename]

@[simp] theorem pqPrimToAuthC_clampPhase3 {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface [t₀, t₁, rIn2] out) :
    pqPrimToAuthC (clampPhase3 c) = clampPhase3 (pqPrimToAuthC c) := by
  unfold clampPhase3
  split_ifs <;> simp [pqPrimToAuthC, pqPrimToAuthC_compRename]

theorem pqPrimToAuthR2_clampIn2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    pqPrimToAuthR2 (clampIn2 R) = clampIn2 (pqPrimToAuthR2 R) := by
  simp [pqPrimToAuthR2, clampIn2, pqPrimToAuthC_clampPhase1, pqPrimToAuthC_clampPhase3]

/-- Exact AST size/node recursion for `clampFixedE`. -/
@[expose] def clampExprSize (s : Nat) : Ty pqAtomicSig → Nat
  | .base (.pbytes _) => s + 1
  | .prod a b => clampExprSize (s + 1) a + clampExprSize (s + 1) b + 1
  | _ => s

@[simp] theorem exprRename_nodes {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    exprNodes (exprRename ξ e) = exprNodes e := by
  induction e generalizing Δ <;> simp [exprRename, exprNodes, *]

@[simp] theorem compRename_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compNodes (compRename ξ c) = compNodes c := by
  induction c generalizing Δ <;> simp [compRename, compNodes, exprRename_nodes, *]

theorem size_clampFixedE {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig)
    (e : Expr pqAtomicOps Γ t) :
    (clampFixedE t e).size = clampExprSize e.size t := by
  induction t with
  | base s =>
      cases s with
      | pbytes k =>
          simp [clampFixedE, clampExprSize, Expr.size, pqAtomicOps, ReductionDsl.atomicPureOps,
            AtomicPureOp.opSize]
      | _ => rfl
  | prod a b iha ihb =>
      simp only [clampFixedE, clampExprSize, Expr.size, iha (.fst e), ihb (.snd e)]
  | _ => rfl

theorem exprNodes_clampFixedE {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig)
    (e : Expr pqAtomicOps Γ t) :
    exprNodes (clampFixedE t e) = clampExprSize (exprNodes e) t := by
  have clampExprSize_comm : ∀ (a : Ty pqAtomicSig) (s₁ s₂ : Nat),
      s₁ = s₂ → clampExprSize s₁ a = clampExprSize s₂ a := fun _ _ _ h => h ▸ rfl
  induction t with
  | base s =>
      cases s with
      | pbytes k =>
          simp only [clampFixedE, clampExprSize, exprNodes]
          omega
      | _ => rfl
  | prod a b iha ihb =>
      have ha := iha (.fst e)
      have hb := ihb (.snd e)
      simp only [clampFixedE, clampExprSize, exprNodes] at ha hb ⊢
      rw [ha, hb, clampExprSize_comm a _ _ (Nat.add_comm 1 _),
        clampExprSize_comm b _ _ (Nat.add_comm 1 _)]
      omega
  | _ => rfl

theorem size_clampPhase1_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    (clampPhase1 c).size ≤ c.size + clampExprSize 1 rIn + 2 := by
  unfold clampPhase1
  split_ifs
  · simp only [Comp.size, size_clampFixedE, Expr.size, compRename_size]
    omega
  · omega

theorem size_clampPhase3_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    (clampPhase3 c).size ≤ c.size + clampExprSize 1 rIn2 + 2 := by
  unfold clampPhase3
  split_ifs
  · simp only [Comp.size, size_clampFixedE, Expr.size, compRename_size]
    omega
  · omega

theorem size_clampIn1_le {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    (clampIn1 R).size ≤ R.size + clampExprSize 1 rIn + 2 := by
  have h := size_clampPhase1_le R.init
  unfold CostedReduction.size clampIn1
  dsimp only
  omega

theorem size_clampIn2_le {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) :
    (clampIn2 R).size ≤ R.size + clampExprSize 1 rIn + 2 * clampExprSize 1 rIn2 + 6 := by
  have h1 := size_clampPhase1_le R.init
  have h2 := size_clampPhase3_le R.resume
  have h3 := size_clampPhase3_le R.finish
  unfold TwoStageCostedReduction.size clampIn2
  dsimp only
  omega

theorem compNodes_clampPhase1_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    compNodes (clampPhase1 c) ≤ compNodes c + clampExprSize 1 rIn + 2 := by
  unfold clampPhase1
  split_ifs
  · simp only [compNodes, exprNodes_clampFixedE, exprNodes, compRename_nodes]
    omega
  · omega

theorem compNodes_clampPhase3_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    compNodes (clampPhase3 c) ≤ compNodes c + clampExprSize 1 rIn2 + 2 := by
  unfold clampPhase3
  split_ifs
  · simp only [compNodes, exprNodes_clampFixedE, exprNodes, compRename_nodes]
    omega
  · omega

/-- Exact `exprOpW (fun _ => 1954)` charge for `clampFixedE` on op-free expressions. -/
@[expose] def clampTypeOpW1954 : Ty pqAtomicSig → Nat
  | .base (.pbytes _) => 1954
  | .prod a b => clampTypeOpW1954 a + clampTypeOpW1954 b
  | _ => 0

theorem exprOpW_clampFixedE {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig)
    (e : Expr pqAtomicOps Γ t) (he : exprOpW (fun _ => 1954) e = 0) :
    exprOpW (fun _ => 1954) (clampFixedE t e) = clampTypeOpW1954 t := by
  induction t with
  | base s =>
      cases s with
      | pbytes k => simp [clampFixedE, clampTypeOpW1954, exprOpW, he]
      | _ => simp [clampFixedE, clampTypeOpW1954, he]
  | prod a b iha ihb =>
      simp only [clampFixedE, clampTypeOpW1954, exprOpW,
        iha (.fst e) (by simp [exprOpW, he]), ihb (.snd e) (by simp [exprOpW, he])]
  | _ => simp [clampFixedE, clampTypeOpW1954, he]

theorem compOpW_clampPhase1_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    compOpW (fun _ => 1954) (clampPhase1 c) ≤
      compOpW (fun _ => 1954) c + clampTypeOpW1954 rIn := by
  unfold clampPhase1
  split_ifs
  · have hv := exprOpW_clampFixedE (Γ := [rIn]) rIn (.var .zero) rfl
    simp only [compOpW, hv, compRename_opW]
    omega
  · omega

theorem compOpW_clampPhase3_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    compOpW (fun _ => 1954) (clampPhase3 c) ≤
      compOpW (fun _ => 1954) c + clampTypeOpW1954 rIn2 := by
  unfold clampPhase3
  split_ifs
  · have hv := exprOpW_clampFixedE (Γ := [t₀, t₁, rIn2]) rIn2 (.var (.succ (.succ .zero))) rfl
    simp only [compOpW, hv, compRename_opW]
    omega
  · omega

/-- Tight compiled instruction-length recursion (`≤ 98` per `.pbytesTakeK`, `≤ 26` per `.pair`,
`≤ 13` per `.fst`/`.snd`) valid for both `pqTightExprLen` (`KeyInd`) and `pqAuthTightExprLen` (`Auth`). -/
@[expose] def clampExprTightLen (L : Nat) : Ty pqAtomicSig → Nat
  | .base (.pbytes _) => L + 98
  | .prod a b => clampExprTightLen (L + 13) a + clampExprTightLen (L + 13) b + 26
  | _ => L

theorem clampExprTightLen_mono {L₁ L₂ : Nat} (h : L₁ ≤ L₂) (t : Ty pqAtomicSig) :
    clampExprTightLen L₁ t ≤ clampExprTightLen L₂ t := by
  induction t generalizing L₁ L₂ with
  | base s => cases s <;> simp only [clampExprTightLen] <;> omega
  | prod a b iha ihb =>
      have ha := iha (L₁ := L₁ + 13) (L₂ := L₂ + 13) (by omega)
      have hb := ihb (L₁ := L₁ + 13) (L₂ := L₂ + 13) (by omega)
      simp only [clampExprTightLen]
      omega
  | _ => exact h

theorem pqTightExprLen_clampFixedE_le {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig)
    (e : Expr pqAtomicOps Γ t) :
    pqTightExprLen (clampFixedE t e) ≤ clampExprTightLen (pqTightExprLen e) t := by
  induction t with
  | base s =>
      cases s with
      | pbytes k =>
          change pqTightExprLen e + 98 ≤ pqTightExprLen e + 98
          exact le_rfl
      | _ => exact le_rfl
  | prod a b iha ihb =>
      have ha := le_trans (iha (.fst e)) (clampExprTightLen_mono (L₂ := pqTightExprLen e + 13)
        (by dsimp only [pqTightExprLen]; omega) a)
      have hb := le_trans (ihb (.snd e)) (clampExprTightLen_mono (L₂ := pqTightExprLen e + 13)
        (by dsimp only [pqTightExprLen]; omega) b)
      dsimp only [clampFixedE, clampExprTightLen, pqTightExprLen] at ha hb ⊢
      omega
  | _ => exact le_rfl

/-- Additive DSL cost upper bound for fixed-width clamping expressions:
`66` on `PB 32`, `136` on `PB 32 × PB 32`, `9480` on `PB 1568 × PB 3168`, `3208` on `PB 32 × PB 1568`. -/
@[expose] def clampExprCost (c : Nat) : Ty pqAtomicSig → Nat
  | .base (.pbytes k) => c + 2 * k + 2
  | .prod a b => clampExprCost (c + 1) a + clampExprCost (c + 1) b + 4
  | _ => c

@[expose] def clampTypeCost (t : Ty pqAtomicSig) : Nat := clampExprCost 1 t

theorem clampFixedE_cost_le {Γ : List (Ty pqAtomicSig)} (t : Ty pqAtomicSig)
    (e : Expr pqAtomicOps Γ t) :
    (clampFixedE t e).cost ≤ clampExprCost e.cost t := by
  induction t with
  | base s =>
      cases s with
      | pbytes k =>
          simp only [clampFixedE, clampExprCost, Expr.cost, pqAtomicOps,
            ReductionDsl.atomicPureOps, AtomicPureOp.cost]
          omega
      | _ => exact le_rfl
  | prod a b iha ihb =>
      have ha := iha (.fst e)
      have hb := ihb (.snd e)
      simp only [clampFixedE, clampExprCost, Expr.cost] at ha hb ⊢
      omega
  | _ => exact le_rfl

theorem cost_clampPhase1_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    (clampPhase1 c).cost ≤ c.cost + clampTypeCost rIn + 4 := by
  unfold clampPhase1
  split_ifs
  · have he := clampFixedE_cost_le (Γ := [rIn]) rIn (.var .zero)
    simp only [Comp.cost, Expr.cost, clampTypeCost, compRename_cost] at he ⊢
    omega
  · omega

theorem cost_clampPhase3_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out) :
    (clampPhase3 c).cost ≤ c.cost + clampTypeCost rIn2 + 4 := by
  unfold clampPhase3
  split_ifs
  · have he := clampFixedE_cost_le (Γ := [t₀, t₁, rIn2]) rIn2 (.var (.succ (.succ .zero)))
    simp only [Comp.cost, Expr.cost, clampTypeCost, compRename_cost] at he ⊢
    omega
  · omega

theorem totalCost_clampIn2_le {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) (q : Nat) :
    (clampIn2 R).totalCost q ≤
      R.totalCost q + clampTypeCost rIn + 2 * clampTypeCost rIn2 + 12 := by
  have hi := cost_clampPhase1_le R.init
  have hr := cost_clampPhase3_le R.resume
  have hf := cost_clampPhase3_le R.finish
  have h1 := Nat.le_max_left R.chDone.cost R.resume.cost
  have h2 := Nat.le_max_right R.chDone.cost R.resume.cost
  have hmr : max R.chDone.cost (clampPhase3 R.resume).cost ≤
      max R.chDone.cost R.resume.cost + clampTypeCost rIn2 + 4 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  unfold TwoStageCostedReduction.totalCost clampIn2
  dsimp only
  omega

/-! ## 5. Satisfiability Witness at `w = 64` AND `(w = 192, n = 2 ^ 130)` -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
