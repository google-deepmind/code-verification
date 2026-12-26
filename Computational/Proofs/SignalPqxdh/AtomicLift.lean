/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.CostedTablesCompat -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.TwoKeyAndAuthStatements -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
public import Computational.Proofs.SignalPqxdh.PqFixFacts -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Size -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
public import Computational.Proofs.ReductionDsl.IoHonest -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SizeBudgetBridge

/-!
# Lifting Legacy PQXDH `ReductionDsl` Programs to Atomic Tables

**Checked by Lean.** Translates `SignalPqxdh.LegacyCosted` expressions, computations, and one- and
two-stage reductions onto `pqAtomicSig`, `pqAtomicOps`, and `pqAtomicSamplers`. Preserves
`OracleComp` evaluation semantics along with query, polynomial step-cost, syntax-size, and output
block-size bounds.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.SignalPqxdh.AtomicLift

open OracleSpec OracleComp
open _root_.ReductionDsl (
  Sig Ty Var Env Ops Expr Comp Samplers Iface GameCodec
  CostedReduction TwoStageCostedReduction Mid
  AtomicSort AtomicBaseUnif AtomicPureOp
  atomicSig atomicBaseSamplers atomicPureOps unifSamplers UniformSamplerTag
  pqAtomicSig pqAtomicOps pqAtomicSamplers pqPrimIface pqSigAndDdhIface pqKeyIndCodec
  PB PU32 BV128 BV256 FinT bundleT hdrT drKeyT dhSecretsT sidT keyIndQT keyIndRT
  bundleV bundleOfV hdrV hdrOfV drKeyV drKeyOfV sidV sidOfV keyIndQenc keyIndRdec
  PTag bits sampleIndex iterM findML anyML mapML consumeFirstML foldML runFuel
  OpsSizeHonest SampSizeHonest ValFits
)

/-! ## Block-size bounds -/

theorem one_le_pqAtomicSamplers_sCost (s : pqAtomicSamplers.Samp) : 1 ≤ pqAtomicSamplers.sCost s := by
  rcases s with _ | _ | b <;> try cases b
  all_goals simp [AtomicBaseUnif.cost]

theorem one_le_ptag_qCost (t : PTag) : 1 ≤ t.qCost := by cases t <;> simp [PTag.qCost] <;> omega

theorem one_le_firstMsgPTag_qCost (t : SignalPqxdh.Costed.FirstMsgPTag) : 1 ≤ t.qCost := by
  cases t <;> simp [SignalPqxdh.Costed.FirstMsgPTag.qCost] <;> omega

theorem one_le_authPTag_qCost (t : SignalPqxdh.Costed.AuthPTag) : 1 ≤ SignalPqxdh.Costed.AuthPTag.qCost t := by
  cases t with | inl t => exact one_le_ptag_qCost t | inr t => exact one_le_firstMsgPTag_qCost t

theorem one_le_pqPrimIface_qCost (g : pqPrimIface.Tag) : 1 ≤ pqPrimIface.qCost g := one_le_ptag_qCost g

theorem one_le_pqSigAndDdhIface_qCost (g : pqSigAndDdhIface.Tag) : 1 ≤ pqSigAndDdhIface.qCost g := by
  rcases g with t | (m | ⟨⟩)
  · exact one_le_ptag_qCost t
  · simp
    omega
  · simp

theorem one_le_pqChalIface_qCost {C : SignalPqxdh.Costed.ChallengerOracle}
    (hC : ∀ t, 1 ≤ C.qCost t) (g : (SignalPqxdh.Costed.pqChalIface C).Tag) :
    1 ≤ (SignalPqxdh.Costed.pqChalIface C).qCost g := by
  cases g with | inl t => exact one_le_ptag_qCost t | inr t => exact hC t

theorem one_le_pqAuthPrimIface_qCost (g : SignalPqxdh.Costed.pqAuthPrimIface.Tag) :
    1 ≤ SignalPqxdh.Costed.pqAuthPrimIface.qCost g := one_le_authPTag_qCost g

theorem one_le_pqAuthChalIface_qCost {C : SignalPqxdh.Costed.ChallengerOracle}
    (hC : ∀ t, 1 ≤ C.qCost t) (g : (SignalPqxdh.Costed.pqAuthChalIface C).Tag) :
    1 ≤ (SignalPqxdh.Costed.pqAuthChalIface C).qCost g := by
  cases g with | inl t => exact one_le_authPTag_qCost t | inr t => exact hC t

theorem one_le_eufCmaSignOracle_qCost (t : SignalPqxdh.Costed.eufCmaSignOracle.Tag) :
    1 ≤ SignalPqxdh.Costed.eufCmaSignOracle.qCost t := by
      simp [SignalPqxdh.Costed.eufCmaSignOracle]
      omega

theorem one_le_gapDhDdhOracle_qCost (t : SignalPqxdh.Costed.gapDhDdhOracle.Tag) :
    1 ≤ SignalPqxdh.Costed.gapDhDdhOracle.qCost t := by simp [SignalPqxdh.Costed.gapDhDdhOracle]

theorem one_le_msgKeyPrfOracle_qCost (t : SignalPqxdh.Costed.msgKeyPrfOracle.Tag) :
    1 ≤ SignalPqxdh.Costed.msgKeyPrfOracle.qCost t := by
      simp [SignalPqxdh.Costed.msgKeyPrfOracle]
      omega

theorem one_le_hmacPrfOracle_qCost (t : SignalPqxdh.Costed.hmacPrfOracle.Tag) :
    1 ≤ SignalPqxdh.Costed.hmacPrfOracle.qCost t := by
      simp [SignalPqxdh.Costed.hmacPrfOracle]
      omega

theorem one_le_sigAndDdhOracle_qCost (t : SignalPqxdh.Costed.sigAndDdhOracle.Tag) :
    1 ≤ SignalPqxdh.Costed.sigAndDdhOracle.qCost t := by
  rcases t with _ | ⟨⟩
  · simp [SignalPqxdh.Costed.sigAndDdhOracle]; omega
  · simp [SignalPqxdh.Costed.sigAndDdhOracle]

theorem comp_nq_le_cost_atomic {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (hq : ∀ g, 1 ≤ I.qCost g) (hs : ∀ s, 1 ≤ I.smp.sCost s)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : c.nq ≤ c.cost := by
  induction c with
  | ret _ => simp [Comp.nq, Comp.queries, Comp.cost]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at *
    omega
  | sample s _ =>
      have := hs s
      dsimp only [Comp.nq, Comp.queries, Comp.cost]
      omega
  | query g _ =>
      have := hq g
      dsimp only [Comp.nq, Comp.queries, Comp.cost]
      omega
  | iter n _ p ih | findM n _ p ih | anyM n _ p ih | mapM n _ p ih | foldM n _ _ p ih =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at ih ⊢
    have := Nat.mul_le_mul_left n (show p.queries (fun _ => 1) (fun _ => 1) ≤ p.cost + 1 by omega); omega
  | consumeFirstM K _ p mk ih =>
    dsimp only [Comp.nq, Comp.queries, Comp.cost] at ih ⊢
    have := Nat.mul_le_mul_left K (show p.queries (fun _ => 1) (fun _ => 1) ≤ p.cost + mk.cost + 1 by omega); omega

theorem gred_nq_le_totalCost_atomic {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {C : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (hq : ∀ g, 1 ≤ I.qCost g) (hs : ∀ s, 1 ≤ I.smp.sCost s)
    (R : CostedReduction pqAtomicOps I G C rIn aIn aOut out) (q : ℕ) : R.nq q ≤ R.totalCost q := by
  have hI := comp_nq_le_cost_atomic hq hs R.init
  have hH := comp_nq_le_cost_atomic hq hs R.handle
  have hF := comp_nq_le_cost_atomic hq hs R.finish
  have hMax : R.handle.nq ≤ max I.uCost (R.handle.cost + C.codecCost) :=
    le_trans hH (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
  have := Nat.mul_le_mul_left q hMax
  dsimp only [CostedReduction.nq, CostedReduction.totalQueries, CostedReduction.totalCost, Comp.nq] at *
  omega

theorem gredBlockBounded_atomic_of_totalCost_le {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ} {C : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (hS : SampSizeHonest I.smp) (_hqCost : ∀ g, 1 ≤ I.qCost g) (_hsCost : ∀ s, 1 ≤ I.smp.sCost s)
    (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (ℓ : Nat)
    (R : CostedReduction pqAtomicOps I G C rIn .unit .bool out)
    (hCost : R.totalCost b.q_total ≤ SignalPqxdh.Security.stepCostBudget S b)
    (hSize : R.size ≤ _root_.ReductionDsl.reductionSizeBudget +
      2 ^ 12 * _root_.ReductionDsl.bits (SignalPqxdh.Security.stepCostBudget S b))
    (hIoF : Computational.Proofs.SignalPqxdh.PqFixFacts.PqIoF I C)
    (hSF : Computational.Proofs.ReductionDsl.RunFixFits.SampFixHonest I.smp (SignalPqxdh.Security.pqFix S b))
    (hFix : R.allOpsE Computational.Proofs.SignalPqxdh.PqFixFacts.pqFixOkE = true) :
    SignalPqxdh.Security.GRedBlockBounded S b ℓ R :=
  ⟨hSize, R.time_le_timeBudgetDeg (hIoF.capHyps S b _) (Computational.Proofs.SignalPqxdh.PqFixFacts.pqTimeDeg_cap
      _)
      (R.allOps_of_allOpsE Computational.Proofs.SignalPqxdh.PqFixFacts.pqFixOkE_imp hFix) hCost,
    fun A hA hfit hfix x hx hxF =>
      ⟨R.runFits_of_bounds hCost Computational.Proofs.ReductionDsl.AtomicSizeHonest.pqAtomicOps_sizeHonest hS
        (fun _ => trivial) (fun u => by convert hA u using 1; funext q; cases q <;> simp [
                                        _root_.ReductionDsl.isGameQuery, SignalPqxdh.isGameQuery])
        hfit hx le_rfl,
       R.runFixFits_of rfl (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicOps_fixHonestE S b) hSF hFix
        (fun _ => trivial) ℓ hfix hxF⟩⟩

theorem gred2BlockBounded_atomic_of_totalCost_le {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ} {C : GameCodec pqAtomicSig G}
    {rIn ch rIn2 out : Ty pqAtomicSig}
    (hS : SampSizeHonest I.smp) (_hqCost : ∀ g, 1 ≤ I.qCost g) (_hsCost : ∀ s, 1 ≤ I.smp.sCost s)
    (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (ℓ : Nat)
    (R : TwoStageCostedReduction pqAtomicOps I G C rIn .unit .bool ch rIn2 out)
    (hCost : R.totalCost b.q_total ≤ SignalPqxdh.Security.stepCostBudget S b)
    (hSize : R.size ≤ _root_.ReductionDsl.reductionSizeBudget +
      2 ^ 12 * _root_.ReductionDsl.bits (SignalPqxdh.Security.stepCostBudget S b))
    (hIoF : Computational.Proofs.SignalPqxdh.PqFixFacts.PqIoF I C)
    (hSF : Computational.Proofs.ReductionDsl.RunFixFits.SampFixHonest I.smp (SignalPqxdh.Security.pqFix S b))
    (hFix : R.allOpsE Computational.Proofs.SignalPqxdh.PqFixFacts.pqFixOkE = true) :
    SignalPqxdh.Security.GRed2BlockBounded S b ℓ R :=
  ⟨hSize, R.time_le_timeBudgetDeg (hIoF.capHyps S b _) (Computational.Proofs.SignalPqxdh.PqFixFacts.pqTimeDeg_cap
      _)
      (R.allOps_of_allOpsE Computational.Proofs.SignalPqxdh.PqFixFacts.pqFixOkE_imp hFix) hCost,
    fun _ hfit hfix _ hx hxF =>
      ⟨R.runFits_of_bounds hCost Computational.Proofs.ReductionDsl.AtomicSizeHonest.pqAtomicOps_sizeHonest hS
        (fun _ => trivial) hfit hx false le_rfl,
       R.runFixFits_of rfl (Computational.Proofs.SignalPqxdh.PqFixFacts.pqAtomicOps_fixHonestE S b) hSF hFix
        (fun _ => trivial) ℓ _ false hfix hxF⟩⟩

/-! ## Sort, type, and value embedding -/

@[expose, reducible] def embedSort : SignalPqxdh.LegacyCosted.PSort → AtomicSort
  | .bytes w => .pbytes w
  | .u32 => .pu32

@[expose, reducible] def embedTy : Ty SignalPqxdh.LegacyCosted.pqSig → Ty pqAtomicSig
  | .base s => .base (embedSort s)
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .opt t => .opt (embedTy t)
  | .prod t u => .prod (embedTy t) (embedTy u)
  | .sum t u => .sum (embedTy t) (embedTy u)
  | .list t => .list (embedTy t)
  | .tbl t => .tbl (embedTy t)

@[expose, reducible] def embedBase :
    (s : SignalPqxdh.LegacyCosted.PSort) →
      SignalPqxdh.LegacyCosted.pqSig.den s → pqAtomicSig.den (embedSort s)
  | .bytes _, x => x
  | .u32, x => x

@[expose, reducible] def projBase :
    (s : SignalPqxdh.LegacyCosted.PSort) →
      pqAtomicSig.den (embedSort s) → SignalPqxdh.LegacyCosted.pqSig.den s
  | .bytes _, x => x
  | .u32, x => x

@[expose] def embedVal : (t : Ty SignalPqxdh.LegacyCosted.pqSig) → t.denote → (embedTy t).denote
  | .base s, x => embedBase s x
  | .unit, () => ()
  | .bool, b => b
  | .nat, n => n
  | .opt _, none => none
  | .opt t, some x => some (embedVal t x)
  | .prod t u, (a, b) => (embedVal t a, embedVal u b)
  | .sum t _, .inl a => .inl (embedVal t a)
  | .sum _ u, .inr b => .inr (embedVal u b)
  | .list t, l => l.map (embedVal t)
  | .tbl t, f => fun i => embedVal t (f i)

@[expose] def projVal : (t : Ty SignalPqxdh.LegacyCosted.pqSig) → (embedTy t).denote → t.denote
  | .base s, x => projBase s x
  | .unit, () => ()
  | .bool, b => b
  | .nat, n => n
  | .opt _, none => none
  | .opt t, some x => some (projVal t x)
  | .prod t u, (a, b) => (projVal t a, projVal u b)
  | .sum t _, .inl a => .inl (projVal t a)
  | .sum _ u, .inr b => .inr (projVal u b)
  | .list t, l => l.map (projVal t)
  | .tbl t, f => fun i => projVal t (f i)

@[simp] theorem projVal_embedVal :
    ∀ (t : Ty SignalPqxdh.LegacyCosted.pqSig) (x : t.denote), projVal t (embedVal t x) = x
  | .base (.bytes _), _ | .base .u32, _ | .unit, () | .bool, _ | .nat, _ | .opt _, none => rfl
  | .opt t, some x => congrArg some (projVal_embedVal t x)
  | .prod t u, (a, b) => Prod.ext (projVal_embedVal t a) (projVal_embedVal u b)
  | .sum t _, .inl a => congrArg Sum.inl (projVal_embedVal t a)
  | .sum _ u, .inr b => congrArg Sum.inr (projVal_embedVal u b)
  | .list t, _ => by
      simp only [embedVal, projVal, List.map_map]
      simp [show projVal t ∘ embedVal t = id from funext (projVal_embedVal t)]
  | .tbl t, f => funext fun i => projVal_embedVal t (f i)

@[simp] theorem embedVal_projVal :
    ∀ (t : Ty SignalPqxdh.LegacyCosted.pqSig) (y : (embedTy t).denote), embedVal t (projVal t y) = y
  | .base (.bytes _), _ | .base .u32, _ | .unit, () | .bool, _ | .nat, _ | .opt _, none => rfl
  | .opt t, some y => congrArg some (embedVal_projVal t y)
  | .prod t u, (a, b) => Prod.ext (embedVal_projVal t a) (embedVal_projVal u b)
  | .sum t _, .inl a => congrArg Sum.inl (embedVal_projVal t a)
  | .sum _ u, .inr b => congrArg Sum.inr (embedVal_projVal u b)
  | .list t, _ => by
      simp only [embedVal, projVal, List.map_map]
      simp [show embedVal t ∘ projVal t = id from funext (embedVal_projVal t)]
  | .tbl t, f => funext fun i => embedVal_projVal t (f i)

@[expose, reducible] def embedCtx : List (Ty SignalPqxdh.LegacyCosted.pqSig) → List (Ty pqAtomicSig)
  | [] => []
  | t :: Γ => embedTy t :: embedCtx Γ

@[expose] def embedVar :
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} → {t : Ty SignalPqxdh.LegacyCosted.pqSig} →
      Var Γ t → Var (embedCtx Γ) (embedTy t)
  | _, _, .zero => .zero
  | _, _, .succ v => .succ (embedVar v)

@[expose, reducible] def embedEnv : {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} → Env Γ → Env (embedCtx Γ)
  | _, .nil => .nil
  | _, .cons x ρ => .cons (embedVal _ x) (embedEnv ρ)

theorem embedEnv_get :
    ∀ {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
      (ρ : Env Γ) (v : Var Γ t), (embedEnv ρ).get (embedVar v) = embedVal t (ρ.get v)
  | _, _, .cons _ _, .zero => rfl
  | _, _, .cons _ ρ, .succ v => embedEnv_get ρ v

/-! ## Context renaming -/

@[expose] def liftRen {S : Sig} {Γ Δ : List (Ty S)} {u : Ty S}
    (ξ : ∀ {t}, Var Γ t → Var Δ t) : ∀ {t}, Var (u :: Γ) t → Var (u :: Δ) t
  | _, .zero => .zero
  | _, .succ v => .succ (ξ v)

private theorem liftRen_agree {S : Sig} {Γ Δ : List (Ty S)} {u : Ty S}
    {ξ : ∀ {t}, Var Γ t → Var Δ t} {ρ : Env Γ} {ρ' : Env Δ}
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) (x : u.denote) :
    ∀ {a} (v : Var (u :: Γ) a), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hρ v

@[expose] def exprRename {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) : Expr O Γ t → Expr O Δ t
  | .var v => .var (ξ v)
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .add a b => .add (exprRename ξ a) (exprRename ξ b)
  | .sub a b => .sub (exprRename ξ a) (exprRename ξ b)
  | .mulK k a => .mulK k (exprRename ξ a)
  | .divK k a => .divK k (exprRename ξ a)
  | .modK k a => .modK k (exprRename ξ a)
  | .lt a b => .lt (exprRename ξ a) (exprRename ξ b)
  | .eqN a b => .eqN (exprRename ξ a) (exprRename ξ b)
  | .not a => .not (exprRename ξ a)
  | .and a b => .and (exprRename ξ a) (exprRename ξ b)
  | .ite c a b => .ite (exprRename ξ c) (exprRename ξ a) (exprRename ξ b)
  | .pair a b => .pair (exprRename ξ a) (exprRename ξ b)
  | .fst a => .fst (exprRename ξ a)
  | .snd a => .snd (exprRename ξ a)
  | .inl a => .inl (exprRename ξ a)
  | .inr a => .inr (exprRename ξ a)
  | .none => .none
  | .some a => .some (exprRename ξ a)
  | .caseOpt e n s => .caseOpt (exprRename ξ e) (exprRename ξ n) (exprRename (liftRen ξ) s)
  | .caseSum e l r => .caseSum (exprRename ξ e) (exprRename (liftRen ξ) l) (exprRename (liftRen ξ) r)
  | .letE e b => .letE (exprRename ξ e) (exprRename (liftRen ξ) b)
  | .op o a => .op o (exprRename ξ a)
  | .nil => .nil
  | .cons x l => .cons (exprRename ξ x) (exprRename ξ l)
  | .len l => .len (exprRename ξ l)
  | .take n l => .take (exprRename ξ n) (exprRename ξ l)
  | .appendL K a b => .appendL K (exprRename ξ a) (exprRename ξ b)
  | .findB K l p => .findB K (exprRename ξ l) (exprRename (liftRen ξ) p)
  | .anyB K l p => .anyB K (exprRename ξ l) (exprRename (liftRen ξ) p)
  | .mapB K l f => .mapB K (exprRename ξ l) (exprRename (liftRen ξ) f)
  | .foldrB K l z f =>
    .foldrB K (exprRename ξ l) (exprRename ξ z) (exprRename (liftRen (liftRen ξ)) f)
  | .tconst a => .tconst (exprRename ξ a)
  | .tget m i => .tget (exprRename ξ m) (exprRename ξ i)
  | .tset m i a => .tset (exprRename ξ m) (exprRename ξ i) (exprRename ξ a)

@[simp] theorem exprRename_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) : (exprRename ξ e).cost = e.cost := by
  induction e generalizing Δ <;> simp [exprRename, Expr.cost, *]

theorem exprRename_eval {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    (exprRename ξ e).eval ρ' = e.eval ρ := by
  induction e generalizing Δ with
  | var v => exact hρ v
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp [exprRename, Expr.eval, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | op _ _ iha | len _ iha | tconst _ iha =>
    simp [exprRename, Expr.eval, iha ξ ρ ρ' hρ]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp [exprRename, Expr.eval, ihc ξ ρ ρ' hρ, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [exprRename, Expr.eval, ihe ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => exact ihn ξ ρ ρ' hρ
    | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
  | caseSum e _ _ ihe ihl ihr =>
    simp only [exprRename, Expr.eval, ihe ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
    | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (liftRen_agree hρ y)
  | letE e _ ihe ihb =>
    simp only [exprRename, Expr.eval, ihe ξ ρ ρ' hρ]
    exact ihb (liftRen ξ) (.cons (e.eval ρ) ρ) (.cons (e.eval ρ) ρ') (liftRen_agree hρ _)
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    simp only [exprRename, Expr.eval, ihl ξ ρ ρ' hρ]
    congr 1
    ext x
    exact ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
  | foldrB _ _ _ _ ihl ihz ihf =>
    simp only [exprRename, Expr.eval, ihl ξ ρ ρ' hρ, ihz ξ ρ ρ' hρ]
    congr 1
    ext x acc
    exact ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
      (liftRen_agree (liftRen_agree hρ acc) x)

@[expose] def compRename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a) : Comp O I Γ t → Comp O I Δ t
  | .ret e => .ret (exprRename ξ e)
  | .bind c k => .bind (compRename ξ c) (compRename (liftRen ξ) k)
  | .ite b c d => .ite (exprRename ξ b) (compRename ξ c) (compRename ξ d)
  | .caseOpt e n s => .caseOpt (exprRename ξ e) (compRename ξ n) (compRename (liftRen ξ) s)
  | .caseSum e l r => .caseSum (exprRename ξ e) (compRename (liftRen ξ) l) (compRename (liftRen ξ) r)
  | .sample s e => .sample s (exprRename ξ e)
  | .query g e => .query g (exprRename ξ e)
  | .iter n e body => .iter n (exprRename ξ e) (compRename (liftRen ξ) body)
  | .findM K l p => .findM K (exprRename ξ l) (compRename (liftRen ξ) p)
  | .anyM K l p => .anyM K (exprRename ξ l) (compRename (liftRen ξ) p)
  | .mapM K l f => .mapM K (exprRename ξ l) (compRename (liftRen ξ) f)
  | .consumeFirstM K l p mk =>
    .consumeFirstM K (exprRename ξ l) (compRename (liftRen ξ) p) (exprRename (liftRen ξ) mk)
  | .foldM K l z f =>
    .foldM K (exprRename ξ l) (exprRename ξ z) (compRename (liftRen (liftRen ξ)) f)

@[simp] theorem compRename_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) :
    (compRename ξ c).cost = c.cost := by
  induction c generalizing Δ <;> simp [compRename, Comp.cost, exprRename_cost, *]

@[simp] theorem compRename_queries {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) :
    (compRename ξ c).queries w ws = c.queries w ws := by
  induction c generalizing Δ <;> simp [compRename, Comp.queries, *]

theorem compRename_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) : (compRename ξ c).eval ρ' = c.eval ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, Comp.eval, exprRename_eval e ξ ρ ρ' hρ]
  | bind _ _ ihc ihk =>
    simp only [compRename, Comp.eval, ihc ξ ρ ρ' hρ]
    congr 1
    ext x
    exact ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
  | ite b _ _ ihc ihd => simp [compRename, Comp.eval, exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [compRename, Comp.eval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => exact ihn ξ ρ ρ' hρ
    | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
  | caseSum e _ _ ihl ihr =>
    simp only [compRename, Comp.eval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
    | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (liftRen_agree hρ y)
  | sample _ e | query _ e =>
      dsimp [compRename, Comp.eval]
      rw [exprRename_eval e ξ ρ ρ' hρ]
  | iter _ e _ ihp | findM _ e _ ihp | anyM _ e _ ihp | mapM _ e _ ihp =>
    simp only [compRename, Comp.eval, exprRename_eval e ξ ρ ρ' hρ]
    congr 1
    ext x
    exact ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
  | consumeFirstM _ l _ mk ihp =>
    simp only [compRename, Comp.eval, exprRename_eval l ξ ρ ρ' hρ]
    congr 1
    · ext x
      exact ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
    · ext x
      exact exprRename_eval mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_agree hρ x)
  | foldM _ l z _ ihf =>
    simp only [compRename, Comp.eval, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
    congr 1
    ext x acc
    exact ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
      (liftRen_agree (liftRen_agree hρ acc) x)

@[expose] def swapHandlerVar {σ' Q_nat Q_fin : Ty pqAtomicSig} :
    ∀ {t}, Var [σ', Q_nat] t → Var [Q_nat, σ', Q_fin] t
  | _, .zero => .succ .zero
  | _, .succ .zero => .zero

/-! ## Pure expression translation -/

theorem one_le_expr_cost {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : 1 ≤ e.cost := by
  induction e with
  | nat n => exact _root_.ReductionDsl.one_le_bits n
  | _ =>
      simp only [Expr.cost]
      omega

def nonNat : Ty SignalPqxdh.LegacyCosted.pqSig → ℕ
  | .nat => 0
  | _ => 1

theorem nonNat_le_one (t : Ty SignalPqxdh.LegacyCosted.pqSig) : nonNat t ≤ 1 := by cases t <;> simp [nonNat]

theorem add_nonNat_le {t : Ty SignalPqxdh.LegacyCosted.pqSig} (m n : ℕ) (h : m + 1 ≤ n) : m + nonNat t ≤ n :=
  (Nat.add_le_add_left (nonNat_le_one t) m).trans h

abbrev aop {Γ : List (Ty pqAtomicSig)} (o : AtomicPureOp)
    (a : Expr pqAtomicOps Γ (o.dom 0 Empty)) : Expr pqAtomicOps Γ (o.cod 0 Empty) :=
  Expr.op (O := pqAtomicOps) o a

@[expose] def mapOpExpr {Γ : List (Ty pqAtomicSig)} :
    (o : SignalPqxdh.LegacyCosted.pqxdhOps.Op) →
      Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqxdhOps.dom o)) →
      Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqxdhOps.cod o))
  | .inl (.lit w v), a => aop (.pbytesLit w v) a
  | .inl (.cat m n), a => aop (.pbytesCat m n) a
  | .inl (.cons b w), a => aop (.pbytesCons b w) a
  | .inl (.widen w d), a => aop (.pbytesWiden w d) a
  | .inl (.takeK w k), a => aop (.pbytesTakeK w k) a
  | .inl (.take w), a => aop (.pbytesTake w) a
  | .inl (.drop w), a => aop (.pbytesDrop w) a
  | .inl (.len w), a => aop (.pbytesLen w) a
  | .inl (.eq m n), a => aop (.pbytesEq m n) a
  | .inl .varint, a => aop .pbVarint a
  | .inr (.lit k), a => aop (.pu32Lit k) a
  | .inr .ofNat, a => aop .pu32OfNat a
  | .inr .toNat, a => aop .pu32ToNat a
  | .inr .eq, a => aop .pu32Eq a

@[expose] def mapExpr {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig} :
    Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ t → Expr pqAtomicOps (embedCtx Γ) (embedTy t)
  | .var v => .var (embedVar v)
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .add a b => .add (mapExpr a) (mapExpr b)
  | .sub a b => .sub (mapExpr a) (mapExpr b)
  | .mulK k a => .mulK k (mapExpr a)
  | .divK k a => .divK k (mapExpr a)
  | .modK k a => .modK k (mapExpr a)
  | .lt a b => .lt (mapExpr a) (mapExpr b)
  | .eqN a b => .eqN (mapExpr a) (mapExpr b)
  | .not a => .not (mapExpr a)
  | .and a b => .and (mapExpr a) (mapExpr b)
  | .ite c a b => .ite (mapExpr c) (mapExpr a) (mapExpr b)
  | .pair a b => .pair (mapExpr a) (mapExpr b)
  | .fst a => .fst (mapExpr a)
  | .snd a => .snd (mapExpr a)
  | .inl a => .inl (mapExpr a)
  | .inr a => .inr (mapExpr a)
  | .none => .none
  | .some a => .some (mapExpr a)
  | .caseOpt e n s => .caseOpt (mapExpr e) (mapExpr n) (mapExpr s)
  | .caseSum e l r => .caseSum (mapExpr e) (mapExpr l) (mapExpr r)
  | .letE e b => .letE (mapExpr e) (mapExpr b)
  | .op o a => mapOpExpr o (mapExpr a)
  | .nil => .nil
  | .cons x l => .cons (mapExpr x) (mapExpr l)
  | .len l => .len (mapExpr l)
  | .take n l => .take (mapExpr n) (mapExpr l)
  | .appendL K a b => .appendL K (mapExpr a) (mapExpr b)
  | .findB K l p => .findB K (mapExpr l) (mapExpr p)
  | .anyB K l p => .anyB K (mapExpr l) (mapExpr p)
  | .mapB K l f => .mapB K (mapExpr l) (mapExpr f)
  | .foldrB K l z f => .foldrB K (mapExpr l) (mapExpr z) (mapExpr f)
  | .tconst a => .tconst (mapExpr a)
  | .tget m i => .tget (mapExpr m) (mapExpr i)
  | .tset m i a => .tset (mapExpr m) (mapExpr i) (mapExpr a)

private theorem find?_embed {α α' : Type} (ea : α → α') (p' : α' → Bool) (p : α → Bool)
    (hp : ∀ x, p' (ea x) = p x) : ∀ xs : List α, (xs.map ea).find? p' = (xs.find? p).map ea
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.find?_cons, hp x]; cases p x <;> simp [find?_embed ea p' p hp xs]

private theorem any_embed {α α' : Type} (ea : α → α') (p' : α' → Bool) (p : α → Bool)
    (hp : ∀ x, p' (ea x) = p x) : ∀ xs : List α, (xs.map ea).any p' = xs.any p
  | [] => rfl
  | x :: xs => by simp [List.map_cons, hp x, any_embed ea p' p hp xs]

private theorem map_embed {α β α' β' : Type} (ea : α → α') (eb : β → β')
    (f' : α' → β') (f : α → β) (hf : ∀ x, f' (ea x) = eb (f x)) :
    ∀ xs : List α, (xs.map ea).map f' = (xs.map f).map eb
  | [] => rfl
  | x :: xs => by simp [List.map_cons, hf x, map_embed ea eb f' f hf xs]

private theorem foldr_embed {α β α' β' : Type} (ea : α → α') (eb : β → β')
    (g : α' → β' → β') (f : α → β → β) (h : ∀ x acc, g (ea x) (eb acc) = eb (f x acc)) (z : β) :
    ∀ xs : List α, (xs.map ea).foldr g (eb z) = eb (xs.foldr f z)
  | [] => rfl
  | x :: xs => by simp [List.foldr_cons, foldr_embed ea eb g f h z xs, h]

theorem mapOpExpr_eval {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    (o : SignalPqxdh.LegacyCosted.pqxdhOps.Op)
    (a : Expr pqAtomicOps (embedCtx Γ) (embedTy (SignalPqxdh.LegacyCosted.pqxdhOps.dom o)))
    (x : (SignalPqxdh.LegacyCosted.pqxdhOps.dom o).denote) (ρ : Env Γ)
    (ha : a.eval (embedEnv ρ) = embedVal (SignalPqxdh.LegacyCosted.pqxdhOps.dom o) x) :
    (mapOpExpr o a).eval (embedEnv ρ) =
      embedVal (SignalPqxdh.LegacyCosted.pqxdhOps.cod o) (SignalPqxdh.LegacyCosted.pqxdhOps.eval o x) := by
  rcases o with o | o <;> cases o <;> first | rfl | exact congrArg _ ha

theorem mapExpr_eval {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) :
    (mapExpr e).eval (embedEnv ρ) = embedVal t (e.eval ρ) := by
  induction e with
  | var v => exact embedEnv_get ρ v
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | tget _ _ iha ihb =>
    simp [mapExpr, Expr.eval, embedVal, iha ρ, ihb ρ]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    simp [mapExpr, Expr.eval, embedVal, iha ρ]
  | ite _ _ _ ihc iha ihb => simp only [mapExpr, Expr.eval, ihc ρ, embedVal]; split <;> [exact iha ρ; exact ihb ρ]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [mapExpr, Expr.eval, ihe ρ]
    cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihe ihl ihr =>
    simp only [mapExpr, Expr.eval, ihe ρ]
    cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | letE e _ ihe ihb =>
      simp only [mapExpr, Expr.eval, ihe ρ]
      exact ihb (.cons (e.eval ρ) ρ)
  | op o a iha => exact mapOpExpr_eval o (mapExpr a) (a.eval ρ) ρ (iha ρ)
  | take _ _ ihn ihl => simp only [mapExpr, Expr.eval, ihn ρ, ihl ρ, embedVal, List.map_take]
  | appendL _ _ _ iha ihb => simp only [mapExpr, Expr.eval, iha ρ, ihb ρ, embedVal, List.map_take, List.map_append]
  | findB K l p ihl ihp =>
    simp only [mapExpr, Expr.eval, ihl ρ, embedVal, ← List.map_take]
    rw [find?_embed (embedVal _) _ _ (fun x => by simpa [embedVal] using ihp (.cons x ρ)) ((l.eval ρ).take K)]
    cases ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) <;> rfl
  | anyB K l _ ihl ihp =>
    simp only [mapExpr, Expr.eval, ihl ρ, embedVal, ← List.map_take]
    exact any_embed (embedVal _) _ _ (fun x => ihp (.cons x ρ)) ((l.eval ρ).take K)
  | mapB K l _ ihl ihf =>
    simp only [mapExpr, Expr.eval, ihl ρ, embedVal, ← List.map_take]
    exact map_embed (embedVal _) (embedVal _) _ _ (fun x => ihf (.cons x ρ)) ((l.eval ρ).take K)
  | foldrB K l z _ ihl ihz ihf =>
    simp only [mapExpr, Expr.eval, ihl ρ, ihz ρ, embedVal, ← List.map_take]
    exact foldr_embed (embedVal _) (embedVal _) _ _ (fun x acc =>
        ihf (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take K)
  | tset _ _ _ ihm ihi iha =>
    simp only [mapExpr, Expr.eval, ihm ρ, ihi ρ, iha ρ, embedVal]; funext _; split <;> rfl

theorem expr_cost_le_three_halves {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty SignalPqxdh.LegacyCosted.pqSig} (e : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ t) :
    2 * (mapExpr e).cost + nonNat t ≤ 3 * e.cost := by
  induction e with
  | nat _ | add _ _ _ _ | sub _ _ _ _ | mulK _ _ _ | divK _ _ _ | modK _ _ _ =>
    simp only [mapExpr, Expr.cost, nonNat] at *
    omega
  | findB K _ p ihl ihp | anyB K _ p ihl ihp | mapB K _ p ihl ihp =>
    refine add_nonNat_le _ _ ?_
    simp only [mapExpr, Expr.cost] at ihl ihp ⊢
    have := Nat.mul_le_mul_left K (show 2 * ((mapExpr p).cost + 1) ≤ 3 * (p.cost + 1) by omega); nlinarith
  | foldrB K _ _ f ihl ihz ihf =>
    refine add_nonNat_le _ _ ?_
    simp only [mapExpr, Expr.cost] at ihl ihz ihf ⊢
    have := Nat.mul_le_mul_left K (show 2 * ((mapExpr f).cost + 1) ≤ 3 * (f.cost + 1) by omega); nlinarith
  | op o _ iha =>
    rcases o with o | o
    · cases o with
      | len w =>
        have := _root_.ReductionDsl.one_le_bits w.val
        simp only [mapExpr, mapOpExpr, Expr.cost, pqAtomicOps, atomicPureOps, AtomicPureOp.cost,
          SignalPqxdh.LegacyCosted.pqxdhOps, Ops.sum, Sum.elim_inl, SignalPqxdh.LegacyCosted.pqBytesOps,
          SignalPqxdh.LegacyCosted.B, nonNat] at iha ⊢; omega
      | lit w _ =>
        have := w.2
        simp only [mapExpr, mapOpExpr, Expr.cost, pqAtomicOps, atomicPureOps, AtomicPureOp.cost,
          SignalPqxdh.LegacyCosted.pqxdhOps, Ops.sum, Sum.elim_inl, SignalPqxdh.LegacyCosted.pqBytesOps,
          SignalPqxdh.LegacyCosted.B, nonNat] at iha ⊢; omega
      | cat m n | eq m n | widen m n | takeK m n =>
        have := m.2
        have := n.2
        refine add_nonNat_le _ _ ?_
        simp only [mapExpr, mapOpExpr, Expr.cost, pqAtomicOps, atomicPureOps, AtomicPureOp.cost,
          SignalPqxdh.LegacyCosted.pqxdhOps, Ops.sum, Sum.elim_inl, SignalPqxdh.LegacyCosted.pqBytesOps,
          SignalPqxdh.LegacyCosted.B, nonNat] at iha ⊢; omega
      | cons _ w | take w | drop w =>
        have := w.2
        refine add_nonNat_le _ _ ?_
        simp only [mapExpr, mapOpExpr, Expr.cost, pqAtomicOps, atomicPureOps, AtomicPureOp.cost,
          SignalPqxdh.LegacyCosted.pqxdhOps, Ops.sum, Sum.elim_inl, SignalPqxdh.LegacyCosted.pqBytesOps,
          SignalPqxdh.LegacyCosted.B, nonNat] at iha ⊢; omega
      | varint =>
        refine add_nonNat_le _ _ ?_
        simp only [mapExpr, mapOpExpr, Expr.cost, pqAtomicOps, atomicPureOps, AtomicPureOp.cost,
          SignalPqxdh.LegacyCosted.pqxdhOps, Ops.sum, Sum.elim_inl, SignalPqxdh.LegacyCosted.pqBytesOps,
          SignalPqxdh.LegacyCosted.B, nonNat] at iha ⊢; omega
    · cases o <;> (refine add_nonNat_le _ _ ?_; simp only [mapExpr, mapOpExpr, Expr.cost, pqAtomicOps,
        atomicPureOps, AtomicPureOp.cost, SignalPqxdh.LegacyCosted.pqxdhOps, Ops.sum, Sum.elim_inr,
        SignalPqxdh.LegacyCosted.pqU32Ops, SignalPqxdh.LegacyCosted.U32, nonNat] at iha ⊢; omega)
  | _ =>
      refine add_nonNat_le _ _ ?_
      simp only [mapExpr, Expr.cost] at *
      omega

theorem expr_cost_two_mul_le {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty SignalPqxdh.LegacyCosted.pqSig} (e : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ t) :
    2 * (mapExpr e).cost ≤ 3 * e.cost := by
      have := expr_cost_le_three_halves e
      omega

/-! ## Samplers and target interfaces -/

theorem toU8_toLEBytes_16 (w : BitVec 128) :
    CryptoVerification.E2E.toU8 (_root_.ReductionDsl.toLEBytes 16 w) = SignalPqxdh.word128ToBytes w := by
  simp only [CryptoVerification.E2E.toU8, _root_.ReductionDsl.toLEBytes, SignalPqxdh.word128ToBytes, List.map_ofFn]
  congr 1
  funext i
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt8.ofNat, BitVec.extractLsb'_toNat]

structure AtomicIface {ι : Type} (T : OracleSpec ι) where
  fwdU : (n : ℕ) → OracleComp T (Fin (n + 1))
  Tag : Type
  dom : Tag → Ty pqAtomicSig
  cod : Tag → Ty pqAtomicSig
  enc : (g : Tag) → (dom g).denote → ι
  dec : (g : Tag) → (x : (dom g).denote) → T (enc g x) → (cod g).denote
  qCost : Tag → ℕ

@[expose, reducible] def AtomicIface.toIface {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) :
    Iface pqAtomicSig T where
  fwdU := A.fwdU; uCost := 1; Tag := A.Tag; dom := A.dom; cod := A.cod
  enc := A.enc; dec := A.dec; qCost := A.qCost; smp := pqAtomicSamplers

@[expose, reducible] def aiOfIface {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) :
    AtomicIface T where
  fwdU := I.fwdU; Tag := I.Tag; dom := I.dom; cod := I.cod; enc := I.enc; dec := I.dec; qCost := I.qCost

@[expose, reducible] def aiPrim : AtomicIface SignalPqxdh.PrimBaseSpec := aiOfIface pqPrimIface
@[expose, reducible] def aiSigDdh : AtomicIface (SignalPqxdh.PrimBaseSpec + SignalPqxdh.sigAndDdhSpec) :=
  aiOfIface pqSigAndDdhIface
@[expose, reducible] def aiEufCma : AtomicIface (SignalPqxdh.PrimBaseSpec + SignalPqxdh.sigOracleSpec) :=
  aiOfIface SignalPqxdh.Costed.pqxdhEufCmaIface
@[expose, reducible] def aiGapDh : AtomicIface (SignalPqxdh.PrimBaseSpec + SignalPqxdh.gapDhOracleSpec) :=
  aiOfIface SignalPqxdh.Costed.pqGapDhIface
@[expose, reducible] def aiAuthPrim : AtomicIface SignalPqxdh.PrimBaseSpec :=
  aiOfIface SignalPqxdh.Costed.pqAuthPrimIface
@[expose, reducible] def aiAuthEufCma : AtomicIface (SignalPqxdh.PrimBaseSpec + SignalPqxdh.sigOracleSpec) :=
  aiOfIface SignalPqxdh.Costed.pqAuthEufCmaIface
@[expose, reducible] def aiAuthGapDh : AtomicIface (SignalPqxdh.PrimBaseSpec + SignalPqxdh.gapDhOracleSpec) :=
  aiOfIface SignalPqxdh.Costed.pqAuthGapDhIface
@[expose, reducible] def aiPrfMk : AtomicIface (SignalPqxdh.PrimBaseSpec + SignalPqxdh.prfMsgKeysSpec) :=
  aiOfIface SignalPqxdh.Costed.pqPrfMkIface
@[expose, reducible] def aiPrfHmac : AtomicIface (SignalPqxdh.PrimBaseSpec + SignalPqxdh.prfHmacSpec) :=
  aiOfIface SignalPqxdh.Costed.pqPrfHmacIface
@[expose, reducible] def aiAuthSigDdh : AtomicIface (SignalPqxdh.PrimBaseSpec + SignalPqxdh.sigAndDdhSpec) :=
  aiOfIface SignalPqxdh.Costed.pqAuthSigAndDdhIface

@[expose] def r64W : SignalPqxdh.LegacyCosted.PSamp → ℕ
  | .random64 => 1
  | _ => 0

@[expose] def mapSamp {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) {Γ : List (Ty pqAtomicSig)} :
    (s : SignalPqxdh.LegacyCosted.PSamp) → Comp pqAtomicOps A.toIface Γ (embedTy s.ty)
  | .bool => Comp.sample (I := A.toIface) UniformSamplerTag.bool .unit
  | .index N => Comp.sample (I := A.toIface) (UniformSamplerTag.index N) .unit
  | .bytes32 =>
    .bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv256) .unit)
      (.ret (aop .bv256ToPbytes32 .v0))
  | .random64 =>
    .bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv256) .unit)
      (.bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv256) .unit)
        (.ret (aop (.pbytesCat 32 32) (.pair (aop .bv256ToPbytes32 .v1) (aop .bv256ToPbytes32 .v0)))))
  | .drKey96 =>
    .bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv256) .unit)
      (.bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv256) .unit)
        (.bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv256) .unit)
          (.ret (.pair (aop .bv256ToPbytes32 .v2)
            (.pair (aop .bv256ToPbytes32 .v1) (aop .bv256ToPbytes32 .v0))))))
  | .msgKeys80 =>
    .bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv256) .unit)
      (.bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv256) .unit)
        (.bind (Comp.sample (I := A.toIface) (UniformSamplerTag.base .bv128) .unit)
          (.ret (.pair (aop .bv256ToPbytes32 .v2)
            (.pair (aop .bv256ToPbytes32 .v1) (aop (.bytesToPbytes 16) (aop .bv128ToBytes16 .v0)))))))

@[simp] theorem mapSamp_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (w' : A.Tag → ℕ) {Γ : List (Ty pqAtomicSig)} (s : SignalPqxdh.LegacyCosted.PSamp) :
    (mapSamp A (Γ := Γ) s).queries w' (fun _ => 0) = 0 := by cases s <;> simp [mapSamp, Comp.queries]

theorem mapSamp_cost_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : SignalPqxdh.LegacyCosted.PSamp) :
    2 * (mapSamp A (Γ := Γ) s).cost ≤ 3 * (1 + s.cost) + 78 * r64W s := by
  cases s <;> simp only [mapSamp, r64W, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
    AtomicIface.toIface, pqAtomicSamplers, atomicBaseSamplers, unifSamplers, AtomicBaseUnif.cost,
    pqAtomicOps, atomicPureOps, AtomicPureOp.cost, SignalPqxdh.LegacyCosted.PSamp.cost,
    SignalPqxdh.LegacyCosted.PSamp.ty, SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B,
    SignalPqxdh.LegacyCosted.drKeyT, SignalPqxdh.LegacyCosted.msgKeysT, PNat.val_ofNat] <;> omega

private theorem atomicPureOp_eval_bv256ToPbytes32 (v : BitVec 256) :
    AtomicPureOp.eval 0 Empty .bv256ToPbytes32 v = SignalPqxdh.word256ToBytes v := rfl

private theorem atomicPureOp_eval_pbytesCat (m n : ℕ+) (x : SignalPqxdh.Bytes × SignalPqxdh.Bytes) :
    AtomicPureOp.eval 0 Empty (.pbytesCat m n) x = x.1 ++ x.2 := rfl

private theorem atomicPureOp_eval_bytesToPbytes (w : ℕ+) (x : List (BitVec 8)) :
    AtomicPureOp.eval 0 Empty (.bytesToPbytes w) x = CryptoVerification.E2E.toU8 x := rfl

private theorem atomicPureOp_eval_bv128ToBytes16 (v : BitVec 128) :
    AtomicPureOp.eval 0 Empty .bv128ToBytes16 v = _root_.ReductionDsl.toLEBytes 16 v := rfl

theorem mapSamp_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (hfwd : A.fwdU = I.fwdU) {Γ : List (Ty pqAtomicSig)}
    (s : SignalPqxdh.LegacyCosted.PSamp) (ρ : Env Γ) :
    (mapSamp A s).eval ρ = embedVal s.ty <$> I.liftP s.run := by
  have hLift : ∀ {α} (p : ProbComp α), A.toIface.liftP p = I.liftP p := fun p => by
    simp [Iface.liftP, AtomicIface.toIface, hfwd]
  have hIdx : ∀ N, SignalPqxdh.LegacyCosted.sampleIndex N = sampleIndex N := fun _ => rfl
  cases s with
  | bool | index N =>
    simp [mapSamp, Comp.eval, hLift, hIdx, SignalPqxdh.LegacyCosted.PSamp.run, embedVal]
  | _ =>
    simp [mapSamp, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, pqAtomicOps,
      atomicPureOps, atomicPureOp_eval_bv256ToPbytes32, atomicPureOp_eval_pbytesCat,
      atomicPureOp_eval_bytesToPbytes, atomicPureOp_eval_bv128ToBytes16, hLift, hfwd,
      Iface.liftP, SignalPqxdh.LegacyCosted.PSamp.run,
      SignalPqxdh.sampleBytes32, SignalPqxdh.sampleRandom64, SignalPqxdh.sampleDRKey96,
      SignalPqxdh.sampleMessageKeys80, SignalPqxdh.LegacyCosted.drKeyV, SignalPqxdh.LegacyCosted.msgKeysV,
      toU8_toLEBytes_16, simulateQ_bind, simulateQ_map, simulateQ_pure, bind_assoc, map_eq_bind_pure_comp,
      embedVal, embedBase]; rfl

structure TagLift {ι : Type} {T : OracleSpec ι}
    (I : Iface SignalPqxdh.LegacyCosted.pqSig T) (A : AtomicIface T) where
  hfwd : A.fwdU = I.fwdU
  hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers
  unsupportedW : I.Tag → ℕ
  mapQuery : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
    Expr pqAtomicOps Γ (embedTy (I.dom g)) → Comp pqAtomicOps A.toIface Γ (embedTy (I.cod g))
  cost_le : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
    (mapQuery g e).cost ≤ e.cost + I.qCost g
  eval_eq : ∀ {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} (g : I.Tag),
    unsupportedW g = 0 →
    ∀ (e : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ (I.dom g)) (ρ : Env Γ),
      (mapQuery g (mapExpr e)).eval (embedEnv ρ) =
        embedVal (I.cod g) <$> (I.dec g (e.eval ρ) <$> (liftM (T.query (I.enc g (e.eval ρ))) : OracleComp T _))

@[expose] def keyIndUnsupportedPrimW : SignalPqxdh.LegacyCosted.PTag → ℕ
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .sigSign _ | .sigVerify _ | .kemKeyGen | .kemEncaps | .kemDecaps | .hkdfDerive96 _ => 0
  | _ => 1

@[expose] def mapKeyIndPrimTag {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : PTag),
      Expr pqAtomicOps Γ (t.dom (ℓ := 0) (Pt := Empty)) →
      Comp pqAtomicOps A.toIface Γ (t.cod (ℓ := 0) (Pt := Empty))) :
    (g : SignalPqxdh.LegacyCosted.PTag) →
      Expr pqAtomicOps Γ (embedTy g.dom) → Comp pqAtomicOps A.toIface Γ (embedTy g.cod)
  | .x25519, e => inj .x25519 e
  | .x25519Base, e => inj .x25519Base e
  | .isCanonical, e => inj .isCanonical e
  | .pow8, e => inj .pow8 e
  | .sigPkGen, e => inj .sigPkGen e
  | .sigSign m, e => inj (.sigSign m) e
  | .sigVerify m, e => inj (.sigVerify m) e
  | .kemKeyGen, e => inj .kemKeyGen e
  | .kemEncaps, e => inj .kemEncaps e
  | .kemDecaps, e => inj .kemDecaps e
  | .hkdfDerive96 w, e => inj (.hkdfDerive96 w) e
  | .rootCreateChain, _ => .ret (.pair (aop (.pbytesLit 32 []) .unit) (aop (.pbytesLit 32 []) .unit))
  | .chainKdfSeed, _ => .ret (aop (.pbytesLit 32 []) .unit)
  | .chainKdfNext, _ => .ret (aop (.pbytesLit 32 []) .unit)
  | .spqrInitSend _ _, _ => .ret .none
  | .spqrInitRecv _ _, _ => .ret .none
  | .deriveMsgKeys _, _ =>
    .ret (.pair (aop (.pbytesLit 32 []) .unit) (.pair (aop (.pbytesLit 32 []) .unit)
        (aop (.pbytesLit 16 []) .unit)))
  | .aeadEnc _ _ c, _ => .ret (aop (.pbytesLit c []) .unit)
  | .aeadDec _ _ _, _ => .ret .none

def mapAuthPrimTag : SignalPqxdh.LegacyCosted.PTag → SignalPqxdh.Costed.AuthPTag
  | .x25519 => .inl .x25519
  | .x25519Base => .inl .x25519Base
  | .isCanonical => .inl .isCanonical
  | .pow8 => .inl .pow8
  | .sigPkGen => .inl .sigPkGen
  | .sigSign m => .inl (.sigSign m)
  | .sigVerify m => .inl (.sigVerify m)
  | .kemKeyGen => .inl .kemKeyGen
  | .kemEncaps => .inl .kemEncaps
  | .kemDecaps => .inl .kemDecaps
  | .hkdfDerive96 w => .inl (.hkdfDerive96 w)
  | .rootCreateChain => .inr .rootCreateChain
  | .chainKdfSeed => .inr .chainKdfSeed
  | .chainKdfNext => .inr .chainKdfNext
  | .spqrInitSend p c => .inr (.spqrInitSend p c)
  | .spqrInitRecv p c => .inr (.spqrInitRecv p c)
  | .deriveMsgKeys s => .inr (.deriveMsgKeys s)
  | .aeadEnc a m c => .inr (.aeadEnc a m c)
  | .aeadDec a c m => .inr (.aeadDec a c m)

@[expose] def mapAuthPrimQuery {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : SignalPqxdh.Costed.AuthPTag),
      Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps A.toIface Γ t.cod) :
    (g : SignalPqxdh.LegacyCosted.PTag) →
      Expr pqAtomicOps Γ (embedTy g.dom) → Comp pqAtomicOps A.toIface Γ (embedTy g.cod)
  | .x25519, e => inj (.inl .x25519) e
  | .x25519Base, e => inj (.inl .x25519Base) e
  | .isCanonical, e => inj (.inl .isCanonical) e
  | .pow8, e => inj (.inl .pow8) e
  | .sigPkGen, e => inj (.inl .sigPkGen) e
  | .sigSign m, e => inj (.inl (.sigSign m)) e
  | .sigVerify m, e => inj (.inl (.sigVerify m)) e
  | .kemKeyGen, e => inj (.inl .kemKeyGen) e
  | .kemEncaps, e => inj (.inl .kemEncaps) e
  | .kemDecaps, e => inj (.inl .kemDecaps) e
  | .hkdfDerive96 w, e => inj (.inl (.hkdfDerive96 w)) e
  | .rootCreateChain, e => inj (.inr .rootCreateChain) e
  | .chainKdfSeed, e => inj (.inr .chainKdfSeed) e
  | .chainKdfNext, e => inj (.inr .chainKdfNext) e
  | .spqrInitSend p c, e => inj (.inr (.spqrInitSend p c)) e
  | .spqrInitRecv p c, e => inj (.inr (.spqrInitRecv p c)) e
  | .deriveMsgKeys s, e => inj (.inr (.deriveMsgKeys s)) e
  | .aeadEnc a m c, e => inj (.inr (.aeadEnc a m c)) e
  | .aeadDec a c m, e => inj (.inr (.aeadDec a c m)) e

private theorem eval_query_of_defeq {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (t' : A.Tag) (e' : Expr pqAtomicOps Γ (A.dom t'))
    (ρ' : Env Γ) (v : (A.dom t').denote) (hv : e'.eval ρ' = v) :
    (Comp.query (I := A.toIface) t' e').eval ρ' =
      A.dec t' v <$> (liftM (T.query (A.enc t' v)) : OracleComp T _) := by
        cases hv
        rfl

private theorem mapKeyIndPrimTag_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : PTag), Expr pqAtomicOps Γ (t.dom (ℓ := 0) (Pt := Empty)) →
      Comp pqAtomicOps A.toIface Γ (t.cod (ℓ := 0) (Pt := Empty)))
    (hinj : ∀ t e', (inj t e').cost = e'.cost + t.qCost)
    (g : SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ (embedTy g.dom)) :
    (mapKeyIndPrimTag inj g e).cost ≤ e.cost + SignalPqxdh.LegacyCosted.pqPrimIface.qCost g := by
  cases g <;> simp only [mapKeyIndPrimTag, hinj, Comp.cost, Expr.cost, PTag.qCost, pqAtomicOps,
    atomicPureOps, AtomicPureOp.cost, List.length_nil, SignalPqxdh.LegacyCosted.pqPrimIface,
    SignalPqxdh.LegacyCosted.PTag.dom, SignalPqxdh.LegacyCosted.PTag.cod,
    SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B, SignalPqxdh.LegacyCosted.drKeyT,
    SignalPqxdh.LegacyCosted.msgKeysT, PNat.val_ofNat] <;> omega

private theorem mapAuthPrimQuery_cost_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : SignalPqxdh.Costed.AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps A.toIface Γ t.cod)
    (hinj : ∀ t e', (inj t e').cost = e'.cost + SignalPqxdh.Costed.AuthPTag.qCost t)
    (g : SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ (embedTy g.dom)) :
    (mapAuthPrimQuery inj g e).cost ≤ e.cost + SignalPqxdh.LegacyCosted.pqPrimIface.qCost g := by
  cases g <;> simp only [mapAuthPrimQuery, hinj, SignalPqxdh.Costed.AuthPTag.qCost, PTag.qCost,
    SignalPqxdh.Costed.FirstMsgPTag.qCost, SignalPqxdh.LegacyCosted.pqPrimIface,
    SignalPqxdh.LegacyCosted.PTag.dom, SignalPqxdh.LegacyCosted.PTag.cod,
    SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B, SignalPqxdh.LegacyCosted.drKeyT,
    SignalPqxdh.LegacyCosted.msgKeysT, PNat.val_ofNat] <;> omega

@[expose] def tlPrimKeyInd : TagLift SignalPqxdh.LegacyCosted.pqPrimIface aiPrim where
  hfwd := rfl; hsmp := rfl; unsupportedW := keyIndUnsupportedPrimW
  mapQuery g e := mapKeyIndPrimTag (fun t e' => Comp.query (I := aiPrim.toIface) t e') g e
  cost_le g e := by exact mapKeyIndPrimTag_cost_le _ (fun _ _ => rfl) g e
  eval_eq g hOk e ρ := by
    cases g <;> simp only [keyIndUnsupportedPrimW] at hOk
    all_goals try contradiction
    all_goals
      dsimp only [mapKeyIndPrimTag]
      refine (eval_query_of_defeq aiPrim _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      first | rfl | (refine congrArg (· <$> _) (funext fun r => ?_); cases r <;> rfl)

@[expose] def tlSigDdhKeyInd : TagLift SignalPqxdh.LegacyCosted.pqSigAndDdhIface aiSigDdh where
  hfwd := rfl; hsmp := rfl
  unsupportedW | .inl t => keyIndUnsupportedPrimW t | .inr _ => 0
  mapQuery
    | .inl t, e => mapKeyIndPrimTag (fun t' e' => Comp.query (I := aiSigDdh.toIface) (Sum.inl t') e') t e
    | .inr (.inl m), e => Comp.query (I := aiSigDdh.toIface) (Sum.inr (Sum.inl m)) e
    | .inr (.inr _), e => Comp.query (I := aiSigDdh.toIface) (Sum.inr (Sum.inr ())) e
  cost_le g e := by
    rcases g with t | (m | ⟨⟩)
    · exact mapKeyIndPrimTag_cost_le _ (fun _ _ => rfl) t e
    · simp [Comp.cost, aiSigDdh, aiOfIface, pqSigAndDdhIface, SignalPqxdh.LegacyCosted.pqSigAndDdhIface,
        SignalPqxdh.LegacyCosted.pqChalIface, SignalPqxdh.LegacyCosted.ChallengerOracle.qCost,
        SignalPqxdh.LegacyCosted.sigAndDdhOracle, SignalPqxdh.LegacyCosted.Ty.wd,
            SignalPqxdh.LegacyCosted.B]; omega
    · simp [Comp.cost, aiSigDdh, aiOfIface, pqSigAndDdhIface, SignalPqxdh.LegacyCosted.pqSigAndDdhIface,
        SignalPqxdh.LegacyCosted.pqChalIface, SignalPqxdh.LegacyCosted.ChallengerOracle.qCost,
        SignalPqxdh.LegacyCosted.sigAndDdhOracle, SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B]
  eval_eq g hOk e ρ := by
    rcases g with t | (m | ⟨⟩)
    · cases t <;> simp only [keyIndUnsupportedPrimW] at hOk
      all_goals try contradiction
      all_goals
        dsimp only [mapKeyIndPrimTag]
        refine (eval_query_of_defeq aiSigDdh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
        rw [Functor.map_map]
        first | rfl | (refine congrArg (· <$> _) (funext fun r => ?_); cases r <;> rfl)
    · refine (eval_query_of_defeq aiSigDdh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl
    · refine (eval_query_of_defeq aiSigDdh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl

@[expose] def tlEufCmaKeyInd : TagLift SignalPqxdh.LegacyCosted.pqxdhEufCmaIface aiEufCma where
  hfwd := rfl; hsmp := rfl
  unsupportedW | .inl t => keyIndUnsupportedPrimW t | .inr _ => 0
  mapQuery
    | .inl t, e => mapKeyIndPrimTag (fun t' e' => Comp.query (I := aiEufCma.toIface) (Sum.inl t') e') t e
    | .inr m, e => Comp.query (I := aiEufCma.toIface) (Sum.inr m) e
  cost_le g e := by
    rcases g with t | m
    · exact mapKeyIndPrimTag_cost_le _ (fun _ _ => rfl) t e
    · simp [Comp.cost, aiEufCma, aiOfIface, SignalPqxdh.Costed.pqxdhEufCmaIface, SignalPqxdh.Costed.pqChalIface,
        SignalPqxdh.Costed.eufCmaSignOracle, SignalPqxdh.LegacyCosted.pqxdhEufCmaIface,
        SignalPqxdh.LegacyCosted.pqChalIface, SignalPqxdh.LegacyCosted.ChallengerOracle.qCost,
        SignalPqxdh.LegacyCosted.eufCmaSignOracle, SignalPqxdh.LegacyCosted.Ty.wd,
            SignalPqxdh.LegacyCosted.B]; omega
  eval_eq g hOk e ρ := by
    rcases g with t | m
    · cases t <;> simp only [keyIndUnsupportedPrimW] at hOk
      all_goals try contradiction
      all_goals
        dsimp only [mapKeyIndPrimTag]
        refine (eval_query_of_defeq aiEufCma _ _ _ _ (mapExpr_eval e ρ)).trans ?_
        rw [Functor.map_map]
        first | rfl | (refine congrArg (· <$> _) (funext fun r => ?_); cases r <;> rfl)
    · refine (eval_query_of_defeq aiEufCma _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl

@[expose] def tlGapDhKeyInd : TagLift SignalPqxdh.LegacyCosted.pqGapDhIface aiGapDh where
  hfwd := rfl; hsmp := rfl
  unsupportedW | .inl t => keyIndUnsupportedPrimW t | .inr _ => 0
  mapQuery
    | .inl t, e => mapKeyIndPrimTag (fun t' e' => Comp.query (I := aiGapDh.toIface) (Sum.inl t') e') t e
    | .inr _, e => Comp.query (I := aiGapDh.toIface) (Sum.inr ()) e
  cost_le g e := by
    rcases g with t | ⟨⟩
    · exact mapKeyIndPrimTag_cost_le _ (fun _ _ => rfl) t e
    · simp [Comp.cost, aiGapDh, aiOfIface, SignalPqxdh.Costed.pqGapDhIface, SignalPqxdh.Costed.pqChalIface,
        SignalPqxdh.Costed.gapDhDdhOracle, SignalPqxdh.LegacyCosted.pqGapDhIface,
        SignalPqxdh.LegacyCosted.pqChalIface, SignalPqxdh.LegacyCosted.ChallengerOracle.qCost,
        SignalPqxdh.LegacyCosted.gapDhDdhOracle, SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B]
  eval_eq g hOk e ρ := by
    rcases g with t | ⟨⟩
    · cases t <;> simp only [keyIndUnsupportedPrimW] at hOk
      all_goals try contradiction
      all_goals
        dsimp only [mapKeyIndPrimTag]
        refine (eval_query_of_defeq aiGapDh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
        rw [Functor.map_map]
        first | rfl | (refine congrArg (· <$> _) (funext fun r => ?_); cases r <;> rfl)
    · refine (eval_query_of_defeq aiGapDh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl

@[expose] def tlAuthPrim : TagLift SignalPqxdh.LegacyCosted.pqPrimIface aiAuthPrim where
  hfwd := rfl; hsmp := rfl; unsupportedW _ := 0
  mapQuery g e := mapAuthPrimQuery (fun t e' => Comp.query (I := aiAuthPrim.toIface) t e') g e
  cost_le g e := by exact mapAuthPrimQuery_cost_le _ (fun _ _ => rfl) g e
  eval_eq g _ e ρ := by
    cases g
    all_goals
      dsimp only [mapAuthPrimQuery]
      refine (eval_query_of_defeq aiAuthPrim _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      first
        | rfl
        | (refine congrArg (· <$> _) (funext fun r => ?_); first
            | (cases r <;> rfl)
            | (rcases r with _ | ⟨_, _ | _, _⟩ <;> rfl))
        | (rcases e.eval ρ with ⟨_, _ | _⟩ <;> rfl)

@[expose] def tlAuthEufCma : TagLift SignalPqxdh.LegacyCosted.pqxdhEufCmaIface aiAuthEufCma where
  hfwd := rfl; hsmp := rfl; unsupportedW _ := 0
  mapQuery
    | .inl t, e => mapAuthPrimQuery (fun t' e' => Comp.query (I := aiAuthEufCma.toIface) (Sum.inl t') e') t e
    | .inr m, e => Comp.query (I := aiAuthEufCma.toIface) (Sum.inr m) e
  cost_le g e := by
    rcases g with t | m
    · exact mapAuthPrimQuery_cost_le _ (fun _ _ => rfl) t e
    · simp [Comp.cost, aiAuthEufCma, aiOfIface, SignalPqxdh.Costed.pqAuthEufCmaIface,
        SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.eufCmaSignOracle,
        SignalPqxdh.LegacyCosted.pqxdhEufCmaIface, SignalPqxdh.LegacyCosted.pqChalIface,
        SignalPqxdh.LegacyCosted.ChallengerOracle.qCost, SignalPqxdh.LegacyCosted.eufCmaSignOracle,
        SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B]; omega
  eval_eq g _ e ρ := by
    rcases g with t | m
    · cases t
      all_goals
        dsimp only [mapAuthPrimQuery]
        refine (eval_query_of_defeq aiAuthEufCma _ _ _ _ (mapExpr_eval e ρ)).trans ?_
        rw [Functor.map_map]
        first
          | rfl
          | (refine congrArg (· <$> _) (funext fun r => ?_); first
              | (cases r <;> rfl)
              | (rcases r with _ | ⟨_, _ | _, _⟩ <;> rfl))
          | (rcases e.eval ρ with ⟨_, _ | _⟩ <;> rfl)
    · refine (eval_query_of_defeq aiAuthEufCma _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl

@[expose] def tlAuthSigDdh : TagLift SignalPqxdh.LegacyCosted.pqSigAndDdhIface aiAuthSigDdh where
  hfwd := rfl; hsmp := rfl; unsupportedW _ := 0
  mapQuery
    | .inl t, e => mapAuthPrimQuery (fun t' e' => Comp.query (I := aiAuthSigDdh.toIface) (Sum.inl t') e') t e
    | .inr (.inl m), e => Comp.query (I := aiAuthSigDdh.toIface) (Sum.inr (Sum.inl m)) e
    | .inr (.inr _), e => Comp.query (I := aiAuthSigDdh.toIface) (Sum.inr (Sum.inr ())) e
  cost_le g e := by
    rcases g with t | (m | ⟨⟩)
    · exact mapAuthPrimQuery_cost_le _ (fun _ _ => rfl) t e
    · simp [Comp.cost, aiAuthSigDdh, aiOfIface, SignalPqxdh.Costed.pqAuthSigAndDdhIface,
        SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.sigAndDdhOracle,
        SignalPqxdh.LegacyCosted.pqSigAndDdhIface, SignalPqxdh.LegacyCosted.pqChalIface,
        SignalPqxdh.LegacyCosted.ChallengerOracle.qCost, SignalPqxdh.LegacyCosted.sigAndDdhOracle,
        SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B]; omega
    · simp [Comp.cost, aiAuthSigDdh, aiOfIface, SignalPqxdh.Costed.pqAuthSigAndDdhIface,
        SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.sigAndDdhOracle,
        SignalPqxdh.LegacyCosted.pqSigAndDdhIface, SignalPqxdh.LegacyCosted.pqChalIface,
        SignalPqxdh.LegacyCosted.ChallengerOracle.qCost, SignalPqxdh.LegacyCosted.sigAndDdhOracle,
        SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B]
  eval_eq g _ e ρ := by
    rcases g with t | (m | ⟨⟩)
    · cases t
      all_goals
        dsimp only [mapAuthPrimQuery]
        refine (eval_query_of_defeq aiAuthSigDdh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
        rw [Functor.map_map]
        first
          | rfl
          | (refine congrArg (· <$> _) (funext fun r => ?_); first
              | (cases r <;> rfl)
              | (rcases r with _ | ⟨_, _ | _, _⟩ <;> rfl))
          | (rcases e.eval ρ with ⟨_, _ | _⟩ <;> rfl)
    · refine (eval_query_of_defeq aiAuthSigDdh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl
    · refine (eval_query_of_defeq aiAuthSigDdh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl

@[expose] def tlAuthGapDh : TagLift SignalPqxdh.LegacyCosted.pqGapDhIface aiAuthGapDh where
  hfwd := rfl; hsmp := rfl; unsupportedW _ := 0
  mapQuery
    | .inl t, e => mapAuthPrimQuery (fun t' e' => Comp.query (I := aiAuthGapDh.toIface) (Sum.inl t') e') t e
    | .inr _, e => Comp.query (I := aiAuthGapDh.toIface) (Sum.inr ()) e
  cost_le g e := by
    rcases g with t | ⟨⟩
    · exact mapAuthPrimQuery_cost_le _ (fun _ _ => rfl) t e
    · simp [Comp.cost, aiAuthGapDh, aiOfIface, SignalPqxdh.Costed.pqAuthGapDhIface,
        SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.gapDhDdhOracle,
        SignalPqxdh.LegacyCosted.pqGapDhIface, SignalPqxdh.LegacyCosted.pqChalIface,
        SignalPqxdh.LegacyCosted.ChallengerOracle.qCost, SignalPqxdh.LegacyCosted.gapDhDdhOracle,
        SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B]
  eval_eq g _ e ρ := by
    rcases g with t | ⟨⟩
    · cases t
      all_goals
        dsimp only [mapAuthPrimQuery]
        refine (eval_query_of_defeq aiAuthGapDh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
        rw [Functor.map_map]
        first
          | rfl
          | (refine congrArg (· <$> _) (funext fun r => ?_); first
              | (cases r <;> rfl)
              | (rcases r with _ | ⟨_, _ | _, _⟩ <;> rfl))
          | (rcases e.eval ρ with ⟨_, _ | _⟩ <;> rfl)
    · refine (eval_query_of_defeq aiAuthGapDh _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl

@[expose] def tlPrfMk : TagLift SignalPqxdh.LegacyCosted.pqPrfMkIface aiPrfMk where
  hfwd := rfl; hsmp := rfl; unsupportedW _ := 0
  mapQuery
    | .inl t, e => mapAuthPrimQuery (fun t' e' => Comp.query (I := aiPrfMk.toIface) (Sum.inl t') e') t e
    | .inr s, e => Comp.query (I := aiPrfMk.toIface) (Sum.inr s) e
  cost_le g e := by
    rcases g with t | s
    · exact mapAuthPrimQuery_cost_le _ (fun _ _ => rfl) t e
    · simp [Comp.cost, aiPrfMk, aiOfIface, SignalPqxdh.Costed.pqPrfMkIface,
        SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.msgKeyPrfOracle,
        SignalPqxdh.LegacyCosted.pqPrfMkIface, SignalPqxdh.LegacyCosted.pqChalIface,
        SignalPqxdh.LegacyCosted.ChallengerOracle.qCost, SignalPqxdh.LegacyCosted.msgKeyPrfOracle,
        SignalPqxdh.LegacyCosted.saltKeyEncCost, SignalPqxdh.LegacyCosted.Ty.wd,
        SignalPqxdh.LegacyCosted.B, SignalPqxdh.LegacyCosted.msgKeysT]; omega
  eval_eq g _ e ρ := by
    rcases g with t | s
    · cases t
      all_goals
        dsimp only [mapAuthPrimQuery]
        refine (eval_query_of_defeq aiPrfMk _ _ _ _ (mapExpr_eval e ρ)).trans ?_
        rw [Functor.map_map]
        first
          | rfl
          | (refine congrArg (· <$> _) (funext fun r => ?_); first
              | (cases r <;> rfl)
              | (rcases r with _ | ⟨_, _ | _, _⟩ <;> rfl))
          | (rcases e.eval ρ with ⟨_, _ | _⟩ <;> rfl)
    · refine (eval_query_of_defeq aiPrfMk _ _ _ _ (mapExpr_eval e ρ)).trans ?_; rw [Functor.map_map]; cases e.eval
        ρ <;> rfl

@[expose] def tlPrfHmac : TagLift SignalPqxdh.LegacyCosted.pqPrfHmacIface aiPrfHmac where
  hfwd := rfl; hsmp := rfl; unsupportedW _ := 0
  mapQuery
    | .inl t, e => mapAuthPrimQuery (fun t' e' => Comp.query (I := aiPrfHmac.toIface) (Sum.inl t') e') t e
    | .inr m, e => Comp.query (I := aiPrfHmac.toIface) (Sum.inr m) e
  cost_le g e := by
    rcases g with t | m
    · exact mapAuthPrimQuery_cost_le _ (fun _ _ => rfl) t e
    · simp [Comp.cost, aiPrfHmac, aiOfIface, SignalPqxdh.Costed.pqPrfHmacIface,
        SignalPqxdh.Costed.pqAuthChalIface, SignalPqxdh.Costed.hmacPrfOracle,
        SignalPqxdh.LegacyCosted.pqPrfHmacIface, SignalPqxdh.LegacyCosted.pqChalIface,
        SignalPqxdh.LegacyCosted.ChallengerOracle.qCost, SignalPqxdh.LegacyCosted.hmacPrfOracle,
        SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B]; omega
  eval_eq g _ e ρ := by
    rcases g with t | m
    · cases t
      all_goals
        dsimp only [mapAuthPrimQuery]
        refine (eval_query_of_defeq aiPrfHmac _ _ _ _ (mapExpr_eval e ρ)).trans ?_
        rw [Functor.map_map]
        first
          | rfl
          | (refine congrArg (· <$> _) (funext fun r => ?_); first
              | (cases r <;> rfl)
              | (rcases r with _ | ⟨_, _ | _, _⟩ <;> rfl))
          | (rcases e.eval ρ with ⟨_, _ | _⟩ <;> rfl)
    · refine (eval_query_of_defeq aiPrfHmac _ _ _ _ (mapExpr_eval e ρ)).trans ?_
      rw [Functor.map_map]
      rfl

/-! ## Monadic program translation -/

@[expose] def castLegacySamp {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) (s : I.smp.Samp) :
    SignalPqxdh.LegacyCosted.PSamp := cast (congrArg Samplers.Samp hsmp) s

@[simp] theorem castLegacySamp_ty {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) (s : I.smp.Samp) :
    (castLegacySamp hsmp s).ty = I.smp.sTy s := by
  revert hsmp s
  rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩
  rintro (rfl : smp = SignalPqxdh.LegacyCosted.pqSamplers) _
  rfl

@[expose] def mapSampH {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} (A : AtomicIface T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    Comp pqAtomicOps A.toIface Γ (embedTy (I.smp.sTy s)) :=
  castLegacySamp_ty hsmp s ▸ mapSamp A (castLegacySamp hsmp s)

theorem mapSampH_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (hfwd : A.fwdU = I.fwdU) (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) (ρ : Env Γ) (eVal : (I.smp.sDom s).denote) :
    (mapSampH A hsmp s).eval ρ = embedVal (I.smp.sTy s) <$> I.liftP (I.smp.samp s eVal) := by
  cases I
  dsimp only at hsmp
  subst hsmp
  exact mapSamp_eval hfwd s ρ

@[simp] theorem mapSampH_queries_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} (A : AtomicIface T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) (w' : A.Tag → ℕ)
    {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    (mapSampH A hsmp (Γ := Γ) s).queries w' (fun _ => 0) = 0 := by
  cases I
  dsimp only at hsmp
  subst hsmp
  exact mapSamp_queries_zero A w' s

@[expose] def mapSampCast {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    Comp pqAtomicOps A.toIface Γ (embedTy (I.smp.sTy s)) := mapSampH A tl.hsmp s

@[expose] def mapComp {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty SignalPqxdh.LegacyCosted.pqSig} :
    Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t → Comp pqAtomicOps A.toIface (embedCtx Γ) (embedTy t)
  | .ret e => .ret (mapExpr e)
  | .bind c k => .bind (mapComp tl c) (mapComp tl k)
  | .ite b c d => .ite (mapExpr b) (mapComp tl c) (mapComp tl d)
  | .caseOpt e n s => .caseOpt (mapExpr e) (mapComp tl n) (mapComp tl s)
  | .caseSum e l r => .caseSum (mapExpr e) (mapComp tl l) (mapComp tl r)
  | .sample s _ => mapSampCast tl s
  | .query g e => tl.mapQuery g (mapExpr e)
  | .iter n e body => .iter n (mapExpr e) (mapComp tl body)
  | .findM K l p => .findM K (mapExpr l) (mapComp tl p)
  | .anyM K l p => .anyM K (mapExpr l) (mapComp tl p)
  | .mapM K l f => .mapM K (mapExpr l) (mapComp tl f)
  | .consumeFirstM K l p mk => .consumeFirstM K (mapExpr l) (mapComp tl p) (mapExpr mk)
  | .foldM K l z f => .foldM K (mapExpr l) (mapExpr z) (mapComp tl f)

private theorem iterM_embed {m : Type → Type} [Monad m] [LawfulMonad m]
    {α α' : Type} (ea : α → α') (f' : α' → m α') (f : α → m α) (hf : ∀ a, f' (ea a) = ea <$> f a) :
    ∀ (n : ℕ) (z : α), iterM f' n (ea z) = ea <$> iterM f n z
  | 0, _ => by simp [iterM]
  | n + 1, z => by
      simp only [iterM, hf z, bind_map_left, map_bind]
      congr 1
      funext a
      exact iterM_embed ea f' f hf n a

private theorem findML_embed {m : Type → Type} [Monad m] [LawfulMonad m]
    {α α' : Type} (ea : α → α') (p' : α' → m Bool) (p : α → m Bool) (hp : ∀ x, p' (ea x) = p x) :
    ∀ xs : List α, findML p' (xs.map ea) = Option.map ea <$> findML p xs
  | [] => by simp [findML]
  | x :: xs => by
    simp only [List.map_cons, findML, hp x, findML_embed ea p' p hp xs, map_bind]
    congr 1; funext b; cases b <;> simp

private theorem anyML_embed {m : Type → Type} [Monad m] [LawfulMonad m]
    {α α' : Type} (ea : α → α') (p' : α' → m Bool) (p : α → m Bool) (hp : ∀ x, p' (ea x) = p x) :
    ∀ xs : List α, anyML p' (xs.map ea) = anyML p xs
  | [] => by simp [anyML]
  | x :: xs => by simp only [List.map_cons, anyML, hp x, anyML_embed ea p' p hp xs]

private theorem mapML_embed {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β α' β' : Type} (ea : α → α') (eb : β → β') (f' : α' → m β') (f : α → m β)
    (hf : ∀ x, f' (ea x) = eb <$> f x) : ∀ xs : List α, mapML f' (xs.map ea) = List.map eb <$> mapML f xs
  | [] => by simp [mapML]
  | x :: xs => by
    simp only [List.map_cons, mapML, hf x, bind_map_left, map_bind]
    congr 1
    funext _
    rw [mapML_embed ea eb f' f hf xs, bind_map_left]
    congr 1
    funext _
    simp

private theorem consumeFirstML_embed {m : Type → Type} [Monad m] [LawfulMonad m]
    {α α' : Type} (ea : α → α') (p' : α' → m Bool) (p : α → m Bool) (mk' : α' → α') (mk : α → α)
    (hp : ∀ x, p' (ea x) = p x) (hmk : ∀ x, mk' (ea x) = ea (mk x)) :
    ∀ xs : List α, consumeFirstML p' mk' (xs.map ea) = Prod.map id (List.map ea) <$> consumeFirstML p mk xs
  | [] => by simp [consumeFirstML]
  | x :: xs => by
    simp only [List.map_cons, consumeFirstML, hp x, hmk x, map_bind]
    congr 1
    funext b
    cases b with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, consumeFirstML_embed ea p' p mk' mk hp hmk xs, bind_map_left,
          map_bind]
      congr 1
      funext _
      simp

private theorem foldML_embed {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β α' β' : Type} (ea : α → α') (eb : β → β') (f' : α' → β' → m β') (f : α → β → m β)
    (hf : ∀ x acc, f' (ea x) (eb acc) = eb <$> f x acc) :
    ∀ (xs : List α) (z : β), foldML f' (eb z) (xs.map ea) = eb <$> foldML f z xs
  | [], _ => by simp [foldML]
  | x :: xs, z => by
    simp only [List.map_cons, foldML, hf x z, bind_map_left, map_bind]
    congr 1
    funext b'
    exact foldML_embed ea eb f' f hf xs b'

theorem mapComp_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t)
    (hOk : c.queries tl.unsupportedW (fun _ => 0) = 0) (ρ : Env Γ) :
    (mapComp tl c).eval (embedEnv ρ) = embedVal t <$> c.eval ρ := by
  revert hOk ρ
  induction c with
  | ret _ =>
      intro _ ρ
      simp [mapComp, Comp.eval, mapExpr_eval]
  | bind _ _ ihc ihk =>
    intro hOk ρ
    simp only [Comp.queries, Nat.add_eq_zero_iff] at hOk
    simp only [mapComp, Comp.eval, ihc hOk.1 ρ, bind_map_left, map_bind]
    congr 1
    funext x
    exact ihk hOk.2 (.cons x ρ)
  | ite _ _ _ ihc ihd =>
    intro hOk ρ
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hOk
    simp only [mapComp, Comp.eval, mapExpr_eval, embedVal]; split <;> [exact ihc hOk.1 ρ; exact ihd hOk.2 ρ]
  | caseOpt e _ _ ihn ihs =>
    intro hOk ρ
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hOk
    simp only [mapComp, Comp.eval, mapExpr_eval]
    cases e.eval ρ with | none => exact ihn hOk.1 ρ | some x => exact ihs hOk.2 (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    intro hOk ρ
    simp only [Comp.queries, Nat.max_eq_zero_iff] at hOk
    simp only [mapComp, Comp.eval, mapExpr_eval]
    cases e.eval ρ with | inl x => exact ihl hOk.1 (.cons x ρ) | inr y => exact ihr hOk.2 (.cons y ρ)
  | sample s e =>
      intro _ ρ
      exact mapSampH_eval tl.hfwd tl.hsmp s (embedEnv ρ) (e.eval ρ)
  | query g e =>
      intro hOk ρ
      simpa [mapComp, Comp.eval] using tl.eval_eq g hOk e ρ
  | iter n e _ ihb =>
    intro hOk ρ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [mapComp, Comp.eval, iterM, mapExpr_eval]
    · simp only [Comp.queries, Nat.mul_eq_zero] at hOk
      simp only [mapComp, Comp.eval, mapExpr_eval]
      exact iterM_embed (embedVal _) _ _ (fun a =>
          ihb (hOk.resolve_left (Nat.ne_of_gt hn)) (.cons a ρ)) n (e.eval ρ)
  | findM K l _ ihp =>
    intro hOk ρ
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [mapComp, Comp.eval, findML, embedVal]
    · simp only [Comp.queries, Nat.mul_eq_zero] at hOk
      simp only [mapComp, Comp.eval, mapExpr_eval, embedVal, ← List.map_take]
      rw [findML_embed (embedVal _) _ _ (fun x =>
          by simpa [embedVal] using ihp (hOk.resolve_left (Nat.ne_of_gt hK)) (.cons x ρ)) ((l.eval ρ).take K)]
      congr 1; funext o; cases o <;> rfl
  | anyM K l _ ihp =>
    intro hOk ρ
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [mapComp, Comp.eval, anyML, embedVal]
    · simp only [Comp.queries, Nat.mul_eq_zero] at hOk
      simp only [mapComp, Comp.eval, mapExpr_eval, embedVal, ← List.map_take]
      simpa [embedVal] using anyML_embed (embedVal _) _ _
        (fun x => by simpa [embedVal] using ihp (hOk.resolve_left (Nat.ne_of_gt hK)) (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l _ ihf =>
    intro hOk ρ
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [mapComp, Comp.eval, mapML, embedVal]
    · simp only [Comp.queries, Nat.mul_eq_zero] at hOk
      simp only [mapComp, Comp.eval, mapExpr_eval, embedVal, ← List.map_take]
      exact mapML_embed (embedVal _) (embedVal _) _ _
        (fun x => ihf (hOk.resolve_left (Nat.ne_of_gt hK)) (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l _ mk ihp =>
    intro hOk ρ
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [mapComp, Comp.eval, consumeFirstML, embedVal]
    · simp only [Comp.queries, Nat.mul_eq_zero] at hOk
      simp only [mapComp, Comp.eval, mapExpr_eval, embedVal, ← List.map_take]
      exact consumeFirstML_embed (embedVal _) _ _ _ _
        (fun x => by simpa [embedVal] using ihp (hOk.resolve_left (Nat.ne_of_gt hK)) (.cons x ρ))
        (fun x => mapExpr_eval mk (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z _ ihf =>
    intro hOk ρ
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [mapComp, Comp.eval, foldML, mapExpr_eval]
    · simp only [Comp.queries, Nat.mul_eq_zero] at hOk
      simp only [mapComp, Comp.eval, mapExpr_eval, embedVal, ← List.map_take]
      exact foldML_embed (embedVal _) (embedVal _) _ _
        (fun x acc => ihf (hOk.resolve_left (Nat.ne_of_gt hK)) (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval
            ρ)

theorem mapComp_queries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) :
    (mapComp tl c).queries w' (fun _ => 0) ≤ c.queries w ws := by
  induction c with
  | ret _ => simp [mapComp, Comp.queries]
  | bind _ _ _ _ | ite _ _ _ _ _ | caseOpt _ _ _ _ _ | caseSum _ _ _ _ _ =>
      simp only [mapComp, Comp.queries] at *
      omega
  | sample _ _ => simp [mapComp, mapSampCast]
  | query g e => exact hw g (mapExpr e)
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
    simp only [mapComp, Comp.queries]
    exact Nat.mul_le_mul_left n ih

@[expose] def sampR64W {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) : I.smp.Samp → ℕ :=
  fun s => r64W (castLegacySamp hsmp s)

theorem sampR64W_le_one {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) (s : I.smp.Samp) : sampR64W hsmp s ≤ 1 := by
  revert hsmp s
  rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩
  rintro (rfl : smp = SignalPqxdh.LegacyCosted.pqSamplers) s
  change r64W s ≤ 1; cases s <;> simp [r64W]

theorem sampR64W_le_sCost {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) (s : I.smp.Samp) :
    65 * sampR64W hsmp s ≤ I.smp.sCost s := by
  revert hsmp s
  rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩
  rintro (rfl : smp = SignalPqxdh.LegacyCosted.pqSamplers) s
  change 65 * r64W s ≤ SignalPqxdh.LegacyCosted.pqSamplers.sCost s
  cases s <;> simp only [r64W, SignalPqxdh.LegacyCosted.pqSamplers, SignalPqxdh.LegacyCosted.PSamp.cost,
    SignalPqxdh.LegacyCosted.PSamp.ty, SignalPqxdh.LegacyCosted.Ty.wd, SignalPqxdh.LegacyCosted.B,
    SignalPqxdh.LegacyCosted.drKeyT, SignalPqxdh.LegacyCosted.msgKeysT, PNat.val_ofNat] <;> omega

theorem mapSampH_cost_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} (A : AtomicIface T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    2 * (mapSampH A hsmp (Γ := Γ) s).cost ≤ 3 * (1 + I.smp.sCost s) + 78 * sampR64W hsmp s := by
  cases I
  dsimp only at hsmp
  subst hsmp
  exact mapSamp_cost_le A s

theorem comp_r64_cost_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) :
    66 * c.queries (fun _ => 0) (sampR64W hsmp) ≤ c.cost := by
  induction c with
  | ret _ | query _ _ => simp [Comp.queries, Comp.cost]
  | bind _ _ _ _ | ite _ _ _ _ _ | caseOpt _ _ _ _ _ | caseSum _ _ _ _ _ =>
      simp only [Comp.queries, Comp.cost] at *
      omega
  | sample s e =>
    have := sampR64W_le_one hsmp s
    have := one_le_expr_cost e
    have := sampR64W_le_sCost hsmp s
    simp only [Comp.queries, Comp.cost]
    omega
  | iter n _ p ih | findM n _ p ih | anyM n _ p ih | mapM n _ p ih | foldM n _ _ p ih =>
    simp only [Comp.queries, Comp.cost] at ih ⊢
    have := Nat.mul_le_mul_left n (show 66 * p.queries (fun _ => 0) (sampR64W hsmp) ≤ p.cost +
        1 by omega); nlinarith
  | consumeFirstM K _ p mk ih =>
    simp only [Comp.queries, Comp.cost] at ih ⊢
    have := Nat.mul_le_mul_left K (show 66 * p.queries (fun _ => 0) (sampR64W hsmp) ≤ p.cost + mk.cost +
        1 by omega); nlinarith

theorem mapComp_cost_two_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) :
    2 * (mapComp tl c).cost ≤ 3 * c.cost + 78 * c.queries (fun _ => 0) (sampR64W tl.hsmp) := by
  induction c with
  | ret e =>
      have := expr_cost_two_mul_le e
      simp only [mapComp, Comp.cost, Comp.queries]
      omega
  | bind _ _ _ _ =>
      simp only [mapComp, Comp.cost, Comp.queries] at *
      omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ =>
    have := expr_cost_two_mul_le b
    simp only [mapComp, Comp.cost, Comp.queries] at *
    omega
  | @sample Γ' s e =>
    have := one_le_expr_cost e
    have := mapSampH_cost_le A tl.hsmp (Γ := embedCtx Γ') s
    simp only [mapComp, mapSampCast, Comp.cost, Comp.queries]
    omega
  | query g e =>
    have := expr_cost_two_mul_le e
    have := tl.cost_le g (mapExpr e)
    simp only [mapComp, Comp.cost, Comp.queries]
    omega
  | iter n e p ih | findM n e p ih | anyM n e p ih | mapM n e p ih =>
    have := expr_cost_two_mul_le e
    simp only [mapComp, Comp.cost, Comp.queries] at ih ⊢
    have := Nat.mul_le_mul_left n (show 2 * ((mapComp tl p).cost + 1) ≤ 3 * (p.cost + 1) + 78 *
        p.queries (fun _ => 0) (sampR64W tl.hsmp) by omega)
    nlinarith
  | consumeFirstM K l p mk ih =>
    have := expr_cost_two_mul_le l
    have := expr_cost_two_mul_le mk
    simp only [mapComp, Comp.cost, Comp.queries] at ih ⊢
    have := Nat.mul_le_mul_left K (show 2 * ((mapComp tl p).cost + (mapExpr mk).cost + 1) ≤
      3 * (p.cost + mk.cost + 1) + 78 * p.queries (fun _ => 0) (sampR64W tl.hsmp) by omega)
    nlinarith
  | foldM K l z f ih =>
    have := expr_cost_two_mul_le l
    have := expr_cost_two_mul_le z
    simp only [mapComp, Comp.cost, Comp.queries] at ih ⊢
    have := Nat.mul_le_mul_left K (show 2 * ((mapComp tl f).cost + 1) ≤ 3 * (f.cost + 1) + 78 *
        f.queries (fun _ => 0) (sampR64W tl.hsmp) by omega)
    nlinarith

theorem mapComp_cost_eleven_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) : 11 * (mapComp tl c).cost ≤ 23 * c.cost := by
  have := mapComp_cost_two_mul_le tl c
  have := comp_r64_cost_le tl.hsmp c
  omega

/-! ## Game codec adapters and reduction lifters -/

@[expose] def finSidToNatExpr (S : SignalPqxdh.Setup) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (sidT (ℓ := 0) (Pt := Empty) S)) :
    Expr pqAtomicOps Γ (embedTy SignalPqxdh.LegacyCosted.sidT) :=
  .caseSum e
    (.inl (.pair (aop (.finVal S.N_id) (.fst .v0))
      (aop (.finVal S.N_send_opk) (.snd .v0))))
    (.caseSum .v0
      (.inr (.inl (.pair (aop (.finVal S.N_id) (.fst .v0))
        (aop (.finVal S.N_send_no_opk) (.snd .v0)))))
      (.caseSum .v0
        (.inr (.inr (.inl (.pair (aop (.finVal S.N_id) (.fst .v0))
          (.pair (aop (.finVal S.N_recv) (.fst (.snd .v0)))
                 (aop (.finVal S.N_opk) (.snd (.snd .v0))))))))
        (.inr (.inr (.inr (.pair (aop (.finVal S.N_id) (.fst .v0))
          (.pair (aop (.finVal S.N_recv) (.fst (.snd .v0)))
                 (aop (.finVal S.N_no_opk) (.snd (.snd .v0))))))))))

@[expose] def finKeyIndQToNatExpr (S : SignalPqxdh.Setup) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) :
    Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.keyIndCodec S).Q) :=
  .caseSum e
    (.inl (aop (.finVal S.N_id) .v0))
    (.caseSum .v0
      (.inr (.inl (aop (.finVal S.N_id) .v0)))
      (.caseSum .v0
        (.inr (.inr (.inl (.pair (aop (.finVal S.N_id) (.fst .v0))
          (aop (.finVal S.N_recv) (.snd .v0))))))
        (.caseSum .v0
          (.inr (.inr (.inr (.inl (.pair (aop (.finVal S.N_id) (.fst .v0))
            (.pair (aop (.finVal S.N_recv) (.fst (.snd .v0)))
              (aop (.finVal S.N_opk) (.snd (.snd .v0)))))))))
          (.caseSum .v0
            (.inr (.inr (.inr (.inr (.inl (.pair (aop (.finVal S.N_id) (.fst .v0))
              (.pair (aop (.finVal S.N_send_opk) (.fst (.snd .v0)))
                (.snd (.snd .v0)))))))))
            (.caseSum .v0
              (.inr (.inr (.inr (.inr (.inr (.inl (.pair (aop (.finVal S.N_id) (.fst .v0))
                (.pair (aop (.finVal S.N_send_no_opk) (.fst (.snd .v0)))
                  (.snd (.snd .v0))))))))))
              (.caseSum .v0
                (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.pair (aop (.finVal S.N_id) (.fst .v0))
                  (.pair (aop (.finVal S.N_recv) (.fst (.snd .v0)))
                    (.pair (aop (.finVal S.N_opk) (.fst (.snd (.snd .v0))))
                      (.snd (.snd (.snd .v0)))))))))))))
                (.caseSum .v0
                  (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                    (.pair (aop (.finVal S.N_id) (.fst .v0))
                      (.pair (aop (.finVal S.N_recv) (.fst (.snd .v0)))
                        (.pair (aop (.finVal S.N_no_opk) (.fst (.snd (.snd .v0))))
                          (.snd (.snd (.snd .v0))))))))))))))
                  (.caseSum .v0
                    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
                      (finSidToNatExpr S .v0))))))))))
                    (.caseSum .v0
                      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl .v0))))))))))
                      (.caseSum .v0
                        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                          (.inl .unit)))))))))))
                        (.caseSum .v0
                          (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                            (.inl (finSidToNatExpr S .v0)))))))))))))
                          (.caseSum .v0
                            (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                              (.inr (.inl .v0)))))))))))))
                            (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
                              (.inr (.inr (.pair (aop (.finVal S.N_id) (.fst .v0))
                                (aop (.finVal S.N_recv) (.snd .v0))))))))))))))))))))))))))))

theorem finKeyIndQToNatExpr_v1_cost_le (S : SignalPqxdh.Setup) {σ' : Ty pqAtomicSig} :
    (finKeyIndQToNatExpr S (Γ := [σ', (pqKeyIndCodec S).Q]) .v1).cost ≤ 64 := by
  simp only [finKeyIndQToNatExpr, finSidToNatExpr, Expr.cost, Expr.v0, Expr.v1, pqAtomicOps, atomicPureOps,
      AtomicPureOp.cost]
  omega

theorem finKeyIndQToNatExpr_eval (S : SignalPqxdh.Setup) {σ' : Ty pqAtomicSig}
    (s : σ'.denote) (t : SignalPqxdh.KeyIndQuery S) :
    (finKeyIndQToNatExpr S (Γ := [σ', (pqKeyIndCodec S).Q]) .v1).eval
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
    embedVal (SignalPqxdh.LegacyCosted.keyIndCodec S).Q ((SignalPqxdh.LegacyCosted.keyIndCodec S).qenc t) := by
  cases t with
  | initiateOPK _ _ b | initiateNoOPK _ _ b => rcases b with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
  | acceptOPK _ _ _ h | acceptNoOPK _ _ _ h => rcases h with ⟨_, _, _, _ | _, _, _⟩ <;> rfl
  | testSession sid | revealSessionKey sid => cases sid <;> rfl
  | _ => rfl

theorem keyIndRdec_embedVal (S : SignalPqxdh.Setup) (t : SignalPqxdh.KeyIndQuery S)
    (v : (SignalPqxdh.LegacyCosted.keyIndCodec S).R.denote) :
    (pqKeyIndCodec S).rdec t (embedVal (SignalPqxdh.LegacyCosted.keyIndCodec S).R v) =
      (SignalPqxdh.LegacyCosted.keyIndCodec S).rdec t v := by
  change keyIndRdec (ℓ := 0) (Pt := Empty) (embedVal SignalPqxdh.LegacyCosted.keyIndRT v) =
      SignalPqxdh.LegacyCosted.keyIndRdec v
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | b | h | ⟨_, h⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _
  all_goals try rfl
  · rcases b with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
  · rcases h with ⟨_, _, _, _ | _, _, _⟩ <;> rfl
  · rcases h with ⟨_, _, _, _ | _, _, _⟩ <;> rfl
  · simp [embedVal, embedBase, keyIndRdec, SignalPqxdh.LegacyCosted.keyIndRdec]

theorem authQenc_eq {S : SignalPqxdh.Setup} (t : SignalPqxdh.AuthQuery S) :
    (SignalPqxdh.Costed.authCodec S).qenc t =
      embedVal (SignalPqxdh.LegacyCosted.authCodec S).Q ((SignalPqxdh.LegacyCosted.authCodec S).qenc t) := by
  cases t with
  | sendOPK _ _ b _ _ | sendNoOPK _ _ b _ _ => rcases b with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
  | recvOPK _ _ _ msg | recvNoOPK _ _ _ msg => rcases msg with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl
  | _ => rfl

theorem authRdec_embedVal (S : SignalPqxdh.Setup) (t : SignalPqxdh.AuthQuery S)
    (v : (SignalPqxdh.LegacyCosted.authCodec S).R.denote) :
    (SignalPqxdh.Costed.authCodec S).rdec t (embedVal (SignalPqxdh.LegacyCosted.authCodec S).R v) =
    (SignalPqxdh.LegacyCosted.authCodec S).rdec t v := by
  change SignalPqxdh.Costed.authRdec (embedVal SignalPqxdh.LegacyCosted.authRT v) =
      SignalPqxdh.LegacyCosted.authRdec v
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | b | m | ⟨_, _, _, m⟩ | ⟨⟩ | ⟨_, _, _, _⟩ | _ | ⟨_, _⟩ | ⟨_, _, _, _⟩
  all_goals try rfl
  · rcases b with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
  · rcases m with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl
  · rcases m with ⟨⟨_, _, _, _ | _, _, _⟩, _, _, _⟩ <;> rfl
  · simp [embedVal, embedBase, SignalPqxdh.Costed.authRdec, SignalPqxdh.LegacyCosted.authRdec]

/-! ### One-stage reduction lifters -/

theorem comp_queries_zero_of_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {w : I.Tag → ℕ} (hZero : ∀ g, w g = 0)
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) : c.queries w (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, hZero, *]

@[expose] def liftKeyIndHandle {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.keyIndCodec S).Q] outH) :
    Comp pqAtomicOps A.toIface [embedTy σ, (pqKeyIndCodec S).Q] (embedTy outH) :=
  .bind (.ret (finKeyIndQToNatExpr S .v1)) (compRename swapHandlerVar (mapComp tl h))

theorem liftKeyIndHandle_cost_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.keyIndCodec S).Q] outH) :
    (liftKeyIndHandle tl S h).cost ≤ (mapComp tl h).cost + 66 := by
  have := finKeyIndQToNatExpr_v1_cost_le S (σ' := embedTy σ)
  simp only [liftKeyIndHandle, Comp.cost, compRename_cost]
  omega

theorem liftKeyIndHandle_queries {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (w' : A.Tag → ℕ) {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.keyIndCodec S).Q] outH) :
    (liftKeyIndHandle tl S h).queries w' (fun _ => 0) = (mapComp tl h).queries w' (fun _ => 0) := by
  simp [liftKeyIndHandle, Comp.queries, compRename_queries]

theorem liftKeyIndHandle_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.keyIndCodec S).Q] outH)
    (hOk : h.queries tl.unsupportedW (fun _ => 0) = 0) (s : σ.denote) (t : SignalPqxdh.KeyIndQuery S) :
    (liftKeyIndHandle tl S h).eval (.cons (embedVal σ s) (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
    embedVal outH <$> h.eval (.cons s (.cons ((SignalPqxdh.LegacyCosted.keyIndCodec S).qenc t) .nil)) := by
  unfold liftKeyIndHandle
  simp only [Comp.eval, pure_bind]
  rw [finKeyIndQToNatExpr_eval S (embedVal σ s) t,
    compRename_eval (mapComp tl h) swapHandlerVar (embedEnv (.cons s
        (.cons ((SignalPqxdh.LegacyCosted.keyIndCodec S).qenc t) .nil)))]
  · exact mapComp_eval tl h hOk _
  · intro _ v
    cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v

private theorem env_cons2_eq {S₀ : Sig} {a b : Ty S₀} {x : a.denote} {y y' : b.denote} (hy : y = y') :
    (Env.cons x (.cons y .nil) : Env [a, b]) = .cons x (.cons y' .nil) := by
      cases hy
      rfl

@[expose] def liftAuthHandle {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.authCodec S).Q] outH) :
    Comp pqAtomicOps A.toIface [embedTy σ, (SignalPqxdh.Costed.authCodec S).Q] (embedTy outH) := mapComp tl h

@[simp] theorem liftAuthHandle_cost {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.authCodec S).Q] outH) :
    (liftAuthHandle tl S h).cost = (mapComp tl h).cost := rfl

@[simp] theorem liftAuthHandle_queries {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (w' : A.Tag → ℕ) {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.authCodec S).Q] outH) :
    (liftAuthHandle tl S h).queries w' (fun _ => 0) = (mapComp tl h).queries w' (fun _ => 0) := rfl

theorem liftAuthHandle_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (hZero : ∀ g, tl.unsupportedW g = 0)
    {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.authCodec S).Q] outH)
    (s : σ.denote) (t : SignalPqxdh.AuthQuery S) :
    (liftAuthHandle tl S h).eval (.cons (embedVal σ s) (.cons ((SignalPqxdh.Costed.authCodec S).qenc t) .nil)) =
    embedVal outH <$> h.eval (.cons s (.cons ((SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)) :=
  (congrArg (mapComp tl h).eval (env_cons2_eq (authQenc_eq t))).trans
    (mapComp_eval tl h (comp_queries_zero_of_zero hZero h) (.cons s
        (.cons ((SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)))

@[expose, reducible] def liftKeyInd1Stage {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool out) :
    CostedReduction pqAtomicOps A.toIface (SignalPqxdh.keyIndSpec S) (pqKeyIndCodec S)
      (embedTy rIn) .unit .bool (embedTy out) where
  σ := embedTy R.σ; init := mapComp tl R.init; handle := liftKeyIndHandle tl S R.handle; finish :=
      mapComp tl R.finish

@[expose, reducible] def liftAuth1Stage {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool out) :
    CostedReduction pqAtomicOps A.toIface (SignalPqxdh.authSpec S)
      (SignalPqxdh.Costed.authCodec S) (embedTy rIn) .unit .bool (embedTy out) where
  σ := embedTy R.σ; init := mapComp tl R.init; handle := liftAuthHandle tl S R.handle; finish :=
      mapComp tl R.finish

private theorem simulateQ_stateT_embed {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {σ σ' : Type} (es : σ → σ')
    (impl' : QueryImpl (unifSpec + G) (StateT σ' (OracleComp T)))
    (impl : QueryImpl (unifSpec + G) (StateT σ (OracleComp T)))
    (hStep : ∀ q s, (impl' q).run (es s) = Prod.map id es <$> (impl q).run s)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ s, (simulateQ impl' oa).run (es s) = Prod.map id es <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro _
      simp [simulateQ_pure]
  | query_bind q _ ih =>
    intro s
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, hStep q s, bind_map_left, map_bind]
    congr 1
    funext p
    exact ih p.1 p.2

private theorem lift1Stage_eval_gen {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    {C : GameCodec SignalPqxdh.LegacyCosted.pqSig G} {C' : GameCodec pqAtomicSig G}
    (embR : C.R.denote → C'.R.denote) (hRdec : ∀ t v, C'.rdec t (embR v) = C.rdec t v)
    {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I G C rIn .unit .bool out)
    (hnd' : Comp pqAtomicOps A.toIface [embedTy R.σ, C'.Q] (.prod C'.R (embedTy R.σ)))
    (hH : ∀ s t, hnd'.eval (.cons (embedVal R.σ s) (.cons (C'.qenc t) .nil)) =
      (fun p => (embR p.1, embedVal R.σ p.2)) <$> R.handle.eval (.cons s (.cons (C.qenc t) .nil)))
    (hInit : R.init.queries tl.unsupportedW (fun _ => 0) = 0)
    (hFin : R.finish.queries tl.unsupportedW (fun _ => 0) = 0)
    (adv : Unit → OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    ({ σ := embedTy R.σ, init := mapComp tl R.init, handle := hnd', finish := mapComp tl R.finish :
      CostedReduction pqAtomicOps A.toIface G C' (embedTy rIn) .unit .bool (embedTy out) }).eval adv (embedVal rIn
          x) =
      embedVal out <$> R.eval adv x := by
  let R' : CostedReduction pqAtomicOps A.toIface G C' (embedTy rIn) .unit .bool (embedTy out) :=
    { σ := embedTy R.σ, init := mapComp tl R.init, handle := hnd', finish := mapComp tl R.finish }
  have hStep : ∀ q s, (R'.impl q).run (embedVal R.σ s) = Prod.map id (embedVal R.σ) <$> (R.impl q).run s := by
    intro q s
    cases q with
    | inl n => simp [R', CostedReduction.impl, _root_.ReductionDsl.handlerImpl, AtomicIface.toIface, tl.hfwd,
        StateT.run_lift, map_bind, map_pure]
    | inr t =>
      change (hnd'.eval (.cons (embedVal R.σ s) (.cons (C'.qenc t) .nil)) >>= fun p => pure (C'.rdec t p.1, p.2)) =
        Prod.map id (embedVal R.σ) <$> (R.handle.eval (.cons s (.cons (C.qenc t) .nil)) >>= fun p =>
            pure (C.rdec t p.1, p.2))
      rw [hH s t, bind_map_left, map_bind]
      congr 1
      funext ⟨v, s'⟩
      simp [Prod.map, hRdec t v]
  unfold CostedReduction.eval
  dsimp only [R'] at hStep ⊢
  rw [mapComp_eval tl R.init hInit (.cons x .nil), bind_map_left, map_bind]
  congr 1
  funext ⟨a, s⟩
  dsimp only [embedVal]
  rw [simulateQ_stateT_embed (embedVal R.σ) R'.impl R.impl hStep (adv a) s, bind_map_left, map_bind]
  congr 1
  funext ⟨b, s'⟩
  exact mapComp_eval tl R.finish hFin (.cons s' (.cons b .nil))

theorem liftKeyInd1Stage_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool out)
    (hInit : R.init.queries tl.unsupportedW (fun _ => 0) = 0)
    (hHandle : R.handle.queries tl.unsupportedW (fun _ => 0) = 0)
    (hFin : R.finish.queries tl.unsupportedW (fun _ => 0) = 0)
    (adv : Unit → OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool) (x : rIn.denote) :
    (liftKeyInd1Stage tl S R).eval adv (embedVal rIn x) = embedVal out <$> R.eval adv x :=
  lift1Stage_eval_gen tl (C' := pqKeyIndCodec S) (embedVal (SignalPqxdh.LegacyCosted.keyIndCodec S).R)
    (keyIndRdec_embedVal S) R (liftKeyIndHandle tl S R.handle)
    (fun s t => liftKeyIndHandle_eval tl S R.handle hHandle s t) hInit hFin adv x

theorem liftAuth1Stage_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (hZero : ∀ g, tl.unsupportedW g = 0)
    {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool out)
    (adv : Unit → OracleComp (unifSpec + SignalPqxdh.authSpec S) Bool) (x : rIn.denote) :
    (liftAuth1Stage tl S R).eval adv (embedVal rIn x) = embedVal out <$> R.eval adv x :=
  lift1Stage_eval_gen tl (C' := SignalPqxdh.Costed.authCodec S) (embedVal (SignalPqxdh.LegacyCosted.authCodec S).R)
    (authRdec_embedVal S) R (liftAuthHandle tl S R.handle)
    (fun s t => liftAuthHandle_eval tl S hZero R.handle s t)
    (comp_queries_zero_of_zero hZero R.init) (comp_queries_zero_of_zero hZero R.finish) adv x

/-! ### Two-stage reduction lifters -/

@[expose, reducible] def liftKeyInd2Stage {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool ch rIn2 out) :
    TwoStageCostedReduction pqAtomicOps A.toIface (SignalPqxdh.keyIndSpec S) (pqKeyIndCodec S)
      (embedTy rIn) .unit .bool (embedTy ch) (embedTy rIn2) (embedTy out) where
  σ := embedTy R.σ; π := embedTy R.π; init := mapComp tl R.init; handlePre := liftKeyIndHandle tl S R.handlePre
  chDone := mapComp tl R.chDone; resume := mapComp tl R.resume; handlePost := liftKeyIndHandle tl S R.handlePost
  finish := mapComp tl R.finish

@[expose, reducible] def liftAuth2Stage {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool ch rIn2 out) :
    TwoStageCostedReduction pqAtomicOps A.toIface (SignalPqxdh.authSpec S)
      (SignalPqxdh.Costed.authCodec S) (embedTy rIn) .unit .bool (embedTy ch) (embedTy rIn2) (embedTy out) where
  σ := embedTy R.σ; π := embedTy R.π; init := mapComp tl R.init; handlePre := liftAuthHandle tl S R.handlePre
  chDone := mapComp tl R.chDone; resume := mapComp tl R.resume; handlePost := liftAuthHandle tl S R.handlePost
  finish := mapComp tl R.finish

@[expose] def embedMid {κ : Type} {G : OracleSpec κ} {α : Type}
    {π σ ch : Ty SignalPqxdh.LegacyCosted.pqSig} :
    Mid G α π.denote σ.denote ch.denote → Mid G α (embedTy π).denote (embedTy σ).denote (embedTy ch).denote
  | .done a s => .done a (embedVal σ s)
  | .paused t c p s k => .paused t (embedVal ch c) (embedVal π p) (embedVal σ s) k

@[expose] def projMid {κ : Type} {G : OracleSpec κ} {α : Type}
    {π σ ch : Ty SignalPqxdh.LegacyCosted.pqSig} :
    Mid G α (embedTy π).denote (embedTy σ).denote (embedTy ch).denote → Mid G α π.denote σ.denote ch.denote
  | .done a s => .done a (projVal σ s)
  | .paused t c p s k => .paused t (projVal ch c) (projVal π p) (projVal σ s) k

@[simp] theorem embedMid_projMid {κ : Type} {G : OracleSpec κ} {α : Type}
    {π σ ch : Ty SignalPqxdh.LegacyCosted.pqSig}
    (m : Mid G α (embedTy π).denote (embedTy σ).denote (embedTy ch).denote) :
    embedMid (projMid m) = m := by cases m <;> simp [embedMid, projMid]

private theorem bind_eval_eq {ι : Type} {T : OracleSpec ι} {α α' β γ : Type}
    (f : α → α') (g : β → γ) (m1 : OracleComp T α') (m2 : OracleComp T α)
    (h1 : m1 = f <$> m2) (k1 : α' → OracleComp T γ) (k2 : α → OracleComp T β)
    (hk : ∀ x, k1 (f x) = g <$> k2 x) : (m1 >>= k1) = g <$> (m2 >>= k2) := by
  subst h1
  rw [bind_map_left, map_bind]
  congr 1
  funext x
  exact hk x

private theorem run1_embed_gen {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    {C : GameCodec SignalPqxdh.LegacyCosted.pqSig G} {C' : GameCodec pqAtomicSig G}
    (embR : C.R.denote → C'.R.denote) (hRdec : ∀ t v, C'.rdec t (embR v) = C.rdec t v)
    {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I G C rIn .unit .bool ch rIn2 out)
    (hPre' : Comp pqAtomicOps A.toIface [embedTy R.σ, C'.Q]
      (.sum (.prod C'.R (embedTy R.σ)) (.prod (embedTy ch) (.prod (embedTy R.π) (embedTy R.σ)))))
    (hRes' : Comp pqAtomicOps A.toIface [embedTy R.σ, embedTy R.π, embedTy rIn2] (.prod C'.R (embedTy R.σ)))
    (hPost' : Comp pqAtomicOps A.toIface [embedTy R.σ, C'.Q] (.prod C'.R (embedTy R.σ)))
    (hPre : ∀ s t, hPre'.eval (.cons (embedVal R.σ s) (.cons (C'.qenc t) .nil)) =
      Sum.map (fun p => (embR p.1, embedVal R.σ p.2)) (embedVal (ch.prod (R.π.prod R.σ))) <$>
        R.handlePre.eval (.cons s (.cons (C.qenc t) .nil)))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    let R' : TwoStageCostedReduction pqAtomicOps A.toIface G C' (embedTy rIn) .unit .bool (embedTy ch) (embedTy
        rIn2) (embedTy out) :=
      { σ := embedTy R.σ, π := embedTy R.π, init := mapComp tl R.init, handlePre := hPre',
        chDone := mapComp tl R.chDone, resume := hRes', handlePost := hPost', finish := mapComp tl R.finish }
    ∀ (f : ℕ) (s : R.σ.denote), R'.run1 dflt oa f (embedVal R.σ s) = embedMid <$> R.run1 dflt oa f s := by
  intro R'
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro _ _
      simp [TwoStageCostedReduction.run1, construct_pure, embedMid]
  | query_bind q _ ih =>
    intro f s
    cases q with
    | inl n =>
      unfold TwoStageCostedReduction.run1
      rw [construct_query_bind, construct_query_bind]
      change (A.fwdU n >>= fun u => R'.run1 dflt _ f (embedVal R.σ s)) = embedMid <$> (I.fwdU n >>= fun u =>
          R.run1 dflt _ f s)
      rw [tl.hfwd, map_bind]
      congr 1
      funext u
      exact ih u f s
    | inr t =>
      cases f with
      | zero => simp [TwoStageCostedReduction.run1, construct_query_bind, embedMid]
      | succ f =>
        unfold TwoStageCostedReduction.run1
        rw [construct_query_bind, construct_query_bind]
        dsimp only [R']
        refine bind_eval_eq (Sum.map (fun p => (embR p.1, embedVal R.σ p.2)) (embedVal (ch.prod (R.π.prod R.σ))))
            embedMid _ _ (hPre s t) _ _ fun x => ?_
        rcases x with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · dsimp only [Sum.map, Sum.elim, Function.comp_apply]
          rw [hRdec t v]
          exact ih _ f s'
        · simp [Sum.map, embedVal, embedMid]

private theorem runFuel_embed_gen {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    {C : GameCodec SignalPqxdh.LegacyCosted.pqSig G} {C' : GameCodec pqAtomicSig G}
    (embR : C.R.denote → C'.R.denote) (hRdec : ∀ t v, C'.rdec t (embR v) = C.rdec t v)
    {σ : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, C.Q] (.prod C.R σ))
    (h' : Comp pqAtomicOps A.toIface [embedTy σ, C'.Q] (.prod C'.R (embedTy σ)))
    (hEval : ∀ s t, h'.eval (.cons (embedVal σ s) (.cons (C'.qenc t) .nil)) =
      (fun p => (embR p.1, embedVal σ p.2)) <$> h.eval (.cons s (.cons (C.qenc t) .nil)))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ (f : ℕ) (s : σ.denote),
      runFuel (C := C') h' dflt oa f (embedVal σ s) = Prod.map id (embedVal σ) <$> runFuel (C := C) h dflt oa f s :=
          by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro _ _
      simp [runFuel, construct_pure]
  | query_bind q _ ih =>
    intro f s
    cases q with
    | inl n =>
      unfold runFuel
      rw [construct_query_bind, construct_query_bind]
      change (A.fwdU n >>= fun u => runFuel (C := C') h' dflt _ f (embedVal σ s)) =
        Prod.map id (embedVal σ) <$> (I.fwdU n >>= fun u => runFuel (C := C) h dflt _ f s)
      rw [tl.hfwd, map_bind]
      congr 1
      funext u
      exact ih u f s
    | inr t =>
      cases f with
      | zero => simp [runFuel, construct_query_bind]
      | succ f =>
        unfold runFuel
        rw [construct_query_bind, construct_query_bind]
        refine bind_eval_eq (fun p =>
            (embR p.1, embedVal σ p.2)) (Prod.map id (embedVal σ)) _ _ (hEval s t) _ _ fun ⟨v, s'⟩ => ?_
        dsimp only
        rw [hRdec t v]
        exact ih _ f s'

theorem run1_keyInd_embed {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool ch rIn2 out)
    (hPre : R.handlePre.queries tl.unsupportedW (fun _ => 0) = 0)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) α) :
    ∀ (f : ℕ) (s : R.σ.denote), (liftKeyInd2Stage tl S R).run1 dflt oa f (embedVal R.σ s) =
        embedMid <$> R.run1 dflt oa f s :=
  run1_embed_gen tl (C' := pqKeyIndCodec S) (embedVal (SignalPqxdh.LegacyCosted.keyIndCodec S).R)
    (keyIndRdec_embedVal S) R (liftKeyIndHandle tl S R.handlePre) (mapComp tl R.resume) (liftKeyIndHandle tl S
        R.handlePost)
    (fun s t => (liftKeyIndHandle_eval tl S R.handlePre hPre s t).trans
      (congrArg (· <$> _) (funext fun x => by rcases x with ⟨_, _⟩ | _ <;> rfl))) dflt oa

theorem runFuel_keyInd_embed {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {σ : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.keyIndCodec S).Q]
      (.prod (SignalPqxdh.LegacyCosted.keyIndCodec S).R σ))
    (hOk : h.queries tl.unsupportedW (fun _ => 0) = 0)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) α) :
    ∀ (f : ℕ) (s : σ.denote),
      runFuel (C := pqKeyIndCodec S) (liftKeyIndHandle tl S h) dflt oa f (embedVal σ s) =
        Prod.map id (embedVal σ) <$> runFuel (C := SignalPqxdh.LegacyCosted.keyIndCodec S) h dflt oa f s :=
  runFuel_embed_gen tl (C' := pqKeyIndCodec S) (embedVal (SignalPqxdh.LegacyCosted.keyIndCodec S).R)
    (keyIndRdec_embedVal S) h (liftKeyIndHandle tl S h)
    (fun s t => liftKeyIndHandle_eval tl S h hOk s t) dflt oa

theorem run1_auth_embed {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (hZero : ∀ g, tl.unsupportedW g = 0)
    {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool ch rIn2 out)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + SignalPqxdh.authSpec S) α) :
    ∀ (f : ℕ) (s : R.σ.denote), (liftAuth2Stage tl S R).run1 dflt oa f (embedVal R.σ s) =
        embedMid <$> R.run1 dflt oa f s :=
  run1_embed_gen tl (C' := SignalPqxdh.Costed.authCodec S) (embedVal (SignalPqxdh.LegacyCosted.authCodec S).R)
    (authRdec_embedVal S) R (liftAuthHandle tl S R.handlePre) (mapComp tl R.resume) (liftAuthHandle tl S
        R.handlePost)
    (fun s t => (liftAuthHandle_eval tl S hZero R.handlePre s t).trans
      (congrArg (· <$> _) (funext fun x => by rcases x with ⟨_, _⟩ | _ <;> rfl))) dflt oa

theorem runFuel_auth_embed {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (hZero : ∀ g, tl.unsupportedW g = 0)
    {σ : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.authCodec S).Q]
      (.prod (SignalPqxdh.LegacyCosted.authCodec S).R σ))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + SignalPqxdh.authSpec S) α) :
    ∀ (f : ℕ) (s : σ.denote),
      runFuel (C := SignalPqxdh.Costed.authCodec S) (liftAuthHandle tl S h) dflt oa f (embedVal σ s) =
        Prod.map id (embedVal σ) <$> runFuel (C := SignalPqxdh.LegacyCosted.authCodec S) h dflt oa f s :=
  runFuel_embed_gen tl (C' := SignalPqxdh.Costed.authCodec S) (embedVal (SignalPqxdh.LegacyCosted.authCodec S).R)
    (authRdec_embedVal S) h (liftAuthHandle tl S h)
    (fun s t => liftAuthHandle_eval tl S hZero h s t) dflt oa

private theorem lift2Stage_eval1_gen {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    {C : GameCodec SignalPqxdh.LegacyCosted.pqSig G} {C' : GameCodec pqAtomicSig G}
    {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I G C rIn .unit .bool ch rIn2 out)
    (hPre' : Comp pqAtomicOps A.toIface [embedTy R.σ,
        C'.Q] (.sum (.prod C'.R (embedTy R.σ)) (.prod (embedTy ch) (.prod (embedTy R.π) (embedTy R.σ)))))
    (hRes' : Comp pqAtomicOps A.toIface [embedTy R.σ, embedTy R.π, embedTy rIn2] (.prod C'.R (embedTy R.σ)))
    (hPost' : Comp pqAtomicOps A.toIface [embedTy R.σ, C'.Q] (.prod C'.R (embedTy R.σ)))
    (hInit : R.init.queries tl.unsupportedW (fun _ => 0) = 0)
    (hDone : R.chDone.queries tl.unsupportedW (fun _ => 0) = 0)
    (adv : Unit → OracleComp (unifSpec + G) Bool) (x : rIn.denote) (fuel : ℕ) (dflt : Bool)
    (hRun1 : ∀ a s,
      ({ σ := embedTy R.σ, π := embedTy R.π, init := mapComp tl R.init, handlePre := hPre',
         chDone := mapComp tl R.chDone, resume := hRes', handlePost := hPost', finish := mapComp tl R.finish :
        TwoStageCostedReduction pqAtomicOps A.toIface G C' (embedTy rIn) .unit .bool (embedTy ch) (embedTy rIn2)
            (embedTy out) }).run1
        dflt (adv a) fuel (embedVal R.σ s) = embedMid <$> R.run1 dflt (adv a) fuel s) :
    ({ σ := embedTy R.σ, π := embedTy R.π, init := mapComp tl R.init, handlePre := hPre',
       chDone := mapComp tl R.chDone, resume := hRes', handlePost := hPost', finish := mapComp tl R.finish :
      TwoStageCostedReduction pqAtomicOps A.toIface G C' (embedTy rIn) .unit .bool (embedTy ch) (embedTy rIn2)
          (embedTy out) }).eval1
      adv (embedVal rIn x) fuel dflt =
      Prod.map (embedVal ch) embedMid <$> R.eval1 adv x fuel dflt := by
  unfold TwoStageCostedReduction.eval1
  rw [mapComp_eval tl R.init hInit (.cons x .nil), bind_map_left, map_bind]
  congr 1
  funext ⟨a, s⟩
  dsimp only [embedVal]
  rw [hRun1 a s, bind_map_left, map_bind]
  congr 1
  funext m
  cases m with
  | done b s' =>
    dsimp only [embedMid]
    have hch := mapComp_eval tl R.chDone hDone (.cons s' (.cons b .nil))
    dsimp only [embedEnv, embedVal] at hch
    rw [hch, bind_map_left, map_bind]
    congr 1
  | paused _ _ _ _ _ => simp [embedMid]

private theorem lift2Stage_eval2_gen {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    {C : GameCodec SignalPqxdh.LegacyCosted.pqSig G} {C' : GameCodec pqAtomicSig G}
    (embR : C.R.denote → C'.R.denote) (hRdec : ∀ t v, C'.rdec t (embR v) = C.rdec t v)
    {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I G C rIn .unit .bool ch rIn2 out)
    (hPre' : Comp pqAtomicOps A.toIface [embedTy R.σ,
        C'.Q] (.sum (.prod C'.R (embedTy R.σ)) (.prod (embedTy ch) (.prod (embedTy R.π) (embedTy R.σ)))))
    (hRes' : Comp pqAtomicOps A.toIface [embedTy R.σ, embedTy R.π, embedTy rIn2] (.prod C'.R (embedTy R.σ)))
    (hPost' : Comp pqAtomicOps A.toIface [embedTy R.σ, C'.Q] (.prod C'.R (embedTy R.σ)))
    (hResEval : ∀ s p y,
        hRes'.eval (.cons (embedVal R.σ s) (.cons (embedVal R.π p) (.cons (embedVal rIn2 y) .nil))) =
      (fun q => (embR q.1, embedVal R.σ q.2)) <$> R.resume.eval (.cons s (.cons p (.cons y .nil))))
    (hFin : R.finish.queries tl.unsupportedW (fun _ => 0) = 0)
    (m : Mid G Bool R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ) (dflt : Bool)
    (hFuel : ∀ oa f s, runFuel (C := C') hPost' dflt oa f (embedVal R.σ s) =
      Prod.map id (embedVal R.σ) <$> runFuel (C := C) R.handlePost dflt oa f s) :
    ({ σ := embedTy R.σ, π := embedTy R.π, init := mapComp tl R.init, handlePre := hPre',
       chDone := mapComp tl R.chDone, resume := hRes', handlePost := hPost', finish := mapComp tl R.finish :
      TwoStageCostedReduction pqAtomicOps A.toIface G C' (embedTy rIn) .unit .bool (embedTy ch) (embedTy rIn2)
          (embedTy out) }).eval2
      (embedMid m) (embedVal rIn2 y) fuel dflt =
      embedVal out <$> R.eval2 m y fuel dflt := by
  cases m with
  | done b s =>
      simp only [TwoStageCostedReduction.eval2, embedMid, pure_bind]
      exact mapComp_eval tl R.finish hFin (.cons s (.cons b (.cons y .nil)))
  | paused t _ p s k =>
    unfold TwoStageCostedReduction.eval2
    dsimp only [embedMid]
    rw [hResEval s p y, bind_map_left, map_bind]
    congr 1
    funext ⟨v, s'⟩
    dsimp only
    rw [hRdec t v, hFuel _ fuel s', bind_map_left, map_bind]
    congr 1
    funext ⟨b, s''⟩
    exact mapComp_eval tl R.finish hFin (.cons s'' (.cons b (.cons y .nil)))

theorem liftKeyInd2Stage_eval1 {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool ch rIn2 out)
    (hInit : R.init.queries tl.unsupportedW (fun _ => 0) = 0)
    (hPre : R.handlePre.queries tl.unsupportedW (fun _ => 0) = 0)
    (hDone : R.chDone.queries tl.unsupportedW (fun _ => 0) = 0)
    (adv : Unit → OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) Bool)
    (x : rIn.denote) (fuel : ℕ) (dflt : Bool) :
    (liftKeyInd2Stage tl S R).eval1 adv (embedVal rIn x) fuel dflt =
      Prod.map (embedVal ch) embedMid <$> R.eval1 adv x fuel dflt :=
  lift2Stage_eval1_gen tl (C' := pqKeyIndCodec S)
    R _ _ _ hInit hDone adv x fuel dflt fun a s => run1_keyInd_embed tl S R hPre dflt (adv a) fuel s

theorem liftKeyInd2Stage_eval2 {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool ch rIn2 out)
    (hRes : R.resume.queries tl.unsupportedW (fun _ => 0) = 0)
    (hPost : R.handlePost.queries tl.unsupportedW (fun _ => 0) = 0)
    (hFin : R.finish.queries tl.unsupportedW (fun _ => 0) = 0)
    (m : Mid (SignalPqxdh.keyIndSpec S) Bool R.π.denote R.σ.denote ch.denote)
    (y : rIn2.denote) (fuel : ℕ) (dflt : Bool) :
    (liftKeyInd2Stage tl S R).eval2 (embedMid m) (embedVal rIn2 y) fuel dflt =
      embedVal out <$> R.eval2 m y fuel dflt :=
  lift2Stage_eval2_gen tl (C' := pqKeyIndCodec S) (embedVal (SignalPqxdh.LegacyCosted.keyIndCodec S).R)
    (keyIndRdec_embedVal S) R _ (mapComp tl R.resume) _
    (fun s p y' => mapComp_eval tl R.resume hRes (.cons s (.cons p (.cons y' .nil))))
    hFin m y fuel dflt fun oa => runFuel_keyInd_embed tl S R.handlePost hPost dflt oa

theorem liftAuth2Stage_eval1 {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (hZero : ∀ g, tl.unsupportedW g = 0)
    {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool ch rIn2 out)
    (adv : Unit → OracleComp (unifSpec + SignalPqxdh.authSpec S) Bool)
    (x : rIn.denote) (fuel : ℕ) (dflt : Bool) :
    (liftAuth2Stage tl S R).eval1 adv (embedVal rIn x) fuel dflt =
      Prod.map (embedVal ch) embedMid <$> R.eval1 adv x fuel dflt :=
  lift2Stage_eval1_gen tl (C' := SignalPqxdh.Costed.authCodec S)
    R _ _ _ (comp_queries_zero_of_zero hZero R.init) (comp_queries_zero_of_zero hZero R.chDone)
    adv x fuel dflt fun a s => run1_auth_embed tl S hZero R dflt (adv a) fuel s

theorem liftAuth2Stage_eval2 {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (hZero : ∀ g, tl.unsupportedW g = 0)
    {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool ch rIn2 out)
    (m : Mid (SignalPqxdh.authSpec S) Bool R.π.denote R.σ.denote ch.denote)
    (y : rIn2.denote) (fuel : ℕ) (dflt : Bool) :
    (liftAuth2Stage tl S R).eval2 (embedMid m) (embedVal rIn2 y) fuel dflt =
      embedVal out <$> R.eval2 m y fuel dflt :=
  lift2Stage_eval2_gen tl (C' := SignalPqxdh.Costed.authCodec S) (embedVal (SignalPqxdh.LegacyCosted.authCodec
      S).R)
    (authRdec_embedVal S) R _ (mapComp tl R.resume) _
    (fun s p y' => mapComp_eval tl R.resume (comp_queries_zero_of_zero hZero R.resume) (.cons s
        (.cons p (.cons y' .nil))))
    (comp_queries_zero_of_zero hZero R.finish)
    m y fuel dflt fun oa => runFuel_auth_embed tl S hZero R.handlePost dflt oa

/-! ### Two-stage advantage and query transfer -/

theorem kemShCrExp_eq_of_state_map (P : SignalPqxdh.Primitives) (A A' : SignalPqxdh.KemShCrAdv)
    (f : A.State → A'.State) (h1 : ∀ pk sk, A'.choosePk pk sk = Prod.map id f <$> A.choosePk pk sk)
    (h2 : ∀ st ss ct, A'.findCollision (f st) ss ct = A.findCollision st ss ct) :
    SignalPqxdh.kemShCrExp P A' = SignalPqxdh.kemShCrExp P A := by
  unfold SignalPqxdh.kemShCrExp
  congr 1
  funext ⟨pk, sk⟩
  simp only [h1 pk sk, simulateQ_map, bind_map_left]
  congr 1
  funext ⟨pk', st⟩
  congr 1
  funext r
  dsimp only [Prod.map, id]
  cases P.kemEncaps pk' r with | none => rfl | some p => simp only [h2 st p.1 p.2]

theorem kemShCr_eq_of_state_map (P : SignalPqxdh.Primitives) (A A' : SignalPqxdh.KemShCrAdv)
    (f : A.State → A'.State) (h1 : ∀ pk sk, A'.choosePk pk sk = Prod.map id f <$> A.choosePk pk sk)
    (h2 : ∀ st ss ct, A'.findCollision (f st) ss ct = A.findCollision st ss ct) :
    SignalPqxdh.KemShCr P A' = SignalPqxdh.KemShCr P A := by
  unfold SignalPqxdh.KemShCr
  rw [kemShCrExp_eq_of_state_map P A A' f h1 h2]

theorem kemShCrAdv_bounded_of_state_retract {A A' : SignalPqxdh.KemShCrAdv}
    (hq : A'.q_prim = A.q_prim) (f : A.State → A'.State) (g : A'.State → A.State)
    (h1 : ∀ pk sk, A'.choosePk pk sk = Prod.map id f <$> A.choosePk pk sk)
    (h2 : ∀ st' ss ct, A'.findCollision st' ss ct = A.findCollision (g st') ss ct)
    (hB : A.Bounded) : A'.Bounded :=
  ⟨fun pk sk => by rw [h1 pk sk, hq, isQueryBoundP_map_iff]; exact hB.1 pk sk,
   fun st' ss ct => by rw [h2 st' ss ct, hq]; exact hB.2 (g st') ss ct⟩

theorem aeadIndCpaExp_eq_of_state_map (P : SignalPqxdh.Primitives) (A A' : SignalPqxdh.AeadIndCpaAdv)
    (f : A.State → A'.State) (h1 : A'.choose = (fun (ad, m0, m1, st) => (ad, m0, m1, f st)) <$> A.choose)
    (h2 : ∀ st c, A'.dist (f st) c = A.dist st c) :
    SignalPqxdh.aeadIndCpaExp P A' = SignalPqxdh.aeadIndCpaExp P A := by
  unfold SignalPqxdh.aeadIndCpaExp
  congr 1
  funext _
  congr 1
  funext _
  simp only [h1, simulateQ_map, bind_map_left]; congr 1; funext ⟨_, _, _, st⟩; split <;> [rfl; simp only [h2 st _]]

theorem aeadIndCpa_eq_of_state_map (P : SignalPqxdh.Primitives) (A A' : SignalPqxdh.AeadIndCpaAdv)
    (f : A.State → A'.State) (h1 : A'.choose = (fun (ad, m0, m1, st) => (ad, m0, m1, f st)) <$> A.choose)
    (h2 : ∀ st c, A'.dist (f st) c = A.dist st c) :
    SignalPqxdh.AeadIndCpa P A' = SignalPqxdh.AeadIndCpa P A := by
  unfold SignalPqxdh.AeadIndCpa
  rw [aeadIndCpaExp_eq_of_state_map P A A' f h1 h2]

theorem aeadIndCpaAdv_bounded_of_state_retract {A A' : SignalPqxdh.AeadIndCpaAdv}
    (hq : A'.q_prim = A.q_prim) (f : A.State → A'.State) (g : A'.State → A.State)
    (h1 : A'.choose = (fun (ad, m0, m1, st) => (ad, m0, m1, f st)) <$> A.choose)
    (h2 : ∀ st' c, A'.dist st' c = A.dist (g st') c) (hB : A.Bounded) : A'.Bounded :=
  ⟨by rw [h1, hq, isQueryBoundP_map_iff]; exact hB.1, fun st' c => by rw [h2 st' c, hq]; exact hB.2 (g st') c⟩

/-! ## Query-count preservation and `totalCost` bounds -/

private theorem mapKeyIndPrimTag_queries_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)} (w' : A.Tag → ℕ) (k : ℕ)
    (inj : ∀ (t : PTag), Expr pqAtomicOps Γ (t.dom (ℓ := 0) (Pt := Empty)) →
      Comp pqAtomicOps A.toIface Γ (t.cod (ℓ := 0) (Pt := Empty)))
    (hinj : ∀ t e', (inj t e').queries w' (fun _ => 0) ≤ k)
    (g : SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ (embedTy g.dom)) :
    (mapKeyIndPrimTag inj g e).queries w' (fun _ => 0) ≤ k := by
  cases g <;> first | exact hinj _ _ | simp [mapKeyIndPrimTag, Comp.queries]

private theorem mapAuthPrimQuery_queries_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)} (w' : A.Tag → ℕ) (k : ℕ)
    (inj : ∀ (t : SignalPqxdh.Costed.AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps A.toIface Γ t.cod)
    (hinj : ∀ t e', (inj t e').queries w' (fun _ => 0) ≤ k)
    (g : SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ (embedTy g.dom)) :
    (mapAuthPrimQuery inj g e).queries w' (fun _ => 0) ≤ k := by
  cases g <;> exact hinj _ _

theorem tlPrimKeyInd_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqPrimIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqPrimIface.dom g))) :
    (tlPrimKeyInd.mapQuery g e).queries SignalPqxdh.Security.primIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.primIfacePrimQueryWeight g := by
  dsimp only [tlPrimKeyInd, SignalPqxdh.LegacyCosted.primIfacePrimQueryWeight]
  refine mapKeyIndPrimTag_queries_le (A := aiPrim) SignalPqxdh.Security.primIfacePrimQueryWeight 1 _ (fun _ _ =>
      ?_) g e
  simp [Comp.queries, SignalPqxdh.Security.primIfacePrimQueryWeight]

theorem tlSigDdhKeyInd_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))) :
    (tlSigDdhKeyInd.mapQuery g e).queries SignalPqxdh.Security.chalIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g := by
  rcases g with t | (_ | ⟨⟩)
  · dsimp only [tlSigDdhKeyInd, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    refine mapKeyIndPrimTag_queries_le (A := aiSigDdh) SignalPqxdh.Security.chalIfacePrimQueryWeight 1 _ (fun _ _ =>
        ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.chalIfacePrimQueryWeight]
  · simp [tlSigDdhKeyInd, Comp.queries, SignalPqxdh.Security.chalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
  · simp [tlSigDdhKeyInd, Comp.queries, SignalPqxdh.Security.chalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]

theorem tlSigDdhKeyInd_sigW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))) :
    (tlSigDdhKeyInd.mapQuery g e).queries SignalPqxdh.Security.chalIfaceSigQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight g := by
  rcases g with t | (_ | ⟨⟩)
  · dsimp only [tlSigDdhKeyInd, SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]
    refine mapKeyIndPrimTag_queries_le (A := aiSigDdh) SignalPqxdh.Security.chalIfaceSigQueryWeight 0 _ (fun _ _ =>
        ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.chalIfaceSigQueryWeight]
  · simp [tlSigDdhKeyInd, Comp.queries, SignalPqxdh.Security.chalIfaceSigQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]
  · simp [tlSigDdhKeyInd, Comp.queries, SignalPqxdh.Security.chalIfaceSigQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]

theorem tlSigDdhKeyInd_ddhW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))) :
    (tlSigDdhKeyInd.mapQuery g e).queries SignalPqxdh.Security.chalIfaceDdhQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight g := by
  rcases g with t | (_ | ⟨⟩)
  · dsimp only [tlSigDdhKeyInd, SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight]
    refine mapKeyIndPrimTag_queries_le (A := aiSigDdh) SignalPqxdh.Security.chalIfaceDdhQueryWeight 0 _ (fun _ _ =>
        ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.chalIfaceDdhQueryWeight]
  · simp [tlSigDdhKeyInd, Comp.queries, SignalPqxdh.Security.chalIfaceDdhQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight]
  · simp [tlSigDdhKeyInd, Comp.queries, SignalPqxdh.Security.chalIfaceDdhQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight]

theorem tlEufCmaKeyInd_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqxdhEufCmaIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqxdhEufCmaIface.dom g))) :
    (tlEufCmaKeyInd.mapQuery g e).queries SignalPqxdh.Security.chalIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g := by
  rcases g with t | _
  · dsimp only [tlEufCmaKeyInd, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    refine mapKeyIndPrimTag_queries_le (A := aiEufCma) SignalPqxdh.Security.chalIfacePrimQueryWeight 1 _ (fun _ _ =>
        ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.chalIfacePrimQueryWeight]
  · simp [tlEufCmaKeyInd, Comp.queries, SignalPqxdh.Security.chalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]

theorem tlGapDhKeyInd_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqGapDhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqGapDhIface.dom g))) :
    (tlGapDhKeyInd.mapQuery g e).queries SignalPqxdh.Security.chalIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g := by
  rcases g with t | _
  · dsimp only [tlGapDhKeyInd, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    refine mapKeyIndPrimTag_queries_le (A := aiGapDh) SignalPqxdh.Security.chalIfacePrimQueryWeight 1 _ (fun _ _ =>
        ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.chalIfacePrimQueryWeight]
  · simp [tlGapDhKeyInd, Comp.queries, SignalPqxdh.Security.chalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]

theorem tlGapDhKeyInd_chalW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqGapDhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqGapDhIface.dom g))) :
    (tlGapDhKeyInd.mapQuery g e).queries SignalPqxdh.Security.chalIfaceChalQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfaceChalQueryWeight g := by
  rcases g with t | _
  · dsimp only [tlGapDhKeyInd, SignalPqxdh.LegacyCosted.chalIfaceChalQueryWeight]
    refine mapKeyIndPrimTag_queries_le (A := aiGapDh) SignalPqxdh.Security.chalIfaceChalQueryWeight 0 _ (fun _ _ =>
        ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.chalIfaceChalQueryWeight]
  · simp [tlGapDhKeyInd, Comp.queries, SignalPqxdh.Security.chalIfaceChalQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceChalQueryWeight]

theorem tlAuthPrim_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqPrimIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqPrimIface.dom g))) :
    (tlAuthPrim.mapQuery g e).queries SignalPqxdh.Security.authPrimIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.primIfacePrimQueryWeight g := by
  dsimp only [tlAuthPrim, SignalPqxdh.LegacyCosted.primIfacePrimQueryWeight]
  refine mapAuthPrimQuery_queries_le (A := aiAuthPrim) SignalPqxdh.Security.authPrimIfacePrimQueryWeight 1 _ (fun _
      _ => ?_) g e
  simp [Comp.queries, SignalPqxdh.Security.authPrimIfacePrimQueryWeight]

theorem tlAuthEufCma_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqxdhEufCmaIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqxdhEufCmaIface.dom g))) :
    (tlAuthEufCma.mapQuery g e).queries SignalPqxdh.Security.authChalIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g := by
  rcases g with t | _
  · dsimp only [tlAuthEufCma, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    refine mapAuthPrimQuery_queries_le (A := aiAuthEufCma) SignalPqxdh.Security.authChalIfacePrimQueryWeight 1 _
        (fun _ _ => ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight]
  · simp [tlAuthEufCma, Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]

theorem tlAuthSigDdh_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))) :
    (tlAuthSigDdh.mapQuery g e).queries SignalPqxdh.Security.authChalIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g := by
  rcases g with t | (_ | ⟨⟩)
  · dsimp only [tlAuthSigDdh, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    refine mapAuthPrimQuery_queries_le (A := aiAuthSigDdh) SignalPqxdh.Security.authChalIfacePrimQueryWeight 1 _
        (fun _ _ => ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight]
  · simp [tlAuthSigDdh, Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
  · simp [tlAuthSigDdh, Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]

theorem tlAuthSigDdh_sigW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))) :
    (tlAuthSigDdh.mapQuery g e).queries SignalPqxdh.Security.authChalIfaceSigQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight g := by
  rcases g with t | (_ | ⟨⟩)
  · dsimp only [tlAuthSigDdh, SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]
    refine mapAuthPrimQuery_queries_le (A := aiAuthSigDdh) SignalPqxdh.Security.authChalIfaceSigQueryWeight 0 _
        (fun _ _ => ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.authChalIfaceSigQueryWeight]
  · simp [tlAuthSigDdh, Comp.queries, SignalPqxdh.Security.authChalIfaceSigQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]
  · simp [tlAuthSigDdh, Comp.queries, SignalPqxdh.Security.authChalIfaceSigQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]

theorem tlAuthSigDdh_ddhW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))) :
    (tlAuthSigDdh.mapQuery g e).queries SignalPqxdh.Security.authChalIfaceDdhQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight g := by
  rcases g with t | (_ | ⟨⟩)
  · dsimp only [tlAuthSigDdh, SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight]
    refine mapAuthPrimQuery_queries_le (A := aiAuthSigDdh) SignalPqxdh.Security.authChalIfaceDdhQueryWeight 0 _
        (fun _ _ => ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.authChalIfaceDdhQueryWeight]
  · simp [tlAuthSigDdh, Comp.queries, SignalPqxdh.Security.authChalIfaceDdhQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight]
  · simp [tlAuthSigDdh, Comp.queries, SignalPqxdh.Security.authChalIfaceDdhQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight]

theorem tlAuthGapDh_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqGapDhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqGapDhIface.dom g))) :
    (tlAuthGapDh.mapQuery g e).queries SignalPqxdh.Security.authChalIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g := by
  rcases g with t | _
  · dsimp only [tlAuthGapDh, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    refine mapAuthPrimQuery_queries_le (A := aiAuthGapDh) SignalPqxdh.Security.authChalIfacePrimQueryWeight 1 _
        (fun _ _ => ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight]
  · simp [tlAuthGapDh, Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]

theorem tlAuthGapDh_chalW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqGapDhIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqGapDhIface.dom g))) :
    (tlAuthGapDh.mapQuery g e).queries SignalPqxdh.Security.chalIfaceChalQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfaceChalQueryWeight g := by
  rcases g with t | _
  · dsimp only [tlAuthGapDh, SignalPqxdh.LegacyCosted.chalIfaceChalQueryWeight]
    refine mapAuthPrimQuery_queries_le (A := aiAuthGapDh) SignalPqxdh.Security.chalIfaceChalQueryWeight 0 _ (fun _
        _ => ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.chalIfaceChalQueryWeight]
  · simp [tlAuthGapDh, Comp.queries, SignalPqxdh.Security.chalIfaceChalQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfaceChalQueryWeight]

theorem tlPrfMk_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqPrfMkIface.dom g))) :
    (tlPrfMk.mapQuery g e).queries SignalPqxdh.Security.authChalIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g := by
  rcases g with t | _
  · dsimp only [tlPrfMk, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    refine mapAuthPrimQuery_queries_le (A := aiPrfMk) SignalPqxdh.Security.authChalIfacePrimQueryWeight 1 _ (fun _
        _ => ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight]
  · simp [tlPrfMk, Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]

theorem tlPrfHmac_primW {Γ : List (Ty pqAtomicSig)} (g : SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqPrfHmacIface.dom g))) :
    (tlPrfHmac.mapQuery g e).queries SignalPqxdh.Security.authChalIfacePrimQueryWeight (fun _ => 0) ≤
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight g := by
  rcases g with t | _
  · dsimp only [tlPrfHmac, SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]
    refine mapAuthPrimQuery_queries_le (A := aiPrfHmac) SignalPqxdh.Security.authChalIfacePrimQueryWeight 1 _ (fun
        _ _ => ?_) t e
    simp [Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight]
  · simp [tlPrfHmac, Comp.queries, SignalPqxdh.Security.authChalIfacePrimQueryWeight,
      SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight]

@[simp] theorem samplerZeroQueryWeight_eq {Samp : Type} :
    (SignalPqxdh.Security.samplerZeroQueryWeight : Samp → ℕ) = (fun _ => 0) := rfl

theorem liftKeyInd1Stage_totalQueries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool out) (q : ℕ) :
    (liftKeyInd1Stage tl S R).totalQueries w' SignalPqxdh.Security.samplerZeroQueryWeight q ≤
        R.totalQueries w ws q :=
  Nat.add_le_add (Nat.add_le_add (mapComp_queries_le tl w ws w' hw R.init)
    (Nat.mul_le_mul_left q ((liftKeyIndHandle_queries tl S w' R.handle).le.trans
        (mapComp_queries_le tl w ws w' hw R.handle))))
    (mapComp_queries_le tl w ws w' hw R.finish)

theorem liftKeyInd2Stage_totalQueries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool ch rIn2 out) (q : ℕ) :
    (liftKeyInd2Stage tl S R).totalQueries w' SignalPqxdh.Security.samplerZeroQueryWeight q ≤
        R.totalQueries w ws q :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (mapComp_queries_le tl w ws w' hw R.init)
    (Nat.mul_le_mul_left q (max_le_max
      ((liftKeyIndHandle_queries tl S w' R.handlePre).le.trans (mapComp_queries_le tl w ws w' hw R.handlePre))
      ((liftKeyIndHandle_queries tl S w' R.handlePost).le.trans (mapComp_queries_le tl w ws w' hw R.handlePost)))))
    (max_le_max (mapComp_queries_le tl w ws w' hw R.chDone) (mapComp_queries_le tl w ws w' hw R.resume)))
    (mapComp_queries_le tl w ws w' hw R.finish)

theorem liftAuth1Stage_totalQueries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool out) (q : ℕ) :
    (liftAuth1Stage tl S R).totalQueries w' SignalPqxdh.Security.samplerZeroQueryWeight q ≤
        R.totalQueries w ws q :=
  Nat.add_le_add (Nat.add_le_add (mapComp_queries_le tl w ws w' hw R.init)
    (Nat.mul_le_mul_left q (mapComp_queries_le tl w ws w' hw R.handle)))
    (mapComp_queries_le tl w ws w' hw R.finish)

theorem liftAuth2Stage_totalQueries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (S : SignalPqxdh.Setup) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (w' : A.Tag → ℕ)
    (hw : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      (tl.mapQuery g e).queries w' (fun _ => 0) ≤ w g)
    {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool ch rIn2 out) (q : ℕ) :
    (liftAuth2Stage tl S R).totalQueries w' SignalPqxdh.Security.samplerZeroQueryWeight q ≤
        R.totalQueries w ws q :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (mapComp_queries_le tl w ws w' hw R.init)
    (Nat.mul_le_mul_left q (max_le_max (mapComp_queries_le tl w ws w' hw R.handlePre)
      (mapComp_queries_le tl w ws w' hw R.handlePost))))
    (max_le_max (mapComp_queries_le tl w ws w' hw R.chDone) (mapComp_queries_le tl w ws w' hw R.resume)))
    (mapComp_queries_le tl w ws w' hw R.finish)

theorem liftKeyInd1Stage_totalCost_eleven_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hu : I.uCost = 1) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool out) (q : ℕ) :
    11 * (liftKeyInd1Stage tl S R).totalCost q ≤ 23 * R.totalCost q + 694 * q := by
  have := mapComp_cost_eleven_mul_le tl R.init
  have := mapComp_cost_eleven_mul_le tl R.handle
  have := mapComp_cost_eleven_mul_le tl R.finish
  have := liftKeyIndHandle_cost_le tl S R.handle
  have := Nat.mul_le_mul_left q (show 11 * max 1 ((liftKeyIndHandle tl S R.handle).cost + 64) ≤
    23 * max 1 (R.handle.cost + 32) + 694 by omega)
  change 11 * ((mapComp tl R.init).cost + q * max 1 ((liftKeyIndHandle tl S R.handle).cost + 64) +
      (mapComp tl R.finish).cost) ≤
    23 * (R.init.cost + q * max I.uCost (R.handle.cost + 32) + R.finish.cost) + 694 * q
  rw [hu]
  nlinarith

theorem liftKeyInd1Stage_totalCost_two_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hu : I.uCost = 1) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool out) (q : ℕ) :
    2 * (liftKeyInd1Stage tl S R).totalCost q ≤
      3 * R.totalCost q + 78 * R.totalQueries (fun _ => 0) (sampR64W tl.hsmp) q + 164 * q := by
  have := mapComp_cost_two_mul_le tl R.init
  have := mapComp_cost_two_mul_le tl R.handle
  have := mapComp_cost_two_mul_le tl R.finish
  have := liftKeyIndHandle_cost_le tl S R.handle
  have := Nat.mul_le_mul_left q (show 2 * max 1 ((liftKeyIndHandle tl S R.handle).cost + 64) ≤
    3 * max 1 (R.handle.cost + 32) + 78 * R.handle.queries (fun _ => 0) (sampR64W tl.hsmp) + 164 by omega)
  change 2 * ((mapComp tl R.init).cost + q * max 1 ((liftKeyIndHandle tl S R.handle).cost + 64) +
      (mapComp tl R.finish).cost) ≤
    3 * (R.init.cost + q * max I.uCost (R.handle.cost + 32) + R.finish.cost) +
      78 * (R.init.queries (fun _ => 0) (sampR64W tl.hsmp) + q * R.handle.queries (fun _ => 0) (sampR64W tl.hsmp) +
        R.finish.queries (fun _ => 0) (sampR64W tl.hsmp)) + 164 * q
  rw [hu]
  nlinarith

theorem liftKeyInd2Stage_totalCost_eleven_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hu : I.uCost =
        1) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool ch rIn2 out) (q : ℕ) :
    11 * (liftKeyInd2Stage tl S R).totalCost q ≤ 23 * R.totalCost q + 694 * q := by
  have := mapComp_cost_eleven_mul_le tl R.init
  have := mapComp_cost_eleven_mul_le tl R.handlePre
  have := mapComp_cost_eleven_mul_le tl R.handlePost
  have := mapComp_cost_eleven_mul_le tl R.chDone
  have := mapComp_cost_eleven_mul_le tl R.resume
  have := mapComp_cost_eleven_mul_le tl R.finish
  have := liftKeyIndHandle_cost_le tl S R.handlePre
  have := liftKeyIndHandle_cost_le tl S R.handlePost
  have : 11 * max (mapComp tl R.chDone).cost (mapComp tl R.resume).cost ≤ 23 * max R.chDone.cost R.resume.cost :=
      by omega
  have := Nat.mul_le_mul_left q (show 11 * max 1 (max (liftKeyIndHandle tl S R.handlePre).cost
    (liftKeyIndHandle tl S R.handlePost).cost + 64) ≤ 23 * max 1 (max R.handlePre.cost R.handlePost.cost + 32) +
        694 by omega)
  change 11 * ((mapComp tl R.init).cost + q * max 1 (max (liftKeyIndHandle tl S R.handlePre).cost
      (liftKeyIndHandle tl S R.handlePost).cost + 64) + max (mapComp tl R.chDone).cost (mapComp tl R.resume).cost +
      (mapComp tl R.finish).cost) ≤
    23 * (R.init.cost + q * max I.uCost (max R.handlePre.cost R.handlePost.cost + 32) +
      max R.chDone.cost R.resume.cost + R.finish.cost) + 694 * q
  rw [hu]
  nlinarith

theorem liftAuth1Stage_totalCost_eleven_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hu : I.uCost = 1) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool out) (q : ℕ) :
    11 * (liftAuth1Stage tl S R).totalCost q ≤ 23 * R.totalCost q := by
  have := mapComp_cost_eleven_mul_le tl R.init
  have := mapComp_cost_eleven_mul_le tl R.handle
  have := mapComp_cost_eleven_mul_le tl R.finish
  have := Nat.mul_le_mul_left q (show 11 * max 1 ((mapComp tl R.handle).cost + 32) ≤ 23 *
      max 1 (R.handle.cost + 32) by omega)
  change 11 * ((mapComp tl R.init).cost + q * max 1 ((mapComp tl R.handle).cost + 32) +
      (mapComp tl R.finish).cost) ≤
    23 * (R.init.cost + q * max I.uCost (R.handle.cost + 32) + R.finish.cost)
  rw [hu]
  nlinarith

theorem liftAuth2Stage_totalCost_two_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hu : I.uCost =
        1) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool ch rIn2 out) (q : ℕ) :
    2 * (liftAuth2Stage tl S R).totalCost q ≤
      3 * R.totalCost q + 78 * R.totalQueries (fun _ => 0) (sampR64W tl.hsmp) q := by
  have := mapComp_cost_two_mul_le tl R.init
  have := mapComp_cost_two_mul_le tl R.handlePre
  have := mapComp_cost_two_mul_le tl R.handlePost
  have := mapComp_cost_two_mul_le tl R.chDone
  have := mapComp_cost_two_mul_le tl R.resume
  have := mapComp_cost_two_mul_le tl R.finish
  have : 2 * max (mapComp tl R.chDone).cost (mapComp tl R.resume).cost ≤
      3 * max R.chDone.cost R.resume.cost +
        78 * max (R.chDone.queries (fun _ => 0) (sampR64W tl.hsmp)) (R.resume.queries (fun _ => 0) (sampR64W
            tl.hsmp)) := by omega
  have := Nat.mul_le_mul_left q (show 2 *
      max 1 (max (mapComp tl R.handlePre).cost (mapComp tl R.handlePost).cost + 32) ≤
      3 * max 1 (max R.handlePre.cost R.handlePost.cost + 32) +
        78 * max (R.handlePre.queries (fun _ => 0) (sampR64W tl.hsmp)) (R.handlePost.queries (fun _ => 0) (sampR64W
            tl.hsmp)) by omega)
  change 2 * ((mapComp tl R.init).cost + q *
      max 1 (max (mapComp tl R.handlePre).cost (mapComp tl R.handlePost).cost + 32) +
      max (mapComp tl R.chDone).cost (mapComp tl R.resume).cost + (mapComp tl R.finish).cost) ≤
    3 * (R.init.cost + q * max I.uCost (max R.handlePre.cost R.handlePost.cost + 32) +
      max R.chDone.cost R.resume.cost + R.finish.cost) +
      78 * (R.init.queries (fun _ => 0) (sampR64W tl.hsmp) +
        q * max (R.handlePre.queries (fun _ => 0) (sampR64W tl.hsmp)) (R.handlePost.queries (fun _ => 0) (sampR64W
            tl.hsmp)) +
        max (R.chDone.queries (fun _ => 0) (sampR64W tl.hsmp)) (R.resume.queries (fun _ => 0) (sampR64W tl.hsmp)) +
        R.finish.queries (fun _ => 0) (sampR64W tl.hsmp))
  rw [hu]
  nlinarith

theorem liftAuth1Stage_totalCost_two_mul_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (hu : I.uCost = 1) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool out) (q : ℕ) :
    2 * (liftAuth1Stage tl S R).totalCost q ≤
      3 * R.totalCost q + 78 * R.totalQueries (fun _ => 0) (sampR64W tl.hsmp) q := by
  have := mapComp_cost_two_mul_le tl R.init
  have := mapComp_cost_two_mul_le tl R.handle
  have := mapComp_cost_two_mul_le tl R.finish
  have := Nat.mul_le_mul_left q (show 2 * max 1 ((mapComp tl R.handle).cost + 32) ≤
      3 * max 1 (R.handle.cost + 32) + 78 * R.handle.queries (fun _ => 0) (sampR64W tl.hsmp) by omega)
  change 2 * ((mapComp tl R.init).cost + q * max 1 ((mapComp tl R.handle).cost + 32) +
      (mapComp tl R.finish).cost) ≤
    3 * (R.init.cost + q * max I.uCost (R.handle.cost + 32) + R.finish.cost) +
      78 * (R.init.queries (fun _ => 0) (sampR64W tl.hsmp) + q * R.handle.queries (fun _ => 0) (sampR64W tl.hsmp) +
        R.finish.queries (fun _ => 0) (sampR64W tl.hsmp))
  rw [hu]
  nlinarith

/-! ## Syntactic program-size bounds -/

@[simp] theorem exprRename_size {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) : (exprRename ξ e).size = e.size := by
  induction e generalizing Δ <;> simp [exprRename, Expr.size, *]

@[simp] theorem compRename_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) :
    (compRename ξ c).size = c.size := by
  induction c generalizing Δ <;> simp [compRename, Comp.size, exprRename_size, *]

@[expose] def pqOpLitSize : SignalPqxdh.LegacyCosted.pqxdhOps.Op → ℕ
  | .inl (.lit _ v) => v.length
  | .inl (.cons _ _) => 1
  | .inr (.lit _) => 4
  | _ => 0

@[simp] theorem pqxdhOps_opSize (o : SignalPqxdh.LegacyCosted.pqxdhOps.Op) :
    SignalPqxdh.LegacyCosted.pqxdhOps.opSize o = 0 := by cases o <;> rfl

@[simp] theorem mapOpExpr_size {Γ : List (Ty pqAtomicSig)} (o : SignalPqxdh.LegacyCosted.pqxdhOps.Op)
    (a : Expr pqAtomicOps Γ (embedTy (SignalPqxdh.LegacyCosted.pqxdhOps.dom o))) :
    (mapOpExpr o a).size = a.size + pqOpLitSize o + 1 := by rcases o with o | o <;> cases o <;> rfl

@[expose] def exprLitSize : {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} →
    {t : Ty SignalPqxdh.LegacyCosted.pqSig} → Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => exprLitSize a + exprLitSize b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => exprLitSize a
  | _, _, .op o a => exprLitSize a + pqOpLitSize o
  | _, _, .ite c a b | _, _, .tset c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .foldrB _ c a b =>
    exprLitSize c + exprLitSize a + exprLitSize b

@[simp] theorem mapExpr_size {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} {t : Ty SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr SignalPqxdh.LegacyCosted.pqxdhOps Γ t) : (mapExpr e).size = e.size + exprLitSize e := by
  induction e <;> simp only [mapExpr, Expr.size, exprLitSize, pqxdhOps_opSize, mapOpExpr_size, *] <;> omega

theorem one_le_expr_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : 1 ≤ e.size := by
  cases e <;> simp only [Expr.size, bits] <;> omega

theorem mapSamp_size_le {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : SignalPqxdh.LegacyCosted.PSamp) : (mapSamp A (Γ := Γ) s).size ≤ 19 := by
  cases s <;> simp only [mapSamp, Comp.size, Expr.size, aop, pqAtomicOps, atomicPureOps,
    AtomicPureOp.opSize, Expr.v0, Expr.v1, Expr.v2] <;> omega

theorem mapSampH_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} (A : AtomicIface T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    (mapSampH A hsmp (Γ := Γ) s).size ≤ 19 := by
  cases I
  dsimp only at hsmp
  subst hsmp
  exact mapSamp_size_le A s

@[expose] def TagLift.QuerySizeLe {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A) : Prop :=
  ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
    (tl.mapQuery g e).size ≤ e.size + 9

private theorem mapKeyIndPrimTag_size_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : PTag), Expr pqAtomicOps Γ (t.dom (ℓ := 0) (Pt := Empty)) →
      Comp pqAtomicOps A.toIface Γ (t.cod (ℓ := 0) (Pt := Empty)))
    (hinj : ∀ t e', (inj t e').size = e'.size + 1)
    (g : SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ (embedTy g.dom)) :
    (mapKeyIndPrimTag inj g e).size ≤ e.size + 9 := by
  cases g <;> simp only [mapKeyIndPrimTag, hinj, Comp.size, Expr.size, aop, pqAtomicOps, atomicPureOps,
    AtomicPureOp.opSize, List.length_nil] <;> omega

private theorem mapAuthPrimQuery_size_le {ι : Type} {T : OracleSpec ι} {A : AtomicIface T}
    {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : SignalPqxdh.Costed.AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps A.toIface Γ t.cod)
    (hinj : ∀ t e', (inj t e').size = e'.size + 1)
    (g : SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ (embedTy g.dom)) :
    (mapAuthPrimQuery inj g e).size ≤ e.size + 9 := by
  cases g <;> simp only [mapAuthPrimQuery, hinj] <;> omega

theorem tlPrimKeyInd_sizeLe : tlPrimKeyInd.QuerySizeLe :=
    fun g e => mapKeyIndPrimTag_size_le _ (fun _ _ => rfl) g e
theorem tlSigDdhKeyInd_sizeLe : tlSigDdhKeyInd.QuerySizeLe := fun g e => by
  rcases g with t | (_ | _)
  · dsimp only [tlSigDdhKeyInd]
    refine mapKeyIndPrimTag_size_le (A := aiSigDdh) _ (fun _ _ => ?_) t e
    rfl
  · exact Nat.add_le_add_left (by decide) e.size
  · exact Nat.add_le_add_left (by decide) e.size
theorem tlEufCmaKeyInd_sizeLe : tlEufCmaKeyInd.QuerySizeLe := fun g e => by
  rcases g with t | _
  · dsimp only [tlEufCmaKeyInd]
    refine mapKeyIndPrimTag_size_le (A := aiEufCma) _ (fun _ _ => ?_) t e
    rfl
  · exact Nat.add_le_add_left (by decide) e.size
theorem tlGapDhKeyInd_sizeLe : tlGapDhKeyInd.QuerySizeLe := fun g e => by
  rcases g with t | _
  · dsimp only [tlGapDhKeyInd]
    refine mapKeyIndPrimTag_size_le (A := aiGapDh) _ (fun _ _ => ?_) t e
    rfl
  · exact Nat.add_le_add_left (by decide) e.size
theorem tlAuthPrim_sizeLe : tlAuthPrim.QuerySizeLe := fun g e => mapAuthPrimQuery_size_le _ (fun _ _ => rfl) g e
theorem tlAuthEufCma_sizeLe : tlAuthEufCma.QuerySizeLe := fun g e => by
  rcases g with t | _
  · dsimp only [tlAuthEufCma]
    refine mapAuthPrimQuery_size_le (A := aiAuthEufCma) _ (fun _ _ => ?_) t e
    rfl
  · exact Nat.add_le_add_left (by decide) e.size
theorem tlAuthSigDdh_sizeLe : tlAuthSigDdh.QuerySizeLe := fun g e => by
  rcases g with t | (_ | _)
  · dsimp only [tlAuthSigDdh]
    refine mapAuthPrimQuery_size_le (A := aiAuthSigDdh) _ (fun _ _ => ?_) t e
    rfl
  · exact Nat.add_le_add_left (by decide) e.size
  · exact Nat.add_le_add_left (by decide) e.size
theorem tlAuthGapDh_sizeLe : tlAuthGapDh.QuerySizeLe := fun g e => by
  rcases g with t | _
  · dsimp only [tlAuthGapDh]
    refine mapAuthPrimQuery_size_le (A := aiAuthGapDh) _ (fun _ _ => ?_) t e
    rfl
  · exact Nat.add_le_add_left (by decide) e.size
theorem tlPrfMk_sizeLe : tlPrfMk.QuerySizeLe := fun g e => by
  rcases g with t | _
  · dsimp only [tlPrfMk]
    refine mapAuthPrimQuery_size_le (A := aiPrfMk) _ (fun _ _ => ?_) t e
    rfl
  · exact Nat.add_le_add_left (by decide) e.size
theorem tlPrfHmac_sizeLe : tlPrfHmac.QuerySizeLe := fun g e => by
  rcases g with t | _
  · dsimp only [tlPrfHmac]
    refine mapAuthPrimQuery_size_le (A := aiPrfHmac) _ (fun _ _ => ?_) t e
    rfl
  · exact Nat.add_le_add_left (by decide) e.size

@[expose] def compLitSize {ι : Type} {T : OracleSpec ι} {I : Iface SignalPqxdh.LegacyCosted.pqSig T} :
    {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)} → {t : Ty SignalPqxdh.LegacyCosted.pqSig} →
    Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t → ℕ
  | _, _, .ret e | _, _, .query _ e => exprLitSize e
  | _, _, .sample _ _ => 0
  | _, _, .bind c k => compLitSize c + compLitSize k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => exprLitSize b + compLitSize c + compLitSize d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
    exprLitSize e + compLitSize body
  | _, _, .consumeFirstM _ l p mk => exprLitSize l + compLitSize p + exprLitSize mk
  | _, _, .foldM _ l z f => exprLitSize l + exprLitSize z + compLitSize f

@[expose] def red1LitSize {ι κ : Type} {T : OracleSpec ι} {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    {G : OracleSpec κ} {C : GameCodec SignalPqxdh.LegacyCosted.pqSig G}
    {rIn gIn gOut out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I G C rIn gIn gOut out) : ℕ :=
  compLitSize R.init + compLitSize R.handle + compLitSize R.finish

@[expose] def red2LitSize {ι κ : Type} {T : OracleSpec ι} {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    {G : OracleSpec κ} {C : GameCodec SignalPqxdh.LegacyCosted.pqSig G}
    {rIn gIn gOut ch rIn2 out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I G C rIn gIn gOut ch rIn2 out) : ℕ :=
  compLitSize R.init + compLitSize R.handlePre + compLitSize R.chDone +
    compLitSize R.resume + compLitSize R.handlePost + compLitSize R.finish

theorem mapComp_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) {Γ : List (Ty SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty SignalPqxdh.LegacyCosted.pqSig} (c : Comp SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) :
    (mapComp tl c).size ≤ 10 * c.size + compLitSize c := by
  induction c with
  | @sample Γ' s e =>
    have := one_le_expr_size e
    have := mapSampH_size_le A tl.hsmp (Γ := embedCtx Γ') s
    simp only [mapComp, mapSampCast, Comp.size, compLitSize]
    omega
  | query g e =>
    have := one_le_expr_size e
    have hq := htl g (mapExpr e)
    rw [mapExpr_size] at hq
    simp only [mapComp, Comp.size, compLitSize]
    omega
  | _ =>
      simp only [mapComp, Comp.size, compLitSize, mapExpr_size] at *
      omega

theorem finKeyIndQToNatExpr_v1_size_le (S : SignalPqxdh.Setup) {σ' : Ty pqAtomicSig} :
    (finKeyIndQToNatExpr S (Γ := [σ', (pqKeyIndCodec S).Q]) .v1).size ≤ 400 := by
  simp only [finKeyIndQToNatExpr, finSidToNatExpr, Expr.size, aop, pqAtomicOps, atomicPureOps,
    AtomicPureOp.opSize, Expr.v0, Expr.v1]; omega

theorem liftKeyIndHandle_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) (S : SignalPqxdh.Setup) {σ outH : Ty SignalPqxdh.LegacyCosted.pqSig}
    (h : Comp SignalPqxdh.LegacyCosted.pqxdhOps I [σ, (SignalPqxdh.LegacyCosted.keyIndCodec S).Q] outH) :
    (liftKeyIndHandle tl S h).size ≤ 10 * h.size + compLitSize h + 402 := by
  have := finKeyIndQToNatExpr_v1_size_le S (σ' := embedTy σ)
  have := mapComp_size_le tl htl h
  simp only [liftKeyIndHandle, Comp.size, compRename_size]
  omega

theorem liftKeyInd1Stage_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool out) :
    (liftKeyInd1Stage tl S R).size ≤ 10 * R.size + red1LitSize R + 402 := by
  have h1 := mapComp_size_le tl htl R.init
  have h2 := liftKeyIndHandle_size_le tl htl S R.handle
  have h3 := mapComp_size_le tl htl R.finish
  change (mapComp tl R.init).size + (liftKeyIndHandle tl S R.handle).size + (mapComp tl R.finish).size ≤
    10 * (R.init.size + R.handle.size + R.finish.size) +
        (compLitSize R.init + compLitSize R.handle + compLitSize R.finish) + 402
  omega

theorem liftKeyInd2Stage_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty
        SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool ch rIn2 out) :
    (liftKeyInd2Stage tl S R).size ≤ 10 * R.size + red2LitSize R + 804 := by
  have h1 := mapComp_size_le tl htl R.init
  have h2 := liftKeyIndHandle_size_le tl htl S R.handlePre
  have h3 := mapComp_size_le tl htl R.chDone
  have h4 := mapComp_size_le tl htl R.resume
  have h5 := liftKeyIndHandle_size_le tl htl S R.handlePost
  have h6 := mapComp_size_le tl htl R.finish
  change (mapComp tl R.init).size + (liftKeyIndHandle tl S R.handlePre).size + (mapComp tl R.chDone).size +
      (mapComp tl R.resume).size + (liftKeyIndHandle tl S R.handlePost).size + (mapComp tl R.finish).size ≤
    10 * (R.init.size + R.handlePre.size + R.chDone.size + R.resume.size + R.handlePost.size + R.finish.size) +
      (compLitSize R.init + compLitSize R.handlePre + compLitSize R.chDone +
        compLitSize R.resume + compLitSize R.handlePost + compLitSize R.finish) + 804
  omega

theorem liftAuth1Stage_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) (S : SignalPqxdh.Setup) {rIn out : Ty SignalPqxdh.LegacyCosted.pqSig}
    (R : CostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool out) :
    (liftAuth1Stage tl S R).size ≤ 10 * R.size + red1LitSize R := by
  have h1 := mapComp_size_le tl htl R.init
  have h2 := mapComp_size_le tl htl R.handle
  have h3 := mapComp_size_le tl htl R.finish
  change (mapComp tl R.init).size + (mapComp tl R.handle).size + (mapComp tl R.finish).size ≤
    10 * (R.init.size + R.handle.size + R.finish.size) +
        (compLitSize R.init + compLitSize R.handle + compLitSize R.finish)
  omega

theorem liftAuth2Stage_size_le {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (htl : tl.QuerySizeLe) (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty
        SignalPqxdh.LegacyCosted.pqSig}
    (R : TwoStageCostedReduction SignalPqxdh.LegacyCosted.pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool ch rIn2 out) :
    (liftAuth2Stage tl S R).size ≤ 10 * R.size + red2LitSize R := by
  have h1 := mapComp_size_le tl htl R.init
  have h2 := mapComp_size_le tl htl R.handlePre
  have h3 := mapComp_size_le tl htl R.chDone
  have h4 := mapComp_size_le tl htl R.resume
  have h5 := mapComp_size_le tl htl R.handlePost
  have h6 := mapComp_size_le tl htl R.finish
  change (mapComp tl R.init).size + (mapComp tl R.handlePre).size + (mapComp tl R.chDone).size +
      (mapComp tl R.resume).size + (mapComp tl R.handlePost).size + (mapComp tl R.finish).size ≤
    10 * (R.init.size + R.handlePre.size + R.chDone.size + R.resume.size + R.handlePost.size + R.finish.size) +
      (compLitSize R.init + compLitSize R.handlePre + compLitSize R.chDone +
        compLitSize R.resume + compLitSize R.handlePost + compLitSize R.finish)
  omega

theorem param_le_stepCostBudget (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    2 * b.q_total + 2 * min b.q_total S.N_dh + 2 * min b.q_total S.N_sess_tot +
      Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot + 1 ≤ SignalPqxdh.Security.stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
  have : 2 * b.q_total + 1 ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) := by nlinarith
  have := Nat.mul_le_mul_right (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) (show 2 ≤ 2 ^ 15 *
      (b.q_total + 1) by omega)
  have := Nat.mul_le_mul_right (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) (show 1 ≤ 2 ^ 10 *
      (b.q_total + 1) by omega)
  omega

theorem bits_le_bits_stepCostBudget {k : ℕ} (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (hk : k ≤ 2 * b.q_total + 2 * min b.q_total S.N_dh + 2 * min b.q_total S.N_sess_tot +
      Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot + 1) :
    bits k ≤ bits (SignalPqxdh.Security.stepCostBudget S b) :=
  Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono (le_trans hk (param_le_stepCostBudget S b))

theorem atomicSize_le_budget {sz C₀ C₁ : ℕ} (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (h₀ : C₀ ≤ 2 ^ 22) (h₁ : C₁ ≤ 2 ^ 11)
    (hSz : sz ≤ C₀ + C₁ * bits (SignalPqxdh.Security.stepCostBudget S b)) :
    sz ≤ _root_.ReductionDsl.reductionSizeBudget + 2 ^ 12 * bits (SignalPqxdh.Security.stepCostBudget S b) :=
  Computational.Proofs.ReductionDsl.SizeBudgetBridge.size_le_budget_of_log_cost h₀ h₁ hSz

end Computational.Proofs.SignalPqxdh.AtomicLift
