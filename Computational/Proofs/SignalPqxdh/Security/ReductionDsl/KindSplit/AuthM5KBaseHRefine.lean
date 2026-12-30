/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.QueryEmul -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSimUnderPhi -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
public meta import Lean -- shake: keep

/-!
# Refinement and Shadow-Invariant Infrastructure for `AuthM5KBaseH`

Establishes both query-side (`Emul pow8Q`) and advantage-side (`primElim0 P` / `primElimL X P`)
refinements for all five hoisted Audit M5 building blocks in `AuthM5KBaseH`, together with the
shared M5 hoisting-refinement infrastructure reused across `AuthM5KSendHRefine`,
`AuthM5KCpaHRefine`, `AuthM5KIntHRefine`, and `AuthM5KSlotHRefine`:

* `prepareAuthM5SendHC_crel` / `prepareAuthM5SendHC_celim` (`*_emul`, `*_elim`)
* `finishAuthM5SendNoPHC_elim` / `finishAuthM5SendNoPHC_emul`
* `finishNonIdealSendHC_elim` / `finishNonIdealSendHC_emul`
* `finishUnifSendHC_elim` / `finishUnifSendHC_emul`
* `prepareAuthM5RecvHC_crelP` / `prepareAuthM5RecvHC_celimP` (`*_emul`, `*_elim`)
* Shared `embedPrim`, support-propagation, `ceG_*`, `simMap_*`, and `AuthShadowWrapH` combinators
* Generic base-arm, leg-lift, and `ForgetSim` builders
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup PrimBaseSpec authSpec authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle B)
open _root_.SignalPqxdh.Security.FgGapDh (embedPrim)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface CostedReduction pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnderPhi (ForgetSimUnderPhi)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface TagLift embedTy embedVal projVal projVal_embedVal embedVal_projVal embedEnv
  mapComp mapComp_eval comp_queries_zero_of_zero compRename compRename_eval
  tlAuthPrim tlPrfMk tlPrfHmac)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV firstMsgADE liftPrimComp eval_liftPrimComp
  idealAuthSessionTy idealShadowTy msgKeysTy authHybridStateTy sendQTy recvQTy
  ahsIdealSessions ahsUpd ahsMk peIkAPk pkbIkB pkbSpkB pkbOpkB? pkbPqspkB optSnd iasMk)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp (letC)
open _root_.Computational.Proofs.ReductionDsl.QueryEmul (
  Emul CRel CElim CRelP CElimP Env.get_succ Env.get_zero)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
  (pow8Q)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine (
  findHonest_emul findHonest_elim koskBundleOk_crel koskBundleOk_celim
  resolveSigPk_emul resolveSigPk_elim
  checkBundleProvenanceExact_crel checkBundleProvenanceExact_celim
  checkBundleSpkHonIdeal_crel checkBundleSpkHonIdeal_celim)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  p8e ShEmulInv ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  scanSeg_emul scanSeg_elim ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (
  pow8_elim' skipOnly_pow8' optSnd_eval shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  swapShadowRen skipShadowRen shPreRen shPostRen
  shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 m5Hyb m5Upd authM5AtomicTy authM5ShadowStTy
  liftM5Comp1 liftM5PrimChal1
  preparedM5SendTy pmsSid pmsUEntry pmsFlags pmsIsIdeal pmsBundle pmsKeys7
  pmsEkAPk pmsKemCt pmsEphAPk pmsDrKey pmsRkCk pmsRk1 pmsCk1_0
  m5PersistPreparedSendE finishAuthM5SendNoPE prepareAuthM5SendKC
  finishNonIdealSendKC finishUnifSendKC prepareAuthM5RecvKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  liftM5Comp1_eval liftM5PrimChal1_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  shA prepareAuthM5SendHC finishAuthM5SendNoPHC finishNonIdealSendHC finishUnifSendHC
  prepareAuthM5RecvHC)

/-- Unfold the `AuthPrf` binder-style wrappers to raw `Comp` constructors. -/
local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

/-! ## Section 1: Ideal-Session Projections, `embedPrim`, and Shared Combinators -/

/-- The raw ideal-session list stored in `mst : authM5StateTy.denote`. -/
@[expose, reducible] def m5IdealS (m : authM5StateTy.denote) :
    List idealAuthSessionTy.denote :=
  m.1.2.2.2

/-- The raw ideal-session list stored in an atomic `authM5AtomicTy.denote`. -/
@[expose, reducible] def m5AtomicIdealS (m : authM5AtomicTy.denote) :
    List idealAuthSessionTy.denote :=
  m5IdealS (projVal authM5StateTy m)

/-- The raw ideal-session list stored in `authM5ShadowStTy.denote`. -/
@[expose, reducible] def m5ShadowIdealS (ms : authM5ShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5AtomicIdealS ms.1

private theorem embedPrim_query_bind' {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : PrimBaseSpec.Domain) (k : PrimBaseSpec.Range q → OracleComp PrimBaseSpec α) :
    embedPrim (spec := spec) (liftM (OracleSpec.query q) >>= k) =
      (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => embedPrim (spec := spec) (k u)) := rfl

/-- `primElimL` commutes with `FgGapDh.embedPrim`, reducing challenger-lifted eliminations to
    `primElim0`. -/
theorem simulateQ_primElimL_embedPrim {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (oa : OracleComp PrimBaseSpec α) :
    simulateQ (primElimL X P) (embedPrim (spec := X) oa) =
      embedPrim (spec := X) (simulateQ (primElim0 P) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [embedPrim_query_bind']
    rcases t with n | q
    · have hL : primElimL X P (Sum.inl (Sum.inl n)) = query (Sum.inl (Sum.inl n)) := rfl
      have h0 : primElim0 P (Sum.inl n) = query (Sum.inl n) := rfl
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, hL, h0, ih]
      rfl
    · have hL : primElimL X P (Sum.inl (Sum.inr q)) = pure (KeyIndPrimElim.primVal P q) := rfl
      have h0 : primElim0 P (Sum.inr q) = pure (KeyIndPrimElim.primVal P q) := rfl
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, hL, h0, pure_bind, ih]

/-- `primElimL` on `liftPrimComp` reduces directly to `primElim0` on the underlying computation. -/
theorem simulateQ_primElimL_liftPrimComp {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (P : Primitives) (c : Comp pqxdhOps pqPrimIface Γ t) (env : Env Γ) :
    simulateQ (primElimL C.spec P) ((liftPrimComp (C := C) c).eval env) =
      embedPrim (spec := C.spec) (simulateQ (primElim0 P) (c.eval env)) := by
  rw [eval_liftPrimComp, simulateQ_primElimL_embedPrim]

/-- `FgGapDh.embedPrim` commutes with `Functor.map`. -/
theorem embedPrim_map {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (oa : OracleComp PrimBaseSpec α) :
    embedPrim (spec := spec) (f <$> oa) = f <$> embedPrim (spec := spec) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change embedPrim (spec := spec) (liftM (OracleSpec.query q) >>= fun u => f <$> k u) =
      f <$> (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => embedPrim (spec := spec) (k u))
    rw [map_bind]
    exact bind_congr ih

/-- Support membership under `FgGapDh.embedPrim` implies support membership in the base comp. -/
theorem mem_support_embedPrim {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (m : OracleComp PrimBaseSpec α) {y : α}
    (hy : y ∈ support (embedPrim (spec := spec) m)) :
    y ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    simpa only [embedPrim, OracleComp.construct_pure,
      support_pure, Set.mem_singleton_iff] using hy
  | query_bind q k ih =>
    simp only [embedPrim, OracleComp.construct_query_bind,
      mem_support_bind_iff] at hy ⊢
    rcases hy with ⟨u, _, hu⟩
    exact ⟨u, mem_support_query q u, ih u hu⟩

/-- Support membership under `simulateQ (primElimL C.spec P) ((liftPrimComp c).eval ρ)` implies
    support membership in `c.eval ρ`. -/
theorem mem_support_sim_liftPrimComp {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (P : Primitives) (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ support (simulateQ (primElimL C.spec P) ((liftPrimComp (C := C) c).eval ρ))) :
    y ∈ support (c.eval ρ) := by
  rw [simulateQ_primElimL_liftPrimComp] at hy
  exact mem_support_simulateQ (primElim0 P) _ (mem_support_embedPrim _ hy)

/-- `tlAuthPrim` has zero unsupported-query weight on every tag. -/
theorem tlAuthPrim_unsup : ∀ g, tlAuthPrim.unsupportedW g = 0 := fun _ => rfl

/-- `tlPrfMk` has zero unsupported-query weight on every tag. -/
theorem tlPrfMk_unsup : ∀ g, tlPrfMk.unsupportedW g = 0
  | .inl _ | .inr _ => rfl

/-- `tlPrfHmac` has zero unsupported-query weight on every tag. -/
theorem tlPrfHmac_unsup : ∀ g, tlPrfHmac.unsupportedW g = 0
  | .inl _ | .inr _ => rfl

/-- Projection of an embedded pair distributes componentwise. -/
theorem projVal_pair {a b : PT} (p : (embedTy (.prod a b)).denote) :
    projVal (.prod a b) p = (projVal a p.1, projVal b p.2) := rfl

/-- `projVal authM5StateTy` is left-inverse to `embedVal authM5StateTy`. -/
theorem projVal_embedVal_m5 (x : authM5StateTy.denote) :
    projVal authM5StateTy (embedVal authM5StateTy x) = x :=
  projVal_embedVal authM5StateTy x

private theorem embedVal_rsm5_snd (r : RSM5.denote) :
    (embedVal RSM5 r).2 = embedVal authM5StateTy r.2 := rfl

section EvalSupportHelpers

variable {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqSig T}

/-- Evaluation lemma for `letV`. -/
theorem eval_letV {Γ : List PT} {a b : PT} (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b) (ρ : Env Γ) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) := by
  simp only [letV, letC, Comp.eval, pure_bind]

/-- Evaluation commutes with host-level `if flag then e1 else e2` on expressions. -/
theorem eval_ite_bool {Γ : List PT} {a : PT} (flag : Bool)
    (e1 e2 : Expr pqxdhOps Γ a) (ρ : Env Γ) :
    (if flag then e1 else e2).eval ρ = if flag then e1.eval ρ else e2.eval ρ := by
  cases flag
  · rfl
  · rfl

/-- `simulateQ φ` preserves a `Functor.map` relation across host-level `if c = true`. -/
theorem sim_ite_map {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (φ : QueryImpl T₁ (OracleComp T₂)) {α β : Type} (f : α → β) (c : Bool)
    (t₁ e₁ : OracleComp T₁ β) (t₂ e₂ : OracleComp T₁ α)
    (ht : simulateQ φ t₁ = f <$> simulateQ φ t₂)
    (he : simulateQ φ e₁ = f <$> simulateQ φ e₂) :
    simulateQ φ (if c = true then t₁ else e₁) = f <$> simulateQ φ (if c = true then t₂ else e₂) := by
  cases c
  · simpa only [Bool.false_eq_true, ↓reduceIte] using he
  · simpa only [↓reduceIte] using ht

section SuppHelpers
variable {Γ : List PT} {a b t : PT} {ρ : Env Γ} {P : t.denote → Prop}

/-- Support propagation through `Comp.ret`. -/
theorem supp_ret {e : Expr pqxdhOps Γ t} (h : P (e.eval ρ)) :
    ∀ x ∈ support ((Comp.ret (I := I) e).eval ρ), P x := by
  intro x hx
  simp only [Comp.eval, mem_support_pure_iff] at hx
  exact hx ▸ h

/-- Support propagation through `letV` preserving the evaluated expression. -/
theorem supp_letV {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    (h : ∀ x ∈ support ((k .zero).eval (.cons (e.eval ρ) ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x := by
  intro x hx
  rw [eval_letV] at hx
  exact h x hx

/-- Support propagation through `letV` quantifying universally over the bound value. -/
theorem supp_letV_any {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    (h : ∀ u, ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x :=
  supp_letV (h (e.eval ρ))

/-- Support propagation through `letV` exposing an equality witness `u = e.eval ρ`. -/
theorem supp_letV_eq {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    (h : ∀ u, u = e.eval ρ → ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x :=
  supp_letV (h (e.eval ρ) rfl)

/-- Support propagation through `bindV`. -/
theorem supp_bindV {c : Comp pqxdhOps I Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    (h : ∀ u ∈ support (c.eval ρ), ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((bindV c k).eval ρ), P x := by
  intro x hx
  simp only [bindV, Comp.eval, mem_support_bind_iff] at hx
  obtain ⟨u, hu, hxu⟩ := hx
  exact h u hu x hxu

/-- Support propagation through `bindV` ignoring support membership of the left operand. -/
theorem supp_bind_any {c : Comp pqxdhOps I Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    (h : ∀ u, ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((bindV c k).eval ρ), P x :=
  supp_bindV fun u _ => h u

/-- Support propagation through `Comp.ite` ignoring the branch condition value. -/
theorem supp_ite_any {cond : Expr pqxdhOps Γ .bool} {c₁ c₂ : Comp pqxdhOps I Γ t}
    (h₁ : ∀ x ∈ support (c₁.eval ρ), P x) (h₂ : ∀ x ∈ support (c₂.eval ρ), P x) :
    ∀ x ∈ support ((Comp.ite cond c₁ c₂).eval ρ), P x := by
  intro x hx
  simp only [Comp.eval] at hx
  split_ifs at hx
  · exact h₁ x hx
  · exact h₂ x hx

/-- Support propagation through `caseOptV`. -/
theorem supp_caseOptV {e : Expr pqxdhOps Γ (.opt a)} {cN : Comp pqxdhOps I Γ t}
    {cS : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    (hN : e.eval ρ = none → ∀ x ∈ support (cN.eval ρ), P x)
    (hS : ∀ u, e.eval ρ = some u → ∀ x ∈ support ((cS .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseOptV e cN cS).eval ρ), P x := by
  intro x hx
  simp only [caseOptV, Comp.eval] at hx
  cases he : e.eval ρ with
  | none =>
    rw [he] at hx
    exact hN he x hx
  | some u =>
    rw [he] at hx
    exact hS u he x hx

/-- Support propagation through `caseOptV` ignoring the scrutinee equality. -/
theorem supp_caseOptV_any {e : Expr pqxdhOps Γ (.opt a)} {cN : Comp pqxdhOps I Γ t}
    {cS : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    (hN : ∀ x ∈ support (cN.eval ρ), P x)
    (hS : ∀ u, ∀ x ∈ support ((cS .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseOptV e cN cS).eval ρ), P x :=
  supp_caseOptV (fun _ => hN) (fun u _ => hS u)

/-- Support propagation through `bindV c (fun opt => caseOptV (v opt) cN cS)`. -/
theorem supp_bind_caseOptV {c : Comp pqxdhOps I Γ (.opt a)}
    {cN : Comp pqxdhOps I (.opt a :: Γ) t}
    {cS : Var (a :: .opt a :: Γ) a → Comp pqxdhOps I (a :: .opt a :: Γ) t}
    (hN : none ∈ support (c.eval ρ) → ∀ x ∈ support (cN.eval (.cons none ρ)), P x)
    (hS : ∀ u, some u ∈ support (c.eval ρ) →
      ∀ x ∈ support ((cS .zero).eval (.cons u (.cons (some u) ρ))), P x) :
    ∀ x ∈ support ((bindV c fun opt => caseOptV (v opt) cN cS).eval ρ), P x :=
  supp_bindV fun opt hopt =>
    supp_caseOptV
      (fun h => by
        simp only [v, Expr.eval, ext_refl_wk, get_cons_zero] at h
        subst h
        exact hN hopt)
      (fun u h => by
        simp only [v, Expr.eval, ext_refl_wk, get_cons_zero] at h
        subst h
        exact hS u hopt)

/-- Support propagation through `caseSumV`. -/
theorem supp_caseSumV {e : Expr pqxdhOps Γ (.sum a b)}
    {cL : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) t}
    {cR : Var (b :: Γ) b → Comp pqxdhOps I (b :: Γ) t}
    (hL : ∀ u, e.eval ρ = .inl u → ∀ x ∈ support ((cL .zero).eval (.cons u ρ)), P x)
    (hR : ∀ u, e.eval ρ = .inr u → ∀ x ∈ support ((cR .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseSumV e cL cR).eval ρ), P x := by
  intro x hx
  simp only [caseSumV, Comp.eval] at hx
  cases he : e.eval ρ with
  | inl u =>
    rw [he] at hx
    exact hL u he x hx
  | inr u =>
    rw [he] at hx
    exact hR u he x hx

/-- Support propagation through a `checkAuth`-guarded `Comp.ite` wrapper. -/
theorem supp_if_checkAuth (checkAuth : Bool) {cond : Expr pqxdhOps Γ .bool}
    {c₁ c₂ : Comp pqxdhOps I Γ t}
    (h₁ : ∀ x ∈ support (c₁.eval ρ), P x) (h₂ : ∀ x ∈ support (c₂.eval ρ), P x) :
    ∀ x ∈ support (((if checkAuth then fun body => Comp.ite cond c₁ body else id) c₂).eval ρ),
      P x := by
  cases checkAuth
  · exact h₂
  · exact supp_ite_any h₁ h₂

/-- Support propagation through a host-level `if Q then c₁ else c₂`. -/
theorem supp_if_meta {Q : Prop} [Decidable Q] {c₁ c₂ : Comp pqxdhOps I Γ t}
    (h₁ : ∀ x ∈ support (c₁.eval ρ), P x) (h₂ : ∀ x ∈ support (c₂.eval ρ), P x) :
    ∀ x ∈ support ((if Q then c₁ else c₂).eval ρ), P x := by
  split_ifs
  · exact h₁
  · exact h₂

end SuppHelpers

/-- Support propagation through atomic `Comp.bind c (.ret e)` using support membership of `c`. -/
theorem supp_bind_ret_eval_mem {I' : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I' Γ a) (e : Expr pqAtomicOps (a :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop} (h : ∀ u ∈ support (c.eval ρ), P (e.eval (.cons u ρ))) :
    ∀ p ∈ support ((Comp.bind c (.ret e)).eval ρ), P p := by
  intro p hp
  simp only [Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  exact h u hu

/-- Support propagation through atomic `Comp.bind (.ret e) (Comp.bind mid (.ret retE))`. -/
theorem supp_ret_bind_ret_eq {I' : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {mid : Comp pqAtomicOps I' (a :: Γ) b}
    {retE : Expr pqAtomicOps (b :: a :: Γ) c} {ρ : Env Γ} {q : c.denote}
    (hq : q ∈ support ((Comp.bind (.ret e) (Comp.bind mid (.ret retE))).eval ρ))
    {P : c.denote → Prop}
    (hP : ∀ u ∈ support (mid.eval (.cons (e.eval ρ) ρ)),
      P (retE.eval (.cons u (.cons (e.eval ρ) ρ)))) :
    P q := by
  dsimp only [Comp.eval] at hq
  rw [pure_bind, mem_support_bind_iff] at hq
  rcases hq with ⟨u, hu, hEq⟩
  rw [mem_support_pure_iff] at hEq
  exact hEq ▸ hP u hu

section CeGHelpers
variable {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {a b t : PT}

/-- Cross-context congruence for `Comp.ret` over any interface `I`. -/
theorem ceG_ret {e₁ : Expr pqxdhOps Γ₁ t} {e₂ : Expr pqxdhOps Γ₂ t} (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.ret (I := I) e₁).eval ρ₁ = (Comp.ret (I := I) e₂).eval ρ₂ := by
  simp only [Comp.eval, he]

/-- Cross-context congruence for `Comp.bind` over any interface `I`. -/
theorem ceG_bind {c₁ : Comp pqxdhOps I Γ₁ a} {c₂ : Comp pqxdhOps I Γ₂ a}
    {k₁ : Comp pqxdhOps I (a :: Γ₁) t} {k₂ : Comp pqxdhOps I (a :: Γ₂) t}
    (hc : c₁.eval ρ₁ = c₂.eval ρ₂) (hk : ∀ x, k₁.eval (.cons x ρ₁) = k₂.eval (.cons x ρ₂)) :
    (Comp.bind c₁ k₁).eval ρ₁ = (Comp.bind c₂ k₂).eval ρ₂ := by
  simp only [Comp.eval, hc]
  exact bind_congr hk

/-- Cross-context congruence for `Comp.ite` over any interface `I`. -/
theorem ceG_ite {b₁ : Expr pqxdhOps Γ₁ .bool} {b₂ : Expr pqxdhOps Γ₂ .bool}
    {c₁ d₁ : Comp pqxdhOps I Γ₁ t} {c₂ d₂ : Comp pqxdhOps I Γ₂ t}
    (hb : b₁.eval ρ₁ = b₂.eval ρ₂) (hc : c₁.eval ρ₁ = c₂.eval ρ₂) (hd : d₁.eval ρ₁ = d₂.eval ρ₂) :
    (Comp.ite b₁ c₁ d₁).eval ρ₁ = (Comp.ite b₂ c₂ d₂).eval ρ₂ := by
  simp only [Comp.eval, hb, hc, hd]

/-- Cross-context congruence for `Comp.caseOpt` over any interface `I`. -/
theorem ceG_caseOpt {e₁ : Expr pqxdhOps Γ₁ (.opt a)} {e₂ : Expr pqxdhOps Γ₂ (.opt a)}
    {n₁ : Comp pqxdhOps I Γ₁ t} {n₂ : Comp pqxdhOps I Γ₂ t}
    {s₁ : Comp pqxdhOps I (a :: Γ₁) t} {s₂ : Comp pqxdhOps I (a :: Γ₂) t}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) (hn : n₁.eval ρ₁ = n₂.eval ρ₂)
    (hs : ∀ x, s₁.eval (.cons x ρ₁) = s₂.eval (.cons x ρ₂)) :
    (Comp.caseOpt e₁ n₁ s₁).eval ρ₁ = (Comp.caseOpt e₂ n₂ s₂).eval ρ₂ := by
  simp only [Comp.eval, he]
  cases e₂.eval ρ₂ with
  | none => exact hn
  | some x => exact hs x

/-- Cross-context congruence for `Comp.caseSum` over any interface `I`. -/
theorem ceG_caseSum {e₁ : Expr pqxdhOps Γ₁ (.sum a b)} {e₂ : Expr pqxdhOps Γ₂ (.sum a b)}
    {l₁ : Comp pqxdhOps I (a :: Γ₁) t} {l₂ : Comp pqxdhOps I (a :: Γ₂) t}
    {r₁ : Comp pqxdhOps I (b :: Γ₁) t} {r₂ : Comp pqxdhOps I (b :: Γ₂) t}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) (hl : ∀ x, l₁.eval (.cons x ρ₁) = l₂.eval (.cons x ρ₂))
    (hr : ∀ x, r₁.eval (.cons x ρ₁) = r₂.eval (.cons x ρ₂)) :
    (Comp.caseSum e₁ l₁ r₁).eval ρ₁ = (Comp.caseSum e₂ l₂ r₂).eval ρ₂ := by
  simp only [Comp.eval, he]
  cases e₂.eval ρ₂ with
  | inl x => exact hl x
  | inr x => exact hr x

/-- Cross-context congruence for `Comp.query` over any interface `I`. -/
theorem ceG_query {g : I.Tag} {e₁ : Expr pqxdhOps Γ₁ (I.dom g)} {e₂ : Expr pqxdhOps Γ₂ (I.dom g)}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.query (I := I) g e₁).eval ρ₁ = (Comp.query (I := I) g e₂).eval ρ₂ := by
  simp only [Comp.eval]
  rw [he]

/-- Cross-context congruence for `Comp.sample` over any interface `I`. -/
theorem ceG_sample {s : I.smp.Samp} {e₁ : Expr pqxdhOps Γ₁ (I.smp.sDom s)}
    {e₂ : Expr pqxdhOps Γ₂ (I.smp.sDom s)} (he : e₁.eval ρ₁ = e₂.eval ρ₂) :
    (Comp.sample (I := I) s e₁).eval ρ₁ = (Comp.sample (I := I) s e₂).eval ρ₂ := by
  simp only [Comp.eval, he]

/-- Cross-context congruence for `liftPrimComp`. -/
theorem ceG_liftPrimComp {C : ChallengerOracle} {c₁ : Comp pqxdhOps pqPrimIface Γ₁ t}
    {c₂ : Comp pqxdhOps pqPrimIface Γ₂ t} (hc : c₁.eval ρ₁ = c₂.eval ρ₂) :
    (liftPrimComp (C := C) c₁).eval ρ₁ = (liftPrimComp (C := C) c₂).eval ρ₂ := by
  rw [eval_liftPrimComp, eval_liftPrimComp, hc]

/-- Cross-context congruence for host-level `if Q then c₁ else c₂` on computations. -/
theorem ceG_if_meta {Q : Prop} [Decidable Q] {c₁ c₂ : Comp pqxdhOps I Γ₁ t}
    {d₁ d₂ : Comp pqxdhOps I Γ₂ t} (h₁ : c₁.eval ρ₁ = d₁.eval ρ₂) (h₂ : c₂.eval ρ₁ = d₂.eval ρ₂) :
    (if Q then c₁ else c₂).eval ρ₁ = (if Q then d₁ else d₂).eval ρ₂ := by
  split_ifs
  · exact h₁
  · exact h₂

/-- Cross-context congruence for host-level `if Q then e₁ else e₂` on expressions. -/
theorem ee_if_meta {Q : Prop} [Decidable Q] {e₁ e₂ : Expr pqxdhOps Γ₁ a}
    {d₁ d₂ : Expr pqxdhOps Γ₂ a} (h₁ : e₁.eval ρ₁ = d₁.eval ρ₂) (h₂ : e₂.eval ρ₁ = d₂.eval ρ₂) :
    (if Q then e₁ else e₂).eval ρ₁ = (if Q then d₁ else d₂).eval ρ₂ := by
  split_ifs
  · exact h₁
  · exact h₂

end CeGHelpers

section SimMapHelpers
variable {ι₂ : Type} {T₂ : OracleSpec.{0, 0} ι₂} (φ : QueryImpl T (OracleComp T₂))
  {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂} {a b t₁ t₂ : PT} (f : t₂.denote → t₁.denote)

/-- `simulateQ φ` map-refinement rule for `Comp.ret`. -/
theorem simMap_ret {e₁ : Expr pqxdhOps Γ₁ t₁} {e₂ : Expr pqxdhOps Γ₂ t₂}
    (h : e₁.eval ρ₁ = f (e₂.eval ρ₂)) :
    simulateQ φ ((Comp.ret (I := I) e₁).eval ρ₁) =
      f <$> simulateQ φ ((Comp.ret (I := I) e₂).eval ρ₂) := by
  simp only [Comp.eval, simulateQ_pure, map_pure, h]

/-- `simulateQ φ` map-refinement rule for `letV`. -/
theorem simMap_letV {e₁ : Expr pqxdhOps Γ₁ a} {e₂ : Expr pqxdhOps Γ₂ a}
    {k₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) t₁}
    {k₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) t₂} (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ x, simulateQ φ ((k₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ φ ((k₂ .zero).eval (.cons x ρ₂))) :
    simulateQ φ ((letV e₁ k₁).eval ρ₁) = f <$> simulateQ φ ((letV e₂ k₂).eval ρ₂) := by
  rw [eval_letV, eval_letV, he]
  exact hk (e₂.eval ρ₂)

/-- `simulateQ φ` map-refinement rule for `bindV`. -/
theorem simMap_bindV {c₁ : Comp pqxdhOps I Γ₁ a} {c₂ : Comp pqxdhOps I Γ₂ a}
    {k₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) t₁}
    {k₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) t₂}
    (hc : simulateQ φ (c₁.eval ρ₁) = simulateQ φ (c₂.eval ρ₂))
    (hk : ∀ x, simulateQ φ ((k₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ φ ((k₂ .zero).eval (.cons x ρ₂))) :
    simulateQ φ ((bindV c₁ k₁).eval ρ₁) = f <$> simulateQ φ ((bindV c₂ k₂).eval ρ₂) := by
  simp only [bindV, Comp.eval, simulateQ_bind, map_bind, hc]
  exact bind_congr hk

/-- `simulateQ φ` map-refinement rule for `Comp.ite`. -/
theorem simMap_ite {b₁ : Expr pqxdhOps Γ₁ .bool} {b₂ : Expr pqxdhOps Γ₂ .bool}
    {c₁ d₁ : Comp pqxdhOps I Γ₁ t₁} {c₂ d₂ : Comp pqxdhOps I Γ₂ t₂}
    (hb : b₁.eval ρ₁ = b₂.eval ρ₂)
    (hc : simulateQ φ (c₁.eval ρ₁) = f <$> simulateQ φ (c₂.eval ρ₂))
    (hd : simulateQ φ (d₁.eval ρ₁) = f <$> simulateQ φ (d₂.eval ρ₂)) :
    simulateQ φ ((Comp.ite b₁ c₁ d₁).eval ρ₁) = f <$> simulateQ φ ((Comp.ite b₂ c₂ d₂).eval ρ₂) := by
  simp only [Comp.eval, hb]
  split
  · exact hc
  · exact hd

/-- `simulateQ φ` map-refinement rule for `caseOptV`. -/
theorem simMap_caseOptV {e₁ : Expr pqxdhOps Γ₁ (.opt a)} {e₂ : Expr pqxdhOps Γ₂ (.opt a)}
    {n₁ : Comp pqxdhOps I Γ₁ t₁} {n₂ : Comp pqxdhOps I Γ₂ t₂}
    {s₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) t₁}
    {s₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) t₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hn : simulateQ φ (n₁.eval ρ₁) = f <$> simulateQ φ (n₂.eval ρ₂))
    (hs : ∀ x, simulateQ φ ((s₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ φ ((s₂ .zero).eval (.cons x ρ₂))) :
    simulateQ φ ((caseOptV e₁ n₁ s₁).eval ρ₁) = f <$> simulateQ φ ((caseOptV e₂ n₂ s₂).eval ρ₂) := by
  simp only [caseOptV, Comp.eval, he]
  cases e₂.eval ρ₂ with
  | none => exact hn
  | some x => exact hs x

/-- `simulateQ φ` map-refinement rule for `caseSumV`. -/
theorem simMap_caseSumV {e₁ : Expr pqxdhOps Γ₁ (.sum a b)} {e₂ : Expr pqxdhOps Γ₂ (.sum a b)}
    {l₁ : Var (a :: Γ₁) a → Comp pqxdhOps I (a :: Γ₁) t₁}
    {l₂ : Var (a :: Γ₂) a → Comp pqxdhOps I (a :: Γ₂) t₂}
    {r₁ : Var (b :: Γ₁) b → Comp pqxdhOps I (b :: Γ₁) t₁}
    {r₂ : Var (b :: Γ₂) b → Comp pqxdhOps I (b :: Γ₂) t₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hl : ∀ x, simulateQ φ ((l₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ φ ((l₂ .zero).eval (.cons x ρ₂)))
    (hr : ∀ x, simulateQ φ ((r₁ .zero).eval (.cons x ρ₁)) =
      f <$> simulateQ φ ((r₂ .zero).eval (.cons x ρ₂))) :
    simulateQ φ ((caseSumV e₁ l₁ r₁).eval ρ₁) = f <$> simulateQ φ ((caseSumV e₂ l₂ r₂).eval ρ₂) := by
  simp only [caseSumV, Comp.eval, he]
  cases e₂.eval ρ₂ with
  | inl x => exact hl x
  | inr x => exact hr x

end SimMapHelpers

end EvalSupportHelpers

section AutoTactics

open Lean Elab Tactic Meta
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  ce_findM ce_anyM ce_mapM ce_iter ce_consumeFirstM ce_foldM
  ee_pair ee_fst ee_snd ee_inl ee_inr ee_some ee_not ee_len ee_tconst ee_mulK ee_divK ee_modK
  ee_and ee_add ee_sub ee_lt ee_eqN ee_cons ee_take ee_appendL ee_tget ee_ite ee_tset
  ee_caseOpt ee_caseSum ee_letE ee_findB ee_anyB ee_mapB ee_foldrB ee_op)

private meta def ceGCtorTable : List (Name × Name) :=
  [(``ReductionDsl.Comp.ret, ``ceG_ret), (``ReductionDsl.Comp.bind, ``ceG_bind),
   (``ReductionDsl.Comp.ite, ``ceG_ite), (``ReductionDsl.Comp.caseOpt, ``ceG_caseOpt),
   (``ReductionDsl.Comp.caseSum, ``ceG_caseSum), (``ReductionDsl.Comp.query, ``ceG_query),
   (``ReductionDsl.Comp.sample, ``ceG_sample), (``ReductionDsl.Comp.findM, ``ce_findM),
   (``ReductionDsl.Comp.anyM, ``ce_anyM), (``ReductionDsl.Comp.mapM, ``ce_mapM),
   (``ReductionDsl.Comp.iter, ``ce_iter), (``ReductionDsl.Comp.consumeFirstM, ``ce_consumeFirstM),
   (``ReductionDsl.Comp.foldM, ``ce_foldM),
   (``SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, ``ceG_liftPrimComp),
   (``ReductionDsl.Expr.pair, ``ee_pair), (``ReductionDsl.Expr.fst, ``ee_fst),
   (``ReductionDsl.Expr.snd, ``ee_snd), (``ReductionDsl.Expr.inl, ``ee_inl),
   (``ReductionDsl.Expr.inr, ``ee_inr), (``ReductionDsl.Expr.some, ``ee_some),
   (``ReductionDsl.Expr.not, ``ee_not), (``ReductionDsl.Expr.len, ``ee_len),
   (``ReductionDsl.Expr.tconst, ``ee_tconst), (``ReductionDsl.Expr.mulK, ``ee_mulK),
   (``ReductionDsl.Expr.divK, ``ee_divK), (``ReductionDsl.Expr.modK, ``ee_modK),
   (``ReductionDsl.Expr.and, ``ee_and), (``ReductionDsl.Expr.add, ``ee_add),
   (``ReductionDsl.Expr.sub, ``ee_sub), (``ReductionDsl.Expr.lt, ``ee_lt),
   (``ReductionDsl.Expr.eqN, ``ee_eqN), (``ReductionDsl.Expr.cons, ``ee_cons),
   (``ReductionDsl.Expr.take, ``ee_take), (``ReductionDsl.Expr.appendL, ``ee_appendL),
   (``ReductionDsl.Expr.tget, ``ee_tget), (``ReductionDsl.Expr.ite, ``ee_ite),
   (``ReductionDsl.Expr.tset, ``ee_tset), (``ReductionDsl.Expr.caseOpt, ``ee_caseOpt),
   (``ReductionDsl.Expr.caseSum, ``ee_caseSum), (``ReductionDsl.Expr.letE, ``ee_letE),
   (``ReductionDsl.Expr.findB, ``ee_findB), (``ReductionDsl.Expr.anyB, ``ee_anyB),
   (``ReductionDsl.Expr.mapB, ``ee_mapB), (``ReductionDsl.Expr.foldrB, ``ee_foldrB),
   (``ReductionDsl.Expr.op, ``ee_op)]

private meta def ceGClosed : List Name :=
  [``ReductionDsl.Expr.unit, ``ReductionDsl.Expr.bool, ``ReductionDsl.Expr.nat,
   ``ReductionDsl.Expr.none, ``ReductionDsl.Expr.nil]

private meta def ceGAtomHead (lem : Name) : MetaM Name := do
  let ty ← inferType (← mkConstWithFreshMVarLevels lem)
  forallTelescopeReducing ty fun _ b => do
    let some (_, lhs, _) := b.eq? | throwError "ceAutoG: {lem} is not an equation"
    let some n := lhs.appFn!.appArg!.getAppFn.constName? | throwError "ceAutoG: bad atom {lem}"
    return n

private meta def tryM (m : TacticM Unit) : TacticM Bool := do
  try
    m
    return true
  catch _ => return false

private meta def ceGLeaf (g : MVarId) : TacticM Bool := do
  if ← tryM (withReducible g.assumption) then return true
  if ← tryM g.refl then return true
  let saved ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| simp only [v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_succ, get_cons_zero]))
    let mut ok := true
    for g' in (← getUnsolvedGoals) do
      unless (← tryM (withDefault g'.assumption)) || (← tryM g'.refl) do
        ok := false
    if ok then return true
    evalTactic (← `(tactic| simp only [*]))
    if (← getUnsolvedGoals).isEmpty then return true
    saved.restore
  catch _ => saved.restore
  tryM (withDefault g.assumption)

private meta partial def ceGNorm (atoms : List (Name × Name)) (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  match e.getAppFn.constName? with
  | some n =>
    if atoms.any (·.1 == n) then return e
    if n == ``SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp then return e
    if n == ``ite && e.getAppNumArgs == 5 then return e
    if (← Lean.getEnv).isConstructor n then return e
    match ← unfoldDefinition? e with
    | some e' => ceGNorm atoms e'
    | none => return e
  | none => return e

private meta partial def ceGGo (atoms : List (Name × Name)) (g : MVarId) : TacticM (List MVarId) :=
  g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isForall then return ← ceGGo atoms (← g.intro1).2
  if ← tryM (withReducible g.assumption) then return []
  let some (_, lhs, rhs) := t.eq? | return [g]
  let isComp := lhs.getAppFn.constName? == some ``ReductionDsl.Comp.eval
  let isExpr := lhs.getAppFn.constName? == some ``ReductionDsl.Expr.eval
  unless (isComp || isExpr) && lhs.getAppNumArgs ≥ 2 && rhs.getAppNumArgs ≥ 2 do
    return if ← ceGLeaf g then [] else [g]
  let c' ← ceGNorm atoms lhs.appFn!.appArg!
  let c ← ceGNorm atoms rhs.appFn!.appArg!
  let g ← g.replaceTargetDefEq (← mkEq (Lean.mkApp2 lhs.appFn!.appFn! c' lhs.appArg!)
    (Lean.mkApp2 rhs.appFn!.appFn! c rhs.appArg!))
  let some hn := c'.getAppFn.constName? | return if ← ceGLeaf g then [] else [g]
  let lem? : Option Name :=
    (atoms.find? (·.1 == hn)).map (·.2) <|>
    (if hn == ``ite then some (if isComp then ``ceG_if_meta else ``ee_if_meta) else none) <|>
    (ceGCtorTable.find? (·.1 == hn)).map (·.2)
  let some lem := lem? | do
    if ceGClosed.contains hn && (← tryM g.refl) then return []
    return if ← ceGLeaf g then [] else [g]
  let gs ← try g.applyConst lem catch _ => return [g]
  gs.flatMapM fun g' => do if ← g'.isAssigned then return [] else ceGGo atoms g'

/-- Polymorphic cross-context evaluation congruence tactic across any `Iface pqSig T`. -/
elab "ceAutoG" "[" lems:ident,* "]" : tactic => do
  let atoms ← lems.getElems.toList.mapM fun l => do
    let n ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo l
    return (← ceGAtomHead n, n)
  let rest := (← getGoals).drop 1
  setGoals ((← ceGGo atoms (← getMainGoal)) ++ rest)

private meta def tryCloseSuppLeaf (g : MVarId) : TacticM Bool := do
  if ← tryM (do _ ← g.applyConst ``True.intro) then return true
  if ← tryM g.refl then return true
  let saved ← saveState
  try
    let [g1, g2] ← g.applyConst ``And.intro
      | saved.restore
        return false
    g1.refl
    g2.refl
    return true
  catch _ =>
    saved.restore
    return false

private meta partial def suppWalkGo (useLetAny : Bool) (g : MVarId) : TacticM (List MVarId) :=
  g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if !t.isForall then return [g]
  let b := t.bindingBody!
  if !(b.isForall && b.bindingDomain!.isAppOf ``Membership.mem) then
    return ← suppWalkGo useLetAny (← g.intro1).2
  let suppArg := b.bindingDomain!.appFn!.appArg!
  unless suppArg.isAppOf ``support && suppArg.appArg!.isAppOf ``ReductionDsl.Comp.eval do return [g]
  let c ← whnfCore suppArg.appArg!.appFn!.appArg!
  let lemList : List Name := match c.getAppFn.constName? with
    | some ``ite => [``supp_if_checkAuth, ``supp_if_meta]
    | some ``SignalPqxdh.Security.ReductionDsl.AuthPrf.letV =>
      [if useLetAny then ``supp_letV_any else ``supp_letV]
    | some ``SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV => [``supp_bind_any]
    | some ``ReductionDsl.Comp.ite => [``supp_ite_any]
    | some ``SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV => [``supp_caseOptV_any]
    | some ``ReductionDsl.Comp.ret => [``supp_ret]
    | _ => []
  for lem in lemList do
    let saved ← saveState
    let gs? ←
      try some <$> g.applyConst lem
      catch _ =>
        saved.restore
        pure none
    if let some gs := gs? then
      return ← gs.flatMapM fun g' => do
        if ← g'.isAssigned then return []
        if lem == ``supp_ret then return if ← tryCloseSuppLeaf g' then [] else [g']
        suppWalkGo useLetAny g'
  return [g]

/-- Walks support-membership obligations through `letV`/`bindV`/`ite`/`caseOptV`/`checkAuth` and
    closes trivial `Comp.ret` leaves (`trivial`, `rfl`, `⟨rfl, rfl⟩`). -/
elab "supp_walk" : tactic => do
  let rest := (← getGoals).drop 1
  setGoals ((← suppWalkGo false (← getMainGoal)) ++ rest)

/-- Variant of `supp_walk` that abstracts `letV`-bound values via `supp_letV_any`. -/
elab "supp_walk_any" : tactic => do
  let rest := (← getGoals).drop 1
  setGoals ((← suppWalkGo true (← getMainGoal)) ++ rest)

end AutoTactics

/-! ## Section 2: `prepareAuthM5SendHC` Refinement -/

section PrepareSend
attribute [local irreducible]
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eAny
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.buildSecretsE
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.hkdfRoC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.rootRoC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encEC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.encKEM
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesLen
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq
  _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq

theorem prepareAuthM5SendHC_crel (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q
      (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x)
      (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x) := by
  cases checkAuth <;> cases opk <;>
    unfold prepareAuthM5SendHC prepareAuthM5SendKC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true, id]
  all_goals repeat' (first
    | with_reducible exact CRel.refl _
    | exact CRel.atom fun ρ => findHonest_emul S K_on _ _ ρ
    | exact koskBundleOk_crel S K_on _ _
    | exact CRel.atom fun ρ => resolveSigPk_emul S K_on _ _ ρ
    | exact checkBundleProvenanceExact_crel S K_on _ _
    | exact checkBundleSpkHonIdeal_crel S K_on _ _
    | apply CRel.bind
    | apply CRel.ite
    | apply CRel.caseOpt)

theorem prepareAuthM5SendHC_celim (P : Primitives) (checkAuth : Bool) (S : Setup)
    (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P)
      (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x)
      (prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x) := by
  cases checkAuth <;> cases opk <;>
    unfold prepareAuthM5SendHC prepareAuthM5SendKC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true, id]
  all_goals repeat' (first
    | with_reducible exact CElim.refl _
    | with_reducible exact CElim.atom fun ρ => findHonest_elim S K_on P _ _ ρ
    | with_reducible exact koskBundleOk_celim S K_on P _ _
    | with_reducible exact CElim.atom fun ρ => resolveSigPk_elim S K_on P _ _ ρ
    | with_reducible exact checkBundleProvenanceExact_celim S K_on P _ _
    | with_reducible exact checkBundleSpkHonIdeal_celim S K_on P _ _
    | apply CElim.bind
    | apply CElim.ite
    | apply CElim.caseOpt)

end PrepareSend

theorem prepareAuthM5SendHC_emul (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    Emul pow8Q (· = ·)
      ((prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env)
      ((prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env) :=
  (prepareAuthM5SendHC_crel checkAuth S K_on K_ro opk idealFreshAead mst x).eval env

theorem prepareAuthM5SendHC_elim (P : Primitives) (checkAuth : Bool) (S : Setup)
    (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env : Env Δ) :
    simulateQ (primElim0 P)
      ((prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env) =
    simulateQ (primElim0 P)
      ((prepareAuthM5SendKC checkAuth S K_on K_ro opk idealFreshAead mst x).eval env) :=
  (prepareAuthM5SendHC_celim P checkAuth S K_on K_ro opk idealFreshAead mst x).eval env

/-! ## Section 3: `finishAuthM5SendNoPHC`, `finishNonIdealSendHC`, and `finishUnifSendHC` -/

/-- Cross-context evaluation congruence for `finishAuthM5SendNoPE`. -/
theorem finishAuthM5SendNoPE_ce {Δ₁ Δ₂ : List PT} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    {p₁ : Expr pqxdhOps Δ₁ preparedM5SendTy} {p₂ : Expr pqxdhOps Δ₂ preparedM5SendTy}
    {ms₁ ck1₁ : Expr pqxdhOps Δ₁ (B 32)} {ms₂ ck1₂ : Expr pqxdhOps Δ₂ (B 32)}
    {salt₁ : Expr pqxdhOps Δ₁ (.opt (B 32))} {salt₂ : Expr pqxdhOps Δ₂ (.opt (B 32))}
    {pq₁ ct₁ : Expr pqxdhOps Δ₁ (B authMaxWireLen)}
    {pq₂ ct₂ : Expr pqxdhOps Δ₂ (B authMaxWireLen)}
    {mk₁ : Expr pqxdhOps Δ₁ msgKeysTy} {mk₂ : Expr pqxdhOps Δ₂ msgKeysTy}
    {ad₁ : Expr pqxdhOps Δ₁ (B 8318)} {ad₂ : Expr pqxdhOps Δ₂ (B 8318)}
    {mp₁ : Expr pqxdhOps Δ₁ (B authMaxMsgLen)} {mp₂ : Expr pqxdhOps Δ₂ (B authMaxMsgLen)}
    {mst₁ : Expr pqxdhOps Δ₁ authM5StateTy} {mst₂ : Expr pqxdhOps Δ₂ authM5StateTy}
    (h1 : p₁.eval ρ₁ = p₂.eval ρ₂) (h2 : ms₁.eval ρ₁ = ms₂.eval ρ₂)
    (h3 : ck1₁.eval ρ₁ = ck1₂.eval ρ₂) (h4 : salt₁.eval ρ₁ = salt₂.eval ρ₂)
    (h5 : pq₁.eval ρ₁ = pq₂.eval ρ₂) (h6 : mk₁.eval ρ₁ = mk₂.eval ρ₂)
    (h7 : ad₁.eval ρ₁ = ad₂.eval ρ₂) (h8 : ct₁.eval ρ₁ = ct₂.eval ρ₂)
    (h9 : mp₁.eval ρ₁ = mp₂.eval ρ₂) (h10 : mst₁.eval ρ₁ = mst₂.eval ρ₂) :
    (finishAuthM5SendNoPE p₁ ms₁ ck1₁ salt₁ pq₁ mk₁ ad₁ ct₁ mp₁ mst₁).eval ρ₁ =
      (finishAuthM5SendNoPE p₂ ms₂ ck1₂ salt₂ pq₂ mk₂ ad₂ ct₂ mp₂ mst₂).eval ρ₂ := by
  ceAuto []

/-- Cross-context evaluation congruence for `firstMsgADE` without unfolding byte encoders. -/
theorem firstMsgADE_eval_eq {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {ikA₁ ikB₁ eph₁ : Expr pqxdhOps Γ₁ (B 32)} {pq₁ : Expr pqxdhOps Γ₁ (B authMaxWireLen)}
    {ikA₂ ikB₂ eph₂ : Expr pqxdhOps Γ₂ (B 32)} {pq₂ : Expr pqxdhOps Γ₂ (B authMaxWireLen)}
    (h1 : ikA₁.eval ρ₁ = ikA₂.eval ρ₂) (h2 : ikB₁.eval ρ₁ = ikB₂.eval ρ₂)
    (h3 : eph₁.eval ρ₁ = eph₂.eval ρ₂) (h4 : pq₁.eval ρ₁ = pq₂.eval ρ₂) :
    (firstMsgADE ikA₁ ikB₁ eph₁ pq₁).eval ρ₁ =
      (firstMsgADE ikA₂ ikB₂ eph₂ pq₂).eval ρ₂ := by
  let f : (B 32).denote → (B 32).denote → (B 32).denote → (B authMaxWireLen).denote → _ :=
    fun a b e p =>
      (firstMsgADE
        (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero)))
        (.var (.succ (.succ (.succ .zero))))).eval (.cons a (.cons b (.cons e (.cons p .nil))))
  change f (ikA₁.eval ρ₁) (ikB₁.eval ρ₁) (eph₁.eval ρ₁) (pq₁.eval ρ₁) =
    f (ikA₂.eval ρ₂) (ikB₂.eval ρ₂) (eph₂.eval ρ₂) (pq₂.eval ρ₂)
  rw [h1, h2, h3, h4]

/-- Cross-context evaluation congruence for `m5PersistPreparedSendE`. -/
theorem m5PersistPreparedSendE_ce {Δ₁ Δ₂ : List PT} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    {mst₁ : Expr pqxdhOps Δ₁ authM5StateTy} {mst₂ : Expr pqxdhOps Δ₂ authM5StateTy}
    {p₁ : Expr pqxdhOps Δ₁ preparedM5SendTy} {p₂ : Expr pqxdhOps Δ₂ preparedM5SendTy}
    (h1 : mst₁.eval ρ₁ = mst₂.eval ρ₂) (h2 : p₁.eval ρ₁ = p₂.eval ρ₂) :
    (m5PersistPreparedSendE mst₁ p₁).eval ρ₁ = (m5PersistPreparedSendE mst₂ p₂).eval ρ₂ := by
  unfold m5PersistPreparedSendE
  ceAuto []

section FinishSend

private theorem m5IdealS_finishAuthM5SendNoPE {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy) (env : Env Γ) :
    m5IdealS
        ((finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).eval env).2 =
      if (pmsIsIdeal p).eval env then
        (iasMk (pmsSid p) (peIkAPk (pmsUEntry p)) (pkbIkB (pmsBundle p)) (pkbSpkB (pmsBundle p))
          (optSnd (pkbOpkB? (pmsBundle p))) (pmsEkAPk p) (pkbPqspkB (pmsBundle p)) (pmsKemCt p)
          (pmsEphAPk p) spqrSalt? pqMsg ad aeadCt msgPlain (pmsDrKey p) (pmsRk1 p) (pmsCk1_0 p)
          mkSeed ck1_1 mk).eval env :: m5IdealS (mst.eval env)
      else
        m5IdealS (mst.eval env) := by
  simp only [m5IdealS, finishAuthM5SendNoPE, m5Hyb, m5Upd, ahsUpd, ahsMk, ahsIdealSessions,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    pmsSid, pmsUEntry, pmsFlags, pmsIsIdeal, pmsBundle, pmsKeys7, pmsEkAPk, pmsKemCt, pmsEphAPk,
    pmsDrKey, pmsRkCk, pmsRk1, pmsCk1_0,
    peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB, optSnd_eval, iasMk,
    v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]

attribute [local irreducible] finishAuthM5SendNoPE

theorem finishAuthM5SendNoPHC_elim (P : Primitives) {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) (env : Env Γ)
    (hSh : ShElimInv P (sh.eval env) (m5IdealS (mst.eval env))) :
    simulateQ (primElim0 P)
      ((finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).eval env) =
      let rsm := (finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).eval env
      pure (rsm, shOf P (m5IdealS rsm.2)) := by
  have hId := m5IdealS_finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst env
  have hShEq : sh.eval env = shOf P (m5IdealS (mst.eval env)) := hSh
  unfold finishAuthM5SendNoPHC
  unfold_vhelpers
  simp only [Comp.eval, pure_bind, v, Expr.eval, ext_step_wk, ext_refl_wk,
    get_cons_zero, get_cons_succ]
  cases hB : (p.eval env).2.2.2.1.2.1
  · simp only [Expr.eval, hB, Bool.false_eq_true, ↓reduceIte] at hId
    simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, hId, ← hShEq]
    exact congrArg (fun r => pure (r, sh.eval env))
      (finishAuthM5SendNoPE_ce rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · simp only [Expr.eval, hB, ↓reduceIte] at hId
    simp only [↓reduceIte, simulateQ_bind, hId, shOf, List.map_cons, hShEq, p8e, optSnd_eval,
      pmsUEntry, pmsBundle, peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB, Expr.eval,
      get_cons_succ, get_cons_zero]
    rw [pow8_elim', pure_bind, pow8_elim', pure_bind]
    cases (p.eval env).2.2.2.2.1.2.2.2.2.1
    on_goal 1 => simp only [Option.map_none]
    on_goal 2 =>
      simp only [Option.map_some, simulateQ_bind]
      rw [pow8_elim', pure_bind]
    all_goals
      simp only [simulateQ_pure, pure_bind, Expr.eval, get_cons_zero, get_cons_succ]
      exact congrArg (fun r => pure (r, _))
        (finishAuthM5SendNoPE_ce rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem finishAuthM5SendNoPHC_emul {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) (env : Env Γ)
    (hSh : ShEmulInv (sh.eval env) (m5IdealS (mst.eval env))) :
    Emul pow8Q (fun a b => a.1 = b ∧ ShEmulInv a.2 (m5IdealS b.2))
      ((finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).eval env)
      (pure ((finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst).eval env)) := by
  have hId := m5IdealS_finishAuthM5SendNoPE p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst env
  unfold finishAuthM5SendNoPHC
  unfold_vhelpers
  simp only [Comp.eval, pure_bind, v, Expr.eval, ext_step_wk, ext_refl_wk,
    get_cons_zero, get_cons_succ]
  cases hB : (p.eval env).2.2.2.1.2.1
  · simp only [Expr.eval, hB, Bool.false_eq_true, ↓reduceIte] at hId
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Emul.pure ⟨finishAuthM5SendNoPE_ce rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hId ▸ hSh⟩
  · simp only [Expr.eval, hB, ↓reduceIte] at hId
    simp only [↓reduceIte]
    refine Emul.left_bind (skipOnly_pow8' _ _) fun pIk => ?_
    refine Emul.left_bind (skipOnly_pow8' _ _) fun pSpk => ?_
    simp only [pkbOpkB?, Expr.eval, get_cons_succ, get_cons_zero]
    cases hO' : (p.eval env).2.2.2.2.1.2.2.2.2.1
    on_goal 1 => simp only [pure_bind]
    on_goal 2 =>
      simp only [bind_assoc]
      refine Emul.left_bind (skipOnly_pow8' _ _) fun pOpk => ?_
      simp only [pure_bind]
    all_goals
      refine Emul.pure ⟨finishAuthM5SendNoPE_ce rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      rw [hId]
      refine List.Forall₂.cons ⟨?_, ?_⟩ hSh
      · simp only [optSnd_eval, pmsUEntry, pmsBundle, peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?,
          pkbPqspkB, Expr.eval, get_cons_succ, get_cons_zero, hO', Option.map_none, Option.map_some]
      · simp only [optSnd_eval, pkbOpkB?, pmsBundle, Expr.eval, hO', Option.map_none,
          Option.map_some, Option.isSome_none, Option.isSome_some]

end FinishSend

theorem m5IdealS_m5PersistPreparedSendE {Γ : List PT}
    (mst : Expr pqxdhOps Γ authM5StateTy) (p : Expr pqxdhOps Γ preparedM5SendTy) (env : Env Γ) :
    m5IdealS ((m5PersistPreparedSendE mst p).eval env) = m5IdealS (mst.eval env) := rfl

theorem finishNonIdealSendHC_elim (P : Primitives) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ)
    (hSh : ShElimInv P ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    simulateQ (primElim0 P) ((finishNonIdealSendHC p mst sh (Δ := Δ)).eval env) =
      (fun rsm => (rsm, shOf P (m5IdealS rsm.2))) <$>
        simulateQ (primElim0 P) ((finishNonIdealSendKC p mst (Δ := Δ)).eval env) := by
  unfold finishNonIdealSendHC finishNonIdealSendKC
  refine simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_caseOptV (primElim0 P) _ rfl ?_ fun _ =>
    simMap_letV (primElim0 P) _ rfl fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ => ?_
  · refine simMap_ret (primElim0 P) _ (Prod.ext rfl ?_)
    simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE, v, Expr.eval,
      ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
  · rw [finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
    simp only [Comp.eval, simulateQ_pure, map_pure]

theorem finishNonIdealSendHC_emul {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ)
    (hSh : ShEmulInv ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    Emul pow8Q (fun a b => a.1 = b ∧ ShEmulInv a.2 (m5IdealS b.2))
      ((finishNonIdealSendHC p mst sh (Δ := Δ)).eval env)
      ((finishNonIdealSendKC p mst (Δ := Δ)).eval env) := by
  unfold finishNonIdealSendHC finishNonIdealSendKC
  unfold_vhelpers
  simp only [Comp.eval]
  refine (Emul.rfl' _).bind fun _ _ h1 => h1 ▸ ?_
  refine (Emul.rfl' _).bind fun _ _ h2 => h2 ▸ ?_
  refine (Emul.rfl' _).bind fun sp? _ h3 => h3 ▸ ?_
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    exact Emul.pure ⟨rfl, by simpa only [m5IdealS_m5PersistPreparedSendE,
      v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh⟩
  | some sp =>
    simp only [pure_bind]
    refine (Emul.rfl' _).bind fun _ _ h4 => h4 ▸ ?_
    refine (Emul.rfl' _).bind fun _ _ h5 => h5 ▸ ?_
    exact finishAuthM5SendNoPHC_emul _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)

theorem finishUnifSendHC_elim (P : Primitives) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hSh : ShElimInv P ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    simulateQ (primElim0 P) ((finishUnifSendHC p mst nonB2 sh (Δ := Δ)).eval env) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P) ((finishUnifSendKC p mst nonB2 (Δ := Δ)).eval env) := by
  unfold finishUnifSendHC finishUnifSendKC
  refine simMap_letV (primElim0 P) _ rfl fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_bindV (primElim0 P) _ rfl fun _ =>
    simMap_caseOptV (primElim0 P) _ rfl ?_ fun _ =>
    simMap_letV (primElim0 P) _ rfl fun _ =>
    simMap_ite (primElim0 P) _ rfl ?_ ?_
  · refine simMap_ret (primElim0 P) _ (Prod.ext rfl ?_)
    simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE, v, Expr.eval,
      ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh
  on_goal 1 =>
    refine simMap_bindV (primElim0 P) _ rfl fun _ =>
      simMap_bindV (primElim0 P) _ rfl fun _ =>
      simMap_bindV (primElim0 P) _ rfl fun _ =>
      simMap_letV (primElim0 P) _ rfl fun _ => ?_
  on_goal 2 =>
    refine simMap_bindV (primElim0 P) _ rfl fun _ =>
      simMap_bindV (primElim0 P) _ rfl fun _ => ?_
  all_goals
    simp only [bindV, Comp.eval, simulateQ_bind]
    rw [finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
    simp only [pure_bind, simulateQ_pure, map_pure]
    rfl

private theorem emul_bind_pure_right {ι : Type} {S : OracleSpec ι} {Q : ι → Prop}
    {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop}
    {mx : OracleComp S α} {b : β} {f : α → OracleComp S γ} {g : β → OracleComp S δ}
    (h1 : Emul Q R mx (pure b)) (h2 : ∀ a b', R a b' → Emul Q R' (f a) (g b')) :
    Emul Q R' (mx >>= f) (g b) := by
  simpa only [pure_bind] using h1.bind h2

theorem finishUnifSendHC_emul {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (env : Env Δ)
    (hSh : ShEmulInv ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    Emul pow8Q (fun a b => a.1 = b ∧ ShEmulInv a.2 (m5IdealS b.1.2))
      ((finishUnifSendHC p mst nonB2 sh (Δ := Δ)).eval env)
      ((finishUnifSendKC p mst nonB2 (Δ := Δ)).eval env) := by
  unfold finishUnifSendHC finishUnifSendKC
  unfold_vhelpers
  simp only [Comp.eval, pure_bind]
  generalize
    (Expr.ite (pmsIsIdeal (v p)) (v nonB2) (.cons (.fst (pmsDrKey (v p))) (v nonB2))).eval env = nb'
  refine (Emul.rfl' _).bind fun _ _ h1 => h1 ▸ ?_
  refine (Emul.rfl' _).bind fun sp? _ h2 => h2 ▸ ?_
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    exact Emul.pure ⟨rfl, by simpa only [m5IdealS_m5PersistPreparedSendE,
      v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh⟩
  | some sp =>
    dsimp only
    split
    on_goal 1 =>
      refine (Emul.rfl' _).bind fun _ _ h3 => h3 ▸ ?_
    all_goals
      refine (Emul.rfl' _).bind fun _ _ h4 => h4 ▸ ?_
      refine (Emul.rfl' _).bind fun _ _ h5 => h5 ▸ ?_
      refine emul_bind_pure_right (g := fun r => pure (r, nb'))
        (finishAuthM5SendNoPHC_emul _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh))
        fun a b hab => Emul.pure ⟨Prod.ext hab.1 rfl, hab.2⟩

/-! ## Section 4: `prepareAuthM5RecvHC` Refinement -/

set_option maxHeartbeats 600000 in
theorem prepareAuthM5RecvHC_crelP (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (Pre : Env Δ → Prop)
    (hPre : ∀ ρ, Pre ρ → ShEmulInv ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    CRelP pow8Q Pre
      (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh)
      (prepareAuthM5RecvKC checkAuth S K_on opk mst x) := by
  cases checkAuth <;> cases opk <;>
    unfold prepareAuthM5RecvHC prepareAuthM5RecvKC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true, id]
  all_goals repeat' (first
    | exact CRelP.refl _
    | apply CRelP.letRet (t := authHybridStateTy)
    | apply CRelP.bind
    | apply CRelP.ite
    | apply CRelP.caseOpt)
  all_goals
    refine CRelP.atom fun ρ hρ => ?_
    obtain ⟨⟨h0, hhyb⟩, hdec⟩ := hρ
    refine scanSeg_emul _ _ _ _ _ _ _ _ _ _ ρ ?_ (fun _ _ => rfl)
    have h1 := hPre _ h0
    simp only [m5IdealS, v, Expr.eval, ahsIdealSessions,
      ext_step_wk, ext_refl_wk, Env.get_succ, Env.get_zero] at hhyb hdec h1 ⊢
    rw [hdec, hhyb]
    exact h1

set_option maxHeartbeats 600000 in
theorem prepareAuthM5RecvHC_celimP (P : Primitives) (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (Pre : Env Δ → Prop)
    (hPre : ∀ ρ, Pre ρ → ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    CElimP (primElim0 P) Pre
      (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh)
      (prepareAuthM5RecvKC checkAuth S K_on opk mst x) := by
  cases checkAuth <;> cases opk <;>
    unfold prepareAuthM5RecvHC prepareAuthM5RecvKC <;> unfold_vhelpers <;>
    simp only [↓reduceIte, Bool.false_eq_true, id]
  all_goals repeat' (first
    | exact CElimP.refl _
    | apply CElimP.letRet (t := authHybridStateTy)
    | apply CElimP.bind
    | apply CElimP.ite
    | apply CElimP.caseOpt)
  all_goals
    refine CElimP.atom fun ρ hρ => ?_
    obtain ⟨⟨h0, hhyb⟩, hdec⟩ := hρ
    refine scanSeg_elim P _ _ _ _ _ _ _ _ _ _ ρ ?_ (fun _ _ => rfl)
    have h1 := hPre _ h0
    simp only [m5IdealS, v, Expr.eval, ahsIdealSessions,
      ext_step_wk, ext_refl_wk, Env.get_succ, Env.get_zero] at hhyb hdec h1 ⊢
    rw [hdec, hhyb]
    exact h1

theorem prepareAuthM5RecvHC_emul (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ)
    (hSh : ShEmulInv ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    Emul pow8Q (· = ·)
      ((prepareAuthM5RecvHC checkAuth S K_on opk mst x sh).eval env)
      ((prepareAuthM5RecvKC checkAuth S K_on opk mst x).eval env) :=
  (prepareAuthM5RecvHC_crelP checkAuth S K_on opk mst x sh
    (fun ρ => ShEmulInv ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) (fun _ h => h)).eval env hSh

theorem prepareAuthM5RecvHC_elim (P : Primitives) (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (env : Env Δ)
    (hSh : ShElimInv P ((v sh).eval env) (m5IdealS ((v mst).eval env))) :
    simulateQ (primElim0 P)
      ((prepareAuthM5RecvHC checkAuth S K_on opk mst x sh).eval env) =
    simulateQ (primElim0 P)
      ((prepareAuthM5RecvKC checkAuth S K_on opk mst x).eval env) :=
  (prepareAuthM5RecvHC_celimP P checkAuth S K_on opk mst x sh
    (fun ρ => ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) (fun _ h => h)).eval env hSh

/-! ## Section 5: Generic `AuthShadowWrapH`, Base-Arm, Leg-Lift, and `ForgetSim` Combinators -/

section ShadowWrapLift

variable {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}

theorem shadowInitC_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {u σR : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (c : Comp pqAtomicOps I Γ (.prod u σR)) (ρ : Env Γ)
    (hEmpty : ∀ p ∈ support (simulateQ φ (c.eval ρ)), idealS p.2 = []) :
    simulateQ φ ((shadowInitC (sh := shA) c .nil).eval ρ) =
      Prod.map id (fun s => (s, embedVal idealShadowTy (shOf P (idealS s)))) <$>
        simulateQ φ (c.eval ρ) := by
  simp only [shadowInitC, Comp.eval, Expr.eval, Env.get, simulateQ_bind, simulateQ_pure,
    map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  refine bind_congr_support _ _ _ fun p hp => ?_
  rw [hEmpty p hp]
  rfl

/-- `shadowInitC_elim_lift` specialized to `Comp.bind (mapComp tl leg) (.ret postE)` when every
    legacy output `y ∈ support (leg.eval ρL)` produces an empty ideal-session list. -/
theorem shadowInitC_mapComp_empty_elim_lift
    {IL : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift IL A) (hZero : ∀ g, tl.unsupportedW g = 0)
    (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {inpL outL : PT} {u σR : Ty pqAtomicSig}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (leg : Comp pqxdhOps IL [inpL] outL)
    (postE : Expr pqAtomicOps [embedTy outL, embedTy inpL] (.prod u σR))
    (x : (embedTy inpL).denote)
    (hEmpty : ∀ y ∈ support (leg.eval (.cons (projVal inpL x) .nil)),
      idealS (postE.eval (.cons (embedVal outL y) (.cons x .nil))).2 = []) :
    simulateQ φ ((shadowInitC (sh := shA) (Comp.bind (mapComp tl leg) (.ret postE)) .nil).eval
        (.cons x .nil)) =
      Prod.map id (fun s => (s, embedVal idealShadowTy (shOf P (idealS s)))) <$>
        simulateQ φ ((Comp.bind (mapComp tl leg) (.ret postE)).eval (.cons x .nil)) := by
  refine shadowInitC_elim_lift φ P idealS _ (.cons x .nil) fun p hp => ?_
  refine supp_bind_ret_eval_mem (P := fun (p : (Ty.prod u σR).denote) => idealS p.2 = [])
    _ _ _ (fun w hw => ?_) p (mem_support_simulateQ φ _ hp)
  have hEnv : Env.cons x Env.nil = embedEnv (.cons (projVal inpL x) .nil) := by
    simp only [embedEnv, embedVal_projVal]
  rw [hEnv, mapComp_eval tl leg (comp_queries_zero_of_zero hZero leg),
    support_map, Set.mem_image] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  exact hEmpty y hy

theorem shadowFstC_elim_lift (φ : QueryImpl T (OracleComp T))
    {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (σR :: Γ) r) (sR : σR.denote) (shv : sh.denote) (ρ : Env Γ) :
    simulateQ φ ((shadowFstC c).eval (.cons (sR, shv) ρ)) =
      simulateQ φ (c.eval (.cons sR ρ)) := by
  simp only [shadowFstC, Comp.eval, Expr.eval, Env.get, pure_bind]
  rw [compRename_eval c (skipShadowRen (σH := .prod σR sh)) (.cons sR ρ)
    (.cons sR (.cons (sR, shv) ρ)) (fun i => by rcases i with _ | i <;> rfl)]

theorem shadowArmC_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hPres : ∀ p ∈ support (simulateQ φ (arm.eval (.cons xv (.cons sR ρ)))),
      idealS p.2 = idealS sR) :
    simulateQ φ
      ((shadowArmC (sh := shA) arm).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ (arm.eval (.cons xv (.cons sR ρ))) := by
  simp only [shadowArmC, Comp.eval, Expr.eval, Env.get, pure_bind, simulateQ_bind, simulateQ_pure,
    map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  rw [compRename_eval arm (swapShadowRen (σH := .prod σR shA)) (.cons xv (.cons sR ρ))
    (.cons sR (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ)))
    (fun i => by rcases i with _ | _ | i <;> rfl)]
  refine bind_congr_support _ _ _ fun p hp => ?_
  rw [hPres p hp]

/-- Trivial `shadowArmC` lift for a pure state-preserving response `Comp.ret (.pair respE .v1)`. -/
theorem shadowArmC_ret_snd_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (respE : Expr pqAtomicOps (a :: σR :: Γ) r) (xv : a.denote) (sR : σR.denote) (ρ : Env Γ) :
    simulateQ φ
      ((shadowArmC (sh := shA) (Comp.ret (I := I) (.pair respE .v1))).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.ret (I := I) (.pair respE .v1)).eval (.cons xv (.cons sR ρ))) :=
  shadowArmC_elim_lift φ P idealS (.ret (.pair respE .v1)) xv sR ρ fun _ hp => by
    have hp' := mem_support_simulateQ _ _ hp
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hp'
    subst hp'
    rfl

/-- `shadowArmC` lift for any bind-then-return arm `Comp.bind stepC (.ret retE)` whose return
    expression preserves `idealS` on every output in the support of `stepC`. -/
theorem shadowArmC_bind_ret_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a b σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (stepC : Comp pqAtomicOps I (a :: σR :: Γ) b)
    (retE : Expr pqAtomicOps (b :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hStep : ∀ q ∈ support (stepC.eval (.cons xv (.cons sR ρ))),
      idealS (retE.eval (.cons q (.cons xv (.cons sR ρ)))).2 = idealS sR) :
    simulateQ φ
      ((shadowArmC (sh := shA) (Comp.bind stepC (.ret retE))).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind stepC (.ret retE)).eval (.cons xv (.cons sR ρ))) :=
  shadowArmC_elim_lift φ P idealS _ xv sR ρ fun p hp =>
    supp_bind_ret_eval_mem (P := fun (p : (Ty.prod r σR).denote) => idealS p.2 = idealS sR)
      stepC retE (.cons xv (.cons sR ρ)) hStep p (mem_support_simulateQ φ _ hp)

private theorem shPreRen_eval {a σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (a :: σR :: shA :: Γ) r)
    (xv : a.denote) (sR : σR.denote) (shv : shA.denote) (ρ : Env Γ) :
    (compRename (shPreRen (σH := .prod σR shA)) c).eval
        (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ)))) =
      c.eval (.cons xv (.cons sR (.cons shv ρ))) :=
  compRename_eval c (shPreRen (σH := .prod σR shA)) (.cons xv (.cons sR (.cons shv ρ)))
    (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))
    (fun i => by
      rcases i with _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl)

private theorem shPostRen_eval {a σR p q r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (q :: a :: σR :: Γ) r)
    (qv : q.denote) (pv : p.denote) (xv : a.denote) (sR : σR.denote) (shv : shA.denote) (ρ : Env Γ) :
    (compRename (shPostRen (p := p) (σH := .prod σR shA)) c).eval
        (.cons qv (.cons pv (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ)))))) =
      c.eval (.cons qv (.cons xv (.cons sR ρ))) :=
  compRename_eval c (shPostRen (p := p) (σH := .prod σR shA)) (.cons qv (.cons xv (.cons sR ρ)))
    (.cons qv (.cons pv (.cons shv (.cons sR (.cons xv (.cons (sR, shv) ρ))))))
    (fun i => by
      rcases i with _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl)

theorem shadowBindC_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (preH : Comp pqAtomicOps I (a :: σR :: shA :: Γ) (.prod t shA))
    (preO : Comp pqAtomicOps I (a :: σR :: Γ) t)
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (idealT : t.denote → List idealAuthSessionTy.denote)
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hPre : simulateQ φ
        (preH.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR))) ρ)))) =
      (fun u => (u, embedVal idealShadowTy (shOf P (idealT u)))) <$>
        simulateQ φ (preO.eval (.cons xv (.cons sR ρ))))
    (hPost : ∀ u ∈ support (simulateQ φ (preO.eval (.cons xv (.cons sR ρ)))),
      ∀ q ∈ support (simulateQ φ (post.eval (.cons u (.cons xv (.cons sR ρ))))),
        idealS q.2 = idealT u) :
    simulateQ φ
      ((shadowBindC preH post).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind preO post).eval (.cons xv (.cons sR ρ))) := by
  simp only [shadowBindC, Comp.eval, Expr.eval, Env.get, pure_bind, simulateQ_bind, simulateQ_pure,
    map_bind]
  rw [shPreRen_eval, hPre, bind_map_left]
  refine bind_congr_support _ _ _ fun u hu => ?_
  rw [shPostRen_eval]
  simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  refine bind_congr_support _ _ _ fun q hq => ?_
  rw [hPost u hu q hq]

theorem shadowBind2C_elim_lift (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    {a σR t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (idealS : σR.denote → List idealAuthSessionTy.denote)
    (preH : Comp pqAtomicOps I (a :: σR :: shA :: Γ) (.prod t shA))
    (preO : Comp pqAtomicOps I (a :: σR :: Γ) t)
    (post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR))
    (idealT : t.denote → List idealAuthSessionTy.denote)
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hPre : simulateQ φ
        (preH.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR))) ρ)))) =
      (fun u => (u, embedVal idealShadowTy (shOf P (idealT u)))) <$>
        simulateQ φ (preO.eval (.cons xv (.cons sR ρ))))
    (hPost : ∀ u ∈ support (simulateQ φ (preO.eval (.cons xv (.cons sR ρ)))),
      ∀ v₁ ∈ support (simulateQ φ (post1.eval (.cons u (.cons xv (.cons sR ρ))))),
      ∀ q ∈ support (simulateQ φ (post2.eval (.cons v₁ (.cons xv (.cons sR ρ))))),
        idealS q.2 = idealT u) :
    simulateQ φ
      ((shadowBind2C preH post1 post2).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind (Comp.bind preO post1) post2).eval (.cons xv (.cons sR ρ))) := by
  simp only [shadowBind2C, Comp.eval, Expr.eval, Env.get, pure_bind, simulateQ_bind, simulateQ_pure,
    bind_assoc, map_bind]
  rw [shPreRen_eval, hPre, bind_map_left]
  refine bind_congr_support _ _ _ fun u hu => ?_
  rw [shPostRen_eval]
  refine bind_congr_support _ _ _ fun v₁ hv₁ => ?_
  rw [shPostRen_eval]
  simp only [map_eq_bind_pure_comp, Function.comp_def, Prod.map, id_eq]
  refine bind_congr_support _ _ _ fun q hq => ?_
  rw [hPost u hu v₁ hv₁ q hq]

private theorem liftM5Comp1_supp {IL : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift IL A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {a r : PT} (c : Comp pqxdhOps IL [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {u : (embedTy r).denote}
    (hu : u ∈ support ((liftM5Comp1 tl c e).eval ρ)) :
    ∃ res ∈ support (c.eval (.cons (projVal a (e.eval ρ)) .nil)), u = embedVal r res := by
  rw [liftM5Comp1_eval tl hZero, support_map, Set.mem_image] at hu
  obtain ⟨res, hres, rfl⟩ := hu
  exact ⟨res, hres, rfl⟩

private theorem liftM5PrimChal1_supp {C : ChallengerOracle} {A : AtomicIface (PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (hZero : ∀ g, tl.unsupportedW g = 0)
    {a r : PT} (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {u : (embedTy r).denote}
    (hu : u ∈ support ((liftM5PrimChal1 tl c e).eval ρ)) :
    ∃ res ∈ support (c.eval (.cons (projVal a (e.eval ρ)) .nil)), u = embedVal r res := by
  rw [liftM5PrimChal1_eval tl hZero, support_map, Set.mem_image] at hu
  obtain ⟨res, hres, rfl⟩ := hu
  exact ⟨res, mem_support_embedPrim _ hres, rfl⟩

section BaseArmLift
variable (P : Primitives) {arg : PT} {σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
  (idealS : σR.denote → List idealAuthSessionTy.denote)
  (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
    Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
  (getMstE : Expr pqAtomicOps (embedTy arg :: σR :: Γ) authM5AtomicTy)
  {rebuildE : Expr pqAtomicOps (embedTy RSM5 :: embedTy arg :: σR :: Γ) (.prod r σR)}
  (xv : (embedTy arg).denote) (sR : σR.denote) (ρ : Env Γ)
  (hStep : ∀ (mv : authM5StateTy.denote) (a : arg.denote),
    ∀ res ∈ support ((step (Δ := [arg, authM5StateTy, .prod authM5StateTy arg])
        (.zero : Var [authM5StateTy, .prod authM5StateTy arg] _)
        (.zero : Var [arg, authM5StateTy, .prod authM5StateTy arg] _)).eval
      (.cons a (.cons mv (.cons (mv, a) .nil)))),
      m5IdealS res.2 = m5IdealS mv)
  (hGet : m5AtomicIdealS (getMstE.eval (.cons xv (.cons sR ρ))) = idealS sR)
  (hReb : ∀ u : (embedTy RSM5).denote,
    idealS (rebuildE.eval (.cons u (.cons xv (.cons sR ρ)))).2 = m5AtomicIdealS u.2)

include hStep hGet hReb

private theorem m5BaseArm_shadow_elim_lift (φ : QueryImpl T (OracleComp T))
    {armPre : Comp pqAtomicOps I (embedTy arg :: σR :: Γ) (embedTy RSM5)}
    (hLift : ∀ u ∈ support (armPre.eval (.cons xv (.cons sR ρ))),
      ∃ res ∈ support ((letV (.fst (.var .zero)) fun mst =>
        letV (.snd (.var (.succ .zero))) fun x => step mst x).eval
          (.cons (projVal (.prod authM5StateTy arg)
            (getMstE.eval (.cons xv (.cons sR ρ)), xv)) .nil)),
        u = embedVal RSM5 res) :
    simulateQ φ
      ((shadowArmC (sh := shA) (Comp.bind armPre (.ret rebuildE))).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind armPre (.ret rebuildE)).eval (.cons xv (.cons sR ρ))) :=
  shadowArmC_bind_ret_elim_lift φ P idealS armPre rebuildE xv sR ρ fun u hu => by
    obtain ⟨res, hres, rfl⟩ := hLift u hu
    dsimp only [letV, letC, Comp.eval,
      Expr.eval, Env.get] at hres
    rw [pure_bind, pure_bind, projVal_pair] at hres
    rw [hReb, m5AtomicIdealS, embedVal_rsm5_snd, projVal_embedVal_m5]
    exact (hStep _ _ res hres).trans hGet

/-- `shadowArmC` lift for an M5 base arm lifted directly through `liftM5Comp1 tlAuthPrim`. -/
theorem m5BaseArm_comp1_shadow_elim_lift :
    simulateQ (primElim0 P)
      ((shadowArmC (sh := shA) (Comp.bind
          (liftM5Comp1 tlAuthPrim
            (letV (.fst (.var .zero)) fun mst =>
             letV (.snd (.var (.succ .zero))) fun x => step mst x)
            (.pair getMstE .v0))
          (.ret rebuildE))).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ (primElim0 P) ((Comp.bind
          (liftM5Comp1 tlAuthPrim
            (letV (.fst (.var .zero)) fun mst =>
             letV (.snd (.var (.succ .zero))) fun x => step mst x)
            (.pair getMstE .v0))
          (.ret rebuildE)).eval (.cons xv (.cons sR ρ))) :=
  m5BaseArm_shadow_elim_lift P idealS step getMstE xv sR ρ hStep hGet hReb (primElim0 P)
    fun _ hu => by
      simpa only [Expr.eval, Expr.v0, Env.get] using
        liftM5Comp1_supp tlAuthPrim tlAuthPrim_unsup _ _ _ hu

/-- `shadowArmC` lift for an M5 base arm lifted into a challenger oracle via `liftM5PrimChal1 tl`. -/
theorem m5BaseArm_primChal1_shadow_elim_lift {C : ChallengerOracle}
    {A : AtomicIface (PrimBaseSpec + C.spec)}
    (tl : TagLift (pqChalIface C) A) (hZero : ∀ g, tl.unsupportedW g = 0)
    (φ : QueryImpl (PrimBaseSpec + C.spec) (OracleComp (PrimBaseSpec + C.spec))) :
    simulateQ φ
      ((shadowArmC (sh := shA) (Comp.bind
          (liftM5PrimChal1 tl
            (letV (.fst (.var .zero)) fun mst =>
             letV (.snd (.var (.succ .zero))) fun x => step mst x)
            (.pair getMstE .v0))
          (.ret rebuildE))).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind
          (liftM5PrimChal1 tl
            (letV (.fst (.var .zero)) fun mst =>
             letV (.snd (.var (.succ .zero))) fun x => step mst x)
            (.pair getMstE .v0))
          (.ret rebuildE)).eval (.cons xv (.cons sR ρ))) :=
  m5BaseArm_shadow_elim_lift P idealS step getMstE xv sR ρ hStep hGet hReb φ
    fun _ hu => by
      simpa only [Expr.eval, Expr.v0, Env.get] using
        liftM5PrimChal1_supp tl hZero _ _ _ hu

end BaseArmLift

section ShadowBindLift
variable {IL : Iface pqSig T} {A : AtomicIface T}
  (tl : TagLift IL A) (hZero : ∀ g, tl.unsupportedW g = 0)
  (φ : QueryImpl T (OracleComp T)) (P : Primitives)
  {a σR r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {argL resL : PT}
  (idealS : σR.denote → List idealAuthSessionTy.denote)

include hZero

/-- Generic `shadowBindC` lift when `preH` / `preO` are `liftM5Comp1 tl` images of a legacy leg
    returning an updated `idealShadowTy`. -/
theorem shadowBindC_liftM5Comp1_elim
    {legH : Comp pqxdhOps IL [.prod argL idealShadowTy] (.prod resL idealShadowTy)}
    {legO : Comp pqxdhOps IL [argL] resL}
    {argE : Expr pqAtomicOps (a :: σR :: Γ) (embedTy argL)}
    {argEH : Expr pqAtomicOps (a :: σR :: shA :: Γ) (embedTy argL)}
    {post : Comp pqAtomicOps A.toIface (embedTy resL :: a :: σR :: Γ) (.prod r σR)}
    (outMst : resL.denote → authM5StateTy.denote)
    (outAtomMst : (embedTy resL).denote → authM5AtomicTy.denote)
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hArg : argEH.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      argE.eval (.cons xv (.cons sR ρ)))
    (hOut : ∀ res, m5AtomicIdealS (outAtomMst (embedVal resL res)) = m5IdealS (outMst res))
    (hLeg : simulateQ φ
        (legH.eval (.cons (projVal argL (argE.eval (.cons xv (.cons sR ρ))), shOf P (idealS sR)) .nil)) =
      (fun res => (res, shOf P (m5IdealS (outMst res)))) <$>
        simulateQ φ (legO.eval (.cons (projVal argL (argE.eval (.cons xv (.cons sR ρ)))) .nil)))
    (hPost : ∀ u ∈ support (simulateQ φ ((liftM5Comp1 tl legO argE).eval (.cons xv (.cons sR ρ)))),
      ∀ q ∈ support (simulateQ φ (post.eval (.cons u (.cons xv (.cons sR ρ))))),
        idealS q.2 = m5AtomicIdealS (outAtomMst u)) :
    simulateQ φ
      ((shadowBindC (liftM5Comp1 tl legH (.pair argEH .v2)) post).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind (liftM5Comp1 tl legO argE) post).eval (.cons xv (.cons sR ρ))) := by
  refine shadowBindC_elim_lift φ P idealS _ _ post (fun u => m5AtomicIdealS (outAtomMst u))
    xv sR ρ ?_ hPost
  rw [liftM5Comp1_eval tl hZero, liftM5Comp1_eval tl hZero, simulateQ_map, simulateQ_map]
  simp only [Expr.eval, Expr.v2, Env.get, hArg, projVal_pair, projVal_embedVal]
  rw [hLeg, Functor.map_map, Functor.map_map]
  refine congrArg (fun f => f <$> _) (funext fun res => ?_)
  exact Prod.ext rfl (congrArg (fun l => embedVal idealShadowTy (shOf P l)) (hOut res).symm)

/-- Generic `shadowBindC` lift when `preH` binds a shadow-preserving `liftM5Comp1 tl legH` and
    re-attaches the incoming shadow `.v3`. -/
theorem shadowBindC_liftM5Comp1_presSh_elim
    {legH : Comp pqxdhOps IL [.prod argL idealShadowTy] resL}
    {legO : Comp pqxdhOps IL [argL] resL}
    {argE : Expr pqAtomicOps (a :: σR :: Γ) (embedTy argL)}
    {argEH : Expr pqAtomicOps (a :: σR :: shA :: Γ) (embedTy argL)}
    {post : Comp pqAtomicOps A.toIface (embedTy resL :: a :: σR :: Γ) (.prod r σR)}
    (outMst : resL.denote → authM5StateTy.denote)
    (outAtomMst : (embedTy resL).denote → authM5AtomicTy.denote)
    (xv : a.denote) (sR : σR.denote) (ρ : Env Γ)
    (hArg : argEH.eval (.cons xv (.cons sR (.cons (embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      argE.eval (.cons xv (.cons sR ρ)))
    (hOut : ∀ res, m5AtomicIdealS (outAtomMst (embedVal resL res)) = m5IdealS (outMst res))
    (hLeg : simulateQ φ
        (legH.eval (.cons (projVal argL (argE.eval (.cons xv (.cons sR ρ))), shOf P (idealS sR)) .nil)) =
      simulateQ φ (legO.eval (.cons (projVal argL (argE.eval (.cons xv (.cons sR ρ)))) .nil)))
    (hPres : ∀ res ∈ support (legO.eval (.cons (projVal argL (argE.eval (.cons xv (.cons sR ρ)))) .nil)),
      m5IdealS (outMst res) = idealS sR)
    (hPost : ∀ u ∈ support (simulateQ φ ((liftM5Comp1 tl legO argE).eval (.cons xv (.cons sR ρ)))),
      ∀ q ∈ support (simulateQ φ (post.eval (.cons u (.cons xv (.cons sR ρ))))),
        idealS q.2 = m5AtomicIdealS (outAtomMst u)) :
    simulateQ φ
      ((shadowBindC (Comp.bind (liftM5Comp1 tl legH (.pair argEH .v2)) (.ret (.pair .v0 .v3))) post).eval
        (.cons xv (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR))) ρ))) =
      Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
        simulateQ φ ((Comp.bind (liftM5Comp1 tl legO argE) post).eval (.cons xv (.cons sR ρ))) := by
  refine shadowBindC_elim_lift φ P idealS _ _ post (fun u => m5AtomicIdealS (outAtomMst u))
    xv sR ρ ?_ hPost
  simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v2, Expr.v3,
    simulateQ_bind, simulateQ_pure]
  rw [liftM5Comp1_eval tl hZero, liftM5Comp1_eval tl hZero, simulateQ_map, simulateQ_map,
    bind_map_left, Functor.map_map]
  simp only [Expr.eval, Env.get, hArg, projVal_pair, projVal_embedVal]
  rw [hLeg, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun res hres => ?_
  have hId := hPres res (mem_support_simulateQ φ _ hres)
  simp only [Function.comp_apply]
  rw [hOut res, hId]

end ShadowBindLift

private theorem forgetSimStep_of_map {α σ : Type} (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    (idealS : σ → List idealAuthSessionTy.denote) {cH : OracleComp T (α × σ × shA.denote)}
    {cO : OracleComp T (α × σ)}
    (h : simulateQ φ cH = Prod.map id (fun s => (s, embedVal idealShadowTy (shOf P (idealS s)))) <$>
      simulateQ φ cO) :
    simulateQ φ (Prod.map id Prod.fst <$> cH) = simulateQ φ cO ∧
      ∀ p ∈ support (simulateQ φ cH), p.2.2 = embedVal idealShadowTy (shOf P (idealS p.2.1)) :=
  ⟨by
     rw [simulateQ_map, h, Functor.map_map]
     simp [Prod.map],
   fun _ hp => by
     rw [h, support_map] at hp
     rcases hp with ⟨_, _, rfl⟩
     rfl⟩

/-- Build a `ForgetSimUnderPhi` witness for a hoisted shadow-extended `CostedReduction` whose
    `init` is `shadowInitC (Comp.bind (mapComp tl leg) (.ret postE)) .nil` and whose `finish` is
    `shadowFstC finish`. -/
theorem mkShadowForgetSimPhi {IL : Iface pqSig T} {A : AtomicIface T}
    {S : Setup} {σ aIn aOut out : Ty pqAtomicSig} {inpL outL : PT}
    (tl : TagLift IL A) (hZero : ∀ g, tl.unsupportedW g = 0)
    (φ : QueryImpl T (OracleComp T)) (P : Primitives)
    (idealS : σ.denote → List idealAuthSessionTy.denote)
    (leg : Comp pqxdhOps IL [inpL] outL)
    {postE : Expr pqAtomicOps [embedTy outL, embedTy inpL] (.prod aIn σ)}
    {handleH : Comp pqAtomicOps A.toIface [.prod σ shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod σ shA))}
    {handle : Comp pqAtomicOps A.toIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {finish : Comp pqAtomicOps A.toIface [σ, aOut] out}
    (x : (embedTy inpL).denote)
    (hEmpty : ∀ y ∈ support (leg.eval (.cons (projVal inpL x) .nil)),
      idealS (postE.eval (.cons (embedVal outL y) (.cons x .nil))).2 = [])
    (hHandle : ∀ sR t,
      simulateQ φ (handleH.eval (.cons (sR, embedVal idealShadowTy (shOf P (idealS sR)))
          (.cons ((authCodec S).qenc t) .nil))) =
        Prod.map id (fun s' => (s', embedVal idealShadowTy (shOf P (idealS s')))) <$>
          simulateQ φ (handle.eval (.cons sR (.cons ((authCodec S).qenc t) .nil)))) :
    ForgetSimUnderPhi φ
      ({ σ := .prod σ shA,
         init := shadowInitC (sh := shA) (Comp.bind (mapComp tl leg) (.ret postE)) .nil,
         handle := handleH, finish := shadowFstC finish } :
        CostedReduction pqAtomicOps A.toIface (authSpec S) (authCodec S) (embedTy inpL) aIn aOut out)
      ({ σ := σ, init := Comp.bind (mapComp tl leg) (.ret postE),
         handle := handle, finish := finish } :
        CostedReduction pqAtomicOps A.toIface (authSpec S) (authCodec S) (embedTy inpL) aIn aOut out)
      Prod.fst (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ s => s.2 = embedVal idealShadowTy (shOf P (idealS s.1))) where
  hInit := forgetSimStep_of_map φ P idealS
    (shadowInitC_mapComp_empty_elim_lift tl hZero φ P idealS leg postE x hEmpty)
  hHandle _ s t _ _ hInv := by
    rcases s with ⟨sR, sh⟩
    dsimp only at hInv
    subst hInv
    exact forgetSimStep_of_map φ P idealS (hHandle sR t)
  hFinish _ s bv _ _ := shadowFstC_elim_lift φ finish s.1 s.2 (.cons bv .nil)

end ShadowWrapLift

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine
