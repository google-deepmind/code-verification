/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeCut  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK  -- proof-setup: allow-public-import

/-!
# `SOK` dispatch over the 12-way Auth query

Untrusted. The `SOK` counterpart of the 12-way `dispatchAuthQ` rule: each arm sees the matching
projection of the query shape. `dispatchAuthQ` weakens arm `i` by the let-bound lift `wk s(i-1)`
(arm 12 shares `wk s10` with arm 11). Each arm is transported with `sok_rename`, the renaming
read off the goal; its environment side condition is `envLift` of an `envDrop` chain.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeDispatchAuthS

open Computational.Proofs.WordRAM.Compile.NatRange (AEnv aExpr EnvSat OpHooks Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_rename sok_caseSum)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open _root_.SignalPqxdh.Costed (pqAtomicOps)
open _root_.ReductionDsl (Ty Comp Expr Env Iface Var pqAtomicSig)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ authQueryAtomicTy)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
  {w : Nat} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {A : AnsPred I}

/-- Identity base of an `envDrop` chain. -/
theorem envDrop_id {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ} :
    ∀ ρ' : Env Γ, EnvSat enc ε ρ' →
      ∃ ρ : Env Γ, EnvSat enc ε ρ ∧ ∀ {a} (v : Var Γ a), ρ'.get ((fun {_} v => v) v) = ρ.get v :=
  fun ρ' h => ⟨ρ', h, fun _ => rfl⟩

/-- One more dropped binder in an `envDrop` chain. -/
theorem envDrop_succ {Γ Δ : List (Ty pqAtomicSig)} {Y : Ty pqAtomicSig} {y : Shp Y}
    {ε : AEnv Γ} {ε' : AEnv Δ} {s : ∀ {a}, Var Γ a → Var Δ a}
    (hs : ∀ ρ' : Env Δ, EnvSat enc ε' ρ' →
      ∃ ρ : Env Γ, EnvSat enc ε ρ ∧ ∀ {a} (v : Var Γ a), ρ'.get (s v) = ρ.get v) :
    ∀ ρ' : Env (Y :: Δ), EnvSat enc (.cons y ε') ρ' →
      ∃ ρ : Env Γ, EnvSat enc ε ρ ∧ ∀ {a} (v : Var Γ a), ρ'.get (Var.succ (s v)) = ρ.get v :=
  fun ρ' h => match ρ', h with
    | .cons _ ρ'', h2 =>
      have h3 : EnvSat enc ε' ρ'' := h2.2
      match hs ρ'' h3 with
      | ⟨ρ, hρ, hg⟩ => ⟨ρ, hρ, fun v => hg v⟩

/-- Lift an `envDrop` side condition under the arm binder, for any renaming `ξ` acting as
`zero ↦ zero`, `succ v ↦ succ (s v)`. -/
theorem envLift {Γ Δ : List (Ty pqAtomicSig)} {X : Ty pqAtomicSig} {p : Shp X}
    {ε : AEnv Γ} {ε' : AEnv Δ} {s : ∀ {a}, Var Γ a → Var Δ a}
    (hs : ∀ ρ' : Env Δ, EnvSat enc ε' ρ' →
      ∃ ρ : Env Γ, EnvSat enc ε ρ ∧ ∀ {a} (v : Var Γ a), ρ'.get (s v) = ρ.get v)
    (ξ : ∀ {a}, Var (X :: Γ) a → Var (X :: Δ) a)
    (h0 : ξ Var.zero = Var.zero) (hS : ∀ {a} (v : Var Γ a), ξ (Var.succ v) = Var.succ (s v)) :
    ∀ ρ' : Env (X :: Δ), EnvSat enc (.cons p ε') ρ' →
      ∃ ρ : Env (X :: Γ), EnvSat enc (.cons p ε) ρ ∧ ∀ {a} (v : Var (X :: Γ) a), ρ'.get (ξ v) = ρ.get v :=
  fun ρ' h => match ρ', h with
    | .cons x ρ'', h2 =>
      have h3 : EnvSat enc ε' ρ'' := h2.2
      match hs ρ'' h3 with
      | ⟨ρ, hρ, hg⟩ => ⟨.cons x ρ, show EnvSat enc (.cons p ε) (.cons x ρ) from ⟨h2.1, hρ⟩, fun v => by
          cases v with
          | zero => rw [h0]; rfl
          | succ v => rw [hS]; exact hg v⟩

theorem sok_dispatchAuthQ (H : OpHooks pqAtomicOps) (hH : H.Sound enc)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (ε : AEnv Γ) (qE : Expr pqAtomicOps Γ authQueryAtomicTy) (U : Shp R)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12)
    (hq : (aExpr w H ε qE).2)
    (h1 : SOK w enc A (.cons (aExpr w H ε qE).1.1 ε) c1 U)
    (h2 : SOK w enc A (.cons (aExpr w H ε qE).1.2.1 ε) c2 U)
    (h3 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.1 ε) c3 U)
    (h4 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.1 ε) c4 U)
    (h5 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.1 ε) c5 U)
    (h6 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.1 ε) c6 U)
    (h7 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.1 ε) c7 U)
    (h8 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.1 ε) c8 U)
    (h9 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.1 ε) c9 U)
    (h10 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.1 ε) c10 U)
    (h11 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.1 ε) c11 U)
    (h12 : SOK w enc A (.cons (aExpr w H ε qE).1.2.2.2.2.2.2.2.2.2.2.2 ε) c12 U) :
    SOK w enc A ε (dispatchAuthQ qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) U := by
  unfold dispatchAuthQ
  exact sok_caseSum H hH hq h1
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ envDrop_id) _ rfl (fun _ => rfl)) h2)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ envDrop_id)) _ rfl (fun _ => rfl)) h3)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id))) _ rfl (fun _ => rfl)) h4)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id)))) _ rfl (fun _ => rfl)) h5)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id))))) _ rfl (fun _ => rfl)) h6)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id)))))) _ rfl (fun _ => rfl)) h7)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id))))))) _ rfl (fun _ => rfl)) h8)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id)))))))) _ rfl (fun _ => rfl)) h9)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id))))))))) _ rfl (fun _ => rfl)) h10)
    (sok_caseSum H hH trivial (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id)))))))))) _ rfl (fun _ => rfl)) h11)
    (sok_rename _ (envLift (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ (envDrop_succ envDrop_id)))))))))) _ rfl (fun _ => rfl)) h12)))))))))))

end Computational.Proofs.WordRAM.Compile.NatRangeDispatchAuthS
