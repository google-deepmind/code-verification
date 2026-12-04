/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV

/-!
# `ρ`-dependent abstract environments for `KEOK.pure_aExpr_cost` (ADV for `#66`)

Untrusted, proofs only.

`KEOK.pure_aExpr_cost` (`HaltedKindSimExpr`) takes one fixed abstract environment `ε : AEnv Γ`,
which then has to bound every slot of `Γ`, including slots the expression never reads. This file
adds two pieces:
* `shpOf` / `aenvOf`: the exact shape of a concrete (table-free) value / environment, with
  `sat_shpOf` / `envSat_aenvOf`;
* `KEOK.pure_aExpr_cost_dep`: the same combinator, but with `ε : Env Γ → AEnv Γ`.

Unread slots can then take `shpOf` of their own value, while read slots get fixed symbolic
shapes. After `simp [aExpr]` the result no longer mentions the `ρ`-dependent shapes.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Sig Ty Env Expr atomicE2EOps atomicPureOps atomicSig)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (exprWork_le_opCharge)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp aExpr aExpr_sound
  sat_max_left sat_max_right)
open Computational.Proofs.WordRAM.Form1.ByteRange (aExpr_calls)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr
  rkPureOpW rkPureOpW_le_of_gate)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.pure
  opCharge_le_mul_cost pureifyExpr_cost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw
  compPureGateHooks compPureGateHooks_sound)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)

/-! ## Exact shapes of concrete values -/

section ShpOf

variable {S₀ : Sig} (enc : (b : S₀.Base) → S₀.den b → List Bool)

/-- `t` contains no `.tbl` node (tables have no finite exact shape). -/
@[expose] def noTbl : Ty S₀ → Bool
  | .base _ => true
  | .unit => true
  | .bool => true
  | .nat => true
  | .opt t => noTbl t
  | .list t => noTbl t
  | .prod t u => noTbl t && noTbl u
  | .sum t u => noTbl t && noTbl u
  | .tbl _ => false

/-- Exact shape of a concrete value (tables collapse to `Shp.zero`). -/
@[expose] def shpOf : (t : Ty S₀) → t.denote → Shp t
  | .base b, v => (S₀.sz b v, (enc b v).length)
  | .unit, _ => ()
  | .bool, _ => ()
  | .nat, n => (n : ℕ)
  | .opt t, none => Shp.zero t
  | .opt t, some a => shpOf t a
  | .prod t u, v => (shpOf t v.1, shpOf u v.2)
  | .sum t u, .inl a => (shpOf t a, Shp.zero u)
  | .sum t u, .inr c => (Shp.zero t, shpOf u c)
  | .list t, l => (l.length, l.foldr (fun x acc => Shp.max t (shpOf t x) acc) (Shp.zero t))
  | .tbl t, _ => Shp.zero t

theorem sat_shpOf : ∀ (t : Ty S₀) (v : t.denote), noTbl t = true → Sat enc t (shpOf enc t v) v
  | .base _, _, _ => ⟨le_rfl, le_rfl⟩
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, n, _ => le_refl (n : ℕ)
  | .opt _, none, _ => trivial
  | .opt t, some a, h => sat_shpOf t a h
  | .prod t u, v, h => by
      simp only [noTbl, Bool.and_eq_true] at h
      exact ⟨sat_shpOf t v.1 h.1, sat_shpOf u v.2 h.2⟩
  | .sum t _, .inl a, h => by
      simp only [noTbl, Bool.and_eq_true] at h
      exact sat_shpOf t a h.1
  | .sum _ u, .inr c, h => by
      simp only [noTbl, Bool.and_eq_true] at h
      exact sat_shpOf u c h.2
  | .list t, l, h => by
      have ht : noTbl t = true := h
      refine ⟨le_rfl, ?_⟩
      show ∀ x ∈ l, Sat enc t (l.foldr (fun x acc => Shp.max t (shpOf enc t x) acc) (Shp.zero t)) x
      induction l with
      | nil => intro x hx; exact absurd hx List.not_mem_nil
      | cons y ys ih =>
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact sat_max_left enc t _ _ _ (sat_shpOf t x ht)
          · exact sat_max_right enc t _ _ _ (ih x hx)
  | .tbl _, _, h => absurd h (by simp [noTbl])

/-- Exact abstract environment of a concrete environment. -/
@[expose] def aenvOf : {Γ : List (Ty S₀)} → Env Γ → AEnv Γ
  | [], .nil => .nil
  | t :: _, .cons v ρ => .cons (shpOf enc t v) (aenvOf ρ)

theorem envSat_aenvOf : ∀ {Γ : List (Ty S₀)} (ρ : Env Γ), Γ.all noTbl = true →
    EnvSat enc (aenvOf enc ρ) ρ
  | [], .nil, _ => trivial
  | t :: _, .cons v ρ, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact ⟨sat_shpOf enc t v h.1, envSat_aenvOf ρ h.2⟩

end ShpOf

/-! ## `ρ`-dependent `KEOK.pure_aExpr_cost` -/

/-- **`KEOK.pure_aExpr_cost` with a `ρ`-dependent abstract environment.** Same obligations as
`KEOK.pure_aExpr_cost`, except that `ε`, `hok` and `hpost` may depend on `ρ` (under `P ρ`). The
static cost obligations `hcw` and `hcost` stay `ρ`-independent. -/
theorem KEOK.pure_aExpr_cost_dep {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (L G Nb K C : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ε : Env Γ → AEnv Γ)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hpure : ExprOps IsPureE2EOp e)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (pureifyExpr e hpure)).2)
    (hcw : ExprOps
      (fun o => compPureCw ℓ Pt L G Nb K o ≤ C * (atomicPureOps ℓ Pt).cost o)
      (pureifyExpr e hpure))
    (hcost : C * e.cost ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) t
        (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (pureifyExpr e hpure)).1
        (e.eval ρ) →
      Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have hHg := compPureGateHooks_sound w L G Nb K H hH
  refine KEOK.pure e hpure
    (fun ρ hp hρ => (aExpr_sound w (aEnc ℓ Pt) _ hHg (pureifyExpr e hpure) (ε ρ) ρ
      (henv ρ hp hρ) (hok ρ hp hρ)).1)
    (fun ρ hp hρ => by
      have hs := (aExpr_sound w (aEnc ℓ Pt) _ hHg (pureifyExpr e hpure) (ε ρ) ρ
        (henv ρ hp hρ) (hok ρ hp hρ)).2
      rw [HaltedKindSimBase.pureifyExpr_eval] at hs
      exact hpost ρ hp hρ hs)
    (fun ρ hp hρ => by
      have hcalls := aExpr_calls w (aEnc ℓ Pt) _ hHg
        (fun o x => rkPureOpW ℓ Pt w o x ≤ compPureCw ℓ Pt L G Nb K o)
        (fun o s x hx hfit => rkPureOpW_le_of_gate hWin L G Nb K H hH o s x hx hfit)
        (pureifyExpr e hpure) (ε ρ) ρ (henv ρ hp hρ) (hok ρ hp hρ)
      calc exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hpure) ρ
          ≤ Computational.Proofs.ReductionDsl.CostAlg.CompSitesV.opCharge
              (compPureCw ℓ Pt L G Nb K) (pureifyExpr e hpure) :=
            exprWork_le_opCharge (pureifyExpr e hpure) ρ hcalls
        _ ≤ C * (pureifyExpr e hpure).cost := opCharge_le_mul_cost _ C _ hcw
        _ = C * e.cost := by rw [pureifyExpr_cost]
        _ ≤ B := hcost)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
