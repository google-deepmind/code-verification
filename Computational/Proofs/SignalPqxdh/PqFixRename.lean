/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import

/-!
# Renaming invariance of `allOpsE`

**Checked by Lean.** Context renaming (`exprRename` / `compRename`) does not change which operator
nodes occur in a term, so `Expr.allOpsE` / `Comp.allOpsE` are preserved by renaming for every
argument predicate that is itself invariant under renaming of the operand (`RenameInv`). The PQXDH
predicate `pqFixOkE` only inspects the operand's head constructor, so it is `RenameInv`.

These rewrite lemmas let the `allOpsE pqFixOkE` side conditions of the per-query-kind reductions
be discharged arm-by-arm, without normalising the weakened (`compRename`) dispatcher arms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.PqFixRename

open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface pqAtomicSig pqAtomicOps)
open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE pqNatArgBound pqIsBytes16)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename compRename liftRen)

/-- An argument predicate is invariant under renaming of the operand's context. -/
@[expose] def RenameInv {S : Sig} {O : Ops S} (pe : OpArgPred O) : Prop :=
  ∀ {Γ Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (o : O.Op) (a : Expr O Γ (O.dom o)),
    pe o (exprRename ξ a) = pe o a

theorem exprRename_allOpsE {S : Sig} {O : Ops S} {pe : OpArgPred O} (hpe : RenameInv pe)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) :
    (exprRename ξ e).allOpsE pe = e.allOpsE pe := by
  induction e generalizing Δ with
  | op o a ih => simp only [exprRename, Expr.allOpsE, ih, hpe ξ o a]
  | _ => simp [exprRename, Expr.allOpsE, *]

theorem compRename_allOpsE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {pe : OpArgPred O} (hpe : RenameInv pe)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) :
    (compRename ξ c).allOpsE pe = c.allOpsE pe := by
  induction c generalizing Δ <;> simp [compRename, Comp.allOpsE, exprRename_allOpsE hpe, *]

theorem pqNatArgBound_exprRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (a : Expr pqAtomicOps Γ t) :
    pqNatArgBound (exprRename ξ a) = pqNatArgBound a := by
  cases a <;> rfl

theorem pqIsBytes16_exprRename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (a : Expr pqAtomicOps Γ t) :
    pqIsBytes16 (exprRename ξ a) = pqIsBytes16 a := by
  cases a <;> rfl

theorem pqFixOkE_renameInv : RenameInv pqFixOkE := by
  intro Γ Δ ξ o a
  cases o <;> simp only [pqFixOkE, pqNatArgBound_exprRename, pqIsBytes16_exprRename]

/-- `compRename` specialisation at `pqFixOkE`. -/
theorem compRename_allOpsE_pqFixOkE {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (c : Comp pqAtomicOps I Γ t) :
    (compRename ξ c).allOpsE pqFixOkE = c.allOpsE pqFixOkE :=
  compRename_allOpsE pqFixOkE_renameInv ξ c

/-- `exprRename` specialisation at `pqFixOkE`. -/
theorem exprRename_allOpsE_pqFixOkE {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    (exprRename ξ e).allOpsE pqFixOkE = e.allOpsE pqFixOkE :=
  exprRename_allOpsE pqFixOkE_renameInv ξ e

end Computational.Proofs.SignalPqxdh.PqFixRename
