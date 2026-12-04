/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compIteChkR`, `exprIteChkR` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqIteNatSafe
-- proof-setup: allow-public-import (`compRename`, `exprRename` in the statements)
public import Computational.Proofs.SignalPqxdh.AtomicLift

/-!
# Generic `compIteChkR` / `exprIteChkR` lemmas (`CompIteChkRLemmas`)

Untrusted, proofs-only, generic in the operator predicates `qa ql`: congruences for `caseSum`,
`bind`, `ite`; invariance under variable renaming (`compIteChkR_rename`), so weakened
(`compRename`) subterms need no kernel re-evaluation. Mirrors `CompIteChkLemmas`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.CompIteChkRLemmas

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface Var)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (exprOpsB)
open Computational.Proofs.WordRAM.Compile.PqIteNatSafe
  (isPath argB valB armOk exprIteChkR compIteChkR varIdx isPathD argBD valBD armOkD compArmChk)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename compRename liftRen)

section

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem exprOpsB_rename' (q : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      exprOpsB q (exprRename ξ e) = exprOpsB q e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, exprOpsB, *]

theorem compIteChkR_caseSum {qa ql : O.Op → Bool} {Γ : List (Ty S)} {a b t : Ty S}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    (he : exprIteChkR qa ql e = true) (hl : compIteChkR qa ql l = true)
    (hr : compIteChkR qa ql r = true) :
    compIteChkR qa ql (.caseSum e l r) = true := by
  simp [compIteChkR, he, hl, hr]

/-- A renaming preserves "de Bruijn index `≥ d`". -/
@[expose] def RenOk (d : ℕ) {Γ Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) : Prop :=
  ∀ {a : Ty S} (v : Var Γ a), (d ≤ varIdx (ξ v) ↔ d ≤ varIdx v)

theorem renOk_zero {Γ Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) : RenOk 0 ξ := by
  intro a v; simp

theorem renOk_lift {d : ℕ} {Γ Δ : List (Ty S)} {u : Ty S} {ξ : ∀ {a}, Var Γ a → Var Δ a}
    (h : RenOk d ξ) : RenOk (d + 1) (liftRen (u := u) ξ) := by
  intro a v
  cases v with
  | zero => simp [liftRen, varIdx]
  | succ v => simpa [liftRen, varIdx] using h v

theorem isPathD_rename (d : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a), RenOk d ξ →
      isPathD d (exprRename ξ e) = isPathD d e := by
  induction e <;> intro Δ ξ h
  case var v => simp only [exprRename, isPathD]; exact decide_eq_decide.mpr (h v)
  case fst ih => simp only [exprRename, isPathD]; exact ih ξ h
  case snd ih => simp only [exprRename, isPathD]; exact ih ξ h
  all_goals rfl

theorem argBD_rename (qa ql : O.Op → Bool) (d : ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a), RenOk d ξ →
      argBD qa ql d (exprRename ξ e) = argBD qa ql d e := by
  induction e <;> intro Δ ξ h
  case op => simp only [exprRename, argBD, isPathD_rename d _ ξ h]
  case pair iha ihb =>
    simp only [exprRename, argBD, isPathD_rename d _ ξ h, iha ξ h, ihb ξ h]
  all_goals rfl

theorem valBD_rename (qa ql : O.Op → Bool) (d : ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (h : RenOk d ξ) :
    valBD qa ql d (exprRename ξ e) = valBD qa ql d e := by
  simp [valBD, isPathD_rename d e ξ h, argBD_rename qa ql d e ξ h]

theorem armOkD_rename (qa ql : O.Op → Bool) (d : ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a), RenOk d ξ →
      armOkD qa ql d (exprRename ξ e) = armOkD qa ql d e := by
  induction e generalizing d with
  | anyB _ l p ihl ihp =>
    intro Δ ξ h
    simp only [exprRename, armOkD, ihl d ξ h, ihp (d + 1) _ (renOk_lift h)]
  | _ =>
    intro Δ ξ h
    simp only [exprRename, armOkD, exprOpsB_rename', isPathD_rename d _ ξ h,
      valBD_rename qa ql d _ ξ h, *]

theorem armOk_rename (qa ql : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      armOk qa ql (exprRename ξ e) = armOk qa ql e :=
  fun ξ => armOkD_rename qa ql 0 e ξ (renOk_zero ξ)

theorem exprIteChkR_rename (qa ql : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      exprIteChkR qa ql (exprRename ξ e) = exprIteChkR qa ql e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, exprIteChkR, armOk_rename, *]

theorem compArmChk_rename (qa ql : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) :
    ∀ (d : ℕ) {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a), RenOk d ξ →
      compArmChk qa ql d (compRename ξ c) = compArmChk qa ql d c := by
  induction c <;> intro d Δ ξ h
  case foldM =>
    rename_i ih
    simp only [compRename, compArmChk, armOkD_rename _ _ _ _ _ h,
      ih _ _ (renOk_lift (renOk_lift h))]
  all_goals simp [compRename, compArmChk, armOkD_rename, renOk_lift, *]

theorem compIteChkR_rename (qa ql : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compIteChkR qa ql (compRename ξ c) = compIteChkR qa ql c := by
  induction c <;> intro Δ ξ <;>
    simp [compRename, compIteChkR, exprIteChkR_rename, compArmChk_rename _ _ _ 0 _ (renOk_zero _), *]

end

end Computational.Proofs.WordRAM.Compile.CompIteChkRLemmas
