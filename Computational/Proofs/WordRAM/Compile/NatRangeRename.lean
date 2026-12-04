/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift  -- proof-setup: allow-public-import

/-!
# `NatRange` walks commute with context renaming (`NatRangeRename`)

Untrusted. `aExpr`/`aComp` of `exprRename ξ e` / `compRename ξ c` under an abstract environment
`ε'` equal the walk of `e` / `c` under `ε` whenever `ε'.get (ξ v) = ε.get v`. Used to walk
programs built with `runAt*`, weakening dispatchers and `ren*` adapters without unfolding the
renaming through the (large) renamed body.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.NatRange (AEnv IfHooks OpHooks Shp aComp aExpr)

namespace Computational.Proofs.WordRAM.Compile.NatRangeRename

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface)
open Computational.Proofs.SignalPqxdh.AtomicLift (liftRen exprRename compRename)

variable {S : Sig} {O : Ops S}

private theorem get_liftRen {Γ Δ : List (Ty S)} {u : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (ε : AEnv Γ) (ε' : AEnv Δ) (h : ∀ {a} (v : Var Γ a), ε'.get (ξ v) = ε.get v) (s : Shp u) :
    ∀ {a} (v : Var (u :: Γ) a), (Computational.Proofs.WordRAM.Compile.NatRange.AEnv.cons s ε').get (liftRen ξ v) = (Computational.Proofs.WordRAM.Compile.NatRange.AEnv.cons s ε).get v
  | _, .zero => rfl
  | _, .succ v => h v

/-- **`aExpr` commutes with renaming.** -/
theorem aExpr_rename (w : Nat) (H : OpHooks O) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ε : AEnv Γ) (ε' : AEnv Δ),
      (∀ {a} (v : Var Γ a), ε'.get (ξ v) = ε.get v) →
      aExpr w H ε' (exprRename ξ e) = aExpr w H ε e := by
  induction e with
  | var v => intro Δ ξ ε ε' h; simp only [exprRename, aExpr, h v]
  | unit | bool _ | nat _ | none | nil => intro Δ ξ ε ε' h; rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
    intro Δ ξ ε ε' h; simp only [exprRename, aExpr, iha ξ ε ε' h, ihb ξ ε ε' h]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | op _ a iha | len a iha | tconst a iha =>
    intro Δ ξ ε ε' h; simp only [exprRename, aExpr, iha ξ ε ε' h]
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
    intro Δ ξ ε ε' h; simp only [exprRename, aExpr, ihc ξ ε ε' h, iha ξ ε ε' h, ihb ξ ε ε' h]
  | caseOpt e n s ihe ihn ihs =>
    intro Δ ξ ε ε' h
    simp only [exprRename, aExpr, ihe ξ ε ε' h, ihn ξ ε ε' h,
      ihs (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | caseSum e l r ihe ihl ihr =>
    intro Δ ξ ε ε' h
    simp only [exprRename, aExpr, ihe ξ ε ε' h, ihl (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _),
      ihr (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | letE e b ihe ihb =>
    intro Δ ξ ε ε' h
    simp only [exprRename, aExpr, ihe ξ ε ε' h, ihb (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    intro Δ ξ ε ε' h
    simp only [exprRename, aExpr, ihl ξ ε ε' h, ihp (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | foldrB K l z f ihl ihz ihf =>
    intro Δ ξ ε ε' h
    simp only [exprRename, aExpr, ihl ξ ε ε' h, ihz ξ ε ε' h,
      ihf (liftRen (liftRen ξ)) _ _ (get_liftRen _ _ _ (get_liftRen ξ ε ε' h _) _)]

/-- **`aComp` commutes with renaming.** -/
theorem aComp_rename (w : Nat) (H : OpHooks O) {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (G : IfHooks I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ε : AEnv Γ) (ε' : AEnv Δ),
      (∀ {a} (v : Var Γ a), ε'.get (ξ v) = ε.get v) →
      aComp w H G ε' (compRename ξ c) = aComp w H G ε c := by
  induction c with
  | ret e => intro Δ ξ ε ε' h; simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h]
  | bind c k ihc ihk =>
    intro Δ ξ ε ε' h
    simp only [compRename, aComp, ihc ξ ε ε' h, ihk (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | ite b c d ihc ihd =>
    intro Δ ξ ε ε' h
    simp only [compRename, aComp, aExpr_rename w H b ξ ε ε' h, ihc ξ ε ε' h, ihd ξ ε ε' h]
  | caseOpt e n s ihn ihs =>
    intro Δ ξ ε ε' h
    simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h, ihn ξ ε ε' h,
      ihs (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | caseSum e l r ihl ihr =>
    intro Δ ξ ε ε' h
    simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h,
      ihl (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _), ihr (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | sample s e => intro Δ ξ ε ε' h; simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h]
  | query g e => intro Δ ξ ε ε' h; simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h]
  | iter n e body ihb =>
    intro Δ ξ ε ε' h
    simp only [compRename, aComp, aExpr_rename w H e ξ ε ε' h,
      fun s => ihb (liftRen ξ) (.cons s ε) (.cons s ε') (get_liftRen ξ ε ε' h s)]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro Δ ξ ε ε' h
    simp only [compRename, aComp, aExpr_rename w H l ξ ε ε' h,
      ihp (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | consumeFirstM K l p mk ihp =>
    intro Δ ξ ε ε' h
    simp only [compRename, aComp, aExpr_rename w H l ξ ε ε' h,
      ihp (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _),
      aExpr_rename w H mk (liftRen ξ) _ _ (get_liftRen ξ ε ε' h _)]
  | foldM K l z f ihf =>
    intro Δ ξ ε ε' h
    simp only [compRename, aComp, aExpr_rename w H l ξ ε ε' h, aExpr_rename w H z ξ ε ε' h,
      fun s => ihf (liftRen (liftRen ξ)) (.cons (aExpr w H ε l).1.2 (.cons s ε))
        (.cons (aExpr w H ε l).1.2 (.cons s ε')) (get_liftRen _ _ _ (get_liftRen ξ ε ε' h _) _)]

/-- Abstract environment from a per-variable shape function. -/
@[expose] def AEnv.ofFn : (Γ : List (Ty S)) → (∀ {a}, Var Γ a → Shp a) → AEnv Γ
  | [], _ => .nil
  | _ :: Γ, f => .cons (f .zero) (AEnv.ofFn Γ (fun v => f (.succ v)))

theorem AEnv.get_ofFn : ∀ {Γ : List (Ty S)} (f : ∀ {a}, Var Γ a → Shp a) {a : Ty S} (v : Var Γ a),
    (AEnv.ofFn Γ f).get v = f v
  | _ :: _, _, _, .zero => rfl
  | _ :: _, f, _, .succ v => AEnv.get_ofFn (fun v => f (.succ v)) v

/-- Rewrite form of `aExpr_rename`: walk the body under the pulled-back environment (for `simp`
with a concrete context `Γ`). -/
theorem aExpr_exprRename (w : Nat) (H : OpHooks O) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) (ε' : AEnv Δ) :
    aExpr w H ε' (exprRename ξ e) = aExpr w H (AEnv.ofFn Γ (fun v => ε'.get (ξ v))) e :=
  aExpr_rename w H e ξ _ ε' (fun v => (AEnv.get_ofFn (fun {_} v => ε'.get (ξ v)) v).symm)

/-- Rewrite form of `aComp_rename`. -/
theorem aComp_compRename (w : Nat) (H : OpHooks O) {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (G : IfHooks I) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) (ε' : AEnv Δ) :
    aComp w H G ε' (compRename ξ c) = aComp w H G (AEnv.ofFn Γ (fun v => ε'.get (ξ v))) c :=
  aComp_rename w H G c ξ _ ε' (fun v => (AEnv.get_ofFn (fun {_} v => ε'.get (ξ v)) v).symm)

end Computational.Proofs.WordRAM.Compile.NatRangeRename
