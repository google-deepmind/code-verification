/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv  -- proof-setup: allow-public-import

/-!
# Checker automation for the `G`/`OKC` engine over `atomicSig` (`OuterDFSimHonestSerGTac`, #22)

Untrusted, proofs only. Boolean type comparison `tyEqB`/`noHB` over `Ty (atomicSig ℓ Pt)` (so
`NoH`/`≠ H` side goals close by `decide`), one introduction lemma per `OKE`/`OKC` constructor, the
single-variable renaming escape `semOKC_renameM_single`, and the `gok` tactic that descends
structurally, leaving only the nodes that need a semantic escape.
-/

public section

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGTac

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface atomicSig liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (suppC_of_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv (GEnv GEnv_get NoH OKE OKC SemOKC
  okc_of_noH okc_of_sem oke_of_noH suppC_G)

set_option autoImplicit false

section TyB

variable {ℓ : ℕ} {Pt : Type}

local notation "sSig" => atomicSig ℓ Pt

/-- Boolean structural equality on `Ty (atomicSig ℓ Pt)`. -/
@[expose] def tyEqB : Ty (sSig) → Ty (sSig) → Bool
  | .base a, .base b => decide (a = b)
  | .unit, .unit => true
  | .bool, .bool => true
  | .nat, .nat => true
  | .opt a, .opt b => tyEqB a b
  | .prod a b, .prod c d => tyEqB a c && tyEqB b d
  | .sum a b, .sum c d => tyEqB a c && tyEqB b d
  | .list a, .list b => tyEqB a b
  | .tbl a, .tbl b => tyEqB a b
  | _, _ => false

theorem tyEqB_refl : ∀ t : Ty (sSig), tyEqB t t = true
  | .base _ => by simp [tyEqB]
  | .unit | .bool | .nat => rfl
  | .opt a => tyEqB_refl a
  | .prod a b => by simp [tyEqB, tyEqB_refl a, tyEqB_refl b]
  | .sum a b => by simp [tyEqB, tyEqB_refl a, tyEqB_refl b]
  | .list a => tyEqB_refl a
  | .tbl a => tyEqB_refl a

theorem ne_of_tyEqB {a b : Ty (sSig)} (h : tyEqB a b = false) : a ≠ b := by
  rintro rfl
  rw [tyEqB_refl] at h
  exact Bool.noConfusion h

/-- Boolean `NoH`. -/
@[expose] def noHB (H : Ty (sSig)) : Ty (sSig) → Bool
  | .base b => !tyEqB (.base b) H
  | .unit => !tyEqB .unit H
  | .bool => !tyEqB .bool H
  | .nat => !tyEqB .nat H
  | .opt t => !tyEqB (.opt t) H && noHB H t
  | .prod a b => !tyEqB (.prod a b) H && noHB H a && noHB H b
  | .sum a b => !tyEqB (.sum a b) H && noHB H a && noHB H b
  | .list t => !tyEqB (.list t) H && noHB H t
  | .tbl t => !tyEqB (.tbl t) H && noHB H t

theorem noH_of_noHB (H : Ty (sSig)) : ∀ t : Ty (sSig), noHB H t = true → NoH H t
  | .base _, h => ne_of_tyEqB (by simpa [noHB] using h)
  | .unit, h => ne_of_tyEqB (by simpa [noHB] using h)
  | .bool, h => ne_of_tyEqB (by simpa [noHB] using h)
  | .nat, h => ne_of_tyEqB (by simpa [noHB] using h)
  | .opt t, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨ne_of_tyEqB h.1, noH_of_noHB H t h.2⟩
  | .prod a b, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨ne_of_tyEqB h.1.1, noH_of_noHB H a h.1.2, noH_of_noHB H b h.2⟩
  | .sum a b, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨ne_of_tyEqB h.1.1, noH_of_noHB H a h.1.2, noH_of_noHB H b h.2⟩
  | .list t, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨ne_of_tyEqB h.1, noH_of_noHB H t h.2⟩
  | .tbl t, h => by
      simp only [noHB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨ne_of_tyEqB h.1, noH_of_noHB H t h.2⟩

end TyB

section Intro

variable {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} {tbl : OpQTbl O T'}
  {H₀ : Ty S₀} {P₀ : H₀.denote → Prop} {Γ : List (Ty S₀)}

theorem oke_var' {t : Ty S₀} (x : Var Γ t) : OKE H₀ P₀ tbl (Expr.var (O := O) x) := Or.inr trivial

theorem oke_pair' {t u : Ty S₀} {a : Expr O Γ t} {b : Expr O Γ u} (h : Ty.prod t u ≠ H₀)
    (ha : OKE H₀ P₀ tbl a) (hb : OKE H₀ P₀ tbl b) : OKE H₀ P₀ tbl (Expr.pair a b) :=
  Or.inr ⟨h, ha, hb⟩

theorem oke_fst' {t u : Ty S₀} {a : Expr O Γ (.prod t u)} (ha : OKE H₀ P₀ tbl a) :
    OKE H₀ P₀ tbl (Expr.fst a) := Or.inr ha

theorem oke_snd' {t u : Ty S₀} {a : Expr O Γ (.prod t u)} (ha : OKE H₀ P₀ tbl a) :
    OKE H₀ P₀ tbl (Expr.snd a) := Or.inr ha

theorem oke_inl' {t u : Ty S₀} {a : Expr O Γ t} (h : Ty.sum t u ≠ H₀) (ha : OKE H₀ P₀ tbl a) :
    OKE H₀ P₀ tbl (Expr.inl (u := u) a) := Or.inr ⟨h, ha⟩

theorem oke_inr' {t u : Ty S₀} {a : Expr O Γ u} (h : Ty.sum t u ≠ H₀) (ha : OKE H₀ P₀ tbl a) :
    OKE H₀ P₀ tbl (Expr.inr (t := t) a) := Or.inr ⟨h, ha⟩

theorem oke_none' {t : Ty S₀} (h : Ty.opt t ≠ H₀) :
    OKE H₀ P₀ tbl (Expr.none (O := O) (Γ := Γ) (t := t)) := Or.inr h

theorem oke_some' {t : Ty S₀} {a : Expr O Γ t} (h : Ty.opt t ≠ H₀) (ha : OKE H₀ P₀ tbl a) :
    OKE H₀ P₀ tbl (Expr.some a) := Or.inr ⟨h, ha⟩

theorem oke_letE' {t u : Ty S₀} {a : Expr O Γ t} {b : Expr O (t :: Γ) u}
    (ha : OKE H₀ P₀ tbl a) (hb : OKE H₀ P₀ tbl b) : OKE H₀ P₀ tbl (Expr.letE a b) :=
  Or.inr ⟨ha, hb⟩

theorem oke_ite' {t : Ty S₀} {c : Expr O Γ .bool} {a b : Expr O Γ t}
    (ha : OKE H₀ P₀ tbl a) (hb : OKE H₀ P₀ tbl b) : OKE H₀ P₀ tbl (Expr.ite c a b) :=
  Or.inr ⟨ha, hb⟩

theorem oke_caseOpt' {t u : Ty S₀} {e : Expr O Γ (.opt t)} {n : Expr O Γ u}
    {s : Expr O (t :: Γ) u} (he : OKE H₀ P₀ tbl e) (hn : OKE H₀ P₀ tbl n)
    (hs : OKE H₀ P₀ tbl s) : OKE H₀ P₀ tbl (Expr.caseOpt e n s) :=
  Or.inr ⟨he, hn, hs⟩

theorem oke_caseSum' {t u v : Ty S₀} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v}
    {r : Expr O (u :: Γ) v} (he : OKE H₀ P₀ tbl e) (hl : OKE H₀ P₀ tbl l)
    (hr : OKE H₀ P₀ tbl r) : OKE H₀ P₀ tbl (Expr.caseSum e l r) :=
  Or.inr ⟨he, hl, hr⟩

theorem oke_appendL' {t : Ty S₀} {K : ℕ} {a b : Expr O Γ (.list t)} (h : Ty.list t ≠ H₀)
    (ha : OKE H₀ P₀ tbl a) (hb : OKE H₀ P₀ tbl b) : OKE H₀ P₀ tbl (Expr.appendL K a b) :=
  Or.inr ⟨h, ha, hb⟩

variable {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

theorem okc_ret' {t : Ty S₀} {e : Expr O Γ t} (he : OKE H₀ P₀ tbl e) :
    OKC H₀ P₀ tbl (Comp.ret (I := I) e) := Or.inr he

theorem okc_bind' {t u : Ty S₀} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
    (hc : OKC H₀ P₀ tbl c) (hk : OKC H₀ P₀ tbl k) : OKC H₀ P₀ tbl (Comp.bind c k) :=
  Or.inr ⟨hc, hk⟩

theorem okc_ite' {t : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    (hc : OKC H₀ P₀ tbl c) (hd : OKC H₀ P₀ tbl d) : OKC H₀ P₀ tbl (Comp.ite b c d) :=
  Or.inr ⟨hc, hd⟩

theorem okc_caseOpt' {t u : Ty S₀} {e : Expr O Γ (.opt t)} {n : Comp O I Γ u}
    {s : Comp O I (t :: Γ) u} (he : OKE H₀ P₀ tbl e) (hn : OKC H₀ P₀ tbl n)
    (hs : OKC H₀ P₀ tbl s) : OKC H₀ P₀ tbl (Comp.caseOpt e n s) :=
  Or.inr ⟨he, hn, hs⟩

theorem okc_caseSum' {t u v : Ty S₀} {e : Expr O Γ (.sum t u)} {l : Comp O I (t :: Γ) v}
    {r : Comp O I (u :: Γ) v} (he : OKE H₀ P₀ tbl e) (hl : OKC H₀ P₀ tbl l)
    (hr : OKC H₀ P₀ tbl r) : OKC H₀ P₀ tbl (Comp.caseSum e l r) :=
  Or.inr ⟨he, hl, hr⟩

/-- Pull an environment back along a variable renaming. -/
@[expose] def envPull {Δ : List (Ty S₀)} (ρ' : Env Δ) :
    ∀ {Γ' : List (Ty S₀)}, (∀ ⦃u⦄, Var Γ' u → Var Δ u) → Env Γ'
  | [], _ => .nil
  | _ :: _, ξ => .cons (ρ'.get (ξ .zero)) (envPull ρ' (fun _ v => ξ (.succ v)))

theorem envPull_get {Δ : List (Ty S₀)} (ρ' : Env Δ) :
    ∀ {Γ' : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Δ u) ⦃u : Ty S₀⦄ (v : Var Γ' u),
      ρ'.get (ξ v) = (envPull ρ' ξ).get v
  | _ :: _, _, _, .zero => rfl
  | _ :: _, ξ, _, .succ v => envPull_get ρ' (fun _ w => ξ (.succ w)) v

theorem GEnv_envPull {Δ : List (Ty S₀)} (ρ' : Env Δ) (h : GEnv H₀ P₀ ρ') :
    ∀ {Γ' : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Δ u), GEnv H₀ P₀ (envPull ρ' ξ)
  | [], _ => trivial
  | _ :: _, ξ => ⟨GEnv_get ρ' _ h, GEnv_envPull ρ' h (fun _ v => ξ (.succ v))⟩

/-- Renaming escape for computations (covers `wkTop1CompH`, `Comp.wkTop2`, ...). -/
theorem semOKC_renameM {Γ' : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Γ u)
    (c : Comp O I Γ' t) (hc : OKC H₀ P₀ tbl c) : SemOKC H₀ P₀ tbl (Comp.renameM ξ c) := by
  intro ρ' v hρ' hv
  have h := suppC_of_renameM tbl c ξ (envPull ρ' ξ) ρ' (envPull_get ρ' ξ) hv
  exact suppC_G tbl c _ v hc (GEnv_envPull ρ' hρ' ξ) h

theorem okc_renameM {Γ' : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ' u → Var Γ u)
    (c : Comp O I Γ' t) (hc : OKC H₀ P₀ tbl c) : OKC H₀ P₀ tbl (Comp.renameM ξ c) :=
  okc_of_sem tbl _ (semOKC_renameM ξ c hc)

end Intro

section IntroAtomic

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}
  {tbl : OpQTbl O T'} {H₀ : Ty (atomicSig ℓ Pt)} {P₀ : H₀.denote → Prop}
  {Γ : List (Ty (atomicSig ℓ Pt))}

theorem oke_of_noHB {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t) (h : noHB H₀ t = true) : OKE H₀ P₀ tbl e :=
  oke_of_noH tbl e (noH_of_noHB H₀ t h)

theorem okc_of_noHB {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) (h : noHB H₀ t = true) : OKC H₀ P₀ tbl c :=
  okc_of_noH tbl c (noH_of_noHB H₀ t h)

end IntroAtomic

/-- One structural step for `OKE`/`OKC` goals. -/
syntax "gok_step" : tactic

/-- Structural descent for `OKE`/`OKC` goals; leaves goals it cannot discharge. -/
syntax "gok" : tactic

macro_rules
  | `(tactic| gok) => `(tactic| repeat' gok_step)

macro_rules
  | `(tactic| gok_step) => `(tactic| first
      | (apply ne_of_tyEqB; rfl)
      | (apply oke_of_noHB; rfl)
      | (apply okc_of_noHB; rfl)
      | exact oke_var' _
      | apply okc_renameM
      | apply okc_ret'
      | apply okc_bind'
      | apply okc_ite'
      | apply okc_caseOpt'
      | apply okc_caseSum'
      | apply oke_fst'
      | apply oke_snd'
      | apply oke_pair'
      | apply oke_inl'
      | apply oke_inr'
      | apply oke_some'
      | apply oke_none'
      | apply oke_letE'
      | apply oke_ite'
      | apply oke_caseOpt'
      | apply oke_caseSum'
      | apply oke_appendL')

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGTac
