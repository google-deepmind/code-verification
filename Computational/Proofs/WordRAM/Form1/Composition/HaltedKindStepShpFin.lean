/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`finRetE`, `prepE`, `armCtx`, `stepOutT` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`ArmShpPost`, `gsShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`appLiftPrep_inr_mem`, `KindReachSem` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
-- proof-setup: allow-public-import (`kindReachShp`, `kindDrvShpK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
-- proof-setup: allow-public-import (`atomicListSetE` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter

/-!
# Final-`ret` shape step of the halted DR step (`HaltedKindStepShpFin`, #66 Track B)

Untrusted, proofs only. Discharges the `hFin` argument of the step shape walk (`stepC_shp_le`):
from the arm post `ArmShpPost ℓ k y` and the post-step semantic invariant `KindReachSem m`, the
final `ret` value `finRetE` (answer, lifted `finishLocalSmE2EE`, tracker `listSet`) has the
`kindReachShp (k + 1)` shape.

* `foldr_take_set_sub`, `listSetE_sub`, `atomicListSetE_sub`: the `foldrB` list-set never grows
  the list and only inserts the new value (no length premise);
* `finish_eval_facts`: `finishLocalSmE2EE` keeps base/cp/adv/tail and only inserts the updated
  instance and (possibly accepted) meta;
* `appLiftPrep_inr_meta_mem`: the lifted `prep` ctx meta is a member of the input `instMeta`;
* `kindDrvShpK_le`, `drvShpK_step`, `sessShp_step`: shape transport `k → k + 1`;
* `finRetE_shp`: the `hFin` statement.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpFin

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty Ops Sig atomicSig)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eSig e2eOps smQT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal liftVal_heq
  liftTy_denote_eq)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listSetE listGetOptE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListSetE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmInTy prepLocalSmCtxTy
  prepLocalSmE2EE finishLocalSmE2EE finishLocalSmInTy)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eModelInstTy e2eInstMetaTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp
  kindUniformShp_le kindSessHShp kindSessHShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindDrvShpK kindReachShp
  KindReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem (listGetOptE_eval_mem
  appLiftPrep_inr_mem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK ArmShpPost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps armCtx stepOutT
  prepE finRetE nInstOf)

private theorem get_cons_zero' {S0 : Sig} {Γ : List (Ty S0)} {t : Ty S0}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem get_cons_succ' {S0 : Sig} {Γ : List (Ty S0)} {t u : Ty S0}
    (x : u.denote) (ρ : Env Γ) (v : _root_.ReductionDsl.Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

/-! ## The `foldrB` list-set is a sub-list-or-new-value -/

/-- A counting fold that conses either the visited element or `val` keeps the length and only
produces visited elements or `val`. -/
theorem foldr_set_sub {α : Type} (val : α) (F : α → ℕ × List α → ℕ × List α)
    (hF : ∀ x acc, ∃ z, F x acc = (acc.1 + 1, z :: acc.2) ∧ (z = x ∨ z = val)) :
    ∀ xs : List α, (xs.foldr F (0, [])).2.length = xs.length ∧
      ∀ z ∈ (xs.foldr F (0, [])).2, z ∈ xs ∨ z = val
  | [] => ⟨rfl, fun _ h => by cases h⟩
  | x :: xs => by
    obtain ⟨ih1, ih2⟩ := foldr_set_sub val F hF xs
    obtain ⟨z, hz, hzx⟩ := hF x (xs.foldr F (0, []))
    rw [List.foldr_cons, hz]
    refine ⟨by simp only [List.length_cons, ih1], fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases hzx with rfl | rfl
      · exact Or.inl List.mem_cons_self
      · exact Or.inr rfl
    · rcases ih2 u hu with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

/-- `foldr_set_sub` on a `take` prefix (the `foldrB` evaluation shape), no length premise. -/
theorem foldr_take_set_sub {α : Type} (K : ℕ) (L : List α) (val : α)
    (F : α → ℕ × List α → ℕ × List α)
    (hF : ∀ x acc, ∃ z, F x acc = (acc.1 + 1, z :: acc.2) ∧ (z = x ∨ z = val)) :
    ((L.take K).foldr F (0, [])).2.length ≤ L.length ∧
      ∀ z ∈ ((L.take K).foldr F (0, [])).2, z ∈ L ∨ z = val := by
  obtain ⟨h1, h2⟩ := foldr_set_sub val F hF (L.take K)
  exact ⟨by rw [h1, List.length_take]; omega, fun z hz => (h2 z hz).imp_left List.mem_of_mem_take⟩

private theorem ite_bool_or {α : Type} (c : Bool) (a b : α) :
    (if c = true then a else b) = b ∨ (if c = true then a else b) = a := by
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The e2e `listSetE` never grows the list and only inserts `valE` (no length premise). -/
theorem listSetE_sub {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (valE : Expr O Γ t) (ρ : Env Γ) :
    ((listSetE K lE iE valE).eval ρ).length ≤ (lE.eval ρ).length ∧
      ∀ z ∈ (listSetE K lE iE valE).eval ρ, z ∈ lE.eval ρ ∨ z = valE.eval ρ := by
  dsimp only [listSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, get_cons_zero',
    get_cons_succ']
  exact foldr_take_set_sub K (lE.eval ρ) (valE.eval ρ) _
    (fun x acc => ⟨_, rfl, ite_bool_or _ _ _⟩)

/-- The atomic `atomicListSetE` never grows the list and only inserts `xE` (no length premise). -/
theorem atomicListSetE_sub {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (xE : Expr O Γ t) (ρ : Env Γ) :
    ((atomicListSetE K lE iE xE).eval ρ).length ≤ (lE.eval ρ).length ∧
      ∀ z ∈ (atomicListSetE K lE iE xE).eval ρ, z ∈ lE.eval ρ ∨ z = xE.eval ρ := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, get_cons_zero',
    get_cons_succ']
  exact foldr_take_set_sub K (lE.eval ρ) (xE.eval ρ) _
    (fun x acc => ⟨_, rfl, ite_bool_or _ _ _⟩)

/-! ## `finishLocalSmE2EE` facts -/

section Finish

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

/-- `finishLocalSmE2EE` keeps base / cp / adv / tail; its `insts` and `instMeta` never grow and
only gain the updated instance (gs slot `some gs'`) resp. the old or accepted meta. -/
theorem finish_eval_facts (nI : ℕ) (x : (finishLocalSmInTy S ℓ).denote)
    (r : (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ).denote)
    (hr : (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) nI).eval (.cons x .nil) = r) :
    r.1 = x.1.1 ∧ r.2.1 = x.1.2.1 ∧ r.2.2.1 = x.1.2.2.1 ∧ r.2.2.2.2.2 = x.1.2.2.2.2.2 ∧
      (r.2.2.2.1.length ≤ x.1.2.2.2.1.length ∧
        ∀ z ∈ r.2.2.2.1, z ∈ x.1.2.2.2.1 ∨
          z = (x.2.2.1.1.1, (x.2.2.1.1.2.1, (x.2.2.1.1.2.2.1, (x.2.2.1.1.2.2.2.1,
            (x.2.2.1.1.2.2.2.2.1, some x.2.2.2.2.2)))))) ∧
      (r.2.2.2.2.1.length ≤ x.1.2.2.2.2.1.length ∧
        ∀ z ∈ r.2.2.2.2.1, z ∈ x.1.2.2.2.2.1 ∨ z = x.2.2.1.2.1 ∨
          z = (true, (x.2.2.1.2.2, x.2.2.1.2.1.2.2))) := by
  subst hr
  refine ⟨rfl, rfl, rfl, rfl, listSetE_sub _ _ _ _ _, ?_⟩
  refine ⟨(listSetE_sub _ _ _ _ _).1, fun z hz => ?_⟩
  rcases (listSetE_sub _ _ _ _ _).2 z hz with h | h
  · exact Or.inl h
  · right
    rw [h]
    exact (ite_bool_or _ _ _).imp id id

end Finish

/-! ## The lifted `prep` ctx meta is a member of `instMeta` -/

section Prep

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem ite_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    {v : t.denote} (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h

private theorem caseOpt_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u}
    {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote} (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

/-- An `inr` result of `prepLocalSmE2EE` carries a ctx meta `p.2.2.2.1` of the input `instMeta`. -/
theorem prepLocalSmE2EE_eval_inr_meta_mem (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) (p : (Ty.prod (e2eGsTy ℓ)
      (.prod smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inr p) :
    p.2.2.2.1 ∈ x.1.2.2.2.2.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨d, -, h⟩
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨mt, hmt, h⟩
  · exact (Sum.inl_ne_inr h).elim
  rcases ite_inv h with h | h
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨g, -, h⟩
  · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨fq, -, h⟩
  · exact (Sum.inl_ne_inr h).elim
  obtain rfl := Sum.inr.inj h
  exact listGetOptE_eval_mem _ _ _ _ hmt

/-- Type-cast inverse of `liftVal` (`(liftTy t).denote = t.denote`). -/
private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

variable (ops : HaltedDrStepOps ℓ Pt P C K decT encT)

/-- **Lifted `inr` meta membership.** If the lifted `prep` returns `inr pa`, then the ctx meta
`pa.2.2.2.1` is a member of the atomic input state's `instMeta` list. -/
theorem appLiftPrep_inr_meta_mem {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (_root_.ReductionDsl.atomicE2EOps ℓ P C K decT encT) Γ
      (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inr pa) :
    pa.2.2.2.1 ∈ (argE.eval ρ).1.2.2.2.2.1 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inl p => rw [hr] at h; cases h
  | inr p =>
    rw [hr] at h
    have hp : liftVal (Pt := Pt) p = pa := Sum.inr.inj h
    subst hp
    have hmem := prepLocalSmE2EE_eval_inr_meta_mem qStart nCorr nPrins x p hr
    obtain ⟨g, q, d, mt, ikc⟩ := p
    obtain ⟨⟨b0, cp, adv, insts, metas, rest⟩, ix⟩ := x
    exact List.mem_map_of_mem hmem

end Prep

/-! ## Shape transport `k → k + 1` -/

section Lift

variable {ℓ : ℕ} {Pt : Type}

private theorem liftVal_fst {t u : Ty (e2eSig ℓ)} (p : (Ty.prod t u).denote) :
    (liftVal (Pt := Pt) p).1 = liftVal (Pt := Pt) p.1 := by
  obtain ⟨a, b⟩ := p; rfl

private theorem liftVal_snd {t u : Ty (e2eSig ℓ)} (p : (Ty.prod t u).denote) :
    (liftVal (Pt := Pt) p).2 = liftVal (Pt := Pt) p.2 := by
  obtain ⟨a, b⟩ := p; rfl

private theorem liftVal_list {t : Ty (e2eSig ℓ)} (l : (Ty.list t).denote) :
    liftVal (Pt := Pt) l = l.map (liftVal (Pt := Pt)) := rfl

end Lift

section Shape

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- `kindDrvShpK` is monotone in the step bound. -/
theorem kindDrvShpK_le (S : Setup) (ℓ nIO : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {Pt : Type} :
    Shp.Le (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k₁) (kindDrvShpK S ℓ nIO k₂) := by
  have hs := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl 500) (le_refl (2 ^ 17)) hk (le_refl (2 ^ 32)) t
  have hw := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl (nIO + 500)) (le_refl (nIO + 2 ^ 17)) hk (le_refl (2 ^ 32)) t
  have hg := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl (2 * ℓ + 2 ^ 21)) (le_refl (18 * ℓ + 2 ^ 25)) hk (Nat.add_le_add_right hk (2 ^ 32)) t
  have h0 := fun (t : Ty (atomicSig ℓ Pt)) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt)
      (le_refl 500) (le_refl (2 ^ 17)) (le_refl 0) (le_refl 0) t
  exact ⟨⟨⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _, hw _, hs _⟩⟩,
    ⟨hk, hs _⟩, ⟨⟨hk, hs _⟩, ⟨hk, hs _⟩⟩,
    ⟨hk, hs _, hs _, hs _, hs _, hs _, hg _⟩,
    ⟨hk, hs _⟩, h0 _, trivial, trivial⟩

/-- **Driver-state shape step.** Unchanged base / cp / adv / tail and non-growing `insts` /
`instMeta` whose new entries have the `k + 1` entry shape keep `kindDrvShpK` at `k + 1`. -/
theorem drvShpK_step (nIO k : ℕ) (σ σ' : (drvTy S ℓ Pt).denote)
    (hσ : Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO k) σ)
    (h1 : σ'.1 = σ.1) (h2 : σ'.2.1 = σ.2.1) (h3 : σ'.2.2.1 = σ.2.2.1)
    (h6 : σ'.2.2.2.2.2 = σ.2.2.2.2.2)
    (hIl : σ'.2.2.2.1.length ≤ σ.2.2.2.1.length)
    (hI : ∀ z ∈ σ'.2.2.2.1, z ∈ σ.2.2.2.1 ∨
      Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO (k + 1)).2.2.2.1.2 z)
    (hMl : σ'.2.2.2.2.1.length ≤ σ.2.2.2.2.1.length)
    (hM : ∀ z ∈ σ'.2.2.2.2.1, z ∈ σ.2.2.2.2.1 ∨
      Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO (k + 1)).2.2.2.2.1.2 z) :
    Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO (k + 1)) σ' := by
  have hσ' := sat_mono (aEnc ℓ Pt) _ _ _ σ (kindDrvShpK_le S ℓ nIO (Nat.le_succ k)) hσ
  obtain ⟨hA, hCp, hAdv, ⟨hIl', hI'⟩, ⟨hMl', hM'⟩, hT⟩ := hσ'
  refine ⟨?_, ?_, ?_, ⟨hIl.trans hIl', fun z hz => (hI z hz).elim (hI' z) id⟩,
    ⟨hMl.trans hMl', fun z hz => (hM z hz).elim (hM' z) id⟩, ?_⟩
  · rw [h1]; exact hA
  · rw [h2]; exact hCp
  · rw [h3]; exact hAdv
  · rw [h6]; exact hT

/-- **Tracker-list shape step.** A non-growing list whose new entries have the `k + 1` tracker
shape keeps the `(k + 1, kindSessHShp (k + 1))` list shape. -/
theorem sessShp_step (k : ℕ) (sess sess' : List (sessHTy ℓ Pt).denote)
    (hs : Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (k, kindSessHShp ℓ k) sess)
    (hl : sess'.length ≤ sess.length)
    (hm : ∀ z ∈ sess', z ∈ sess ∨ Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) z) :
    Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (k + 1, kindSessHShp ℓ (k + 1)) sess' :=
  ⟨hl.trans (hs.1.trans (Nat.le_succ k)), fun z hz => (hm z hz).elim
    (fun h => sat_mono (aEnc ℓ Pt) _ _ _ z (kindSessHShp_le ℓ (Nat.le_succ k)) (hs.2 z h)) id⟩

/-- New instance entry: the first five fields keep the old entry's shape, the gs slot is `G`. -/
private theorem instNew_sat (nIO k : ℕ) (D : (e2eModelInstTy S ℓ).denote) (g : (e2eGsTy ℓ).denote)
    (hD : Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO (k + 1)).2.2.2.1.2 (liftVal (Pt := Pt) D))
    (hG : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) (liftVal (Pt := Pt) g)) :
    Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO (k + 1)).2.2.2.1.2
      (liftVal (Pt := Pt) ((D.1, (D.2.1, (D.2.2.1, (D.2.2.2.1, (D.2.2.2.2.1, some g))))) :
        (e2eModelInstTy S ℓ).denote)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := D
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hD
  exact ⟨h1, h2, h3, h4, h5, hG⟩

/-- Accepted meta: the two flags are free, the rest keeps the old meta's shape. -/
private theorem metaNew_sat (nIO k : ℕ) (im : (e2eInstMetaTy S ℓ).denote) (ikc : Bool)
    (h : Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO (k + 1)).2.2.2.2.1.2 (liftVal (Pt := Pt) im)) :
    Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO (k + 1)).2.2.2.2.1.2
      (liftVal (Pt := Pt) ((true, (ikc, im.2.2)) : (e2eInstMetaTy S ℓ).denote)) := by
  obtain ⟨a, b, rest⟩ := im
  exact ⟨trivial, trivial, h.2.2⟩

end Shape

/-! ## Semantic core of the final `ret` -/

section Core

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {P : SignalPqxdh.Primitives} {C : Crypto}
  {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

/-- **Final-`ret` core.** With `σ` the lifted finish input state, ctx `c` a member pair of `σ`'s
`insts` / `instMeta`, the new `gs` / tracker `G` / `sh'` satisfying the arm post, and the tracker
list-set non-growing, the post-step semantic invariant gives the `k + 1` reach shape. -/
theorem fin_core (nI nIO k : ℕ) (b : QueryBudget) (qStart qTot m : ℕ) (hk : qTot - m = k + 1)
    (x : (finishLocalSmInTy S ℓ).denote) (σ : (drvTy S ℓ Pt).denote)
    (sess : List (sessHTy ℓ Pt).denote)
    (c : (liftTy (Pt := Pt) (prepLocalSmCtxTy S ℓ)).denote) (G : (gsAtomicTy ℓ Pt).denote)
    (hx1 : liftVal (Pt := Pt) x.1 = σ) (hxc : liftVal (Pt := Pt) x.2.2.1 = c)
    (hxg : liftVal (Pt := Pt) x.2.2.2.2.2 = G)
    (hd : c.1 ∈ σ.2.2.2.1) (hm : c.2.1 ∈ σ.2.2.2.2.1)
    (sh' : (sessHTy ℓ Pt).denote) (sess' : List (sessHTy ℓ Pt).denote)
    (hsl : sess'.length ≤ sess.length) (hsm : ∀ z ∈ sess', z ∈ sess ∨ z = sh')
    (hσ : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k) (σ, sess))
    (hG : GsWFW (k + 1) G → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) G)
    (hS : ShTrackWF ℓ sh' → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) sh')
    (Fv : (drvTy S ℓ Pt).denote)
    (hFv : Fv = liftVal (Pt := Pt) ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C)
      (K := K) (decT := decT) (encT := encT) nI).eval (.cons x .nil))) :
    KindReachSem S ℓ b qStart qTot m (Fv, sess') →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (k + 1)) (Fv, sess') := by
  intro hsem
  obtain ⟨-, hgs, -, htr⟩ := hsem
  rw [hk] at hgs
  generalize hr : (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) nI).eval (.cons x .nil) = r at hFv
  obtain ⟨hF1, hF2, hF3, hF6, ⟨hIl, hI⟩, ⟨hMl, hM⟩⟩ := finish_eval_facts nI x r hr
  subst hFv hx1 hxc hxg
  obtain ⟨hσd, hσs⟩ := hσ
  refine ⟨drvShpK_step nIO k _ _ hσd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, sessShp_step k sess sess' hσs hsl ?_⟩
  · simp only [liftVal_fst, hF1]
  · simp only [liftVal_fst, liftVal_snd, hF2]
  · simp only [liftVal_fst, liftVal_snd, hF3]
  · simp only [liftVal_snd, hF6]
  · simp only [liftVal_fst, liftVal_snd, liftVal_list, List.length_map]; exact hIl
  · simp only [liftVal_fst, liftVal_snd, liftVal_list, List.mem_map]
    rintro z ⟨w, hw, rfl⟩
    rcases hI w hw with h | rfl
    · exact Or.inl ⟨w, h, rfl⟩
    · right
      have hD := hσd.2.2.2.1.2 _ hd
      have hD' := sat_mono (aEnc ℓ Pt) _ _ _ _
        (kindDrvShpK_le S ℓ nIO (Nat.le_succ k) (Pt := Pt)).2.2.2.1.2 hD
      rw [liftVal_fst] at hD'
      refine instNew_sat nIO k _ _ hD' (hG ?_)
      have hmem : liftVal (Pt := Pt) ((x.2.2.1.1.1, (x.2.2.1.1.2.1, (x.2.2.1.1.2.2.1,
          (x.2.2.1.1.2.2.2.1, (x.2.2.1.1.2.2.2.2.1, some x.2.2.2.2.2))))) :
            (e2eModelInstTy S ℓ).denote) ∈ (liftVal (Pt := Pt) r).2.2.2.1 := by
        simp only [liftVal_snd, liftVal_fst, liftVal_list]
        exact List.mem_map_of_mem hw
      exact hgs _ hmem _ rfl
  · simp only [liftVal_fst, liftVal_snd, liftVal_list, List.length_map]; exact hMl
  · simp only [liftVal_fst, liftVal_snd, liftVal_list, List.mem_map]
    rintro z ⟨w, hw, rfl⟩
    rcases hM w hw with h | rfl | rfl
    · exact Or.inl ⟨w, h, rfl⟩
    · left
      simp only [liftVal_fst, liftVal_snd, liftVal_list, List.mem_map] at hm
      exact hm
    · right
      have hM0 := hσd.2.2.2.2.1.2 _ hm
      have hM0' := sat_mono (aEnc ℓ Pt) _ _ _ _
        (kindDrvShpK_le S ℓ nIO (Nat.le_succ k) (Pt := Pt)).2.2.2.2.1.2 hM0
      rw [liftVal_snd, liftVal_fst] at hM0'
      exact metaNew_sat nIO k _ _ hM0'
  · intro z hz
    rcases hsm z hz with h | rfl
    · exact Or.inl h
    · exact Or.inr (hS (htr z hz))

end Core

/-! ## The `hFin` statement -/

section Fin

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

/-- The lifted `finish` argument of `finRetE`. -/
@[expose] def finArgE (Γ' : List (Ty (atomicSig ℓ Pt))) :
    Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)) :=
  .pair (.fst (.fst .v4))
    (.pair (.fst (.snd .v4))
      (.pair (.snd (.snd .v2))
        (.pair (.fst (.snd .v2))
          (.pair (.fst .v0) (.fst (.snd .v0))))))

/-- **`hFin`** of `stepC_shp_le`: from the arm post and the post-step `KindReachSem`, the final
`ret` state has the `kindReachShp (k + 1)` shape. -/
theorem finRetE_shp {Γ'} (b : QueryBudget) (qSt nIO k : ℕ) (bR : QueryBudget) (qStart qTot m : ℕ)
    (hk : qTot - m = k + 1) (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (hσ : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k) (envHd (envTl (envTl (envTl ρ4)))).1)
    (hpo : envHd (envTl (envTl ρ4)) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl (envTl ρ4))))
    (hinr : envHd (envTl (envTl ρ4)) = .inr (envHd (envTl ρ4)))
    (hpost : ArmShpPost ℓ k y) :
    KindReachSem S ℓ bR qStart qTot m ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2 →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (k + 1))
        ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2 := by
  match ρ4, hσ, hpo, hinr with
  | .cons sh (.cons act (.cons po (.cons top ρ))), hσ, hpo, hinr =>
    dsimp only [envHd_cons, envTl_cons] at hσ hpo hinr
    have hpre : (prepE (MP := MP) (S := S) Γ' b qSt).eval (.cons top ρ) = .inr act :=
      hpo.symm.trans hinr
    obtain ⟨hd, -⟩ := appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act hpre
    have hm := appLiftPrep_inr_meta_mem (stOps ℓ MP) _ _ _ _ _ act hpre
    have hx := liftVal_unliftVal (Pt := Pt)
      ((finArgE (MP := MP) (S := S) Γ').eval (.cons y (.cons sh (.cons act (.cons po
        (.cons top ρ))))))
    have hF := (stOps ℓ MP).appLiftE_eval (finishLocalSmE2EE (S := S) (nInstOf S b qSt))
      (finArgE (MP := MP) (S := S) Γ') _ _ hx.symm
    have hL := atomicListSetE_sub (nInstOf S b qSt)
      (.snd (.fst .v4) : Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') _)
      (.fst (.snd .v4)) (.snd (.snd .v0))
      (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))
    generalize unliftVal _ = x at hx hF
    have hx1 : liftVal (Pt := Pt) x.1 = top.1.1 := by
      have h := congrArg Prod.fst hx
      rw [liftVal_fst] at h
      exact h
    have hxc : liftVal (Pt := Pt) x.2.2.1 = act.2.2 := by
      have h := congrArg (fun p => p.2.2.1) hx
      simp only [liftVal_fst, liftVal_snd] at h
      exact h
    have hxg : liftVal (Pt := Pt) x.2.2.2.2.2 = y.2.1 := by
      have h := congrArg (fun p => p.2.2.2.2.2) hx
      simp only [liftVal_snd] at h
      exact h
    exact fin_core (nInstOf S b qSt) nIO k bR qStart qTot m hk x top.1.1 top.1.2 act.2.2 y.2.1
      hx1 hxc hxg hd hm y.2.2 _ hL.1 hL.2 hσ hpost.1 hpost.2 _ hF

end Fin

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpFin
