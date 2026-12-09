/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`HaltedDrStepOps`, `prepLocalSmE2EE` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
-- proof-setup: allow-public-import (`KindReachSem` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit

/-!
# Ghost-state extraction through the halted DR-step `prep` (`HaltedKindPrepGhostSem`, #66 Track B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem

open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.ReductionDsl (Ty Env Expr atomicSig atomicE2EOps)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eSig e2eOps GhostStT smQT smRT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal liftVal_heq
  liftTy_denote_eq)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listGetOptE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmInTy prepLocalSmCtxTy
  prepLocalSmE2EE)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy packSmRespEnc)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindReachSem
  KindAnsSemSm)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem foldr_opt_mem {α β : Type} (f : α → β → β) (g : β → Option α) (init : β)
    (hinit : g init = none) (hf : ∀ x acc, g (f x acc) = some x ∨ g (f x acc) = g acc) :
    ∀ (xs : List α) (y : α), g (xs.foldr f init) = some y → y ∈ xs
  | [], _, h => by simp only [List.foldr_nil, hinit] at h; cases h
  | x :: xs, y, h => by
    rw [List.foldr_cons] at h
    rcases hf x (xs.foldr f init) with hx | hx <;> rw [hx] at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (foldr_opt_mem f g init hinit hf xs y h)

private theorem ite_some_or {α : Type} (c : Prop) [Decidable c] (y : α) (a : Option α) :
    (if c then some y else a) = some y ∨ (if c then some y else a) = a := by
  by_cases hc : c <;> simp [hc]

theorem listGetOptE_eval_mem {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (N : ℕ) (lE : Expr O Γ (.list t))
    (iE : Expr O Γ .nat) (ρ : Env Γ) {x : t.denote}
    (h : (listGetOptE N lE iE).eval ρ = some x) : x ∈ lE.eval ρ :=
  List.mem_of_mem_take (foldr_opt_mem _ Prod.snd _ rfl (fun _ _ => ite_some_or _ _ _) _ x h)

private theorem ite_inv {O : _root_.ReductionDsl.Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  split_ifs at h <;> [exact Or.inl h; exact Or.inr h]

private theorem caseOpt_inv {O : _root_.ReductionDsl.Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t u : Ty (e2eSig ℓ)} {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u}
    {ρ : Env Γ} {v : u.denote} (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => exact Or.inl (by simpa only [Expr.eval, ho] using h)
  | some y => exact Or.inr ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private theorem prepLocalSmE2EE_eval_inr_mem (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) (p : (Ty.prod (e2eGsTy ℓ)
      (.prod smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inr p) :
    p.2.2.1 ∈ x.1.2.2.2.1 ∧ p.2.2.1.2.2.2.2.2 = some p.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hd, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hg, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  obtain rfl := Sum.inr.inj h; exact ⟨listGetOptE_eval_mem _ _ _ _ hd, hg⟩

private theorem prepLocalSmE2EE_eval_inl_ans (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) (p : (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    p.1 = packSmRespEnc (ℓ := ℓ) (none, none, none) := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; rfl
  rcases ite_inv h with h | h; · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; rfl
  exact (Sum.inr_ne_inl h).elim

private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

variable (ops : HaltedDrStepOps ℓ Pt P C K decT encT)

theorem appLiftPrep_inr_mem {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inr pa) :
    pa.2.2.1 ∈ (argE.eval ρ).1.2.2.2.1 ∧ pa.2.2.1.2.2.2.2.2 = some pa.1 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h; rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inl _ => rw [hr] at h; cases h
  | inr p =>
    rw [hr] at h; obtain rfl := Sum.inr.inj h
    obtain ⟨hmem, hg⟩ := prepLocalSmE2EE_eval_inr_mem qStart nCorr nPrins x p hr
    obtain ⟨_, _, ⟨_, _, _, _, _, _⟩, _⟩ := p; obtain ⟨⟨_, _, _, _, _⟩, _⟩ := x
    dsimp only at hmem hg; subst hg; exact ⟨List.mem_map_of_mem hmem, rfl⟩

theorem appLiftPrep_inl_ans {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa) :
    pa.1 = (none, (none, none)) := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr _ => rw [hr] at h; cases h
  | inl p =>
    rw [hr] at h; obtain rfl := Sum.inl.inj h
    have h1 := prepLocalSmE2EE_eval_inl_ans qStart nCorr nPrins x p hr
    obtain ⟨_, _⟩ := p; dsimp only at h1; subst h1; rfl

theorem appLiftPrep_inl_ansSem {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa)
    (qTot m : ℕ) : KindAnsSemSm ℓ qTot m (Pt := Pt) pa.1 := by
  have h1 := appLiftPrep_inl_ans ops qStart nCorr nPrins argE ρ pa h
  exact ⟨fun _ _ _ ht => (by rw [h1] at ht; cases ht), fun _ hg => by rw [h1] at hg; cases hg⟩

theorem appLiftPrep_inr_ghostWFW {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inr pa)
    (b : QueryBudget) (qS qTot m : ℕ) (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote)
    (hs : (argE.eval ρ).1 = s.1) (hR : KindReachSem S ℓ b qS qTot m s) :
    GhostSnapWFW (qTot - m) pa.1.1.1 ∧ GhostSnapWFW (qTot - m) pa.1.1.2 := by
  obtain ⟨hmem, hg⟩ := appLiftPrep_inr_mem ops qStart nCorr nPrins argE ρ pa h
  rw [hs] at hmem; exact hR.2.1 _ hmem pa.1 hg

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
