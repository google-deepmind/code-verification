/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`trackE`, `trkCtx`, `stOps` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`ShTrackWF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
-- proof-setup: allow-public-import (`compKindAnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter

/-! # Tracker-lookup support post `ShTrackWF` (`HaltedKindStepTrackWF`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepTrackWF

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (B Env Expr Sig Ops Ty atomicSig)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (trackE trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed
  initV1BraidStE initKemFailTrackE initKemFailSessionTrackE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE)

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

private theorem atomicListGetOptE_eval_mem {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (N : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ) {x : t.denote}
    (h : (atomicListGetOptE N lE iE).eval ρ = some x) : x ∈ lE.eval ρ :=
  List.mem_of_mem_take (foldr_opt_mem _ Prod.snd _ rfl (fun _ _ => ite_some_or _ _ _) _ x h)

section Init

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

set_option hygiene false in
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "EMB" => e2eEmbed ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [Inhabited Pt] [Zero Pt] in
private theorem kET {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (hWin : RAMWordWindow w) (e : Expr KO Γ t) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P e
      (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem initV1BraidSt_len (hWin : RAMWordWindow w) (isAlice : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (pqrKeyE : Expr KO Γ _root_.ReductionDsl.BV256) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initV1BraidStE EMB isAlice pqrKeyE) (fun _ v => v.length ≤ 2 ^ 17) := by
  unfold initV1BraidStE
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun _ (o : Option (Option (B (ℓ := ℓ) (Pt := Pt) 32).denote)) =>
      ∀ v₁, o = some (some v₁) → 9 * v₁.length + 1 ≤ 2 ^ 20) ?_
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => Nat.zero_le _)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons none _, _ => Nat.zero_le _
      | .cons (some v) _, ⟨_, hv⟩ => v1_len_le_of_cap20 (hv v rfl))
  refine HaltedKindKSuppExpr.KESuppNF.snd (HaltedKindKSuppAns.KESuppNF.tabledOp_ans hWin _ rfl _
    (by exact trivial) (kET hWin _) fun _ _ _ _ y hy v₁ hv => ?_)
  obtain ⟨_, _⟩ := y; dsimp only at hv; subst hv
  exact bytes_len_le_of_sat (s₁ := 2 ^ 20 + 2) v₁ (hy rfl).2.2

private theorem initKemFailSessionTrack_shTrackWF (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (pqrKeyE : Expr KO Γ _root_.ReductionDsl.BV256) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initKemFailSessionTrackE EMB pqrKeyE) (fun _ sh => ShTrackWF ℓ sh) := by
  unfold initKemFailSessionTrackE initKemFailTrackE
  refine HaltedKindKSuppCong.KESuppNF.pair (Rb := fun _ l => l = []) ?_
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ hx hy => by subst hy; exact ⟨hx, fun _ he => nomatch he⟩
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Rb := fun _ (t : (Ty.prod _
      (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)) _)).denote) =>
      t.2.1.1.length ≤ 2 ^ 17 ∧ t.2.1.2.length ≤ 2 ^ 17) (kET hWin _) ?_ fun _ _ _ _ _ h => h
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Rb := fun _ (t : (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)) _).denote) =>
      t.1.1.length ≤ 2 ^ 17 ∧ t.1.2.length ≤ 2 ^ 17) (kET hWin _) ?_ fun _ _ _ _ _ h => h
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ (t : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)).denote) =>
      t.1.length ≤ 2 ^ 17 ∧ t.2.length ≤ 2 ^ 17) ?_ (kET hWin _) fun _ _ _ _ h _ => h
  exact HaltedKindKSuppCong.KESuppNF.pair (initV1BraidSt_len hWin true _ _)
    (initV1BraidSt_len hWin false _ _) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩

end Init

theorem trackE_shTrackWF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (b : QueryBudget) (qSt : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt)))
    (P : Env (trkCtx S ℓ Pt Γ') → Prop)
    (hSess : ∀ act po top ρ, P (.cons act (.cons po (.cons top ρ))) →
      ∀ sh ∈ top.1.2, ShTrackWF ℓ sh) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P (trackE (S := S) (MP := MP) Γ' b qSt) (fun _ sh => ShTrackWF ℓ sh) := by
  unfold trackE
  exact HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun _ o => ∀ sh, o = some sh → ShTrackWF ℓ sh)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons act (.cons po (.cons top ρ)), hP, sh, hsh =>
        hSess act po top ρ hP sh (atomicListGetOptE_eval_mem _ _ _ _ hsh))
    (initKemFailSessionTrack_shTrackWF (S := S) (MP := MP) (cap := cap) hWin _ _)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons sh _, ⟨_, h⟩ => h sh rfl)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepTrackWF
