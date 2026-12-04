/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.LoopBaseExt

/-!
# Cap-free `exprExtra` core for the shared `finalizeAuthFixedDsl` (`AuthMkSimFinDynX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Every byte comparison inside the finalize condition of `finalizeAuthFixedDsl` (in
`hasDuplicateBytesDsl`, `hasKemPkCollisionAuthDsl`, and `hasBadKemShCrRecordsDsl`) has at least
one operand of length `≤ L`. `pbytesEq` is charged `139 * (min |a| |b| / w + 1)` under
`pqAuthEMF w`, so each comparison costs at most `eqC L := 139 * (L / 64 + 1)`, for every `n`
and with no wire cap. This file bounds the `exprExtra` of the (atomic-lifted) finalize condition
by `exprExtra(xs) + 21 * K'^2 * eqC L`-style polynomials in the loop bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinDynX

open _root_.ReductionDsl (AtomicPureOp Env Expr Ty Var pqAtomicOps)
open _root_.SignalPqxdh (Bytes Setup)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (hasDuplicateBytesDsl bytesBeq boolOr
  hasKemPkCollisionAuthDsl hasBadKemShCrRecordsDsl authHybridStateTy asSpkBundles ahsBase sbPqspkPk
  eLet eAny ahsInitKemRecs ahsRecvKemRecs rkrKemSs ikrKemSs rkrKemCt ikrKemCt ikrPqspkPk rkrPqspkPk
  hasBadSigAuthDsl asSessions aseFresh aseSpkHonest asePqspkHonest authStateTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedVar mapExpr mapOpExpr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra loopX foldrX)
open Computational.Proofs.WordRAM.Compile.InlineOps (withInlineE)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFTbl)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers pqMFTbl)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqEMF_opX_pbytesEq_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (loopX_le_mul)

/-! ## §1. Per-comparison cost -/

/-- Cap-free per-comparison constant at length cap `L`. -/
@[expose] def eqC (L : ℕ) : ℕ := 139 * (L / 64 + 1)

theorem pqAuthEMF_opX_of_pqMFOpB {w : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp)
    (ho : pqMFOpB o = true) (x : (pqAtomicOps.dom o).denote) :
    (pqAuthEMF w).opX o x = (pqEMF w).opX o x := by
  have hc : pqMFTbl w o ≠ none := pqMFOpB_covers w hw o ho
  cases hm : pqMFTbl w o with
  | none => exact absurd hm hc
  | some io =>
    have hAuth : pqAuthMFTbl w o = some io := by
      simp [pqAuthMFTbl, Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse, hm]
    show (withInlineE (loopBase pqAtomicOps) (pqAuthMFTbl w)).opX o x =
      (withInlineE (loopBase pqAtomicOps) (pqMFTbl w)).opX o x
    simp [withInlineE, hAuth, hm]

/-- One `pbytesEq` with a side of length `≤ L` costs at most `eqC L`, at every `64 ≤ w`. -/
theorem opX_pbytesEq_le_eqC {w : ℕ} (hw : 64 ≤ w) (m n : ℕ+) (a b : Bytes) (L : ℕ)
    (h : a.length ≤ L ∨ b.length ≤ L) :
    (pqAuthEMF w).opX (.pbytesEq m n) (a, b) ≤ eqC L := by
  rw [pqAuthEMF_opX_of_pqMFOpB hw (.pbytesEq m n) rfl (a, b)]
  refine (pqEMF_opX_pbytesEq_le w m n a b).trans ?_
  have hmin : min a.length b.length ≤ L := by omega
  have h1 : min a.length b.length / w ≤ min a.length b.length / 64 :=
    Nat.div_le_div_left hw (by decide)
  have h2 : min a.length b.length / 64 ≤ L / 64 := Nat.div_le_div_right hmin
  unfold eqC
  omega

/-! ## §2. Loop helpers -/

theorem foldrX_le_of_mem {α β : Type} (f : α → β → β) (g : α → β → ℕ) (c : ℕ) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, ∀ acc, g x acc ≤ c) → foldrX f g xs z ≤ xs.length * c
  | [], _, _ => Nat.zero_le _
  | x :: xs, z, h => by
    have ih := foldrX_le_of_mem f g c xs z fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self (xs.foldr f z)
    simp only [foldrX, List.length_cons, Nat.succ_mul]; omega

theorem foldrX_take_le {α β : Type} (f : α → β → β) (g : α → β → ℕ) (K c : ℕ) (xs : List α)
    (z : β) (h : ∀ x ∈ xs, ∀ acc, g x acc ≤ c) : foldrX f g (xs.take K) z ≤ K * c := by
  have h1 := foldrX_le_of_mem f g c (xs.take K) z fun x hx => h x (List.mem_of_mem_take hx)
  have h3 : (xs.take K).length ≤ K := by simp only [List.length_take]; omega
  exact h1.trans (Nat.mul_le_mul_right c h3)

/-! ## §3. `hasDuplicateBytesDsl` -/

theorem exprExtra_hasDup_le {w : ℕ} (hw : 64 ≤ w) (m : ℕ+) (K L : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (xs : Expr pqxdhOps Γ (.list (B m))) (ρ : Env (embedCtx Γ))
    (hxs : ∀ x ∈ (mapExpr xs).eval ρ, List.length x ≤ L) :
    exprExtra (pqAuthEMF w) (mapExpr (hasDuplicateBytesDsl m K xs)) ρ ≤
      exprExtra (pqAuthEMF w) (mapExpr xs) ρ + K * (K * eqC L) := by
  simp only [hasDuplicateBytesDsl, bytesBeq, boolOr, mapExpr, mapOpExpr, exprExtra,
    Nat.add_zero, Nat.zero_add, Nat.max_self]
  refine Nat.add_le_add_left (foldrX_take_le _ _ K _ _ _ fun x hx acc => ?_) _
  refine loopX_le_mul K _ _ _ fun y _ => ?_
  exact opX_pbytesEq_le_eqC hw m m x y L (Or.inl (hxs x hx))

/-! ## §4. `hasKemPkCollisionAuthDsl` and `hasBadKemShCrRecordsDsl` -/

theorem exprExtra_hasKemPk_le {w : ℕ} (hw : 64 ≤ w) (K L : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (v : Var Γ authHybridStateTy)
    (ρ : Env (embedCtx Γ))
    (h : ∀ e ∈ ((Expr.var (O := pqAtomicOps) (embedVar v)).eval ρ).1.2.2.2.1,
      List.length e.2.2.2.2.2.1 ≤ L) :
    exprExtra (pqAuthEMF w) (mapExpr (hasKemPkCollisionAuthDsl K (.var v))) ρ ≤
      K * (K * eqC L) := by
  unfold hasKemPkCollisionAuthDsl
  refine (exprExtra_hasDup_le hw 1568 K L _ ρ ?_).trans ?_
  · intro x hx
    simp only [mapExpr, asSpkBundles, ahsBase, sbPqspkPk, Expr.eval, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact h e (List.mem_of_mem_take he)
  · have h0 : exprExtra (pqAuthEMF w)
        (mapExpr (Expr.mapB K (asSpkBundles (ahsBase (.var v))) (sbPqspkPk (.snd (.var .zero)))))
        ρ = 0 := by
      simp only [mapExpr, asSpkBundles, ahsBase, sbPqspkPk, exprExtra, loopX]
      simp
    omega

theorem exprExtra_hasBadKemShCr_le {w : ℕ} (hw : 64 ≤ w) (K L : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (v : Var Γ authHybridStateTy)
    (ρ : Env (embedCtx Γ))
    (hI : ∀ r ∈ ((Expr.var (O := pqAtomicOps) (embedVar v)).eval ρ).2.1,
      List.length r.2.2.1 ≤ L ∧ List.length r.2.2.2 ≤ L)
    (hR : ∀ r ∈ ((Expr.var (O := pqAtomicOps) (embedVar v)).eval ρ).2.2.1,
      List.length r.2.2.1 ≤ L) :
    exprExtra (pqAuthEMF w) (mapExpr (hasBadKemShCrRecordsDsl K (.var v))) ρ ≤
      K * (K * (3 * eqC L)) := by
  simp only [hasBadKemShCrRecordsDsl, eLet, eAny, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v, bytesBeq, boolOr,
    ahsInitKemRecs, ahsRecvKemRecs, rkrKemSs, ikrKemSs, rkrKemCt, ikrKemCt, ikrPqspkPk,
    rkrPqspkPk, mapExpr, mapOpExpr, exprExtra, Nat.add_zero, Nat.zero_add, Nat.zero_max]
  refine loopX_le_mul K _ _ _ fun i hi => ?_
  refine loopX_le_mul K _ _ _ fun r hr => ?_
  have hi' : i ∈ ((Expr.var (O := pqAtomicOps) (embedVar v)).eval ρ).2.1 := List.mem_of_mem_take hi
  have hr' : r ∈ ((Expr.var (O := pqAtomicOps) (embedVar v)).eval ρ).2.2.1 :=
    List.mem_of_mem_take hr
  have h1 := opX_pbytesEq_le_eqC hw 32 32 r.2.2.2.2.2 i.2.2.2 L (Or.inr (hI i hi').2)
  have h2 := opX_pbytesEq_le_eqC hw 1568 1568 r.2.2.2.2.1 i.2.2.1 L (Or.inr (hI i hi').1)
  have h3 := opX_pbytesEq_le_eqC hw 1568 1568 i.2.1 r.2.2.1 L (Or.inr (hR r hr'))
  calc _ ≤ eqC L + (eqC L + eqC L) := Nat.add_le_add h1 (Nat.add_le_add h2 h3)
    _ = 3 * eqC L := by omega

/-! ## §5. The finalize condition -/

theorem exprExtra_hasBadSig_eq_zero {w : ℕ} (K : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (v : Var Γ authHybridStateTy)
    (ρ : Env (embedCtx Γ)) :
    exprExtra (pqAuthEMF w) (mapExpr (hasBadSigAuthDsl K (.var v))) ρ = 0 := by
  simp only [hasBadSigAuthDsl, asSessions, ahsBase, aseFresh, aseSpkHonest, asePqspkHonest, boolOr,
    mapExpr, exprExtra, loopX]
  simp

/-- The `.ite` condition of `finalizeAuthFixedBodyDsl` (atomic lift), cap-free. -/
@[expose] def finCondE (S : Setup) (K : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} :
    Expr pqxdhOps (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) .bool :=
  boolOr
    (boolOr
      (boolOr
        (hasDuplicateBytesDsl 32 (4 * min K S.N_dh) (.var .zero))
        (hasBadSigAuthDsl K (.var (.succ (.succ .zero)))))
      (hasKemPkCollisionAuthDsl K (.var (.succ (.succ .zero)))))
    (hasBadKemShCrRecordsDsl K (.var (.succ (.succ .zero))))

/-- Polynomial bound on the finalize condition. -/
@[expose] def finCondX (S : Setup) (K L : ℕ) : ℕ :=
  (4 * min K S.N_dh) * ((4 * min K S.N_dh) * eqC L) + K * (K * eqC L) + K * (K * (3 * eqC L))

theorem exprExtra_finCond_le {w : ℕ} (hw : 64 ≤ w) (S : Setup) (K L : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (ρ : Env (embedCtx (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ)))
    (hxs : ∀ x ∈ (Expr.var (O := pqAtomicOps) (embedVar (.zero :
      Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _))).eval ρ,
      List.length x ≤ L)
    (hK : ∀ e ∈ ((Expr.var (O := pqAtomicOps) (embedVar (.succ (.succ .zero) :
      Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _))).eval
        ρ).1.2.2.2.1, List.length e.2.2.2.2.2.1 ≤ L)
    (hI : ∀ r ∈ ((Expr.var (O := pqAtomicOps) (embedVar (.succ (.succ .zero) :
      Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _))).eval
        ρ).2.1, List.length r.2.2.1 ≤ L ∧ List.length r.2.2.2 ≤ L)
    (hR : ∀ r ∈ ((Expr.var (O := pqAtomicOps) (embedVar (.succ (.succ .zero) :
      Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _))).eval
        ρ).2.2.1, List.length r.2.2.1 ≤ L) :
    exprExtra (pqAuthEMF w) (mapExpr (finCondE S K (Γ := Γ))) ρ ≤ finCondX S K L := by
  have h1 := exprExtra_hasDup_le hw 32 (4 * min K S.N_dh) L (.var .zero) ρ hxs
  have h2 := exprExtra_hasBadSig_eq_zero (w := w) K (.succ (.succ .zero)) ρ
  have h3 := exprExtra_hasKemPk_le hw K L (.succ (.succ .zero)) ρ hK
  have h4 := exprExtra_hasBadKemShCr_le hw K L (.succ (.succ .zero)) ρ hI hR
  have h0 : exprExtra (pqAuthEMF w) (mapExpr (Expr.var (O := pqxdhOps)
      (.zero : Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _)))
      ρ = 0 := rfl
  simp only [finCondE, boolOr, mapExpr, exprExtra, Nat.zero_max] at h1 h2 h3 h4 h0 ⊢
  unfold finCondX
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinDynX
