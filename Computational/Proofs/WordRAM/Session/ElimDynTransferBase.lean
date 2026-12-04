/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryRest -- proof-setup: allow-public-import RestQ, Iface.addRest, Comp.inlR, liftC, liftE, withOpQ appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize -- proof-setup: allow-public-import compNodes, exprNodes appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeReq -- proof-setup: allow-public-import ExtR appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import exactX, CompXB, ExtCode, ExtCodeC appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import compQFit appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import QueryCode, SampCode, asmExtCodeC appear in public signatures
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA -- proof-setup: allow-public-import GsuppFiniteAll appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampC, reSampI, reSampR, reSampR2 appear in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase -- proof-setup: allow-public-import PureOpLift, elimDynComp, instDynComp appear in public signatures
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG

/-!
# Dynamic `(idA, idB)` Compiler Transfer — Base (`renameM`, `reSampC`, & `Comp.inlR`, `ElimDynTransferBase`)

**Not trusted.** Extracted base structural lemmas (`exactX_le_of_compXB`, `eDepth`/`cDepth`,
`renameM`, `reSampC_elimDynComp`, and `Comp.inlR` reductions) shared between `s3` (`#47`) and
`s4` (`#56`, `#59`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec IdKey Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig
  fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec get_liftRen liftRen slotOtccaCodec
  slotOtccaTargetIface wireOtccaTargetIface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed guardQ inlRed inlRed2 liftC liftE liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprLen exprReq foldrX
  loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT PureOpLift appendEnv botVar
  defaultIdKey dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed2 instDynComp
  instDynExpr instDynExpr_cost instDynRed instDynRed2 noLIdsC noLIdsE pureOpLiftFig8 pureOpLiftFs
  pureOpLiftSession qFree_elimDynExpr_eq ren2 ren3 ren4 wkBotVar)

namespace Computational.Proofs.WordRAM.Session.ElimDynTransferBase

theorem nat_sSup_le {S : Set ℕ} {M : ℕ} (h : ∀ v ∈ S, v ≤ M) : sSup S ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le hne h

private theorem loopX_mono {α : Type} :
    ∀ (K : ℕ) (xs : List α) {f g : α → ℕ},
      (∀ x ∈ xs.take K, f x ≤ g x) → loopX K xs f ≤ loopX K xs g
  | 0, _, _, _, _ | _ + 1, [], _, _, _ => le_rfl
  | K + 1, x :: xs, f, g, h => by
      simp only [List.take_succ_cons] at h
      have hx := h x (List.mem_cons_self ..)
      have htl := loopX_mono K xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      exact Nat.add_le_add hx htl

theorem loopX_le_add_const {α : Type} :
    ∀ (K : ℕ) (xs : List α) (f g : α → ℕ) (C : ℕ),
      (∀ x ∈ xs.take K, f x ≤ g x + C) → loopX K xs f ≤ loopX K xs g + K * C
  | 0, _, _, _, _, _ | _ + 1, [], _, _, _, _ => by simp [loopX]
  | K + 1, x :: xs, f, g, C, h => by
      simp only [List.take_succ_cons] at h
      have hx := h x (List.mem_cons_self ..)
      have htl := loopX_le_add_const K xs f g C fun y hy => h y (List.mem_cons_of_mem _ hy)
      change f x + loopX K xs f ≤ g x + loopX K xs g + (K + 1) * C
      rw [Nat.succ_mul]; omega

theorem bdd_fold_local {α β : Type} (K : ℕ) (L : List α) (U : ℕ → Set β)
    (g : α → β → ℕ) (hU : ∀ k, (U k).Finite) :
    BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)) |>.mono ?_
  rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

section Core

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `exactX` is the least `CompXB` bound (unconditionally, with zero finiteness hypotheses). -/
theorem exactX_le_of_compXB {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E EC cm X) : ∀ ρ, exactX A E EC cm ρ ≤ X ρ := by
  induction hX with
  | ret _ _ h | sample _ _ _ h | query _ _ _ h => exact h
  | bind c k _ _ X _ _ h ihc ihk =>
      intro ρ; dsimp only [exactX]
      have hc := (ihc ρ).trans (h ρ).1
      have hsup : sSup ((fun x => exactX A E EC k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤
          X ρ - exactX A E EC c ρ := nat_sSup_le fun _ ⟨x, hx, he⟩ => by
        subst he; have h1 := ihc ρ; have h2 := ihk (.cons x ρ); have h3 := (h ρ).2 x hx; dsimp only; omega
      omega
  | ite b _ _ _ _ _ _ _ h ihc ihd =>
      intro ρ; dsimp only [exactX]; split_ifs with hb
      · exact (Nat.add_le_add_left (ihc ρ) _).trans (by simpa [hb] using h ρ)
      · exact (Nat.add_le_add_left (ihd ρ) _).trans (by simpa [hb] using h ρ)
  | caseOpt e _ _ _ _ _ _ _ h ihn ihs =>
      intro ρ; dsimp only [exactX]; have h0 := h ρ
      cases he : e.eval ρ with
      | none => simp only [he, Option.elim_none] at h0 ⊢; exact (Nat.add_le_add_left (ihn ρ) _).trans h0
      | some v => simp only [he, Option.elim_some] at h0 ⊢; exact (Nat.add_le_add_left (ihs (.cons v ρ)) _).trans h0
  | caseSum e _ _ _ _ _ _ _ h ihl ihr =>
      intro ρ; dsimp only [exactX]; have h0 := h ρ
      cases he : e.eval ρ with
      | inl a => simp only [he, Sum.elim_inl] at h0 ⊢; exact (Nat.add_le_add_left (ihl (.cons a ρ)) _).trans h0
      | inr b => simp only [he, Sum.elim_inr] at h0 ⊢; exact (Nat.add_le_add_left (ihr (.cons b ρ)) _).trans h0
  | iter n _ _ _ _ _ _ hY h ihb =>
      intro ρ; dsimp only [exactX]
      refine (Nat.add_le_add_left (Nat.mul_le_mul_left n (nat_sSup_le fun _ hv => ?_)) _).trans (h ρ)
      rcases hv with ⟨k, hk, a, ha, rfl⟩; exact (ihb (.cons a ρ)).trans (hY ρ k hk a ha)
  | findM K l _ _ _ _ h ih | anyM K l _ _ _ _ h ih | mapM K l _ _ _ _ h ih =>
      intro ρ; dsimp only [exactX]
      exact (Nat.add_le_add_left (loopX_mono K (l.eval ρ) fun x _ => ih (.cons x ρ)) _).trans (h ρ)
  | consumeFirstM K l _ _ _ _ _ h ihp =>
      intro ρ; dsimp only [exactX]
      exact (Nat.add_le_add_left (loopX_mono K (l.eval ρ) fun x _ => Nat.add_le_add_right (ihp (.cons x ρ)) _) _).trans (h ρ)
  | foldM K _ _ _ _ _ _ _ hY h ihf =>
      intro ρ; dsimp only [exactX]
      refine (Nat.add_le_add_left (Nat.mul_le_mul_left K (nat_sSup_le fun _ hv => ?_)) _).trans (h ρ)
      rcases hv with ⟨k, hk, x, hx, acc, ha, rfl⟩; exact (ihf (.cons x (.cons acc ρ))).trans (hY ρ k hk x hx acc ha)

/-- Tree-depth measure for `exprReq` (`max` on built-ins, `+` only on `findB`/`anyB`/`mapB`/`foldrB`). -/
@[expose] def eDepth : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a =>
      eDepth a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => max (eDepth a) (eDepth b) + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      max (eDepth c) (max (eDepth a) (eDepth b)) + 1
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => eDepth a + eDepth b + 1
  | _, _, .foldrB _ a b c => eDepth a + eDepth b + eDepth c + 1

/-- Tree-depth measure for `compReq` (`max` over sequential `.bind` and all `asmExtCodeC` holes). -/
@[expose] def cDepth : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => eDepth e + 1
  | _, _, .bind c k => max (cDepth c) (cDepth k) + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      max (eDepth b) (max (cDepth c) (cDepth d)) + 1
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      max (eDepth e) (cDepth b) + 1
  | _, _, .consumeFirstM _ l p m => max (eDepth l) (max (cDepth p) (eDepth m)) + 1
  | _, _, .foldM _ l z f => max (eDepth l) (max (eDepth z) (cDepth f)) + 1

theorem exprReq_le_eDepth (E : ExtCode O) (hR : ExtR 7 E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprReq E e ≤ 7 * eDepth e := by
  intro Γ t e; induction e with
  | findB K a b _ _ => have := hR.findB K (exprReq E a) (exprReq E b); simp only [exprReq, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | anyB K a b _ _ => have := hR.anyB K (exprReq E a) (exprReq E b); simp only [exprReq, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | mapB K a b _ _ => have := hR.mapB K (exprReq E a) (exprReq E b); simp only [exprReq, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | foldrB K a b c _ _ _ => have := hR.foldrB K (exprReq E a) (exprReq E b) (exprReq E c); simp only [exprReq, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | op o a _ => have := hR.op o (exprReq E a); simp only [exprReq, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | _ => simp only [exprReq, eDepth, Nat.mul_add, Nat.mul_one] at *; omega

theorem compReq_asm_le_cDepth (E : ExtCode O) (hR : ExtR 7 E) (sc : SampCode I) (qc : QueryCode I)
    (hsc : ∀ s, sc.rS s ≤ 5) (hqc : ∀ g, qc.rQ g ≤ 5) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm ≤ 7 * cDepth cm := by
  intro Γ t cm; set EC := asmExtCodeC (O := O) sc qc concreteCompMapCfmCode
  induction cm with
  | ret e => have := exprReq_le_eDepth E hR e; change exprReq E e ≤ 7 * (eDepth e + 1); omega
  | bind _ _ _ _ => change max _ _ ≤ 7 * (max _ _ + 1); omega
  | ite b _ _ _ _ => have := exprReq_le_eDepth E hR b; change max 2 (max (exprReq E b + 1) (max _ _)) ≤ 7 * (max (eDepth b) (max _ _) + 1); omega
  | caseOpt e _ _ _ _ => have := exprReq_le_eDepth E hR e; change max 4 (max (exprReq E e + 1) (max _ (_ + 3))) ≤ 7 * (max (eDepth e) (max _ _) + 1); omega
  | caseSum e _ _ _ _ => have := exprReq_le_eDepth E hR e; change max 4 (max (exprReq E e + 1) (max (_ + 3) (_ + 3))) ≤ 7 * (max (eDepth e) (max _ _) + 1); omega
  | sample s e => have := exprReq_le_eDepth E hR e; have := hsc s; change max 3 (max (exprReq E e + 1) (sc.rS s + 2)) ≤ 7 * (eDepth e + 1); omega
  | query g e => have := exprReq_le_eDepth E hR e; have := hqc g; change max 3 (max (exprReq E e + 1) (qc.rQ g + 2)) ≤ 7 * (eDepth e + 1); omega
  | iter _ e _ _ => have := exprReq_le_eDepth E hR e; change max 3 (max (exprReq E e + 1) (_ + 3)) ≤ 7 * (max (eDepth e) _ + 1); omega
  | findM _ l _ _ | anyM _ l _ _ => have := exprReq_le_eDepth E hR l; change max 6 (max (exprReq E l + 1) (_ + 5)) ≤ 7 * (max (eDepth l) _ + 1); omega
  | mapM _ l _ _ => have := exprReq_le_eDepth E hR l; change max (exprReq E l) (_ + 4) ≤ 7 * (max (eDepth l) _ + 1); omega
  | consumeFirstM _ l _ m _ => have := exprReq_le_eDepth E hR l; have := exprReq_le_eDepth E hR m; change max 7 (max (exprReq E l + 1) (max (_ + 6) (exprReq E m + 6))) ≤ 7 * (max (eDepth l) (max _ (eDepth m)) + 1); omega
  | foldM _ l z _ _ => have := exprReq_le_eDepth E hR l; have := exprReq_le_eDepth E hR z; change max 6 (max (exprReq E l + 1) (max (exprReq E z + 2) (_ + 5))) ≤ 7 * (max (eDepth l) (max (eDepth z) _) + 1); omega

/-! ### `renameM`, `reSampC`, and `Comp.inlR` Structural Equalities -/

theorem eDepth_renameM :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      eDepth (e.renameM ξ) = eDepth e := by
  intro Γ Δ ξ t e; induction e generalizing Δ <;> simp only [Expr.renameM, eDepth, *]

theorem cDepth_renameM :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      cDepth (c.renameM ξ) = cDepth c := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp only [Comp.renameM, cDepth, eDepth_renameM, *]

theorem exprNodes_renameM :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      exprNodes (e.renameM ξ) = exprNodes e := by
  intro Γ Δ ξ t e; induction e generalizing Δ <;> simp only [Expr.renameM, exprNodes, *]

theorem compNodes_renameM :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      compNodes (c.renameM ξ) = compNodes c := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp only [Comp.renameM, compNodes, exprNodes_renameM, *]

theorem wireEval_renameM_eq :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t)
      {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      wireEval (c.renameM ξ) ρ₂ = wireEval c ρ₁ := by
  intro Γ Δ ξ t c; induction c generalizing Δ with
  | ret e | sample _ e | query _ e => intro _ _ h; dsimp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e h]
  | bind _ _ ihc ihk =>
      intro _ _ h; simp only [Comp.renameM, wireEval, ihc ξ h]
      exact bind_congr fun x => ihk (liftRen ξ) (get_liftRen h x)
  | ite b _ _ ihc ihd =>
      intro _ _ h; simp only [Comp.renameM, wireEval, Expr.renameM_eval b h]
      split_ifs <;> [exact ihc ξ h; exact ihd ξ h]
  | caseOpt e _ _ ihn ihs =>
      intro ρ₁ _ h; simp only [Comp.renameM, wireEval, Expr.renameM_eval e h]
      cases e.eval ρ₁ with | none => exact ihn ξ h | some x => exact ihs (liftRen ξ) (get_liftRen h x)
  | caseSum e _ _ ihl ihr =>
      intro ρ₁ _ h; simp only [Comp.renameM, wireEval, Expr.renameM_eval e h]
      cases e.eval ρ₁ with | inl x => exact ihl (liftRen ξ) (get_liftRen h x) | inr y => exact ihr (liftRen ξ) (get_liftRen h y)
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      intro _ _ h
      have hb : (fun x => wireEval _ (.cons x _)) = _ := funext fun x => ih (liftRen ξ) (get_liftRen h x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e h, hb]
  | consumeFirstM _ l _ mk ihp =>
      intro _ _ h
      have hp : (fun x => wireEval _ (.cons x _)) = _ := funext fun x => ihp (liftRen ξ) (get_liftRen h x)
      have hmk : (fun x => (mk.renameM (liftRen ξ)).eval (.cons x _)) = _ := funext fun x => Expr.renameM_eval mk (get_liftRen h x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l h, hp, hmk]
  | foldM _ l z _ ihf =>
      intro _ _ h
      have hf : (fun x acc => wireEval _ (.cons x (.cons acc _))) = _ :=
        funext fun x => funext fun acc => ihf (liftRen (liftRen ξ)) (get_liftRen (get_liftRen h acc) x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l h, Expr.renameM_eval z h, hf]

theorem exprFitsW_renameM_iff (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t)
      {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      (exprFitsW w enc (e.renameM ξ) ρ₂ ↔ exprFitsW w enc e ρ₁) := by
  intro Γ Δ ξ t e; induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intros; simp [Expr.renameM, exprFitsW]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih | op _ a ih =>
      intro _ _ h; simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a h, ih ξ h]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
      intro _ _ h; simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a h, Expr.renameM_eval b h, iha ξ h, ihb ξ h]
  | letE a _ iha ihb =>
      intro ρ₁ _ h; have hb := ihb (liftRen ξ) (get_liftRen h (a.eval ρ₁))
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a h, iha ξ h, hb]
  | ite c _ _ ihc iha ihb =>
      intro _ _ h; simp only [Expr.renameM, exprFitsW, Expr.renameM_eval c h, ihc ξ h]
      split_ifs <;> simp only [iha ξ h, ihb ξ h]
  | caseOpt c _ _ ihc iha ihb =>
      intro ρ₁ _ h; simp only [Expr.renameM, exprFitsW, Expr.renameM_eval c h, ihc ξ h]
      cases c.eval ρ₁ with | none => simp only [iha ξ h] | some x => simp only [ihb (liftRen ξ) (get_liftRen h x)]
  | caseSum c _ _ ihc iha ihb =>
      intro ρ₁ _ h; simp only [Expr.renameM, exprFitsW, Expr.renameM_eval c h, ihc ξ h]
      cases c.eval ρ₁ with | inl x => simp only [iha (liftRen ξ) (get_liftRen h x)] | inr y => simp only [ihb (liftRen ξ) (get_liftRen h y)]
  | tset _ _ _ ihc iha ihb => intro _ _ h; simp only [Expr.renameM, exprFitsW, ihc ξ h, iha ξ h, ihb ξ h]
  | findB _ a _ iha ihb | anyB _ a _ iha ihb | mapB _ a _ iha ihb =>
      intro _ _ h; have hb : ∀ x, _ ↔ _ := fun x => ihb (liftRen ξ) (get_liftRen h x)
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a h, iha ξ h, hb]
  | foldrB _ a b c iha ihb ihc =>
      intro _ _ h
      have hc : ∀ x acc, _ ↔ _ := fun x acc => ihc (liftRen (liftRen ξ)) (get_liftRen (get_liftRen h acc) x)
      have hce : (fun x acc => (c.renameM (liftRen (liftRen ξ))).eval (.cons x (.cons acc _))) = _ :=
        funext fun x => funext fun acc => Expr.renameM_eval c (get_liftRen (get_liftRen h acc) x)
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a h, Expr.renameM_eval b h, iha ξ h, ihb ξ h, hc, hce]

theorem compFitsW_renameM_iff (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t)
      {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      (compFitsW w enc A (c.renameM ξ) ρ₂ ↔ compFitsW w enc A c ρ₁) := by
  intro Γ Δ ξ t c; induction c generalizing Δ with
  | ret e | sample _ e | query _ e =>
      intro _ _ h; simp only [Comp.renameM, compFitsW, Expr.renameM_eval e h, exprFitsW_renameM_iff w enc ξ e h]
  | bind c _ ihc ihk =>
      intro _ _ h; have hk : ∀ x, _ ↔ _ := fun x => ihk (liftRen ξ) (get_liftRen h x)
      simp only [Comp.renameM, compFitsW, wireEval_renameM_eq ξ c h, ihc ξ h, hk]
  | ite b _ _ ihc ihd =>
      intro _ _ h; simp only [Comp.renameM, compFitsW, Expr.renameM_eval b h, exprFitsW_renameM_iff w enc ξ b h]
      split_ifs <;> simp only [ihc ξ h, ihd ξ h]
  | caseOpt e _ _ ihn ihs =>
      intro ρ₁ _ h; simp only [Comp.renameM, compFitsW, Expr.renameM_eval e h, exprFitsW_renameM_iff w enc ξ e h]
      cases e.eval ρ₁ with | none => simp only [ihn ξ h] | some x => simp only [ihs (liftRen ξ) (get_liftRen h x)]
  | caseSum e _ _ ihl ihr =>
      intro ρ₁ _ h; simp only [Comp.renameM, compFitsW, Expr.renameM_eval e h, exprFitsW_renameM_iff w enc ξ e h]
      cases e.eval ρ₁ with | inl x => simp only [ihl (liftRen ξ) (get_liftRen h x)] | inr y => simp only [ihr (liftRen ξ) (get_liftRen h y)]
  | iter _ e body ihb =>
      intro _ _ h; have hb : ∀ a, _ ↔ _ := fun a => ihb (liftRen ξ) (get_liftRen h a)
      have hbw : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a _)) = _ :=
        funext fun a => wireEval_renameM_eq (liftRen ξ) body (get_liftRen h a)
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e h, exprFitsW_renameM_iff w enc ξ e h, hb, hbw]
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      intro _ _ h; have hp : ∀ x, _ ↔ _ := fun x => ihp (liftRen ξ) (get_liftRen h x)
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l h, exprFitsW_renameM_iff w enc ξ l h, hp]
  | consumeFirstM _ l _ mk ihp =>
      intro _ _ h; have hp : ∀ x, _ ↔ _ := fun x => ihp (liftRen ξ) (get_liftRen h x)
      have hmk : ∀ x, _ ↔ _ := fun x => exprFitsW_renameM_iff w enc (liftRen ξ) mk (get_liftRen h x)
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l h, exprFitsW_renameM_iff w enc ξ l h, hp, hmk]
  | foldM _ l z f ihf =>
      intro _ _ h
      have hf : ∀ x acc, _ ↔ _ := fun x acc => ihf (liftRen (liftRen ξ)) (get_liftRen (get_liftRen h acc) x)
      have hfw : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc _))) = _ :=
        funext fun x => funext fun acc => wireEval_renameM_eq (liftRen (liftRen ξ)) f (get_liftRen (get_liftRen h acc) x)
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l h, Expr.renameM_eval z h,
        exprFitsW_renameM_iff w enc ξ l h, exprFitsW_renameM_iff w enc ξ z h, hf, hfw]

theorem compQFit_renameM_iff (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t)
      {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      (compQFit A Q (c.renameM ξ) ρ₂ ↔ compQFit A Q c ρ₁) := by
  intro Γ Δ ξ t c; induction c generalizing Δ with
  | ret _ | sample _ _ => intros; simp [Comp.renameM, compQFit]
  | query _ e => intro _ _ h; simp only [Comp.renameM, compQFit, Expr.renameM_eval e h]
  | bind c _ ihc ihk =>
      intro _ _ h; have hk : ∀ x, _ ↔ _ := fun x => ihk (liftRen ξ) (get_liftRen h x)
      simp only [Comp.renameM, compQFit, wireEval_renameM_eq ξ c h, ihc ξ h, hk]
  | ite b _ _ ihc ihd =>
      intro _ _ h; simp only [Comp.renameM, compQFit, Expr.renameM_eval b h]; split_ifs <;> simp only [ihc ξ h, ihd ξ h]
  | caseOpt e _ _ ihn ihs =>
      intro ρ₁ _ h; simp only [Comp.renameM, compQFit, Expr.renameM_eval e h]
      cases e.eval ρ₁ with | none => exact ihn ξ h | some x => exact ihs (liftRen ξ) (get_liftRen h x)
  | caseSum e _ _ ihl ihr =>
      intro ρ₁ _ h; simp only [Comp.renameM, compQFit, Expr.renameM_eval e h]
      cases e.eval ρ₁ with | inl x => exact ihl (liftRen ξ) (get_liftRen h x) | inr y => exact ihr (liftRen ξ) (get_liftRen h y)
  | iter _ e body ihb =>
      intro _ _ h; have hb : ∀ a, _ ↔ _ := fun a => ihb (liftRen ξ) (get_liftRen h a)
      have hbw : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a _)) = _ :=
        funext fun a => wireEval_renameM_eq (liftRen ξ) body (get_liftRen h a)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e h, hb, hbw]
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp | consumeFirstM _ l _ _ ihp =>
      intro _ _ h; have hp : ∀ x, _ ↔ _ := fun x => ihp (liftRen ξ) (get_liftRen h x)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l h, hp]
  | foldM _ l z f ihf =>
      intro _ _ h
      have hf : ∀ x acc, _ ↔ _ := fun x acc => ihf (liftRen (liftRen ξ)) (get_liftRen (get_liftRen h acc) x)
      have hfw : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc _))) = _ :=
        funext fun x => funext fun acc => wireEval_renameM_eq (liftRen (liftRen ξ)) f (get_liftRen (get_liftRen h acc) x)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l h, Expr.renameM_eval z h, hf, hfw]

theorem exprExtra_renameM_eq (E : ExtCode O) :
    ∀ {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u}
      {t : Ty S} (e : Expr O Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      exprExtra E (e.renameM ξ) ρ₂ = exprExtra E e ρ₁ := by
  intro Γ Δ ξ t e; induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intros; rfl
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => intro _ _ hξ; exact iha hξ
  | op _ a iha => intro _ _ hξ; dsimp only [Expr.renameM, exprExtra]; rw [iha hξ, Expr.renameM_eval a hξ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      intro _ _ hξ; dsimp only [Expr.renameM, exprExtra]; rw [iha hξ, ihb hξ]
  | letE a _ iha ihb => intro _ _ hξ; dsimp only [Expr.renameM, exprExtra]; rw [iha hξ, Expr.renameM_eval a hξ, ihb (get_liftRen hξ _)]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb => intro _ _ hξ; dsimp only [Expr.renameM, exprExtra]; rw [ihc hξ, iha hξ, ihb hξ]
  | caseOpt e _ _ ihe ihn ihs =>
      intro ρ₁ _ hξ; dsimp only [Expr.renameM, exprExtra]; rw [ihe hξ, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ <;> [exact congrArg (_ + ·) (ihn hξ); exact congrArg (_ + ·) (ihs (get_liftRen hξ _))]
  | caseSum e _ _ ihe ihl ihr =>
      intro ρ₁ _ hξ; dsimp only [Expr.renameM, exprExtra]; rw [ihe hξ, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ <;> [exact congrArg (_ + ·) (ihl (get_liftRen hξ _)); exact congrArg (_ + ·) (ihr (get_liftRen hξ _))]
  | findB _ l _ ihl ihq | anyB _ l _ ihl ihq | mapB _ l _ ihl ihq =>
      intro _ _ hξ; dsimp only [Expr.renameM, exprExtra]; rw [ihl hξ, Expr.renameM_eval l hξ]
      congr 1; congr 1; funext x; exact ihq (get_liftRen hξ x)
  | foldrB _ l z f ihl ihz ihf =>
      intro _ _ hξ; dsimp only [Expr.renameM, exprExtra]
      rw [ihl hξ, ihz hξ, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
      have hfev : (fun x acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons x (.cons acc _))) = _ :=
        funext fun x => funext fun acc => Expr.renameM_eval f (get_liftRen (get_liftRen hξ acc) x)
      have hfx : (fun x acc => exprExtra E (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc _))) = _ :=
        funext fun x => funext fun acc => ihf (get_liftRen (get_liftRen hξ acc) x)
      rw [hfev, hfx]

theorem exactX_renameM_eq (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t)
      {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      exactX A E EC (c.renameM ξ) ρ₂ = exactX A E EC c ρ₁ := by
  intro Γ Δ ξ t c; induction c generalizing Δ with
  | ret e | sample _ e | query _ e =>
      intro _ _ h; simp only [Comp.renameM, exactX, Expr.renameM_eval e h, exprExtra_renameM_eq E e h]
  | bind c _ ihc ihk =>
      intro _ _ h; have hk : (fun x => exactX A E EC _ (.cons x _)) = _ := funext fun x => ihk (liftRen ξ) (get_liftRen h x)
      simp only [Comp.renameM, exactX, wireEval_renameM_eq ξ c h, ihc ξ h, hk]
  | ite b _ _ ihc ihd =>
      intro _ _ h; simp only [Comp.renameM, exactX, Expr.renameM_eval b h, exprExtra_renameM_eq E b h]
      split_ifs <;> simp only [ihc ξ h, ihd ξ h]
  | caseOpt e _ _ ihn ihs =>
      intro ρ₁ _ h; simp only [Comp.renameM, exactX, Expr.renameM_eval e h, exprExtra_renameM_eq E e h]
      cases e.eval ρ₁ with
      | none => simp only [Option.elim_none, ihn ξ h]
      | some x => simp only [Option.elim_some, ihs (liftRen ξ) (get_liftRen h x)]
  | caseSum e _ _ ihl ihr =>
      intro ρ₁ _ h; simp only [Comp.renameM, exactX, Expr.renameM_eval e h, exprExtra_renameM_eq E e h]
      cases e.eval ρ₁ with
      | inl x => simp only [Sum.elim_inl, ihl (liftRen ξ) (get_liftRen h x)]
      | inr y => simp only [Sum.elim_inr, ihr (liftRen ξ) (get_liftRen h y)]
  | iter _ e body ihb =>
      intro _ _ h; have hb : ∀ a, _ = _ := fun a => ihb (liftRen ξ) (get_liftRen h a)
      have hbw : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a _)) = _ :=
        funext fun a => wireEval_renameM_eq (liftRen ξ) body (get_liftRen h a)
      simp only [Comp.renameM, exactX, Expr.renameM_eval e h, exprExtra_renameM_eq E e h, hb, hbw]
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      intro _ _ h; have hp : (fun x => exactX A E EC _ (.cons x _)) = _ := funext fun x => ihp (liftRen ξ) (get_liftRen h x)
      simp only [Comp.renameM, exactX, Expr.renameM_eval l h, exprExtra_renameM_eq E l h, hp]
  | consumeFirstM _ l _ mk ihp =>
      intro _ _ h
      have hp : (fun x => exactX A E EC _ (.cons x _) + exprExtra E (mk.renameM (liftRen ξ)) (.cons x _)) = _ :=
        funext fun x => by rw [ihp (liftRen ξ) (get_liftRen h x), exprExtra_renameM_eq E mk (get_liftRen h x)]
      simp only [Comp.renameM, exactX, Expr.renameM_eval l h, exprExtra_renameM_eq E l h, hp]
  | foldM _ l z f ihf =>
      intro _ _ h
      have hf : ∀ x acc, _ = _ := fun x acc => ihf (liftRen (liftRen ξ)) (get_liftRen (get_liftRen h acc) x)
      have hfw : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc _))) = _ :=
        funext fun x => funext fun acc => wireEval_renameM_eq (liftRen (liftRen ξ)) f (get_liftRen (get_liftRen h acc) x)
      simp only [Comp.renameM, exactX, Expr.renameM_eval l h, Expr.renameM_eval z h,
        exprExtra_renameM_eq E l h, exprExtra_renameM_eq E z h, hf, hfw]

theorem cons_appendEnv {u : Ty S} {Γ Δ : List (Ty S)} (x : u.denote) (ρ : Env Γ) (δ : Env Δ) :
    Env.cons x (appendEnv ρ δ) = appendEnv (.cons x ρ) δ := rfl

theorem postE_eDepth {ι' : Type} {T' : OracleSpec ι'} {o : O.Op} (io : OpQ O T' o) (Γ : List (Ty S)) :
    eDepth (io.postE Γ) = eDepth io.post := eDepth_renameM _ _

theorem postE_exprNodes {ι' : Type} {T' : OracleSpec ι'} {o : O.Op} (io : OpQ O T' o) (Γ : List (Ty S)) :
    exprNodes (io.postE Γ) = exprNodes io.post := exprNodes_renameM _ _

@[simp] theorem env_get_zero {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

@[simp] theorem env_get_succ {Γ : List (Ty S)} {a t : Ty S} (x : a.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem postE_eval_any {ι' : Type} {T' : OracleSpec ι'} {o : O.Op} (io : OpQ O T' o) {Γ : List (Ty S)}
    (rv : io.raw.denote) (xv : (O.dom o).denote) (ρ : Env Γ) :
    (io.postE Γ).eval (.cons rv (.cons xv ρ)) = io.post.eval (.cons rv (.cons xv .nil)) :=
  Expr.renameM_eval io.post (_root_.ReductionDsl.get_top2Ren rv xv ρ)

theorem postE_exprFitsW (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    {ι' : Type} {T' : OracleSpec ι'} {o : O.Op} (io : OpQ O T' o) {Γ : List (Ty S)}
    (rv : io.raw.denote) (xv : (O.dom o).denote) (ρ : Env Γ) :
    exprFitsW w enc (io.postE Γ) (.cons rv (.cons xv ρ)) ↔ exprFitsW w enc io.post (.cons rv (.cons xv .nil)) :=
  exprFitsW_renameM_iff w enc _ io.post (_root_.ReductionDsl.get_top2Ren rv xv ρ)

theorem postE_exprExtra (E : ExtCode O) {ι' : Type} {T' : OracleSpec ι'} {o : O.Op}
    (io : OpQ O T' o) {Γ : List (Ty S)} (rv : io.raw.denote) (xv : (O.dom o).denote) (ρ : Env Γ) :
    exprExtra E (io.postE Γ) (.cons rv (.cons xv ρ)) = exprExtra E io.post (.cons rv (.cons xv .nil)) :=
  exprExtra_renameM_eq E io.post (_root_.ReductionDsl.get_top2Ren rv xv ρ)

theorem wireEval_wk1 {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    wireEval (c.renameM (fun ⦃_⦄ v => .succ v)) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM_eq _ c (fun _ _ => rfl)

theorem wireEval_wk2 {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I Γ t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (fun ⦃_⦄ v => .succ (.succ v))) (.cons x (.cons y ρ)) = wireEval c ρ :=
  wireEval_renameM_eq _ c (fun _ _ => rfl)

theorem wireEval_lift1_wk1 {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I (a :: Γ) t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons y ρ)) = wireEval c (.cons x ρ) :=
  wireEval_renameM_eq _ c (fun _ v => by cases v <;> rfl)

private theorem wireEval_lift1_wk3 {Γ : List (Ty S)} {a b c0 d t : Ty S} (cm : Comp O I (a :: Γ) t)
    (x : a.denote) (y : b.denote) (z : c0.denote) (w0 : d.denote) (ρ : Env Γ) :
    wireEval (cm.renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))) (.cons x (.cons y (.cons z (.cons w0 ρ)))) =
      wireEval cm (.cons x ρ) :=
  wireEval_renameM_eq _ cm (fun _ v => by cases v <;> rfl)

private theorem wireEval_lift2_wk2 {Γ : List (Ty S)} {a b c0 d t : Ty S} (cm : Comp O I (a :: b :: Γ) t)
    (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (ρ : Env Γ) :
    wireEval (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v)))) (.cons x (.cons acc (.cons y (.cons z ρ)))) =
      wireEval cm (.cons x (.cons acc ρ)) :=
  wireEval_renameM_eq _ cm (fun _ v => by rcases v with _ | (_ | _) <;> rfl)

private theorem wireEval_lift2_wk3 {Γ : List (Ty S)} {a b c0 d e0 t : Ty S} (cm : Comp O I (a :: b :: Γ) t)
    (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (w0 : e0.denote) (ρ : Env Γ) :
    wireEval (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))))
        (.cons x (.cons acc (.cons y (.cons z (.cons w0 ρ))))) =
      wireEval cm (.cons x (.cons acc ρ)) :=
  wireEval_renameM_eq _ cm (fun _ v => by rcases v with _ | (_ | _) <;> rfl)

theorem wireEval_lift1_wk1_append {Γ Δ : List (Ty S)} {a b t : Ty S}
    (c₁ : Comp O I (a :: (Γ ++ Δ)) t) (c₂ : Comp O I (a :: Γ) t)
    (y : b.denote) (ρ : Env Γ) (δ : Env Δ)
    (h : ∀ x : a.denote, wireEval c₁ (appendEnv (.cons x ρ) δ) = wireEval c₂ (.cons x ρ)) :
    (fun x => wireEval (c₁.renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons y (appendEnv ρ δ)))) =
      fun x => wireEval (c₂.renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons y ρ)) :=
  funext fun x => (wireEval_lift1_wk1 c₁ x y (appendEnv ρ δ)).trans ((h x).trans (wireEval_lift1_wk1 c₂ x y ρ).symm)

theorem wireEval_lift2_wk2_append {Γ Δ : List (Ty S)} {a b c0 d t : Ty S}
    (c₁ : Comp O I (a :: b :: (Γ ++ Δ)) t) (c₂ : Comp O I (a :: b :: Γ) t)
    (y : c0.denote) (z : d.denote) (ρ : Env Γ) (δ : Env Δ)
    (h : ∀ (x : a.denote) (acc : b.denote),
      wireEval c₁ (appendEnv (.cons x (.cons acc ρ)) δ) = wireEval c₂ (.cons x (.cons acc ρ))) :
    (fun x acc => wireEval (c₁.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v))))
        (.cons x (.cons acc (.cons y (.cons z (appendEnv ρ δ)))))) =
      fun x acc => wireEval (c₂.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v))))
        (.cons x (.cons acc (.cons y (.cons z ρ)))) :=
  funext fun x => funext fun acc =>
    (wireEval_lift2_wk2 c₁ x acc y z (appendEnv ρ δ)).trans ((h x acc).trans (wireEval_lift2_wk2 c₂ x acc y z ρ).symm)

theorem wireEval_lift2_wk3_append {Γ Δ : List (Ty S)} {a b c0 d e0 t : Ty S}
    (c₁ : Comp O I (a :: b :: (Γ ++ Δ)) t) (c₂ : Comp O I (a :: b :: Γ) t)
    (y : c0.denote) (z : d.denote) (w0 : e0.denote) (ρ : Env Γ) (δ : Env Δ)
    (h : ∀ (x : a.denote) (acc : b.denote),
      wireEval c₁ (appendEnv (.cons x (.cons acc ρ)) δ) = wireEval c₂ (.cons x (.cons acc ρ))) :
    (fun x acc => wireEval (c₁.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))))
        (.cons x (.cons acc (.cons y (.cons z (.cons w0 (appendEnv ρ δ))))))) =
      fun x acc => wireEval (c₂.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))))
        (.cons x (.cons acc (.cons y (.cons z (.cons w0 ρ))))) :=
  funext fun x => funext fun acc =>
    (wireEval_lift2_wk3 c₁ x acc y z w0 (appendEnv ρ δ)).trans ((h x acc).trans (wireEval_lift2_wk3 c₂ x acc y z w0 ρ).symm)

theorem wireEval_consume_mk_append {Γ Δ : List (Ty S)} {a u : Ty S}
    (m₁ : Comp O I (a :: (Γ ++ Δ)) u) (m₂ : Comp O I (a :: Γ) u)
    (xs : (Ty.list a).denote) (ρ : Env Γ) (δ : Env Δ)
    (h : ∀ x : a.denote, wireEval m₁ (appendEnv (.cons x ρ) δ) = wireEval m₂ (.cons x ρ)) :
    (fun x : a.denote => wireEval (m₁.renameM (liftRen fun ⦃_⦄ v => .succ v))
        (.cons x (.cons (t := .list a) xs (appendEnv ρ δ))) >>= fun v => pure (x, v)) =
      fun x : a.denote => wireEval (m₂.renameM (liftRen fun ⦃_⦄ v => .succ v))
        (.cons x (.cons (t := .list a) xs ρ)) >>= fun v => pure (x, v) :=
  funext fun x => by rw [wireEval_lift1_wk1, wireEval_lift1_wk1, cons_appendEnv, h x]

theorem wireEval_consume_p_append {Γ Δ : List (Ty S)} {a u : Ty S}
    (p₁ : Comp O I (a :: (Γ ++ Δ)) .bool) (p₂ : Comp O I (a :: Γ) .bool)
    (prs : (Ty.list (.prod a u)).denote) (xs : (Ty.list a).denote) (ρ : Env Γ) (δ : Env Δ)
    (h : ∀ x : a.denote, wireEval p₁ (appendEnv (.cons x ρ) δ) = wireEval p₂ (.cons x ρ)) :
    (fun pr : (Ty.prod a u).denote =>
        (pure pr.1 : OracleComp (unifSpec + wireSpec I) a.denote) >>= fun x' =>
          wireEval (p₁.renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))
            (.cons x' (.cons (t := .prod a u) pr (.cons (t := .list (.prod a u)) prs (.cons (t := .list a) xs (appendEnv ρ δ)))))) =
      fun pr : (Ty.prod a u).denote =>
        (pure pr.1 : OracleComp (unifSpec + wireSpec I) a.denote) >>= fun x' =>
          wireEval (p₂.renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))
            (.cons x' (.cons (t := .prod a u) pr (.cons (t := .list (.prod a u)) prs (.cons (t := .list a) xs ρ)))) :=
  funext fun pr => by simp only [pure_bind]; rw [wireEval_lift1_wk3, wireEval_lift1_wk3, cons_appendEnv, h pr.1]

theorem compQFit_wk1 (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    compQFit A Q (c.renameM (fun ⦃_⦄ v => .succ v)) (.cons x ρ) ↔ compQFit A Q c ρ :=
  compQFit_renameM_iff A Q _ c (fun _ _ => rfl)

theorem compQFit_wk2 (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I Γ t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    compQFit A Q (c.renameM (fun ⦃_⦄ v => .succ (.succ v))) (.cons x (.cons y ρ)) ↔ compQFit A Q c ρ :=
  compQFit_renameM_iff A Q _ c (fun _ _ => rfl)

theorem compQFit_lift1_wk1 (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I (a :: Γ) t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    compQFit A Q (c.renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons y ρ)) ↔ compQFit A Q c (.cons x ρ) :=
  compQFit_renameM_iff A Q _ c (fun _ v => by cases v <;> rfl)

theorem compQFit_lift1_wk3 (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {a b c0 d t : Ty S} (cm : Comp O I (a :: Γ) t)
    (x : a.denote) (y : b.denote) (z : c0.denote) (w0 : d.denote) (ρ : Env Γ) :
    compQFit A Q (cm.renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))) (.cons x (.cons y (.cons z (.cons w0 ρ)))) ↔
      compQFit A Q cm (.cons x ρ) :=
  compQFit_renameM_iff A Q _ cm (fun _ v => by cases v <;> rfl)

theorem compQFit_lift2_wk2 (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {a b c0 d t : Ty S} (cm : Comp O I (a :: b :: Γ) t)
    (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (ρ : Env Γ) :
    compQFit A Q (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v)))) (.cons x (.cons acc (.cons y (.cons z ρ)))) ↔
      compQFit A Q cm (.cons x (.cons acc ρ)) :=
  compQFit_renameM_iff A Q _ cm (fun _ v => by rcases v with _ | (_ | _) <;> rfl)

theorem compQFit_lift2_wk3 (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {a b c0 d e0 t : Ty S} (cm : Comp O I (a :: b :: Γ) t)
    (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (w0 : e0.denote) (ρ : Env Γ) :
    compQFit A Q (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))))
        (.cons x (.cons acc (.cons y (.cons z (.cons w0 ρ))))) ↔ compQFit A Q cm (.cons x (.cons acc ρ)) :=
  compQFit_renameM_iff A Q _ cm (fun _ v => by rcases v with _ | (_ | _) <;> rfl)

theorem compFitsW_wk1 (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    compFitsW w enc A (c.renameM (fun ⦃_⦄ v => .succ v)) (.cons x ρ) ↔ compFitsW w enc A c ρ :=
  compFitsW_renameM_iff w enc A _ c (fun _ _ => rfl)

theorem compFitsW_wk2 (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I Γ t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    compFitsW w enc A (c.renameM (fun ⦃_⦄ v => .succ (.succ v))) (.cons x (.cons y ρ)) ↔ compFitsW w enc A c ρ :=
  compFitsW_renameM_iff w enc A _ c (fun _ _ => rfl)

theorem compFitsW_lift1_wk1 (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I (a :: Γ) t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    compFitsW w enc A (c.renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons y ρ)) ↔ compFitsW w enc A c (.cons x ρ) :=
  compFitsW_renameM_iff w enc A _ c (fun _ v => by cases v <;> rfl)

theorem compFitsW_lift1_wk3 (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {a b c0 d t : Ty S} (cm : Comp O I (a :: Γ) t)
    (x : a.denote) (y : b.denote) (z : c0.denote) (w0 : d.denote) (ρ : Env Γ) :
    compFitsW w enc A (cm.renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))) (.cons x (.cons y (.cons z (.cons w0 ρ)))) ↔
      compFitsW w enc A cm (.cons x ρ) :=
  compFitsW_renameM_iff w enc A _ cm (fun _ v => by cases v <;> rfl)

theorem compFitsW_lift2_wk2 (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {a b c0 d t : Ty S} (cm : Comp O I (a :: b :: Γ) t)
    (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (ρ : Env Γ) :
    compFitsW w enc A (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v)))) (.cons x (.cons acc (.cons y (.cons z ρ)))) ↔
      compFitsW w enc A cm (.cons x (.cons acc ρ)) :=
  compFitsW_renameM_iff w enc A _ cm (fun _ v => by rcases v with _ | (_ | _) <;> rfl)

theorem compFitsW_lift2_wk3 (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {a b c0 d e0 t : Ty S} (cm : Comp O I (a :: b :: Γ) t)
    (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (w0 : e0.denote) (ρ : Env Γ) :
    compFitsW w enc A (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))))
        (.cons x (.cons acc (.cons y (.cons z (.cons w0 ρ))))) ↔ compFitsW w enc A cm (.cons x (.cons acc ρ)) :=
  compFitsW_renameM_iff w enc A _ cm (fun _ v => by rcases v with _ | (_ | _) <;> rfl)

theorem exactX_wk1 (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    exactX A E EC (c.renameM (fun ⦃_⦄ v => .succ v)) (.cons x ρ) = exactX A E EC c ρ :=
  exactX_renameM_eq A E EC _ c (fun _ _ => rfl)

theorem exactX_wk2 (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I Γ t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    exactX A E EC (c.renameM (fun ⦃_⦄ v => .succ (.succ v))) (.cons x (.cons y ρ)) = exactX A E EC c ρ :=
  exactX_renameM_eq A E EC _ c (fun _ _ => rfl)

theorem exactX_lift1_wk1 (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I (a :: Γ) t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    exactX A E EC (c.renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons y ρ)) = exactX A E EC c (.cons x ρ) :=
  exactX_renameM_eq A E EC _ c (fun _ v => by cases v <;> rfl)

theorem exactX_lift1_wk3 (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b c0 d t : Ty S} (cm : Comp O I (a :: Γ) t)
    (x : a.denote) (y : b.denote) (z : c0.denote) (w0 : d.denote) (ρ : Env Γ) :
    exactX A E EC (cm.renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))) (.cons x (.cons y (.cons z (.cons w0 ρ)))) =
      exactX A E EC cm (.cons x ρ) :=
  exactX_renameM_eq A E EC _ cm (fun _ v => by cases v <;> rfl)

theorem exactX_lift2_wk2 (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b c0 d t : Ty S} (cm : Comp O I (a :: b :: Γ) t)
    (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (ρ : Env Γ) :
    exactX A E EC (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v)))) (.cons x (.cons acc (.cons y (.cons z ρ)))) =
      exactX A E EC cm (.cons x (.cons acc ρ)) :=
  exactX_renameM_eq A E EC _ cm (fun _ v => by rcases v with _ | (_ | _) <;> rfl)

theorem exactX_lift2_wk3 (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b c0 d e0 t : Ty S} (cm : Comp O I (a :: b :: Γ) t)
    (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (w0 : e0.denote) (ρ : Env Γ) :
    exactX A E EC (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v)))))
        (.cons x (.cons acc (.cons y (.cons z (.cons w0 ρ))))) = exactX A E EC cm (.cons x (.cons acc ρ)) :=
  exactX_renameM_eq A E EC _ cm (fun _ v => by rcases v with _ | (_ | _) <;> rfl)

theorem reSampC_renameM (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp only [Comp.renameM, reSampC, *] <;> rfl

end Core

section ReSampDyn

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
  {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I)

theorem reSampC_elimDynComp :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      reSampC f (elimDynComp L c) = elimDynComp L (reSampC (O := dynExtOps O) f c) := by
  intro Γ t c; induction c <;> simp only [elimDynComp, reSampC, *] <;> rfl

theorem reSampC_instDynComp (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      reSampC f (instDynComp L idA idB c) = instDynComp L idA idB (reSampC (O := dynExtOps O) f c) := by
  intro Γ t c; induction c <;> simp only [instDynComp, reSampC, *] <;> rfl

theorem reSampR_elimDynRed {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) :
    reSampR f (elimDynRed L R) = elimDynRed L (reSampR f R) := by
  cases R; dsimp only [reSampR, elimDynRed, reSampC]; simp only [reSampC_renameM, reSampC_elimDynComp]

theorem reSampR_instDynRed (idA idB : IdentityKey) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) :
    reSampR f (instDynRed L idA idB R) = instDynRed L idA idB (reSampR f R) := by
  cases R; dsimp only [reSampR, instDynRed]; simp only [reSampC_instDynComp]

theorem reSampR2_elimDynRed2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out) :
    reSampR2 f (elimDynRed2 L R) = elimDynRed2 L (reSampR2 f R) := by
  cases R; dsimp only [reSampR2, elimDynRed2, reSampC]; simp only [reSampC_renameM, reSampC_elimDynComp]

theorem reSampR2_instDynRed2 (idA idB : IdentityKey) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out) :
    reSampR2 f (instDynRed2 L idA idB R) = instDynRed2 L idA idB (reSampR2 f R) := by
  cases R; dsimp only [reSampR2, instDynRed2]; simp only [reSampC_instDynComp]

end ReSampDyn

/-! ### `Comp.inlR` Reductions to Unpadded `I` -/

section InlR

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (Rt : RestQ S T)

/-- Restrict an `ExtCodeC` on `Iface.addRest I Rt` to `I`. -/
@[expose] def unpadEC (EC : ExtCodeC O (Iface.addRest I Rt)) : ExtCodeC O I where
  ite := EC.ite; iteLen := EC.iteLen; iteReq := EC.iteReq
  caseOpt := EC.caseOpt; caseOptLen := EC.caseOptLen; caseOptReq := EC.caseOptReq
  caseSum := EC.caseSum; caseSumLen := EC.caseSumLen; caseSumReq := EC.caseSumReq
  sample := EC.sample; sampleLen := EC.sampleLen; sampleReq := EC.sampleReq
  query g := EC.query (.inl g); queryLen g := EC.queryLen (.inl g); queryReq g := EC.queryReq (.inl g)
  iter := EC.iter; iterLen := EC.iterLen; iterReq := EC.iterReq
  findM := EC.findM; findMLen := EC.findMLen; findMReq := EC.findMReq
  anyM := EC.anyM; anyMLen := EC.anyMLen; anyMReq := EC.anyMReq
  mapM := EC.mapM; mapMLen := EC.mapMLen; mapMReq := EC.mapMReq
  consumeFirstM := EC.consumeFirstM; consumeFirstMLen := EC.consumeFirstMLen; consumeFirstMReq := EC.consumeFirstMReq
  foldM := EC.foldM; foldMLen := EC.foldMLen; foldMReq := EC.foldMReq
  sampX := EC.sampX; queryX g := EC.queryX (.inl g)

theorem cDepth_inlR : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (Comp.inlR I Rt c) = cDepth c := by
  intro Γ t c; induction c <;> simp only [Comp.inlR, cDepth, *] <;> rfl

theorem compNodes_inlR : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compNodes (Comp.inlR I Rt c) = compNodes c := by
  intro Γ t c; induction c <;> simp only [Comp.inlR, compNodes, *] <;> rfl

theorem cost_inlR : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), (Comp.inlR I Rt c).cost = c.cost := by
  intro Γ t c; induction c <;> simp only [Comp.inlR, Comp.cost, *] <;> rfl

private theorem mem_gsupp_pure_local {I' : Iface S T} (A : AnsPred I') {α : Type} (a b : α) :
    b ∈ gsupp I' A (pure a : OracleComp (unifSpec + wireSpec I') α) ↔ b = a := by simp [gsupp, OptionT.run_pure]

private theorem mem_gsupp_bind_local {I' : Iface S T} (A : AnsPred I') {α β : Type}
    (oa : OracleComp (unifSpec + wireSpec I') α) (k : α → OracleComp (unifSpec + wireSpec I') β) (b : β) :
    b ∈ gsupp I' A (oa >>= k) ↔ ∃ a ∈ gsupp I' A oa, b ∈ gsupp I' A (k a) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff]
  refine ⟨fun ⟨o, ho, hb⟩ => ?_, fun ⟨a, ha, hb⟩ => ⟨some a, ha, hb⟩⟩
  cases o with
  | none => simp at hb
  | some a => exact ⟨a, ho, hb⟩

private theorem gsupp_coins_eq_support (I' : Iface S T) (A : AnsPred I') {α : Type} (p : ProbComp α) :
    gsupp I' A (simulateQ (wireCoins I') p) = support p := by
  refine Set.Subset.antisymm (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_coins_subset A p) ?_
  induction p using OracleComp.inductionOn with
  | pure a => intro y hy; rw [mem_support_pure_iff] at hy; subst hy; simp [gsupp, OptionT.run_pure]
  | query_bind u _ ih =>
      intro y hy; obtain ⟨v, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
      rw [simulateQ_query_bind, mem_gsupp_bind_local]
      exact ⟨v, by simp [gsupp, wireCoins, Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.lift]; exact ⟨v, rfl⟩, ih v hy⟩

theorem gsupp_inlR_eq (A : AnsPred (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      gsupp (Iface.addRest I Rt) A (wireEval (Comp.inlR I Rt c) ρ) =
        gsupp I (fun g x y => A (.inl g) x y) (wireEval c ρ) := by
  let A₀ : AnsPred I := fun g x y => A (.inl g) x y
  have hBind : ∀ {α β : Type} {oa₁ : OracleComp (unifSpec + wireSpec (Iface.addRest I Rt)) α}
      {oa₀ : OracleComp (unifSpec + wireSpec I) α}
      {k₁ : α → OracleComp (unifSpec + wireSpec (Iface.addRest I Rt)) β}
      {k₀ : α → OracleComp (unifSpec + wireSpec I) β},
      gsupp (Iface.addRest I Rt) A oa₁ = gsupp I A₀ oa₀ →
      (∀ a, gsupp (Iface.addRest I Rt) A (k₁ a) = gsupp I A₀ (k₀ a)) →
      gsupp (Iface.addRest I Rt) A (oa₁ >>= k₁) = gsupp I A₀ (oa₀ >>= k₀) := fun ha hk => by
    ext b; rw [mem_gsupp_bind_local, mem_gsupp_bind_local]; simp only [ha, hk]
  have hPure : ∀ {α : Type} (a : α), gsupp (Iface.addRest I Rt) A (pure a) = gsupp I A₀ (pure a) := fun a => by
    ext b; simp [mem_gsupp_pure_local]
  intro Γ t c; induction c with
  | ret e => intro ρ; exact hPure (e.eval ρ)
  | sample _ _ => intro _; exact (gsupp_coins_eq_support (Iface.addRest I Rt) A _).trans (gsupp_coins_eq_support I A₀ _).symm
  | query g e =>
      intro ρ; ext y; simp only [Comp.inlR, wireEval]
      exact ⟨fun hy => Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query A₀ g (e.eval ρ) y
          (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A (.inl g) (e.eval ρ) hy),
        fun hy => Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query A (.inl g) (e.eval ρ) y
          (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A₀ g (e.eval ρ) hy)⟩
  | bind _ _ ihc ihk => intro ρ; exact hBind (ihc ρ) (fun x => ihk (.cons x ρ))
  | ite _ _ _ ihc ihd => intro ρ; simp only [Comp.inlR, wireEval]; split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; simp only [Comp.inlR, wireEval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => intro ρ; simp only [Comp.inlR, wireEval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | iter n e _ ihb =>
      intro ρ; simp only [Comp.inlR, wireEval]; generalize e.eval ρ = x0
      induction n generalizing x0 with
      | zero => exact hPure x0
      | succ k ih => exact hBind (ihb (.cons x0 ρ)) fun a => ih a
  | findM K l _ ihp =>
      intro ρ; simp only [Comp.inlR, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with | nil => exact hPure none | cons x xs ih => exact hBind (ihp (.cons x ρ)) fun b => by cases b <;> [exact ih; exact hPure (some x)]
  | anyM K l _ ihp =>
      intro ρ; simp only [Comp.inlR, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with | nil => exact hPure false | cons x xs ih => exact hBind (ihp (.cons x ρ)) fun b => by cases b <;> [exact ih; exact hPure true]
  | mapM K l _ ihf =>
      intro ρ; simp only [Comp.inlR, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with | nil => exact hPure [] | cons x xs ih => exact hBind (ihf (.cons x ρ)) fun y => hBind ih fun ys => hPure (y :: ys)
  | consumeFirstM K l _ mk ihp =>
      intro ρ; simp only [Comp.inlR, wireEval]; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => exact hPure (false, [])
      | cons x xs ih =>
          exact hBind (ihp (.cons x ρ)) fun b => by
            cases b
            · exact hBind ih fun r => hPure (r.1, x :: r.2)
            · exact hPure (true, mk.eval (.cons x ρ) :: xs)
  | foldM K l z _ ihf =>
      intro ρ; simp only [Comp.inlR, wireEval]; generalize (l.eval ρ).take K = xs; generalize z.eval ρ = z0
      induction xs generalizing z0 with | nil => exact hPure z0 | cons x xs ih => exact hBind (ihf (.cons x (.cons z0 ρ))) ih

private theorem gsupp_inlR_iter (A : AnsPred (Iface.addRest I Rt)) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (body : Comp O I (t :: Γ) t) (ρ : Env Γ) (k : ℕ) :
    gsupp (Iface.addRest I Rt) A (_root_.ReductionDsl.iterM (fun a => wireEval (Comp.inlR I Rt body) (.cons a ρ)) k (e.eval ρ)) =
      gsupp I (fun g x y => A (.inl g) x y) (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := by
  simpa only [Comp.inlR, wireEval] using gsupp_inlR_eq I Rt A (.iter k e body) ρ

private theorem gsupp_inlR_fold (A : AnsPred (Iface.addRest I Rt)) {Γ : List (Ty S)} {a u : Ty S}
    (l : Expr O Γ (.list a)) (z : Expr O Γ u) (f : Comp O I (a :: u :: Γ) u) (ρ : Env Γ) (k : ℕ) :
    gsupp (Iface.addRest I Rt) A (_root_.ReductionDsl.foldML (fun x acc => wireEval (Comp.inlR I Rt f) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) =
      gsupp I (fun g x y => A (.inl g) x y) (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) := by
  simpa only [Comp.inlR, wireEval, Expr.eval, List.take_take, min_self] using gsupp_inlR_eq I Rt A (.foldM k (.take (.nat k) l) z f) ρ

theorem compFitsW_inlR_iff (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW w enc A (Comp.inlR I Rt c) ρ ↔ compFitsW w enc (fun g x y => A (.inl g) x y) c ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ | query _ _ => intro _; exact Iff.rfl
  | bind c _ ihc ihk =>
      intro ρ; simp only [Comp.inlR, compFitsW, gsupp_inlR_eq I Rt A c ρ, ihc ρ,
        forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => ihk (.cons x ρ)]
  | ite _ _ _ ihc ihd => intro ρ; simp only [Comp.inlR, compFitsW]; split_ifs <;> simp only [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; simp only [Comp.inlR, compFitsW]; cases e.eval ρ <;> simp only [ihn ρ, ihs]
  | caseSum e _ _ ihl ihr => intro ρ; simp only [Comp.inlR, compFitsW]; cases e.eval ρ <;> simp only [ihl, ihr]
  | iter _ e body ihb => intro ρ; simp only [Comp.inlR, compFitsW, gsupp_inlR_iter I Rt A e body ρ, ihb]
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp => intro ρ; simp only [Comp.inlR, compFitsW, ihp]
  | foldM _ l z f ihf => intro ρ; simp only [Comp.inlR, compFitsW, gsupp_inlR_fold I Rt A l z f ρ, ihf]

theorem compQFit_inlR_iff (A : AnsPred (Iface.addRest I Rt))
    (Q : ∀ g : (Iface.addRest I Rt).Tag, ((Iface.addRest I Rt).dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q (Comp.inlR I Rt c) ρ ↔ compQFit (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) c ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ | query _ _ => intro _; exact Iff.rfl
  | bind c _ ihc ihk =>
      intro ρ; simp only [Comp.inlR, compQFit, gsupp_inlR_eq I Rt A c ρ, ihc ρ,
        forall_congr' fun x => imp_congr_right fun _ => ihk (.cons x ρ)]
  | ite _ _ _ ihc ihd => intro ρ; simp only [Comp.inlR, compQFit]; split_ifs <;> simp only [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; simp only [Comp.inlR, compQFit]; cases e.eval ρ <;> simp only [ihn ρ, ihs]
  | caseSum e _ _ ihl ihr => intro ρ; simp only [Comp.inlR, compQFit]; cases e.eval ρ <;> simp only [ihl, ihr]
  | iter _ e body ihb => intro ρ; simp only [Comp.inlR, compQFit, gsupp_inlR_iter I Rt A e body ρ, ihb]
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp => intro ρ; simp only [Comp.inlR, compQFit, ihp]
  | foldM _ l z f ihf => intro ρ; simp only [Comp.inlR, compQFit, gsupp_inlR_fold I Rt A l z f ρ, ihf]

theorem exactX_inlR_eq (A : AnsPred (Iface.addRest I Rt)) (E : ExtCode O) (EC : ExtCodeC O (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      exactX A E EC (Comp.inlR I Rt c) ρ = exactX (fun g x y => A (.inl g) x y) E (unpadEC I Rt EC) c ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ | query _ _ => intro _; rfl
  | bind c _ ihc ihk => intro ρ; simp only [Comp.inlR, exactX, gsupp_inlR_eq I Rt A c ρ, ihc ρ, ihk]
  | ite _ _ _ ihc ihd => intro ρ; simp only [Comp.inlR, exactX]; split_ifs <;> simp only [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; simp only [Comp.inlR, exactX]; cases e.eval ρ <;> simp only [Option.elim_none, Option.elim_some, ihn ρ, ihs]
  | caseSum e _ _ ihl ihr => intro ρ; simp only [Comp.inlR, exactX]; cases e.eval ρ <;> simp only [Sum.elim_inl, Sum.elim_inr, ihl, ihr]
  | iter _ e body ihb => intro ρ; simp only [Comp.inlR, exactX, gsupp_inlR_iter I Rt A e body ρ, ihb]
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp => intro ρ; simp only [Comp.inlR, exactX, ihp]
  | foldM _ l z f ihf => intro ρ; simp only [Comp.inlR, exactX, gsupp_inlR_fold I Rt A l z f ρ, ihf]

end InlR

end Computational.Proofs.WordRAM.Session.ElimDynTransferBase
