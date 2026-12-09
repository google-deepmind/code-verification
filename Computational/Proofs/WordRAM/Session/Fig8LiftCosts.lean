/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8ExcessCosts  -- proof-setup: allow-public-import exprExcessUB and compExcessUB appear in exported compilePureAux lift-overhead theorems
public import Computational.Proofs.ReductionDsl.OpQueryCost  -- proof-setup: allow-public-import postC appears in exported max-overhead theorems
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import qbClasses and v1SessionRedsHaltedClamped appear in exported qOut theorems
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import inlOpsRed, fig8ToSessOps, and Session compile types appear in exported theorems

/-!
# Lift-cost combinators, max-preserving `OpQuery` overheads, and `qOut` bounds for Figure 8 / DF (SC3)

**Not trusted.** Provides:
* **§1** Native budget equality, `postC ≤ 1` table bounds, and `inlOps` lift-cost exactness.
* **§2** Branch-`max`-preserving lift overhead (`ovEMax`, `ovGMax`, `ovCMax`) and renaming invariance.
* **§3** Unconditional `qOut` target-query cap discharges (`Fig8QOutBounds`, `OuterDFQOutBounds`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Sig Ty Var Ops Iface Expr Comp isGameQuery atomicSymOps atomicGroupOps
  atomicSpqrKemOps)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl OpQ qFree guardQ liftE liftC
  withOpQ_qCost_inl postC postC_get)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum ptEncTbl ptDecTbl
  curveTbl symTbl grpTbl spqrTbl fsTbl fig8Tbl sessTbl sessTblL)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE inlOpsE_cost inlOpsC
  fig8ToSessOps fig8ToSessOps_eval)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses gRedBounded_eval_inr)
open SessionPrim (sessPrimSpec)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (Fig8CostedReds fig8CostedBounds ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes SessionCostedReductions sessionCostedReductionsBounded
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded ratchetCostBudgetN)

namespace Computational.Proofs.WordRAM.Session.Fig8LiftCosts

/-! ## 1. Native budget equality, `postC ≤ 1` table bounds, and `inlOps` lift-cost exactness -/

section InlOpsLiftCost

/-- `ratchetCostBudget` and `ratchetCostBudgetN` are definitionally equal (`bits k = log₂ k + 1`). -/
theorem ratchetCostBudget_eq_native (q qep : ℕ) :
    ratchetCostBudget q qep = ratchetCostBudgetN q qep :=
  rfl

section GenericSum

variable {S : Sig} {O₁ O₂ : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

@[simp] theorem postC_none' (O : Ops S) (o : O.Op) :
    postC (OpQTbl.none' (T' := T') O) o = 0 :=
  rfl

@[simp] theorem isSome_sum_inl (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (o : O₁.Op) :
    ((OpQTbl.sum t₁ t₂) (.inl o)).isSome = (t₁ o).isSome := by
  simp [OpQTbl.sum]

@[simp] theorem isSome_sum_inr (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (o : O₂.Op) :
    ((OpQTbl.sum t₁ t₂) (.inr o)).isSome = (t₂ o).isSome := by
  simp [OpQTbl.sum]

@[simp] theorem postC_sum_inl (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (o : O₁.Op) :
    postC (OpQTbl.sum t₁ t₂) (.inl o) = postC t₁ o := by
  dsimp only [postC, OpQTbl.sum]
  cases t₁ o with
  | none => rfl
  | some val => exact Expr.inlOps_cost val.post

@[simp] theorem postC_sum_inr (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (o : O₂.Op) :
    postC (OpQTbl.sum t₁ t₂) (.inr o) = postC t₂ o := by
  dsimp only [postC, OpQTbl.sum]
  cases t₂ o with
  | none => rfl
  | some val => exact Expr.inrOps_cost val.post

theorem postC_sum_le {t₁ : OpQTbl O₁ T'} {t₂ : OpQTbl O₂ T'} {k : ℕ}
    (h₁ : ∀ o, postC t₁ o ≤ k) (h₂ : ∀ o, postC t₂ o ≤ k) :
    ∀ o, postC (OpQTbl.sum t₁ t₂) o ≤ k
  | .inl o => (postC_sum_inl t₁ t₂ o).trans_le (h₁ o)
  | .inr o => (postC_sum_inr t₁ t₂ o).trans_le (h₂ o)

@[simp] theorem qFree_sum_inlOpsE (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    qFree (OpQTbl.sum t₁ t₂) (inlOpsE (O₂ := O₂) e) = qFree t₁ e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha => exact congrArg₂ Bool.and (congrArg Bool.not (isSome_sum_inl t₁ t₂ o)) iha
  | _ => simp only [inlOpsE, qFree, *]

private theorem guardQ_cost_congr_het {S : Sig} {Oₐ Oᵦ : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (tbl₁ : OpQTbl Oₐ T₁) (tbl₂ : OpQTbl Oᵦ T₂) {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (e₁ : Expr Oₐ Γ₁ t) (e₂ : Expr Oᵦ Γ₂ t) (c₁ : Comp Oₐ I₁ Γ₁ t) (c₂ : Comp Oᵦ I₂ Γ₂ t)
    (hq : qFree tbl₁ e₁ = qFree tbl₂ e₂) (he : e₁.cost = e₂.cost) (hc : c₁.cost = c₂.cost) :
    (guardQ tbl₁ e₁ c₁).cost = (guardQ tbl₂ e₂ c₂).cost := by
  unfold guardQ; rw [hq]; cases qFree tbl₂ e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.cost, he, hc]

private theorem ite_cost_congr_het {S : Sig} {Oₐ Oᵦ : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    {b₁ b₂ : Bool} {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (c₁ d₁ : Comp Oₐ I₁ Γ₁ t) (c₂ d₂ : Comp Oᵦ I₂ Γ₂ t)
    (hb : b₁ = b₂) (hc : c₁.cost = c₂.cost) (hd : d₁.cost = d₂.cost) :
    (if b₁ then c₁ else d₁).cost = (if b₂ then c₂ else d₂).cost := by
  rw [hb]; cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, hc, hd]

/-- Lifting an `inlOpsE` expression against `OpQTbl.sum t₁ t₂` has the **exact** same static cost as
lifting the underlying `O₁` expression against `t₁`. -/
@[simp] theorem liftE_sum_inlOpsE_cost (I : Iface S T) (E : TEmbed T T')
    (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    (liftE I E (OpQTbl.sum t₁ t₂) stbl (inlOpsE (O₂ := O₂) e)).cost =
      (liftE I E t₁ stbl e).cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [inlOpsE, liftE, Comp.cost, Expr.cost]
  | op o a iha =>
    dsimp only [inlOpsE, liftE]
    by_cases h : (t₁ o).isSome = true
    · have h' : ((OpQTbl.sum t₁ t₂) (.inl o)).isSome = true := (isSome_sum_inl t₁ t₂ o).trans h
      rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
      simp only [Comp.cost, Expr.cost, withOpQ_qCost_inl]
      erw [OpQ.postE_cost, OpQ.postE_cost, iha, ← postC_get (tbl := t₁) h,
        ← postC_get (tbl := OpQTbl.sum t₁ t₂) h', postC_sum_inl]
      rfl
    · have h' : ¬ (((OpQTbl.sum t₁ t₂) (.inl o)).isSome = true) := by rw [isSome_sum_inl]; exact h
      rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]
      exact guardQ_cost_congr_het (OpQTbl.sum t₁ t₂) t₁
        (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o) (inlOpsE a)) (.op o a) _ _
        (qFree_sum_inlOpsE t₁ t₂ (.op o a)) (inlOpsE_cost (O₂ := O₂) (.op o a))
        (by dsimp only [Comp.cost, Expr.cost, Ops.sum]; exact congrArg (fun x => x + (1 + O₁.cost o + 1) + 1) iha)
  | _ =>
    simp only [inlOpsE, liftE]
    refine guardQ_cost_congr_het (OpQTbl.sum t₁ t₂) t₁ _ _ _ _
      (by simp only [qFree, qFree_sum_inlOpsE]) (by simp only [Expr.cost, inlOpsE_cost]) ?_
    simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_cost, *]

/-- Lifting an `inlOpsC` computation against `OpQTbl.sum t₁ t₂` has the **exact** same static cost
as lifting the underlying `O₁` computation against `t₁`. -/
@[simp] theorem liftC_sum_inlOpsC_cost (I : Iface S T) (E : TEmbed T T')
    (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    (liftC I E (OpQTbl.sum t₁ t₂) stbl (inlOpsC (O₂ := O₂) c)).cost =
      (liftC I E t₁ stbl c).cost := by
  induction c with
  | ret e => exact liftE_sum_inlOpsE_cost I E t₁ t₂ stbl e
  | bind _ _ ihc ihk => simp only [inlOpsC, liftC, Comp.cost, ihc, ihk]
  | sample s e =>
    dsimp only [inlOpsC, liftC]
    by_cases hs : (stbl s).isSome = true <;> (
      simp only [hs, ↓reduceDIte]
      exact ite_cost_congr_het _ _ _ _ (qFree_sum_inlOpsE t₁ t₂ e)
        (congrArg (· + I.smp.sCost s) (inlOpsE_cost e))
        (congrArg (fun x => x + (1 + I.smp.sCost s) + 1) (liftE_sum_inlOpsE_cost I E t₁ t₂ stbl e)))
  | query g e =>
    dsimp only [inlOpsC, liftC]
    exact ite_cost_congr_het _ _ _ _ (qFree_sum_inlOpsE t₁ t₂ e)
      (congrArg (· + I.qCost g) (inlOpsE_cost e))
      (congrArg (fun x => x + (1 + I.qCost g) + 1) (liftE_sum_inlOpsE_cost I E t₁ t₂ stbl e))
  | _ =>
    simp only [inlOpsC, liftC]
    refine ite_cost_congr_het _ _ _ _
      (by simp only [qFree_sum_inlOpsE]) (by simp only [Comp.cost, inlOpsE_cost, *]) ?_
    simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost, liftE_sum_inlOpsE_cost, *]

end GenericSum

section SessionTables

variable (ℓ : ℕ) (Pt : Type)
  {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')

theorem postC_ptEncTbl_le_one (encT : Pt → PublicKey) :
    ∀ o, postC (ptEncTbl ℓ Pt pe encT) o ≤ 1
  | .ptEncPk => le_rfl

theorem postC_ptDecTbl_le_one (decT : PublicKey → Option Pt) :
    ∀ o, postC (ptDecTbl ℓ Pt pe decT) o ≤ 1
  | .ptDecPk => le_rfl

theorem postC_curveTbl_le_one (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    ∀ o, postC (curveTbl ℓ Pt pe decT encT) o ≤ 1
  | .decEncCheck => le_rfl
  | .checkRatchetKeyOnCurve => le_rfl

theorem postC_symTbl_le_one (C : Crypto) (o : (atomicSymOps ℓ Pt C).Op) :
    postC (symTbl ℓ Pt pe C) o ≤ 1 :=
  le_rfl

theorem postC_spqrTbl_le_one (C : Crypto) (K : MlKem) (o : (atomicSpqrKemOps ℓ Pt C K).Op) :
    postC (spqrTbl ℓ Pt pe C K) o ≤ 1 :=
  le_rfl

theorem postC_fsTbl_le_one (C : Crypto) (encT : Pt → PublicKey) :
    ∀ o, postC (fsTbl ℓ Pt pe C encT) o ≤ 1 :=
  postC_sum_le (fun _ => Nat.zero_le 1)
    (postC_sum_le (postC_ptEncTbl_le_one ℓ Pt pe encT) (postC_symTbl_le_one ℓ Pt pe C))

variable [DecidableEq Pt] [Zero Pt]

theorem postC_grpTbl_le_one (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (lam : Pt) (o : (atomicGroupOps ℓ Pt C Dh encPt lam).Op) :
    postC (grpTbl ℓ Pt pe C Dh encPt lam) o ≤ 1 :=
  le_rfl

theorem postC_fig8Tbl_le_one (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    ∀ o, postC (fig8Tbl ℓ Pt pe C Dh encPt encT lam) o ≤ 1 :=
  postC_sum_le (postC_fsTbl_le_one ℓ Pt pe C encT)
    (postC_grpTbl_le_one ℓ Pt pe C Dh encPt lam)

theorem postC_sessTbl_le_one (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ o, postC (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) o ≤ 1 :=
  postC_sum_le
    (postC_sum_le (postC_fig8Tbl_le_one ℓ Pt pe C Dh encPt encT lam)
      (postC_sum_le (postC_ptDecTbl_le_one ℓ Pt pe decT)
        (postC_curveTbl_le_one ℓ Pt pe decT encT)))
    (postC_spqrTbl_le_one ℓ Pt pe C K)

theorem postC_sessTblL_le_one {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ o, postC (sessTblL ℓ Pt W C K Dh encPt encT decT lam) o ≤ 1 :=
  postC_sessTbl_le_one ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C K Dh encPt encT decT lam

end SessionTables

end InlOpsLiftCost

/-! ## 2. Branch-`max`-preserving lift overhead (`ovEMax`, `ovGMax`, `ovCMax`) and macro bounds -/

section OvMax

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

/-- Branch-`max`-preserving syntactic lift overhead of `liftE` (`0` when `qFree tbl e`). -/
@[expose] def ovEMax (tbl : OpQTbl O T') : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .add a b => if qFree tbl (.add a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .sub a b => if qFree tbl (.sub a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .lt a b => if qFree tbl (.lt a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .eqN a b => if qFree tbl (.eqN a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .and a b => if qFree tbl (.and a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .pair a b => if qFree tbl (.pair a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .cons a b => if qFree tbl (.cons a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .take a b => if qFree tbl (.take a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .tget a b => if qFree tbl (.tget a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .appendL K a b =>
    if qFree tbl (.appendL K a b) then 0 else ovEMax tbl a + ovEMax tbl b + 6
  | _, _, .letE a b => if qFree tbl (.letE a b) then 0 else ovEMax tbl a + ovEMax tbl b + 1
  | _, _, .mulK k a => if qFree tbl (.mulK k a) then 0 else ovEMax tbl a + 3
  | _, _, .divK k a => if qFree tbl (.divK k a) then 0 else ovEMax tbl a + 3
  | _, _, .modK k a => if qFree tbl (.modK k a) then 0 else ovEMax tbl a + 3
  | _, _, .not a => if qFree tbl (.not a) then 0 else ovEMax tbl a + 3
  | _, _, .fst a => if qFree tbl (.fst a) then 0 else ovEMax tbl a + 3
  | _, _, .snd a => if qFree tbl (.snd a) then 0 else ovEMax tbl a + 3
  | _, _, .inl a => if qFree tbl a then 0 else ovEMax tbl a + 3
  | _, _, .inr a => if qFree tbl a then 0 else ovEMax tbl a + 3
  | _, _, .some a => if qFree tbl (.some a) then 0 else ovEMax tbl a + 3
  | _, _, .len a => if qFree tbl (.len a) then 0 else ovEMax tbl a + 3
  | _, _, .tconst a => if qFree tbl (.tconst a) then 0 else ovEMax tbl a + 3
  | _, _, .ite c a b =>
    if qFree tbl (.ite c a b) then 0 else ovEMax tbl c + max (ovEMax tbl a) (ovEMax tbl b) + 3
  | _, _, .caseOpt e n s =>
    if qFree tbl (.caseOpt e n s) then 0 else ovEMax tbl e + max (ovEMax tbl n) (ovEMax tbl s) + 3
  | _, _, .caseSum e l r =>
    if qFree tbl (.caseSum e l r) then 0 else ovEMax tbl e + max (ovEMax tbl l) (ovEMax tbl r) + 3
  | _, _, .tset m i a =>
    if qFree tbl (.tset m i a) then 0 else ovEMax tbl m + ovEMax tbl i + ovEMax tbl a + 9
  | _, _, .findB K l p =>
    if qFree tbl (.findB K l p) then 0 else ovEMax tbl l + K * (ovEMax tbl p + 1) + 2
  | _, _, .anyB K l p =>
    if qFree tbl (.anyB K l p) then 0 else ovEMax tbl l + K * (ovEMax tbl p + 1) + 2
  | _, _, .mapB K l f =>
    if qFree tbl (.mapB K l f) then 0 else ovEMax tbl l + K * (ovEMax tbl f + 1) + 2
  | _, _, .foldrB K l z f =>
    if qFree tbl (.foldrB K l z f) then 0
    else ovEMax tbl l + ovEMax tbl z + K * (ovEMax tbl f + 6) + 9
  | _, _, .op o a =>
    if (tbl o).isSome then ovEMax tbl a + postC tbl o + 4
    else if qFree tbl (.op o a) then 0 else ovEMax tbl a + 3

/-- Overhead of a non-free scrutinee or argument at the `Comp` level under `ovEMax`. -/
@[expose] def ovGMax (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (k : ℕ) : ℕ :=
  if qFree tbl e then 0 else ovEMax tbl e + k

/-- Branch-`max`-preserving syntactic lift overhead of `liftC`. -/
@[expose] def ovCMax {I : Iface S T} (tbl : OpQTbl O T') :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => ovEMax tbl e
  | _, _, .bind c k => ovCMax tbl c + ovCMax tbl k
  | _, _, .ite b c d => ovGMax tbl b 3 + max (ovCMax tbl c) (ovCMax tbl d)
  | _, _, .caseOpt e n s => ovGMax tbl e 3 + max (ovCMax tbl n) (ovCMax tbl s)
  | _, _, .caseSum e l r => ovGMax tbl e 3 + max (ovCMax tbl l) (ovCMax tbl r)
  | _, _, .sample _ e => ovGMax tbl e 3
  | _, _, .query _ e => ovGMax tbl e 3
  | _, _, .iter n e body => ovGMax tbl e 3 + n * ovCMax tbl body
  | _, _, .findM K l p => ovGMax tbl l 3 + K * ovCMax tbl p
  | _, _, .anyM K l p => ovGMax tbl l 3 + K * ovCMax tbl p
  | _, _, .mapM K l f => ovGMax tbl l 3 + K * ovCMax tbl f
  | _, _, .consumeFirstM K l p mk =>
    if qFree tbl l && qFree tbl mk then K * ovCMax tbl p
    else ovEMax tbl l + K * (ovEMax tbl mk + ovCMax tbl p + 20) + 14
  | _, _, .foldM K l z f =>
    if qFree tbl l && qFree tbl z then K * ovCMax tbl f
    else ovEMax tbl l + ovEMax tbl z + K * ovCMax tbl f + 6

@[simp] theorem ovEMax_of_qFree (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : qFree tbl e = true) : ovEMax tbl e = 0 := by
  cases e <;> simp_all [ovEMax, qFree]

@[simp] theorem qFree_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    qFree tbl (e.renameM ξ) = qFree tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

@[simp] theorem ovEMax_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    ovEMax tbl (e.renameM ξ) = ovEMax tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, ovEMax, qFree, qFree_renameM, *] <;> rfl

@[simp] theorem ovGMax_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) (k : ℕ) :
    ovGMax tbl (e.renameM ξ) k = ovGMax tbl e k := by
  simp only [ovGMax, qFree_renameM, ovEMax_renameM]

@[simp] theorem ovCMax_renameM {I : Iface S T} (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    ovCMax tbl (c.renameM ξ) = ovCMax tbl c := by
  induction c generalizing Δ <;>
    simp only [Comp.renameM, ovCMax, ovGMax_renameM, ovEMax_renameM, qFree_renameM, *]

end OvMax

/-! ## 3. Unconditional `qOut` target-query cap discharges (`Fig8QOutBounds`, `OuterDFQOutBounds`) -/

section QOutDischarges

private theorem isRight_of_cka {State Coins Msg CKey : Type}
    {A : CryptoGames.CKA.Adversary State Coins Msg CKey} {n : ℕ}
    (h : CryptoGames.CKA.MakesAtMostQueries A n) :
    A.IsQueryBoundP (fun q => q.isRight = true) n := by
  unfold CryptoGames.CKA.MakesAtMostQueries at h
  exact h.of_imp fun t ht => by cases t <;> [cases ht; rfl]

private theorem isRight_of_prng {State I Out : Type}
    {A : CryptoGames.PRFPRNG.Adversary State I Out} {n : ℕ}
    (h : CryptoGames.PRFPRNG.MakesAtMostQueries A n) :
    A.IsQueryBoundP (fun q => q.isRight = true) n := by
  unfold CryptoGames.PRFPRNG.MakesAtMostQueries at h
  exact h.of_imp fun t ht => by cases t <;> [cases ht; rfl]

private theorem isRight_of_fs {SS RS AD Msg C : Type}
    {A : CryptoGames.FSAEAD.Adversary SS RS AD Msg C} {n : ℕ}
    (h : CryptoGames.FSAEAD.MakesAtMostQueries A n) :
    A.IsQueryBoundP (fun q => q.isRight = true) n := by
  unfold CryptoGames.FSAEAD.MakesAtMostQueries at h
  exact h.of_imp fun t ht => by cases t <;> [cases ht; rfl]

private theorem fwdU_isRight_zero {ιW : Type} {W : OracleSpec ιW} (u : unifSpec.Domain) :
    (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)).IsQueryBoundP
      (fun q => q.isRight = true) 0 := by
  change (liftM ((unifSpec + W).query (.inl u)) :
    OracleComp (unifSpec + W) _).IsQueryBoundP (fun q => q.isRight = true) 0
  rw [isQueryBoundP_query_iff]; intro h; cases h

/-- All 10 semantic `qOut` target-query bounds required by `Fig8SimHoles` on `qbClasses`. -/
structure Fig8QOutBounds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {idOf : Party → IdentityKey} {lam : Pt}
    (n q qep : ℕ) (R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam) : Prop where
  challSim : ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT R.challSim).eval (fun _ => X) ()).IsQueryBoundP (fun qy => qy.isRight = true) q
  privRedB : ∀ i < qep + 1, ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT (R.privRedB i)).eval (fun _ => X) ()).IsQueryBoundP (fun qy => qy.isRight = true) q
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1), ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT (R.redCKAAuth tL)).eval (fun _ => X) ()).IsQueryBoundP
      (fun qy => qy.isRight = true) (min (2 * q) (q + 2))
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ X, (qbClasses Pt ℓ n q).f8 X →
      ((fig8ToSessOps K decT (R.redPRNGAuth tL t)).eval (fun _ => X) ()).IsQueryBoundP
        (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3))
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 2), ∀ j < q + 1, ∀ stage la,
      ∀ X, (qbClasses Pt ℓ n q).f8 X →
        ((fig8ToSessOps K decT (R.redFSAuth stage la j tL t)).eval (fun _ => X) ()).IsQueryBoundP
          (fun qy => qy.isRight = true) (min (2 * q) (q + 2))
  redCKAPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ X, (qbClasses Pt ℓ n q).f8 X →
      ((fig8ToSessOps K decT (R.redCKAPriv tL i)).eval (fun _ => X) ()).IsQueryBoundP
        (fun qy => qy.isRight = true) (min (2 * q) (q + 2))
  redCKAPrivU : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ X, (qbClasses Pt ℓ n q).f8 X →
      ((fig8ToSessOps K decT (R.redCKAPrivU tL i)).eval (fun _ => X) ()).IsQueryBoundP
        (fun qy => qy.isRight = true) (min (2 * q) (q + 2))
  redPRNGPriv : ∀ i < qep + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ X, (qbClasses Pt ℓ n q).f8 X →
      ((fig8ToSessOps K decT (R.redPRNGPriv tL i)).eval (fun _ => X) ()).IsQueryBoundP
        (fun qy => qy.isRight = true) (min (2 + 2 * q) (min (q + 3) (2 * qep + 2)))
  redFSPriv : ∀ i < qep + 1, ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT (R.redFSPriv i)).eval (fun _ => X) ()).IsQueryBoundP
      (fun qy => qy.isRight = true) (min (2 * q) (q + 2))
  redFSPrivCoin : ∀ i < qep + 1, ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT (R.redFSPrivCoin i)).eval (fun _ => X) ()).IsQueryBoundP
      (fun qy => qy.isRight = true) (min (2 * q) (q + 2))

/-- Discharges all 10 `Fig8QOutBounds` fields from `fig8CostedBounds`. -/
theorem fig8QOutBounds_of_bounded {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt)
    {idOf : Party → IdentityKey} {lam : Pt}
    (n q qep : ℕ) {R : Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT idOf lam}
    (hF8 : fig8CostedBounds q qep R) :
    Fig8QOutBounds (K := K) (decT := decT) n q qep R := by
  rcases hF8 with ⟨h1, h2, _, _, _, _, _, _, _, _, h11, h12, h13, h14, h15, h16, h17, h18⟩
  exact
    { challSim := fun X hX => by rw [fig8ToSessOps_eval]; exact gRedBounded_eval_inr h1 (hX : X.IsQueryBoundP _ _) (fun t => by cases t <;> simp [isGameQuery]) fwdU_isRight_zero ()
      privRedB := fun i hi X hX => by rw [fig8ToSessOps_eval]; exact gRedBounded_eval_inr (h2 i hi) (hX : X.IsQueryBoundP _ _) (fun t => by cases t <;> simp [isGameQuery]) fwdU_isRight_zero ()
      redCKAAuth := fun tL htL X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_cka (h11 tL htL X hX)
      redPRNGAuth := fun tL htL t ht X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_prng (h14 tL htL t ht X hX)
      redFSAuth := fun tL htL t ht j hj stage la X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_fs (h16 tL htL t ht j hj stage la X hX)
      redCKAPriv := fun i hi tL htL X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_cka (h12 i hi tL htL X hX)
      redCKAPrivU := fun i hi tL htL X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_cka (h13 i hi tL htL X hX)
      redPRNGPriv := fun i hi tL htL X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_prng (h15 i hi tL htL X hX)
      redFSPriv := fun i hi X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_fs (h17 i hi X hX)
      redFSPrivCoin := fun i hi X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_fs (h18 i hi X hX) }

/-- All 12 semantic `qOut` target-query bounds required by `OuterDFSimHoles` on `qbClasses`. -/
structure OuterDFQOutBounds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (n qep q : ℕ) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam) : Prop where
  simFig8 : ∀ X, (qbClasses Pt ℓ n q).sess X →
    (R.simFig8.eval (fun _ => X) ()).IsQueryBoundP (fun qy => qy.isRight = true) q
  simDeliverForge : ∀ X, (qbClasses Pt ℓ n q).sess X →
    (R.simDeliverForge.eval (fun _ => X) ()).IsQueryBoundP (fun qy => qy.isRight = true) q
  challSimDF : ∀ X, (qbClasses Pt ℓ n q).df X →
    ((fig8ToSessOps K decT R.challSimDF).eval (fun _ => X) ()).IsQueryBoundP (fun qy => qy.isRight = true) q
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, (qbClasses Pt ℓ n q).df X →
    ((fig8ToSessOps K decT (R.B_cka (some (t - 2)) t)).eval (fun _ => X) ()).IsQueryBoundP
      (fun qy => qy.isRight = true) (2 + 2 * q)
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ X, (qbClasses Pt ℓ n q).df X →
    ((fig8ToSessOps K decT (R.B_prng (some (t - 2)) t)).eval (fun _ => X) ()).IsQueryBoundP
      (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3))
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la,
    ∀ X, (qbClasses Pt ℓ n q).df X →
      ((fig8ToSessOps K decT (R.B_fs stage la j (some (t - 2)) t)).eval (fun _ => X) ()).IsQueryBoundP
        (fun qy => qy.isRight = true) (min (2 * q) (q + 2))
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, (qbClasses Pt ℓ n q).df X →
    ((fig8ToSessOps K decT (R.B_cka (some (t - 3)) t)).eval (fun _ => X) ()).IsQueryBoundP
      (fun qy => qy.isRight = true) (2 + 2 * q)
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ X, (qbClasses Pt ℓ n q).df X →
    ((fig8ToSessOps K decT (R.B_prng (some (t - 3)) t)).eval (fun _ => X) ()).IsQueryBoundP
      (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3))
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la,
    ∀ X, (qbClasses Pt ℓ n q).df X →
      ((fig8ToSessOps K decT (R.B_fs stage la j (some (t - 3)) t)).eval (fun _ => X) ()).IsQueryBoundP
        (fun qy => qy.isRight = true) (min (2 * q) (q + 2))
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ X, (qbClasses Pt ℓ n q).df X →
      ((fig8ToSessOps K decT (R.B_cka_u tL par)).eval (fun _ => X) ()).IsQueryBoundP
        (fun qy => qy.isRight = true) (2 + 2 * q)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ X, (qbClasses Pt ℓ n q).df X →
      ((fig8ToSessOps K decT (R.B_prng_u tL par t)).eval (fun _ => X) ()).IsQueryBoundP
        (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3))
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la,
      ∀ X, (qbClasses Pt ℓ n q).df X →
        ((fig8ToSessOps K decT (R.B_fs_u stage la j tL par t)).eval (fun _ => X) ()).IsQueryBoundP
          (fun qy => qy.isRight = true) (min (2 * q) (q + 2))

/-- Discharges all 12 `OuterDFQOutBounds` fields from `sessionCostedReductionsBounded`. -/
theorem outerDFQOutBounds_of_bounded {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {idA idB : IdentityKey}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (n qep q : ℕ) {R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam}
    (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R) :
    OuterDFQOutBounds n qep q R := by
  rcases hB with ⟨_, _, _, hSimF8, hSimDF, _, _, hChallDF, hC2, hC3, hCU, hM2, hM3, hMU⟩
  exact
    { simFig8 := fun X hX => gRedBounded_eval_inr hSimF8 (hX.1 : X.IsQueryBoundP _ _) (fun t => by cases t <;> simp [isGameQuery]) fwdU_isRight_zero ()
      simDeliverForge := fun X hX => gRedBounded_eval_inr hSimDF (hX.1 : X.IsQueryBoundP _ _) (fun t => by cases t <;> simp [isGameQuery]) fwdU_isRight_zero ()
      challSimDF := fun X hX => by rw [fig8ToSessOps_eval]; exact gRedBounded_eval_inr hChallDF hX (fun t => by cases t <;> simp [isGameQuery]) fwdU_isRight_zero ()
      B_cka2 := fun t ht X hX => by rw [fig8ToSessOps_eval]; exact gRedBounded_eval_inr (hC2 t ht).1 hX (fun t => by cases t <;> simp [isGameQuery]) fwdU_isRight_zero ()
      B_prng2 := fun t ht X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_prng (hM2 t ht X hX).1
      B_fs2 := fun t ht j hj stage la X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_fs ((hM2 t ht X hX).2 j hj stage la)
      B_cka3 := fun t ht X hX => by rw [fig8ToSessOps_eval]; exact gRedBounded_eval_inr (hC3 t ht).1 hX (fun t => by cases t <;> simp [isGameQuery]) fwdU_isRight_zero ()
      B_prng3 := fun t ht X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_prng (hM3 t ht X hX).1
      B_fs3 := fun t ht j hj stage la X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_fs ((hM3 t ht X hX).2 j hj stage la)
      B_cka_u := fun tL htL par X hX => by rw [fig8ToSessOps_eval]; exact gRedBounded_eval_inr (hCU tL htL par).1 hX (fun t => by cases t <;> simp [isGameQuery]) fwdU_isRight_zero ()
      B_prng_u := fun tL htL par t ht X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_prng (hMU tL htL par t ht X hX).1
      B_fs_u := fun tL htL par t ht j hj stage la X hX => by rw [fig8ToSessOps_eval]; exact isRight_of_fs ((hMU tL htL par t ht X hX).2 j hj stage la) }

/-- **Unconditional `Fig8QOutBounds` on `v1SessionRedsHaltedClamped` at epoch cap `qep + 1`.** -/
theorem fig8QOutBounds_clamped {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ n : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    Fig8QOutBounds (K := K) (decT := decT) n q (qep + 1)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 :=
  fig8QOutBounds_of_bounded K decT n q (qep + 1)
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).2.1

/-- **Unconditional `OuterDFQOutBounds` on `v1SessionRedsHaltedClamped`.** -/
theorem outerDFQOutBounds_clamped {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ n : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    OuterDFQOutBounds n qep q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) :=
  outerDFQOutBounds_of_bounded n qep q
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)

end QOutDischarges

end Computational.Proofs.WordRAM.Session.Fig8LiftCosts
