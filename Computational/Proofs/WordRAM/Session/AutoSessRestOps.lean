/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import OpQTbl/SampQTbl/qFree appear in exported exprOpCount/compOpSampCount definitions
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExprOps/CompOps/RedOps appear in exported tactic helpers
public import Computational.Proofs.WordRAM.Compile.LiftOpsOn  -- proof-setup: allow-public-import ExprOps/CompOps congruence helpers

/-!
# Automated `ExprOps` / `CompOps` / `RedOps` & `exprOpCount` / `compOpSampCount` Prover (`AutoSessRestOps`)

**Not trusted.** Proof-producing Lean 4 meta-tactics (`std3` axioms only; zero `native_decide`,
zero `bv_decide`, zero `unsafe`):

* **`auto_ops` / `auto_ops [h₁, ...]`**: head-dispatched structural prover for `ExprOps P e`,
  `CompOps P c`, and `RedOps P R`. Unfolds DSL builder definitions on demand, applies
  head-indexed hook lemmas before unfolding, caches closed sub-proofs, splits Lean-level `ite`/`dite`
  guards, and discharges concrete `P o` leaves via definitional equality (`rfl`).
* **`exprOpCount` / `compOpSampCount` & `auto_op_count` / `auto_op_count [h₁, ...]`**: bottom-up
  structural bound synthesizer for tabled-operator and tabled-sampler counts on `Expr`/`Comp`,
  automatically collapsing `0`-count loops with symbolic iteration bounds `K` and discharging
  arithmetic totals cleanly.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.AutoSessRestOps

open OracleSpec
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl qFree)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)

/-! ## §1. Structural `ExprOps` / `CompOps` & `exprOpCount` / `compOpSampCount` Lemmas -/

section CoreLemmas

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T}

theorem exprOps_renameM_auto (P : O.Op → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      ExprOps P e → ExprOps P (e.renameM ξ)
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .bool _, _
  | _, _, _, _, .nat _, _ | _, _, _, _, .none, _ | _, _, _, _, .nil, _ => trivial
  | _, _, _, ξ, .op _ a, h => ⟨h.1, exprOps_renameM_auto P ξ a h.2⟩
  | _, _, _, ξ, .mulK _ a, h | _, _, _, ξ, .divK _ a, h | _, _, _, ξ, .modK _ a, h
  | _, _, _, ξ, .not a, h | _, _, _, ξ, .fst a, h | _, _, _, ξ, .snd a, h
  | _, _, _, ξ, .inl a, h | _, _, _, ξ, .inr a, h | _, _, _, ξ, .some a, h
  | _, _, _, ξ, .len a, h | _, _, _, ξ, .tconst a, h => exprOps_renameM_auto P ξ a h
  | _, _, _, ξ, .add a b, h | _, _, _, ξ, .sub a b, h | _, _, _, ξ, .lt a b, h
  | _, _, _, ξ, .eqN a b, h | _, _, _, ξ, .and a b, h | _, _, _, ξ, .pair a b, h
  | _, _, _, ξ, .cons a b, h | _, _, _, ξ, .take a b, h | _, _, _, ξ, .appendL _ a b, h
  | _, _, _, ξ, .tget a b, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P ξ b h.2⟩
  | _, _, _, ξ, .findB _ a b, h | _, _, _, ξ, .anyB _ a b, h | _, _, _, ξ, .mapB _ a b, h
  | _, _, _, ξ, .letE a b, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P (liftRen ξ) b h.2⟩
  | _, _, _, ξ, .ite a b c, h | _, _, _, ξ, .tset a b c, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P ξ b h.2.1,
       exprOps_renameM_auto P ξ c h.2.2⟩
  | _, _, _, ξ, .caseOpt a b c, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P ξ b h.2.1,
       exprOps_renameM_auto P (liftRen ξ) c h.2.2⟩
  | _, _, _, ξ, .caseSum a b c, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P (liftRen ξ) b h.2.1,
       exprOps_renameM_auto P (liftRen ξ) c h.2.2⟩
  | _, _, _, ξ, .foldrB _ a b c, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P ξ b h.2.1,
       exprOps_renameM_auto P (liftRen (liftRen ξ)) c h.2.2⟩

theorem compOps_renameM_auto (P : O.Op → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      CompOps P c → CompOps P (c.renameM ξ)
  | _, _, _, ξ, .ret e, h | _, _, _, ξ, .sample _ e, h | _, _, _, ξ, .query _ e, h =>
      exprOps_renameM_auto P ξ e h
  | _, _, _, ξ, .bind c k, h =>
      ⟨compOps_renameM_auto P ξ c h.1, compOps_renameM_auto P (liftRen ξ) k h.2⟩
  | _, _, _, ξ, .ite b c d, h =>
      ⟨exprOps_renameM_auto P ξ b h.1, compOps_renameM_auto P ξ c h.2.1,
       compOps_renameM_auto P ξ d h.2.2⟩
  | _, _, _, ξ, .caseOpt e n s, h =>
      ⟨exprOps_renameM_auto P ξ e h.1, compOps_renameM_auto P ξ n h.2.1,
       compOps_renameM_auto P (liftRen ξ) s h.2.2⟩
  | _, _, _, ξ, .caseSum e l r, h =>
      ⟨exprOps_renameM_auto P ξ e h.1, compOps_renameM_auto P (liftRen ξ) l h.2.1,
       compOps_renameM_auto P (liftRen ξ) r h.2.2⟩
  | _, _, _, ξ, .iter _ e body, h | _, _, _, ξ, .findM _ e body, h
  | _, _, _, ξ, .anyM _ e body, h | _, _, _, ξ, .mapM _ e body, h =>
      ⟨exprOps_renameM_auto P ξ e h.1, compOps_renameM_auto P (liftRen ξ) body h.2⟩
  | _, _, _, ξ, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_renameM_auto P ξ l h.1, compOps_renameM_auto P (liftRen ξ) p h.2.1,
       exprOps_renameM_auto P (liftRen ξ) mk h.2.2⟩
  | _, _, _, ξ, .foldM _ l z f, h =>
      ⟨exprOps_renameM_auto P ξ l h.1, exprOps_renameM_auto P ξ z h.2.1,
       compOps_renameM_auto P (liftRen (liftRen ξ)) f h.2.2⟩

/-- Exact tabled-op count on `Expr`, zero on all `qFree` pure loops. -/
@[expose] def exprOpCount (tbl : OpQTbl O T') :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => (if (tbl o).isSome then 1 else 0) + exprOpCount tbl a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    exprOpCount tbl a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => exprOpCount tbl a + exprOpCount tbl b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
    exprOpCount tbl c + max (exprOpCount tbl a) (exprOpCount tbl b)
  | _, _, .tset c a b => exprOpCount tbl c + exprOpCount tbl a + exprOpCount tbl b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    exprOpCount tbl l + K * exprOpCount tbl p
  | _, _, .foldrB K l z f =>
    exprOpCount tbl l + exprOpCount tbl z + K * exprOpCount tbl f

/-- Exact tabled-op + tabled-sampler count on `Comp`. -/
@[expose] def compOpSampCount (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprOpCount tbl e
  | _, _, .bind c k => compOpSampCount tbl stbl c + compOpSampCount tbl stbl k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprOpCount tbl b + max (compOpSampCount tbl stbl c) (compOpSampCount tbl stbl d)
  | _, _, .sample s e => exprOpCount tbl e + (if (stbl s).isSome then 1 else 0)
  | _, _, .query _ e => exprOpCount tbl e
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body =>
    exprOpCount tbl e + n * compOpSampCount tbl stbl body
  | _, _, .consumeFirstM K l p mk =>
    exprOpCount tbl l + K * (compOpSampCount tbl stbl p + exprOpCount tbl mk)
  | _, _, .foldM K l z f =>
    exprOpCount tbl l + exprOpCount tbl z + K * compOpSampCount tbl stbl f

theorem exprOpCount_renameM (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprOpCount tbl (e.renameM ξ) = exprOpCount tbl e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .op _ a => by simp only [Expr.renameM, exprOpCount, exprOpCount_renameM tbl ξ a]
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a | _, _, _, ξ, .not a
  | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a
  | _, _, _, ξ, .some a | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a =>
      exprOpCount_renameM tbl ξ a
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b | _, _, _, ξ, .eqN a b
  | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b
  | _, _, _, ξ, .appendL _ a b | _, _, _, ξ, .tget a b => by
      simp only [Expr.renameM, exprOpCount, exprOpCount_renameM tbl ξ a,
        exprOpCount_renameM tbl ξ b]
  | _, _, _, ξ, .findB _ a b | _, _, _, ξ, .anyB _ a b | _, _, _, ξ, .mapB _ a b
  | _, _, _, ξ, .letE a b => by
      simp only [Expr.renameM, exprOpCount, exprOpCount_renameM tbl ξ a,
        exprOpCount_renameM tbl (liftRen ξ) b]
  | _, _, _, ξ, .ite a b c | _, _, _, ξ, .tset a b c => by
      simp only [Expr.renameM, exprOpCount, exprOpCount_renameM tbl ξ a,
        exprOpCount_renameM tbl ξ b, exprOpCount_renameM tbl ξ c]
  | _, _, _, ξ, .caseOpt a b c => by
      simp only [Expr.renameM, exprOpCount, exprOpCount_renameM tbl ξ a,
        exprOpCount_renameM tbl ξ b, exprOpCount_renameM tbl (liftRen ξ) c]
  | _, _, _, ξ, .caseSum a b c => by
      simp only [Expr.renameM, exprOpCount, exprOpCount_renameM tbl ξ a,
        exprOpCount_renameM tbl (liftRen ξ) b, exprOpCount_renameM tbl (liftRen ξ) c]
  | _, _, _, ξ, .foldrB _ a b c => by
      simp only [Expr.renameM, exprOpCount, exprOpCount_renameM tbl ξ a,
        exprOpCount_renameM tbl ξ b, exprOpCount_renameM tbl (liftRen (liftRen ξ)) c]

theorem compOpSampCount_renameM (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compOpSampCount tbl stbl (c.renameM ξ) = compOpSampCount tbl stbl c
  | _, _, _, ξ, .ret e | _, _, _, ξ, .query _ e => exprOpCount_renameM tbl ξ e
  | _, _, _, ξ, .sample _ e => by
      simp only [Comp.renameM, compOpSampCount, exprOpCount_renameM tbl ξ e]
  | _, _, _, ξ, .bind c k => by
      simp only [Comp.renameM, compOpSampCount, compOpSampCount_renameM tbl stbl ξ c,
        compOpSampCount_renameM tbl stbl (liftRen ξ) k]
  | _, _, _, ξ, .ite b c d => by
      simp only [Comp.renameM, compOpSampCount, exprOpCount_renameM tbl ξ b,
        compOpSampCount_renameM tbl stbl ξ c, compOpSampCount_renameM tbl stbl ξ d]
  | _, _, _, ξ, .caseOpt b c d => by
      simp only [Comp.renameM, compOpSampCount, exprOpCount_renameM tbl ξ b,
        compOpSampCount_renameM tbl stbl ξ c, compOpSampCount_renameM tbl stbl (liftRen ξ) d]
  | _, _, _, ξ, .caseSum b c d => by
      simp only [Comp.renameM, compOpSampCount, exprOpCount_renameM tbl ξ b,
        compOpSampCount_renameM tbl stbl (liftRen ξ) c,
        compOpSampCount_renameM tbl stbl (liftRen ξ) d]
  | _, _, _, ξ, .iter _ e body | _, _, _, ξ, .findM _ e body | _, _, _, ξ, .anyM _ e body
  | _, _, _, ξ, .mapM _ e body => by
      simp only [Comp.renameM, compOpSampCount, exprOpCount_renameM tbl ξ e,
        compOpSampCount_renameM tbl stbl (liftRen ξ) body]
  | _, _, _, ξ, .consumeFirstM _ l p mk => by
      simp only [Comp.renameM, compOpSampCount, exprOpCount_renameM tbl ξ l,
        compOpSampCount_renameM tbl stbl (liftRen ξ) p, exprOpCount_renameM tbl (liftRen ξ) mk]
  | _, _, _, ξ, .foldM _ l z f => by
      simp only [Comp.renameM, compOpSampCount, exprOpCount_renameM tbl ξ l,
        exprOpCount_renameM tbl ξ z, compOpSampCount_renameM tbl stbl (liftRen (liftRen ξ)) f]

theorem count_norm_lhs {a a' k : ℕ} (h : a' ≤ k) (heq : a = a') : a ≤ k :=
  heq ▸ h

theorem count_expr_congr (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    {e₁ e₂ : Expr O Γ t} {k : ℕ} (h : exprOpCount tbl e₂ ≤ k) (heq : e₁ = e₂) :
    exprOpCount tbl e₁ ≤ k :=
  heq ▸ h

theorem count_comp_congr (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} {c₁ c₂ : Comp O I Γ t} {k : ℕ}
    (h : compOpSampCount tbl stbl c₂ ≤ k) (heq : c₁ = c₂) :
    compOpSampCount tbl stbl c₁ ≤ k :=
  heq ▸ h

theorem count_norm_rhs {a b k : ℕ} (h : a ≤ b) (hb : Nat.ble b k = true) : a ≤ k :=
  Nat.le_trans h (Nat.le_of_ble_eq_true hb)

theorem count_add_k {a b m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n) (hk : Nat.ble (m + n) k = true) :
    a + b ≤ k :=
  Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_ble_eq_true hk)

theorem count_add3_k {a b c m n p k : ℕ} (ha : a ≤ m) (hb : b ≤ n) (hc : c ≤ p)
    (hk : Nat.ble (m + n + p) k = true) : a + b + c ≤ k :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) (Nat.le_of_ble_eq_true hk)

theorem count_branch_k {c a b mc ma mb k : ℕ} (hc : c ≤ mc) (ha : a ≤ ma) (hb : b ≤ mb)
    (h1 : Nat.ble (mc + ma) k = true) (h2 : Nat.ble (mc + mb) k = true) :
    c + max a b ≤ k := by
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  omega

theorem count_loopK_k {a b K m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    (hk : Nat.ble (m + K * n) k = true) : a + K * b ≤ k :=
  Nat.le_trans (Nat.add_le_add ha (Nat.mul_le_mul_left K hb)) (Nat.le_of_ble_eq_true hk)

theorem count_fold0_k {a b c K ma mb k : ℕ} (ha : a ≤ ma) (hb : b ≤ mb) (hc : c ≤ 0)
    (hk : Nat.ble (ma + mb) k = true) : a + b + K * c ≤ k := by
  have h0 : c = 0 := Nat.eq_zero_of_le_zero hc
  have hk' := Nat.le_of_ble_eq_true hk
  rw [h0, Nat.mul_zero, Nat.add_zero]
  omega

theorem count_foldK_k {a b c K ma mb mc k : ℕ} (ha : a ≤ ma) (hb : b ≤ mb) (hc : c ≤ mc)
    (hk : Nat.ble (ma + mb + K * mc) k = true) : a + b + K * c ≤ k :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) (Nat.mul_le_mul_left K hc))
    (Nat.le_of_ble_eq_true hk)

theorem count_op1_k {b : Bool} {a m k : ℕ} (ha : a ≤ m) (hk : Nat.ble (1 + m) k = true) :
    (if b then 1 else 0) + a ≤ k := by
  have hk' := Nat.le_of_ble_eq_true hk
  cases b <;> simp <;> omega

theorem count_samp1_k {b : Bool} {a m k : ℕ} (ha : a ≤ m) (hk : Nat.ble (m + 1) k = true) :
    a + (if b then 1 else 0) ≤ k := by
  have hk' := Nat.le_of_ble_eq_true hk
  cases b <;> simp <;> omega

theorem count_mul_k {a b m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n) (hk : Nat.ble (m * n) k = true) :
    a * b ≤ k :=
  Nat.le_trans (Nat.mul_le_mul ha hb) (Nat.le_of_ble_eq_true hk)

theorem count_max_k {a b m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    (h1 : Nat.ble m k = true) (h2 : Nat.ble n k = true) : max a b ≤ k := by
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  omega

theorem count_add_le {a b m n : ℕ} (ha : a ≤ m) (hb : b ≤ n) : a + b ≤ m + n :=
  Nat.add_le_add ha hb

theorem count_add3_le {a b c m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n) (hc : c ≤ k) :
    a + b + c ≤ m + n + k :=
  Nat.add_le_add (Nat.add_le_add ha hb) hc

theorem count_branch_le {c a b mc ma mb : ℕ} (hc : c ≤ mc) (ha : a ≤ ma) (hb : b ≤ mb) :
    c + max a b ≤ mc + max ma mb :=
  Nat.add_le_add hc (Nat.max_le.mpr ⟨le_trans ha (Nat.le_max_left _ _),
    le_trans hb (Nat.le_max_right _ _)⟩)

theorem count_loop0_le {a b K m : ℕ} (ha : a ≤ m) (hb : b ≤ 0) :
    a + K * b ≤ m := by
  have h0 : b = 0 := Nat.eq_zero_of_le_zero hb
  rw [h0, Nat.mul_zero, Nat.add_zero]
  exact ha

theorem count_loopK_le {a b K m n : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    a + K * b ≤ m + K * n :=
  Nat.add_le_add ha (Nat.mul_le_mul_left K hb)

theorem count_fold0_le {a b c K ma mb : ℕ} (ha : a ≤ ma) (hb : b ≤ mb) (hc : c ≤ 0) :
    a + b + K * c ≤ ma + mb := by
  have h0 : c = 0 := Nat.eq_zero_of_le_zero hc
  rw [h0, Nat.mul_zero, Nat.add_zero]
  exact Nat.add_le_add ha hb

theorem count_foldK_le {a b c K ma mb mc : ℕ} (ha : a ≤ ma) (hb : b ≤ mb) (hc : c ≤ mc) :
    a + b + K * c ≤ ma + mb + K * mc :=
  Nat.add_le_add (Nat.add_le_add ha hb) (Nat.mul_le_mul_left K hc)

theorem count_op0_le {b : Bool} {a m : ℕ} (hb : b = false) (ha : a ≤ m) :
    (if b then 1 else 0) + a ≤ m := by
  rw [hb]; simpa using ha

theorem count_op1_le {b : Bool} {a m : ℕ} (ha : a ≤ m) :
    (if b then 1 else 0) + a ≤ 1 + m := by
  cases b <;> simp <;> omega

theorem count_samp0_le {b : Bool} {a m : ℕ} (hb : b = false) (ha : a ≤ m) :
    a + (if b then 1 else 0) ≤ m := by
  rw [hb]; simpa using ha

theorem count_samp1_le {b : Bool} {a m : ℕ} (ha : a ≤ m) :
    a + (if b then 1 else 0) ≤ m + 1 := by
  cases b <;> simp <;> omega

theorem count_mul_le {a b m n : ℕ} (ha : a ≤ m) (hb : b ≤ n) : a * b ≤ m * n :=
  Nat.mul_le_mul ha hb

theorem count_max_le {a b m n : ℕ} (ha : a ≤ m) (hb : b ≤ n) : max a b ≤ max m n := by
  omega

theorem count_eq_zero_of_le_zero {a : ℕ} (h : a ≤ 0) : a = 0 :=
  Nat.eq_zero_of_le_zero h

theorem count_renameM_expr_le (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t)
    {k : ℕ} (h : exprOpCount tbl e ≤ k) :
    exprOpCount tbl (e.renameM ξ) ≤ k := by
  rw [exprOpCount_renameM]; exact h

theorem count_renameM_comp_le (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t)
    {k : ℕ} (h : compOpSampCount tbl stbl c ≤ k) :
    compOpSampCount tbl stbl (c.renameM ξ) ≤ k := by
  rw [compOpSampCount_renameM]; exact h

end CoreLemmas

/-! ## §2. `auto_ops` Meta-Tactic (`ExprOps` / `CompOps` / `RedOps`) -/

section AutoOpsTactic

open Lean Meta Elab Tactic

private meta def exprUnaryCtors : Array Name := #[
  `ReductionDsl.Expr.mulK, `ReductionDsl.Expr.divK, `ReductionDsl.Expr.modK,
  `ReductionDsl.Expr.not, `ReductionDsl.Expr.fst, `ReductionDsl.Expr.snd,
  `ReductionDsl.Expr.inl, `ReductionDsl.Expr.inr, `ReductionDsl.Expr.some,
  `ReductionDsl.Expr.len, `ReductionDsl.Expr.tconst
]

private meta def exprLeafCtors : Array Name := #[
  `ReductionDsl.Expr.var, `ReductionDsl.Expr.unit, `ReductionDsl.Expr.bool,
  `ReductionDsl.Expr.nat, `ReductionDsl.Expr.none, `ReductionDsl.Expr.nil
]

private meta def exprBinaryCtors : Array Name := #[
  `ReductionDsl.Expr.add, `ReductionDsl.Expr.sub, `ReductionDsl.Expr.lt,
  `ReductionDsl.Expr.eqN, `ReductionDsl.Expr.and, `ReductionDsl.Expr.pair,
  `ReductionDsl.Expr.cons, `ReductionDsl.Expr.take, `ReductionDsl.Expr.appendL,
  `ReductionDsl.Expr.findB, `ReductionDsl.Expr.anyB, `ReductionDsl.Expr.mapB,
  `ReductionDsl.Expr.tget, `ReductionDsl.Expr.letE
]

private meta def exprTernaryCtors : Array Name := #[
  `ReductionDsl.Expr.ite, `ReductionDsl.Expr.caseOpt, `ReductionDsl.Expr.caseSum,
  `ReductionDsl.Expr.foldrB, `ReductionDsl.Expr.tset
]

private meta def isExprCtor (n : Name) : Bool :=
  n == `ReductionDsl.Expr.op || exprLeafCtors.contains n || exprUnaryCtors.contains n ||
    exprBinaryCtors.contains n || exprTernaryCtors.contains n

private meta def isCompCtor (n : Name) : Bool :=
  n == `ReductionDsl.Comp.ret || n == `ReductionDsl.Comp.sample || n == `ReductionDsl.Comp.query ||
  n == `ReductionDsl.Comp.bind || n == `ReductionDsl.Comp.ite || n == `ReductionDsl.Comp.caseOpt ||
  n == `ReductionDsl.Comp.caseSum || n == `ReductionDsl.Comp.iter || n == `ReductionDsl.Comp.findM ||
  n == `ReductionDsl.Comp.anyM || n == `ReductionDsl.Comp.mapM ||
  n == `ReductionDsl.Comp.consumeFirstM || n == `ReductionDsl.Comp.foldM

private meta def isStopHead (n : Name) (hookKeys : Std.HashSet Name) : Bool :=
  isExprCtor n || isCompCtor n || hookKeys.contains n ||
    n == `ReductionDsl.Expr.renameM || n == `ReductionDsl.Comp.renameM ||
    n == `ite || n == `dite

/-- Reduces `e` until its head is a DSL constructor, `renameM`, a registered hook constant,
an `ite`/`dite`, or cannot be unfolded further. Never unfolds inside arguments. -/
private meta def reduceToDslHeadAux (hookKeys : Std.HashSet Name) : Nat → Lean.Expr → MetaM Lean.Expr
  | 0, e => return e
  | fuel + 1, e => do
    let e ← whnfCore e
    let fn := e.getAppFn
    match fn with
    | .const n _ =>
      if isStopHead n hookKeys then
        return e
      else
        match ← unfoldDefinition? e with
        | some e' =>
          if e' == e then return e
          else reduceToDslHeadAux hookKeys fuel e'
        | none => return e
    | .fvar fv =>
      if let some val ← fv.getValue? then
        let args := e.getAppArgs
        reduceToDslHeadAux hookKeys fuel (val.beta args)
      else
        return e
    | _ => return e

private meta def reduceToDslHead (hookKeys : Std.HashSet Name) (e : Lean.Expr) :
    MetaM Lean.Expr :=
  reduceToDslHeadAux hookKeys 64 e

private meta inductive HookSpec where
  | const (name : Name)
  | fvar (id : FVarId)
  | term (stx : Term)

private meta def extractHookHeadTy (ty : Lean.Expr) : MetaM (Option Name) := do
  let (_, _, body) ← forallMetaTelescopeReducing ty
  let body ← whnfR body
  let fn := body.getAppFn
  let args := body.getAppArgs
  let dslArg? : Option Lean.Expr :=
    if fn.isConstOf ``ExprOps && args.size ≥ 6 then some args[5]!
    else if fn.isConstOf ``CompOps && args.size ≥ 9 then some args[8]!
    else if fn.isConstOf ``LE.le && args.size ≥ 4 then
      let lhs := args[2]!
      let lfn := lhs.getAppFn
      let largs := lhs.getAppArgs
      if lfn.isConstOf ``exprOpCount && largs.size ≥ 8 then some largs[7]!
      else if lfn.isConstOf ``compOpSampCount && largs.size ≥ 12 then some largs[11]!
      else none
    else if fn.isConstOf ``Eq && args.size ≥ 3 then
      let lhs := args[1]!
      let lfn := lhs.getAppFn
      let largs := lhs.getAppArgs
      if lfn.isConstOf ``exprOpCount && largs.size ≥ 8 then some largs[7]!
      else if lfn.isConstOf ``compOpSampCount && largs.size ≥ 12 then some largs[11]!
      else none
    else none
  match dslArg? with
  | none => return none
  | some arg =>
    let arg ← whnfCore arg
    match arg.getAppFn with
    | .const n _ =>
      if isExprCtor n || isCompCtor n then return none else return some n
    | _ => return none

private meta def resolveHookSpec (stx : Term) : TacticM (HookSpec × Option Lean.Expr) := do
  if stx.raw.isIdent then
    let id := stx.raw.getId
    if let some decl := (← getLCtx).findFromUserName? id then
      return (.fvar decl.fvarId, some decl.type)
    try
      let nm ← resolveGlobalConstNoOverload stx
      let info ← getConstInfo nm
      return (.const nm, some info.type)
    catch _ => pure ()
  let ty? ← withoutModifyingState do
    try
      let e ← withoutRecover <| Term.withoutErrToSorry <| elabTerm stx none
      return some (← inferType e)
    catch _ => return none
  return (.term stx, ty?)

private meta def mkHookExpr (hk : HookSpec) : TacticM Lean.Expr := do
  match hk with
  | .const nm => mkConstWithFreshMVarLevels nm
  | .fvar id => return mkFVar id
  | .term stx => elabTerm stx none

private meta def tryApplyHook (g : MVarId) (hk : HookSpec) : TacticM (Option (List MVarId)) := do
  let s ← saveState
  try
    let savedLog ← Core.getMessageLog
    Core.resetMessageLog
    let gs ← withoutRecover <| Term.withoutErrToSorry <| do
      let val ← mkHookExpr hk
      g.apply val
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog savedLog
    if hasErr then
      restoreState s
      return none
    -- Reject if proof introduced sorry
    let pf ← instantiateMVars (mkMVar g)
    if pf.hasSorry then
      restoreState s
      return none
    return some gs
  catch _ =>
    restoreState s
    return none

private meta def tryCloseOpLeaf (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let ty ← whnfCore (← instantiateMVars (← g.getType))
    -- Fast path: `p o = true` via `rfl`
    if ty.isAppOfArity ``Eq 3 then
      let args := ty.getAppArgs
      if ← withTransparency .default <| isDefEq args[1]! args[2]! then
        let u ← getLevel args[0]!
        g.assign (mkApp2 (mkConst ``Eq.refl [u]) args[0]! args[1]!)
        return true
    -- Check local assumptions
    if ← g.assumptionCore then
      return true
    restoreState s
    return false
  catch _ =>
    restoreState s
    return false

private meta structure OpsCtx where
  hooksByHead : Std.HashMap Name (Array HookSpec)
  fallbackHooks : Array HookSpec
  hookKeys : Std.HashSet Name

private meta structure OpsState where
  exprCache : Std.HashMap (Lean.Expr × Lean.Expr) (Lean.Expr × Lean.Expr) := {}
  compCache : Std.HashMap (Lean.Expr × Lean.Expr) (Lean.Expr × Lean.Expr) := {}
  opCache : Std.HashMap (Lean.Expr × Lean.Expr) (Lean.Expr × Lean.Expr) := {}
  residuals : Array MVarId := #[]

private meta def buildOpsCtx (stxs : Array Term) : TacticM OpsCtx := do
  let mut byHead : Std.HashMap Name (Array HookSpec) := {}
  let mut fallback : Array HookSpec := #[]
  let mut keys : Std.HashSet Name := {}
  for stx in stxs do
    let (hk, ty?) ← resolveHookSpec stx
    let key? ← match ty? with
      | some ty => withoutModifyingState <| extractHookHeadTy ty
      | none => pure none
    match key? with
    | some k =>
      keys := keys.insert k
      let arr := byHead.getD k #[]
      byHead := byHead.insert k (arr.push hk)
    | none =>
      fallback := fallback.push hk
  return { hooksByHead := byHead, fallbackHooks := fallback, hookKeys := keys }

private meta def mkAndProp (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``And) a b

private meta def mkAndIntro (a b pa pb : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``And.intro) a b pa pb

mutual

private meta partial def buildOpLeaf (ctx : OpsCtx) (P o : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let key := (P, o)
  if let some hit := (← get).opCache[key]? then
    return hit
  let ty := P.beta #[o]
  let tyW ← whnfCore ty
  if tyW.isConstOf ``True then
    let res := (ty, mkConst ``True.intro)
    modify fun st => { st with opCache := st.opCache.insert key res }
    return res
  if tyW.isAppOfArity ``Eq 3 then
    let a := tyW.getAppArgs
    if ← withTransparency .default <| isDefEq a[1]! a[2]! then
      let u ← getLevel a[0]!
      let pf := mkApp2 (mkConst ``Eq.refl [u]) a[0]! a[1]!
      let res := (ty, pf)
      modify fun st => { st with opCache := st.opCache.insert key res }
      return res
  let mv ← mkFreshExprMVar ty
  let g := mv.mvarId!
  if ← g.assumptionCore then
    let pf ← instantiateMVars mv
    let res := (ty, pf)
    modify fun st => { st with opCache := st.opCache.insert key res }
    return res
  for hStx in ctx.fallbackHooks do
    if let some subGs ← tryApplyHook g hStx then
      for sg in subGs do solveSubgoal ctx sg
      let pf ← instantiateMVars mv
      return (ty, pf)
  modify fun st => { st with residuals := st.residuals.push g }
  return (ty, mv)

private meta partial def buildExprOps (ctx : OpsCtx) (S O P eRaw : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let key := (P, eRaw)
  if let some hit := (← get).exprCache[key]? then
    return hit
  let e ← reduceToDslHead ctx.hookKeys eRaw
  let res ← do
    if let .const hName _ := e.getAppFn then
      if let some hArr := ctx.hooksByHead[hName]? then
        let goalTy ← mkAppM ``ExprOps #[P, e]
        let mut hooked? : Option (Lean.Expr × Lean.Expr) := none
        for hStx in hArr do
          let mv ← mkFreshExprMVar goalTy
          if let some subGs ← tryApplyHook mv.mvarId! hStx then
            for sg in subGs do solveSubgoal ctx sg
            let pf ← instantiateMVars mv
            hooked? := some (goalTy, pf)
            break
        if let some r := hooked? then
          pure r
        else
          buildExprOpsCore ctx S O P e hName
      else
        buildExprOpsCore ctx S O P e hName
    else
      buildExprOpsFallback ctx S O P e
  modify fun st => { st with exprCache := st.exprCache.insert key res }
  return res

private meta partial def buildExprOpsCore (ctx : OpsCtx) (S O P e : Lean.Expr) (hName : Name) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let eArgs := e.getAppArgs
  if exprLeafCtors.contains hName then
    return (mkConst ``True, mkConst ``True.intro)
  if hName == `ReductionDsl.Expr.op && eArgs.size ≥ 2 then
    let o := eArgs[eArgs.size - 2]!
    let a := eArgs[eArgs.size - 1]!
    let (tyOp, pfOp) ← buildOpLeaf ctx P o
    let (tyA, pfA) ← buildExprOps ctx S O P a
    return (mkAndProp tyOp tyA, mkAndIntro tyOp tyA pfOp pfA)
  if exprUnaryCtors.contains hName && eArgs.size ≥ 1 then
    return ← buildExprOps ctx S O P eArgs[eArgs.size - 1]!
  if exprBinaryCtors.contains hName && eArgs.size ≥ 2 then
    let (tyA, pfA) ← buildExprOps ctx S O P eArgs[eArgs.size - 2]!
    let (tyB, pfB) ← buildExprOps ctx S O P eArgs[eArgs.size - 1]!
    return (mkAndProp tyA tyB, mkAndIntro tyA tyB pfA pfB)
  if exprTernaryCtors.contains hName && eArgs.size ≥ 3 then
    let (tyA, pfA) ← buildExprOps ctx S O P eArgs[eArgs.size - 3]!
    let (tyB, pfB) ← buildExprOps ctx S O P eArgs[eArgs.size - 2]!
    let (tyC, pfC) ← buildExprOps ctx S O P eArgs[eArgs.size - 1]!
    let tyBC := mkAndProp tyB tyC
    let pfBC := mkAndIntro tyB tyC pfB pfC
    return (mkAndProp tyA tyBC, mkAndIntro tyA tyBC pfA pfBC)
  if hName == `ReductionDsl.Expr.renameM && eArgs.size ≥ 3 then
    let ξ := eArgs[eArgs.size - 3]!
    let inner := eArgs[eArgs.size - 1]!
    let (_, pfInner) ← buildExprOps ctx S O P inner
    let goalTy ← mkAppM ``ExprOps #[P, e]
    let pf ← mkAppM ``exprOps_renameM_auto #[P, ξ, inner, pfInner]
    return (goalTy, pf)
  if (hName == `ite || hName == `dite) && eArgs.size ≥ 5 then
    let goalTy ← mkAppM ``ExprOps #[P, e]
    let mv ← mkFreshExprMVar goalTy
    let cond := eArgs[1]!
    let (b1, b2) ← mv.mvarId!.byCases cond
    for (b, _isPos) in [(b1, true), (b2, false)] do
      let gs ← b.mvarId.withContext do
        let nm ← b.fvarId.getUserName
        let id := mkIdent nm
        Tactic.run b.mvarId (evalTactic (← `(tactic| simp only [$id:term, ↓reduceIte, ↓reduceDIte])))
      for sg in gs do
        let saved ← get
        let ((), stSub) ← (solveSubgoal ctx sg).run { residuals := #[] }
        set { saved with residuals := saved.residuals ++ stSub.residuals }
    return (goalTy, ← instantiateMVars mv)
  buildExprOpsFallback ctx S O P e

private meta partial def buildExprOpsFallback (ctx : OpsCtx) (_S _O P e : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let goalTy ← mkAppM ``ExprOps #[P, e]
  let mv ← mkFreshExprMVar goalTy
  let g := mv.mvarId!
  if ← g.assumptionCore then
    return (goalTy, ← instantiateMVars mv)
  for hStx in ctx.fallbackHooks do
    if let some subGs ← tryApplyHook g hStx then
      for sg in subGs do solveSubgoal ctx sg
      return (goalTy, ← instantiateMVars mv)
  modify fun st => { st with residuals := st.residuals.push g }
  return (goalTy, mv)

private meta partial def buildCompOps (ctx : OpsCtx) (S O ι T I P cRaw : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let key := (P, cRaw)
  if let some hit := (← get).compCache[key]? then
    return hit
  let c ← reduceToDslHead ctx.hookKeys cRaw
  let res ← do
    if let .const hName _ := c.getAppFn then
      if let some hArr := ctx.hooksByHead[hName]? then
        let goalTy ← mkAppM ``CompOps #[P, c]
        let mut hooked? : Option (Lean.Expr × Lean.Expr) := none
        for hStx in hArr do
          let mv ← mkFreshExprMVar goalTy
          if let some subGs ← tryApplyHook mv.mvarId! hStx then
            for sg in subGs do solveSubgoal ctx sg
            let pf ← instantiateMVars mv
            hooked? := some (goalTy, pf)
            break
        if let some r := hooked? then
          pure r
        else
          buildCompOpsCore ctx S O ι T I P c hName
      else
        buildCompOpsCore ctx S O ι T I P c hName
    else
      buildCompOpsFallback ctx S O ι T I P c
  modify fun st => { st with compCache := st.compCache.insert key res }
  return res

private meta partial def buildCompOpsCore (ctx : OpsCtx) (S O ι T I P c : Lean.Expr) (hName : Name) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let cArgs := c.getAppArgs
  if hName == `ReductionDsl.Comp.ret || hName == `ReductionDsl.Comp.sample ||
     hName == `ReductionDsl.Comp.query then
    return ← buildExprOps ctx S O P cArgs[cArgs.size - 1]!
  if hName == `ReductionDsl.Comp.bind then
    let (ty1, pf1) ← buildCompOps ctx S O ι T I P cArgs[cArgs.size - 2]!
    let (ty2, pf2) ← buildCompOps ctx S O ι T I P cArgs[cArgs.size - 1]!
    return (mkAndProp ty1 ty2, mkAndIntro ty1 ty2 pf1 pf2)
  if hName == `ReductionDsl.Comp.iter || hName == `ReductionDsl.Comp.findM ||
     hName == `ReductionDsl.Comp.anyM || hName == `ReductionDsl.Comp.mapM then
    let (ty1, pf1) ← buildExprOps ctx S O P cArgs[cArgs.size - 2]!
    let (ty2, pf2) ← buildCompOps ctx S O ι T I P cArgs[cArgs.size - 1]!
    return (mkAndProp ty1 ty2, mkAndIntro ty1 ty2 pf1 pf2)
  if hName == `ReductionDsl.Comp.ite || hName == `ReductionDsl.Comp.caseOpt ||
     hName == `ReductionDsl.Comp.caseSum then
    let (tyB, pfB) ← buildExprOps ctx S O P cArgs[cArgs.size - 3]!
    let (tyC, pfC) ← buildCompOps ctx S O ι T I P cArgs[cArgs.size - 2]!
    let (tyD, pfD) ← buildCompOps ctx S O ι T I P cArgs[cArgs.size - 1]!
    let tyCD := mkAndProp tyC tyD
    let pfCD := mkAndIntro tyC tyD pfC pfD
    return (mkAndProp tyB tyCD, mkAndIntro tyB tyCD pfB pfCD)
  if hName == `ReductionDsl.Comp.consumeFirstM then
    let (tyL, pfL) ← buildExprOps ctx S O P cArgs[cArgs.size - 3]!
    let (tyP, pfP) ← buildCompOps ctx S O ι T I P cArgs[cArgs.size - 2]!
    let (tyM, pfM) ← buildExprOps ctx S O P cArgs[cArgs.size - 1]!
    let tyPM := mkAndProp tyP tyM
    let pfPM := mkAndIntro tyP tyM pfP pfM
    return (mkAndProp tyL tyPM, mkAndIntro tyL tyPM pfL pfPM)
  if hName == `ReductionDsl.Comp.foldM then
    let (tyL, pfL) ← buildExprOps ctx S O P cArgs[cArgs.size - 3]!
    let (tyZ, pfZ) ← buildExprOps ctx S O P cArgs[cArgs.size - 2]!
    let (tyF, pfF) ← buildCompOps ctx S O ι T I P cArgs[cArgs.size - 1]!
    let tyZF := mkAndProp tyZ tyF
    let pfZF := mkAndIntro tyZ tyF pfZ pfF
    return (mkAndProp tyL tyZF, mkAndIntro tyL tyZF pfL pfZF)
  if hName == `ReductionDsl.Comp.renameM && cArgs.size ≥ 3 then
    let ξ := cArgs[cArgs.size - 3]!
    let inner := cArgs[cArgs.size - 1]!
    let (_, pfInner) ← buildCompOps ctx S O ι T I P inner
    let goalTy ← mkAppM ``CompOps #[P, c]
    let pf ← mkAppM ``compOps_renameM_auto #[P, ξ, inner, pfInner]
    return (goalTy, pf)
  if (hName == `ite || hName == `dite) && cArgs.size ≥ 5 then
    let goalTy ← mkAppM ``CompOps #[P, c]
    let mv ← mkFreshExprMVar goalTy
    let cond := cArgs[1]!
    let (b1, b2) ← mv.mvarId!.byCases cond
    for (b, _isPos) in [(b1, true), (b2, false)] do
      let gs ← b.mvarId.withContext do
        let nm ← b.fvarId.getUserName
        let id := mkIdent nm
        Tactic.run b.mvarId (evalTactic (← `(tactic| simp only [$id:term, ↓reduceIte, ↓reduceDIte])))
      for sg in gs do
        let saved ← get
        let ((), stSub) ← (solveSubgoal ctx sg).run { residuals := #[] }
        set { saved with residuals := saved.residuals ++ stSub.residuals }
    return (goalTy, ← instantiateMVars mv)
  buildCompOpsFallback ctx S O ι T I P c

private meta partial def buildCompOpsFallback (ctx : OpsCtx) (_S _O _ι _T _I P c : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let goalTy ← mkAppM ``CompOps #[P, c]
  let mv ← mkFreshExprMVar goalTy
  let g := mv.mvarId!
  if ← g.assumptionCore then
    return (goalTy, ← instantiateMVars mv)
  for hStx in ctx.fallbackHooks do
    if let some subGs ← tryApplyHook g hStx then
      for sg in subGs do solveSubgoal ctx sg
      return (goalTy, ← instantiateMVars mv)
  modify fun st => { st with residuals := st.residuals.push g }
  return (goalTy, mv)

private meta partial def solveSubgoal (ctx : OpsCtx) (g : MVarId) :
    StateRefT OpsState TacticM Unit := g.withContext do
  let ty ← whnfCore (← instantiateMVars (← g.getType))
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if fn.isConstOf ``RedOps && args.size ≥ 11 then
    let gs ← g.apply (mkConst ``And.intro)
    for sub in gs do solveSubgoal ctx sub
    return
  if fn.isConstOf ``And && args.size == 2 then
    let gs ← g.apply (mkConst ``And.intro)
    for sub in gs do solveSubgoal ctx sub
    return
  if fn.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return
  if fn.isConstOf ``ExprOps && args.size ≥ 6 then
    let (_, pf) ← buildExprOps ctx args[0]! args[1]! args[2]! args[5]!
    g.assign pf
    return
  if fn.isConstOf ``CompOps && args.size ≥ 9 then
    let (_, pf) ← buildCompOps ctx args[0]! args[1]! args[2]! args[3]! args[4]! args[5]! args[8]!
    g.assign pf
    return
  if ← tryCloseOpLeaf g then return
  for hStx in ctx.fallbackHooks do
    if let some subGs ← tryApplyHook g hStx then
      for sg in subGs do solveSubgoal ctx sg
      return
  modify fun st => { st with residuals := st.residuals.push g }

end

private meta def solveOpsGoal (ctx : OpsCtx) (g : MVarId) : TacticM (List MVarId) := do
  let ((), st) ← (solveSubgoal ctx g).run {}
  return st.residuals.toList

syntax "auto_ops" : tactic
syntax "auto_ops" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| auto_ops) => do
    let g ← getMainGoal
    let ctx ← buildOpsCtx #[]
    let rem ← solveOpsGoal ctx g
    replaceMainGoal rem
  | `(tactic| auto_ops [$hs,*]) => do
    let g ← getMainGoal
    let rem ← g.withContext do
      let ctx ← buildOpsCtx hs.getElems
      solveOpsGoal ctx g
    replaceMainGoal rem

end AutoOpsTactic

/-! ## §3. `auto_op_count` Meta-Tactic (`exprOpCount` / `compOpSampCount`) -/

section AutoOpCountTactic

open Lean Meta Elab Tactic

/-- Tries to evaluate a `Nat` expression to a concrete literal `ℕ` (e.g. `0`, `1`, `25000`, `2 + 1`). -/
private meta partial def evalNatLit? (e : Lean.Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then
    return some n
  if e.isConstOf ``Nat.zero then
    return some 0
  if e.isAppOfArity ``Nat.succ 1 then
    if let some n ← evalNatLit? e.appArg! then
      return some (n + 1)
  return none

/-- Tries to evaluate a `Bool` expression to `true` or `false` via definitional equality. -/
private meta def evalBoolDefEq? (e : Lean.Expr) : MetaM (Option Bool) := do
  if ← withTransparency .default <| isDefEq e (mkConst ``Bool.false) then
    return some false
  else if ← withTransparency .default <| isDefEq e (mkConst ``Bool.true) then
    return some true
  else
    return none

private meta structure CountState where
  exprCache : Std.HashMap (Lean.Expr × Lean.Expr) (Nat × Lean.Expr) := {}
  compCache : Std.HashMap (Lean.Expr × Lean.Expr × Lean.Expr) (Nat × Lean.Expr) := {}
  steps : Nat := 0
  firstFail : Option String := none

/-- Tries to prove `e = false` via defeq, local context, or fallback hooks. -/
private meta def tryProveBoolFalse (fallbackHooks : Array HookSpec) (e : Lean.Expr) :
    TacticM (Option Lean.Expr) := do
  match ← evalBoolDefEq? e with
  | some false =>
    return some (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
  | some true => return none
  | none =>
    let ty ← mkEq e (mkConst ``Bool.false)
    let mv ← mkFreshExprMVar ty
    if ← mv.mvarId!.assumptionCore then
      return some (← instantiateMVars mv)
    for hk in fallbackHooks do
      let mv' ← mkFreshExprMVar ty
      if let some subGs ← tryApplyHook mv'.mvarId! hk then
        if subGs.isEmpty then
          return some (← instantiateMVars mv')
    return none

private meta partial def argsHeadsCompatible (pat actual : Lean.Expr) : MetaM Bool := do
  let pat ← whnfCore pat
  if pat.getAppFn.isMVar then return true
  let actual ← whnfCore actual
  match pat.getAppFn, actual.getAppFn with
  | .const pn _, .const an _ =>
    if pn != an then return false
    let pArgs := pat.getAppArgs
    let aArgs := actual.getAppArgs
    if pArgs.size != aArgs.size then return false
    for i in [:pArgs.size] do
      let pa := pArgs[i]!
      let pty ← inferType pa
      let ptyFn := (← whnfR pty).getAppFn
      if ptyFn.isConstOf `ReductionDsl.Expr || ptyFn.isConstOf `ReductionDsl.Comp then
        if !(← argsHeadsCompatible pa aArgs[i]!) then return false
    return true
  | _, _ => return true

private meta def hookLhsMatches (patLhs actualLhs patDsl actualDsl : Lean.Expr) : MetaM Bool := do
  if !(← argsHeadsCompatible patDsl actualDsl) then return false
  isDefEq patLhs actualLhs

private meta def mkBoolTrueRefl : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private meta def wrapExprCount (tbl eRaw e : Lean.Expr) (k : Nat) (pf : Lean.Expr) :
    MetaM Lean.Expr := do
  let lhs ← mkAppM ``exprOpCount #[tbl, e]
  let heq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) lhs
  let pf1 ← mkAppOptM ``count_norm_lhs #[some lhs, none, some (mkNatLit k), some pf, some heq]
  if eRaw == e then return pf1
  let eTy ← inferType eRaw
  let u ← getLevel eTy
  let heqE := mkApp2 (mkConst ``Eq.refl [u]) eTy eRaw
  mkAppOptM ``count_expr_congr #[none, none, none, none, some tbl, none, none,
    some eRaw, some e, some (mkNatLit k), some pf1, some heqE]

private meta def wrapCompCount (tbl stbl cRaw c : Lean.Expr) (k : Nat) (pf : Lean.Expr) :
    MetaM Lean.Expr := do
  let lhs ← mkAppM ``compOpSampCount #[tbl, stbl, c]
  let heq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) lhs
  let pf1 ← mkAppOptM ``count_norm_lhs #[some lhs, none, some (mkNatLit k), some pf, some heq]
  if cRaw == c then return pf1
  let cTy ← inferType cRaw
  let u ← getLevel cTy
  let heqC := mkApp2 (mkConst ``Eq.refl [u]) cTy cRaw
  mkAppOptM ``count_comp_congr #[none, none, none, none, none, none, none,
    some tbl, some stbl, none, none, some cRaw, some c, some (mkNatLit k), some pf1, some heqC]

private meta def recordFail (msg : String) : StateRefT CountState TacticM Unit := do
  if (← get).firstFail.isNone then
    modify fun st => { st with firstFail := some msg }

mutual

/-- Evaluates a count RHS expression built from `Nat` literals, `+`, `*`, `max`,
`exprOpCount`, and `compOpSampCount`, returning `(bound, proof : rhs ≤ bound)`. -/
private meta partial def evalCountRhs (ctx : OpsCtx) (rhsRaw : Lean.Expr) :
    StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  let rhs ← instantiateMVars rhsRaw
  if let some k := rhs.rawNatLit? then
    return some (k, mkApp (mkConst ``Nat.le_refl) (mkNatLit k))
  let fn := rhs.getAppFn
  let args := rhs.getAppArgs
  if fn.isConstOf ``HAdd.hAdd && args.size ≥ 6 then
    let some (ka, pfa) ← evalCountRhs ctx args[4]! | return none
    let some (kb, pfb) ← evalCountRhs ctx args[5]! | return none
    let k := ka + kb
    let pf ← mkAppOptM ``count_add_k #[none, none, none, none, some (mkNatLit k),
      some pfa, some pfb, some mkBoolTrueRefl]
    return some (k, pf)
  if fn.isConstOf ``Nat.add && args.size == 2 then
    let some (ka, pfa) ← evalCountRhs ctx args[0]! | return none
    let some (kb, pfb) ← evalCountRhs ctx args[1]! | return none
    let k := ka + kb
    let pf ← mkAppOptM ``count_add_k #[none, none, none, none, some (mkNatLit k),
      some pfa, some pfb, some mkBoolTrueRefl]
    return some (k, pf)
  if fn.isConstOf ``HMul.hMul && args.size ≥ 6 then
    let some (ka, pfa) ← evalCountRhs ctx args[4]! | return none
    let some (kb, pfb) ← evalCountRhs ctx args[5]! | return none
    let k := ka * kb
    let pf ← mkAppOptM ``count_mul_k #[none, none, none, none, some (mkNatLit k),
      some pfa, some pfb, some mkBoolTrueRefl]
    return some (k, pf)
  if fn.isConstOf ``Nat.mul && args.size == 2 then
    let some (ka, pfa) ← evalCountRhs ctx args[0]! | return none
    let some (kb, pfb) ← evalCountRhs ctx args[1]! | return none
    let k := ka * kb
    let pf ← mkAppOptM ``count_mul_k #[none, none, none, none, some (mkNatLit k),
      some pfa, some pfb, some mkBoolTrueRefl]
    return some (k, pf)
  if fn.isConstOf ``Max.max && args.size ≥ 4 then
    let some (ka, pfa) ← evalCountRhs ctx args[2]! | return none
    let some (kb, pfb) ← evalCountRhs ctx args[3]! | return none
    let k := max ka kb
    let pf ← mkAppOptM ``count_max_k #[none, none, none, none, some (mkNatLit k),
      some pfa, some pfb, some mkBoolTrueRefl, some mkBoolTrueRefl]
    return some (k, pf)
  if fn.isConstOf ``exprOpCount && args.size ≥ 8 then
    return ← synthExprCount ctx args[0]! args[1]! args[2]! args[3]! args[4]! args[7]!
  if fn.isConstOf ``compOpSampCount && args.size ≥ 12 then
    return ← synthCompCount ctx args[0]! args[1]! args[2]! args[3]!
      args[4]! args[5]! args[6]! args[7]! args[8]! args[11]!
  let rhsW ← whnfR rhs
  if rhsW != rhs then
    return ← evalCountRhs ctx rhsW
  if let some k ← evalNatLit? rhs then
    let pf ← mkAppOptM ``count_norm_rhs #[some rhs, some rhs, some (mkNatLit k),
      some (mkApp (mkConst ``Nat.le_refl) rhs), some mkBoolTrueRefl]
    return some (k, pf)
  return none

/-- Synthesizes `(bound, proof : exprOpCount tbl eRaw ≤ bound)` bottom-up (DAG-memoized). -/
private meta partial def synthExprCount (ctx : OpsCtx)
    (S O ι' T' tbl eRaw : Lean.Expr) : StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if (← get).firstFail.isSome then return none
  let key := (tbl, eRaw)
  if let some hit := (← get).exprCache[key]? then
    return some hit
  if (← get).steps > 4000 then
    recordFail "STEP_LIMIT_EXPR"
    return none
  modify fun st => { st with steps := st.steps + 1 }
  let e ← reduceToDslHead ctx.hookKeys eRaw
  let res? ← synthExprCountUncached ctx S O ι' T' tbl e
  if let some (k, pf) := res? then
    let pf' ← wrapExprCount tbl eRaw e k pf
    let hit := (k, pf')
    modify fun st => { st with exprCache := st.exprCache.insert key hit }
    return some hit
  return none

private meta partial def synthExprCountUncached (ctx : OpsCtx)
    (S O ι' T' tbl e : Lean.Expr) : StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  -- Try head-indexed hook returning `exprOpCount tbl e ≤ rhs` or `exprOpCount tbl e = rhs`
  if let .const hName _ := e.getAppFn then
    if let some hArr := ctx.hooksByHead[hName]? then
      for hk in hArr do
        let stSaved ← (saveState : TacticM _)
        let res? ←
          try
            let hVal ← withoutRecover <| Term.withoutErrToSorry <| mkHookExpr hk
            let hTy ← inferType hVal
            let (mvs, bis, body) ← forallMetaTelescopeReducing hTy
            let bodyW ← whnfR body
            if bodyW.isAppOfArity ``LE.le 4 then
              let bArgs := bodyW.getAppArgs
              let lhs ← mkAppM ``exprOpCount #[tbl, e]
              let pDsl := if bArgs[2]!.getAppArgs.size ≥ 8 then bArgs[2]!.getAppArgs[7]! else bArgs[2]!
              if ← hookLhsMatches bArgs[2]! lhs pDsl e then
                let mut ok := true
                for i in [:mvs.size] do
                  let mv := mvs[i]!
                  if !(← mv.mvarId!.isAssigned) then
                    if bis[i]! == .instImplicit then
                      let mty ← instantiateMVars (← mv.mvarId!.getType)
                      if let .some inst ← trySynthInstance mty then
                        mv.mvarId!.assign inst
                      else ok := false
                    else if !(← mv.mvarId!.assumptionCore) then
                      let mty ← instantiateMVars (← mv.mvarId!.getType)
                      if mty.isAppOfArity ``Eq 3 then
                        let ea := mty.getAppArgs
                        if ← withTransparency .default <| isDefEq ea[1]! ea[2]! then
                          let u ← getLevel ea[0]!
                          mv.mvarId!.assign (mkApp2 (mkConst ``Eq.refl [u]) ea[0]! ea[1]!)
                        else ok := false
                      else ok := false
                if ok then
                  let rhs ← instantiateMVars bArgs[3]!
                  let pfHook ← instantiateMVars (mkAppN hVal mvs)
                  if let some k := rhs.rawNatLit? then
                    pure (some (k, pfHook))
                  else if let some (k, pfRhs) ← evalCountRhs ctx rhs then
                    let pf ← mkAppM ``Nat.le_trans #[pfHook, pfRhs]
                    pure (some (k, pf))
                  else pure none
                else pure none
              else pure none
            else if bodyW.isAppOfArity ``Eq 3 then
              let bArgs := bodyW.getAppArgs
              let lhs ← mkAppM ``exprOpCount #[tbl, e]
              let pDsl := if bArgs[1]!.getAppArgs.size ≥ 8 then bArgs[1]!.getAppArgs[7]! else bArgs[1]!
              if ← hookLhsMatches bArgs[1]! lhs pDsl e then
                let mut ok := true
                for i in [:mvs.size] do
                  let mv := mvs[i]!
                  if !(← mv.mvarId!.isAssigned) then
                    if bis[i]! == .instImplicit then
                      let mty ← instantiateMVars (← mv.mvarId!.getType)
                      if let .some inst ← trySynthInstance mty then
                        mv.mvarId!.assign inst
                      else ok := false
                    else if !(← mv.mvarId!.assumptionCore) then
                      let mty ← instantiateMVars (← mv.mvarId!.getType)
                      if mty.isAppOfArity ``Eq 3 then
                        let ea := mty.getAppArgs
                        if ← withTransparency .default <| isDefEq ea[1]! ea[2]! then
                          let u ← getLevel ea[0]!
                          mv.mvarId!.assign (mkApp2 (mkConst ``Eq.refl [u]) ea[0]! ea[1]!)
                        else ok := false
                      else ok := false
                if ok then
                  let rhs ← instantiateMVars bArgs[2]!
                  let pfEq ← instantiateMVars (mkAppN hVal mvs)
                  let pfHook ← mkAppM ``Nat.le_of_eq #[pfEq]
                  if let some k := rhs.rawNatLit? then
                    pure (some (k, pfHook))
                  else if let some (k, pfRhs) ← evalCountRhs ctx rhs then
                    let pf ← mkAppM ``Nat.le_trans #[pfHook, pfRhs]
                    pure (some (k, pf))
                  else pure none
                else pure none
              else pure none
            else pure none
          catch _ => pure none
        (restoreState stSaved : TacticM Unit)
        if let some res := res? then return some res
    let eArgs := e.getAppArgs
    if hName == `ReductionDsl.Expr.renameM && eArgs.size ≥ 3 then
      let inner := eArgs[eArgs.size - 1]!
      let ξ := eArgs[eArgs.size - 3]!
      if let some (k, pf) ← synthExprCount ctx S O ι' T' tbl inner then
        let pf' ← mkAppM ``count_renameM_expr_le #[tbl, ξ, inner, pf]
        return some (k, pf')
    if exprLeafCtors.contains hName then
      return some (0, mkApp (mkConst ``Nat.le_refl) (mkNatLit 0))
    if hName == `ReductionDsl.Expr.op && eArgs.size ≥ 2 then
      let o := eArgs[eArgs.size - 2]!
      let a := eArgs[eArgs.size - 1]!
      let some (ka, pfa) ← synthExprCount ctx S O ι' T' tbl a | return none
      let isSomeE ← mkAppM ``Option.isSome #[mkApp tbl o]
      if let some hb ← tryProveBoolFalse ctx.fallbackHooks isSomeE then
        let pf ← mkAppM ``count_op0_le #[hb, pfa]
        return some (ka, pf)
      else
        let k := 1 + ka
        let pf ← mkAppOptM ``count_op1_k #[some isSomeE, none, none, some (mkNatLit k),
          some pfa, some mkBoolTrueRefl]
        return some (k, pf)
    if exprUnaryCtors.contains hName then
      let a := eArgs[eArgs.size - 1]!
      return ← synthExprCount ctx S O ι' T' tbl a
    if hName == `ReductionDsl.Expr.add || hName == `ReductionDsl.Expr.sub ||
       hName == `ReductionDsl.Expr.lt || hName == `ReductionDsl.Expr.eqN ||
       hName == `ReductionDsl.Expr.and || hName == `ReductionDsl.Expr.pair ||
       hName == `ReductionDsl.Expr.cons || hName == `ReductionDsl.Expr.take ||
       hName == `ReductionDsl.Expr.appendL || hName == `ReductionDsl.Expr.tget ||
       hName == `ReductionDsl.Expr.letE then
      let a := eArgs[eArgs.size - 2]!
      let b := eArgs[eArgs.size - 1]!
      let some (ka, pfa) ← synthExprCount ctx S O ι' T' tbl a | return none
      let some (kb, pfb) ← synthExprCount ctx S O ι' T' tbl b | return none
      let k := ka + kb
      let pf ← mkAppOptM ``count_add_k #[none, none, none, none, some (mkNatLit k),
        some pfa, some pfb, some mkBoolTrueRefl]
      return some (k, pf)
    if hName == `ReductionDsl.Expr.ite || hName == `ReductionDsl.Expr.caseOpt ||
       hName == `ReductionDsl.Expr.caseSum then
      let c := eArgs[eArgs.size - 3]!
      let a := eArgs[eArgs.size - 2]!
      let b := eArgs[eArgs.size - 1]!
      let some (kc, pfc) ← synthExprCount ctx S O ι' T' tbl c | return none
      let some (ka, pfa) ← synthExprCount ctx S O ι' T' tbl a | return none
      let some (kb, pfb) ← synthExprCount ctx S O ι' T' tbl b | return none
      let k := kc + max ka kb
      let pf ← mkAppOptM ``count_branch_k #[none, none, none, none, none, none, some (mkNatLit k),
        some pfc, some pfa, some pfb, some mkBoolTrueRefl, some mkBoolTrueRefl]
      return some (k, pf)
    if hName == `ReductionDsl.Expr.tset then
      let c := eArgs[eArgs.size - 3]!
      let a := eArgs[eArgs.size - 2]!
      let b := eArgs[eArgs.size - 1]!
      let some (kc, pfc) ← synthExprCount ctx S O ι' T' tbl c | return none
      let some (ka, pfa) ← synthExprCount ctx S O ι' T' tbl a | return none
      let some (kb, pfb) ← synthExprCount ctx S O ι' T' tbl b | return none
      let k := kc + ka + kb
      let pf ← mkAppOptM ``count_add3_k #[none, none, none, none, none, none, some (mkNatLit k),
        some pfc, some pfa, some pfb, some mkBoolTrueRefl]
      return some (k, pf)
    if hName == `ReductionDsl.Expr.findB || hName == `ReductionDsl.Expr.anyB ||
       hName == `ReductionDsl.Expr.mapB then
      let K := eArgs[eArgs.size - 3]!
      let l := eArgs[eArgs.size - 2]!
      let p := eArgs[eArgs.size - 1]!
      let some (kl, pfl) ← synthExprCount ctx S O ι' T' tbl l | return none
      let some (kp, pfp) ← synthExprCount ctx S O ι' T' tbl p | return none
      if kp == 0 then
        let pf ← mkAppOptM ``count_loop0_le #[none, none, some K, none, some pfl, some pfp]
        return some (kl, pf)
      else if let some kVal ← evalNatLit? K then
        let k := kl + kVal * kp
        let pf ← mkAppOptM ``count_loopK_k #[none, none, some K, none, none, some (mkNatLit k),
          some pfl, some pfp, some mkBoolTrueRefl]
        return some (k, pf)
      else
        recordFail s!"exprLoop({hName}, kp={kp}, K={← ppExpr K})"
        return none
    if hName == `ReductionDsl.Expr.foldrB then
      let K := eArgs[eArgs.size - 4]!
      let l := eArgs[eArgs.size - 3]!
      let z := eArgs[eArgs.size - 2]!
      let f := eArgs[eArgs.size - 1]!
      let some (kl, pfl) ← synthExprCount ctx S O ι' T' tbl l | return none
      let some (kz, pfz) ← synthExprCount ctx S O ι' T' tbl z | return none
      let some (kf, pff) ← synthExprCount ctx S O ι' T' tbl f | return none
      if kf == 0 then
        let k := kl + kz
        let pf ← mkAppOptM ``count_fold0_k #[none, none, none, some K, none, none, some (mkNatLit k),
          some pfl, some pfz, some pff, some mkBoolTrueRefl]
        return some (k, pf)
      else if let some kVal ← evalNatLit? K then
        let k := kl + kz + kVal * kf
        let pf ← mkAppOptM ``count_foldK_k #[none, none, none, some K, none, none, none,
          some (mkNatLit k), some pfl, some pfz, some pff, some mkBoolTrueRefl]
        return some (k, pf)
      else
        recordFail s!"exprFoldrB(kf={kf}, K={← ppExpr K})"
        return none
    -- If stopped at a hookKey whose hook did not match this call, unfold one step and recurse
    if ctx.hookKeys.contains hName then
      if (← get).firstFail.isSome then return none
      if let some e' ← unfoldDefinition? e then
        if e' != e then
          if let some (k, pf) ← synthExprCount ctx S O ι' T' tbl e' then
            let eTy ← inferType e
            let u ← getLevel eTy
            let heqE := mkApp2 (mkConst ``Eq.refl [u]) eTy e
            let pf' ← mkAppOptM ``count_expr_congr #[none, none, none, none, some tbl, none, none,
              some e, some e', some (mkNatLit k), some pf, some heqE]
            return some (k, pf')
          return none
  let argHint ← if e.getAppArgs.isEmpty then pure "" else
    pure s!" arg={← ppExpr e.getAppArgs.back!.getAppFn}"
  recordFail s!"exprUnknown({← ppExpr e.getAppFn}{argHint})"
  return none

/-- Synthesizes `(bound, proof : compOpSampCount tbl stbl cRaw ≤ bound)` bottom-up (DAG-memoized). -/
private meta partial def synthCompCount (ctx : OpsCtx)
    (S O ι ι' T T' I tbl stbl cRaw : Lean.Expr) :
    StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if (← get).firstFail.isSome then return none
  let key := (tbl, stbl, cRaw)
  if let some hit := (← get).compCache[key]? then
    return some hit
  if (← get).steps > 4000 then
    recordFail "STEP_LIMIT_COMP"
    return none
  modify fun st => { st with steps := st.steps + 1 }
  let c ← reduceToDslHead ctx.hookKeys cRaw
  let res? ← synthCompCountUncached ctx S O ι ι' T T' I tbl stbl c
  if let some (k, pf) := res? then
    let pf' ← wrapCompCount tbl stbl cRaw c k pf
    let hit := (k, pf')
    modify fun st => { st with compCache := st.compCache.insert key hit }
    return some hit
  return none

private meta partial def synthCompCountUncached (ctx : OpsCtx)
    (S O ι ι' T T' I tbl stbl c : Lean.Expr) :
    StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if let .const hName _ := c.getAppFn then
    if let some hArr := ctx.hooksByHead[hName]? then
      for hk in hArr do
        let stSaved ← (saveState : TacticM _)
        let res? ←
          try
            let hVal ← withoutRecover <| Term.withoutErrToSorry <| mkHookExpr hk
            let hTy ← inferType hVal
            let (mvs, bis, body) ← forallMetaTelescopeReducing hTy
            let bodyW ← whnfR body
            if bodyW.isAppOfArity ``LE.le 4 then
              let bArgs := bodyW.getAppArgs
              let lhs ← mkAppM ``compOpSampCount #[tbl, stbl, c]
              let pDsl := if bArgs[2]!.getAppArgs.size ≥ 12 then bArgs[2]!.getAppArgs[11]! else bArgs[2]!
              if ← hookLhsMatches bArgs[2]! lhs pDsl c then
                let mut ok := true
                for i in [:mvs.size] do
                  let mv := mvs[i]!
                  if !(← mv.mvarId!.isAssigned) then
                    if bis[i]! == .instImplicit then
                      let mty ← instantiateMVars (← mv.mvarId!.getType)
                      if let .some inst ← trySynthInstance mty then
                        mv.mvarId!.assign inst
                      else ok := false
                    else if !(← mv.mvarId!.assumptionCore) then
                      let mty ← instantiateMVars (← mv.mvarId!.getType)
                      if mty.isAppOfArity ``Eq 3 then
                        let ea := mty.getAppArgs
                        if ← withTransparency .default <| isDefEq ea[1]! ea[2]! then
                          let u ← getLevel ea[0]!
                          mv.mvarId!.assign (mkApp2 (mkConst ``Eq.refl [u]) ea[0]! ea[1]!)
                        else ok := false
                      else ok := false
                if ok then
                  let rhs ← instantiateMVars bArgs[3]!
                  let pfHook ← instantiateMVars (mkAppN hVal mvs)
                  if let some k := rhs.rawNatLit? then
                    pure (some (k, pfHook))
                  else if let some (k, pfRhs) ← evalCountRhs ctx rhs then
                    let pf ← mkAppM ``Nat.le_trans #[pfHook, pfRhs]
                    pure (some (k, pf))
                  else pure none
                else pure none
              else pure none
            else if bodyW.isAppOfArity ``Eq 3 then
              let bArgs := bodyW.getAppArgs
              let lhs ← mkAppM ``compOpSampCount #[tbl, stbl, c]
              let pDsl := if bArgs[1]!.getAppArgs.size ≥ 12 then bArgs[1]!.getAppArgs[11]! else bArgs[1]!
              if ← hookLhsMatches bArgs[1]! lhs pDsl c then
                let mut ok := true
                for i in [:mvs.size] do
                  let mv := mvs[i]!
                  if !(← mv.mvarId!.isAssigned) then
                    if bis[i]! == .instImplicit then
                      let mty ← instantiateMVars (← mv.mvarId!.getType)
                      if let .some inst ← trySynthInstance mty then
                        mv.mvarId!.assign inst
                      else ok := false
                    else if !(← mv.mvarId!.assumptionCore) then
                      let mty ← instantiateMVars (← mv.mvarId!.getType)
                      if mty.isAppOfArity ``Eq 3 then
                        let ea := mty.getAppArgs
                        if ← withTransparency .default <| isDefEq ea[1]! ea[2]! then
                          let u ← getLevel ea[0]!
                          mv.mvarId!.assign (mkApp2 (mkConst ``Eq.refl [u]) ea[0]! ea[1]!)
                        else ok := false
                      else ok := false
                if ok then
                  let rhs ← instantiateMVars bArgs[2]!
                  let pfEq ← instantiateMVars (mkAppN hVal mvs)
                  let pfHook ← mkAppM ``Nat.le_of_eq #[pfEq]
                  if let some k := rhs.rawNatLit? then
                    pure (some (k, pfHook))
                  else if let some (k, pfRhs) ← evalCountRhs ctx rhs then
                    let pf ← mkAppM ``Nat.le_trans #[pfHook, pfRhs]
                    pure (some (k, pf))
                  else pure none
                else pure none
              else pure none
            else pure none
          catch _ => pure none
        (restoreState stSaved : TacticM Unit)
        if let some res := res? then return some res
    let cArgs := c.getAppArgs
    if hName == `ReductionDsl.Comp.renameM && cArgs.size ≥ 3 then
      let inner := cArgs[cArgs.size - 1]!
      let ξ := cArgs[cArgs.size - 3]!
      if let some (k, pf) ← synthCompCount ctx S O ι ι' T T' I tbl stbl inner then
        let pf' ← mkAppM ``count_renameM_comp_le #[tbl, stbl, ξ, inner, pf]
        return some (k, pf')
    if hName == `ReductionDsl.Comp.ret || hName == `ReductionDsl.Comp.query then
      let e := cArgs[cArgs.size - 1]!
      return ← synthExprCount ctx S O ι' T' tbl e
    if hName == `ReductionDsl.Comp.sample then
      let s := cArgs[cArgs.size - 2]!
      let e := cArgs[cArgs.size - 1]!
      let some (ke, pfe) ← synthExprCount ctx S O ι' T' tbl e | return none
      let isSomeS ← mkAppM ``Option.isSome #[mkApp stbl s]
      if let some hb ← tryProveBoolFalse ctx.fallbackHooks isSomeS then
        let pf ← mkAppM ``count_samp0_le #[hb, pfe]
        return some (ke, pf)
      else
        let k := ke + 1
        let pf ← mkAppOptM ``count_samp1_k #[some isSomeS, none, none, some (mkNatLit k),
          some pfe, some mkBoolTrueRefl]
        return some (k, pf)
    if hName == `ReductionDsl.Comp.bind then
      let c1 := cArgs[cArgs.size - 2]!
      let c2 := cArgs[cArgs.size - 1]!
      let some (k1, pf1) ← synthCompCount ctx S O ι ι' T T' I tbl stbl c1 | return none
      let some (k2, pf2) ← synthCompCount ctx S O ι ι' T T' I tbl stbl c2 | return none
      let k := k1 + k2
      let pf ← mkAppOptM ``count_add_k #[none, none, none, none, some (mkNatLit k),
        some pf1, some pf2, some mkBoolTrueRefl]
      return some (k, pf)
    if hName == `ReductionDsl.Comp.ite || hName == `ReductionDsl.Comp.caseOpt ||
       hName == `ReductionDsl.Comp.caseSum then
      let b := cArgs[cArgs.size - 3]!
      let c1 := cArgs[cArgs.size - 2]!
      let c2 := cArgs[cArgs.size - 1]!
      let some (kb, pfb) ← synthExprCount ctx S O ι' T' tbl b | return none
      let some (k1, pf1) ← synthCompCount ctx S O ι ι' T T' I tbl stbl c1 | return none
      let some (k2, pf2) ← synthCompCount ctx S O ι ι' T T' I tbl stbl c2 | return none
      let k := kb + max k1 k2
      let pf ← mkAppOptM ``count_branch_k #[none, none, none, none, none, none, some (mkNatLit k),
        some pfb, some pf1, some pf2, some mkBoolTrueRefl, some mkBoolTrueRefl]
      return some (k, pf)
    if hName == `ReductionDsl.Comp.iter || hName == `ReductionDsl.Comp.findM ||
       hName == `ReductionDsl.Comp.anyM || hName == `ReductionDsl.Comp.mapM then
      let K := cArgs[cArgs.size - 3]!
      let e := cArgs[cArgs.size - 2]!
      let body := cArgs[cArgs.size - 1]!
      let some (ke, pfe) ← synthExprCount ctx S O ι' T' tbl e | return none
      let some (kb, pfb) ← synthCompCount ctx S O ι ι' T T' I tbl stbl body | return none
      if kb == 0 then
        let pf ← mkAppOptM ``count_loop0_le #[none, none, some K, none, some pfe, some pfb]
        return some (ke, pf)
      else if let some kVal ← evalNatLit? K then
        let k := ke + kVal * kb
        let pf ← mkAppOptM ``count_loopK_k #[none, none, some K, none, none, some (mkNatLit k),
          some pfe, some pfb, some mkBoolTrueRefl]
        return some (k, pf)
      else
        return none
    if hName == `ReductionDsl.Comp.consumeFirstM then
      let K := cArgs[cArgs.size - 4]!
      let l := cArgs[cArgs.size - 3]!
      let p := cArgs[cArgs.size - 2]!
      let mk := cArgs[cArgs.size - 1]!
      let some (kl, pfl) ← synthExprCount ctx S O ι' T' tbl l | return none
      let some (kp, pfp) ← synthCompCount ctx S O ι ι' T T' I tbl stbl p | return none
      let some (km, pfm) ← synthExprCount ctx S O ι' T' tbl mk | return none
      let kBody := kp + km
      let pfBody ← mkAppOptM ``count_add_k #[none, none, none, none, some (mkNatLit kBody),
        some pfp, some pfm, some mkBoolTrueRefl]
      if kBody == 0 then
        let pf ← mkAppOptM ``count_loop0_le #[none, none, some K, none, some pfl, some pfBody]
        return some (kl, pf)
      else if let some kVal ← evalNatLit? K then
        let k := kl + kVal * kBody
        let pf ← mkAppOptM ``count_loopK_k #[none, none, some K, none, none, some (mkNatLit k),
          some pfl, some pfBody, some mkBoolTrueRefl]
        return some (k, pf)
      else
        return none
    if hName == `ReductionDsl.Comp.foldM then
      let K := cArgs[cArgs.size - 4]!
      let l := cArgs[cArgs.size - 3]!
      let z := cArgs[cArgs.size - 2]!
      let f := cArgs[cArgs.size - 1]!
      let some (kl, pfl) ← synthExprCount ctx S O ι' T' tbl l | return none
      let some (kz, pfz) ← synthExprCount ctx S O ι' T' tbl z | return none
      let some (kf, pff) ← synthCompCount ctx S O ι ι' T T' I tbl stbl f | return none
      if kf == 0 then
        let k := kl + kz
        let pf ← mkAppOptM ``count_fold0_k #[none, none, none, some K, none, none, some (mkNatLit k),
          some pfl, some pfz, some pff, some mkBoolTrueRefl]
        return some (k, pf)
      else if let some kVal ← evalNatLit? K then
        let k := kl + kz + kVal * kf
        let pf ← mkAppOptM ``count_foldK_k #[none, none, none, some K, none, none, none,
          some (mkNatLit k), some pfl, some pfz, some pff, some mkBoolTrueRefl]
        return some (k, pf)
      else
        return none
    if ctx.hookKeys.contains hName then
      if (← get).firstFail.isSome then return none
      if let some c' ← unfoldDefinition? c then
        if c' != c then
          if let some (k, pf) ← synthCompCount ctx S O ι ι' T T' I tbl stbl c' then
            let cTy ← inferType c
            let u ← getLevel cTy
            let heqC := mkApp2 (mkConst ``Eq.refl [u]) cTy c
            let pf' ← mkAppOptM ``count_comp_congr #[none, none, none, none, none, none, none,
              some tbl, some stbl, none, none, some c, some c', some (mkNatLit k), some pf, some heqC]
            return some (k, pf')
          return none
  let argHint ← if c.getAppArgs.isEmpty then pure "" else
    pure s!" arg={← ppExpr c.getAppArgs.back!.getAppFn}"
  recordFail s!"compUnknown({← ppExpr c.getAppFn}{argHint})"
  return none

end

private meta def runAutoOpCount (stxs : Array Term) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ctx ← buildOpsCtx stxs
    let ty ← instantiateMVars (← g.getType)
    let tyW ← whnfR ty
    let (isEqZero, lhs, rhs) ←
      if tyW.isAppOfArity ``LE.le 4 then
        let a := tyW.getAppArgs
        pure (false, a[2]!, a[3]!)
      else if tyW.isAppOfArity ``Eq 3 then
        let a := tyW.getAppArgs
        pure (true, a[1]!, a[2]!)
      else
        throwError "auto_op_count: expected `exprOpCount ... ≤ B` or `compOpSampCount ... ≤ B`"
    let lfn := lhs.getAppFn
    let largs := lhs.getAppArgs
    let (res?, st) ← (do
      if lfn.isConstOf ``exprOpCount && largs.size ≥ 8 then
        synthExprCount ctx largs[0]! largs[1]! largs[2]! largs[3]! largs[4]! largs[7]!
      else if lfn.isConstOf ``compOpSampCount && largs.size ≥ 12 then
        synthCompCount ctx largs[0]! largs[1]! largs[2]! largs[3]!
          largs[4]! largs[5]! largs[6]! largs[7]! largs[8]! largs[11]!
      else
        throwError "auto_op_count: LHS must be `exprOpCount` or `compOpSampCount`").run {}
    let some (k, pf) := res?
      | throwError "auto_op_count: failed (steps={st.steps}, firstFail={st.firstFail}, expr={st.exprCache.size}, comp={st.compCache.size})"
    if isEqZero then
      if k != 0 then
        throwError s!"auto_op_count: synthesized bound {k}, expected 0"
      let pf0 ← mkAppM ``count_eq_zero_of_le_zero #[pf]
      g.assign pf0
    else
      let gRem ← mkFreshExprMVar (mkAppN (mkConst ``LE.le [0])
        #[mkConst ``Nat, mkConst ``instLENat, mkNatLit k, rhs])
      let pfFinal ← mkAppM ``Nat.le_trans #[pf, gRem]
      g.assign pfFinal
      replaceMainGoal [gRem.mvarId!]
      evalTactic (← `(tactic| try omega))

syntax "auto_op_count" : tactic
syntax "auto_op_count" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| auto_op_count) => runAutoOpCount #[]
  | `(tactic| auto_op_count [$hs,*]) => runAutoOpCount hs.getElems

end AutoOpCountTactic

end Computational.Proofs.WordRAM.Session.AutoSessRestOps
