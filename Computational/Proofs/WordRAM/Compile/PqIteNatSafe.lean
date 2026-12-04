/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`exprIteChk`, `ExprCalls`, `exprOpsB`, `Ty.NoList` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqFitsSites
-- proof-setup: allow-public-import (`exprFitsW_val`; `EnvFitsW` / `exprFitsW` in the statements)
public import Computational.Proofs.WordRAM.Compile.Fits
-- proof-setup: allow-public-import (`Ty.NatsLe` in the statements)
public import Computational.Proofs.WordRAM.Compile.BlobAI
-- proof-setup: allow-public-import (`sEnc` in the statements)
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
-- proof-setup: allow-public-import (`compFitsW`, `SitesOK`, `gsupp` in the statements)
public import Computational.Proofs.WordRAM.Compile.CompFitsVal

/-!
# Nat-safe operators in expression-ite arms and fold bodies (`PqIteNatSafe`)

Untrusted, proofs-only. Checks `exprIteChkR` / `compIteChkR` ensure every operator call in both
arms of an expression `.ite` and every mismatched `(x, acc)` pair of `foldM` satisfies `NatsCallG`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqIteNatSafe

open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface pqAtomicSig pqAtomicOps AtomicPureOp
  PB U32 bits foldML)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (exprOpsB compOpsB)
open Computational.Proofs.WordRAM.Compile.PqFitsSites (exprIteChk compIteChk Ty.NoList)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW EnvFitsW exprFitsW AnsPred gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.BlobAI (Ty.NatsLe)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (pqQ VarQ opBlobB)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val foldML_append_single)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)

/-! ## 1. The filter -/

section Filter

variable {S : Sig} {O : Ops S}

/-- No `.nat` and no `.list` node (tables are value-agnostic for `NatsLe`). -/
@[expose] def natFree : Ty S → Bool
  | .nat | .list _ => false
  | .base _ | .unit | .bool | .tbl _ => true
  | .opt t => natFree t
  | .prod t u | .sum t u => natFree t && natFree u

/-- Operator with nat-free and list-free domain and codomain. -/
@[expose] def natSafeB (o : O.Op) : Bool := natFree (O.dom o) && natFree (O.cod o)

theorem natsLe_of_natFree (Wn Wl : ℕ) : ∀ (t : Ty S) (v : t.denote), natFree t = true →
    Ty.NatsLe Wn Wl t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .tbl _, _, _ | .opt _, none, _ => trivial
  | .nat, _, h | .list _, _, h => by simp [natFree] at h
  | .opt t, some a, h => natsLe_of_natFree Wn Wl t a h
  | .prod t u, x, h => by
      simp only [natFree, Bool.and_eq_true] at h
      exact ⟨natsLe_of_natFree Wn Wl t x.1 h.1, natsLe_of_natFree Wn Wl u x.2 h.2⟩
  | .sum t _, .inl a, h => by simp only [natFree, Bool.and_eq_true] at h; exact natsLe_of_natFree Wn Wl t a h.1
  | .sum _ u, .inr b, h => by simp only [natFree, Bool.and_eq_true] at h; exact natsLe_of_natFree Wn Wl u b h.2

theorem natsLe_of_valFitsW {w : ℕ} (hw : 1 ≤ w) (enc : (b : S.Base) → S.den b → List Bool)
    (Wl : ℕ) : ∀ (t : Ty S) (v : t.denote), Ty.NoList t → ValFitsW w enc t v →
      Ty.NatsLe w Wl t v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .tbl _, _, _, _ | .opt _, none, _, _ => trivial
  | .nat, _, _, h => ReductionDsl.bits_le_of_lt h hw
  | .list _, _, hl, _ => hl.elim
  | .opt t, some a, hl, h => natsLe_of_valFitsW hw enc Wl t a hl h
  | .prod t u, x, hl, h => ⟨natsLe_of_valFitsW hw enc Wl t x.1 hl.1 h.1,
      natsLe_of_valFitsW hw enc Wl u x.2 hl.2 h.2⟩
  | .sum t _, .inl a, hl, h => natsLe_of_valFitsW hw enc Wl t a hl.1 h
  | .sum _ u, .inr b, hl, h => natsLe_of_valFitsW hw enc Wl u b hl.2 h

end Filter

/-! ## 2. `ExprCalls` helpers -/

section Calls

variable {S : Sig} {O : Ops S}

/-- Nat leaves of an operator call's argument and result have at most `Wn` bits, no lists. -/
@[expose] def NatsCallG (Wn : ℕ) (o : O.Op) (x : (O.dom o).denote) : Prop :=
  Ty.NatsLe Wn 0 (O.dom o) x ∧ Ty.NatsLe Wn 0 (O.cod o) (O.eval o x)

theorem foldrAll_of_forall {α β : Type} (f : α → β → β) {R : α → β → Prop}
    (hR : ∀ x acc, R x acc) : ∀ (xs : List α) (z : β), foldrAll f R xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hR x _, foldrAll_of_forall f hR xs z⟩

theorem foldrAll_of_idx {α β : Type} (f : α → β → β) (Pv : β → Prop) {R : α → β → Prop}
    (z : β) (hz : Pv z) : ∀ (l : List α), (∀ (j : ℕ) (x : α), l[j]? = some x →
      Pv ((l.drop (j + 1)).foldr f z) →
        Pv (f x ((l.drop (j + 1)).foldr f z)) ∧ R x ((l.drop (j + 1)).foldr f z)) →
      Pv (l.foldr f z) ∧ foldrAll f R l z
  | [], _ => ⟨hz, trivial⟩
  | x :: l, h => by
      have ih := foldrAll_of_idx f Pv z hz l (fun j y hy hp => h (j + 1) y (by simpa using hy) hp)
      have h0 := h 0 x rfl (by simpa using ih.1)
      simp only [List.drop_succ_cons, List.drop_zero] at h0
      exact ⟨by simpa using h0.1, h0.2, ih.2⟩

theorem calls_of_opsB {q : O.Op → Bool} {Q : (o : O.Op) → (O.dom o).denote → Prop}
    (hQ : ∀ o x, q o = true → Q o x) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprOpsB q e = true → ∀ ρ : Env Γ, ExprCalls Q e ρ := by
  induction e with
  | var | unit | bool | nat | none | nil => intros; trivial
  | op o a iha => intro hb ρ; simp only [exprOpsB, Bool.and_eq_true] at hb; exact ⟨iha hb.2 ρ, hQ o _ hb.1⟩
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro hb ρ; exact iha hb ρ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro hb ρ; simp only [exprOpsB, Bool.and_eq_true] at hb; exact ⟨iha hb.1 ρ, ihb hb.2 ρ⟩
  | letE a b iha ihb =>
    intro hb ρ; simp only [exprOpsB, Bool.and_eq_true] at hb; exact ⟨iha hb.1 ρ, ihb hb.2 _⟩
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
    intro hb ρ; simp only [exprOpsB, Bool.and_eq_true, and_assoc] at hb
    exact ⟨ihc hb.1 ρ, iha hb.2.1 ρ, ihb hb.2.2 ρ⟩
  | caseOpt e n s ihe ihn ihs =>
    intro hb ρ; simp only [exprOpsB, Bool.and_eq_true, and_assoc] at hb
    refine ⟨ihe hb.1 ρ, ?_⟩; cases e.eval ρ with
    | none => exact ihn hb.2.1 ρ
    | some _ => exact ihs hb.2.2 _
  | caseSum e l r ihe ihl ihr =>
    intro hb ρ; simp only [exprOpsB, Bool.and_eq_true, and_assoc] at hb
    refine ⟨ihe hb.1 ρ, ?_⟩; cases e.eval ρ with
    | inl _ => exact ihl hb.2.1 _
    | inr _ => exact ihr hb.2.2 _
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
    intro hb ρ; simp only [exprOpsB, Bool.and_eq_true] at hb; exact ⟨ihl hb.1 ρ, fun _ _ => ihp hb.2 _⟩
  | foldrB _ l z f ihl ihz ihf =>
    intro hb ρ; simp only [exprOpsB, Bool.and_eq_true, and_assoc] at hb
    exact ⟨ihl hb.1 ρ, ihz hb.2.1 ρ, foldrAll_of_forall _ (fun _ _ => ihf hb.2.2 _) _ _⟩

theorem natsCall_of_natSafe (Wn : ℕ) (o : O.Op) (x : (O.dom o).denote) (h : natSafeB o = true) :
    NatsCallG Wn o x := by
  simp only [natSafeB, Bool.and_eq_true] at h
  exact ⟨natsLe_of_natFree Wn 0 _ x h.1, natsLe_of_natFree Wn 0 _ _ h.2⟩

end Calls

/-! ## 2b. The refined arm check (`armOk`, `exprIteChkR`, `compIteChkR`) -/

section Refined

variable {S : Sig} {O : Ops S}

@[expose] def noListB : Ty S → Bool
  | .list _ => false
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .tbl t => noListB t
  | .prod t u | .sum t u => noListB t && noListB u

theorem noList_of_noListB : ∀ (t : Ty S), noListB t = true → Ty.NoList t
  | .list _, h => by simp [noListB] at h
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h | .tbl t, h => noList_of_noListB t h
  | .prod t u, h | .sum t u, h => by
      simp only [noListB, Bool.and_eq_true] at h
      exact ⟨noList_of_noListB t h.1, noList_of_noListB u h.2⟩

@[expose] def isPath : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ => true
  | _, _, .fst a | _, _, .snd a => isPath a
  | _, _, _ => false

@[expose] def argB (qa ql : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .nat k => decide (k < 2 ^ 64)
  | _, _, .op o x => qa o || (ql o && isPath x)
  | _, _, @Expr.pair _ _ _ t u a b =>
      (natFree t || (isPath a && noListB t) || argB qa ql a) &&
      (natFree u || (isPath b && noListB u) || argB qa ql b)
  | _, _, _ => false

@[expose] def valB (qa ql : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Bool :=
  natFree t || (isPath e && noListB t) || argB qa ql e

@[expose] def varIdx : {Γ : List (Ty S)} → {t : Ty S} → _root_.ReductionDsl.Var Γ t → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

@[expose] def isPathD (d : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var v => decide (d ≤ varIdx v)
  | _, _, .fst a | _, _, .snd a => isPathD d a
  | _, _, _ => false

@[expose] def argBD (qa ql : O.Op → Bool) (d : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .nat k => decide (k < 2 ^ 64)
  | _, _, .op o x => qa o || (ql o && isPathD d x)
  | _, _, @Expr.pair _ _ _ t u a b =>
      (natFree t || (isPathD d a && noListB t) || argBD qa ql d a) &&
      (natFree u || (isPathD d b && noListB u) || argBD qa ql d b)
  | _, _, _ => false

@[expose] def valBD (qa ql : O.Op → Bool) (d : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Bool :=
  natFree t || (isPathD d e && noListB t) || argBD qa ql d e

@[expose] def armOkD (qa ql : O.Op → Bool) (d : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => armOkD qa ql d a &&
      (qa o || (ql o && isPathD d a) || (natFree (O.cod o) && valBD qa ql d a))
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => armOkD qa ql d a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => armOkD qa ql d a && armOkD qa ql d b
  | _, _, .letE a b => armOkD qa ql d a && exprOpsB qa b
  | _, _, .ite c a b | _, _, .tset c a b =>
      armOkD qa ql d c && armOkD qa ql d a && armOkD qa ql d b
  | _, _, .caseOpt e n s => armOkD qa ql d e && armOkD qa ql d n && exprOpsB qa s
  | _, _, .caseSum e l r => armOkD qa ql d e && exprOpsB qa l && exprOpsB qa r
  | _, _, .findB _ l p | _, _, .mapB _ l p => armOkD qa ql d l && exprOpsB qa p
  | _, _, .anyB _ l p => armOkD qa ql d l && armOkD qa ql (d + 1) p
  | _, _, .foldrB _ l z f => armOkD qa ql d l && armOkD qa ql d z && exprOpsB qa f

@[expose] def armOk (qa ql : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Bool :=
  armOkD qa ql 0 e

@[expose] def exprIteChkR (qa ql : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprIteChkR qa ql a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprIteChkR qa ql a && exprIteChkR qa ql b
  | _, _, .ite c a b => exprIteChkR qa ql c && armOk qa ql a && armOk qa ql b
  | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprIteChkR qa ql a && exprIteChkR qa ql b && exprIteChkR qa ql c

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def compArmChk (qa ql : O.Op → Bool) : ℕ → {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | d, _, _, .ret e | d, _, _, .sample _ e | d, _, _, .query _ e => armOkD qa ql d e
  | d, _, _, .bind c k => compArmChk qa ql d c && compArmChk qa ql (d + 1) k
  | d, _, _, .ite b c e => armOkD qa ql d b && compArmChk qa ql d c && compArmChk qa ql d e
  | d, _, _, .caseOpt e n s => armOkD qa ql d e && compArmChk qa ql d n && compArmChk qa ql (d + 1) s
  | d, _, _, .caseSum e l r => armOkD qa ql d e && compArmChk qa ql (d + 1) l && compArmChk qa ql (d + 1) r
  | d, _, _, .iter _ e body | d, _, _, .findM _ e body | d, _, _, .anyM _ e body
  | d, _, _, .mapM _ e body => armOkD qa ql d e && compArmChk qa ql (d + 1) body
  | d, _, _, .consumeFirstM _ l p mk => armOkD qa ql d l && compArmChk qa ql (d + 1) p && armOkD qa ql (d + 1) mk
  | d, _, _, .foldM _ l z f => armOkD qa ql d l && armOkD qa ql d z && compArmChk qa ql (d + 1 + 1) f

@[expose] def compIteChkR (qa ql : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprIteChkR qa ql e
  | _, _, .bind c k => compIteChkR qa ql c && compIteChkR qa ql k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprIteChkR qa ql b && compIteChkR qa ql c && compIteChkR qa ql d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      exprIteChkR qa ql e && compIteChkR qa ql body
  | _, _, .consumeFirstM _ l p mk => exprIteChkR qa ql l && compIteChkR qa ql p && exprIteChkR qa ql mk
  | _, _, .foldM _ l z f => exprIteChkR qa ql l && exprIteChkR qa ql z && compArmChk qa ql 0 f

theorem valFitsW_get (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : _root_.ReductionDsl.Var Γ t),
      EnvFitsW w enc ρ → ValFitsW w enc t (ρ.get v)
  | _, _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ρ, .succ v, h => valFitsW_get w enc ρ v h.2

variable (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (qa ql : O.Op → Bool)

@[expose] def QaSound : Prop := ∀ o x, qa o = true → NatsCallG w o x
@[expose] def QlSound : Prop := ∀ o x, ql o = true → ValFitsW w enc (O.dom o) x → NatsCallG w o x

variable {w enc qa ql}

variable (w enc) in
@[expose] def EnvFitsFrom (d : ℕ) {Γ : List (Ty S)} (ρ : Env Γ) : Prop :=
  ∀ {t : Ty S} (v : _root_.ReductionDsl.Var Γ t), d ≤ varIdx v → ValFitsW w enc t (ρ.get v)

theorem envFitsFrom_of_envFitsW {Γ : List (Ty S)} {ρ : Env Γ} (h : EnvFitsW w enc ρ) (d : ℕ) :
    EnvFitsFrom w enc d ρ := fun v _ => valFitsW_get w enc ρ v h

theorem envFitsFrom_cons {d : ℕ} {Γ : List (Ty S)} {u : Ty S} {ρ : Env Γ} (x : u.denote)
    (h : EnvFitsFrom w enc d ρ) : EnvFitsFrom w enc (d + 1) (Env.cons x ρ) := by
  intro t v hv; cases v with
  | zero => simp [varIdx] at hv
  | succ v => exact h v (by simp only [varIdx] at hv; omega)

theorem valFitsW_pathD {d : ℕ} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    isPathD d e = true → ∀ ρ : Env Γ, EnvFitsFrom w enc d ρ → ValFitsW w enc t (e.eval ρ) := by
  induction e
  case var v => intro hp ρ h; simp only [isPathD, decide_eq_true_eq] at hp; exact h v hp
  case fst a iha => intro hp ρ h; exact (iha hp ρ h).1
  case snd a iha => intro hp ρ h; exact (iha hp ρ h).2
  all_goals intro hp; simp [isPathD] at hp

theorem natsLe_of_pathNoListD (hw : 1 ≤ w) {d : ℕ} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (ρ : Env Γ) (hρ : EnvFitsFrom w enc d ρ) (hp : isPathD d e = true) (hl : noListB t = true) :
    Ty.NatsLe w 0 t (e.eval ρ) :=
  natsLe_of_valFitsW hw enc 0 t _ (noList_of_noListB t hl) (valFitsW_pathD e hp ρ hρ)

private theorem natsLe_of_valPart {d : ℕ} {Γ : List (Ty S)} {t : Ty S} (hw1 : 1 ≤ w)
    (e : Expr O Γ t) (ρ : Env Γ) (hρ : EnvFitsFrom w enc d ρ)
    (ih : argBD qa ql d e = true → Ty.NatsLe w 0 t (e.eval ρ))
    (h : (natFree t || (isPathD d e && noListB t) || argBD qa ql d e) = true) :
    Ty.NatsLe w 0 t (e.eval ρ) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨hp, hl⟩) | h
  · exact natsLe_of_natFree w 0 t _ h
  · exact natsLe_of_pathNoListD hw1 e ρ hρ hp hl
  · exact ih h

theorem argBD_sound (hw : 64 ≤ w) (hqa : QaSound w qa) (hql : QlSound w enc ql) {d : ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ ρ : Env Γ, EnvFitsFrom w enc d ρ → argBD qa ql d e = true →
      Ty.NatsLe w 0 t (e.eval ρ) := by
  have hw1 : 1 ≤ w := by omega
  induction e
  case nat k =>
    intro ρ _ h; simp only [argBD, decide_eq_true_eq] at h
    exact ReductionDsl.bits_le_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw)) hw1
  case op o x _ =>
    intro ρ hρ h; simp only [argBD, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact (hqa o _ h).2
    · exact (hql o _ h1 (valFitsW_pathD x h2 ρ hρ)).2
  case pair t u a b iha ihb =>
    intro ρ hρ h; simp only [argBD, Bool.and_eq_true] at h
    exact ⟨natsLe_of_valPart hw1 a ρ hρ (iha ρ hρ) h.1,
      natsLe_of_valPart hw1 b ρ hρ (ihb ρ hρ) h.2⟩
  all_goals intro _ _ h; simp [argBD] at h

theorem valBD_sound (hw : 64 ≤ w) (hqa : QaSound w qa) (hql : QlSound w enc ql) {d : ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ) (hρ : EnvFitsFrom w enc d ρ)
    (h : valBD qa ql d e = true) : Ty.NatsLe w 0 t (e.eval ρ) :=
  natsLe_of_valPart (by omega) e ρ hρ (argBD_sound hw hqa hql e ρ hρ) h

theorem armOkD_calls (hw : 64 ≤ w) (hqa : QaSound w qa) (hql : QlSound w enc ql) {d : ℕ}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ ρ : Env Γ, EnvFitsFrom w enc d ρ → armOkD qa ql d e = true →
      ExprCalls (NatsCallG w) e ρ := by
  induction e generalizing d with
  | var | unit | bool | nat | none | nil => intros; trivial
  | op o a iha =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨iha ρ hρ h.1, ?_⟩
    rcases h.2 with (h2 | ⟨h2, hp⟩) | ⟨hc, hv⟩
    · exact hqa o _ h2
    · exact hql o _ h2 (valFitsW_pathD a hp ρ hρ)
    · exact ⟨valBD_sound hw hqa hql a ρ hρ hv, natsLe_of_natFree w 0 _ _ hc⟩
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro ρ hρ h; exact iha ρ hρ h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true] at h; exact ⟨iha ρ hρ h.1, ihb ρ hρ h.2⟩
  | letE a b iha _ =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true] at h
    exact ⟨iha ρ hρ h.1, calls_of_opsB hqa b h.2 _⟩
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true, and_assoc] at h
    exact ⟨ihc ρ hρ h.1, iha ρ hρ h.2.1, ihb ρ hρ h.2.2⟩
  | caseOpt e n s ihe ihn _ =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true, and_assoc] at h
    refine ⟨ihe ρ hρ h.1, ?_⟩; cases e.eval ρ with
    | none => exact ihn ρ hρ h.2.1
    | some _ => exact calls_of_opsB hqa s h.2.2 _
  | caseSum e l r ihe _ _ =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true, and_assoc] at h
    refine ⟨ihe ρ hρ h.1, ?_⟩; cases e.eval ρ with
    | inl _ => exact calls_of_opsB hqa l h.2.1 _
    | inr _ => exact calls_of_opsB hqa r h.2.2 _
  | findB _ l p ihl _ | mapB _ l p ihl _ =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true] at h
    exact ⟨ihl ρ hρ h.1, fun _ _ => calls_of_opsB hqa p h.2 _⟩
  | anyB _ l p ihl ihp =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true] at h
    exact ⟨ihl ρ hρ h.1, fun x _ => ihp _ (envFitsFrom_cons x hρ) h.2⟩
  | foldrB _ l z f ihl ihz _ =>
    intro ρ hρ h; simp only [armOkD, Bool.and_eq_true, and_assoc] at h
    exact ⟨ihl ρ hρ h.1, ihz ρ hρ h.2.1, foldrAll_of_forall _ (fun _ _ => calls_of_opsB hqa f h.2.2 _) _ _⟩

theorem armOk_calls (hw : 64 ≤ w) (hqa : QaSound w qa) (hql : QlSound w enc ql)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ ρ : Env Γ, EnvFitsW w enc ρ → armOk qa ql e = true → ExprCalls (NatsCallG w) e ρ :=
  fun ρ hρ h => armOkD_calls hw hqa hql e ρ (envFitsFrom_of_envFitsW hρ 0) h

theorem exprCalls_natsCallR (hw : 64 ≤ w) (hqa : QaSound w qa) (hql : QlSound w enc ql)
    (P : O.Op → Bool) (hP : ∀ o, P o = true → Ty.NoList (O.dom o) ∧ Ty.NoList (O.cod o))
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ ρ : Env Γ, EnvFitsW w enc ρ → exprFitsW w enc e ρ → exprOpsB P e = true →
      exprIteChkR qa ql e = true → ExprCalls (NatsCallG w) e ρ := by
  have hw1 : 1 ≤ w := by omega
  induction e with
  | var | unit | bool | nat | none | nil => intros; trivial
  | op o a iha =>
    intro ρ hρ h hb hi; simp only [exprOpsB, Bool.and_eq_true] at hb
    have hl := hP o hb.1
    exact ⟨iha ρ hρ h.1 hb.2 hi,
      natsLe_of_valFitsW hw1 enc 0 _ _ hl.1 (exprFitsW_val w enc a ρ hρ h.1),
      natsLe_of_valFitsW hw1 enc 0 _ _ hl.2 h.2.1⟩
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha => intro ρ hρ h hb hi; exact iha ρ hρ h hb hi
  | mulK _ a iha => intro ρ hρ h hb hi; exact iha ρ hρ h.2.1 hb hi
  | divK _ a iha | modK _ a iha => intro ρ hρ h hb hi; exact iha ρ hρ h.2 hb hi
  | add a b iha ihb | cons a b iha ihb =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true] at hb hi
    exact ⟨iha ρ hρ h.1 hb.1 hi.1, ihb ρ hρ h.2.1 hb.2 hi.2⟩
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb
  | take a b iha ihb | tget a b iha ihb =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true] at hb hi
    exact ⟨iha ρ hρ h.1 hb.1 hi.1, ihb ρ hρ h.2 hb.2 hi.2⟩
  | appendL _ a b iha ihb =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true] at hb hi
    exact ⟨iha ρ hρ h.2.1 hb.1 hi.1, ihb ρ hρ h.2.2 hb.2 hi.2⟩
  | letE a b iha ihb =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true] at hb hi
    exact ⟨iha ρ hρ h.1 hb.1 hi.1, ihb _ ⟨exprFitsW_val w enc a ρ hρ h.1, hρ⟩ h.2 hb.2 hi.2⟩
  | ite c a b ihc _ _ =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    exact ⟨ihc ρ hρ h.1 hb.1 hi.1, armOk_calls hw hqa hql a ρ hρ hi.2.1,
      armOk_calls hw hqa hql b ρ hρ hi.2.2⟩
  | tset m i a ihm ihi iha =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    exact ⟨ihm ρ hρ h.1 hb.1 hi.1, ihi ρ hρ h.2.1 hb.2.1 hi.2.1, iha ρ hρ h.2.2 hb.2.2 hi.2.2⟩
  | caseOpt e n s ihe ihn ihs =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    refine ⟨ihe ρ hρ h.1 hb.1 hi.1, ?_⟩
    have he := exprFitsW_val w enc e ρ hρ h.1; have h2 := h.2; revert he h2
    cases e.eval ρ with
    | none => intro _ h2; exact ihn ρ hρ h2 hb.2.1 hi.2.1
    | some _ => intro he h2; exact ihs _ ⟨he, hρ⟩ h2 hb.2.2 hi.2.2
  | caseSum e l r ihe ihl ihr =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    refine ⟨ihe ρ hρ h.1 hb.1 hi.1, ?_⟩
    have he := exprFitsW_val w enc e ρ hρ h.1; have h2 := h.2; revert he h2
    cases e.eval ρ with
    | inl _ => intro he h2; exact ihl _ ⟨he, hρ⟩ h2 hb.2.1 hi.2.1
    | inr _ => intro he h2; exact ihr _ ⟨he, hρ⟩ h2 hb.2.2 hi.2.2
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true] at hb hi
    have hl := exprFitsW_val w enc l ρ hρ h.2.1; simp only [ValFitsW] at hl
    exact ⟨ihl ρ hρ h.2.1 hb.1 hi.1, fun x hx =>
      ihp _ ⟨hl.2 x (List.mem_of_mem_take hx), hρ⟩ (h.2.2 x hx) hb.2 hi.2⟩
  | foldrB _ l z f ihl ihz ihf =>
    intro ρ hρ h hb hi; simp only [exprOpsB, exprIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    have hl := exprFitsW_val w enc l ρ hρ h.2.1; simp only [ValFitsW] at hl
    refine ⟨ihl ρ hρ h.2.1 hb.1 hi.1, ihz ρ hρ h.2.2.1 hb.2.1 hi.2.1,
      (foldrAll_of_idx _ (ValFitsW w enc _) _ (exprFitsW_val w enc z ρ hρ h.2.2.1) _
        (fun j x hx hacc => ?_)).2⟩
    refine ⟨exprFitsW_val w enc f _ ?_ (h.2.2.2 j x hx),
      ihf _ ?_ (h.2.2.2 j x hx) hb.2.2 hi.2.2⟩ <;>
    exact ⟨hl.2 x (List.mem_of_mem_take (List.mem_of_getElem? hx)), hacc, hρ⟩

theorem compArmChk_sitesOK (hw : 64 ≤ w) (hqa : QaSound w qa) (hql : QlSound w enc ql)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    ∀ (d : ℕ) (ρ : Env Γ), EnvFitsFrom w enc d ρ → compArmChk qa ql d cm = true →
      SitesOK A (fun e ρ => ExprCalls (NatsCallG w) e ρ) cm ρ := by
  induction cm with
  | ret e | sample _ e | query _ e =>
    intro d ρ hρ h; exact armOkD_calls hw hqa hql e ρ hρ h
  | bind c k ihc ihk =>
    intro d ρ hρ h; simp only [compArmChk, Bool.and_eq_true] at h
    exact ⟨ihc d ρ hρ h.1, fun x _ => ihk (d + 1) _ (envFitsFrom_cons x hρ) h.2⟩
  | ite b c e ihc ihe =>
    intro d ρ hρ h; simp only [compArmChk, Bool.and_eq_true, and_assoc] at h
    exact ⟨armOkD_calls hw hqa hql b ρ hρ h.1, fun _ => ihc d ρ hρ h.2.1, fun _ => ihe d ρ hρ h.2.2⟩
  | caseOpt e n s ihn ihs =>
    intro d ρ hρ h; simp only [compArmChk, Bool.and_eq_true, and_assoc] at h
    refine ⟨armOkD_calls hw hqa hql e ρ hρ h.1, ?_⟩; cases e.eval ρ with
    | none => exact ihn d ρ hρ h.2.1
    | some v => exact ihs (d + 1) _ (envFitsFrom_cons v hρ) h.2.2
  | caseSum e l r ihl ihr =>
    intro d ρ hρ h; simp only [compArmChk, Bool.and_eq_true, and_assoc] at h
    refine ⟨armOkD_calls hw hqa hql e ρ hρ h.1, ?_⟩; cases e.eval ρ with
    | inl a => exact ihl (d + 1) _ (envFitsFrom_cons a hρ) h.2.1
    | inr b => exact ihr (d + 1) _ (envFitsFrom_cons b hρ) h.2.2
  | iter _ e _ ihb =>
    intro d ρ hρ h; simp only [compArmChk, Bool.and_eq_true] at h
    exact ⟨armOkD_calls hw hqa hql e ρ hρ h.1, fun _ _ a _ => ihb (d + 1) _ (envFitsFrom_cons a hρ) h.2⟩
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    intro d ρ hρ h; simp only [compArmChk, Bool.and_eq_true] at h
    exact ⟨armOkD_calls hw hqa hql l ρ hρ h.1, fun x _ => ihp (d + 1) _ (envFitsFrom_cons x hρ) h.2⟩
  | consumeFirstM _ l _ mk ihp =>
    intro d ρ hρ h; simp only [compArmChk, Bool.and_eq_true, and_assoc] at h
    exact ⟨armOkD_calls hw hqa hql l ρ hρ h.1, fun x _ =>
      ⟨ihp (d + 1) _ (envFitsFrom_cons x hρ) h.2.1,
        armOkD_calls hw hqa hql mk _ (envFitsFrom_cons x hρ) h.2.2⟩⟩
  | foldM _ l z _ ihf =>
    intro d ρ hρ h; simp only [compArmChk, Bool.and_eq_true, and_assoc] at h
    exact ⟨armOkD_calls hw hqa hql l ρ hρ h.1, armOkD_calls hw hqa hql z ρ hρ h.2.1,
      fun _ _ x _ acc _ => ihf (d + 1 + 1) _ (envFitsFrom_cons x (envFitsFrom_cons acc hρ)) h.2.2⟩

theorem foldM_acc_fits (A : AnsPred I) {Γ : List (Ty S)} {t u : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (ρ : Env Γ)
    (hρ : EnvFitsW w enc ρ) (hc : compFitsW w enc A (.foldM K l z f) ρ) :
    ∀ k < K, ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take k)), ValFitsW w enc u acc := by
  have hl := exprFitsW_val w enc l ρ hρ hc.2.1
  have hz := exprFitsW_val w enc z ρ hρ hc.2.2.1
  intro k hk acc hacc
  rw [show (l.eval ρ).take k = (l.eval ρ).take (min k (l.eval ρ).length) by simp [List.take_eq_take_iff]] at hacc
  have hmk : min k (l.eval ρ).length ≤ k := Nat.min_le_left _ _
  have hml : min k (l.eval ρ).length ≤ (l.eval ρ).length := Nat.min_le_right _ _
  generalize min k (l.eval ρ).length = m at hacc hmk hml
  cases m with
  | zero => exact (mem_gsupp_pure (by simpa [foldML] using hacc)) ▸ hz
  | succ j =>
    have hj_lt : j < (l.eval ρ).length := by omega
    have hget : (l.eval ρ)[j]? = some ((l.eval ρ)[j]'hj_lt) := List.getElem?_eq_getElem hj_lt
    rw [List.take_add_one, hget, Option.toList_some, foldML_append_single] at hacc
    obtain ⟨a, ha, hb'⟩ := mem_gsupp_bind hacc
    have hcf := hc.2.2.2 j (by omega) _ hget a ha
    exact compFitsW_val w enc A f (.cons ((l.eval ρ)[j]'hj_lt) (.cons a ρ))
      (by simp only [EnvFitsW]; exact ⟨hl.2 _ (List.getElem_mem hj_lt), hcf.1, hρ⟩) hcf.2 acc hb'

theorem compIteChkR_sitesOK (hw : 64 ≤ w) (hqa : QaSound w qa) (hql : QlSound w enc ql)
    (P : O.Op → Bool) (hP : ∀ o, P o = true → Ty.NoList (O.dom o) ∧ Ty.NoList (O.cod o))
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    ∀ ρ : Env Γ, EnvFitsW w enc ρ → compFitsW w enc A cm ρ → compOpsB P cm = true →
      compIteChkR qa ql cm = true → SitesOK A (fun e ρ => ExprCalls (NatsCallG w) e ρ) cm ρ := by
  have hE := fun {Γ' t'} e => exprCalls_natsCallR (w := w) (enc := enc) (qa := qa) (ql := ql) hw hqa hql P hP (Γ := Γ') (t := t') e
  induction cm with
  | ret e => intro ρ hρ hf hb hi; exact hE e ρ hρ hf hb hi
  | sample _ e | query _ e => intro ρ hρ hf hb hi; exact hE e ρ hρ hf.1 hb hi
  | bind c k ihc ihk =>
    intro ρ hρ hf hb hi; simp only [compOpsB, compIteChkR, Bool.and_eq_true] at hb hi
    exact ⟨ihc ρ hρ hf.1 hb.1 hi.1, fun x hx => ihk _ ⟨(hf.2 x hx).1, hρ⟩ (hf.2 x hx).2 hb.2 hi.2⟩
  | ite b c d ihc ihd =>
    intro ρ hρ hf hb hi; simp only [compOpsB, compIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    have h2 := hf.2
    refine ⟨hE b ρ hρ hf.1 hb.1 hi.1, fun hbt => ?_, fun hbf => ?_⟩
    · simp only [hbt, ↓reduceIte] at h2; exact ihc ρ hρ h2 hb.2.1 hi.2.1
    · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h2; exact ihd ρ hρ h2 hb.2.2 hi.2.2
  | caseOpt e n s ihn ihs =>
    intro ρ hρ hf hb hi; simp only [compOpsB, compIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    refine ⟨hE e ρ hρ hf.1 hb.1 hi.1, ?_⟩
    have he := exprFitsW_val w enc e ρ hρ hf.1; have h2 := hf.2; revert he h2
    cases e.eval ρ with
    | none => intro _ h2; exact ihn ρ hρ h2 hb.2.1 hi.2.1
    | some _ => intro he h2; exact ihs _ ⟨he, hρ⟩ h2 hb.2.2 hi.2.2
  | caseSum e l r ihl ihr =>
    intro ρ hρ hf hb hi; simp only [compOpsB, compIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    refine ⟨hE e ρ hρ hf.1 hb.1 hi.1, ?_⟩
    have he := exprFitsW_val w enc e ρ hρ hf.1; have h2 := hf.2; revert he h2
    cases e.eval ρ with
    | inl _ => intro he h2; exact ihl _ ⟨he, hρ⟩ h2 hb.2.1 hi.2.1
    | inr _ => intro he h2; exact ihr _ ⟨he, hρ⟩ h2 hb.2.2 hi.2.2
  | iter n e body ihb =>
    intro ρ hρ hf hb hi; simp only [compOpsB, compIteChkR, Bool.and_eq_true] at hb hi
    exact ⟨hE e ρ hρ hf.2.1 hb.1 hi.1, fun k hk a ha =>
      ihb _ ⟨(hf.2.2 k hk a ha).1, hρ⟩ (hf.2.2 k hk a ha).2 hb.2 hi.2⟩
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro ρ hρ hf hb hi; simp only [compOpsB, compIteChkR, Bool.and_eq_true] at hb hi
    have hl := exprFitsW_val w enc l ρ hρ hf.2.1; simp only [ValFitsW] at hl
    exact ⟨hE l ρ hρ hf.2.1 hb.1 hi.1, fun x hx =>
      ihp _ ⟨hl.2 x (List.mem_of_mem_take hx), hρ⟩ (hf.2.2 x hx) hb.2 hi.2⟩
  | consumeFirstM K l p mk ihp =>
    intro ρ hρ hf hb hi; simp only [compOpsB, compIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    have hl := exprFitsW_val w enc l ρ hρ hf.2.1; simp only [ValFitsW] at hl
    exact ⟨hE l ρ hρ hf.2.1 hb.1 hi.1, fun x hx =>
      ⟨ihp _ ⟨hl.2 x (List.mem_of_mem_take hx), hρ⟩ (hf.2.2 x hx).1 hb.2.1 hi.2.1,
        hE mk _ ⟨hl.2 x (List.mem_of_mem_take hx), hρ⟩ (hf.2.2 x hx).2 hb.2.2 hi.2.2⟩⟩
  | foldM K l z f _ =>
    intro ρ hρ hf hb hi; simp only [compOpsB, compIteChkR, Bool.and_eq_true, and_assoc] at hb hi
    have hl := exprFitsW_val w enc l ρ hρ hf.2.1; simp only [ValFitsW] at hl
    exact ⟨hE l ρ hρ hf.2.1 hb.1 hi.1, hE z ρ hρ hf.2.2.1 hb.2.1 hi.2.1, fun k hk x hx acc hacc =>
      compArmChk_sitesOK hw hqa hql A f 0 (.cons x (.cons acc ρ))
        (envFitsFrom_of_envFitsW (by simp only [EnvFitsW]; exact ⟨hl.2 x (List.mem_of_mem_take hx),
          foldM_acc_fits A K l z f ρ hρ hf k hk acc hacc, hρ⟩) 0) hi.2.2⟩

end Refined

/-! ## 3. `pqAtomicOps` -/

section PqR

open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)

theorem pq_varQ_of_natsLe {Wn : ℕ} (o : AtomicPureOp) (x : (pqAtomicOps.dom o).denote)
    (h : Ty.NatsLe Wn 0 (pqAtomicOps.dom o) x) : VarQ Wn o x := by
  cases o <;> first | exact h | trivial

@[expose] def pqCodStatic : AtomicPureOp → Bool
  | .u32ToNat | .u8ToNat | .u64ToNat | .pu32ToNat => true
  | .finVal n => decide (n ≤ 2 ^ 64)
  | _ => false

@[expose] def pqAnyB (o : AtomicPureOp) : Bool := natSafeB (O := pqAtomicOps) o || pqCodStatic o

@[expose] def pqLenB : AtomicPureOp → Bool
  | .pbytesLen _ => true
  | _ => false

theorem pqCodStatic_calls {w : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp)
    (x : (pqAtomicOps.dom o).denote) (h : pqCodStatic o = true) :
    NatsCallG (O := pqAtomicOps) w o x := by
  have hw1 : 1 ≤ w := by omega
  have hp : ∀ k, k ≤ 64 → 2 ^ k ≤ 2 ^ w := fun k hk => Nat.pow_le_pow_right (by decide) (by omega)
  cases o <;> simp only [pqCodStatic, Bool.false_eq_true, decide_eq_true_eq] at h
  · exact ⟨trivial, ReductionDsl.bits_le_of_lt (Nat.lt_of_lt_of_le (x : UInt32).toBitVec.isLt (hp 32 (by decide))) hw1⟩
  · exact ⟨trivial, ReductionDsl.bits_le_of_lt (Nat.lt_of_lt_of_le (x : BitVec 8).isLt (hp 8 (by decide))) hw1⟩
  · exact ⟨trivial, ReductionDsl.bits_le_of_lt (Nat.lt_of_lt_of_le (x : BitVec 32).isLt (hp 32 (by decide))) hw1⟩
  · exact ⟨trivial, ReductionDsl.bits_le_of_lt (Nat.lt_of_lt_of_le (x : BitVec 64).isLt (hp 64 le_rfl)) hw1⟩
  · exact ⟨trivial, ReductionDsl.bits_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (x : Fin _).isLt h) (hp 64 le_rfl)) hw1⟩

theorem pqAnyB_sound {w : ℕ} (hw : 64 ≤ w) : QaSound (O := pqAtomicOps) w pqAnyB := fun o x h => by
  simp only [pqAnyB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact natsCall_of_natSafe w o x h
  · exact pqCodStatic_calls hw o x h

theorem encode_uint8_length_ge : ∀ x : List UInt8,
    x.length ≤
      (@MainSecurity.BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) x).length
  | [] => by simp [MainSecurity.BitCodec.encode]
  | _ :: l => by
    have := encode_uint8_length_ge l
    simp only [MainSecurity.BitCodec.encode, MainSecurity.instBitCodecList.encodeList,
      List.length_cons, List.length_append] at this ⊢; omega

theorem pb_len_lt {w : ℕ} (k : ℕ+) (x : (PB (ℓ := 0) (Pt := Empty) k).denote)
    (h : ValFitsW w (sEnc (S := pqAtomicSig)) (PB (ℓ := 0) (Pt := Empty) k) x) :
    (x : List UInt8).length < 2 ^ w :=
  Nat.lt_of_le_of_lt (encode_uint8_length_ge x) h

theorem pqLenB_sound {w : ℕ} (hw : 1 ≤ w) :
    QlSound (O := pqAtomicOps) w (sEnc (S := pqAtomicSig)) pqLenB := fun o x h hx => by
  cases o <;> simp only [pqLenB, Bool.false_eq_true] at h
  exact ⟨trivial, ReductionDsl.bits_le_of_lt (pb_len_lt _ x hx) hw⟩

theorem pq_compIteChkR_sitesOK {w : ℕ} (hw : 64 ≤ w) {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (hρ : EnvFitsW w sEnc ρ)
    (hf : compFitsW w sEnc A cm ρ) (hb : compOpsB (opBlobB 2) cm = true)
    (hi : compIteChkR pqAnyB pqLenB cm = true) :
    SitesOK A (fun e ρ => ExprCalls (NatsCallG w) e ρ) cm ρ :=
  compIteChkR_sitesOK hw (pqAnyB_sound hw) (pqLenB_sound (by omega)) (opBlobB 2)
    (Computational.Proofs.WordRAM.Compile.PqFitsSites.pq_opsNoList_blob 2) A cm ρ hρ hf hb hi

end PqR

end Computational.Proofs.WordRAM.Compile.PqIteNatSafe
