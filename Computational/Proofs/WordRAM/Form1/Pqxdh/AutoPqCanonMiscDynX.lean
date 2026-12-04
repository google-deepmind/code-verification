/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (shared `dynX` / `layEnc` helpers for `PqCanonAuth{Cpa,Shcr}DynX*`)
public import Computational.Proofs.WordRAM.Compile.DynSites
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqAnsBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Shared `dynX` Combinators & `layEnc` Byte-Length Extractors (`AutoPqCanonMiscDynX`)

Untrusted proof-compression helpers shared across `PqCanonAuthCpaDynX` and
`PqCanonAuthShcrDynX*`:
1. Polymorphic `csSup` / `loopX` / `foldrX` / `exprWork_eq_zero_of_opsB` / `exprCalls_refl`.
2. Polymorphic `dynX` structural combinators (`ret`, `bind`, `bind_ret`, `let`, `ite`, `caseOpt`,
   `caseSum`, `query`, `iter`, `foldM`, `findM`, `anyM`, `compRename`, `shadowArmC`,
   `shadowBindC`, `shadowBind2C`, `dispatchAuthQ`).
3. Layout-level byte-length extractors for `layEnc sEnc L y` (`pbLay`, `kemKeyGen`, `kemEncaps`,
   `kemDecaps`, `deriveMsgKeys`, `spqrInitSend`, `spqrInitRecv`, `aeadDec`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX

open OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var foldML iterM pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shPostRen shPreRen shadowArmC shadowBind2C shadowBindC swapShadowRen)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pbLay_layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length pbLay)

/-! ## 1. `csSup` / `loopX` / `foldrX` / `exprWork` / `ExprCalls` -/

theorem csSup_image_le_const {α : Type} {S : Set α} {f : α → Nat} {c : Nat}
    (hf : ∀ x ∈ S, f x ≤ c) : sSup (f '' S) ≤ c := by
  by_cases hne : (f '' S).Nonempty
  · exact csSup_le hne fun _ ⟨x, hx, hfx⟩ => hfx ▸ hf x hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le c

theorem csSup_set_le_const {S : Set Nat} {c : Nat} (h : ∀ v ∈ S, v ≤ c) : sSup S ≤ c := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le c

theorem loopX_eq_zero {α : Type} (K : Nat) (xs : List α) (f : α → Nat) (hf : ∀ a, f a = 0) :
    loopX K xs f = 0 := by
  unfold loopX; induction xs.take K with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons, hf a, ih]

theorem loopX_le_mul {α : Type} (K : Nat) (xs : List α) (f : α → Nat) (M : Nat)
    (hf : ∀ x ∈ xs.take K, f x ≤ M) : loopX K xs f ≤ K * M := by
  change ((xs.take K).map f).sum ≤ K * M
  calc ((xs.take K).map f).sum
      ≤ ((xs.take K).map (fun _ => M)).sum := List.sum_le_sum hf
    _ = (xs.take K).length * M := by simp [List.map_const']
    _ ≤ K * M := Nat.mul_le_mul_right M (List.length_take_le K xs)

theorem loopX_le_mul_const {α : Type} (K : Nat) (xs : List α) (f : α → Nat) (C : Nat)
    (hf : ∀ x ∈ xs, f x ≤ C) : loopX K xs f ≤ min K xs.length * C := by
  change ((xs.take K).map f).sum ≤ min K xs.length * C
  calc ((xs.take K).map f).sum
      ≤ ((xs.take K).map (fun _ => C)).sum :=
        List.sum_le_sum fun x hx => hf x (List.mem_of_mem_take hx)
    _ = (xs.take K).length * C := by simp [List.map_const']
    _ = min K xs.length * C := by rw [List.length_take, Nat.min_comm]

theorem workFoldrX_eq_zero {α β : Type} (step : α → β → β) (cost : α → β → Nat)
    (xs : List α) (z : β) (hc : ∀ a b, cost a b = 0) : foldrX step cost xs z = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [foldrX, hc, ih]

theorem exprWork_eq_zero_of_opsB {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprOpsB (fun _ => false) e = true → ∀ ρ : Env Γ, exprWork opX e ρ = 0 := by
  intro Γ t e h ρ
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => simp [exprOpsB] at h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h ρ
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprWork, iha h.1 ρ, ihb h.2 ρ]
  | letE x _ ihx ihb =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprWork, ihx h.1 ρ, ihb h.2 (.cons (x.eval ρ) ρ)]
  | ite _ _ _ ihc iha ihb =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprWork, ihc h.1 ρ, iha h.2.1 ρ, ihb h.2.2 ρ, Nat.max_self]
  | caseOpt e _ _ ihe ihn ihs =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprWork, ihe h.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact ihn h.2.1 ρ
      | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e _ _ ihe ihl ihr =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprWork, ihe h.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl a => exact ihl h.2.1 (.cons a ρ)
      | inr b => exact ihr h.2.2 (.cons b ρ)
  | findB K _ _ ihl ihq | anyB K _ _ ihl ihq | mapB K _ _ ihl ihq =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprWork, ihl h.1 ρ, Nat.zero_add]
      exact loopX_eq_zero K _ _ fun x => ihq h.2 (.cons x ρ)
  | foldrB K _ _ _ ihl ihz ihf =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprWork, ihl h.1 ρ, ihz h.2.1 ρ, Nat.zero_add]
      exact workFoldrX_eq_zero _ _ _ _ fun x acc => ihf h.2.2 (.cons x (.cons acc ρ))
  | tset _ _ _ ihm ihi iha =>
      simp only [exprOpsB, Bool.and_eq_true] at h
      simp only [exprWork, ihm h.1 ρ, ihi h.2.1 ρ, iha h.2.2 ρ]

theorem foldrAll_true {α β : Type} (f : α → β → β) (P : α → β → Prop)
    (hP : ∀ x acc, P x acc) : ∀ (xs : List α) (z : β),
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll f P xs z
  | [], _ => trivial
  | _ :: xs, z => ⟨hP _ _, foldrAll_true f P hP xs z⟩

theorem exprCalls_refl {S₀ : Sig} {O : Ops S₀} (opX : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls (fun o x => opX o x ≤ opX o x) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ a, ρ => ⟨exprCalls_refl opX a ρ, le_rfl⟩
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCalls_refl opX a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      ⟨exprCalls_refl opX a ρ, exprCalls_refl opX b ρ⟩
  | _, _, .letE a b, ρ => ⟨exprCalls_refl opX a ρ, exprCalls_refl opX b (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
      ⟨exprCalls_refl opX c ρ, exprCalls_refl opX a ρ, exprCalls_refl opX b ρ⟩
  | _, _, .caseOpt e n s, ρ => by
      refine ⟨exprCalls_refl opX e ρ, ?_⟩
      cases e.eval ρ with
      | none => exact exprCalls_refl opX n ρ
      | some v => exact exprCalls_refl opX s (.cons v ρ)
  | _, _, .caseSum e l r, ρ => by
      refine ⟨exprCalls_refl opX e ρ, ?_⟩
      cases e.eval ρ with
      | inl a => exact exprCalls_refl opX l (.cons a ρ)
      | inr b => exact exprCalls_refl opX r (.cons b ρ)
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ =>
      ⟨exprCalls_refl opX l ρ, fun x _ => exprCalls_refl opX q (.cons x ρ)⟩
  | _, _, .foldrB K l z f, ρ =>
      ⟨exprCalls_refl opX l ρ, exprCalls_refl opX z ρ,
       foldrAll_true _ _ (fun x acc => exprCalls_refl opX f (.cons x (.cons acc ρ)))
         ((l.eval ρ).take K) (z.eval ρ)⟩

/-! ## 2. Polymorphic `dynX` Combinators -/

section GenericDynX

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {A : AnsPred I} {W : SiteD O I}

theorem dynX_ret_le {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ) {M : Nat}
    (he : exprWork W.f e ρ ≤ M) : dynX A W (.ret e) ρ ≤ M := he

theorem dynX_bind_le {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {ρ : Env Γ} {m n : Nat} (hc : dynX A W c ρ ≤ m)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ n) :
    dynX A W (.bind c k) ρ ≤ m + n :=
  Nat.add_le_add hc (csSup_image_le_const hk)

theorem dynX_bind_zero_tail {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) b} {ρ : Env Γ} {m : Nat} (hc : dynX A W c ρ ≤ m)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ 0) :
    dynX A W (.bind c k) ρ ≤ m := by
  simpa only [Nat.add_zero] using dynX_bind_le hc hk

theorem dynX_bind_ret_le {Γ : List (Ty S)} {a b : Ty S} {e : Expr O Γ a} {k : Comp O I (a :: Γ) b}
    {ρ : Env Γ} {m n : Nat} (he : exprWork W.f e ρ ≤ m)
    (hk : dynX A W k (.cons (e.eval ρ) ρ) ≤ n) :
    dynX A W (.bind (.ret e) k) ρ ≤ m + n :=
  dynX_bind_le he fun _ hx => by cases mem_gsupp_pure hx; exact hk

theorem dynX_bind_ret_zero {Γ : List (Ty S)} {a b : Ty S} {e : Expr O Γ a} {k : Comp O I (a :: Γ) b}
    {ρ : Env Γ} {n : Nat} (he : exprWork W.f e ρ ≤ 0) (hk : dynX A W k (.cons (e.eval ρ) ρ) ≤ n) :
    dynX A W (.bind (.ret e) k) ρ ≤ n := by
  simpa only [Nat.zero_add] using dynX_bind_ret_le he hk

theorem dynX_let_free {Γ : List (Ty S)} {a b : Ty S} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b)
    (ρ : Env Γ) {M : Nat} (he : exprWork W.f e ρ = 0)
    (hk : ∀ x : a.denote, dynX A W k (.cons x ρ) ≤ M) :
    dynX A W (.bind (.ret e) k) ρ ≤ M :=
  dynX_bind_ret_zero (Nat.le_of_eq he) (hk (e.eval ρ))

theorem dynX_let_set {Γ : List (Ty S)} {a b : Ty S} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b)
    (ρ : Env Γ) (v : a.denote) (hv : e.eval ρ = v) {M : Nat} (he : exprWork W.f e ρ = 0)
    (hk : dynX A W k (.cons v ρ) ≤ M) : dynX A W (.bind (.ret e) k) ρ ≤ M := by
  rw [← hv] at hk; exact dynX_bind_ret_zero (Nat.le_of_eq he) hk

theorem dynX_let_le_free {Γ : List (Ty S)} {a b : Ty S} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b)
    (ρ : Env Γ) {M₀ M₁ : Nat} (he : exprWork W.f e ρ ≤ M₀)
    (hk : ∀ x : a.denote, dynX A W k (.cons x ρ) ≤ M₁) :
    dynX A W (.bind (.ret e) k) ρ ≤ M₀ + M₁ :=
  dynX_bind_ret_le he (hk (e.eval ρ))

theorem dynX_let_le_set {Γ : List (Ty S)} {a b : Ty S} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b)
    (ρ : Env Γ) (v : a.denote) (hv : e.eval ρ = v) {M₀ M₁ : Nat} (he : exprWork W.f e ρ ≤ M₀)
    (hk : dynX A W k (.cons v ρ) ≤ M₁) : dynX A W (.bind (.ret e) k) ρ ≤ M₀ + M₁ := by
  rw [← hv] at hk; exact dynX_bind_ret_le he hk

theorem dynX_ite_le {Γ : List (Ty S)} {t : Ty S} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {ρ : Env Γ} {m n : Nat} (hb : exprWork W.f b ρ ≤ m)
    (hc : b.eval ρ = true → dynX A W c ρ ≤ n) (hd : b.eval ρ = false → dynX A W d ρ ≤ n) :
    dynX A W (.ite b c d) ρ ≤ m + n := by
  change exprWork W.f b ρ + (if b.eval ρ then dynX A W c ρ else dynX A W d ρ) ≤ m + n
  cases h : b.eval ρ with
  | true => exact Nat.add_le_add hb (hc h)
  | false => exact Nat.add_le_add hb (hd h)

theorem dynX_caseOpt_le {Γ : List (Ty S)} {a t : Ty S} {e : Expr O Γ (.opt a)} {c : Comp O I Γ t}
    {k : Comp O I (a :: Γ) t} {ρ : Env Γ} {m n : Nat} (he : exprWork W.f e ρ ≤ m)
    (hn : e.eval ρ = none → dynX A W c ρ ≤ n)
    (hs : ∀ v, e.eval ρ = some v → dynX A W k (.cons v ρ) ≤ n) :
    dynX A W (.caseOpt e c k) ρ ≤ m + n := by
  change exprWork W.f e ρ + Option.elim (e.eval ρ) (dynX A W c ρ) (fun v => dynX A W k (.cons v ρ)) ≤ m + n
  cases h : e.eval ρ with
  | none => exact Nat.add_le_add he (hn h)
  | some v => exact Nat.add_le_add he (hs v h)

theorem dynX_caseSum_le {Γ : List (Ty S)} {a b t : Ty S} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ} {m n : Nat}
    (he : exprWork W.f e ρ ≤ m) (hl : ∀ v, e.eval ρ = .inl v → dynX A W l (.cons v ρ) ≤ n)
    (hr : ∀ v, e.eval ρ = .inr v → dynX A W r (.cons v ρ) ≤ n) :
    dynX A W (.caseSum e l r) ρ ≤ m + n := by
  change exprWork W.f e ρ +
    Sum.elim (fun v => dynX A W l (.cons v ρ)) (fun v => dynX A W r (.cons v ρ)) (e.eval ρ) ≤ m + n
  cases h : e.eval ρ with
  | inl v => exact Nat.add_le_add he (hl v h)
  | inr v => exact Nat.add_le_add he (hr v h)

theorem dynX_caseSum_zero {Γ : List (Ty S)} {a b t : Ty S} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ} {n : Nat}
    (he : exprWork W.f e ρ ≤ 0) (hl : ∀ v, e.eval ρ = .inl v → dynX A W l (.cons v ρ) ≤ n)
    (hr : ∀ v, e.eval ρ = .inr v → dynX A W r (.cons v ρ) ≤ n) :
    dynX A W (.caseSum e l r) ρ ≤ n := by
  simpa only [Nat.zero_add] using dynX_caseSum_le he hl hr

theorem dynX_caseSum_inl {Γ : List (Ty S)} {a b t : Ty S} (e : Expr O Γ (.sum a b))
    (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t) (ρ : Env Γ) {x : a.denote}
    (he : e.eval ρ = .inl x) (hew : exprWork W.f e ρ = 0) :
    dynX A W (.caseSum e l r) ρ = dynX A W l (.cons x ρ) := by
  simp only [dynX, hew, he, Sum.elim_inl, Nat.zero_add]

theorem dynX_caseSum_inr {Γ : List (Ty S)} {a b t : Ty S} (e : Expr O Γ (.sum a b))
    (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t) (ρ : Env Γ) {y : b.denote}
    (he : e.eval ρ = .inr y) (hew : exprWork W.f e ρ = 0) :
    dynX A W (.caseSum e l r) ρ = dynX A W r (.cons y ρ) := by
  simp only [dynX, hew, he, Sum.elim_inr, Nat.zero_add]

theorem dynX_query_le {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (ρ : Env Γ)
    {Me Mq : Nat} (he : exprWork W.f e ρ ≤ Me) (hq : W.q g (e.eval ρ) ≤ Mq) :
    dynX A W (.query g e) ρ ≤ Me + Mq :=
  Nat.add_le_add he hq

theorem dynX_iter_le {Γ : List (Ty S)} {a : Ty S} {K : Nat} {e : Expr O Γ a}
    {body : Comp O I (a :: Γ) a} {ρ : Env Γ} {m c : Nat} (he : exprWork W.f e ρ ≤ m)
    (hbody : ∀ k < K, ∀ x ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      dynX A W body (.cons x ρ) ≤ c) :
    dynX A W (.iter K e body) ρ ≤ m + K * c := by
  change exprWork W.f e ρ + K * sSup _ ≤ m + K * c
  refine Nat.add_le_add he (Nat.mul_le_mul_left K (csSup_set_le_const ?_))
  rintro _ ⟨k, hk, x, hx, rfl⟩; exact hbody k hk x hx

theorem dynX_foldM_le {Γ : List (Ty S)} {a b : Ty S} (K : Nat) (l : Expr O Γ (.list a))
    (z : Expr O Γ b) (f : Comp O I (a :: b :: Γ) b) (ρ : Env Γ) {Ml Mz Mf : Nat}
    (hl : exprWork W.f l ρ ≤ Ml) (hz : exprWork W.f z ρ ≤ Mz)
    (hf : ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
        (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
      dynX A W f (.cons x (.cons acc ρ)) ≤ Mf) :
    dynX A W (.foldM K l z f) ρ ≤ Ml + Mz + K * Mf := by
  simp only [dynX]
  refine Nat.add_le_add (Nat.add_le_add hl hz) (Nat.mul_le_mul_left K (csSup_set_le_const ?_))
  rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩; exact hf k hk x hx acc ha

theorem dynX_foldM_zero {Γ : List (Ty S)} {a b : Ty S} {K : Nat} {l : Expr O Γ (.list a)}
    {z : Expr O Γ b} {f : Comp O I (a :: b :: Γ) b} {ρ : Env Γ}
    (hl : exprWork W.f l ρ = 0) (hz : exprWork W.f z ρ = 0)
    (hf : ∀ x acc, dynX A W f (.cons x (.cons acc ρ)) = 0) :
    dynX A W (.foldM K l z f) ρ = 0 :=
  Nat.eq_zero_of_le_zero <| by
    have h := dynX_foldM_le (A := A) (W := W) K l z f ρ (le_of_eq hl) (le_of_eq hz)
      (fun _ _ x _ acc _ => (hf x acc).le)
    omega

theorem dynX_findM_le_take {Γ : List (Ty S)} {a : Ty S} (K : Nat) (l : Expr O Γ (.list a))
    (p : Comp O I (a :: Γ) .bool) (ρ : Env Γ) {Ml Mp : Nat} (hl : exprWork W.f l ρ ≤ Ml)
    (hp : ∀ x ∈ (l.eval ρ).take K, dynX A W p (.cons x ρ) ≤ Mp) :
    dynX A W (.findM K l p) ρ ≤ Ml + K * Mp :=
  Nat.add_le_add hl (loopX_le_mul K (l.eval ρ) _ Mp hp)

theorem dynX_anyM_le_take {Γ : List (Ty S)} {a : Ty S} (K : Nat) (l : Expr O Γ (.list a))
    (p : Comp O I (a :: Γ) .bool) (ρ : Env Γ) {Ml Mp : Nat} (hl : exprWork W.f l ρ ≤ Ml)
    (hp : ∀ x ∈ (l.eval ρ).take K, dynX A W p (.cons x ρ) ≤ Mp) :
    dynX A W (.anyM K l p) ρ ≤ Ml + K * Mp :=
  Nat.add_le_add hl (loopX_le_mul K (l.eval ρ) _ Mp hp)

theorem dynX_findM_le_min {Γ : List (Ty S)} {a : Ty S} {K : Nat} {l : Expr O Γ (.list a)}
    {p : Comp O I (a :: Γ) .bool} {ρ : Env Γ} {m c : Nat} (hl : exprWork W.f l ρ ≤ m)
    (hp : ∀ x ∈ l.eval ρ, dynX A W p (.cons x ρ) ≤ c) :
    dynX A W (.findM K l p) ρ ≤ m + min K (l.eval ρ).length * c :=
  Nat.add_le_add hl (loopX_le_mul_const K (l.eval ρ) _ c hp)

theorem dynX_anyM_le_min {Γ : List (Ty S)} {a : Ty S} {K : Nat} {l : Expr O Γ (.list a)}
    {p : Comp O I (a :: Γ) .bool} {ρ : Env Γ} {m c : Nat} (hl : exprWork W.f l ρ ≤ m)
    (hp : ∀ x ∈ l.eval ρ, dynX A W p (.cons x ρ) ≤ c) :
    dynX A W (.anyM K l p) ρ ≤ m + min K (l.eval ρ).length * c :=
  Nat.add_le_add hl (loopX_le_mul_const K (l.eval ρ) _ c hp)

private theorem env_ext_eq {S₀ : Sig} :
    ∀ {Γ : List (Ty S₀)} {ρ₁ ρ₂ : Env Γ}, (∀ {a} (v : Var Γ a), ρ₁.get v = ρ₂.get v) → ρ₁ = ρ₂
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons _ _, .cons _ _, h => congrArg₂ Env.cons (h .zero) (env_ext_eq fun v => h (.succ v))

theorem dynX_compRename_of_get {Γ Δ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    dynX A W (compRename ξ cm) ρ' = dynX A W cm ρ := by
  rw [AutoPqCanonMiscRen.dynX_compRename A W ξ cm ρ',
    env_ext_eq (fun v => (AutoPqCanonMiscRen.envReindex_get ξ ρ' v).trans (hρ v))]

theorem dynX_shadowArmC_le {a σR sh r : Ty S} {Γ : List (Ty S)}
    (arm : Comp O I (a :: σR :: Γ) (.prod r σR)) (va : a.denote) (s : (Ty.prod σR sh).denote)
    (ρ : Env Γ) {M : Nat} (harm : dynX A W arm (.cons va (.cons s.1 ρ)) ≤ M) :
    dynX A W (shadowArmC arm) (.cons va (.cons s ρ)) ≤ M := by
  dsimp only [shadowArmC]
  refine dynX_bind_ret_zero le_rfl (dynX_bind_zero_tail ?_ (fun _ _ => le_rfl))
  rw [dynX_compRename_of_get arm swapShadowRen (.cons va (.cons s.1 ρ)) _
    (fun v => by cases v with | zero => rfl | succ u => cases u <;> rfl)]
  exact harm

theorem dynX_shadowBindC_le {a σR sh t r : Ty S} {Γ : List (Ty S)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp O I (t :: a :: σR :: Γ) (.prod r σR))
    (va : a.denote) (s : (Ty.prod σR sh).denote) (ρ : Env Γ) {M₁ M₂ : Nat}
    (hpre : dynX A W pre (.cons va (.cons s.1 (.cons s.2 ρ))) ≤ M₁)
    (hpost : ∀ p ∈ gsupp I A (wireEval pre (.cons va (.cons s.1 (.cons s.2 ρ)))),
      dynX A W post (.cons p.1 (.cons va (.cons s.1 ρ))) ≤ M₂) :
    dynX A W (shadowBindC pre post) (.cons va (.cons s ρ)) ≤ M₁ + M₂ := by
  dsimp only [shadowBindC]
  refine dynX_bind_ret_zero le_rfl (dynX_bind_ret_zero le_rfl (dynX_bind_le ?_ fun p hp => ?_))
  · rw [dynX_compRename_of_get pre shPreRen (.cons va (.cons s.1 (.cons s.2 ρ))) _
      (fun v => by cases v with | zero => rfl | succ u => cases u with | zero => rfl | succ u2 => cases u2 <;> rfl)]
    exact hpre
  · rw [wireEval_rename pre shPreRen (.cons va (.cons s.1 (.cons s.2 ρ))) _
      (fun v => by cases v with | zero => rfl | succ u => cases u with | zero => rfl | succ u2 => cases u2 <;> rfl)] at hp
    refine dynX_bind_zero_tail (dynX_bind_ret_zero le_rfl ?_) (fun _ _ => le_rfl)
    rw [dynX_compRename_of_get post shPostRen (.cons p.1 (.cons va (.cons s.1 ρ))) _
      (fun v => by cases v with | zero => rfl | succ u => cases u with | zero => rfl | succ u2 => cases u2 <;> rfl)]
    exact hpost p hp

theorem dynX_shadowBind2C_le {a σR sh t r₁ r : Ty S} {Γ : List (Ty S)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp O I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR))
    (va : a.denote) (s : (Ty.prod σR sh).denote) (ρ : Env Γ) {M₁ M₂ M₃ : Nat}
    (hpre : dynX A W pre (.cons va (.cons s.1 (.cons s.2 ρ))) ≤ M₁)
    (hpost1 : ∀ p ∈ gsupp I A (wireEval pre (.cons va (.cons s.1 (.cons s.2 ρ)))),
      dynX A W post1 (.cons p.1 (.cons va (.cons s.1 ρ))) ≤ M₂)
    (hpost2 : ∀ p ∈ gsupp I A (wireEval pre (.cons va (.cons s.1 (.cons s.2 ρ)))),
      ∀ u ∈ gsupp I A (wireEval post1 (.cons p.1 (.cons va (.cons s.1 ρ)))),
        dynX A W post2 (.cons u (.cons va (.cons s.1 ρ))) ≤ M₃) :
    dynX A W (shadowBind2C pre post1 post2) (.cons va (.cons s ρ)) ≤ M₁ + M₂ + M₃ := by
  dsimp only [shadowBind2C]
  refine (dynX_bind_ret_zero le_rfl (dynX_bind_ret_zero le_rfl
    (dynX_bind_le (m := M₁) (n := M₂ + M₃) ?_ fun p hp => ?_))).trans (by omega)
  · rw [dynX_compRename_of_get pre shPreRen (.cons va (.cons s.1 (.cons s.2 ρ))) _
      (fun v => by cases v with | zero => rfl | succ u => cases u with | zero => rfl | succ u2 => cases u2 <;> rfl)]
    exact hpre
  · rw [wireEval_rename pre shPreRen (.cons va (.cons s.1 (.cons s.2 ρ))) _
      (fun v => by cases v with | zero => rfl | succ u => cases u with | zero => rfl | succ u2 => cases u2 <;> rfl)] at hp
    refine dynX_bind_zero_tail (dynX_bind_le (dynX_bind_ret_zero le_rfl ?_) fun u hu => ?_) (fun _ _ => le_rfl)
    · rw [dynX_compRename_of_get post1 shPostRen (.cons p.1 (.cons va (.cons s.1 ρ))) _
        (fun v => by cases v with | zero => rfl | succ v1 => cases v1 with | zero => rfl | succ v2 => cases v2 <;> rfl)]
      exact hpost1 p hp
    · obtain ⟨_, hp0, hu'⟩ := mem_gsupp_bind hu; obtain rfl := mem_gsupp_pure hp0
      rw [wireEval_rename post1 shPostRen (.cons p.1 (.cons va (.cons s.1 ρ))) _
        (fun v => by cases v with | zero => rfl | succ v1 => cases v1 with | zero => rfl | succ v2 => cases v2 <;> rfl)] at hu'
      rw [dynX_compRename_of_get post2 shPostRen (.cons u (.cons va (.cons s.1 ρ))) _
        (fun v => by cases v with | zero => rfl | succ v1 => cases v1 with | zero => rfl | succ v2 => cases v2 <;> rfl)]
      exact hpost2 p hp u hu'

end GenericDynX

theorem dynX_dispatchAuthQ_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {W : SiteD pqAtomicOps I} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (armInitPrin   : Comp pqAtomicOps I (.nat :: Γ) out)
    (armCorrupt    : Comp pqAtomicOps I (.nat :: Γ) out)
    (armGenSpk     : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (armGenOpk     : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk    : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armSendNoOpk  : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armRecvOpk    : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRecvNoOpk  : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRo         : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (armRoRoot     : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh   : Comp pqAtomicOps I (.unit :: Γ) out)
    (armRegister   : Comp pqAtomicOps I (PB 32 :: Γ) out)
    (ρ : Env Γ) (hqE : exprWork W.f qE ρ = 0) :
    dynX (I := I) A W
      (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk
        armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) ρ =
    match qE.eval ρ with
    | .inl u => dynX A W armInitPrin (.cons u ρ)
    | .inr (.inl u) => dynX A W armCorrupt (.cons u ρ)
    | .inr (.inr (.inl x)) => dynX A W armGenSpk (.cons x ρ)
    | .inr (.inr (.inr (.inl x))) => dynX A W armGenOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inl x)))) => dynX A W armSendOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => dynX A W armSendNoOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => dynX A W armRecvOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => dynX A W armRecvNoOpk (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => dynX A W armRo (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => dynX A W armRoRoot (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => dynX A W armRevealDh (.cons x ρ)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => dynX A W armRegister (.cons x ρ) := by
  dsimp only [dispatchAuthQ]
  rcases hq : qE.eval ρ with u | u | x | x | x | x | x | x | x | x | x | x
  · exact dynX_caseSum_inl qE _ _ ρ hq hqE
  all_goals
    rw [dynX_caseSum_inr qE _ _ ρ hq hqE]
    repeat (rw [dynX_caseSum_inr .v0 _ _ _ rfl rfl])
    try rw [dynX_caseSum_inl .v0 _ _ _ rfl rfl]
    exact dynX_compRename_of_get _ _ (.cons _ ρ) _ (fun v => by cases v <;> rfl)

/-! ## 3. Shared `layEnc sEnc` Byte-Length Extractors -/

theorem bytes_len_of_pbLay {m : ℕ+} {bs : Bytes} {C : Nat}
    (h : (layEnc sEnc (pbLay (ℓ := 0) (Pt := Empty) m) bs).length ≤ C) : bs.length ≤ C / 9 := by
  have h1 : (layEnc sEnc (pbLay (ℓ := 0) (Pt := Empty) m) bs).length = 9 * bs.length + 1 := by
    rw [show sEnc = aEnc 0 Empty from rfl, pbLay_layEnc m bs, bytes_encode_length bs]
  omega

theorem layEnc_prod_len {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {t₁ t₂ : Ty S} (L₁ : Lay t₁) (L₂ : Lay t₂) (v : t₁.denote × t₂.denote) :
    (layEnc enc (.prod L₁ L₂) v).length = (layEnc enc L₁ v.1).length + (layEnc enc L₂ v.2).length := by
  simp only [layEnc, List.length_append]

theorem layEnc_opt_some_len {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (L : Lay t) (v : t.denote) :
    (layEnc enc (.opt L) (some v)).length = 1 + (layEnc enc L v).length := by
  simp only [layEnc, List.length_cons]; omega

theorem layEnc_pair_pb_len {m₁ m₂ : ℕ+} {y : Bytes × Bytes} {C : Nat}
    (h : (layEnc sEnc (.prod (pbLay (ℓ := 0) (Pt := Empty) m₁)
      (pbLay (ℓ := 0) (Pt := Empty) m₂)) y).length ≤ C) :
    y.1.length ≤ C / 9 ∧ y.2.length ≤ C / 9 := by
  rw [layEnc_prod_len] at h
  exact ⟨bytes_len_of_pbLay (m := m₁) (by omega), bytes_len_of_pbLay (m := m₂) (by omega)⟩

theorem layEnc_opt_pair_pb_len {m₁ m₂ : ℕ+} {y : Bytes × Bytes} {C : Nat}
    (h : (layEnc sEnc (.opt (.prod (pbLay (ℓ := 0) (Pt := Empty) m₁)
      (pbLay (ℓ := 0) (Pt := Empty) m₂))) (some y)).length ≤ C) :
    y.1.length ≤ C / 9 ∧ y.2.length ≤ C / 9 := by
  rw [layEnc_opt_some_len] at h; exact layEnc_pair_pb_len (m₁ := m₁) (m₂ := m₂) (by omega)

theorem layEnc_opt_pb_len {m : ℕ+} {y : Bytes} {C : Nat}
    (h : (layEnc sEnc (.opt (pbLay (ℓ := 0) (Pt := Empty) m)) (some y)).length ≤ C) :
    y.length ≤ C / 9 := by
  rw [layEnc_opt_some_len] at h; exact bytes_len_of_pbLay (m := m) (by omega)

theorem layEnc_triple_pb_sum_len {m₁ m₂ m₃ : ℕ+} {y : Bytes × Bytes × Bytes} {C : Nat}
    (h : (layEnc sEnc (.prod (pbLay (ℓ := 0) (Pt := Empty) m₁)
      (.prod (pbLay (ℓ := 0) (Pt := Empty) m₂) (pbLay (ℓ := 0) (Pt := Empty) m₃))) y).length ≤ C) :
    y.1.length + y.2.1.length + y.2.2.length ≤ C / 9 := by
  rw [layEnc_prod_len, layEnc_prod_len] at h
  have h1 : (layEnc sEnc (pbLay (ℓ := 0) (Pt := Empty) m₁) y.1).length = 9 * y.1.length + 1 := by
    rw [show sEnc = aEnc 0 Empty from rfl, pbLay_layEnc, bytes_encode_length]
  have h2 : (layEnc sEnc (pbLay (ℓ := 0) (Pt := Empty) m₂) y.2.1).length = 9 * y.2.1.length + 1 := by
    rw [show sEnc = aEnc 0 Empty from rfl, pbLay_layEnc, bytes_encode_length]
  have h3 : (layEnc sEnc (pbLay (ℓ := 0) (Pt := Empty) m₃) y.2.2).length = 9 * y.2.2.length + 1 := by
    rw [show sEnc = aEnc 0 Empty from rfl, pbLay_layEnc, bytes_encode_length]
  omega

theorem layEnc_spqrInitSend_len {p c : ℕ+} {y : Bytes × Option Bytes × Bytes} {C : Nat}
    (h : (layEnc sEnc (.opt (.prod (pbLay (ℓ := 0) (Pt := Empty) p)
      (.prod (.opt (pbLay (ℓ := 0) (Pt := Empty) 32))
        (pbLay (ℓ := 0) (Pt := Empty) c)))) (some y)).length ≤ C) :
    Option.elim y.2.1 0 List.length ≤ C / 9 ∧ y.2.2.length ≤ C / 9 := by
  rw [layEnc_opt_some_len, layEnc_prod_len, layEnc_prod_len] at h
  refine ⟨?_, bytes_len_of_pbLay (m := c) (by omega)⟩
  rcases h2 : y.2.1 with _ | b
  · exact Nat.zero_le _
  · rw [h2, layEnc_opt_some_len] at h; exact bytes_len_of_pbLay (m := 32) (by omega)

theorem layEnc_spqrInitRecv_len {p : ℕ+} {y : Bytes × Option Bytes} {C : Nat}
    (h : (layEnc sEnc (.opt (.prod (pbLay (ℓ := 0) (Pt := Empty) p)
      (.opt (pbLay (ℓ := 0) (Pt := Empty) 32)))) (some y)).length ≤ C) :
    Option.elim y.2 0 List.length ≤ C / 9 := by
  rw [layEnc_opt_some_len, layEnc_prod_len] at h
  rcases h2 : y.2 with _ | b
  · exact Nat.zero_le _
  · rw [h2, layEnc_opt_some_len] at h; exact bytes_len_of_pbLay (m := 32) (by omega)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX
