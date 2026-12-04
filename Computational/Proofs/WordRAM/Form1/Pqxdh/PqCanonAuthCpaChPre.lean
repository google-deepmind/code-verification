/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# `Auth.cpa` Stage-1 challenge fact `chPre` (`PqCanonAuthCpaChPre`)

**Not trusted.** Untrusted proofs only.

Proves the Stage-1 challenge plaintext-length fact `cpaChOK n` (`9 * |m0| ≤ n ∧ 9 * |m1| ≤ n`) for
`Auth.cpa`'s `handlePre` phase, **completely generic** in:
* the target fuel bundle `F : AuthKindFuels`;
* the query rewriter `fQ` (so `canonAuthPrimC W` is an instant specialization for any `W`);
* the sampler re-implementation `f : SampFn pqAuthPrimIface` (so `pqBaseSampFn w hw0` is an instant
  specialization);
* the answer predicate `A : AnsPred (reSampI pqAuthPrimIface f)` (no hardcoded `AuthDomShort`).

The core engine is a lightweight syntactic over-approximation `AllPaths c ρ P` of guarded support
(`allPaths_sound`), which ignores oracle/sampler/loop outputs (`∀ x, P x`) and therefore transports
through `reSampC`, `mapQueryComp`, `compRename`, and `mapComp tl` without expanding `mapComp` or
query-canonicalizer ASTs. Every return in `cpaSendSlotKB` that carries `.inr` pauses with the input
query's original `(m0, m1)`, while the other 10 `AuthQuery` arms return `.inl` unconditionally.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Sig Ty Env Ops Expr Var Comp Iface pqAtomicSig pqAtomicOps PB)
open SignalPqxdh (Setup Bytes AuthQuery authSpec authMaxAdLen authMaxMsgLen QueryBudget
  PreKeyBundleInput PreKeyMsg)
open SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open SignalPqxdh.Security.RAM (authGame)
open _root_.MainSecurity (BitCodec)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre

open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (cpaChOK)
open Computational.Proofs.SignalPqxdh.AtomicLift (TagLift AtomicIface embedTy embedVal projVal
  embedEnv embedVal_projVal mapExpr_eval mapComp compRename exprRename_eval liftRen tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ authSendQAtomicTy authRecvQAtomicTy authQueryAtomicTy roBothAvlTy syncRoBothC
  fixedRoCacheE fixedRootRoCacheE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH
  (cpaSendSlotKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (cpaKindHandlePreC liftAuthPrim1 dropShadow0 shA)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)

/-- The `Auth.cpa` atomic state type `((embedTy cpaStTy × roBothAvlTy) × shA)`. -/
abbrev cpaStateAtomicTy : Ty pqAtomicSig :=
  .prod (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy) roBothAvlTy) shA

/-! ## 1. Oracle/sampler-agnostic over-approximation `AllPaths` -/

section AllPaths

variable {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface S₀ T₀}

/-- Over-approximation of the reachable return values of `c` from environment `ρ`: preserves control
flow (`ret`, `bind`, `ite`, `caseOpt`, `caseSum`) and universally quantifies over every `sample`,
`query`, and loop/monadic combinator output. Independent of answer guards `A`, sampler distributions,
and query semantics. -/
@[expose] def AllPaths {Γ : List (Ty S₀)} {t : Ty S₀} :
    Comp O I Γ t → Env Γ → (t.denote → Prop) → Prop
  | .ret e, ρ, P => P (e.eval ρ)
  | .bind c k, ρ, P => AllPaths c ρ (fun x => AllPaths k (.cons x ρ) P)
  | .ite b c d, ρ, P => if b.eval ρ then AllPaths c ρ P else AllPaths d ρ P
  | .caseOpt e n s, ρ, P => match e.eval ρ with
      | none => AllPaths n ρ P
      | some x => AllPaths s (.cons x ρ) P
  | .caseSum e l r, ρ, P => match e.eval ρ with
      | .inl x => AllPaths l (.cons x ρ) P
      | .inr y => AllPaths r (.cons y ρ) P
  | .sample _ _, _, P => ∀ x, P x
  | .query _ _, _, P => ∀ x, P x
  | .iter _ _ _, _, P => ∀ x, P x
  | .findM _ _ _, _, P => ∀ x, P x
  | .anyM _ _ _, _, P => ∀ x, P x
  | .mapM _ _ _, _, P => ∀ x, P x
  | .consumeFirstM _ _ _ _, _, P => ∀ x, P x
  | .foldM _ _ _ _, _, P => ∀ x, P x

theorem allPaths_mono : {Γ : List (Ty S₀)} → {t : Ty S₀} →
    (c : Comp O I Γ t) → (ρ : Env Γ) → {Q P : t.denote → Prop} →
    (∀ v, Q v → P v) → AllPaths c ρ Q → AllPaths c ρ P
  | _, _, .ret _, _, _, _, hQP, h => hQP _ h
  | _, _, .bind c k, ρ, _, _, hQP, h =>
    allPaths_mono c ρ (fun x hx => allPaths_mono k (.cons x ρ) hQP hx) h
  | _, _, .ite b c d, ρ, _, _, hQP, h => by
    dsimp only [AllPaths] at h ⊢
    cases hb : b.eval ρ
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact allPaths_mono d ρ hQP h
    · simp only [hb, ↓reduceIte] at h ⊢
      exact allPaths_mono c ρ hQP h
  | _, _, .caseOpt e n s, ρ, _, _, hQP, h => by
    dsimp only [AllPaths] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact allPaths_mono n ρ hQP h
    · exact allPaths_mono s (.cons _ ρ) hQP h
  | _, _, .caseSum e l r, ρ, _, _, hQP, h => by
    dsimp only [AllPaths] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact allPaths_mono l (.cons _ ρ) hQP h
    · exact allPaths_mono r (.cons _ ρ) hQP h
  | _, _, .sample _ _, _, _, _, hQP, h => fun v => hQP v (h v)
  | _, _, .query _ _, _, _, _, hQP, h => fun v => hQP v (h v)
  | _, _, .iter _ _ _, _, _, _, hQP, h => fun v => hQP v (h v)
  | _, _, .findM _ _ _, _, _, _, hQP, h => fun v => hQP v (h v)
  | _, _, .anyM _ _ _, _, _, _, hQP, h => fun v => hQP v (h v)
  | _, _, .mapM _ _ _, _, _, _, hQP, h => fun v => hQP v (h v)
  | _, _, .consumeFirstM _ _ _ _, _, _, _, hQP, h => fun v => hQP v (h v)
  | _, _, .foldM _ _ _ _, _, _, _, hQP, h => fun v => hQP v (h v)

theorem allPaths_top : {Γ : List (Ty S₀)} → {t : Ty S₀} →
    (c : Comp O I Γ t) → (ρ : Env Γ) → {P : t.denote → Prop} →
    (∀ v, P v) → AllPaths c ρ P
  | _, _, .ret e, ρ, _, h => h (e.eval ρ)
  | _, _, .bind c k, ρ, _, h => allPaths_top c ρ (fun x => allPaths_top k (.cons x ρ) h)
  | _, _, .ite b c d, ρ, _, h => by
    dsimp only [AllPaths]
    cases b.eval ρ
    · exact allPaths_top d ρ h
    · exact allPaths_top c ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    dsimp only [AllPaths]
    cases e.eval ρ
    · exact allPaths_top n ρ h
    · exact allPaths_top s (.cons _ ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
    dsimp only [AllPaths]
    cases e.eval ρ
    · exact allPaths_top l (.cons _ ρ) h
    · exact allPaths_top r (.cons _ ρ) h
  | _, _, .sample _ _, _, _, h => h
  | _, _, .query _ _, _, _, h => h
  | _, _, .iter _ _ _, _, _, h => h
  | _, _, .findM _ _ _, _, _, h => h
  | _, _, .anyM _ _ _, _, _, h => h
  | _, _, .mapM _ _ _, _, _, h => h
  | _, _, .consumeFirstM _ _ _ _, _, _, h => h
  | _, _, .foldM _ _ _ _, _, _, h => h

theorem allPaths_ret {Γ : List (Ty S₀)} {t : Ty S₀}
    {e : Expr O Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : P (e.eval ρ)) : AllPaths (I := I) (.ret e) ρ P := h

theorem allPaths_bind {Γ : List (Ty S₀)} {t u : Ty S₀}
    {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {P : u.denote → Prop}
    (hc : AllPaths c ρ (fun x => AllPaths k (.cons x ρ) P)) : AllPaths (.bind c k) ρ P := hc

theorem allPaths_bind_ret {Γ : List (Ty S₀)} {t u : Ty S₀}
    {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {P : u.denote → Prop}
    (hk : AllPaths k (.cons (e.eval ρ) ρ) P) : AllPaths (.bind (.ret e) k) ρ P := hk

theorem allPaths_bind_any {Γ : List (Ty S₀)} {t u : Ty S₀}
    {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {P : u.denote → Prop}
    (hk : ∀ x, AllPaths k (.cons x ρ) P) : AllPaths (.bind c k) ρ P :=
  allPaths_top c ρ hk

theorem allPaths_ite_both {Γ : List (Ty S₀)} {t : Ty S₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (hc : AllPaths c ρ P) (hd : AllPaths d ρ P) : AllPaths (.ite b c d) ρ P := by
  change if b.eval ρ then AllPaths c ρ P else AllPaths d ρ P
  cases b.eval ρ <;> [exact hd; exact hc]

theorem allPaths_caseOpt_both {Γ : List (Ty S₀)} {t u : Ty S₀}
    {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u}
    {ρ : Env Γ} {P : u.denote → Prop}
    (hn : AllPaths n ρ P) (hs : ∀ x, AllPaths s (.cons x ρ) P) :
    AllPaths (.caseOpt e n s) ρ P := by
  change match e.eval ρ with | none => AllPaths n ρ P | some x => AllPaths s (.cons x ρ) P
  cases e.eval ρ with
  | none => exact hn
  | some x => exact hs x

theorem allPaths_caseSum_inl {Γ : List (Ty S₀)} {t u w : Ty S₀}
    {e : Expr O Γ (.sum t u)} {l : Comp O I (t :: Γ) w} {r : Comp O I (u :: Γ) w}
    {ρ : Env Γ} {P : w.denote → Prop} {x : t.denote}
    (he : e.eval ρ = .inl x) (hl : AllPaths l (.cons x ρ) P) :
    AllPaths (.caseSum e l r) ρ P := by
  change match e.eval ρ with | .inl a => AllPaths l (.cons a ρ) P | .inr b => AllPaths r (.cons b ρ) P
  rw [he]; exact hl

theorem allPaths_caseSum_inr {Γ : List (Ty S₀)} {t u w : Ty S₀}
    {e : Expr O Γ (.sum t u)} {l : Comp O I (t :: Γ) w} {r : Comp O I (u :: Γ) w}
    {ρ : Env Γ} {P : w.denote → Prop} {y : u.denote}
    (he : e.eval ρ = .inr y) (hr : AllPaths r (.cons y ρ) P) :
    AllPaths (.caseSum e l r) ρ P := by
  change match e.eval ρ with | .inl a => AllPaths l (.cons a ρ) P | .inr b => AllPaths r (.cons b ρ) P
  rw [he]; exact hr

/-- Soundness of `AllPaths` with respect to `gsupp` for *every* answer guard `A`. -/
theorem allPaths_sound (A : AnsPred I) : {Γ : List (Ty S₀)} → {t : Ty S₀} →
    (c : Comp O I Γ t) → (ρ : Env Γ) → {P : t.denote → Prop} →
    AllPaths c ρ P → ∀ v ∈ gsupp I A (wireEval c ρ), P v
  | _, _, .ret _, _, _, h, _, hv => (mem_gsupp_pure hv) ▸ h
  | _, _, .bind c k, ρ, _, h, v, hv => by
    obtain ⟨x, hx, hkv⟩ := mem_gsupp_bind hv
    exact allPaths_sound A k (.cons x ρ) (allPaths_sound A c ρ h x hx) v hkv
  | _, _, .ite b c d, ρ, _, h, v, hv => by
    change v ∈ gsupp I A (if b.eval ρ then wireEval c ρ else wireEval d ρ) at hv
    dsimp only [AllPaths] at h
    cases hb : b.eval ρ
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h hv
      exact allPaths_sound A d ρ h v hv
    · simp only [hb, ↓reduceIte] at h hv
      exact allPaths_sound A c ρ h v hv
  | _, _, .caseOpt e n s, ρ, _, h, v, hv => by
    dsimp only [AllPaths] at h
    simp only [wireEval] at hv
    cases he : e.eval ρ <;> simp only [he] at h hv
    · exact allPaths_sound A n ρ h v hv
    · exact allPaths_sound A s (.cons _ ρ) h v hv
  | _, _, .caseSum e l r, ρ, _, h, v, hv => by
    dsimp only [AllPaths] at h
    simp only [wireEval] at hv
    cases he : e.eval ρ <;> simp only [he] at h hv
    · exact allPaths_sound A l (.cons _ ρ) h v hv
    · exact allPaths_sound A r (.cons _ ρ) h v hv
  | _, _, .sample _ _, _, _, h, v, _ => h v
  | _, _, .query _ _, _, _, h, v, _ => h v
  | _, _, .iter _ _ _, _, _, h, v, _ => h v
  | _, _, .findM _ _ _, _, _, h, v, _ => h v
  | _, _, .anyM _ _ _, _, _, h, v, _ => h v
  | _, _, .mapM _ _ _, _, _, h, v, _ => h v
  | _, _, .consumeFirstM _ _ _ _, _, _, h, v, _ => h v
  | _, _, .foldM _ _ _ _, _, _, h, v, _ => h v

/-- Sampler re-implementation (`reSampC f`) preserves `AllPaths` for any `f : SampFn I`. -/
theorem allPaths_reSampC (f : SampFn I) : {Γ : List (Ty S₀)} → {t : Ty S₀} →
    (c : Comp O I Γ t) → (ρ : Env Γ) → {P : t.denote → Prop} →
    AllPaths c ρ P → AllPaths (reSampC f c) ρ P
  | _, _, .ret _, _, _, h => h
  | _, _, .bind c k, ρ, _, h =>
    allPaths_reSampC f c ρ (allPaths_mono c ρ (fun x hx => allPaths_reSampC f k (.cons x ρ) hx) h)
  | _, _, .ite b c d, ρ, _, h => by
    dsimp only [reSampC, AllPaths] at h ⊢
    cases hb : b.eval ρ
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact allPaths_reSampC f d ρ h
    · simp only [hb, ↓reduceIte] at h ⊢
      exact allPaths_reSampC f c ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    dsimp only [reSampC, AllPaths] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact allPaths_reSampC f n ρ h
    · exact allPaths_reSampC f s (.cons _ ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
    dsimp only [reSampC, AllPaths] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact allPaths_reSampC f l (.cons _ ρ) h
    · exact allPaths_reSampC f r (.cons _ ρ) h
  | _, _, .sample _ _, _, _, h => h
  | _, _, .query _ _, _, _, h => h
  | _, _, .iter _ _ _, _, _, h => h
  | _, _, .findM _ _ _, _, _, h => h
  | _, _, .anyM _ _ _, _, _, h => h
  | _, _, .mapM _ _ _, _, _, h => h
  | _, _, .consumeFirstM _ _ _ _, _, _, h => h
  | _, _, .foldM _ _ _ _, _, _, h => h

/-- `compRename` preserves `AllPaths` along agreeing environments. -/
theorem allPaths_compRename : {Γ Δ : List (Ty S₀)} → {t : Ty S₀} →
    (c : Comp O I Γ t) → (ξ : ∀ {a}, Var Γ a → Var Δ a) → (ρ : Env Γ) → (ρ' : Env Δ) →
    (∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) →
    {P : t.denote → Prop} → AllPaths c ρ P → AllPaths (compRename ξ c) ρ' P
  | _, _, _, .ret e, ξ, ρ, ρ', hρ, _, h => by
    dsimp only [compRename, AllPaths]
    rw [exprRename_eval e ξ ρ ρ' hρ]
    exact h
  | _, _, _, .bind c k, ξ, ρ, ρ', hρ, _, h =>
    allPaths_compRename c ξ ρ ρ' hρ (allPaths_mono c ρ (fun x hx =>
      allPaths_compRename k (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (fun v => by cases v with | zero => rfl | succ u => exact hρ u) hx) h)
  | _, _, _, .ite b c d, ξ, ρ, ρ', hρ, _, h => by
    dsimp only [compRename, AllPaths] at h ⊢
    rw [exprRename_eval b ξ ρ ρ' hρ]
    cases hb : b.eval ρ
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact allPaths_compRename d ξ ρ ρ' hρ h
    · simp only [hb, ↓reduceIte] at h ⊢
      exact allPaths_compRename c ξ ρ ρ' hρ h
  | _, _, _, .caseOpt e n s, ξ, ρ, ρ', hρ, _, h => by
    dsimp only [compRename, AllPaths] at h ⊢
    rw [exprRename_eval e ξ ρ ρ' hρ]
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact allPaths_compRename n ξ ρ ρ' hρ h
    · exact allPaths_compRename s (liftRen ξ) (.cons _ ρ) (.cons _ ρ')
        (fun v => by cases v with | zero => rfl | succ u => exact hρ u) h
  | _, _, _, .caseSum e l r, ξ, ρ, ρ', hρ, _, h => by
    dsimp only [compRename, AllPaths] at h ⊢
    rw [exprRename_eval e ξ ρ ρ' hρ]
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact allPaths_compRename l (liftRen ξ) (.cons _ ρ) (.cons _ ρ')
        (fun v => by cases v with | zero => rfl | succ u => exact hρ u) h
    · exact allPaths_compRename r (liftRen ξ) (.cons _ ρ) (.cons _ ρ')
        (fun v => by cases v with | zero => rfl | succ u => exact hρ u) h
  | _, _, _, .sample _ _, _, _, _, _, _, h => h
  | _, _, _, .query _ _, _, _, _, _, _, h => h
  | _, _, _, .iter _ _ _, _, _, _, _, _, h => h
  | _, _, _, .findM _ _ _, _, _, _, _, _, h => h
  | _, _, _, .anyM _ _ _, _, _, _, _, _, h => h
  | _, _, _, .mapM _ _ _, _, _, _, _, _, h => h
  | _, _, _, .consumeFirstM _ _ _ _, _, _, _, _, _, h => h
  | _, _, _, .foldM _ _ _ _, _, _, _, _, _, h => h

/-- One-line rule for `wrapInl m := Comp.bind m (.ret (.inl .v0))`. -/
theorem allPaths_wrapInl {Γ : List (Ty S₀)} {a b : Ty S₀}
    (m : Comp O I Γ a) (ρ : Env Γ) {P : b.denote → Prop} :
    AllPaths (.bind m (.ret (.inl .v0))) ρ (Sum.elim (fun _ => True) P) :=
  allPaths_bind_any (fun _ => allPaths_ret (by trivial))

end AllPaths

/-- Generic query rewriting (`mapQueryComp fQ`) preserves `AllPaths` for *every* `fQ`. -/
theorem allPaths_mapQueryComp {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface pqAtomicSig T₀}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    (c : Comp pqAtomicOps I Γ t) → (ρ : Env Γ) → {P : t.denote → Prop} →
    AllPaths c ρ P → AllPaths (mapQueryComp fQ c) ρ P
  | _, _, .ret _, _, _, h => h
  | _, _, .bind c k, ρ, _, h =>
    allPaths_mapQueryComp fQ c ρ
      (allPaths_mono c ρ (fun x hx => allPaths_mapQueryComp fQ k (.cons x ρ) hx) h)
  | _, _, .ite b c d, ρ, _, h => by
    dsimp only [mapQueryComp, AllPaths] at h ⊢
    cases hb : b.eval ρ
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact allPaths_mapQueryComp fQ d ρ h
    · simp only [hb, ↓reduceIte] at h ⊢
      exact allPaths_mapQueryComp fQ c ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    dsimp only [mapQueryComp, AllPaths] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact allPaths_mapQueryComp fQ n ρ h
    · exact allPaths_mapQueryComp fQ s (.cons _ ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
    dsimp only [mapQueryComp, AllPaths] at h ⊢
    cases he : e.eval ρ <;> simp only [he] at h ⊢
    · exact allPaths_mapQueryComp fQ l (.cons _ ρ) h
    · exact allPaths_mapQueryComp fQ r (.cons _ ρ) h
  | _, _, .query g e, ρ, _, h => allPaths_top (fQ g e) ρ h
  | _, _, .sample _ _, _, _, h => h
  | _, _, .iter _ _ _, _, _, h => h
  | _, _, .findM _ _ _, _, _, h => h
  | _, _, .anyM _ _ _, _, _, h => h
  | _, _, .mapM _ _ _, _, _, h => h
  | _, _, .consumeFirstM _ _ _ _, _, _, h => h
  | _, _, .foldM _ _ _ _, _, _, h => h

/-- `mapComp tl` transports `AllPaths` from un-lifted `pqSig` code to `pqAtomicSig` without
unfolding the lifted AST. -/
theorem allPaths_mapComp {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I : Iface pqSig T₀} {Ai : AtomicIface T₀} (tl : TagLift I Ai) :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → (c : Comp pqxdhOps I Γ t) →
    (ρ : Env Γ) → {P : (embedTy t).denote → Prop} →
    AllPaths c ρ (fun v => P (embedVal t v)) →
    AllPaths (mapComp tl c) (embedEnv ρ) P
  | _, _, .ret e, ρ, _, h => by
    dsimp only [mapComp, AllPaths]
    rw [mapExpr_eval e ρ]
    exact h
  | _, _, .bind c k, ρ, _, h => by
    dsimp only [mapComp, AllPaths]
    refine allPaths_mapComp tl c ρ (allPaths_mono c ρ (fun x hx => ?_) h)
    exact allPaths_mapComp tl k (.cons x ρ) hx
  | _, _, .ite b c d, ρ, _, h => by
    dsimp only [mapComp, AllPaths] at h ⊢
    rw [mapExpr_eval b ρ]
    cases hb : b.eval ρ
    · simp only [hb, embedVal, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact allPaths_mapComp tl d ρ h
    · simp only [hb, embedVal, ↓reduceIte] at h ⊢
      exact allPaths_mapComp tl c ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    dsimp only [mapComp, AllPaths] at h ⊢
    rw [mapExpr_eval e ρ]
    cases he : e.eval ρ <;> simp only [he, embedVal] at h ⊢
    · exact allPaths_mapComp tl n ρ h
    · exact allPaths_mapComp tl s (.cons _ ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
    dsimp only [mapComp, AllPaths] at h ⊢
    rw [mapExpr_eval e ρ]
    cases he : e.eval ρ <;> simp only [he, embedVal] at h ⊢
    · exact allPaths_mapComp tl l (.cons _ ρ) h
    · exact allPaths_mapComp tl r (.cons _ ρ) h
  | _, _, .sample s _, _, _, h =>
    allPaths_top _ _ (fun y => by rw [← embedVal_projVal (I.smp.sTy s) y]; exact h (projVal _ y))
  | _, _, .query g _, _, _, h =>
    allPaths_top _ _ (fun y => by rw [← embedVal_projVal (I.cod g) y]; exact h (projVal _ y))
  | _, _, .iter _ (t := t) _ _, _, _, h =>
    fun y => by rw [← embedVal_projVal t y]; exact h (projVal t y)
  | _, _, .findM _ (t := t) _ _, _, _, h =>
    fun y => by rw [← embedVal_projVal (.opt t) y]; exact h (projVal (.opt t) y)
  | _, _, .anyM _ _ _, _, _, h => h
  | _, _, .mapM _ (u := u) _ _, _, _, h =>
    fun y => by rw [← embedVal_projVal (.list u) y]; exact h (projVal (.list u) y)
  | _, _, .consumeFirstM _ (t := t) _ _ _, _, _, h =>
    fun y => by rw [← embedVal_projVal (.prod .bool (.list t)) y]; exact h (projVal (.prod .bool (.list t)) y)
  | _, _, .foldM _ (u := u) _ _ _, _, _, h =>
    fun y => by rw [← embedVal_projVal u y]; exact h (projVal u y)

/-- Transport `AllPaths` through `liftAuthPrim1`. -/
theorem allPaths_liftAuthPrim1 {a r : Ty pqSig} (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (ρ : Env Γ) {P : (embedTy r).denote → Prop}
    (hc : AllPaths c (.cons (projVal a (e.eval ρ)) .nil) (fun v => P (embedVal r v))) :
    AllPaths (liftAuthPrim1 c e) ρ P := by
  unfold liftAuthPrim1
  refine allPaths_bind_ret ?_
  refine allPaths_compRename (mapComp tlAuthPrim c) dropShadow0
    (embedEnv (.cons (projVal a (e.eval ρ)) .nil)) (.cons (e.eval ρ) ρ)
    (fun v => by
      cases v with
      | zero => exact (embedVal_projVal a (e.eval ρ)).symm
      | succ u => nomatch u)
    (allPaths_mapComp tlAuthPrim c (.cons (projVal a (e.eval ρ)) .nil) hc)

/-! ## 2. Generic `dispatchAuthQ` `AllPaths` eliminator (zero arm unfolding!) -/

theorem allPaths_dispatchAuthQ {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface pqAtomicSig T₀}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {S : Setup} (qE : Expr pqAtomicOps Γ authQueryAtomicTy) (ρ : Env Γ) (q : AuthQuery S)
    (hq : qE.eval ρ = (authCodec S).qenc q)
    {armInitPrin : Comp pqAtomicOps I (.nat :: Γ) out}
    {armCorrupt : Comp pqAtomicOps I (.nat :: Γ) out}
    {armGenSpk : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
    {armGenOpk : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
    {armSendOpk : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {armRecvOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {armRo : Comp pqAtomicOps I (PB 192 :: Γ) out}
    {armRoRoot : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out}
    {armRevealDh : Comp pqAtomicOps I (.unit :: Γ) out}
    {armRegister : Comp pqAtomicOps I (PB 32 :: Γ) out}
    {P : out.denote → Prop}
    (h1 : ∀ u, q = .initPrin u → AllPaths armInitPrin (.cons u.val ρ) P)
    (h2 : ∀ u, q = .corruptIK u → AllPaths armCorrupt (.cons u.val ρ) P)
    (h3 : ∀ u j, q = .genSPK u j → AllPaths armGenSpk (.cons (u.val, j.val) ρ) P)
    (h4 : ∀ u j o, q = .genOPK u j o → AllPaths armGenOpk (.cons (u.val, (j.val, o.val)) ρ) P)
    (h5 : ∀ u i bu m0 m1, q = .sendOPK u i bu m0 m1 →
      AllPaths armSendOpk
        (.cons (u.val, (i.val, (ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ) P)
    (h6 : ∀ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 →
      AllPaths armSendNoOpk
        (.cons (u.val, (i.val, (ReductionDsl.bundleV (ℓ := 0) (Pt := Empty) bu, (m0, m1)))) ρ) P)
    (h7 : ∀ k j o msg, q = .recvOPK k j o msg →
      AllPaths armRecvOpk
        (.cons (k.val, (j.val, (o.val, SignalPqxdh.Costed.preKeyMsgV msg))) ρ) P)
    (h8 : ∀ k j l msg, q = .recvNoOPK k j l msg →
      AllPaths armRecvNoOpk
        (.cons (k.val, (j.val, (l.val, SignalPqxdh.Costed.preKeyMsgV msg))) ρ) P)
    (h9 : ∀ sec, q = .roQuery sec → AllPaths armRo (.cons sec ρ) P)
    (h10 : ∀ rk dh, q = .roRootQuery rk dh → AllPaths armRoRoot (.cons (rk, dh) ρ) P)
    (h11 : q = .revealDhSecrets → AllPaths armRevealDh (.cons () ρ) P)
    (h12 : ∀ sk, q = .registerKey sk → AllPaths armRegister (.cons sk ρ) P) :
    AllPaths (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) ρ P := by
  unfold dispatchAuthQ
  cases q with
  | initPrin u =>
    exact allPaths_caseSum_inl hq (h1 u rfl)
  | corruptIK u =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inl rfl ?_)
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h2 u rfl)
  | genSPK u j =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inl rfl ?_))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h3 u j rfl)
  | genOPK u j o =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inl rfl ?_)))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h4 u j o rfl)
  | sendOPK u i bu m0 m1 =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inl rfl ?_))))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h5 u i bu m0 m1 rfl)
  | sendNoOPK u i bu m0 m1 =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inl rfl ?_)))))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h6 u i bu m0 m1 rfl)
  | recvOPK k j o msg =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
        (allPaths_caseSum_inl rfl ?_))))))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h7 k j o msg rfl)
  | recvNoOPK k j l msg =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
        (allPaths_caseSum_inr rfl (allPaths_caseSum_inl rfl ?_)))))))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h8 k j l msg rfl)
  | roQuery sec =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
        (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inl rfl ?_))))))))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h9 sec rfl)
  | roRootQuery rk dh =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
        (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
          (allPaths_caseSum_inl rfl ?_)))))))))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h10 rk dh rfl)
  | revealDhSecrets =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
        (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
          (allPaths_caseSum_inr rfl (allPaths_caseSum_inl rfl ?_))))))))))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h11 rfl)
  | registerKey sk =>
    refine allPaths_caseSum_inr hq (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
      (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
        (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl
          (allPaths_caseSum_inr rfl (allPaths_caseSum_inr rfl ?_))))))))))
    exact allPaths_compRename _ _ _ _ (fun v => by cases v <;> rfl) (h12 sk rfl)

/-! ## 3. Un-lifted `cpaSendSlotKB` pause-value lemma -/

private theorem allPaths_letV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop}
    (h : AllPaths (k .zero) (.cons (e.eval ρ) ρ) P) :
    AllPaths (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ P := h

private theorem allPaths_bindV_any {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop}
    (h : ∀ x, AllPaths (k .zero) (.cons x ρ) P) :
    AllPaths (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV c k) ρ P :=
  allPaths_bind_any h

private theorem allPaths_caseOptV_both {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ (.opt a))
    (n : Comp pqxdhOps pqPrimIface Γ b)
    (s : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop}
    (hn : AllPaths n ρ P) (hs : ∀ x, AllPaths (s .zero) (.cons x ρ) P) :
    AllPaths (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV e n s) ρ P :=
  allPaths_caseOpt_both hn hs

private theorem allPaths_allowPause_apply {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (allowPause : Bool) (b : Expr pqxdhOps Γ .bool) (p q : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env Γ) {P : t.denote → Prop}
    (hp : allowPause = true → AllPaths p ρ P) (hq : AllPaths q ρ P) :
    AllPaths ((if allowPause then Comp.ite b p else id) q) ρ P := by
  cases allowPause with
  | false => exact hq
  | true => exact allPaths_ite_both (hp rfl) hq

/-- Every `.inr` pause output of `cpaSendSlotKB` carries the input query's original `(m0, m1)`.
Covers both `opk = true` (`sendOPK`) and `opk = false` (`sendNoOPK`), and both `allowPause` modes. -/
theorem cpaSendSlotKB_inr_msgs (S : Setup) (K_on K_ro : ℕ) (opk allowPause : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (idx : Var Γ₁ .nat) (ns : Var Γ₂ .nat)
    (fhst : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy)
    (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
    (sh : Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [hx1 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [hx2 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [hx3 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [hx4 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    [hx5 : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ]
    (ρ : Env Δ) :
    let xv := ρ.get (hx4.wk x)
    AllPaths (cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x sh) ρ
      (fun rs => ∀ p, rs.1 = Sum.inr p → p.1.2 = (xv.2.2.2.1, xv.2.2.2.2)) := by
  intro xv
  unfold cpaSendSlotKB
  repeat first
    | refine allPaths_letV _ _ _ ?_
    | refine allPaths_bindV_any _ _ _ fun _ => ?_
    | refine allPaths_ite_both (allPaths_ret (fun _ h => by cases h)) ?_
    | refine allPaths_caseOptV_both _ _ _ _ (allPaths_ret (fun _ h => by cases h)) fun _ => ?_
  refine allPaths_ite_both ?_ ?_
  · refine allPaths_letV _ _ _ (allPaths_allowPause_apply allowPause _ _ _ _
      (fun _ => allPaths_ret (fun _ h => by cases h; rfl)) ?_)
    repeat refine allPaths_bindV_any _ _ _ fun _ => ?_
    exact allPaths_ret (fun _ h => by cases h)
  · repeat refine allPaths_bindV_any _ _ _ fun _ => ?_
    exact allPaths_ret (fun _ h => by cases h)

/-! ## 4. Full 12-arm `AllPaths` theorem for `cpaKindHandlePreC` -/

/-- Predicate specifying the allowed Stage-1 challenge plaintexts for query `q`: the two send
queries may pause with `(m0, m1)`; all other 10 `AuthQuery` constructors never pause (`False`). -/
@[expose] def cpaQueryChMsgMatch {S : Setup} (q : AuthQuery S) (ch : Bytes × Bytes × Bytes) : Prop :=
  match q with
  | .sendOPK _ _ _ m0 m1 => ch.2 = (m0, m1)
  | .sendNoOPK _ _ _ m0 m1 => ch.2 = (m0, m1)
  | _ => False

private theorem sendPreArm_inr_msgs (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (u i : ℕ) (bu : _root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty) |>.denote) (m0 m1 : Bytes)
    (s : cpaStateAtomicTy.denote) (q : (authCodec S).Q.denote) :
    AllPaths
      (.bind (.ret (.fst .v1))
        (.bind (.ret (.snd .v2))
          (.bind (liftAuthPrim1
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s' =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x' =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s')) fun idx =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s'))) fun ns =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s'))) fun fhst =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
                 (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.cpaSendSlotKB
                   S F.K_on F.K_ro opk true idx ns fhst x' sh) fun rs =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v rs)) fun r =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v r)
                 (fun d => .ret (.pair (.inl (.pair (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v d))
                   (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v idx) (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v d)))))
                   (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v rs))))
                 (fun p => .ret (.pair (.inr (.pair (.fst (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v p))
                   (.pair (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v p)))
                     (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v idx)
                       (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v p)))))))
                   (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v rs)))))
              (.pair (.pair (.fst .v1) .v2) .v0))
            (.caseSum (.fst .v0)
              (.bind (syncRoBothC F.K_cap
                  (fixedRoCacheE (.snd (.snd (.snd .v0))))
                  (fixedRootRoCacheE (.snd (.snd (.snd .v0))))
                  (.snd .v3))
                (.ret (.inl (.pair (.fst .v1) (.pair (.pair (.snd .v1) .v0) (.snd .v2))))))
              (.ret (.inr (.pair (.fst .v0)
                (.pair (.fst (.snd .v0)) (.pair (.pair (.snd (.snd .v0)) (.snd .v3)) (.snd .v1))))))))))
      (.cons (u, (i, (bu, (m0, m1)))) (.cons s (.cons q .nil)))
      (Sum.elim (fun _ => True) (fun p => p.1.2 = (m0, m1))) := by
  refine allPaths_bind_ret (allPaths_bind_ret (allPaths_bind ?_))
  refine allPaths_liftAuthPrim1 _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_letV _ _ _ ?_
  refine allPaths_bind ?_
  refine allPaths_mono _ _ ?_
    (cpaSendSlotKB_inr_msgs S F.K_on F.K_ro opk true _ _ _ _ _ _)
  intro rs hrs
  refine allPaths_letV _ _ _ ?_
  cases h : rs.1 with
  | inl d =>
    refine allPaths_caseSum_inl h (allPaths_ret ?_)
    refine allPaths_caseSum_inl (by rfl) ?_
    exact allPaths_bind_any (fun _ => allPaths_ret trivial)
  | inr p =>
    refine allPaths_caseSum_inr h (allPaths_ret ?_)
    refine allPaths_caseSum_inr (by rfl) (allPaths_ret ?_)
    exact hrs p h

set_option maxHeartbeats 400000 in
/-- Full 12-arm `AllPaths` fact for `cpaKindHandlePreC S F` (generic in `F : AuthKindFuels`). -/
theorem cpaKindHandlePreC_allPaths (S : Setup) (F : AuthKindFuels)
    (s : cpaStateAtomicTy.denote) (q : AuthQuery S) :
    AllPaths (cpaKindHandlePreC S F)
      (.cons s (.cons ((authCodec S).qenc q) .nil))
      (Sum.elim (fun _ => True) (fun p => cpaQueryChMsgMatch q p.1)) := by
  unfold cpaKindHandlePreC
  refine allPaths_dispatchAuthQ (.var (.succ .zero)) _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ rfl; exact allPaths_wrapInl _ _
  · rintro _ rfl; exact allPaths_wrapInl _ _
  · rintro _ _ rfl; exact allPaths_wrapInl _ _
  · rintro _ _ _ rfl; exact allPaths_wrapInl _ _
  · rintro _ _ _ _ _ rfl; exact sendPreArm_inr_msgs _ _ true _ _ _ _ _ _ _
  · rintro _ _ _ _ _ rfl; exact sendPreArm_inr_msgs _ _ false _ _ _ _ _ _ _
  · rintro _ _ _ _ rfl; exact allPaths_wrapInl _ _
  · rintro _ _ _ _ rfl; exact allPaths_wrapInl _ _
  · rintro _ rfl; exact allPaths_wrapInl _ _
  · rintro _ _ rfl; exact allPaths_wrapInl _ _
  · rintro rfl; exact allPaths_wrapInl _ _
  · rintro _ rfl; exact allPaths_wrapInl _ _

/-! ## 5. Query bit-length extraction for `sendOPK` and `sendNoOPK` -/

private theorem bitCodec_encode_bytes_len (bs : Bytes) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 :=
  Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len bs

theorem sendOPK_msg_len_le {S : Setup} {n : ℕ}
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (h : ((authGame S).encQ (AuthQuery.sendOPK u i bu m0 m1)).length ≤ n) :
    9 * m0.length ≤ n ∧ 9 * m1.length ≤ n := by
  change (BitCodec.encode (4 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at h
  simp only [List.length_append] at h
  have hm0 := bitCodec_encode_bytes_len m0
  have hm1 := bitCodec_encode_bytes_len m1
  omega

theorem sendNoOPK_msg_len_le {S : Setup} {n : ℕ}
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes)
    (h : ((authGame S).encQ (AuthQuery.sendNoOPK u i bu m0 m1)).length ≤ n) :
    9 * m0.length ≤ n ∧ 9 * m1.length ≤ n := by
  change (BitCodec.encode (5 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++
      BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at h
  simp only [List.length_append] at h
  have hm0 := bitCodec_encode_bytes_len m0
  have hm1 := bitCodec_encode_bytes_len m1
  omega

theorem cpaChOK_of_queryChMsgMatch {S : Setup} {n : ℕ} {q : AuthQuery S}
    {ch : Bytes × Bytes × Bytes}
    (hq : ((authGame S).encQ q).length ≤ n) (hm : cpaQueryChMsgMatch q ch) :
    cpaChOK n ch := by
  cases q with
  | sendOPK u i bu m0 m1 =>
    have ⟨hm0, hm1⟩ := sendOPK_msg_len_le u i bu m0 m1 hq
    exact ⟨by rw [congrArg Prod.fst hm]; exact hm0, by rw [congrArg Prod.snd hm]; exact hm1⟩
  | sendNoOPK u i bu m0 m1 =>
    have ⟨hm0, hm1⟩ := sendNoOPK_msg_len_le u i bu m0 m1 hq
    exact ⟨by rw [congrArg Prod.fst hm]; exact hm0, by rw [congrArg Prod.snd hm]; exact hm1⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    exact False.elim hm

/-! ## 6. Generic & canonical `chPre` theorems -/

/-- Generic `cpa` Stage-1 challenge-value fact over *any* fuel bundle `F : AuthKindFuels`, *any*
query rewriter `fQ`, *any* sampler `f`, and *any* answer guard `A`. -/
theorem cpa_handlePre_gsupp_msgMatch (S : Setup) (F : AuthKindFuels)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthPrimIface.Tag),
      Expr pqAtomicOps Γ (pqAuthPrimIface.dom g) →
        Comp pqAtomicOps pqAuthPrimIface Γ (pqAuthPrimIface.cod g))
    (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    (s : cpaStateAtomicTy.denote) (q : AuthQuery S) :
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface f) A
      (wireEval (reSampC f (mapQueryComp fQ (cpaKindHandlePreC S F)))
        (.cons s (.cons ((authCodec S).qenc q) .nil))),
      Sum.elim (fun _ => True) (fun p => cpaQueryChMsgMatch q p.1) v :=
  allPaths_sound A _ _
    (allPaths_reSampC f _ _
      (allPaths_mapQueryComp fQ _ _
        (cpaKindHandlePreC_allPaths S F s q)))

/-- Generic **`chPre`**: under `((authGame S).encQ q).length ≤ n`, every Stage-1 pause challenge
produced by `reSampC f (mapQueryComp fQ (cpaKindHandlePreC S F))` satisfies `cpaChOK n` (parametric
in `F`, `fQ`, `f`, and `A`). -/
theorem cpa_chPre_gen (S : Setup) (F : AuthKindFuels)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthPrimIface.Tag),
      Expr pqAtomicOps Γ (pqAuthPrimIface.dom g) →
        Comp pqAtomicOps pqAuthPrimIface Γ (pqAuthPrimIface.cod g))
    (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    {n : ℕ} (s : cpaStateAtomicTy.denote) (q : AuthQuery S)
    (hq : ((authGame S).encQ q).length ≤ n) :
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface f) A
      (wireEval (reSampC f (mapQueryComp fQ (cpaKindHandlePreC S F)))
        (.cons s (.cons ((authCodec S).qenc q) .nil))),
      Sum.elim (fun _ => True) (fun p => cpaChOK n p.1) v := by
  intro v hv
  have h := cpa_handlePre_gsupp_msgMatch S F fQ f A s q v hv
  cases v with
  | inl _ => trivial
  | inr p => exact cpaChOK_of_queryChMsgMatch hq h

/-- Canonical **`chPre`** for `(canonAuCpaR2 S b w hw0).handlePre` (in `Sum.elim` shape), generic
in the answer predicate `A`. -/
theorem cpa_chPre (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) {n : ℕ}
    (s : (canonAuCpaR2 S b w hw0).σ.denote) (q : AuthQuery S)
    (hq : ((authGame S).encQ q).length ≤ n) :
    ∀ v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc q) .nil))),
      Sum.elim (fun _ => True) (fun p => cpaChOK n p.1) v :=
  cpa_chPre_gen S (AuthKindFuels.ofBudget S b) _ (pqBaseSampFn w hw0) A s q hq

/-- Pointwise `.inr` form of `cpa_chPre` for phase-bridge consumers. -/
theorem cpa_chPre_inr (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) {n : ℕ}
    (s : (canonAuCpaR2 S b w hw0).σ.denote) (q : AuthQuery S)
    (hq : ((authGame S).encQ q).length ≤ n)
    {c : Bytes × Bytes × Bytes} {pv : (canonAuCpaR2 S b w hw0).π.denote}
    {s' : (canonAuCpaR2 S b w hw0).σ.denote}
    (hv : Sum.inr (c, pv, s') ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (canonAuCpaR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc q) .nil)))) :
    cpaChOK n c :=
  cpa_chPre S b hw0 A s q hq (Sum.inr (c, pv, s')) hv

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaChPre
