/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost

/-!
# Closed Audit-M5 `Auth.int` `wireRedR` Query-Cap Bounds (`AuthM5WIntQCap`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Proves `auIntM5_wireRedR_queryCaps` and `auIntM5_wireRedR_queryCaps_of_queryBounded` for the
3-arm Audit-M5 HMAC-PRF reduction `prfHmacM5_1KeyKindProgH S b`:
- `j = 1` (`primQueryBudget S b`): directly from `AuthC3aRes.hm_prim_queryBound_of_prog` and
  `AuthM5KIntHCost.prfHmacM5_1KeyKindProgH_q_prim`.
- `j = 0` (`S.N_recv_tot + 1`): unified 3-arm `QueriesLeave` invariant
  `M5ArmInv onUsed chalRem st.1.2 ∧ m5PendLen st + recvRem + chalRem ≤ rem` covering:
  - Branch A (`muStTy` `MuKeysOK` + `≤ 1` send HMAC challenge + `≤ recvRem` finish HMAC queries);
  - SendTag (`sendCount ≤ sIdx → chalRem = 1`, `≤ 1` send HMAC challenge, `0` recv/finish queries);
  - Branch B (`0` send/finish queries, `≤ 1` HMAC query per recv consuming `recvRem`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntQCap

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery QueryBudget QueryBounded Setup authSpec
  isAuthRecvQuery primQueryBudget)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac compRename compRename_queries
  embedCtx embedTy embedVar exprRename_eval liftRen mapComp mapExpr mapSampCast
  tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (roM5ShadowArmC
  roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
  (syncM5ShadowRespC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (addNonB2IfSBE
  addNonB2IfSBAtomicE armAStTy armBStTy armSStTy bumpSendCountIfSE intArmAtomicTy intArmStateTy
  intShadowStTy m5IntAFinishC m5IntARecvSchedC m5IntBRecvPreC m5IntBRecvSchedC m5IntBTagChalC
  m5IntBaseArmC m5IntFinishLegC m5IntInitLegC m5IntSCheckDecC m5IntSRecvSchedC prfHmacM5FinishC
  prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (intShadowStHTy
  m5IntASendTailHC m5IntBSendTailHC m5IntRecvArmHC m5IntRecvHC m5IntSSendTailHC m5IntSendArmHC
  m5IntSendHC prfHmacM5FinishHC prfHmacM5HandleHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
  (prfHmacM5_1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireHandlerImpl wireRedR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (hm_prim_queryBound_of_prog
  wireEval_weighted_queryBound wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonPrfHmacC
  canonPrfHmacQuery canonPrfHmacR mapQueryComp pqPrfHmacWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded intChalPreds
  isGameKind)

/-! ## §1. `QueriesLeave` Combinators & `compRename` / `mapQueryComp` Bridges -/

private theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

local macro "dsimp_eval" : tactic =>
  `(tactic| dsimp only [mapExpr, embedVar, Expr.eval, Env.get, env_get_zero, env_get_succ,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk])

local macro "dsimp_eval_at" h:ident : tactic =>
  `(tactic| dsimp only [mapExpr, embedVar, Expr.eval, Env.get, env_get_zero, env_get_succ,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk] at $h:ident)

section QueriesLeaveBase

private def QueriesLeave {ι : Type} {spec : OracleSpec ι} {α : Type}
    (P : ι → Bool) (Post : α → ℕ → Prop) (oa : OracleComp spec α) (rem : ℕ) : Prop :=
  oa.construct (fun a r => Post a r)
    (fun q _ ih r => if P q = true then 0 < r ∧ ∀ u, ih u (r - 1) else ∀ u, ih u r) rem

private theorem queriesLeave_to_isQueryBoundP {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {rem : ℕ}
    (h : QueriesLeave P Post oa rem) :
    IsQueryBoundP oa (fun q => P q = true) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
      simp only [QueriesLeave, construct_query_bind] at h
      rw [isQueryBoundP_query_bind_iff]
      by_cases hp : P q = true
      · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
        exact ⟨h.1, fun u => ih u (h.2 u)⟩
      · have hpf : P q = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
        exact fun u => ih u (h u)

private theorem queriesLeave_pure {ι : Type} {spec : OracleSpec ι} {α : Type}
    (P : ι → Bool) {Post : α → ℕ → Prop} {a : α} {rem : ℕ} (ha : Post a rem) :
    QueriesLeave P Post (pure a : OracleComp spec α) rem := ha

private theorem queriesLeave_inl_query_bind {ι : Type} {W : OracleSpec ι} {α : Type}
    {P : (unifSpec + W).Domain → Bool} {Post : α → ℕ → Prop}
    (u0 : ℕ) (mx : unifSpec.Range u0 → OracleComp (unifSpec + W) α) {rem : ℕ}
    (hpf : P (.inl u0) = false) (h : ∀ v, QueriesLeave P Post (mx v) rem) :
    QueriesLeave P Post
      ((liftM ((unifSpec + W).query (.inl u0)) :
        OracleComp (unifSpec + W) (unifSpec.Range u0)) >>= mx) rem := by
  change OracleComp.construct _ _ (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u0)) >>= mx) rem
  rw [construct_query_bind]; simp only [hpf, Bool.false_eq_true, ↓reduceIte]; exact h

private theorem queriesLeave_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Bool} {Mid : α → ℕ → Prop} {Post : β → ℕ → Prop}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {rem : ℕ}
    (ha : QueriesLeave P Mid oa rem)
    (hb : ∀ a r, Mid a r → QueriesLeave P Post (ob a) r) :
    QueriesLeave P Post (oa >>= ob) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp only [pure_bind]; exact hb a rem ha
  | query_bind q mx ih =>
      simp only [QueriesLeave, construct_query_bind] at ha
      rw [bind_assoc]; simp only [QueriesLeave, construct_query_bind]
      split_ifs at ha ⊢
      · exact ⟨ha.1, fun u => ih u (ha.2 u)⟩
      · exact fun u => ih u (ha u)

private theorem queriesLeave_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Bool} {Mid : α → ℕ → Prop} {Post : β → ℕ → Prop}
    (f : α → β) {oa : OracleComp spec α} {rem : ℕ}
    (ha : QueriesLeave P Mid oa rem) (hf : ∀ a r, Mid a r → Post (f a) r) :
    QueriesLeave P Post (f <$> oa) rem := by
  rw [map_eq_bind_pure_comp]; exact queriesLeave_bind ha fun a r hm => hf a r hm

private theorem queriesLeave_mono {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Mid Post : α → ℕ → Prop} {oa : OracleComp spec α} {rem : ℕ}
    (ha : QueriesLeave P Mid oa rem) (hf : ∀ a r, Mid a r → Post a r) :
    QueriesLeave P Post oa rem := by
  rw [← bind_pure oa]; exact queriesLeave_bind ha fun a r hm => queriesLeave_pure P (hf a r hm)

private theorem queriesLeave_of_zero {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {rem : ℕ}
    (h0 : IsQueryBoundP oa (fun q => P q = true) 0)
    (hSupp : ∀ a ∈ support oa, Post a rem) :
    QueriesLeave P Post oa rem := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hSupp a (by simp)
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h0
      simp only [QueriesLeave, construct_query_bind]
      by_cases hp : P q = true
      · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h0; omega
      · have hpf : P q = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h0 ⊢
        intro u
        exact ih u (h0 u) fun a ha =>
          hSupp a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)

private theorem queriesLeave_of_bound {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {k rem : ℕ}
    (hk : IsQueryBoundP oa (fun q => P q = true) k) (hle : k ≤ rem)
    (hMono : ∀ a r₁ r₂, r₁ ≤ r₂ → Post a r₁ → Post a r₂)
    (hSupp : ∀ a ∈ support oa, Post a (rem - k)) :
    QueriesLeave P Post oa rem := by
  induction oa using OracleComp.inductionOn generalizing k rem with
  | pure a => exact hMono a (rem - k) rem (Nat.sub_le rem k) (hSupp a (by simp))
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hk
      simp only [QueriesLeave, construct_query_bind]
      by_cases hp : P q = true
      · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at hk ⊢
        refine ⟨by omega, fun u => ih u (hk.2 u) (by omega) fun a ha => ?_⟩
        have hsub : rem - 1 - (k - 1) = rem - k := by have := hk.1; omega
        rw [hsub]; exact hSupp a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)
      · have hpf : P q = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hk ⊢
        intro u
        exact ih u (hk u) hle fun a ha =>
          hSupp a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)

attribute [local irreducible] QueriesLeave

private theorem queriesLeave_bind3 {ι : Type} {spec : OracleSpec ι} {α β γ : Type}
    {P : ι → Bool} {Mid₁ : α → ℕ → Prop} {Mid₂ : β → ℕ → Prop} {Post : γ → ℕ → Prop}
    {m₁ : OracleComp spec α} {m₂ : α → OracleComp spec β} {m₃ : β → OracleComp spec γ} {rem : ℕ}
    (h₁ : QueriesLeave P Mid₁ m₁ rem)
    (h₂ : ∀ a r, Mid₁ a r → QueriesLeave P Mid₂ (m₂ a) r)
    (h₃ : ∀ b r, Mid₂ b r → QueriesLeave P Post (m₃ b) r) :
    QueriesLeave P Post (m₁ >>= fun a => m₂ a >>= fun b => m₃ b) rem :=
  queriesLeave_bind h₁ fun a r hr => queriesLeave_bind (h₂ a r hr) h₃

private theorem comp_queriesLeave_of_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (P : (unifSpec + wireSpec I).Domain → Bool) (wt : I.Tag → ℕ)
    (hInl : ∀ u0, ¬(P (.inl u0) = true)) (hWt : ∀ g x, P (.inr ⟨g, x⟩) = true → 1 ≤ wt g)
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ τ) (hq0 : c.queries wt (fun _ => 0) = 0)
    (ρ : Env Γ) (rem : ℕ) {Post : τ.denote → ℕ → Prop}
    (hSupp : ∀ p ∈ support (wireEval c ρ), Post p rem) :
    QueriesLeave P Post (wireEval c ρ) rem :=
  queriesLeave_of_zero
    ((wireEval_weighted_queryBound (P := fun q => P q = true) wt hInl hWt c ρ).mono hq0.le) hSupp

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j := by
  intro j; fin_cases j <;> assumption

private theorem wireEval_compRename {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (compRename ξ c) ρ' = wireEval c ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
    simp only [compRename, wireEval, ihc ξ ρ ρ' hρ]
    congr 1; ext x
    exact ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => by cases v <;> simp [liftRen, hρ]
  | ite b c d ihc ihd =>
    simp [compRename, wireEval, exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => exact ihn ξ ρ ρ' hρ
    | some x =>
      exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => by cases v <;> simp [liftRen, hρ]
  | caseSum e l r ihl ihr =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x =>
      exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => by cases v <;> simp [liftRen, hρ]
    | inr y =>
      exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') fun v => by cases v <;> simp [liftRen, hρ]
  | sample s e | query s e =>
    dsimp [compRename, wireEval]; rw [exprRename_eval e ξ ρ ρ' hρ]
  | iter n e body ihb =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]; congr 1; ext x
    exact ihb (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => by cases v <;> simp [liftRen, hρ]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]; congr 1; ext x
    exact ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => by cases v <;> simp [liftRen, hρ]
  | consumeFirstM K l p mk ihp =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]; congr 1
    · ext x; exact ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => by cases v <;> simp [liftRen, hρ]
    · ext x; exact exprRename_eval mk (liftRen ξ) (.cons x ρ) (.cons x ρ') fun v => by cases v <;> simp [liftRen, hρ]
  | foldM K l z f ihf =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
    congr 1; ext x acc
    refine ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) fun v => ?_
    cases v with | zero => rfl | succ v => cases v <;> simp [liftRen, hρ]

private theorem reSampC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps I Δ₁ τ) :
    reSampC f (compRename ξ c0) = compRename ξ (reSampC f c0) := by
  induction c0 generalizing Δ₂ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)

private theorem castPB_exprRename {a b : ℕ+} (h : a = b) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT a)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.castPB h e) =
      CanonComp.castPB h (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  cases h; rfl

private theorem widenPBE_exprRename (k M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT k)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenPBE k M e) =
      CanonComp.widenPBE k M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenPBE
  split_ifs with h hlt
  · exact castPB_exprRename h ξ e
  · exact castPB_exprRename (CanonComp.k_add_pnatSub hlt) ξ _
  · rfl

private theorem canonPrfHmacQ_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (g : pqPrfHmacIface.Tag)
    (e : Expr pqAtomicOps Δ₁ (pqPrfHmacIface.dom g)) :
    canonPrfHmacQuery tightWidths g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
      compRename ξ (canonPrfHmacQuery tightWidths g e) := by
  rcases g with (t1 | t1) | m0
  · cases t1 with
    | sigSign m | sigVerify m =>
      dsimp only [canonPrfHmacQuery, CanonComp.canonAuthPTagQuery, CanonComp.widenSigDom]
      split_ifs with h
      · cases h; rfl
      · dsimp only [compRename, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
        rw [widenPBE_exprRename]; rfl
    | hkdfDerive96 m =>
      exact congrArg (Comp.query (I := pqPrfHmacIface) (Sum.inl (.inl (.hkdfDerive96 tightWidths.hkdf))))
        (widenPBE_exprRename m tightWidths.hkdf ξ e).symm
    | _ => rfl
  · cases t1 with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | spqrInitSend p c =>
      dsimp only [canonPrfHmacQuery, CanonComp.canonAuthPTagQuery]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; rfl
      · refine congrArg (Comp.bind (Comp.query (I := pqPrfHmacIface)
            (Sum.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) _))
          (congrArg Comp.ret ?_)
        dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
        rw [widenPBE_exprRename, widenPBE_exprRename]; rfl
    | spqrInitRecv p c =>
      dsimp only [canonPrfHmacQuery, CanonComp.canonAuthPTagQuery]
      have hRec : Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ
          (CanonComp.widenSpqrRecvDom c tightWidths.spqrRecvC e) =
          CanonComp.widenSpqrRecvDom c tightWidths.spqrRecvC
            (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
        unfold CanonComp.widenSpqrRecvDom; split_ifs with h
        · cases h; rfl
        · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl
      split_ifs with hp
      · subst hp
        exact congrArg (Comp.query (I := pqPrfHmacIface)
          (Sum.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC)))) hRec.symm
      · refine congrArg₂ Comp.bind (congrArg (Comp.query (I := pqPrfHmacIface)
            (Sum.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC)))) hRec.symm)
          (congrArg Comp.ret ?_)
        dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
        rw [widenPBE_exprRename]; rfl
    | deriveMsgKeys s =>
      have hDmk : Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ
          (CanonComp.widenDmkDom s tightWidths.dmk e) =
          CanonComp.widenDmkDom s tightWidths.dmk
            (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
        unfold CanonComp.widenDmkDom; split_ifs with h
        · cases h; rfl
        · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl
      exact congrArg (Comp.query (I := pqPrfHmacIface)
        (Sum.inl (.inr (.deriveMsgKeys tightWidths.dmk)))) hDmk.symm
    | aeadEnc a m c =>
      have hAe : Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ
          (CanonComp.widenAeadDom a m tightWidths.encA tightWidths.encM e) =
          CanonComp.widenAeadDom a m tightWidths.encA tightWidths.encM
            (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
        unfold CanonComp.widenAeadDom; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename, widenPBE_exprRename]; rfl
      dsimp only [canonPrfHmacQuery, CanonComp.canonAuthPTagQuery]
      split_ifs with hc
      · subst hc
        exact congrArg (Comp.query (I := pqPrfHmacIface)
          (Sum.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC)))) hAe.symm
      · refine congrArg₂ Comp.bind (congrArg (Comp.query (I := pqPrfHmacIface)
            (Sum.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC)))) hAe.symm)
          (congrArg Comp.ret ?_)
        rw [widenPBE_exprRename]; rfl
    | aeadDec a c m =>
      have hAd : Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ
          (CanonComp.widenAeadDom a c tightWidths.decA tightWidths.decC e) =
          CanonComp.widenAeadDom a c tightWidths.decA tightWidths.decC
            (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
        unfold CanonComp.widenAeadDom; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename, widenPBE_exprRename]; rfl
      dsimp only [canonPrfHmacQuery, CanonComp.canonAuthPTagQuery]
      split_ifs with hm
      · subst hm
        exact congrArg (Comp.query (I := pqPrfHmacIface)
          (Sum.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM)))) hAd.symm
      · refine congrArg₂ Comp.bind (congrArg (Comp.query (I := pqPrfHmacIface)
            (Sum.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM)))) hAd.symm)
          (congrArg Comp.ret ?_)
        dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
        rw [widenPBE_exprRename]; rfl
  · exact congrArg (Comp.query (I := pqPrfHmacIface) (Sum.inr tightWidths.hmac))
      (widenPBE_exprRename m0 tightWidths.hmac ξ e).symm

private theorem reSampC_canonHm_compRename (f : SampFn pqPrfHmacIface)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfHmacIface Δ₁ τ) :
    reSampC f (canonPrfHmacC tightWidths (compRename ξ c0)) =
      compRename ξ (reSampC f (canonPrfHmacC tightWidths c0)) := by
  have hM : ∀ {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ' : ∀ {a}, Var Γ₁ a → Var Γ₂ a) (c : Comp pqAtomicOps pqPrfHmacIface Γ₁ t),
      canonPrfHmacC tightWidths (compRename ξ' c) = compRename ξ' (canonPrfHmacC tightWidths c) := by
    intro Γ₁ Γ₂ t ξ' c
    induction c generalizing Γ₂ with
    | ret _ | sample _ _ => rfl
    | query g e => exact canonPrfHmacQ_compRename ξ' g e
    | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
    | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
    | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
    | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
    | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
    | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
    | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
    | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
    | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
    | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)
  exact (congrArg (reSampC f) (hM ξ c0)).trans (reSampC_compRename f ξ _)

private theorem reSampC_mapQ_canonHm_compRename (f : SampFn pqPrfHmacIface)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfHmacIface Δ₁ τ) :
    reSampC f (mapQueryComp (fun {_Γ} g e => canonPrfHmacQuery tightWidths g e) (compRename ξ c0)) =
      compRename ξ (reSampC f (mapQueryComp (fun {_Γ} g e => canonPrfHmacQuery tightWidths g e) c0)) :=
  reSampC_canonHm_compRename f ξ c0

private theorem wireEval_canonHm_shadowFstC (f : SampFn pqPrfHmacIface)
    {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqPrfHmacIface (σR :: Γ) r) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfHmacC tightWidths (shadowFstC c))) (.cons st ρ) =
      wireEval (reSampC f (canonPrfHmacC tightWidths c)) (.cons st.1 ρ) := by
  dsimp only [shadowFstC, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval, env_get_zero]
  simp only [pure_bind]
  exact (congrArg (fun k => wireEval k (.cons st.1 (.cons st ρ)))
    (reSampC_canonHm_compRename f _ c)).trans
    (wireEval_compRename _ _ _ _ fun v => by cases v with | zero => rfl | succ _ => rfl)

private theorem wireEval_canonHm_shadowArmC (f : SampFn pqPrfHmacIface)
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfHmacC tightWidths (shadowArmC arm))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (canonPrfHmacC tightWidths arm)) (.cons xv (.cons st.1 ρ)) >>=
        fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2))) := by
  dsimp only [shadowArmC, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
    env_get_zero, env_get_succ]
  simp only [pure_bind]
  refine congrArg (fun m => m >>= fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2))) ?_
  exact (congrArg (fun k => wireEval k (.cons st.1 (.cons xv (.cons st ρ))))
    (reSampC_canonHm_compRename f _ arm)).trans
    (wireEval_compRename _ _ _ _ fun v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ _ => rfl)

private theorem wireEval_canonHm_shadowBindC (f : SampFn pqPrfHmacIface)
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfHmacC tightWidths (shadowBindC pre post))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (canonPrfHmacC tightWidths pre)) (.cons xv (.cons st.1 (.cons st.2 ρ))) >>=
        fun (p : t.denote × sh.denote) =>
          wireEval (reSampC f (canonPrfHmacC tightWidths post)) (.cons p.1 (.cons xv (.cons st.1 ρ))) >>=
            fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2))) := by
  dsimp only [shadowBindC, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
    env_get_zero, env_get_succ]
  simp only [pure_bind]
  refine congrArg₂ (· >>= ·) ?_ (funext fun p => ?_)
  · exact (congrArg (fun k => wireEval k (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ)))))
      (reSampC_canonHm_compRename f _ pre)).trans
      (wireEval_compRename _ _ (.cons xv (.cons st.1 (.cons st.2 ρ))) _ fun v => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)
  · refine congrArg (fun m => m >>= fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2))) ?_
    exact (congrArg (fun k => wireEval k (.cons p.1 (.cons p (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ)))))))
      (reSampC_canonHm_compRename f _ post)).trans
      (wireEval_compRename _ _ (.cons p.1 (.cons xv (.cons st.1 ρ))) _ fun v => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)

private theorem wireEval_canonHm_lift1 (f : SampFn pqPrfHmacIface) {a r : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ a) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfHmacC tightWidths
      (.bind (.ret e) (compRename (Γ := [a]) (Δ := a :: Γ) (fun | .zero => .zero) c)))) ρ =
      wireEval (reSampC f (canonPrfHmacC tightWidths c)) (.cons (e.eval ρ) .nil) := by
  dsimp only [canonPrfHmacC, mapQueryComp, reSampC, wireEval]; simp only [pure_bind]
  exact (congrArg (fun k => wireEval k (.cons (e.eval ρ) ρ))
    (reSampC_canonHm_compRename f (Δ₁ := [a]) (Δ₂ := a :: Γ) (fun | .zero => .zero) c)).trans
    (wireEval_compRename _ _ (.cons (e.eval ρ) .nil) _ fun v => by cases v with | zero => rfl | succ u => nomatch u)

private theorem wireEval_canonHm_liftM5Comp1 (f : SampFn pqPrfHmacIface) {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfHmacC tightWidths
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
        tlPrfHmac c e))) ρ =
      wireEval (reSampC f (canonPrfHmacC tightWidths (mapComp tlPrfHmac c)))
        (.cons (e.eval ρ) .nil) := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1,
    canonPrfHmacC, mapQueryComp, reSampC, wireEval]
  simp only [pure_bind]
  exact (congrArg (fun k => wireEval k (.cons (e.eval ρ) ρ))
    (reSampC_canonHm_compRename f (Δ₁ := [embedTy a]) (Δ₂ := embedTy a :: Γ)
      (fun | .zero => .zero) (mapComp tlPrfHmac c))).trans
    (wireEval_compRename _ _ (.cons (e.eval ρ) .nil) _ fun v => by
      cases v with | zero => rfl | succ u => nomatch u)

private theorem wireEval_canonHm_bind (f : SampFn pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ a) (k : Comp pqAtomicOps pqPrfHmacIface (a :: Γ) b)
    (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfHmacC tightWidths (.bind c k))) ρ =
      (wireEval (reSampC f (canonPrfHmacC tightWidths c)) ρ >>=
        fun x => wireEval (reSampC f (canonPrfHmacC tightWidths k)) (.cons x ρ)) := rfl

private theorem support_wireEval_canonHm_bind (f : SampFn pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrfHmacIface Γ a} {k : Comp pqAtomicOps pqPrfHmacIface (a :: Γ) b}
    {ρ : Env Γ} {y : b.denote}
    (hy : y ∈ support (wireEval (reSampC f (canonPrfHmacC tightWidths (.bind c k))) ρ)) :
    ∃ x ∈ support (wireEval (reSampC f (canonPrfHmacC tightWidths c)) ρ),
      y ∈ support (wireEval (reSampC f (canonPrfHmacC tightWidths k)) (.cons x ρ)) := by
  change y ∈ support (wireEval (reSampC f (canonPrfHmacC tightWidths c)) ρ >>= fun x =>
    wireEval (reSampC f (canonPrfHmacC tightWidths k)) (.cons x ρ)) at hy
  rwa [mem_support_bind_iff] at hy

private theorem support_wireEval_canonHm_ret (f : SampFn pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (hy : y ∈ support (wireEval (reSampC f (canonPrfHmacC tightWidths (.ret e))) ρ)) :
    y = e.eval ρ := by
  change y ∈ support (pure (e.eval ρ)) at hy; rwa [support_pure, Set.mem_singleton_iff] at hy

end QueriesLeaveBase

/-! ## §2. HMAC-PRF Query Weights, `evalHmPrim`, & `MuKeysOK` Helpers -/

section HmHelpers

private abbrev wtHmPrf : AuthPTag ⊕ ℕ+ → ℕ
  | .inl _ => 0
  | .inr _ => 1

private abbrev hmP0 (fp : SampFn pqPrfHmacIface) :
    (unifSpec + wireSpec (reSampI pqPrfHmacIface fp)).Domain → Bool :=
  wirePred ((pqPrfHmacWireSecW tightWidths).reSamp fp) (intChalPreds 0)

private theorem hmP0_inl (fp : SampFn pqPrfHmacIface) (u0 : ℕ) : ¬(hmP0 fp (.inl u0) = true) := by
  simp [hmP0, wirePred]

private theorem hmP0_wt (fp : SampFn pqPrfHmacIface) (g : pqPrfHmacIface.Tag)
    (x : (pqPrfHmacIface.dom g).denote) (h : hmP0 fp (.inr ⟨g, x⟩) = true) : 1 ≤ wtHmPrf g := by
  rcases g with _ | _
  · dsimp [hmP0, wirePred, Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec.reSamp,
      pqPrfHmacWireSecW, intChalPreds] at h
    cases h
  · exact le_rfl

private theorem canonHmReSamp_queries_wtPrf (fp : SampFn pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    (reSampC fp (canonPrfHmacC tightWidths c)).queries (I := reSampI pqPrfHmacIface fp)
      wtHmPrf (fun _ => 0) = c.queries wtHmPrf (fun _ => 0) :=
  (queries_reSampC fp wtHmPrf (fun _ => 0) (canonPrfHmacC tightWidths c)).trans
    (CanonComp.canonPrfHmacC_queries tightWidths (fun _ => rfl) (fun _ => rfl) c)

private theorem mapComp_tlPrfHmac_liftPrim_wtHmPrf_zero {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (mapComp tlPrfHmac (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c)).queries
      wtHmPrf (fun _ => 0) = 0 := by
  induction c with
  | ret _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, Comp.queries, ih1, ih2]
  | sample s _ =>
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, mapSampCast]
      cases s <;> rfl
  | query g _ => cases g <;> rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, Comp.queries, ih]

private noncomputable def evalHmPrim {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :
    OracleComp (unifSpec + wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw))) (embedTy t).denote :=
  wireEval (reSampC (pqBaseSampFn w hw)
    (canonPrfHmacC tightWidths (mapComp tlPrfHmac
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c)))) ρ

private theorem evalHmPrim_eq {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :
    evalHmPrim hw c ρ = wireEval (reSampC (pqBaseSampFn w hw)
      (canonPrfHmacC tightWidths (mapComp tlPrfHmac
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c)))) ρ := rfl

private theorem support_evalHmPrim_ret {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {e : Expr pqxdhOps Γ t} {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : y ∈ support (evalHmPrim hw (.ret e) ρ)) : y = (mapExpr e).eval ρ := by
  change y ∈ support (pure ((mapExpr e).eval ρ)) at hy; rwa [support_pure, Set.mem_singleton_iff] at hy

private theorem support_evalHmPrim_letV_keep {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : y ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ)) :
    ∃ x, x = (mapExpr e).eval ρ ∧ y ∈ support (evalHmPrim hw (k .zero) (.cons x ρ)) :=
  ⟨(mapExpr e).eval ρ, rfl, by
    change y ∈ support (pure ((mapExpr e).eval ρ) >>= fun x => evalHmPrim hw (k .zero) (.cons x ρ)) at hy
    rwa [pure_bind] at hy⟩

private theorem support_evalHmPrim_bindV {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : y ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV c k) ρ)) :
    ∃ x ∈ support (evalHmPrim hw c ρ), y ∈ support (evalHmPrim hw (k .zero) (.cons x ρ)) := by
  change y ∈ support (evalHmPrim hw c ρ >>= fun x => evalHmPrim hw (k .zero) (.cons x ρ)) at hy
  rwa [mem_support_bind_iff] at hy

private theorem support_evalHmPrim_ite {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps pqPrimIface Γ t}
    {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : y ∈ support (evalHmPrim hw (.ite b c d) ρ)) :
    ((mapExpr b).eval ρ = true ∧ y ∈ support (evalHmPrim hw c ρ)) ∨
      ((mapExpr b).eval ρ = false ∧ y ∈ support (evalHmPrim hw d ρ)) := by
  change y ∈ support (if (mapExpr b).eval ρ = true then evalHmPrim hw c ρ else evalHmPrim hw d ρ) at hy
  cases hb : (mapExpr b).eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
  · exact Or.inr ⟨rfl, hy⟩
  · exact Or.inl ⟨rfl, hy⟩

private theorem support_evalHmPrim_caseOptV {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ b}
    {s : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : y ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV e n s) ρ)) :
    ((mapExpr e).eval ρ = none ∧ y ∈ support (evalHmPrim hw n ρ)) ∨
      (∃ x, (mapExpr e).eval ρ = some x ∧ y ∈ support (evalHmPrim hw (s .zero) (.cons x ρ))) := by
  dsimp only [evalHmPrim, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp,
    canonPrfHmacC, mapQueryComp, reSampC, wireEval] at hy
  cases he : (mapExpr e).eval ρ with
  | none => rw [he] at hy; exact Or.inl ⟨rfl, hy⟩
  | some x => rw [he] at hy; exact Or.inr ⟨x, rfl, hy⟩

private theorem evalHmPrim_queriesLeave_zero {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) (rem : ℕ) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun x r => r = rem ∧ x ∈ support (evalHmPrim hw c ρ))
      (evalHmPrim hw c ρ) rem :=
  queriesLeave_of_zero
    ((wireEval_weighted_queryBound (P := fun q => hmP0 (pqBaseSampFn w hw) q = true) wtHmPrf
      (hmP0_inl _) (hmP0_wt _) _ _).mono
      ((canonHmReSamp_queries_wtPrf (pqBaseSampFn w hw) _).trans
        (mapComp_tlPrfHmac_liftPrim_wtHmPrf_zero c)).le)
    (fun _ hx => ⟨rfl, hx⟩)

private def MuKeysOK (ks : List ((embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy).denote ×
    (ℕ × (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy).denote))) : Prop :=
  (∀ e ∈ ks, e.2.1 < ks.length) ∧
  (∀ e₁ ∈ ks, ∀ e₂ ∈ ks, e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1)

private theorem muKeysOK_nil : MuKeysOK [] := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem muKeysOK_cons {ks} (h : MuKeysOK ks)
    (i : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy).denote)
    (mk : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy).denote) :
    MuKeysOK ((i, (ks.length, mk)) :: ks) := by
  constructor
  · intro e he; rcases List.mem_cons.mp he with rfl | hm
    · exact Nat.lt_succ_self ks.length
    · exact Nat.lt_succ_of_lt (h.1 e hm)
  · intro e₁ he₁ e₂ he₂ heq
    rcases List.mem_cons.mp he₁ with rfl | hm₁ <;> rcases List.mem_cons.mp he₂ with rfl | hm₂
    · rfl
    · exfalso; exact Nat.ne_of_lt (h.1 e₂ hm₂) heq.symm
    · exfalso; exact Nat.ne_of_lt (h.1 e₁ hm₁) heq
    · exact h.2 e₁ hm₁ e₂ hm₂ heq

private theorem dec_true_iff {p : Prop} (h : Decidable p) : @decide p h = true ↔ p :=
  ⟨@of_decide_eq_true p h, @decide_eq_true p h⟩

private theorem muKeyIdEq_eval_iff {Γ : List (Ty pqSig)}
    (e₁ e₂ : Expr pqxdhOps Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy)
    (env : Env (embedCtx Γ)) :
    (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdEq e₁ e₂)).eval env = true ↔
      (mapExpr e₁).eval env = (mapExpr e₂).eval env := by
  dsimp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr, embedTy, embedVar, Expr.eval,
    Ty.denote, env_get_zero, env_get_succ]
  generalize (mapExpr e₁).eval env = x; generalize (mapExpr e₂).eval env = y
  rcases x with (⟨ax, bx⟩ | (⟨ax, bx⟩ | (⟨ax, bx, cx⟩ | ⟨ax, bx, cx⟩))) | nx <;>
    rcases y with (⟨ay, by_⟩ | (⟨ay, by_⟩ | (⟨ay, by_, cy⟩ | ⟨ay, by_, cy⟩))) | ny <;> simp
  · exact and_congr (dec_true_iff _) (dec_true_iff _)
  · exact and_congr (dec_true_iff _) (dec_true_iff _)
  · exact and_congr (dec_true_iff _) (and_congr (dec_true_iff _) (dec_true_iff _))
  · exact and_congr (dec_true_iff _) (and_congr (dec_true_iff _) (dec_true_iff _))
  · exact dec_true_iff _

private theorem foldr_ite_cons_length_le {α : Type} (p : α → List α → Bool) :
    ∀ (xs : List α), (xs.foldr (fun x acc => if p x acc then acc else x :: acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
      have ih := foldr_ite_cons_length_le p xs
      simp only [List.foldr_cons, List.length_cons]
      split_ifs <;> simp [List.length_cons] <;> omega

private theorem support_hmKeyIdC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy))
    (ρ : Env (embedCtx Γ))
    (v : (embedTy (.prod (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy)
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)).denote)
    (hv : v ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmKeyIdC K a) ρ)) :
    let av := (mapExpr a).eval ρ; let i := av.1; let st := av.2
    MuKeysOK st.1 →
      MuKeysOK v.2.1 ∧ (∀ e ∈ st.1, e ∈ v.2.1) ∧ (i, v.1) ∈ v.2.1 ∧
      v.2.2.1 = st.2.1 ∧ v.2.2.2.1 = st.2.2.1 := by
  intro av i st hOK
  unfold evalHmPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmKeyIdC at hv
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, canonPrfHmacC,
    mapQueryComp, reSampC, wireEval, pure_bind] at hv
  split at hv
  · rw [mem_support_bind_iff] at hv; obtain ⟨mk, -, hv1⟩ := hv
    simp only [support_pure, Set.mem_singleton_iff] at hv1; subst hv1
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend]
    dsimp_eval
    exact ⟨muKeysOK_cons hOK i mk, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, rfl, rfl⟩
  · next e' he' =>
    simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys] at he' ⊢
    dsimp_eval_at he'; dsimp_eval
    have hmem : e' ∈ st.1 := List.mem_of_mem_take (List.mem_of_find?_eq_some he')
    have hpred := List.find?_some he'
    have heq : e'.1 = i := by
      have h0 := (muKeyIdEq_eval_iff _ _ _).mp hpred
      dsimp only [mapExpr, embedVar, Expr.eval, env_get_zero, env_get_succ] at h0; exact h0
    exact ⟨hOK, fun _ h => h, heq ▸ hmem, rfl, rfl⟩

private theorem support_hmForgeIdC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod .nat (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy
      (.prod (_root_.SignalPqxdh.LegacyCosted.B 8318) (.prod (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxWireLen)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)))))
    (ρ : Env (embedCtx Γ)) (mst' : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy).denote)
    (hv : mst' ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmForgeIdC K a) ρ)) :
    let st0 := ((mapExpr a).eval ρ).2.2.2.2
    MuKeysOK st0.1 →
      MuKeysOK mst'.1 ∧ (∀ e ∈ st0.1, e ∈ mst'.1) ∧
      mst'.2.1 = st0.2.1 ∧ mst'.2.2.1.length ≤ st0.2.2.1.length + 1 := by
  intro st0 hOK
  unfold evalHmPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmForgeIdC at hv
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, canonPrfHmacC,
    mapQueryComp, reSampC, wireEval, pure_bind] at hv
  split at hv
  · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp_eval
    exact ⟨hOK, fun _ h => h, rfl, Nat.le_succ _⟩
  · rw [mem_support_bind_iff] at hv; obtain ⟨kr, hkr, hv⟩ := hv
    have hK := support_hmKeyIdC K hw _ _ kr (by exact hkr) (by dsimp_eval; exact hOK)
    dsimp_eval_at hK
    split at hv
    · split at hv
      · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
        dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend, List.length_cons]
        dsimp_eval; exact ⟨hK.1, hK.2.1, hK.2.2.2.1, by rw [hK.2.2.2.2]; exact le_rfl⟩
      · rw [mem_support_bind_iff] at hv; obtain ⟨_, -, hv⟩ := hv
        simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
        dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend]
        dsimp_eval; exact ⟨hK.1, hK.2.1, hK.2.2.2.1, by rw [hK.2.2.2.2]; exact Nat.le_succ _⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp_eval
      exact ⟨hK.1, hK.2.1, hK.2.2.2.1, by rw [hK.2.2.2.2]; exact Nat.le_succ _⟩

private theorem support_hmForgeC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod .nat (.prod .nat (.prod (_root_.SignalPqxdh.LegacyCosted.B 8318)
      (.prod (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxWireLen)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)))))
    (ρ : Env (embedCtx Γ)) (mst' : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy).denote)
    (hv : mst' ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmForgeC K a) ρ)) :
    let st0 := ((mapExpr a).eval ρ).2.2.2.2
    MuKeysOK st0.1 →
      MuKeysOK mst'.1 ∧ (∀ e ∈ st0.1, e ∈ mst'.1) ∧
      mst'.2.1 = st0.2.1 ∧ mst'.2.2.1.length ≤ st0.2.2.1.length + 1 := by
  intro st0 hOK
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmForgeC at hv
  obtain ⟨va, hva, hv⟩ := support_evalHmPrim_letV_keep hv
  have hF := support_hmForgeIdC K hw _ _ mst' hv (by dsimp_eval; rw [hva]; exact hOK)
  dsimp_eval_at hF; rwa [hva] at hF

private theorem support_hmEncPreIdC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod .nat (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy
      (.prod (_root_.SignalPqxdh.LegacyCosted.B 8318) (.prod (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxMsgLen)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)))))
    (ρ : Env (embedCtx Γ)) (e : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPreTy).denote)
    (hv : e ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmEncPreIdC K a) ρ)) :
    let av := (mapExpr a).eval ρ; let jt := av.1; let st0 := av.2.2.2.2
    MuKeysOK st0.1 → st0.2.1.length < K →
      match e with
      | .inl (_, mst') =>
          MuKeysOK mst'.1 ∧ (∀ ek ∈ st0.1, ek ∈ mst'.1) ∧ (∀ ec ∈ st0.2.1, ec ∈ mst'.2.1) ∧
          mst'.2.1.length ≤ st0.2.1.length + 1 ∧ mst'.2.2.1 = st0.2.2.1
      | .inr ((i', r', _, _, st1), tag?) =>
          MuKeysOK st1.1 ∧ (∀ ek ∈ st0.1, ek ∈ st1.1) ∧ (∃ mk, (i', (r', mk)) ∈ st1.1) ∧
          (∀ ec ∈ st0.2.1, ec.1 ≠ i') ∧ st1.2.1 = st0.2.1 ∧ st1.2.2.1 = st0.2.2.1 ∧
          (tag? = none → r' = jt) := by
  intro av jt st0 hOK hChalLt
  unfold evalHmPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmEncPreIdC at hv
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, canonPrfHmacC,
    mapQueryComp, reSampC, wireEval, pure_bind] at hv
  split at hv
  · next hfind =>
    have hNoChal : ∀ ec ∈ st0.2.1, ec.1 ≠ av.2.1 := by
      intro ec hec heq
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal] at hfind
      dsimp_eval_at hfind
      rw [List.take_of_length_le hChalLt.le] at hfind
      exact List.find?_eq_none.mp hfind ec hec ((muKeyIdEq_eval_iff _ _ _).mpr (by dsimp_eval; exact heq))
    rw [mem_support_bind_iff] at hv; obtain ⟨kr, hkr, hv⟩ := hv
    have hK := support_hmKeyIdC K hw _ _ kr (by exact hkr) (by dsimp_eval; exact hOK)
    dsimp_eval_at hK
    rw [mem_support_bind_iff] at hv; obtain ⟨ct, -, hv⟩ := hv
    split at hv
    · rw [mem_support_bind_iff] at hv; obtain ⟨_, -, hv⟩ := hv
      simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp_eval
      exact ⟨hK.1, hK.2.1, ⟨kr.1.2, hK.2.2.1⟩, hNoChal, hK.2.2.2.1, hK.2.2.2.2, fun h => nomatch h⟩
    · split at hv
      · next hreq =>
        simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
        have hrjt : kr.1.1 = jt := by
          dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq] at hreq
          dsimp_eval_at hreq; exact of_decide_eq_true hreq
        dsimp_eval
        exact ⟨hK.1, hK.2.1, ⟨kr.1.2, hK.2.2.1⟩, hNoChal, hK.2.2.2.1, hK.2.2.2.2, fun _ => hrjt⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
        dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend, List.length_cons]
        dsimp_eval
        exact ⟨hK.1, hK.2.1, fun _ h => List.mem_cons_of_mem _ (hK.2.2.2.1 ▸ h),
          by rw [hK.2.2.2.1]; exact le_rfl, hK.2.2.2.2⟩
  · next e' _ =>
    simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp_eval
    exact ⟨hOK, fun _ h => h, fun _ h => h, Nat.le_succ _, rfl⟩

private theorem mapExpr_pair_snd {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e₁ : Expr pqxdhOps Γ a) (e₂ : Expr pqxdhOps Γ b) (ρ : Env (embedCtx Γ)) :
    ((mapExpr (.pair e₁ e₂)).eval ρ).2 = (mapExpr e₂).eval ρ := rfl

private theorem mapExpr_var_eval {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (v : Var Γ t) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.var v)).eval ρ = ρ.get (embedVar v) := rfl

attribute [local irreducible] evalHmPrim

private theorem support_hmEncPreC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod .nat (.prod .nat (.prod (_root_.SignalPqxdh.LegacyCosted.B 8318)
      (.prod (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxMsgLen)
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)))))
    (ρ : Env (embedCtx Γ)) (e : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPreTy).denote)
    (hv : e ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmEncPreC K a) ρ)) :
    let av := (mapExpr a).eval ρ; let jt := av.1; let st0 := av.2.2.2.2
    MuKeysOK st0.1 → st0.2.1.length < K →
      match e with
      | .inl (_, mst') =>
          MuKeysOK mst'.1 ∧ (∀ ek ∈ st0.1, ek ∈ mst'.1) ∧ (∀ ec ∈ st0.2.1, ec ∈ mst'.2.1) ∧
          mst'.2.1.length ≤ st0.2.1.length + 1 ∧ mst'.2.2.1 = st0.2.2.1
      | .inr ((i', r', _, _, st1), tag?) =>
          MuKeysOK st1.1 ∧ (∀ ek ∈ st0.1, ek ∈ st1.1) ∧ (∃ mk, (i', (r', mk)) ∈ st1.1) ∧
          (∀ ec ∈ st0.2.1, ec.1 ≠ i') ∧ st1.2.1 = st0.2.1 ∧ st1.2.2.1 = st0.2.2.1 ∧
          (tag? = none → r' = jt) := by
  intro av jt st0 hOK hChalLt
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmEncPreC at hv
  obtain ⟨va, hva, hv⟩ := support_evalHmPrim_letV_keep hv
  have hE := support_hmEncPreIdC K hw _ _ e hv (by dsimp_eval; rw [hva]; exact hOK)
    (by dsimp_eval; rw [hva]; exact hChalLt)
  rcases e with ⟨ct?, mst'⟩ | ⟨⟨i', r', ad', ct', st1⟩, tag?⟩
  · simp only [mapExpr, embedVar, Expr.eval, env_get_zero,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, hva] at hE
    exact hE
  · simp only [mapExpr, embedVar, Expr.eval, env_get_zero,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, hva] at hE
    exact hE

private theorem support_encPostC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encContTy
      (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (ρ : Env (embedCtx Γ))
    (res : (embedTy (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxWireLen))
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)).denote)
    (hv : res ∈ support (evalHmPrim hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPostC K a) ρ)) :
    let av := (mapExpr a).eval ρ; let i' := av.1.1; let st1 := av.1.2.2.2.2
    res.2.1 = st1.1 ∧
    (∃ e0, res.2.2.1 = e0 :: st1.2.1 ∧ e0.1 = i') ∧
    res.2.2.2.1.length ≤ st1.2.2.1.length := by
  intro av i' st1
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPostC at hv
  obtain ⟨ea, hea, hv⟩ := support_evalHmPrim_letV_keep hv
  obtain ⟨ec, hec, hv⟩ := support_evalHmPrim_letV_keep hv
  obtain ⟨_, -, hv⟩ := support_evalHmPrim_letV_keep hv
  obtain ⟨ei, hei, hv⟩ := support_evalHmPrim_letV_keep hv
  iterate 3 (obtain ⟨_, -, hv⟩ := support_evalHmPrim_letV_keep hv)
  obtain ⟨est, hest, hv⟩ := support_evalHmPrim_letV_keep hv
  iterate 2 (obtain ⟨_, -, hv⟩ := support_evalHmPrim_letV_keep hv)
  obtain ⟨efa, hefa, hv⟩ := support_evalHmPrim_letV_keep hv
  obtain ⟨_, -, hv⟩ := support_evalHmPrim_letV_keep hv
  have hec_eq : ec = av.1 := by dsimp_eval_at hec; rw [hec, hea]
  have hei_eq : ei = i' := by dsimp_eval_at hei; rw [hei, hec_eq]
  have hest_eq : est = st1 := by dsimp_eval_at hest; rw [hest, hec_eq]
  have hefa_eq : efa.1 = st1.2.2.1 := by
    have h1 := congrArg Prod.fst hefa
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend] at h1
    dsimp_eval_at h1; rw [h1, hest_eq]
  have hret := congrArg Prod.snd (support_evalHmPrim_ret hv)
  rw [mapExpr_pair_snd] at hret
  rw [hret]
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend]
  dsimp_eval
  refine ⟨congrArg Prod.fst hest_eq, ⟨_, by rw [hest_eq], hei_eq⟩, ?_⟩
  refine (foldr_ite_cons_length_le _ _).trans ((List.length_take_le' K _).trans ?_)
  dsimp_eval; rw [hefa_eq]

end HmHelpers

/-! ## §3. Unified 3-Arm Audit-M5 `QueriesLeave` Invariant & Per-Arm Proofs -/

section ThreeArmProof

private abbrev HmStM5 : Ty pqAtomicSig := intShadowStHTy

private noncomputable def m5ArmPendLen : intArmAtomicTy.denote → ℕ
  | .inl aSt => aSt.2.2.2.2.2.2.1.length
  | .inr _ => 0

private noncomputable def m5PendLen (st : HmStM5.denote) : ℕ := m5ArmPendLen st.1.2

private def M5ArmInv (onUsed chalRem : ℕ) : intArmAtomicTy.denote → Prop
  | .inl aSt =>
      let mst := aSt.2.2.2.2
      chalRem ≤ 1 ∧ MuKeysOK mst.1 ∧ mst.2.1.length ≤ onUsed ∧
      (chalRem = 0 → ∃ ek ∈ mst.1, ek.2.1 = aSt.1 ∧ ∃ ec ∈ mst.2.1, ec.1 = ek.1)
  | .inr (.inl sSt) =>
      chalRem ≤ 1 ∧ (sSt.2.1 ≤ sSt.1 → chalRem = 1)
  | .inr (.inr _) =>
      chalRem ≤ 1

private theorem m5ArmInv_mono_on {on₁ on₂ chalRem : ℕ} {arm : intArmAtomicTy.denote}
    (hle : on₁ ≤ on₂) (h : M5ArmInv on₁ chalRem arm) : M5ArmInv on₂ chalRem arm := by
  rcases arm with aSt | sSt | bSt
  · exact ⟨h.1, h.2.1, h.2.2.1.trans hle, h.2.2.2⟩
  · exact h
  · exact h

private theorem m5ArmInv_bumpSendCount {onUsed chalRem : ℕ} {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ intArmStateTy) (ρ : Env (embedCtx Γ))
    (h : M5ArmInv onUsed chalRem ((mapExpr e).eval ρ)) :
    let arm' : intArmAtomicTy.denote := (mapExpr (bumpSendCountIfSE e)).eval ρ
    M5ArmInv (onUsed + 1) chalRem arm' ∧ m5ArmPendLen arm' = m5ArmPendLen ((mapExpr e).eval ρ) := by
  dsimp only [bumpSendCountIfSE, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum,
    mapExpr, Expr.eval]
  generalize (mapExpr e).eval ρ = x at h ⊢
  rcases x with aSt | sSt | bSt
  · exact ⟨m5ArmInv_mono_on (Nat.le_succ _) h, rfl⟩
  · dsimp only [M5ArmInv, m5ArmPendLen,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSMk,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSSIdx,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSSendCount,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSNonB2,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSForged,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
      mapExpr, embedVar, Expr.eval, Env.get] at h ⊢
    exact ⟨⟨h.1, fun hle => h.2 (Nat.le_of_succ_le hle)⟩, rfl⟩
  · exact ⟨h, rfl⟩

private theorem m5ArmInv_addNonB2 {onUsed chalRem : ℕ} {Γ : List (Ty pqAtomicSig)}
    (eArm : Expr pqAtomicOps Γ intArmAtomicTy) (eRk : Expr pqAtomicOps Γ (ReductionDsl.PB 32))
    (ρ : Env Γ) (h : M5ArmInv onUsed chalRem (eArm.eval ρ)) :
    let arm' : intArmAtomicTy.denote := (addNonB2IfSBAtomicE eArm eRk).eval ρ
    M5ArmInv onUsed chalRem arm' ∧ m5ArmPendLen arm' = m5ArmPendLen (eArm.eval ρ) := by
  have hev : (addNonB2IfSBAtomicE eArm eRk).eval ρ =
      (mapExpr (addNonB2IfSBE (Γ := [intArmStateTy, _root_.SignalPqxdh.LegacyCosted.B 32])
        (.var .zero) (.var (.succ .zero)))).eval
        (.cons (eArm.eval ρ) (.cons (eRk.eval ρ) .nil)) := by
    dsimp only [addNonB2IfSBAtomicE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2,
      Expr.eval]
    rw [show (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename Var.succ eArm).eval
        (.cons (eRk.eval ρ) ρ) = eArm.eval ρ from
      Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval _ _ _ _ (fun _ => rfl)]
    exact Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval _ _ _ _
      (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v') => nomatch v')
  intro arm'
  change M5ArmInv onUsed chalRem ((addNonB2IfSBAtomicE eArm eRk).eval ρ) ∧
    m5ArmPendLen ((addNonB2IfSBAtomicE eArm eRk).eval ρ) = m5ArmPendLen (eArm.eval ρ)
  rw [hev]
  generalize eArm.eval ρ = arm at h ⊢
  generalize eRk.eval ρ = rk
  rcases arm with aSt | sSt | bSt <;> exact ⟨h, rfl⟩

/-- Closed evaluator for `Comp pqxdhOps pqPrfHmacIface` lifted through `tlPrfHmac` + `canonPrfHmacC` + `reSampC`. -/
private noncomputable def evalHmM5 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t) (ρ : Env (embedCtx Γ)) :
    OracleComp (unifSpec + wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw))) (embedTy t).denote :=
  wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths (mapComp tlPrfHmac c))) ρ

private theorem evalHmM5_eq {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t) (ρ : Env (embedCtx Γ)) :
    evalHmM5 hw c ρ =
      wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths (mapComp tlPrfHmac c))) ρ := rfl

private theorem evalHmM5_liftPrim {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c) ρ =
      evalHmPrim hw c ρ := rfl

private theorem evalHmM5_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (ρ : Env (embedCtx Γ)) :
    evalHmM5 hw (.ret e) ρ = pure ((mapExpr e).eval ρ) := rfl

private theorem evalHmM5_letV {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ =
      evalHmM5 hw (k .zero) (.cons ((mapExpr e).eval ρ) ρ) := pure_bind _ _

private theorem evalHmM5_bindV {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV c k) ρ =
      (evalHmM5 hw c ρ >>= fun x => evalHmM5 hw (k .zero) (.cons x ρ)) := rfl

private theorem evalHmM5_ite {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t)
    (ρ : Env (embedCtx Γ)) :
    evalHmM5 hw (.ite b c d) ρ =
      if (mapExpr b).eval ρ = true then evalHmM5 hw c ρ else evalHmM5 hw d ρ := rfl

private theorem evalHmM5_caseOptV {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ b)
    (s : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV e n s) ρ =
      match (mapExpr e).eval ρ with | none => evalHmM5 hw n ρ | some x => evalHmM5 hw (s .zero) (.cons x ρ) := by
  dsimp only [evalHmM5, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    mapComp, canonPrfHmacC, mapQueryComp, reSampC, wireEval]
  cases (mapExpr e).eval ρ <;> rfl

private theorem evalHmM5_caseSumV {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b t : Ty pqSig}
    (e : Expr pqxdhOps Γ (.sum a b))
    (l : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) t)
    (r : Var (b :: Γ) b → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (b :: Γ) t)
    (ρ : Env (embedCtx Γ)) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV e l r) ρ =
      match (mapExpr e).eval ρ with
      | .inl x => evalHmM5 hw (l .zero) (.cons x ρ)
      | .inr y => evalHmM5 hw (r .zero) (.cons y ρ) := by
  dsimp only [evalHmM5, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    mapComp, canonPrfHmacC, mapQueryComp, reSampC, wireEval]
  cases (mapExpr e).eval ρ <;> rfl

private theorem evalHmM5_caseOptV_none {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ b)
    (s : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) (he : (mapExpr e).eval ρ = none) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV e n s) ρ =
      evalHmM5 hw n ρ := by
  rw [evalHmM5_caseOptV, he]

private theorem evalHmM5_caseOptV_some {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ b)
    (s : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {x : (embedTy a).denote} (he : (mapExpr e).eval ρ = some x) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV e n s) ρ =
      evalHmM5 hw (s .zero) (.cons x ρ) := by
  rw [evalHmM5_caseOptV, he]

private theorem evalHmM5_caseSumV_inl {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b c : Ty pqSig}
    (e : Expr pqxdhOps Γ (.sum a b))
    (l : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) c)
    (r : Var (b :: Γ) b → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (b :: Γ) c)
    (ρ : Env (embedCtx Γ)) {x : (embedTy a).denote} (he : (mapExpr e).eval ρ = .inl x) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV e l r) ρ =
      evalHmM5 hw (l .zero) (.cons x ρ) := by
  rw [evalHmM5_caseSumV, he]

private theorem evalHmM5_caseSumV_inr {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b c : Ty pqSig}
    (e : Expr pqxdhOps Γ (.sum a b))
    (l : Var (a :: Γ) a → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) c)
    (r : Var (b :: Γ) b → Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface (b :: Γ) c)
    (ρ : Env (embedCtx Γ)) {y : (embedTy b).denote} (he : (mapExpr e).eval ρ = .inr y) :
    evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV e l r) ρ =
      evalHmM5 hw (r .zero) (.cons y ρ) := by
  rw [evalHmM5_caseSumV, he]

private theorem ite_true_eq {α : Sort*} (a b : α) : (if true = true then a else b) = a := rfl
private theorem ite_false_eq {α : Sort*} (a b : α) : (if false = true then a else b) = b := rfl

private theorem m5IntShadowBind_queriesLeave {S : Setup} (fp : SampFn pqPrfHmacIface)
    {arg t : Ty pqAtomicSig}
    (pre : Comp pqAtomicOps pqPrfHmacIface [arg, intShadowStTy, shA, (authCodec S).Q] (.prod t shA))
    (post : Comp pqAtomicOps pqPrfHmacIface [t, arg, intShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStTy))
    (xv : arg.denote) (st : HmStM5.denote) (t0 : AuthQuery S) {rem : ℕ}
    {Mid : (t.denote × shA.denote) → ℕ → Prop}
    {Post : ((authCodec S).R.prod HmStM5).denote → ℕ → Prop}
    (hPre : QueriesLeave (hmP0 fp) Mid
      (wireEval (reSampC fp (canonPrfHmacC tightWidths pre))
        (.cons xv (.cons st.1 (.cons st.2 (.cons ((authCodec S).qenc t0) .nil))))) rem)
    (hPost : ∀ p r', Mid p r' → QueriesLeave (hmP0 fp)
      (fun (q0 : (authCodec S).R.denote × intShadowStTy.denote) r'' => Post (q0.1, (q0.2, p.2)) r'')
      (wireEval (reSampC fp (canonPrfHmacC tightWidths post))
        (.cons p.1 (.cons xv (.cons st.1 (.cons ((authCodec S).qenc t0) .nil))))) r') :
    QueriesLeave (hmP0 fp) Post
      (wireEval (reSampC fp (canonPrfHmacC tightWidths (shadowBindC pre post)))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem := by
  dsimp only [HmStM5, intShadowStHTy]
  rw [wireEval_canonHm_shadowBindC]
  exact queriesLeave_bind hPre fun p r' hp =>
    queriesLeave_bind (hPost p r' hp) fun q0 r'' hq0 => queriesLeave_pure _ hq0

private theorem queriesLeave_canonHm_liftM5Comp1 {w : ℕ} (hw : 0 < w) {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {rem : ℕ} {Post : (embedTy r).denote → ℕ → Prop}
    (hc : QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (evalHmM5 hw c (.cons (e.eval ρ) .nil)) rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
          tlPrfHmac c e))) ρ) rem := by
  rw [wireEval_canonHm_liftM5Comp1]; exact hc

private theorem evalHmM5_sampleChal_queriesLeave {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) (ρ : Env (embedCtx Γ)) (rem : ℕ) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun _ r => r = rem)
      (evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal s) ρ) rem :=
  comp_queriesLeave_of_zero (hmP0 (pqBaseSampFn w hw)) wtHmPrf
    (hmP0_inl (pqBaseSampFn w hw)) (hmP0_wt (pqBaseSampFn w hw)) _
    ((canonHmReSamp_queries_wtPrf (pqBaseSampFn w hw) _).trans (by
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal, mapComp, mapSampCast]
      cases s <;> rfl)) ρ rem (fun _ _ => rfl)

private theorem evalHmM5_queryHmacEval_queriesLeave {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 24839)) (ρ : Env (embedCtx Γ))
    {rem : ℕ} (hrem : 1 ≤ rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun _ r => rem - 1 ≤ r)
      (evalHmM5 hw (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.queryHmacEval e) ρ) rem :=
  queriesLeave_of_bound (k := 1)
    ((wireEval_weighted_queryBound (P := fun q => hmP0 (pqBaseSampFn w hw) q = true) wtHmPrf
      (hmP0_inl _) (hmP0_wt _) _ _).mono
      ((canonHmReSamp_queries_wtPrf _ _).trans rfl).le)
    hrem (fun _ _ _ h12 h => le_trans h h12) (fun _ _ => le_rfl)

private theorem m5IntBTagChalC_wtHmPrf_le (K_on : ℕ) {Γ₁ Δ : List (Ty pqSig)}
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    (bSt : Var Γ₁ armBStTy)
    (mkK : Expr pqxdhOps Δ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.mkKeyTy)
    (ad : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 8318))
    (ct : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxWireLen)) :
    (mapComp tlPrfHmac (m5IntBTagChalC K_on bSt mkK ad ct (Δ := Δ))).queries wtHmPrf (fun _ => 0) ≤ 1 := by
  simp [m5IntBTagChalC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.queryHmacEval,
    mapComp, tlPrfHmac, Comp.queries, wtHmPrf]

private theorem evalHmM5_m5IntBTagChalC_queriesLeave {w : ℕ} (hw : 0 < w) (K_on : ℕ)
    {Γ₁ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    (bSt : Var Γ₁ armBStTy)
    (mkK : Expr pqxdhOps Δ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.mkKeyTy)
    (ad : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 8318))
    (ct : Expr pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxWireLen))
    (ρ : Env (embedCtx Δ)) {rem : ℕ} (hrem : 1 ≤ rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun _ r => rem - 1 ≤ r)
      (evalHmM5 hw (m5IntBTagChalC K_on bSt mkK ad ct (Δ := Δ)) ρ) rem :=
  queriesLeave_of_bound (k := 1)
    ((wireEval_weighted_queryBound (P := fun q => hmP0 (pqBaseSampFn w hw) q = true) wtHmPrf
      (hmP0_inl _) (hmP0_wt _) _ _).mono
      ((canonHmReSamp_queries_wtPrf _ _).trans_le (m5IntBTagChalC_wtHmPrf_le K_on bSt mkK ad ct)))
    hrem (fun _ _ _ h12 h => le_trans h h12) (fun _ _ => le_rfl)

attribute [local irreducible] evalHmPrim evalHmM5

private theorem m5IntASendTailHC_queriesLeave {w : ℕ} (hw : 0 < w) (K_on onUsed recvRem chalRem rem : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    (p : Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5SendTy)
    (mst : Var Γ₂ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    (aSt : Var Γ₃ armAStTy)
    (sh : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    (ρ : Env (embedCtx Δ))
    (hOnK : onUsed < K_on)
    (hInv : M5ArmInv onUsed chalRem (.inl (ρ.get (embedVar (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk aSt)))))
    (hRem : m5ArmPendLen (.inl (ρ.get (embedVar (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk aSt)))) +
      recvRem + chalRem ≤ rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun rsh r => ∃ chalRem',
        M5ArmInv (onUsed + 1) chalRem' (.inl rsh.1.2) ∧
        m5ArmPendLen (.inl rsh.1.2) + recvRem + chalRem' ≤ r)
      (evalHmM5 hw (m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)) ρ) rem := by
  let a0 := ρ.get (embedVar (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk aSt))
  have hInv0 : M5ArmInv onUsed chalRem (.inl a0) := hInv
  have hRem0 : a0.2.2.2.2.2.2.1.length + recvRem + chalRem ≤ rem := hRem
  have hChalLt : a0.2.2.2.2.2.1.length < K_on := lt_of_le_of_lt hInv0.2.2.1 hOnK
  unfold m5IntASendTailHC
  rw [evalHmM5_ite]
  split_ifs
  · rw [evalHmM5_bindV]
    refine queriesLeave_bind (evalHmM5_sampleChal_queriesLeave hw _ _ rem) fun _ r1 hr1 => ?_
    subst r1; rw [evalHmM5_bindV]
    refine queriesLeave_bind (evalHmM5_sampleChal_queriesLeave hw _ _ rem) fun _ r2 hr2 => ?_
    subst r2; rw [evalHmM5_bindV, evalHmM5_liftPrim]
    refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun sp? r3 ⟨hr3, _⟩ => ?_
    subst r3; rw [evalHmM5_caseOptV]; dsimp_eval
    cases sp? with
    | none =>
      dsimp only; rw [evalHmM5_ret]; dsimp_eval
      exact queriesLeave_pure _ ⟨chalRem, m5ArmInv_mono_on (Nat.le_succ _) hInv0, hRem0⟩
    | some sp =>
      dsimp only; rw [evalHmM5_letV, evalHmM5_letV, evalHmM5_bindV, evalHmM5_liftPrim]
      refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun ep r4 ⟨hr4, hep⟩ => ?_
      subst r4
      have hEnc := support_hmEncPreC K_on hw _ _ ep hep
        (by
          dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armAMuSt]
          dsimp_eval; exact hInv0.2.1)
        (by
          dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armAMuSt]
          dsimp_eval; exact hChalLt)
      dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armAJt,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armAMuSt] at hEnc
      dsimp_eval_at hEnc
      rw [evalHmM5_bindV, evalHmM5_caseSumV]; dsimp_eval
      refine queriesLeave_bind
        (Mid := fun (ctSt : (embedTy (.prod (.opt (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxWireLen))
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)).denote) r5 =>
          ∃ cr, M5ArmInv (onUsed + 1) cr (.inl (a0.1, (a0.2.1, (a0.2.2.1, (a0.2.2.2.1, ctSt.2))))) ∧
            ctSt.2.2.2.1.length + recvRem + cr ≤ r5)
        ?_ fun ctSt r5 ⟨cr, hI5, hR5⟩ => ?_
      · rcases ep with ⟨ct?, mst'⟩ | ⟨⟨i', r', ad', ct', st1⟩, tag?⟩
        · dsimp only; rw [evalHmM5_ret]; dsimp_eval
          refine queriesLeave_pure _ ⟨chalRem, ⟨hInv0.1, hEnc.1,
            le_trans hEnc.2.2.2.1 (Nat.succ_le_succ hInv0.2.2.1), ?_⟩,
            by rw [hEnc.2.2.2.2]; exact hRem0⟩
          intro hc0; obtain ⟨ek, hek, hrk, ec, hec, heq⟩ := hInv0.2.2.2 hc0
          exact ⟨ek, hEnc.2.1 ek hek, hrk, ec, hEnc.2.2.1 ec hec, heq⟩
        · dsimp only; rw [evalHmM5_bindV, evalHmM5_caseOptV]; dsimp_eval
          refine queriesLeave_bind
            (Mid := fun (_tVal : (embedTy (_root_.SignalPqxdh.LegacyCosted.B 32)).denote) rBud =>
              ∃ cr, cr ≤ 1 ∧ st1.2.2.1.length + recvRem + cr ≤ rBud ∧
                (cr = 0 → ∃ ek ∈ st1.1, ek.2.1 = a0.1 ∧ (ek.1 = i' ∨ ∃ ec ∈ st1.2.1, ec.1 = ek.1)))
            ?_ fun tVal rBud ⟨cr, hcr1, hcrB, hcr0⟩ => ?_
          · cases tag? with
            | none =>
              dsimp only
              have hrjt : r' = a0.1 := hEnc.2.2.2.2.2.2 rfl
              obtain ⟨mk, hMemI⟩ := hEnc.2.2.1
              have hChal1 : chalRem = 1 := by
                by_cases hc0 : chalRem = 0
                · exfalso; obtain ⟨ek, hek0, hrk, ec, hec0, heq⟩ := hInv0.2.2.2 hc0
                  exact hEnc.2.2.2.1 ec hec0
                    (heq.trans (hEnc.1.2 ek (hEnc.2.1 ek hek0) (i', (r', mk)) hMemI (hrk.trans hrjt.symm)))
                · have := hInv0.1; omega
              exact queriesLeave_mono (evalHmM5_queryHmacEval_queriesLeave hw _ _ (by omega))
                fun _ rBud hrB => ⟨0, Nat.zero_le 1, by
                  rw [hEnc.2.2.2.2.2.1]
                  have h1 : a0.2.2.2.2.2.2.1.length + recvRem + 1 ≤ rem := hChal1 ▸ hRem0
                  change a0.2.2.2.2.2.2.1.length + recvRem + 0 ≤ rBud; omega,
                  fun _ => ⟨(i', (r', mk)), hMemI, hrjt, Or.inl rfl⟩⟩
            | some tSome =>
              dsimp only; rw [evalHmM5_ret]; dsimp_eval
              exact queriesLeave_pure _ ⟨chalRem, hInv0.1, by rw [hEnc.2.2.2.2.2.1]; exact hRem0,
                fun hc0 => by
                  obtain ⟨ek, hek0, hrk, ec, hec0, heq⟩ := hInv0.2.2.2 hc0
                  exact ⟨ek, hEnc.2.1 ek hek0, hrk, Or.inr ⟨ec, hEnc.2.2.2.2.1 ▸ hec0, heq⟩⟩⟩
          · rw [evalHmM5_liftPrim]
            refine queriesLeave_mono (evalHmPrim_queriesLeave_zero hw _ _ rBud) fun ctSt r' ⟨hr', hctSt⟩ => ?_
            subst r'
            have hEP := support_encPostC K_on hw _ _ ctSt hctSt
            dsimp_eval_at hEP
            obtain ⟨hKeq, ⟨e0, hCeq, he0i⟩, hPlen⟩ := hEP
            refine ⟨cr, ⟨hcr1, ?_, ?_, ?_⟩, by omega⟩
            · rw [hKeq]; exact hEnc.1
            · rw [hCeq, List.length_cons, hEnc.2.2.2.2.1]; exact Nat.succ_le_succ hInv0.2.2.1
            · intro hc0; obtain ⟨ek, hek, hrk, hOr⟩ := hcr0 hc0
              refine ⟨ek, hKeq.symm ▸ hek, hrk, ?_⟩
              rcases hOr with rfl | ⟨ec, hec, heq⟩
              · exact ⟨e0, hCeq.symm ▸ List.mem_cons_self, he0i⟩
              · exact ⟨ec, hCeq.symm ▸ List.mem_cons_of_mem _ hec, heq⟩
      · rw [evalHmM5_caseOptV]; dsimp_eval
        cases hct : ctSt.1 with
        | none =>
          dsimp only; rw [evalHmM5_ret]; dsimp_eval
          exact queriesLeave_pure _ ⟨cr, hI5, hR5⟩
        | some aeadCt =>
          dsimp only; rw [evalHmM5_bindV, evalHmM5_liftPrim]
          refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ r5) fun rsh r6 ⟨hr6, _⟩ => ?_
          subst r6; rw [evalHmM5_ret]; dsimp_eval
          exact queriesLeave_pure _ ⟨cr, hI5, hR5⟩
  · rw [evalHmM5_bindV, evalHmM5_liftPrim]
    refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun _ r1 ⟨hr1, _⟩ => ?_
    subst r1; rw [evalHmM5_ret]; dsimp_eval
    exact queriesLeave_pure _ ⟨chalRem, m5ArmInv_mono_on (Nat.le_succ _) hInv0, hRem0⟩

private theorem m5IntSSendTailHC_queriesLeave {w : ℕ} (hw : 0 < w) (onUsed recvRem chalRem rem : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    (p : Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5SendTy)
    (mst : Var Γ₂ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    (sSt : Var Γ₃ armSStTy)
    (sh : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    (ρ : Env (embedCtx Δ))
    (hInv : M5ArmInv onUsed chalRem (.inr (.inl (ρ.get (embedVar (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk sSt))))))
    (hRem : recvRem + chalRem ≤ rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun rsh r => ∃ chalRem',
        M5ArmInv (onUsed + 1) chalRem' (.inr (.inl rsh.1.2)) ∧
        recvRem + chalRem' ≤ r)
      (evalHmM5 hw (m5IntSSendTailHC p mst sSt sh (Δ := Δ)) ρ) rem := by
  let s0 := ρ.get (embedVar (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk sSt))
  have hInv0 : chalRem ≤ 1 ∧ (s0.2.1 ≤ s0.1 → chalRem = 1) := hInv
  unfold m5IntSSendTailHC
  rw [evalHmM5_letV, evalHmM5_letV, evalHmM5_bindV]
  refine queriesLeave_bind (Mid := fun _ r => r = rem) ?_ fun ckP r1 hr1 => ?_
  · rw [evalHmM5_ite]; split_ifs
    · rw [evalHmM5_bindV]
      refine queriesLeave_bind (evalHmM5_sampleChal_queriesLeave hw _ _ rem) fun _ r1 hr1 => ?_
      subst r1; rw [evalHmM5_bindV]
      refine queriesLeave_bind (evalHmM5_sampleChal_queriesLeave hw _ _ rem) fun _ r2 hr2 => ?_
      subst r2; rw [evalHmM5_ret]; exact queriesLeave_pure _ rfl
    · rw [evalHmM5_bindV, evalHmM5_liftPrim]
      refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun _ r1 ⟨hr1, _⟩ => ?_
      subst r1; rw [evalHmM5_bindV, evalHmM5_liftPrim]
      refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun _ r2 ⟨hr2, _⟩ => ?_
      subst r2; rw [evalHmM5_ret]; exact queriesLeave_pure _ rfl
  subst r1; rw [evalHmM5_bindV, evalHmM5_liftPrim]
  refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun sp? r2 ⟨hr2, _⟩ => ?_
  subst r2; rw [evalHmM5_caseOptV]; dsimp_eval
  cases sp? with
  | none =>
    dsimp only; rw [evalHmM5_ret]; dsimp_eval
    exact queriesLeave_pure _ ⟨chalRem, ⟨hInv0.1, fun hle => hInv0.2 (Nat.le_of_succ_le hle)⟩, hRem⟩
  | some sp =>
    dsimp only; rw [evalHmM5_letV, evalHmM5_ite]
    generalize hIdCond : (mapExpr _).eval _ = idB
    cases idB
    · rw [ite_false_eq]
      rw [evalHmM5_bindV, evalHmM5_liftPrim]
      refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun mk r3 ⟨hr3, _⟩ => ?_
      subst r3; rw [evalHmM5_bindV, evalHmM5_liftPrim]
      refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun ct r4 ⟨hr4, _⟩ => ?_
      subst r4; rw [evalHmM5_bindV, evalHmM5_liftPrim]
      refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun rsh r5 ⟨hr5, _⟩ => ?_
      subst r5; rw [evalHmM5_ret]; dsimp_eval
      exact queriesLeave_pure _ ⟨chalRem, ⟨hInv0.1, fun hle => hInv0.2 (Nat.le_of_succ_le hle)⟩, hRem⟩
    · rw [ite_true_eq]
      rw [evalHmM5_bindV]
      refine queriesLeave_bind (evalHmM5_sampleChal_queriesLeave hw _ _ rem) fun mk r3 hr3 => ?_
      subst r3; rw [evalHmM5_bindV, evalHmM5_liftPrim]
      refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun ct0 r4 ⟨hr4, _⟩ => ?_
      subst r4; rw [evalHmM5_bindV, evalHmM5_ite]
      refine queriesLeave_bind
        (Mid := fun (_aeadCt : (embedTy (_root_.SignalPqxdh.LegacyCosted.B _root_.SignalPqxdh.authMaxWireLen)).denote) r5 =>
          ∃ cr, cr ≤ 1 ∧ (s0.2.1 + 1 ≤ s0.1 → cr = 1) ∧ recvRem + cr ≤ r5)
        ?_ fun aeadCt r5 ⟨cr, hcr1, hcrImp, hcrR⟩ => ?_
      · generalize hltCond : (mapExpr _).eval _ = ltB
        cases ltB
        · rw [ite_false_eq, evalHmM5_ite]
          generalize heqCond : (mapExpr _).eval _ = eqB
          cases eqB
          · rw [ite_false_eq, evalHmM5_ret]
            exact queriesLeave_pure _ ⟨chalRem, hInv0.1, fun hle => hInv0.2 (Nat.le_of_succ_le hle), hRem⟩
          · rw [ite_true_eq]
            have heq' : s0.2.1 = s0.1 := by
              dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq,
                Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSSendCount,
                Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSSIdx] at heqCond
              dsimp_eval_at heqCond; exact of_decide_eq_true heqCond
            have hc1 : chalRem = 1 := hInv0.2 heq'.le
            rw [evalHmM5_bindV]
            refine queriesLeave_bind (evalHmM5_queryHmacEval_queriesLeave hw _ _ (by omega))
              fun t r5 hr5 => ?_
            rw [evalHmM5_ret]
            exact queriesLeave_pure _ ⟨0, Nat.zero_le 1,
              fun hle => absurd hle (by rw [heq']; exact Nat.not_succ_le_self _), by omega⟩
        · rw [ite_true_eq, evalHmM5_bindV]
          refine queriesLeave_bind (evalHmM5_sampleChal_queriesLeave hw _ _ rem) fun t r5 hr5 => ?_
          subst r5; rw [evalHmM5_ret]
          exact queriesLeave_pure _ ⟨chalRem, hInv0.1, fun hle => hInv0.2 (Nat.le_of_succ_le hle), hRem⟩
      · rw [evalHmM5_bindV, evalHmM5_liftPrim]
        refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ r5) fun rsh r6 ⟨hr6, _⟩ => ?_
        subst r6; rw [evalHmM5_ret]; dsimp_eval
        exact queriesLeave_pure _ ⟨cr, ⟨hcr1, hcrImp⟩, hcrR⟩

section SyncPostWrap
attribute [local irreducible] syncM5ShadowRespC

private theorem m5IntSyncPost_queriesLeave {S : Setup} {w : ℕ} (hw : 0 < w) (K_cap : ℕ)
    {arg : Ty pqAtomicSig}
    (v1 : (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm).denote)
    (xv : arg.denote) (st1 : intShadowStTy.denote) (t0 : AuthQuery S) (r : ℕ)
    {Post : ((authCodec S).R.denote × intShadowStTy.denote) → ℕ → Prop}
    (hP : ∀ r0 : (authCodec S).R.denote × intShadowStTy.denote, r0.2.2 = v1.2 → Post r0 r) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
        (.bind (syncM5ShadowRespC K_cap (.fst .v0) (.snd (.fst .v2)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))))
        (.cons v1 (.cons xv (.cons st1 (.cons ((authCodec S).qenc t0) .nil))))) r := by
  refine comp_queriesLeave_of_zero (hmP0 (pqBaseSampFn w hw)) wtHmPrf
    (hmP0_inl (pqBaseSampFn w hw)) (hmP0_wt (pqBaseSampFn w hw))
    (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
      (.bind (syncM5ShadowRespC K_cap (.fst .v0) (.snd (.fst .v2)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))) ?_ _ r (fun q0 hq0 => ?_)
  · refine (canonHmReSamp_queries_wtPrf _ _).trans ?_
    dsimp only [Comp.queries]
    exact Nat.add_eq_zero_iff.mpr ⟨syncM5ShadowRespC_queries_zero (I := pqPrfHmacIface)
      wtHmPrf (fun _ => 0) K_cap (.fst .v0) (.snd (.fst .v2)), rfl⟩
  · obtain ⟨_, -, hq1⟩ := support_wireEval_canonHm_bind (pqBaseSampFn w hw) hq0
    have hqEq := support_wireEval_canonHm_ret (pqBaseSampFn w hw) hq1; subst hqEq
    exact hP _ rfl

end SyncPostWrap

private theorem m5IntSendHC_queriesLeave {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (opk : Bool) (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (xv : authSendQAtomicTy.denote)
    (hInv : M5ArmInv onUsed chalRem st.1.2)
    (hRem : m5PendLen st + recvRem + chalRem ≤ rem)
    (hOnK : onUsed < (AuthKindFuels.ofBudget S b).K_on) :
    let F := AuthKindFuels.ofBudget S b
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun (v1 : (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm).denote × shA.denote) r =>
        ∃ chalRem', M5ArmInv (onUsed + 1) chalRem' v1.1.2 ∧ m5ArmPendLen v1.1.2 + recvRem + chalRem' ≤ r)
      (evalHmM5 hw (m5IntSendHC S F opk) (.cons (((st.1.1.1, st.1.2), xv), st.2) .nil)) rem := by
  intro F
  unfold m5IntSendHC
  iterate 5 rw [evalHmM5_letV]
  rw [evalHmM5_ite]
  generalize (mapExpr _).eval _ = bBad
  cases bBad
  · rw [ite_false_eq]
    rw [evalHmM5_bindV, evalHmM5_liftPrim]
    refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun p? r1 ⟨hr1, _⟩ => ?_
    subst r1
    cases p? with
    | none =>
      rw [evalHmM5_caseOptV_none hw _ _ _ _ rfl, evalHmM5_ret]
      refine queriesLeave_pure _ ⟨chalRem, ?_, ?_⟩
      · dsimp only [mapExpr, Expr.eval]
        exact (m5ArmInv_bumpSendCount _ _ (by dsimp_eval; exact hInv)).1
      · dsimp only [mapExpr, Expr.eval]
        rw [(m5ArmInv_bumpSendCount _ _ (by dsimp_eval; exact hInv)).2]
        dsimp only [m5PendLen] at hRem; dsimp_eval; exact hRem
    | some p =>
      rw [evalHmM5_caseOptV_some hw _ _ _ _ rfl]
      dsimp only [m5PendLen] at hRem
      rcases harm : st.1.2 with aSt | sb
      · rw [harm] at hInv hRem
        rw [evalHmM5_caseSumV_inl hw _ _ _ _ rfl]
        rw [evalHmM5_bindV]
        refine queriesLeave_bind
          (m5IntASendTailHC_queriesLeave hw F.K_on onUsed recvRem chalRem rem _ _ _ _ _ hOnK hInv hRem)
          fun rsh r2 ⟨cr, hI2, hR2⟩ => ?_
        rw [evalHmM5_ret]; dsimp_eval; exact queriesLeave_pure _ ⟨cr, hI2, hR2⟩
      · rw [evalHmM5_caseSumV_inr hw _ _ _ _ rfl]
        rcases sb with sSt | bSt
        · rw [harm] at hInv hRem
          rw [evalHmM5_caseSumV_inl hw _ _ _ _ rfl, evalHmM5_bindV]
          refine queriesLeave_bind
            (m5IntSSendTailHC_queriesLeave hw onUsed recvRem chalRem rem _ _ _ _ _ hInv
              (by simpa [m5ArmPendLen] using hRem))
            fun rsh r2 ⟨cr, hI2, hR2⟩ => ?_
          rw [evalHmM5_ret]; dsimp_eval
          exact queriesLeave_pure _ ⟨cr, hI2, by simpa [m5ArmPendLen] using hR2⟩
        · rw [harm] at hInv hRem
          rw [evalHmM5_caseSumV_inr hw _ _ _ _ rfl, evalHmM5_bindV, evalHmM5_liftPrim]
          refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun rsh r2 ⟨hr2, _⟩ => ?_
          subst r2; rw [evalHmM5_ret]; dsimp_eval
          exact queriesLeave_pure _ ⟨chalRem, hInv, hRem⟩
  · rw [ite_true_eq, evalHmM5_ret]
    refine queriesLeave_pure _ ⟨chalRem, ?_, ?_⟩
    · dsimp only [mapExpr, Expr.eval]
      exact (m5ArmInv_bumpSendCount _ _ (by dsimp_eval; exact hInv)).1
    · dsimp only [mapExpr, Expr.eval]
      rw [(m5ArmInv_bumpSendCount _ _ (by dsimp_eval; exact hInv)).2]
      dsimp only [m5PendLen] at hRem; dsimp_eval; exact hRem

section SendArmWrap
attribute [local irreducible] m5IntSendHC syncM5ShadowRespC

private theorem m5IntSendArmHC_queriesLeave {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (opk : Bool) (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (t0 : AuthQuery S)
    (hInv : M5ArmInv onUsed chalRem st.1.2)
    (hRem : m5PendLen st + recvRem + chalRem ≤ rem)
    (hOnLt : isGameKind (authGame S) 0 (.inr t0) = true → onUsed < min b.q_on b.q_total)
    (hKind0 : isGameKind (authGame S) 0 (.inr t0) = true)
    (hNotRecv : ¬isAuthRecvQuery (.inr t0))
    (xv : authSendQAtomicTy.denote) :
    let F := AuthKindFuels.ofBudget S b
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun (p : ((authCodec S).R.prod HmStM5).denote) r => ∃ chalRem',
        M5ArmInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) chalRem' p.2.1.2 ∧
        m5PendLen p.2 + (recvRem - if isAuthRecvQuery (.inr t0) then 1 else 0) + chalRem' ≤ r)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths (m5IntSendArmHC S F opk)))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem := by
  intro F
  have hOnK : onUsed < F.K_on := by
    dsimp only [F]; rw [AuthKindFuels.K_on_eq_M_on]; exact hOnLt hKind0
  have hKindEq : (if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) = 1 := by simp [hKind0]
  have hRecvEq : (if isAuthRecvQuery (.inr t0) then 1 else 0) = 0 := by simp [hNotRecv]
  dsimp only [m5IntSendArmHC]
  refine m5IntShadowBind_queriesLeave (pqBaseSampFn w hw) _ _ xv st t0
    (Mid := fun (v1 : (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm).denote × shA.denote) r =>
      ∃ chalRem', M5ArmInv (onUsed + 1) chalRem' v1.1.2 ∧ m5ArmPendLen v1.1.2 + recvRem + chalRem' ≤ r)
    (queriesLeave_canonHm_liftM5Comp1 hw (m5IntSendHC S F opk) _ _
      (m5IntSendHC_queriesLeave hw opk onUsed recvRem chalRem rem st xv hInv hRem hOnK))
    fun v1 r ⟨cr, hI1, hR1⟩ =>
      m5IntSyncPost_queriesLeave hw F.K_cap v1.1 xv st.1 t0 r fun q0 hq =>
        ⟨cr, by rw [hKindEq, hq]; exact hI1, by rw [hRecvEq, Nat.sub_zero]; dsimp only [m5PendLen]; rw [hq]; exact hR1⟩

end SendArmWrap

private theorem support_m5IntARecvSchedC {w : ℕ} (hw : 0 < w) (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    (mst : Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    (p : Var Γ₂ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5RecvTy)
    (aSt : Var Γ₃ armAStTy) (ρ : Env (embedCtx Δ))
    {res : (embedTy (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy armAStTy)).denote}
    (hres : res ∈ support (evalHmPrim hw (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)) ρ)) :
    let a0 := ρ.get (embedVar (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk aSt))
    MuKeysOK a0.2.2.2.2.1 →
      res.2.1 = a0.1 ∧ MuKeysOK res.2.2.2.2.2.1 ∧ (∀ ek ∈ a0.2.2.2.2.1, ek ∈ res.2.2.2.2.2.1) ∧
      res.2.2.2.2.2.2.1 = a0.2.2.2.2.2.1 ∧
      res.2.2.2.2.2.2.2.1.length ≤ a0.2.2.2.2.2.2.1.length + 1 := by
  intro a0 hOK
  unfold m5IntARecvSchedC at hres
  obtain ⟨_, -, hres⟩ := support_evalHmPrim_letV_keep hres
  rcases support_evalHmPrim_caseOptV hres with ⟨_, hres⟩ | ⟨s, _, hres⟩
  · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
    obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
    rcases support_evalHmPrim_ite hres with ⟨_, hres⟩ | ⟨_, hres⟩
    · have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
      rw [mapExpr_pair_snd] at h; rw [h]
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
        env_get_zero, env_get_succ]
      exact ⟨rfl, hOK, fun _ h => h, rfl, Nat.le_succ _⟩
    · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
      have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
      rw [mapExpr_pair_snd] at h; rw [h]
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
        env_get_zero, env_get_succ]
      exact ⟨rfl, hOK, fun _ h => h, rfl, Nat.le_succ _⟩
  · rcases support_evalHmPrim_ite hres with ⟨_, hres⟩ | ⟨_, hres⟩
    · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
      rcases support_evalHmPrim_caseOptV hres with ⟨_, hres⟩ | ⟨sp, _, hres⟩
      · have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
        rw [mapExpr_pair_snd] at h; rw [h]
        dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
          env_get_zero, env_get_succ]
        exact ⟨rfl, hOK, fun _ h => h, rfl, Nat.le_succ _⟩
      · rcases support_evalHmPrim_ite hres with ⟨_, hres⟩ | ⟨_, hres⟩
        · have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
          rw [mapExpr_pair_snd] at h; rw [h]
          dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
            env_get_zero, env_get_succ]
          exact ⟨rfl, hOK, fun _ h => h, rfl, Nat.le_succ _⟩
        · obtain ⟨_, -, hres⟩ := support_evalHmPrim_letV_keep hres
          rcases support_evalHmPrim_caseOptV hres with ⟨_, hres⟩ | ⟨fa, _, hres⟩
          · have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
            rw [mapExpr_pair_snd] at h; rw [h]
            dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
              env_get_zero, env_get_succ]
            exact ⟨rfl, hOK, fun _ h => h, rfl, Nat.le_succ _⟩
          · obtain ⟨mu', hmu', hres⟩ := support_evalHmPrim_bindV hres
            have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
            rw [mapExpr_pair_snd] at h
            have hF := support_hmForgeC K_on hw _ _ mu' hmu' (by
              dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
                _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr, embedVar,
                Expr.eval, env_get_zero, env_get_succ]
              exact hOK)
            dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr, embedVar,
              Expr.eval, env_get_zero, env_get_succ] at hF
            rw [h]
            dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armAMk,
              Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armAJt,
              Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armASendKeys,
              Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armASaltKeys,
              Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armANextKey,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
              _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr, embedVar,
              Expr.eval, env_get_zero, env_get_succ]
            exact ⟨rfl, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩
    · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
      have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
      rw [mapExpr_pair_snd] at h; rw [h]
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
        env_get_zero, env_get_succ]
      exact ⟨rfl, hOK, fun _ h => h, rfl, Nat.le_succ _⟩

private theorem support_m5IntSRecvSchedC {w : ℕ} (hw : 0 < w) (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    (mst : Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    (p : Var Γ₂ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5RecvTy)
    (sSt : Var Γ₃ armSStTy) (ρ : Env (embedCtx Δ))
    {res : (embedTy (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RecvSchedResTy armSStTy)).denote}
    (hres : res ∈ support (evalHmPrim hw (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)) ρ)) :
    let s0 := ρ.get (embedVar (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk sSt))
    res.2.1 = s0.1 ∧ res.2.2.1 = s0.2.1 := by
  intro s0
  unfold m5IntSRecvSchedC at hres
  obtain ⟨_, -, hres⟩ := support_evalHmPrim_letV_keep hres
  rcases support_evalHmPrim_caseOptV hres with ⟨_, hres⟩ | ⟨s, _, hres⟩
  · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
    obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
    rcases support_evalHmPrim_ite hres with ⟨_, hres⟩ | ⟨_, hres⟩
    · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
      have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
      rw [mapExpr_pair_snd] at h; rw [h]
      dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSMk,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSSIdx,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSSendCount,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr, embedVar,
        Expr.eval, env_get_zero, env_get_succ]
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
      have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
      rw [mapExpr_pair_snd] at h; rw [h]
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
        env_get_zero, env_get_succ]
      exact ⟨rfl, rfl⟩
  · rcases support_evalHmPrim_ite hres with ⟨_, hres⟩ | ⟨_, hres⟩
    · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
      rcases support_evalHmPrim_caseOptV hres with ⟨_, hres⟩ | ⟨sp, _, hres⟩
      · have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
        rw [mapExpr_pair_snd] at h; rw [h]
        dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
          env_get_zero, env_get_succ]
        exact ⟨rfl, rfl⟩
      · rcases support_evalHmPrim_ite hres with ⟨_, hres⟩ | ⟨_, hres⟩ <;>
          (have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
           rw [mapExpr_pair_snd] at h; rw [h]
           dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
             _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr_var_eval, embedVar,
             env_get_zero, env_get_succ]
           exact ⟨rfl, rfl⟩)
    · obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
      obtain ⟨_, -, hres⟩ := support_evalHmPrim_bindV hres
      have h := congrArg Prod.snd (support_evalHmPrim_ret hres)
      rw [mapExpr_pair_snd] at h; rw [h]
      dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSMk,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSSIdx,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.armSSendCount,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr, embedVar,
        Expr.eval, env_get_zero, env_get_succ]
      exact ⟨rfl, rfl⟩

private theorem m5IntRecvHC_queriesLeave {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (opk : Bool) (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (xv : authRecvQAtomicTy.denote)
    (hInv : M5ArmInv onUsed chalRem st.1.2)
    (hRem : m5PendLen st + recvRem + chalRem ≤ rem)
    (hRecvPos : 0 < recvRem) :
    let F := AuthKindFuels.ofBudget S b
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun (rs : (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm).denote) r =>
        M5ArmInv onUsed chalRem rs.2 ∧ m5ArmPendLen rs.2 + (recvRem - 1) + chalRem ≤ r)
      (evalHmM5 hw (m5IntRecvHC S F opk) (.cons (((st.1.1.1, st.1.2), xv), st.2) .nil)) rem := by
  intro F
  unfold m5IntRecvHC
  iterate 4 rw [evalHmM5_letV]
  rw [evalHmM5_bindV, evalHmM5_liftPrim]
  refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun p? r1 ⟨hr1, _⟩ => ?_
  subst r1; rw [evalHmM5_caseOptV]; dsimp_eval
  cases p? with
  | none =>
    dsimp only; rw [evalHmM5_ret]; dsimp_eval
    exact queriesLeave_pure _ ⟨hInv, by dsimp only [m5PendLen] at hRem ⊢; omega⟩
  | some p =>
    dsimp only; rw [evalHmM5_bindV]
    refine queriesLeave_bind (Mid := fun schedArm r =>
        M5ArmInv onUsed chalRem schedArm.2 ∧ m5ArmPendLen schedArm.2 + (recvRem - 1) + chalRem ≤ r)
      ?_ (fun schedArm r2 ⟨hI2, hR2⟩ => by
        rw [evalHmM5_letV, evalHmM5_bindV, evalHmM5_liftPrim]
        refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ r2) fun rsm r3 ⟨hr3, _⟩ => ?_
        subst r3; rw [evalHmM5_ret]; dsimp_eval; exact queriesLeave_pure _ ⟨hI2, hR2⟩)
    rw [evalHmM5_caseSumV]; dsimp_eval
    dsimp only [m5PendLen] at hRem
    rcases harm : st.1.2 with aSt | sb
    · rw [harm] at hInv hRem; dsimp only; rw [evalHmM5_bindV, evalHmM5_liftPrim]
      refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun res r2 ⟨hr2, hres⟩ => ?_
      subst r2
      have hA := support_m5IntARecvSchedC hw F.K_on F.K_ro _ _ _ _ hres hInv.2.1
      dsimp_eval_at hA; rw [evalHmM5_ret]; dsimp_eval
      refine queriesLeave_pure _ ⟨⟨hInv.1, hA.2.1, by rw [hA.2.2.2.1]; exact hInv.2.2.1, ?_⟩, ?_⟩
      · intro hc0; obtain ⟨ek, hek, hrk, ec, hec, heq⟩ := hInv.2.2.2 hc0
        exact ⟨ek, hA.2.2.1 ek hek, hrk.trans hA.1.symm, ec, hA.2.2.2.1.symm ▸ hec, heq⟩
      · dsimp only [m5PendLen, m5ArmPendLen] at hRem ⊢; omega
    · dsimp only; rw [evalHmM5_caseSumV]; dsimp_eval
      rcases sb with sSt | bSt
      · rw [harm] at hInv hRem; dsimp only; rw [evalHmM5_bindV, evalHmM5_liftPrim]
        refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun res r2 ⟨hr2, hres⟩ => ?_
        subst r2
        have hS := support_m5IntSRecvSchedC hw F.K_on F.K_ro _ _ _ _ hres
        dsimp_eval_at hS; rw [evalHmM5_ret]; dsimp_eval
        exact queriesLeave_pure _ ⟨⟨hInv.1, fun hle => hInv.2 (by rw [← hS.1, ← hS.2]; exact hle)⟩,
          by dsimp only [m5PendLen, m5ArmPendLen] at hRem ⊢; omega⟩
      · rw [harm] at hInv hRem; dsimp only; rw [evalHmM5_bindV]
        unfold m5IntBRecvSchedC
        rw [evalHmM5_bindV, evalHmM5_liftPrim, bind_assoc]
        refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun pre r2 ⟨hr2, _⟩ => ?_
        subst r2; rw [evalHmM5_caseOptV]; dsimp_eval
        cases pre.2.2 with
        | none =>
          dsimp only; rw [evalHmM5_ret, pure_bind, evalHmM5_ret]; dsimp_eval
          exact queriesLeave_pure _ ⟨hInv, by dsimp only [m5PendLen, m5ArmPendLen] at hRem ⊢; omega⟩
        | some mkK =>
          dsimp only; rw [evalHmM5_bindV, bind_assoc]
          refine queriesLeave_bind
            (evalHmM5_m5IntBTagChalC_queriesLeave hw F.K_on _ _ _ _ _
              (by dsimp only [m5PendLen, m5ArmPendLen] at hRem; omega))
            fun bSt' r3 hr3 => ?_
          rw [evalHmM5_ret, pure_bind, evalHmM5_ret]; dsimp_eval
          exact queriesLeave_pure _ ⟨hInv, by dsimp only [m5PendLen, m5ArmPendLen] at hRem ⊢; omega⟩

section RecvArmWrap
attribute [local irreducible] m5IntRecvHC syncM5ShadowRespC

private theorem m5IntRecvArmHC_queriesLeave {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (opk : Bool) (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (t0 : AuthQuery S)
    (hInv : M5ArmInv onUsed chalRem st.1.2)
    (hRem : m5PendLen st + recvRem + chalRem ≤ rem)
    (hRecvPos : 0 < recvRem) (hRecvT : isAuthRecvQuery (.inr t0))
    (xv : authRecvQAtomicTy.denote) :
    let F := AuthKindFuels.ofBudget S b
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun (p : ((authCodec S).R.prod HmStM5).denote) r => ∃ chalRem',
        M5ArmInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) chalRem' p.2.1.2 ∧
        m5PendLen p.2 + (recvRem - if isAuthRecvQuery (.inr t0) then 1 else 0) + chalRem' ≤ r)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths (m5IntRecvArmHC S F opk)))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem := by
  intro F
  have hRecvEq : (if isAuthRecvQuery (.inr t0) then 1 else 0) = 1 := by simp [hRecvT]
  dsimp only [m5IntRecvArmHC]
  refine m5IntShadowBind_queriesLeave (pqBaseSampFn w hw) _ _ xv st t0
    (Mid := fun (v1 : (embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm).denote × shA.denote) r =>
      M5ArmInv onUsed chalRem v1.1.2 ∧ m5ArmPendLen v1.1.2 + (recvRem - 1) + chalRem ≤ r)
    (queriesLeave_bind
      (queriesLeave_canonHm_liftM5Comp1 hw (m5IntRecvHC S F opk) _ _
        (m5IntRecvHC_queriesLeave hw opk onUsed recvRem chalRem rem st xv hInv hRem hRecvPos))
      (fun _ _ h => queriesLeave_pure _ h))
    fun v1 r ⟨hI1, hR1⟩ =>
      m5IntSyncPost_queriesLeave hw F.K_cap v1.1 xv st.1 t0 r fun q0 hq =>
        ⟨chalRem, m5ArmInv_mono_on (Nat.le_add_right _ _) (hq.symm ▸ hI1),
          by rw [hRecvEq]; dsimp only [m5PendLen]; rw [hq]; exact hR1⟩

end RecvArmWrap

private theorem m5IntZeroArm_queriesLeave {S : Setup} (fp : SampFn pqPrfHmacIface) {arg : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqPrfHmacIface [arg, intShadowStTy, (authCodec S).Q]
      (.prod (authCodec S).R intShadowStTy))
    (hq0 : arm.queries wtHmPrf (fun _ => 0) = 0)
    (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (t0 : AuthQuery S)
    (_hInv : M5ArmInv onUsed chalRem st.1.2) (hRem : m5PendLen st + recvRem + chalRem ≤ rem)
    (hpres : ∀ (xv : arg.denote) p,
      p ∈ support (wireEval (reSampC fp (canonPrfHmacC tightWidths arm))
        (.cons xv (.cons st.1 (.cons ((authCodec S).qenc t0) .nil)))) →
      M5ArmInv onUsed chalRem p.2.2 ∧ m5ArmPendLen p.2.2 = m5ArmPendLen st.1.2)
    (xv : arg.denote) :
    QueriesLeave (hmP0 fp)
      (fun (p : ((authCodec S).R.prod HmStM5).denote) r => ∃ chalRem',
        M5ArmInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) chalRem' p.2.1.2 ∧
        m5PendLen p.2 + (recvRem - if isAuthRecvQuery (.inr t0) then 1 else 0) + chalRem' ≤ r)
      (wireEval (reSampC fp (canonPrfHmacC tightWidths (shadowArmC (sh := shA) arm)))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem := by
  rw [wireEval_canonHm_shadowArmC]
  refine queriesLeave_bind
    (Mid := fun r0 r => r = rem ∧ M5ArmInv onUsed chalRem r0.2.2 ∧ m5ArmPendLen r0.2.2 = m5ArmPendLen st.1.2)
    (comp_queriesLeave_of_zero (hmP0 fp) wtHmPrf (hmP0_inl fp) (hmP0_wt fp)
      _ ((canonHmReSamp_queries_wtPrf fp arm).trans hq0) _ rem
      (fun r0 hr0 => ⟨rfl, hpres xv r0 hr0⟩)) fun r0 r ⟨hr, hI0, hP0⟩ => ?_
  subst hr
  refine queriesLeave_pure _ ⟨chalRem, m5ArmInv_mono_on (Nat.le_add_right _ _) hI0, ?_⟩
  dsimp only [m5PendLen] at hRem ⊢; omega

private theorem m5IntBaseArmC_queries_zero (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
      Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5) :
    (m5IntBaseArmC (Γ := [(authCodec S).Q]) S step).queries wtHmPrf (fun _ => 0) = 0 := by
  dsimp only [m5IntBaseArmC,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5PrimChal1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1,
    Comp.queries]
  exact Nat.add_eq_zero_iff.mpr ⟨Nat.add_eq_zero_iff.mpr ⟨rfl,
    (compRename_queries (I := pqPrfHmacIface) wtHmPrf (fun _ => 0) _ _).trans
      (mapComp_tlPrfHmac_liftPrim_wtHmPrf_zero _)⟩, rfl⟩

private theorem m5IntBaseArmC_pres {S : Setup} (fp : SampFn pqPrfHmacIface) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
      Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    (onUsed chalRem : ℕ) (st : HmStM5.denote) (t0 : AuthQuery S)
    (hInv : M5ArmInv onUsed chalRem st.1.2) (xv : (embedTy arg).denote) (p : ((authCodec S).R.prod intShadowStTy).denote)
    (hp : p ∈ support (wireEval (reSampC fp (canonPrfHmacC tightWidths (m5IntBaseArmC S step)))
      (.cons xv (.cons st.1 (.cons ((authCodec S).qenc t0) .nil))))) :
    M5ArmInv onUsed chalRem p.2.2 ∧ m5ArmPendLen p.2.2 = m5ArmPendLen st.1.2 := by
  dsimp only [m5IntBaseArmC] at hp
  obtain ⟨_, -, hp1⟩ := support_wireEval_canonHm_bind fp hp
  have hpEq := support_wireEval_canonHm_ret fp hp1; subst hpEq
  exact ⟨hInv, rfl⟩

section BaseArmWrap
attribute [local irreducible] m5IntBaseArmC

private theorem m5IntBaseArm_queriesLeave {S : Setup} (fp : SampFn pqPrfHmacIface) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
      Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (t0 : AuthQuery S)
    (hInv : M5ArmInv onUsed chalRem st.1.2) (hRem : m5PendLen st + recvRem + chalRem ≤ rem)
    (xv : (embedTy arg).denote) :
    QueriesLeave (hmP0 fp)
      (fun (p : ((authCodec S).R.prod HmStM5).denote) r => ∃ chalRem',
        M5ArmInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) chalRem' p.2.1.2 ∧
        m5PendLen p.2 + (recvRem - if isAuthRecvQuery (.inr t0) then 1 else 0) + chalRem' ≤ r)
      (wireEval (reSampC fp (canonPrfHmacC tightWidths (shadowArmC (sh := shA) (m5IntBaseArmC S step))))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem :=
  m5IntZeroArm_queriesLeave fp (m5IntBaseArmC S step) (m5IntBaseArmC_queries_zero S step)
    onUsed recvRem chalRem rem st t0 hInv hRem (m5IntBaseArmC_pres fp step onUsed chalRem st t0 hInv) xv

end BaseArmWrap

private theorem m5IntDispatch_queriesLeave {S : Setup} {w : ℕ} (hw : 0 < w)
    (st : HmStM5.denote) (t0 : AuthQuery S) (rem : ℕ)
    (Post : ((authCodec S).R.prod HmStM5).denote → ℕ → Prop)
    (a0 a1 : Comp pqAtomicOps pqPrfHmacIface [.nat, HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (a2 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat .nat, HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (a3 : Comp pqAtomicOps pqPrfHmacIface [.prod .nat (.prod .nat .nat), HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (a4 a5 : Comp pqAtomicOps pqPrfHmacIface [authSendQAtomicTy, HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (a6 a7 : Comp pqAtomicOps pqPrfHmacIface [authRecvQAtomicTy, HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (a8 : Comp pqAtomicOps pqPrfHmacIface [ReductionDsl.PB 192, HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (a9 : Comp pqAtomicOps pqPrfHmacIface [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (a10 : Comp pqAtomicOps pqPrfHmacIface [.unit, HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (a11 : Comp pqAtomicOps pqPrfHmacIface [ReductionDsl.PB 32, HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
    (h0 : ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a0)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h1 : ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a1)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h2 : ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a2)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h3 : ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a3)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h4 : isGameKind (authGame S) 0 (.inr t0) = true → ¬isAuthRecvQuery (.inr t0) → ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a4)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h5 : isGameKind (authGame S) 0 (.inr t0) = true → ¬isAuthRecvQuery (.inr t0) → ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a5)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h6 : isAuthRecvQuery (.inr t0) → ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a6)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h7 : isAuthRecvQuery (.inr t0) → ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a7)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h8 : ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a8)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h9 : ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a9)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h10 : ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a10)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem)
    (h11 : ∀ x, QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a11)) (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
        (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))
        (.cons st (.cons ((authCodec S).qenc t0) .nil))) rem := by
  have hqstep : ∀ {α : Ty pqAtomicSig} (a : Comp pqAtomicOps pqPrfHmacIface [α, HmStM5, (authCodec S).Q] (.prod (authCodec S).R HmStM5))
      {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {t}, Var [α, HmStM5, (authCodec S).Q] t → Var Δ t)
      (x : α.denote) (ρ' : Env Δ)
      (hρ : ∀ {t} (v : Var [α, HmStM5, (authCodec S).Q] t),
        ρ'.get (ξ v) = (Env.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))).get v),
      wireEval (reSampC (pqBaseSampFn w hw)
        (mapQueryComp (fun {Γ} g e => canonPrfHmacQuery tightWidths g e) (compRename ξ a))) ρ' =
        wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths a))
          (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) := by
    intro α a Δ ξ x ρ' hρ
    rw [reSampC_mapQ_canonHm_compRename]
    exact wireEval_compRename _ ξ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) ρ' hρ
  cases t0 with
  | initPrin u =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact h0 u.val
  | corruptIK u =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a1 _ u.val _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h1 u.val)
  | genSPK u s =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a2 _ (u.val, s.val) _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h2 _)
  | genOPK u s o =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a3 _ (u.val, (s.val, o.val)) _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h3 _)
  | sendOPK a b' bu m0 m1 =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a4 _ (a.val, (b'.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1)))) _
        (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h4 rfl (by simp [isAuthRecvQuery]) _)
  | sendNoOPK a b' bu m0 m1 =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a5 _ (a.val, (b'.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1)))) _
        (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h5 rfl (by simp [isAuthRecvQuery]) _)
  | recvOPK k j o msg =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a6 _ (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) _
        (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h6 (by simp [isAuthRecvQuery]) _)
  | recvNoOPK k j l msg =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a7 _ (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) _
        (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h7 (by simp [isAuthRecvQuery]) _)
  | roQuery sec =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a8 _ sec _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h8 sec)
  | roRootQuery rk dh =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a9 _ (rk, dh) _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h9 (rk, dh))
  | revealDhSecrets =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a10 _ () _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h10 ())
  | registerKey pk =>
    dsimp only [dispatchAuthQ, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      Env.get, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, authCodec, _root_.SignalPqxdh.Costed.authQenc]
    exact Eq.mpr (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) Post m rem)
      (hqstep a11 _ pk _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ u => nomatch u)))
      (h11 pk)

section HandleWrap
attribute [local irreducible] m5IntSendArmHC m5IntRecvArmHC m5IntBaseArmC
  roM5ShadowArmC roRootM5ShadowArmC shadowArmC addNonB2IfSBAtomicE

private theorem m5IntHandle_queriesLeave {S : Setup} (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (t0 : AuthQuery S)
    (hInv : M5ArmInv onUsed chalRem st.1.2)
    (hOnLt : isGameKind (authGame S) 0 (.inr t0) = true → onUsed < min b.q_on b.q_total)
    (hRecvPos : isAuthRecvQuery (.inr t0) → 0 < recvRem)
    (hRem : m5PendLen st + recvRem + chalRem ≤ rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun (p : ((authCodec S).R.prod HmStM5).denote) r => ∃ chalRem',
        M5ArmInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) chalRem' p.2.1.2 ∧
        m5PendLen p.2 + (recvRem - if isAuthRecvQuery (.inr t0) then 1 else 0) + chalRem' ≤ r)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
        (prfHmacM5HandleHC S (AuthKindFuels.ofBudget S b))))
        (.cons st (.cons ((authCodec S).qenc t0) .nil))) rem := by
  let F := AuthKindFuels.ofBudget S b
  dsimp only [prfHmacM5HandleHC]
  refine m5IntDispatch_queriesLeave hw st t0 rem _ _ _ _ _ _ _ _ _ _ _ _ _
    (m5IntBaseArm_queriesLeave (arg := .nat) (pqBaseSampFn w hw) _ onUsed recvRem chalRem rem st t0 hInv hRem)
    (m5IntBaseArm_queriesLeave (arg := .nat) (pqBaseSampFn w hw) _ onUsed recvRem chalRem rem st t0 hInv hRem)
    (m5IntBaseArm_queriesLeave (arg := .prod .nat .nat) (pqBaseSampFn w hw) _ onUsed recvRem chalRem rem st t0 hInv hRem)
    (m5IntBaseArm_queriesLeave (arg := .prod .nat (.prod .nat .nat)) (pqBaseSampFn w hw) _ onUsed recvRem chalRem rem st t0 hInv hRem)
    (fun hk hnr xv => m5IntSendArmHC_queriesLeave (b := b) hw true onUsed recvRem chalRem rem st t0 hInv hRem hOnLt hk hnr xv)
    (fun hk hnr xv => m5IntSendArmHC_queriesLeave (b := b) hw false onUsed recvRem chalRem rem st t0 hInv hRem hOnLt hk hnr xv)
    (fun hr xv => m5IntRecvArmHC_queriesLeave (b := b) hw true onUsed recvRem chalRem rem st t0 hInv hRem (hRecvPos hr) hr xv)
    (fun hr xv => m5IntRecvArmHC_queriesLeave (b := b) hw false onUsed recvRem chalRem rem st t0 hInv hRem (hRecvPos hr) hr xv)
    ?_ ?_ ?_
    (m5IntBaseArm_queriesLeave (arg := _root_.SignalPqxdh.LegacyCosted.B 32) (pqBaseSampFn w hw) _ onUsed recvRem chalRem rem st t0 hInv hRem)
  · refine m5IntZeroArm_queriesLeave (pqBaseSampFn w hw) _ ?_ onUsed recvRem chalRem rem st t0 hInv hRem ?_
    · dsimp only [Comp.queries]; exact Nat.add_eq_zero_iff.mpr ⟨
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost.roM5ShadowArmC_queries_zero
          aiPrfHmac false wtHmPrf F.K_cap _ _, rfl⟩
    · intro _ p hp
      obtain ⟨_, -, hp1⟩ := support_wireEval_canonHm_bind (pqBaseSampFn w hw) hp
      have hpEq := support_wireEval_canonHm_ret (pqBaseSampFn w hw) hp1; subst hpEq
      exact ⟨hInv, rfl⟩
  · refine m5IntZeroArm_queriesLeave (pqBaseSampFn w hw) _ ?_ onUsed recvRem chalRem rem st t0 hInv hRem ?_
    · dsimp only [Comp.queries]; exact Nat.add_eq_zero_iff.mpr ⟨
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost.roRootM5ShadowArmC_queries_zero
          aiPrfHmac false wtHmPrf F.K_cap _ _, rfl⟩
    · intro xv p hp
      obtain ⟨_, -, hp1⟩ := support_wireEval_canonHm_bind (pqBaseSampFn w hw) hp
      have hpEq := support_wireEval_canonHm_ret (pqBaseSampFn w hw) hp1; subst hpEq
      exact m5ArmInv_addNonB2 (.snd .v2) (.fst .v1) _ hInv
  · intro _; dsimp only [canonPrfHmacC, mapQueryComp, reSampC, wireEval]
    refine queriesLeave_pure _ ⟨chalRem, m5ArmInv_mono_on (Nat.le_add_right _ _) hInv, ?_⟩
    dsimp only [m5PendLen, Expr.eval, env_get_zero, env_get_succ, ReductionDsl.Expr.v1] at hRem ⊢
    omega

end HandleWrap

private theorem m5IntInit_queriesLeave {S : Setup} (b : QueryBudget) (fp : SampFn pqPrfHmacIface) (u : Unit) :
    QueriesLeave (hmP0 fp)
      (fun (p : (Ty.unit.prod HmStM5).denote) r =>
        M5ArmInv 0 1 p.2.1.2 ∧ m5PendLen p.2 + S.N_recv_tot + 1 ≤ r)
      (wireEval (reSampC fp (canonPrfHmacC tightWidths (prfHmacM5InitHC S b))) (.cons u .nil))
      (S.N_recv_tot + 1) := by
  refine comp_queriesLeave_of_zero (hmP0 fp) wtHmPrf (hmP0_inl fp) (hmP0_wt fp)
    (reSampC fp (canonPrfHmacC tightWidths (prfHmacM5InitHC S b)))
    ((canonHmReSamp_queries_wtPrf fp (prfHmacM5InitHC S b)).trans (by
      simp only [prfHmacM5InitHC, shadowInitC, prfHmacM5InitC, m5IntInitLegC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
        mapComp, mapSampCast, Computational.Proofs.SignalPqxdh.AtomicLift.mapSampH,
        Comp.queries, Nat.add_zero]
      have hs0 : ∀ (s : _root_.SignalPqxdh.LegacyCosted.PSamp) {Γ : List (Ty pqAtomicSig)},
          (Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp aiPrfHmac (Γ := Γ)
            (Computational.Proofs.SignalPqxdh.AtomicLift.castLegacySamp tlPrfHmac.hsmp s)).queries
            (wtHmPrf : aiPrfHmac.toIface.Tag → ℕ) (fun _ => 0) = 0 := fun s _ => by cases s <;> rfl
      exact Nat.add_eq_zero_iff.mpr ⟨hs0 _, hs0 _⟩))
    (.cons u .nil) (S.N_recv_tot + 1) fun p hp => ?_
  simp only [prfHmacM5InitHC, shadowInitC, prfHmacM5InitC, m5IntInitLegC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
    mapComp, mapSampCast, canonPrfHmacC, mapQueryComp, reSampC, wireEval,
    bind_assoc, pure_bind] at hp
  obtain ⟨idx, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  obtain ⟨secb, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  have hpEq : p = _ := (Set.mem_singleton_iff.mp ((support_pure _).subset hp)); subst hpEq
  dsimp only [m5PendLen, m5ArmPendLen, M5ArmInv,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.emptyMuE, ReductionDsl.Expr.v0]
  dsimp_eval
  split_ifs
  · exact ⟨⟨le_rfl, muKeysOK_nil, le_rfl, fun h => nomatch h⟩, by simp⟩
  · exact ⟨⟨le_rfl, fun _ => rfl⟩, by simp⟩
  · exact ⟨le_rfl, by simp⟩

private theorem isQueryBoundP_bind_le' {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P] {oa : OracleComp spec α} {ob : α → OracleComp spec β} {k₁ k₂ k : ℕ}
    (h₁ : IsQueryBoundP oa P k₁) (h₂ : ∀ x ∈ support oa, IsQueryBoundP (ob x) P k₂)
    (hle : k₁ + k₂ ≤ k) :
    IsQueryBoundP (oa >>= ob) P k :=
  (isQueryBoundP_bind h₁ h₂).mono hle

private theorem m5IntFinish_queryBound {S : Setup} {b : QueryBudget} (fp : SampFn pqPrfHmacIface)
    (st : HmStM5.denote) (b' : Bool) :
    IsQueryBoundP (wireEval (reSampC fp (canonPrfHmacC tightWidths
        (prfHmacM5FinishHC (AuthKindFuels.ofBudget S b)))) (.cons st (.cons b' .nil)))
      (fun q => hmP0 fp q = true) (m5PendLen st) := by
  let F := AuthKindFuels.ofBudget S b
  dsimp only [prfHmacM5FinishHC]
  rw [wireEval_canonHm_shadowFstC]
  dsimp only [prfHmacM5FinishC]
  rw [wireEval_canonHm_liftM5Comp1]
  unfold m5IntFinishLegC
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
    ReductionDsl.Expr.v0, mapComp, canonPrfHmacC, mapQueryComp, reSampC, wireEval,
    mapExpr, embedVar, Expr.eval, Env.get, env_get_zero, env_get_succ]
  rcases harm : st.1.2 with aSt | sb
  · simp only [m5PendLen, m5ArmPendLen, harm]
    simp only [m5IntAFinishC, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.mapMV,
      mapComp, mapQueryComp, reSampC, wireEval, pure_bind]
    have hMap : ∀ (α β : Type) (xs : List α)
        (body : α → OracleComp (unifSpec + wireSpec (reSampI pqPrfHmacIface fp)) β),
        (∀ x, IsQueryBoundP (body x) (fun q => hmP0 fp q = true) 1) →
        IsQueryBoundP (mapML body xs) (fun q => hmP0 fp q = true) xs.length := by
      intro α β xs body hB
      induction xs with
      | nil => exact isQueryBoundP_pure _ _ _
      | cons x xs ih =>
        simp only [mapML, List.length_cons]
        exact isQueryBoundP_bind_le' (hB x)
          (fun _ _ => isQueryBoundP_bind_le' ih (fun _ _ => isQueryBoundP_pure _ _ _) (Nat.add_zero _).le)
          (by omega)
    refine isQueryBoundP_bind_le' ((hMap _ _ _ _ fun _ => isQueryBoundP_bind_le'
      (by
        split
        · exact (wireEval_weighted_queryBound (P := fun q => hmP0 fp q = true) wtHmPrf
            (hmP0_inl fp) (hmP0_wt fp) _ _).mono (Nat.zero_le 1)
        · exact wireEval_weighted_queryBound (P := fun q => hmP0 fp q = true) wtHmPrf
            (hmP0_inl fp) (hmP0_wt fp)
            (Comp.query (I := reSampI pqPrfHmacIface fp) (Sum.inr tightWidths.hmac) _) _)
      (fun _ _ => isQueryBoundP_pure _ _ 0) (Nat.add_zero _).le).mono ?_)
      (fun _ _ => isQueryBoundP_pure _ _ 0) (Nat.add_zero _).le
    refine (List.length_take_le' _ _).trans ?_
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.dedupE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eMap,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend,
      mapExpr, embedVar, Expr.eval, Env.get,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk]
    refine (foldr_ite_cons_length_le _ _).trans ((List.length_take_le' _ _).trans ?_)
    rw [List.length_map]; exact List.length_take_le' _ _
  · dsimp only; rcases sb with sSt | bSt <;> exact isQueryBoundP_pure _ _ _

private theorem m5IntFinish_queriesLeave {S : Setup} {b : QueryBudget} (fp : SampFn pqPrfHmacIface)
    (r0 : Bool × HmStM5.denote) (r' : ℕ) (hr' : m5PendLen r0.2 ≤ r') :
    QueriesLeave (hmP0 fp) (fun _ _ => True)
      (wireEval (reSampC fp (canonPrfHmacC tightWidths
        (prfHmacM5FinishHC (AuthKindFuels.ofBudget S b)))) (.cons r0.2 (.cons r0.1 .nil))) r' :=
  queriesLeave_of_bound (m5IntFinish_queryBound (S := S) (b := b) fp r0.2 r0.1) hr'
    (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)

private theorem m5IntLoop_queriesLeave {S : Setup} (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (m : OracleComp (unifSpec + authSpec S) Bool)
    (onUsed onRem recvRem chalRem rem : ℕ) (st : HmStM5.denote)
    (hOnB : IsQueryBoundP m (fun q => isGameKind (authGame S) 0 q = true) onRem)
    (hRecvB : IsQueryBoundP m isAuthRecvQuery recvRem)
    (hOtot : onUsed + onRem ≤ min b.q_on b.q_total)
    (hInv : M5ArmInv onUsed chalRem st.1.2)
    (hRem : m5PendLen st + recvRem + chalRem ≤ rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun (p : Bool × HmStM5.denote) r => m5PendLen p.2 ≤ r)
      ((simulateQ (wireHandlerImpl (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
          (prfHmacM5HandleHC S (AuthKindFuels.ofBudget S b))))) m).run st) rem := by
  let hC := reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
    (prfHmacM5HandleHC S (AuthKindFuels.ofBudget S b)))
  show QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun (p : Bool × HmStM5.denote) r => m5PendLen p.2 ≤ r)
    ((simulateQ (wireHandlerImpl hC) m).run st) rem
  induction m using OracleComp.inductionOn generalizing onUsed onRem recvRem chalRem rem st with
  | pure b' =>
      simp only [simulateQ_pure]
      exact queriesLeave_pure _ (by dsimp only; omega)
  | query_bind q0 mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hOnB hRecvB
      rcases q0 with u0 | t0
      · have hrun : ((simulateQ (wireHandlerImpl hC)
            (liftM ((unifSpec + authSpec S).query (.inl u0)) >>= mx)).run st) =
            (liftM ((unifSpec + wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw))).query (.inl u0)) :
              OracleComp _ _) >>= fun v => (simulateQ (wireHandlerImpl hC) (mx v)).run st := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hfO : isGameKind (authGame S) 0 (.inl u0) = false := rfl
        have hfR : ¬isAuthRecvQuery (S := S) (.inl u0) := by simp [isAuthRecvQuery]
        simp only [hfO, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hOnB
        simp only [hfR, not_false_eq_true, true_or, ↓reduceIte, true_and] at hRecvB
        exact queriesLeave_inl_query_bind u0 _ rfl (fun v =>
          ih v onUsed onRem recvRem chalRem rem st (hOnB v) (hRecvB v) hOtot hInv hRem)
      · have hrun : ((simulateQ (wireHandlerImpl hC)
            (liftM ((unifSpec + authSpec S).query (.inr t0)) >>= mx)).run st) =
            ((fun p => ((authCodec S).rdec t0 p.1, p.2)) <$>
              wireEval hC (.cons st (.cons ((authCodec S).qenc t0) .nil))) >>=
              fun v => (simulateQ (wireHandlerImpl hC) (mx v.1)).run v.2 := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk]
        rw [hrun]
        have hOnPos : isGameKind (authGame S) 0 (.inr t0) = true → 0 < onRem := fun hk => by
          simp only [hk, not_true_eq_false, false_or, ↓reduceIte] at hOnB; exact hOnB.1
        have hRecvPos : isAuthRecvQuery (.inr t0) → 0 < recvRem := fun hr => by
          simp only [hr, not_true_eq_false, false_or, ↓reduceIte] at hRecvB; exact hRecvB.1
        refine queriesLeave_bind
          (Mid := fun (v : authSpec S t0 × HmStM5.denote) r => ∃ chalRem',
            M5ArmInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) chalRem' v.2.1.2 ∧
            m5PendLen v.2 + (recvRem - if isAuthRecvQuery (.inr t0) then 1 else 0) + chalRem' ≤ r)
          (queriesLeave_map
            (fun (p : ((authCodec S).R.prod HmStM5).denote) => ((authCodec S).rdec t0 p.1, p.2))
            (m5IntHandle_queriesLeave b hw onUsed recvRem chalRem rem st t0 hInv
              (fun hk => by have := hOnPos hk; omega) hRecvPos hRem)
            (fun _ _ hr => hr))
          fun v r ⟨cr, hInv', hrB⟩ => ?_
        by_cases hk : isGameKind (authGame S) 0 (.inr t0) = true <;>
          by_cases hr : isAuthRecvQuery (.inr t0)
        · simp only [hk, not_true_eq_false, false_or, ↓reduceIte] at hOnB hInv'
          simp only [hr, not_true_eq_false, false_or, ↓reduceIte] at hRecvB hrB
          have _ := hOnB.1; have _ := hRecvB.1
          exact ih v.1 (onUsed + 1) (onRem - 1) (recvRem - 1) cr r v.2
            (hOnB.2 v.1) (hRecvB.2 v.1) (by omega) hInv' hrB
        · simp only [hk, not_true_eq_false, false_or, ↓reduceIte] at hOnB hInv'
          simp only [hr, not_false_eq_true, true_or, ↓reduceIte, true_and, Nat.sub_zero] at hRecvB hrB
          have _ := hOnB.1
          exact ih v.1 (onUsed + 1) (onRem - 1) recvRem cr r v.2
            (hOnB.2 v.1) (hRecvB v.1) (by omega) hInv' hrB
        · have hkf : isGameKind (authGame S) 0 (.inr t0) = false := Bool.eq_false_iff.mpr hk
          simp only [hkf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and, Nat.add_zero] at hOnB hInv'
          simp only [hr, not_true_eq_false, false_or, ↓reduceIte] at hRecvB hrB
          exact ih v.1 onUsed onRem (recvRem - 1) cr r v.2
            (hOnB v.1) (hRecvB.2 v.1) hOtot hInv' hrB
        · have hkf : isGameKind (authGame S) 0 (.inr t0) = false := Bool.eq_false_iff.mpr hk
          simp only [hkf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and, Nat.add_zero] at hOnB hInv'
          simp only [hr, not_false_eq_true, true_or, ↓reduceIte, true_and, Nat.sub_zero] at hRecvB hrB
          exact ih v.1 onUsed onRem recvRem cr r v.2
            (hOnB v.1) (hRecvB v.1) hOtot hInv' hrB

private theorem auIntM5_wireRedR_queryCap_hm {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    {u : Unit} {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hRecv : IsQueryBoundP oa isAuthRecvQuery S.N_recv_tot) :
    IsQueryBoundP
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))) (fun _ => oa) u)
      (fun q => wirePred ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
        (intChalPreds 0) q = true)
      (S.N_recv_tot + 1) := by
  dsimp only [wireRedR, reSampR, canonPrfHmacR, prfHmacM5_1KeyKindProgH]
  exact (queriesLeave_to_isQueryBoundP (P := hmP0 (pqBaseSampFn w hw))
    (Post := fun _ _ => True)
    (queriesLeave_bind3
      (m5IntInit_queriesLeave (S := S) b (pqBaseSampFn w hw) u)
      (fun p r ⟨hInv0, hr0Le⟩ => m5IntLoop_queriesLeave b hw oa 0 (authKindCounts b 0)
        S.N_recv_tot 1 r p.2 (hAdv.2.1 0) hRecv
        (Nat.zero_add (min b.q_on b.q_total)).le hInv0 hr0Le)
      (fun r0 r' hr' => m5IntFinish_queriesLeave (S := S) (b := b) (pqBaseSampFn w hw) r0 r' hr'))).mono le_rfl

section FinalQueryCaps
attribute [local irreducible] prfHmacM5_1KeyKindProgH

private theorem auIntM5_wireRedR_queryCap_prim {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    {u : Unit} {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hTot : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total) :
    IsQueryBoundP
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))) (fun _ => oa) u)
      (fun q => wirePred ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
        (intChalPreds 1) q = true)
      (primQueryBudget S b) :=
  (hm_prim_queryBound_of_prog (pqBaseSampFn w hw) (prfHmacM5_1KeyKindProgH S b)
    (prfHmacM5_1KeyKindProgH_q_prim S b) oa hTot u).mono le_rfl

/-- **Closed Audit-M5 `Auth.int` `wireRedR` query-cap bound** (`![S.N_recv_tot + 1, primQueryBudget S b]`). -/
theorem auIntM5_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    {u : Unit} {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hRecv : IsQueryBoundP oa isAuthRecvQuery S.N_recv_tot) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w hw)
          (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))) (fun _ => oa) u)
        (fun q => wirePred ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
          (intChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) := by
  intro j
  fin_cases j
  · exact auIntM5_wireRedR_queryCap_hm hw hAdv hRecv
  · exact auIntM5_wireRedR_queryCap_prim hw hAdv.1

/-- `QueryBounded` (`AuthAdvOK S b oa`) wrapper for `auIntM5_wireRedR_queryCaps`. -/
theorem auIntM5_wireRedR_queryCaps_of_queryBounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hw : 0 < w) {u : Unit} {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hQB : QueryBounded (⟨oa⟩ : AuthAdversary S) b) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w hw)
          (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))) (fun _ => oa) u)
        (fun q => wirePred ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
          (intChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) :=
  auIntM5_wireRedR_queryCaps hw hAdv hQB.2.2.1

end FinalQueryCaps

end ThreeArmProof

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntQCap
