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
- `j = 0` (`S.N_recv_tot + 1`): unified 3-arm `CompQL` / `QueriesLeave` invariant
  `M5ArmInv onUsed chalRem st.1.2 ∧ m5PendLen st + recvRem + chalRem ≤ rem`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntQCap

open OracleComp (IsQueryBoundP construct_query_bind isQueryBoundP_bind isQueryBoundP_pure
  isQueryBoundP_query_bind_iff)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery Bytes QueryBudget QueryBounded Setup authMaxMsgLen
  authMaxWireLen authSpec isAuthRecvQuery primQueryBudget)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (B PSamp pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext bindV caseOptV caseSumV eCaseSum eFind
  eLet eLet2 eMap idealShadowTy letV liftPrimComp msgKeysTy nat2Eq nat3Eq natEq sampleChal sidEq v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp (letC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (dedupE emptyMuE encContTy encPostC
  hmEncPreC hmEncPreIdC hmForgeC hmForgeIdC hmKeyIdC mapMV muChal muKeyIdEq muKeyIdTy muKeys muMk
  muPend muStTy queryHmacEval)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac compRename compRename_queries embedCtx
  embedEnv embedTy embedVal embedVal_projVal exprRename_eval liftRen mapComp mapExpr mapExpr_eval
  mapSampCast projVal tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ liftExpr2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy liftM5Comp1 liftM5PrimChal1 m5RecvSchedResTy preparedM5RecvTy preparedM5SendTy
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
  (roM5ShadowArmC_queries_zero roRootM5ShadowArmC_queries_zero syncM5ShadowRespC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (RSIntArm
  addNonB2IfSBAtomicE addNonB2IfSBE armAJt armAMk armAMuSt armANextKey armASaltKeys armASendKeys
  armAStTy armBStTy armSForged armSMk armSNonB2 armSSIdx armSSendCount armSStTy bumpSendCountIfSE
  intArmAtomicTy intArmStateTy intShadowStTy m5IntAFinishC m5IntARecvSchedC m5IntBRecvSchedC
  m5IntBTagChalC m5IntBaseArmC m5IntFinishLegC m5IntInitLegC m5IntSRecvSchedC prfHmacM5FinishC
  prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (intShadowStHTy
  m5IntASendTailHC m5IntRecvArmHC m5IntRecvHC m5IntSSendTailHC m5IntSendArmHC m5IntSendHC
  prfHmacM5FinishHC prfHmacM5HandleHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
  (prfHmacM5_1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (QueriesLeave hm_prim_queryBound_of_prog
  wireEval_weighted_queryBound wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC canonPrfHmacC_queries
  canonPrfHmacR mapQueryComp mapQueryRed pqPrfHmacWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded intChalPreds
  isGameKind)

/-! ## §1. `QueriesLeave` & Direct `CompQL` Weakest-Precondition Semantics -/

private theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (x : u.denote) (ρ : Env Γ) (vr : Var Γ t) :
    (Env.cons x ρ).get (.succ vr) = ρ.get vr := rfl

local macro "eval_env" : tactic =>
  `(tactic| dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ])

section CompQLCore

private abbrev legHmIface := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface

private theorem queriesLeave_to_isQueryBoundP {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {rem : ℕ}
    (h : QueriesLeave P Post oa rem) :
    IsQueryBoundP oa (fun q => P q = true) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
      simp only [QueriesLeave, construct_query_bind] at h
      rw [isQueryBoundP_query_bind_iff]
      cases hp : P q with
      | false =>
          simp only [hp, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
          exact fun u => ih u (h u)
      | true =>
          simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
          exact ⟨Nat.pos_of_ne_zero (Nat.ne_of_gt h.1), fun u => ih u (h.2 u)⟩

private theorem queriesLeave_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Bool} {Mid : α → ℕ → Prop} {Post : β → ℕ → Prop}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {rem : ℕ}
    (ha : QueriesLeave P Mid oa rem)
    (hb : ∀ a r, Mid a r → QueriesLeave P Post (ob a) r) :
    QueriesLeave P Post (oa >>= ob) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a =>
      simp only [pure_bind]
      exact hb a rem ha
  | query_bind q mx ih =>
      simp only [QueriesLeave, construct_query_bind] at ha
      rw [bind_assoc]
      simp only [QueriesLeave, construct_query_bind]
      split_ifs at ha ⊢
      · exact ⟨ha.1, fun u => ih u (ha.2 u)⟩
      · exact fun u => ih u (ha u)

private theorem queriesLeave_of_isQueryBoundP {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {k rem : ℕ}
    (hk : IsQueryBoundP oa (fun q => P q = true) k) (hle : k ≤ rem)
    (hPost : ∀ a ∈ support oa, ∀ r, rem - k ≤ r → (k = 0 → r = rem) → Post a r) :
    QueriesLeave P Post oa rem := by
  induction oa using OracleComp.inductionOn generalizing k rem with
  | pure a => exact hPost a (by simp) rem (Nat.sub_le rem k) (fun _ => rfl)
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hk
      simp only [QueriesLeave, construct_query_bind]
      cases hp : P q with
      | false =>
          simp only [hp, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hk ⊢
          refine fun u => ih u (hk u) hle fun a ha r hr h0 => hPost a ?_ r hr h0
          rw [mem_support_bind_iff]
          exact ⟨u, by simp, ha⟩
      | true =>
          simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at hk ⊢
          have hk1 : 0 < k := hk.1
          refine ⟨by omega, fun u => ih u (hk.2 u) (by omega) fun a ha r hr _ => ?_⟩
          refine hPost a ?_ r (by omega) (fun h0 => absurd h0 (Nat.ne_of_gt hk1))
          rw [mem_support_bind_iff]
          exact ⟨u, by simp, ha⟩

private abbrev isHmQ : pqPrfHmacIface.Tag → Bool
  | .inl _ => false
  | .inr _ => true

private noncomputable abbrev isHmQLeg : legHmIface.Tag → Bool
  | .inl _ => false
  | .inr _ => true

private abbrev wtHmPrf : pqPrfHmacIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private abbrev hmP0 (fp : SampFn pqPrfHmacIface) :
    (unifSpec + wireSpec (reSampI pqPrfHmacIface fp)).Domain → Bool :=
  wirePred ((pqPrfHmacWireSecW tightWidths).reSamp fp) (intChalPreds 0)

private theorem hmP0_wt (fp : SampFn pqPrfHmacIface) (g : pqPrfHmacIface.Tag)
    (x : (pqPrfHmacIface.dom g).denote) (h : hmP0 fp (.inr ⟨g, x⟩) = true) : 1 ≤ wtHmPrf g := by
  rcases g with _ | _
  · dsimp [hmP0, wirePred, WireIso.WireSec.reSamp, pqPrfHmacWireSecW, intChalPreds] at h
    cases h
  · exact le_rfl

private theorem canonHmReSamp_queries_wtPrf (fp : SampFn pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    (reSampC fp (canonPrfHmacC tightWidths c)).queries (I := reSampI pqPrfHmacIface fp)
      wtHmPrf (fun _ => 0) = c.queries wtHmPrf (fun _ => 0) :=
  (queries_reSampC fp wtHmPrf (fun _ => 0) (canonPrfHmacC tightWidths c)).trans
    (canonPrfHmacC_queries tightWidths (fun _ => rfl) (fun _ => rfl) c)

private theorem wt_isHmQ_eq : (fun g : pqPrfHmacIface.Tag => if isHmQ g then 1 else 0) = wtHmPrf := by
  funext g
  cases g with
  | inl _ => rfl
  | inr _ => rfl

private theorem queries_zero_of_zero {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    c.queries (fun _ => if (false : Bool) = true then 1 else 0) (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ i1 i2 =>
      dsimp only [Comp.queries]
      rw [i1, i2]
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      dsimp only [Comp.queries]
      rw [i1, i2]
      exact Nat.max_self 0
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [Comp.queries]
      rw [ih, Nat.mul_zero]

private theorem queries_zero_of_prim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp c).queries (fun g => if isHmQLeg g then 1 else 0) (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ i1 i2 =>
      dsimp only [liftPrimComp, Comp.queries]
      rw [i1, i2]
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      dsimp only [liftPrimComp, Comp.queries]
      rw [i1, i2]
      exact Nat.max_self 0
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [liftPrimComp, Comp.queries]
      rw [ih, Nat.mul_zero]

private theorem mapComp_tlPrfHmac_queries_eq {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps legHmIface Γ t) :
    (mapComp tlPrfHmac c).queries (fun g => if isHmQ g then 1 else 0) (fun _ => 0) =
      c.queries (fun g => if isHmQLeg g then 1 else 0) (fun _ => 0) := by
  induction c with
  | ret _ => rfl
  | sample s _ =>
      dsimp only [mapComp, mapSampCast]
      cases s with
      | _ => rfl
  | query g _ =>
      cases g with
      | inl p =>
          cases p with
          | _ => rfl
      | inr _ => rfl
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      dsimp only [mapComp, Comp.queries]
      rw [i1, i2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [mapComp, Comp.queries]
      rw [ih]

/-- Weakest-precondition query-budget semantics directly on `Comp`, abstracting over `reSampC` and
`canonPrfHmacC` and stepping through `letV` / `bindV` / `ite` / `caseOptV` / `caseSumV` in O(1). -/
private def CompQL {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (isQ : I.Tag → Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Comp O I Γ t → Env Γ → (t.denote → ℕ → Prop) → ℕ → Prop
  | _, _, .ret e, ρ, Post, rem => Post (e.eval ρ) rem
  | _, _, .sample _ _, _, Post, rem => ∀ x, Post x rem
  | _, _, .query g _, _, Post, rem =>
      if isQ g then 1 ≤ rem ∧ ∀ y, Post y (rem - 1) else ∀ y, Post y rem
  | _, _, .bind c k, ρ, Post, rem =>
      CompQL isQ c ρ (fun x r => CompQL isQ k (.cons x ρ) Post r) rem
  | _, _, .ite b c d, ρ, Post, rem =>
      if b.eval ρ then CompQL isQ c ρ Post rem else CompQL isQ d ρ Post rem
  | _, _, .caseOpt e n s, ρ, Post, rem =>
      Option.casesOn (e.eval ρ) (CompQL isQ n ρ Post rem) (fun x => CompQL isQ s (.cons x ρ) Post rem)
  | _, _, .caseSum e l r, ρ, Post, rem =>
      Sum.casesOn (e.eval ρ) (fun x => CompQL isQ l (.cons x ρ) Post rem)
        (fun y => CompQL isQ r (.cons y ρ) Post rem)
  | _, _, .mapM K xs f, ρ, Post, rem =>
      let q := ((xs.eval ρ).take K).length * f.queries (fun g => if isQ g then 1 else 0) (fun _ => 0)
      q ≤ rem ∧ ∀ y r, rem - q ≤ r → (q = 0 → r = rem) → Post y r
  | _, _, c, _, Post, rem =>
      c.queries (fun g => if isQ g then 1 else 0) (fun _ => 0) = 0 ∧ ∀ y, Post y rem

private theorem CompQL.mono {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {isQ : I.Tag → Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Comp O I Γ t} {ρ : Env Γ} {P Q : t.denote → ℕ → Prop} {rem : ℕ}
    (h : CompQL isQ c ρ P rem) (hPQ : ∀ x r, P x r → Q x r) : CompQL isQ c ρ Q rem := by
  induction c generalizing rem with
  | ret _ => exact hPQ _ _ h
  | sample _ _ => exact fun x => hPQ x rem (h x)
  | query _ _ =>
      dsimp only [CompQL] at h ⊢
      split_ifs at h ⊢
      · exact ⟨h.1, fun y => hPQ y _ (h.2 y)⟩
      · exact fun y => hPQ y _ (h y)
  | bind _ _ ihc ihk => exact ihc h fun x r hx => ihk hx hPQ
  | ite _ _ _ ihc ihd =>
      dsimp only [CompQL] at h ⊢
      split_ifs at h ⊢
      · exact ihc h hPQ
      · exact ihd h hPQ
  | caseOpt e _ _ ihn ihs =>
      dsimp only [CompQL] at h ⊢
      generalize e.eval ρ = opt at h ⊢
      cases opt with
      | none => exact ihn h hPQ
      | some _ => exact ihs h hPQ
  | caseSum e _ _ ihl ihr =>
      dsimp only [CompQL] at h ⊢
      generalize e.eval ρ = s at h ⊢
      cases s with
      | inl _ => exact ihl h hPQ
      | inr _ => exact ihr h hPQ
  | mapM _ _ _ => exact ⟨h.1, fun y r hr h0 => hPQ y r (h.2 y r hr h0)⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact ⟨h.1, fun y => hPQ y rem (h.2 y)⟩

private theorem CompQL.of_queries_zero {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {isQ : I.Tag → Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Comp O I Γ t} (hq0 : c.queries (fun g => if isQ g then 1 else 0) (fun _ => 0) = 0)
    (ρ : Env Γ) {Post : t.denote → ℕ → Prop} {rem : ℕ} (hPost : ∀ y, Post y rem) :
    CompQL isQ c ρ Post rem := by
  induction c with
  | ret _ => exact hPost _
  | sample _ _ => exact hPost
  | query g _ =>
      dsimp only [CompQL]
      dsimp only [Comp.queries] at hq0
      cases hg : isQ g with
      | false => exact hPost
      | true =>
          rw [hg] at hq0
          exact absurd hq0 (by decide)
  | bind _ _ ihc ihk =>
      obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp hq0
      exact ihc h1 ρ fun x => ihk h2 (.cons x ρ) hPost
  | ite _ _ _ ihc ihd =>
      obtain ⟨h1, h2⟩ := Nat.max_eq_zero_iff.mp hq0
      dsimp only [CompQL]
      split_ifs
      · exact ihc h1 ρ hPost
      · exact ihd h2 ρ hPost
  | caseOpt e _ _ ihn ihs =>
      obtain ⟨h1, h2⟩ := Nat.max_eq_zero_iff.mp hq0
      dsimp only [CompQL]
      cases e.eval ρ with
      | none => exact ihn h1 ρ hPost
      | some x => exact ihs h2 (.cons x ρ) hPost
  | caseSum e _ _ ihl ihr =>
      obtain ⟨h1, h2⟩ := Nat.max_eq_zero_iff.mp hq0
      dsimp only [CompQL]
      cases e.eval ρ with
      | inl x => exact ihl h1 (.cons x ρ) hPost
      | inr y => exact ihr h2 (.cons y ρ) hPost
  | mapM K xs f =>
      have hq : ((xs.eval ρ).take K).length *
          f.queries (fun g => if isQ g then 1 else 0) (fun _ => 0) = 0 := by
        dsimp only [Comp.queries] at hq0
        rcases Nat.mul_eq_zero.mp hq0 with hK | hf
        · simp [hK]
        · simp [hf]
      dsimp only [CompQL]
      rw [hq]
      exact ⟨Nat.zero_le _, fun y r _ h0 => (h0 rfl) ▸ hPost y⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact ⟨hq0, hPost⟩

private theorem CompQL.of_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {isQ : I.Tag → Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {e : Expr O Γ t} {ρ : Env Γ} {Post : t.denote → ℕ → Prop} {rem : ℕ}
    (h : Post (e.eval ρ) rem) : CompQL isQ (.ret e) ρ Post rem := h

private theorem CompQL.of_bind_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {isQ : I.Tag → Bool} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {c : Comp O I Γ a} {e : Expr O (a :: Γ) b} {ρ : Env Γ}
    {Post : b.denote → ℕ → Prop} {rem : ℕ}
    (hc : CompQL isQ c ρ (fun x r => Post (e.eval (.cons x ρ)) r) rem) :
    CompQL isQ (.bind c (.ret e)) ρ Post rem := hc

private theorem CompQL.of_ite {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {isQ : I.Tag → Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {Post : t.denote → ℕ → Prop} {rem : ℕ}
    (ht : b.eval ρ = true → CompQL isQ c ρ Post rem)
    (hf : b.eval ρ = false → CompQL isQ d ρ Post rem) :
    CompQL isQ (.ite b c d) ρ Post rem := by
  dsimp only [CompQL]
  cases hb : b.eval ρ with
  | true => exact ht hb
  | false => exact hf hb

private theorem CompQL.of_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {isQ : I.Tag → Bool} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b}
    {ρ : Env Γ} {Post : b.denote → ℕ → Prop} {rem : ℕ}
    (hk : ∀ x, x = e.eval ρ → CompQL isQ (k .zero) (.cons x ρ) Post rem) :
    CompQL isQ (letV e k) ρ Post rem := hk (e.eval ρ) rfl

private theorem CompQL.of_caseOptV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {isQ : I.Tag → Bool} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a.opt} {n : Comp pqxdhOps I Γ b}
    {s : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b}
    {ρ : Env Γ} {Post : b.denote → ℕ → Prop} {rem : ℕ}
    (hn : e.eval ρ = none → CompQL isQ n ρ Post rem)
    (hs : ∀ x, e.eval ρ = some x → CompQL isQ (s .zero) (.cons x ρ) Post rem) :
    CompQL isQ (caseOptV e n s) ρ Post rem := by
  dsimp only [caseOptV, CompQL]
  cases he : e.eval ρ with
  | none => exact hn he
  | some x => exact hs x he

private theorem CompQL.of_caseSumV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {isQ : I.Tag → Bool} {Γ : List (Ty pqSig)} {a b c : Ty pqSig}
    {e : Expr pqxdhOps Γ (a.sum b)}
    {l : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) c}
    {r : Var (b :: Γ) b → Comp pqxdhOps I (b :: Γ) c}
    {ρ : Env Γ} {Post : c.denote → ℕ → Prop} {rem : ℕ}
    (hl : ∀ x, e.eval ρ = .inl x → CompQL isQ (l .zero) (.cons x ρ) Post rem)
    (hr : ∀ y, e.eval ρ = .inr y → CompQL isQ (r .zero) (.cons y ρ) Post rem) :
    CompQL isQ (caseSumV e l r) ρ Post rem := by
  dsimp only [caseSumV, CompQL]
  cases he : e.eval ρ with
  | inl x => exact hl x he
  | inr y => exact hr y he

private theorem CompQL.of_bindV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {isQ : I.Tag → Bool} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps I Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b}
    {ρ : Env Γ} {Mid : a.denote → ℕ → Prop} {Post : b.denote → ℕ → Prop} {rem : ℕ}
    (hc : CompQL isQ c ρ Mid rem)
    (hk : ∀ x r, Mid x r → CompQL isQ (k .zero) (.cons x ρ) Post r) :
    CompQL isQ (bindV c k) ρ Post rem := by
  dsimp only [bindV, CompQL]
  exact CompQL.mono hc hk

private theorem CompQL.of_bindV_zero {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {Post : b.denote → ℕ → Prop} {rem : ℕ}
    (hk : ∀ x, CompQL (fun _ => false) (k .zero) (.cons x ρ) Post rem) :
    CompQL (fun _ => false) (bindV c k) ρ Post rem :=
  CompQL.of_queries_zero (queries_zero_of_zero c) ρ hk

private theorem CompQL.of_bindV_prim {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps legHmIface (a :: Γ) b}
    {ρ : Env Γ} {Post : b.denote → ℕ → Prop} {rem : ℕ}
    (hk : ∀ x, CompQL isHmQLeg (k .zero) (.cons x ρ) Post rem) :
    CompQL isHmQLeg (bindV (liftPrimComp c) k) ρ Post rem :=
  CompQL.of_queries_zero (queries_zero_of_prim c) ρ hk

private theorem CompQL.of_bindV_sample {Γ : List (Ty pqSig)} {s : PSamp} {b : Ty pqSig}
    {k : Var (s.ty :: Γ) s.ty → Comp pqxdhOps legHmIface (s.ty :: Γ) b}
    {ρ : Env Γ} {Post : b.denote → ℕ → Prop} {rem : ℕ}
    (hk : ∀ x, CompQL isHmQLeg (k .zero) (.cons x ρ) Post rem) :
    CompQL isHmQLeg (bindV (sampleChal s) k) ρ Post rem := hk

private theorem CompQL.of_liftPrim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env Γ) {P : t.denote → ℕ → Prop} {rem : ℕ}
    (h : CompQL (fun _ => false) c ρ P rem) :
    CompQL isHmQLeg (liftPrimComp c) ρ (fun y r => r = rem ∧ P y rem) rem := by
  induction c generalizing rem with
  | ret _ => exact ⟨rfl, h⟩
  | sample _ _ | query _ _ => exact fun x => ⟨rfl, h x⟩
  | bind _ _ ihc ihk =>
      dsimp only [liftPrimComp, CompQL]
      exact CompQL.mono (ihc ρ h) fun x r ⟨hr, hx⟩ => by
        subst hr
        exact ihk (.cons x ρ) hx
  | ite _ _ _ ihc ihd =>
      dsimp only [liftPrimComp, CompQL] at h ⊢
      split_ifs at h ⊢
      · exact ihc ρ h
      · exact ihd ρ h
  | caseOpt e _ _ ihn ihs =>
      dsimp only [liftPrimComp, CompQL] at h ⊢
      generalize e.eval ρ = opt at h ⊢
      cases opt with
      | none => exact ihn ρ h
      | some x => exact ihs (.cons x ρ) h
  | caseSum e _ _ ihl ihr =>
      dsimp only [liftPrimComp, CompQL] at h ⊢
      generalize e.eval ρ = s at h ⊢
      cases s with
      | inl x => exact ihl (.cons x ρ) h
      | inr y => exact ihr (.cons y ρ) h
  | mapM K xs f =>
      have hq : ((xs.eval ρ).take K).length *
          f.queries (fun _ => if (false : Bool) = true then 1 else 0) (fun _ => 0) = 0 := by
        rw [queries_zero_of_zero f, Nat.mul_zero]
      exact CompQL.of_queries_zero (queries_zero_of_prim (.mapM K xs f)) ρ fun y =>
        ⟨rfl, h.2 y rem (Nat.sub_le _ _) (fun _ => rfl)⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact CompQL.of_queries_zero (queries_zero_of_prim _) ρ fun y => ⟨rfl, h.2 y⟩

private theorem liftRen_get {S₀ : Sig} {Γ Δ : List (Ty S₀)} {u : Ty S₀}
    {ξ : ∀ {a}, Var Γ a → Var Δ a} {ρ : Env Γ} {ρ' : Env Δ} (x : u.denote)
    (hρ : ∀ {a} (vr : Var Γ a), ρ'.get (ξ vr) = ρ.get vr) :
    ∀ {a} (vr : Var (u :: Γ) a), (Env.cons x ρ').get (liftRen ξ vr) = (Env.cons x ρ).get vr
  | _, .zero => rfl
  | _, .succ vr => hρ vr

private theorem CompQL.of_compRename {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {isQ : I.Tag → Bool} {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (vr : Var Γ a), ρ'.get (ξ vr) = ρ.get vr)
    {Post : t.denote → ℕ → Prop} {rem : ℕ} (h : CompQL isQ c ρ Post rem) :
    CompQL isQ (compRename ξ c) ρ' Post rem := by
  induction c generalizing Δ rem with
  | ret e =>
      dsimp only [compRename, CompQL]
      rw [exprRename_eval e ξ ρ ρ' hρ]
      exact h
  | sample _ _ | query _ _ => exact h
  | bind _ _ ihc ihk =>
      exact ihc ξ ρ ρ' hρ (CompQL.mono h fun x r hx =>
        ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get x hρ) hx)
  | ite b _ _ ihc ihd =>
      dsimp only [compRename, CompQL] at h ⊢
      rw [exprRename_eval b ξ ρ ρ' hρ]
      split_ifs at h ⊢
      · exact ihc ξ ρ ρ' hρ h
      · exact ihd ξ ρ ρ' hρ h
  | caseOpt e _ _ ihn ihs =>
      dsimp only [compRename, CompQL] at h ⊢
      rw [exprRename_eval e ξ ρ ρ' hρ]
      generalize e.eval ρ = opt at h ⊢
      cases opt with
      | none => exact ihn ξ ρ ρ' hρ h
      | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get x hρ) h
  | caseSum e _ _ ihl ihr =>
      dsimp only [compRename, CompQL] at h ⊢
      rw [exprRename_eval e ξ ρ ρ' hρ]
      generalize e.eval ρ = s at h ⊢
      cases s with
      | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get x hρ) h
      | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (liftRen_get y hρ) h
  | mapM K xs f =>
      dsimp only [compRename, CompQL] at h ⊢
      rw [exprRename_eval xs ξ ρ ρ' hρ, compRename_queries]
      exact h
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact ⟨(compRename_queries _ _ ξ _).trans h.1, h.2⟩

private theorem CompQL.of_mapComp_tlPrfHmac {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps legHmIface Γ t) (ρ : Env Γ)
    {Post : (embedTy t).denote → ℕ → Prop} {rem : ℕ}
    (h : CompQL isHmQLeg c ρ (fun x r => Post (embedVal t x) r) rem) :
    CompQL isHmQ (mapComp tlPrfHmac c) (embedEnv ρ) Post rem := by
  have hLoop : ∀ {Γ' t'} (c' : Comp pqxdhOps legHmIface Γ' t') (ρ' : Env Γ')
      {P' : (embedTy t').denote → ℕ → Prop} {r' : ℕ},
      c'.queries (fun g => if isHmQLeg g then 1 else 0) (fun _ => 0) = 0 →
      (∀ y, P' (embedVal t' y) r') →
      CompQL isHmQ (mapComp tlPrfHmac c') (embedEnv ρ') P' r' := by
    intro Γ' t' c' ρ' P' r' hq0 hP
    exact CompQL.of_queries_zero ((mapComp_tlPrfHmac_queries_eq c').trans hq0)
      (embedEnv ρ') fun y => embedVal_projVal _ y ▸ hP (projVal _ y)
  induction c generalizing rem with
  | ret e =>
      dsimp only [mapComp, CompQL]
      rw [mapExpr_eval e ρ]
      exact h
  | sample s _ =>
      refine CompQL.of_queries_zero ?_ (embedEnv ρ) fun x => embedVal_projVal _ x ▸ h (projVal _ x)
      dsimp only [mapComp, mapSampCast]
      cases s with
      | _ => rfl
  | query g _ =>
      cases g with
      | inl p =>
          cases p with
          | _ => exact CompQL.of_queries_zero rfl (embedEnv ρ) fun y =>
              embedVal_projVal _ y ▸ h (projVal _ y)
      | inr _ => exact h
  | bind _ _ ihc ihk => exact ihc ρ (CompQL.mono h fun x _ hx => ihk (.cons x ρ) hx)
  | ite b _ _ ihc ihd =>
      dsimp only [mapComp, CompQL] at h ⊢
      rw [show (mapExpr b).eval (embedEnv ρ) = b.eval ρ from mapExpr_eval b ρ]
      split_ifs at h ⊢
      · exact ihc ρ h
      · exact ihd ρ h
  | caseOpt e _ _ ihn ihs =>
      dsimp only [mapComp, CompQL] at h ⊢
      rw [mapExpr_eval e ρ]
      generalize e.eval ρ = opt at h ⊢
      cases opt with
      | none => exact ihn ρ h
      | some x => exact ihs (.cons x ρ) h
  | caseSum e _ _ ihl ihr =>
      dsimp only [mapComp, CompQL] at h ⊢
      rw [mapExpr_eval e ρ]
      generalize e.eval ρ = s at h ⊢
      cases s with
      | inl x => exact ihl (.cons x ρ) h
      | inr y => exact ihr (.cons y ρ) h
  | mapM K xs f =>
      dsimp only [mapComp, CompQL] at h ⊢
      have hLen : (((mapExpr xs).eval (embedEnv ρ)).take K).length = ((xs.eval ρ).take K).length := by
        rw [mapExpr_eval xs ρ]
        dsimp only [embedVal]
        rw [List.length_take, List.length_map, List.length_take]
      rw [hLen, mapComp_tlPrfHmac_queries_eq f]
      exact ⟨h.1, fun y r hr h0 =>
        embedVal_projVal (.list _) y ▸ h.2 (projVal (.list _) y) r hr h0⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact hLoop _ ρ h.1 h.2

private theorem CompQL.to_queriesLeave (fp : SampFn pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ)
    {Post : t.denote → ℕ → Prop} {rem : ℕ} (h : CompQL isHmQ c ρ Post rem) :
    QueriesLeave (hmP0 fp) Post (wireEval (reSampC fp (canonPrfHmacC tightWidths c)) ρ) rem := by
  have hInl : ∀ u0, ¬(hmP0 fp (.inl u0) = true) := fun _ => by simp [hmP0, wirePred]
  have hZero : ∀ {Γ' t'} (c' : Comp pqAtomicOps pqPrfHmacIface Γ' t') (ρ' : Env Γ')
      {Post' : t'.denote → ℕ → Prop} {rem' : ℕ},
      c'.queries wtHmPrf (fun _ => 0) = 0 → (∀ y, Post' y rem') →
      QueriesLeave (hmP0 fp) Post' (wireEval (reSampC fp (canonPrfHmacC tightWidths c')) ρ') rem' := by
    intro Γ' t' c' ρ' Post' rem' hq0 hP
    exact queriesLeave_of_isQueryBoundP (k := 0)
      ((wireEval_weighted_queryBound (P := fun q => hmP0 fp q = true) wtHmPrf
        hInl (hmP0_wt fp) _ _).mono ((canonHmReSamp_queries_wtPrf fp c').trans hq0).le)
      (Nat.zero_le _) (fun y _ _ _ hr => (hr rfl) ▸ hP y)
  induction c generalizing rem with
  | ret _ => exact h
  | sample s e => exact hZero (.sample s e) ρ rfl h
  | query g e =>
      cases g with
      | inl p => exact hZero (.query (I := pqPrfHmacIface) (Sum.inl p) e) ρ rfl h
      | inr _ => exact h
  | bind _ _ ihc ihk => exact queriesLeave_bind (ihc ρ h) (fun x _ hx => ihk (.cons x ρ) hx)
  | ite _ _ _ ihc ihd =>
      dsimp only [CompQL, canonPrfHmacC, mapQueryComp, reSampC, wireEval] at h ⊢
      split_ifs at h ⊢
      · exact ihc ρ h
      · exact ihd ρ h
  | caseOpt e _ _ ihn ihs =>
      dsimp only [CompQL, canonPrfHmacC, mapQueryComp, reSampC, wireEval] at h ⊢
      generalize e.eval ρ = opt at h ⊢
      cases opt with
      | none => exact ihn ρ h
      | some x => exact ihs (.cons x ρ) h
  | caseSum e _ _ ihl ihr =>
      dsimp only [CompQL, canonPrfHmacC, mapQueryComp, reSampC, wireEval] at h ⊢
      generalize e.eval ρ = s at h ⊢
      cases s with
      | inl x => exact ihl (.cons x ρ) h
      | inr y => exact ihr (.cons y ρ) h
  | mapM K xs f =>
      have hMap : ∀ {α β : Type} (ys : List α) (c0 : ℕ)
          (body : α → OracleComp (unifSpec + wireSpec (reSampI pqPrfHmacIface fp)) β),
          (∀ x, IsQueryBoundP (body x) (fun q => hmP0 fp q = true) c0) →
          IsQueryBoundP (mapML body ys) (fun q => hmP0 fp q = true) (ys.length * c0) := by
        intro α β ys c0 body hB
        induction ys with
        | nil => exact isQueryBoundP_pure _ _ _
        | cons x ys ih =>
            simp only [mapML, List.length_cons, Nat.succ_mul]
            exact (isQueryBoundP_bind (hB x) fun _ _ =>
              (isQueryBoundP_bind ih fun _ _ => isQueryBoundP_pure _ _ _).mono
                (Nat.add_zero _).le).mono (by omega)
      dsimp only [CompQL] at h
      rw [wt_isHmQ_eq] at h
      change QueriesLeave (hmP0 fp) Post
        (mapML (fun x => wireEval (reSampC fp (canonPrfHmacC tightWidths f)) (.cons x ρ))
          ((xs.eval ρ).take K)) rem
      refine queriesLeave_of_isQueryBoundP
        (hMap ((xs.eval ρ).take K) (f.queries wtHmPrf (fun _ => 0)) _ fun x =>
          (wireEval_weighted_queryBound (P := fun q => hmP0 fp q = true) wtHmPrf
            hInl (hmP0_wt fp) _ (.cons x ρ)).mono (canonHmReSamp_queries_wtPrf fp f).le)
        h.1 (fun y _ r hr h0 => h.2 y r hr h0)
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact hZero _ ρ (wt_isHmQ_eq ▸ h.1) h.2

private theorem embedVal_heq_aux (t : Ty pqSig) :
    (embedTy t).denote = t.denote ∧ ∀ x : t.denote, HEq (embedVal t x) x := by
  have h1 : ∀ {F : Type → Type} (g : ∀ {α β}, (β → α) → F β → F α)
      (_ : ∀ {β} (x : F β), g id x = x) {α β : Type} (h : α = β) (f : β → α)
      (_ : ∀ x, HEq (f x) x) (x : F β), HEq (g f x) x := by
    intro F g hg α β h f hf x
    subst h
    have hid : f = id := funext fun y => eq_of_heq (hf y)
    rw [hid, hg]
  have h2 : ∀ {F : Type → Type → Type} (g : ∀ {α₁ β₁ α₂ β₂}, (β₁ → α₁) → (β₂ → α₂) → F β₁ β₂ → F α₁ α₂)
      (_ : ∀ {β₁ β₂} (x : F β₁ β₂), g id id x = x) {α₁ β₁ α₂ β₂ : Type} (h₁ : α₁ = β₁) (h₂ : α₂ = β₂)
      (f₁ : β₁ → α₁) (f₂ : β₂ → α₂) (_ : ∀ x, HEq (f₁ x) x) (_ : ∀ x, HEq (f₂ x) x) (x : F β₁ β₂),
      HEq (g f₁ f₂ x) x := by
    intro F g hg α₁ β₁ α₂ β₂ h₁ h₂ f₁ f₂ hf₁ hf₂ x
    subst h₁
    subst h₂
    have hid₁ : f₁ = id := funext fun y => eq_of_heq (hf₁ y)
    have hid₂ : f₂ = id := funext fun y => eq_of_heq (hf₂ y)
    rw [hid₁, hid₂, hg]
  induction t with
  | base b =>
      cases b with
      | bytes _ | u32 => exact ⟨rfl, fun _ => HEq.rfl⟩
  | unit | bool | nat => exact ⟨rfl, fun _ => HEq.rfl⟩
  | opt t ih =>
      refine ⟨congrArg Option ih.1, fun x => ?_⟩
      cases x with
      | none => exact h1 (F := Option) Option.map (fun _ => Option.map_id') ih.1 (embedVal t) ih.2 none
      | some v => exact h1 (F := Option) Option.map (fun _ => Option.map_id') ih.1 (embedVal t) ih.2 (some v)
  | prod t u iht ihu =>
      exact ⟨congrArg₂ Prod iht.1 ihu.1, fun ⟨a, b⟩ =>
        h2 (F := Prod) (fun f₁ f₂ p => (f₁ p.1, f₂ p.2)) (fun _ => rfl) iht.1 ihu.1
          (embedVal t) (embedVal u) iht.2 ihu.2 (a, b)⟩
  | sum t u iht ihu =>
      have hSumId : ∀ {β₁ β₂} (s : β₁ ⊕ β₂), Sum.map id id s = s := fun s => by
        cases s with
        | inl _ => rfl
        | inr _ => rfl
      refine ⟨congrArg₂ Sum iht.1 ihu.1, fun s => ?_⟩
      cases s with
      | inl a => exact h2 (F := Sum) Sum.map hSumId iht.1 ihu.1 (embedVal t) (embedVal u) iht.2 ihu.2 (.inl a)
      | inr b => exact h2 (F := Sum) Sum.map hSumId iht.1 ihu.1 (embedVal t) (embedVal u) iht.2 ihu.2 (.inr b)
  | list t ih =>
      exact ⟨congrArg List ih.1, fun xs =>
        h1 (F := List) List.map List.map_id ih.1 (embedVal t) ih.2 xs⟩
  | tbl t ih =>
      exact ⟨congrArg (fun α => ℕ → α) ih.1, fun g =>
        h1 (F := fun α => ℕ → α) (fun f h i => f (h i)) (fun _ => rfl) ih.1 (embedVal t) ih.2 g⟩

private theorem embedVal_heq (t : Ty pqSig) (x : t.denote) : HEq (embedVal t x) x :=
  (embedVal_heq_aux t).2 x

private theorem projVal_heq (t : Ty pqSig) (x : (embedTy t).denote) : HEq (projVal t x) x :=
  (embedVal_heq t (projVal t x)).symm.trans (heq_of_eq (embedVal_projVal t x))

private theorem projVal_eq_of_heq {t : Ty pqSig} {x : (embedTy t).denote} {y : t.denote}
    (h : HEq x y) : projVal t x = y := eq_of_heq ((projVal_heq t x).trans h)

private theorem embedVal_eq_of_heq {t : Ty pqSig} {x : t.denote} {y : (embedTy t).denote}
    (h : HEq x y) : embedVal t x = y := eq_of_heq ((embedVal_heq t x).trans h)

private theorem compQL_dispatchArm {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {isQ : I.Tag → Bool} {a out : Ty pqAtomicSig} {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {u}, Var (a :: Γ) u → Var (a :: Δ) u) (c : Comp pqAtomicOps I (a :: Γ) out)
    (x : a.denote) (ρ : Env Γ) (ρ' : Env Δ) (h0 : ξ .zero = .zero)
    (hs : ∀ {u} (vr : Var Γ u), (Env.cons x ρ').get (ξ (.succ vr)) = ρ.get vr)
    {Post : out.denote → ℕ → Prop} {rem : ℕ}
    (h : CompQL isQ c (.cons x ρ) Post rem) :
    CompQL isQ (compRename ξ c) (.cons x ρ') Post rem :=
  CompQL.of_compRename ξ c (.cons x ρ) (.cons x ρ')
    (fun {_} vr => match vr with
      | .zero => h0 ▸ rfl
      | .succ w => hs w) h

private theorem CompQL.of_caseSum_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {isQ : I.Tag → Bool} {Γ : List (Ty pqAtomicSig)} {a b out : Ty pqAtomicSig}
    {v : Var Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) out}
    {r : Comp pqAtomicOps I (b :: Γ) out} {ρ : Env Γ} {x : a.denote}
    {Post : out.denote → ℕ → Prop} {rem : ℕ}
    (hv : ρ.get v = .inl x) (hl : CompQL isQ l (.cons x ρ) Post rem) :
    CompQL isQ (.caseSum (.var v) l r) ρ Post rem := by
  dsimp only [CompQL, Expr.eval]
  rw [hv]
  exact hl

private theorem CompQL.of_caseSum_inr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {isQ : I.Tag → Bool} {Γ : List (Ty pqAtomicSig)} {a b out : Ty pqAtomicSig}
    {v : Var Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) out}
    {r : Comp pqAtomicOps I (b :: Γ) out} {ρ : Env Γ} {y : b.denote}
    {Post : out.denote → ℕ → Prop} {rem : ℕ}
    (hv : ρ.get v = .inr y) (hr : CompQL isQ r (.cons y ρ) Post rem) :
    CompQL isQ (.caseSum (.var v) l r) ρ Post rem := by
  dsimp only [CompQL, Expr.eval]
  rw [hv]
  exact hr

private theorem CompQL.of_dispatchAuthQ {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {isQ : I.Tag → Bool} {σ out : Ty pqAtomicSig}
    {c₀ c₁ : Comp pqAtomicOps I [.nat, σ, (authCodec S).Q] out}
    {c₂ : Comp pqAtomicOps I [.prod .nat .nat, σ, (authCodec S).Q] out}
    {c₃ : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] out}
    {c₄ c₅ : Comp pqAtomicOps I [authSendQAtomicTy, σ, (authCodec S).Q] out}
    {c₆ c₇ : Comp pqAtomicOps I [authRecvQAtomicTy, σ, (authCodec S).Q] out}
    {c₈ : Comp pqAtomicOps I [PB 192, σ, (authCodec S).Q] out}
    {c₉ : Comp pqAtomicOps I [.prod (PB 32) (PB 32), σ, (authCodec S).Q] out}
    {c₁₀ : Comp pqAtomicOps I [.unit, σ, (authCodec S).Q] out}
    {c₁₁ : Comp pqAtomicOps I [PB 32, σ, (authCodec S).Q] out}
    (st : σ.denote) (t0 : AuthQuery S) {Post : out.denote → ℕ → Prop} {rem : ℕ}
    (h₀ : ∀ x, CompQL isQ c₀ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₁ : ∀ x, CompQL isQ c₁ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₂ : ∀ x, CompQL isQ c₂ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₃ : ∀ x, CompQL isQ c₃ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₄ : isGameKind (authGame S) 0 (.inr t0) = true → ¬isAuthRecvQuery (.inr t0) →
      ∀ x, CompQL isQ c₄ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₅ : isGameKind (authGame S) 0 (.inr t0) = true → ¬isAuthRecvQuery (.inr t0) →
      ∀ x, CompQL isQ c₅ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₆ : isAuthRecvQuery (.inr t0) →
      ∀ x, CompQL isQ c₆ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₇ : isAuthRecvQuery (.inr t0) →
      ∀ x, CompQL isQ c₇ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₈ : ∀ x, CompQL isQ c₈ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₉ : ∀ x, CompQL isQ c₉ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₁₀ : ∀ x, CompQL isQ c₁₀ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem)
    (h₁₁ : ∀ x, CompQL isQ c₁₁ (.cons x (.cons st (.cons ((authCodec S).qenc t0) .nil))) Post rem) :
    CompQL isQ (dispatchAuthQ (.var (.succ .zero)) c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁)
      (.cons st (.cons ((authCodec S).qenc t0) .nil)) Post rem := by
  dsimp only [dispatchAuthQ]
  cases t0
  all_goals repeat
    first
    | apply CompQL.of_caseSum_inr rfl
    | apply CompQL.of_caseSum_inl rfl
  · exact h₀ _
  · refine compQL_dispatchArm _ c₁ _ _ _ rfl ?_ (h₁ _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₂ _ _ _ rfl ?_ (h₂ _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₃ _ _ _ rfl ?_ (h₃ _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₄ _ _ _ rfl ?_ (h₄ rfl (by simp [isAuthRecvQuery]) _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₅ _ _ _ rfl ?_ (h₅ rfl (by simp [isAuthRecvQuery]) _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₆ _ _ _ rfl ?_ (h₆ (by simp [isAuthRecvQuery]) _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₇ _ _ _ rfl ?_ (h₇ (by simp [isAuthRecvQuery]) _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₈ _ _ _ rfl ?_ (h₈ _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₉ _ _ _ rfl ?_ (h₉ _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₁₀ _ _ _ rfl ?_ (h₁₀ _)
    exact fun _ => rfl
  · refine compQL_dispatchArm _ c₁₁ _ _ _ rfl ?_ (h₁₁ _)
    exact fun _ => rfl

private theorem compQL_shadowArmC {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ)
    {Post : (Ty.prod r (.prod σR sh)).denote → ℕ → Prop} {rem : ℕ}
    (h : CompQL isHmQ arm (.cons xv (.cons st.1 ρ)) (fun r0 r' => Post (r0.1, (r0.2, st.2)) r') rem) :
    CompQL isHmQ (shadowArmC arm) (.cons xv (.cons st ρ)) Post rem := by
  dsimp only [shadowArmC, CompQL, Expr.eval, Env.get, env_get_zero, env_get_succ]
  exact CompQL.of_compRename _ arm (.cons xv (.cons st.1 ρ)) _
    (fun {_} vr => match vr with
      | .zero => rfl
      | .succ .zero => rfl
      | .succ (.succ _) => rfl) h

private theorem compQL_shadowBindC {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ)
    {Mid : (t.denote × sh.denote) → ℕ → Prop}
    {Post : (Ty.prod r (.prod σR sh)).denote → ℕ → Prop} {rem : ℕ}
    (hPre : CompQL isHmQ pre (.cons xv (.cons st.1 (.cons st.2 ρ))) Mid rem)
    (hPost : ∀ p r', Mid p r' →
      CompQL isHmQ post (.cons p.1 (.cons xv (.cons st.1 ρ)))
        (fun q0 r'' => Post (q0.1, (q0.2, p.2)) r'') r') :
    CompQL isHmQ (shadowBindC pre post) (.cons xv (.cons st ρ)) Post rem := by
  dsimp only [shadowBindC, CompQL, Expr.eval, Env.get, env_get_zero, env_get_succ]
  refine CompQL.of_compRename _ pre (.cons xv (.cons st.1 (.cons st.2 ρ))) _
    (fun {_} vr => match vr with
      | .zero => rfl
      | .succ .zero => rfl
      | .succ (.succ .zero) => rfl
      | .succ (.succ (.succ _)) => rfl)
    (CompQL.mono hPre fun p r' hp => ?_)
  exact CompQL.of_compRename _ post (.cons p.1 (.cons xv (.cons st.1 ρ))) _
    (fun {_} vr => match vr with
      | .zero => rfl
      | .succ .zero => rfl
      | .succ (.succ .zero) => rfl
      | .succ (.succ (.succ _)) => rfl)
    (hPost p r' hp)

private theorem compQL_liftM5Comp1 {a r : Ty pqSig}
    (c : Comp pqxdhOps legHmIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {Post : (embedTy r).denote → ℕ → Prop} {rem : ℕ}
    (h : CompQL isHmQLeg c (.cons (projVal a (e.eval ρ)) .nil)
      (fun y r' => Post (embedVal r y) r') rem) :
    CompQL isHmQ (liftM5Comp1 tlPrfHmac c e) ρ Post rem := by
  dsimp only [liftM5Comp1, CompQL, Expr.eval, Env.get, env_get_zero, env_get_succ]
  refine CompQL.of_compRename
    (fun {_} vr => match vr with
      | .zero => .zero)
    (mapComp tlPrfHmac c) (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ)
    (fun {_} vr => match vr with
      | .zero => rfl) ?_
  have hEmb : embedEnv (.cons (projVal a (e.eval ρ)) .nil) = .cons (e.eval ρ) .nil := by
    simp only [embedEnv, embedVal_projVal]
  rw [← hEmb]
  exact CompQL.of_mapComp_tlPrfHmac c _ h

end CompQLCore

/-! ## §2. `MuKeysOK` & Legacy HMAC-Mu `CompQL` Invariants -/

section HmMuHelpers

private def MuKeysOK (ks : List (muKeyIdTy.denote × (ℕ × msgKeysTy.denote))) : Prop :=
  (∀ e ∈ ks, e.2.1 < ks.length) ∧ (∀ e₁ ∈ ks, ∀ e₂ ∈ ks, e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1)

private theorem muKeysOK_cons {ks} (h : MuKeysOK ks)
    (i : muKeyIdTy.denote) (mk : msgKeysTy.denote) :
    MuKeysOK ((i, (ks.length, mk)) :: ks) := by
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ heq => ?_⟩
  · rcases List.mem_cons.mp he with rfl | hm
    · exact Nat.lt_succ_self ks.length
    · exact Nat.lt_succ_of_lt (h.1 e hm)
  · rcases List.mem_cons.mp he₁ with rfl | hm₁
    · rcases List.mem_cons.mp he₂ with rfl | hm₂
      · rfl
      · exact absurd heq.symm (Nat.ne_of_lt (h.1 e₂ hm₂))
    · rcases List.mem_cons.mp he₂ with rfl | hm₂
      · exact absurd heq (Nat.ne_of_lt (h.1 e₁ hm₁))
      · exact h.2 e₁ hm₁ e₂ hm₂ heq

private theorem muKeyIdEq_eval_iff {Γ : List (Ty pqSig)}
    (e₁ e₂ : Expr pqxdhOps Γ muKeyIdTy) (env : Env Γ) :
    (muKeyIdEq e₁ e₂).eval env = true ↔ e₁.eval env = e₂.eval env := by
  dsimp only [muKeyIdEq, sidEq, eLet, eLet2, eCaseSum, nat3Eq, nat2Eq, natEq]
  eval_env
  generalize e₁.eval env = x
  generalize e₂.eval env = y
  rcases x with sx | nx
  · rcases y with sy | ny
    · rcases sx with ⟨ax, bx⟩ | ⟨ax, bx⟩ | ⟨ax, bx, cx⟩ | ⟨ax, bx, cx⟩
      all_goals rcases sy with ⟨ay, by_⟩ | ⟨ay, by_⟩ | ⟨ay, by_, cy⟩ | ⟨ay, by_, cy⟩
      all_goals
        simp only [Bool.and_eq_true, Bool.false_eq_true, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, reduceCtorEq]
      all_goals
        first
        | exact and_congr decide_eq_true_iff decide_eq_true_iff
        | exact and_congr decide_eq_true_iff (and_congr decide_eq_true_iff decide_eq_true_iff)
    · simp only [Bool.false_eq_true, reduceCtorEq]
  · rcases y with sy | ny
    · simp only [Bool.false_eq_true, reduceCtorEq]
    · simp only [Sum.inr.injEq]
      exact decide_eq_true_iff

private theorem foldr_ite_cons_length_le {α : Type} (p : α → List α → Bool) :
    ∀ (xs : List α), (xs.foldr (fun x acc => if p x acc then acc else x :: acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
      have ih := foldr_ite_cons_length_le p xs
      simp only [List.foldr_cons, List.length_cons]
      split_ifs
      · omega
      · simp only [List.length_cons]
        omega

private theorem compQL_hmKeyIdC (K : ℕ) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod muKeyIdTy muStTy)) (ρ : Env Γ) {rem : ℕ}
    (hOK : MuKeysOK (a.eval ρ).2.1) :
    CompQL (fun _ => false) (hmKeyIdC K a) ρ (fun res _ =>
      MuKeysOK res.2.1 ∧ (∀ e ∈ (a.eval ρ).2.1, e ∈ res.2.1) ∧ ((a.eval ρ).1, res.1) ∈ res.2.1 ∧
      res.2.2.1 = (a.eval ρ).2.2.1 ∧ res.2.2.2.1 = (a.eval ρ).2.2.2.1) rem := by
  dsimp only [hmKeyIdC]
  refine CompQL.of_letV fun va hva => CompQL.of_letV fun vi hvi =>
    CompQL.of_letV fun vst hvst => CompQL.of_caseOptV (fun _ => ?_) (fun e' he' => ?_)
  · refine CompQL.of_bindV_zero fun mk => CompQL.of_letV fun ve hve => CompQL.of_ret ?_
    dsimp only [muKeys, muChal, muPend, muMk, v, Ext.wk, Expr.eval, Env.get, env_get_zero,
      env_get_succ] at hva hvi hvst hve ⊢
    subst hve
    subst hvst
    subst hvi
    subst hva
    exact ⟨muKeysOK_cons hOK (a.eval ρ).1 mk,
      fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, rfl, rfl⟩
  · refine CompQL.of_ret ?_
    dsimp only [eFind, muKeys, v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ]
      at hva hvi hvst he' ⊢
    subst hvst
    subst hvi
    subst hva
    have hmem : e' ∈ (a.eval ρ).2.1 := List.mem_of_mem_take (List.mem_of_find?_eq_some he')
    have hs := List.find?_some he'
    have heq : e'.1 = (a.eval ρ).1 := (muKeyIdEq_eval_iff _ _ _).mp hs
    exact ⟨hOK, fun _ h => h, heq ▸ hmem, rfl, rfl⟩

private theorem compQL_hmForgeC (K : ℕ) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy)))))
    (ρ : Env Γ) {rem : ℕ} (hOK : MuKeysOK (a.eval ρ).2.2.2.2.1) :
    CompQL (fun _ => false) (hmForgeC K a) ρ (fun mst' _ =>
      MuKeysOK mst'.1 ∧ (∀ e ∈ (a.eval ρ).2.2.2.2.1, e ∈ mst'.1) ∧
      mst'.2.1 = (a.eval ρ).2.2.2.2.2.1 ∧ mst'.2.2.1.length ≤ (a.eval ρ).2.2.2.2.2.2.1.length + 1) rem := by
  dsimp only [hmForgeC, hmForgeIdC]
  refine CompQL.of_letV fun va0 hva0 => CompQL.of_letV fun va hva =>
    CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ =>
    CompQL.of_letV fun _ _ => CompQL.of_letV fun vst0 hvst0 =>
    CompQL.of_ite (fun _ => CompQL.of_ret ?_) (fun _ => ?_)
  · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hva0 hva hvst0 ⊢
    rw [hvst0, hva, hva0]
    exact ⟨hOK, fun _ h => h, rfl, Nat.le_succ _⟩
  · refine CompQL.of_bindV (compQL_hmKeyIdC K _ _ ?_) fun kr r ⟨hK1, hK2, _, hK4, hK5⟩ => ?_
    · eval_env
      rw [hvst0, hva, hva0]
      exact hOK
    dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hva0 hva hvst0 hK2 hK4 hK5
    rw [hvst0, hva, hva0] at hK2 hK4 hK5
    refine CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ =>
      CompQL.of_letV fun vst hvst => CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ =>
      CompQL.of_ite
        (fun _ => CompQL.of_ite
          (fun _ => CompQL.of_ret ?_)
          (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_ret ?_))
        (fun _ => CompQL.of_ret ?_)
    · dsimp only [muMk, muKeys, muChal, muPend, v, Ext.wk, Expr.eval, Env.get, env_get_zero,
        env_get_succ] at hvst ⊢
      rw [hvst]
      exact ⟨hK1, hK2, hK4, by rw [List.length_cons, hK5]⟩
    · dsimp only [muMk, muKeys, muChal, muPend, v, Ext.wk, Expr.eval, Env.get, env_get_zero,
        env_get_succ] at hvst ⊢
      rw [hvst]
      exact ⟨hK1, hK2, hK4, (congrArg List.length hK5).le.trans (Nat.le_succ _)⟩
    · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hvst ⊢
      rw [hvst]
      exact ⟨hK1, hK2, hK4, (congrArg List.length hK5).le.trans (Nat.le_succ _)⟩

private theorem compQL_hmEncPreC (K : ℕ) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy)))))
    (ρ : Env Γ) {rem : ℕ} (hOK : MuKeysOK (a.eval ρ).2.2.2.2.1)
    (hChalLt : (a.eval ρ).2.2.2.2.2.1.length < K) :
    CompQL (fun _ => false) (hmEncPreC K a) ρ (fun e _ => Sum.elim
      (fun p =>
        MuKeysOK p.2.1 ∧ (∀ ek ∈ (a.eval ρ).2.2.2.2.1, ek ∈ p.2.1) ∧
        (∀ ec ∈ (a.eval ρ).2.2.2.2.2.1, ec ∈ p.2.2.1) ∧
        p.2.2.1.length ≤ (a.eval ρ).2.2.2.2.2.1.length + 1 ∧
        p.2.2.2.1 = (a.eval ρ).2.2.2.2.2.2.1)
      (fun p =>
        MuKeysOK p.1.2.2.2.2.1 ∧ (∀ ek ∈ (a.eval ρ).2.2.2.2.1, ek ∈ p.1.2.2.2.2.1) ∧
        (∃ mk, (p.1.1, (p.1.2.1, mk)) ∈ p.1.2.2.2.2.1) ∧
        (∀ ec ∈ (a.eval ρ).2.2.2.2.2.1, ec.1 ≠ p.1.1) ∧
        p.1.2.2.2.2.2.1 = (a.eval ρ).2.2.2.2.2.1 ∧
        p.1.2.2.2.2.2.2.1 = (a.eval ρ).2.2.2.2.2.2.1 ∧
        (p.2 = none → p.1.2.1 = (a.eval ρ).1)) e) rem := by
  dsimp only [hmEncPreC, hmEncPreIdC]
  refine CompQL.of_letV fun va0 hva0 => CompQL.of_letV fun va hva =>
    CompQL.of_letV fun vjt hvjt => CompQL.of_letV fun vi hvi =>
    CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => CompQL.of_letV fun vst0 hvst0 =>
    CompQL.of_caseOptV (fun hfind => ?_) (fun _ _ => CompQL.of_ret ?_)
  · dsimp only [eFind, muChal, v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ]
      at hva0 hva hvjt hvi hvst0 hfind
    have hNoChal : ∀ ec ∈ (a.eval ρ).2.2.2.2.2.1, ec.1 ≠ .inr (a.eval ρ).2.1 := by
      intro ec hec heq
      rw [hvst0, hva, hva0, List.take_of_length_le hChalLt.le] at hfind
      exact List.find?_eq_none.mp hfind ec hec ((muKeyIdEq_eval_iff _ _ _).mpr (by
        eval_env
        rw [hvi, hva, hva0]
        exact heq))
    refine CompQL.of_bindV (compQL_hmKeyIdC K _ _ ?_) fun kr r ⟨hK1, hK2, hK3, hK4, hK5⟩ => ?_
    · eval_env
      rw [hvst0, hva, hva0]
      exact hOK
    dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hK2 hK3 hK4 hK5
    rw [hvst0, hva, hva0] at hK2 hK4 hK5
    rw [hvi, hva, hva0] at hK3
    refine CompQL.of_letV fun vr hvr => CompQL.of_letV fun _ _ =>
      CompQL.of_letV fun vst hvst => CompQL.of_bindV_zero fun _ =>
      CompQL.of_letV fun vc hvc =>
      CompQL.of_ite
        (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_ret ?_)
        (fun _ => CompQL.of_ite (fun hreq => CompQL.of_ret ?_) (fun _ => CompQL.of_ret ?_))
    · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hvr hvst hvc ⊢
      rw [hvc, hvi, hvr, hvst, hva, hva0]
      exact ⟨hK1, hK2, ⟨kr.1.2, hK3⟩, hNoChal, hK4, hK5, fun h => nomatch h⟩
    · dsimp only [natEq, v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ]
        at hvr hvst hvc hreq ⊢
      rw [hvc, hvi, hvr, hvst, hva, hva0]
      rw [hvr, hvjt, hva, hva0] at hreq
      exact ⟨hK1, hK2, ⟨kr.1.2, hK3⟩, hNoChal, hK4, hK5, fun _ => of_decide_eq_true hreq⟩
    · dsimp only [muMk, muKeys, muChal, muPend, v, Ext.wk, Expr.eval, Env.get, env_get_zero,
        env_get_succ] at hvst ⊢
      rw [hvst]
      exact ⟨hK1, hK2, fun _ h => List.mem_cons_of_mem _ (hK4 ▸ h),
        by rw [List.length_cons, hK4], hK5⟩
  · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hva0 hva hvst0 ⊢
    rw [hvst0, hva, hva0]
    exact ⟨hOK, fun _ h => h, fun _ h => h, Nat.le_succ _, rfl⟩

private theorem compQL_encPostC (K : ℕ) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod encContTy (B 32))) (ρ : Env Γ) (rem : ℕ) :
    CompQL (fun _ => false) (encPostC K a) ρ (fun res _ =>
      res.2.1 = (a.eval ρ).1.2.2.2.2.1 ∧
      (∃ e0, res.2.2.1 = e0 :: (a.eval ρ).1.2.2.2.2.2.1 ∧ e0.1 = (a.eval ρ).1.1) ∧
      res.2.2.2.1.length ≤ (a.eval ρ).1.2.2.2.2.2.2.1.length) rem := by
  dsimp only [encPostC]
  refine CompQL.of_letV fun va hva => CompQL.of_letV fun vc hvc =>
    CompQL.of_letV fun _ _ => CompQL.of_letV fun vi hvi => CompQL.of_letV fun _ _ =>
    CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => CompQL.of_letV fun vst hvst =>
    CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => CompQL.of_letV fun vfa hvfa =>
    CompQL.of_letV fun _ _ => CompQL.of_ret ?_
  dsimp only [muMk, muKeys, muChal, muPend, v, Ext.wk, Expr.eval, Env.get, env_get_zero,
    env_get_succ] at hva hvc hvi hvst hvfa ⊢
  rw [hvfa, hvst, hvi, hvc, hva]
  exact ⟨rfl, ⟨_, rfl, rfl⟩, (foldr_ite_cons_length_le _ _).trans (List.length_take_le' K _)⟩

end HmMuHelpers

/-! ## §3. Unified 3-Arm Audit-M5 Invariant & Closed Query-Cap Proofs -/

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
  | .inr (.inl sSt) => chalRem ≤ 1 ∧ (sSt.2.1 ≤ sSt.1 → chalRem = 1)
  | .inr (.inr _) => chalRem ≤ 1

private theorem m5ArmInv_mono_on {on₁ on₂ chalRem : ℕ} {arm : intArmAtomicTy.denote}
    (hle : on₁ ≤ on₂) (h : M5ArmInv on₁ chalRem arm) : M5ArmInv on₂ chalRem arm := by
  rcases arm with aSt | sSt | bSt
  · exact ⟨h.1, h.2.1, h.2.2.1.trans hle, h.2.2.2⟩
  · exact h
  · exact h

private theorem m5ArmInv_bumpSendCount {onUsed chalRem : ℕ} {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ intArmStateTy) (ρ : Env Γ)
    (h : M5ArmInv onUsed chalRem (e.eval ρ)) :
    M5ArmInv (onUsed + 1) chalRem ((bumpSendCountIfSE e).eval ρ) ∧
    m5ArmPendLen ((bumpSendCountIfSE e).eval ρ) = m5ArmPendLen (e.eval ρ) := by
  dsimp only [bumpSendCountIfSE, eCaseSum, Expr.eval]
  generalize e.eval ρ = x at h ⊢
  rcases x with aSt | sSt | bSt
  · exact ⟨m5ArmInv_mono_on (Nat.le_succ _) h, rfl⟩
  · dsimp only [M5ArmInv, m5ArmPendLen, armSMk, armSSIdx, armSSendCount, armSNonB2, armSForged,
      v, Ext.wk, Expr.eval, Env.get] at h ⊢
    exact ⟨⟨h.1, fun hle => h.2 (Nat.le_of_succ_le hle)⟩, rfl⟩
  · exact ⟨h, rfl⟩

private theorem m5ArmInv_addNonB2 {onUsed chalRem : ℕ} {Γ : List (Ty pqAtomicSig)}
    (eArm : Expr pqAtomicOps Γ intArmAtomicTy) (eRk : Expr pqAtomicOps Γ (PB 32))
    (ρ : Env Γ) (h : M5ArmInv onUsed chalRem (eArm.eval ρ)) :
    M5ArmInv onUsed chalRem ((addNonB2IfSBAtomicE eArm eRk).eval ρ) ∧
    m5ArmPendLen ((addNonB2IfSBAtomicE eArm eRk).eval ρ) = m5ArmPendLen (eArm.eval ρ) := by
  have hev : (addNonB2IfSBAtomicE eArm eRk).eval ρ =
      (mapExpr (addNonB2IfSBE (Γ := [intArmStateTy, B 32]) (.var .zero) (.var (.succ .zero)))).eval
        (.cons (eArm.eval ρ) (.cons (eRk.eval ρ) .nil)) := by
    dsimp only [addNonB2IfSBAtomicE, liftExpr2, Expr.eval, embedCtx]
    rw [exprRename_eval _ _ ρ (.cons (eRk.eval ρ) ρ) (fun _ => rfl)]
    exact exprRename_eval _ _ _ _ (fun {_} vr => match vr with
      | .zero => rfl
      | .succ .zero => rfl)
  rw [hev]
  generalize eArm.eval ρ = arm at h ⊢
  generalize eRk.eval ρ = rk
  have hEmb : Env.cons arm (.cons rk .nil) =
      embedEnv (.cons (projVal intArmStateTy arm) (.cons (projVal (B 32) rk) .nil)) := by
    simp only [embedEnv, embedVal_projVal]
  rw [hEmb, mapExpr_eval, eq_of_heq (embedVal_heq intArmStateTy _), eq_of_heq (projVal_heq intArmStateTy arm)]
  dsimp only [addNonB2IfSBE, eCaseSum, Expr.eval, Env.get, env_get_zero, env_get_succ]
  rcases arm with _ | _ | _
  · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩

attribute [local irreducible] hmKeyIdC hmForgeC hmEncPreC encPostC

private theorem compQL_m5IntASendTailHC (K_on onUsed recvRem chalRem rem : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (aSt : Var Γ₃ armAStTy)
    (sh : Var Γ₄ idealShadowTy) (ρ : Env Δ) (hOnK : onUsed < K_on)
    (hInv : M5ArmInv onUsed chalRem (.inl (ρ.get (Ext.wk aSt))))
    (hRem : m5ArmPendLen (.inl (ρ.get (Ext.wk aSt))) + recvRem + chalRem ≤ rem) :
    CompQL isHmQLeg (m5IntASendTailHC K_on p mst aSt sh (Δ := Δ)) ρ
      (fun rsh r => ∃ chalRem',
        M5ArmInv (onUsed + 1) chalRem' (.inl rsh.1.2) ∧
        m5ArmPendLen (.inl rsh.1.2) + recvRem + chalRem' ≤ r) rem := by
  let a0 := ρ.get (Ext.wk aSt)
  have hInv0 : M5ArmInv onUsed chalRem (.inl a0) := hInv
  have hRem0 : a0.2.2.2.2.2.2.1.length + recvRem + chalRem ≤ rem := hRem
  have hChalLt : a0.2.2.2.2.2.1.length < K_on := lt_of_le_of_lt hInv0.2.2.1 hOnK
  dsimp only [m5IntASendTailHC]
  refine CompQL.of_ite (fun _ => ?_) (fun _ => CompQL.of_bindV_prim fun _ => CompQL.of_ret ?_)
  · refine CompQL.of_bindV_sample fun _ => CompQL.of_bindV_sample fun _ =>
      CompQL.of_bindV_prim fun _ => CompQL.of_caseOptV (fun _ => CompQL.of_ret ?_) (fun _ _ => ?_)
    · eval_env
      exact ⟨chalRem, m5ArmInv_mono_on (Nat.le_succ _) hInv0, hRem0⟩
    · refine CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => ?_
      refine CompQL.of_bindV ((compQL_hmEncPreC K_on _ _ ?_ ?_).of_liftPrim _ _)
        fun ep r1 ⟨hr1, hEnc⟩ => ?_
      · dsimp only [armAMuSt]
        eval_env
        exact hInv0.2.1
      · dsimp only [armAMuSt]
        eval_env
        exact hChalLt
      subst r1
      dsimp only [armAJt, armAMuSt, v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hEnc
      refine CompQL.of_bindV
        (Mid := fun (ctSt : (Option Bytes) × muStTy.denote) r5 => ∃ cr,
          M5ArmInv (onUsed + 1) cr (.inl (a0.1, (a0.2.1, (a0.2.2.1, (a0.2.2.2.1, ctSt.2))))) ∧
          ctSt.2.2.2.1.length + recvRem + cr ≤ r5)
        ?_ fun ctSt r5 ⟨cr, hI5, hR5⟩ => CompQL.of_caseOptV
          (fun _ => CompQL.of_ret ?_) (fun _ _ => CompQL.of_bindV_prim fun _ => CompQL.of_ret ?_)
      · refine CompQL.of_caseSumV (fun res hres => CompQL.of_ret ?_) (fun ctTag hct => ?_)
        · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hres ⊢
          rw [hres] at hEnc
          refine ⟨chalRem, ⟨hInv0.1, hEnc.1,
            le_trans hEnc.2.2.2.1 (Nat.succ_le_succ hInv0.2.2.1), fun hc0 => ?_⟩,
            hEnc.2.2.2.2.symm ▸ hRem0⟩
          obtain ⟨ek, hek, hrk, ec, hec, heq⟩ := hInv0.2.2.2 hc0
          exact ⟨ek, hEnc.2.1 ek hek, hrk, ec, hEnc.2.2.1 ec hec, heq⟩
        · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hct
          rw [hct] at hEnc
          rcases ctTag with ⟨⟨i', r', ad', ct', st1⟩, tag?⟩
          refine CompQL.of_bindV
            (Mid := fun _ rBud => ∃ cr, cr ≤ 1 ∧ st1.2.2.1.length + recvRem + cr ≤ rBud ∧
              (cr = 0 → ∃ ek ∈ st1.1, ek.2.1 = a0.1 ∧
                (ek.1 = i' ∨ ∃ ec ∈ st1.2.1, ec.1 = ek.1)))
            ?_ fun tVal rBud ⟨cr, hcr1, hcrB, hcr0⟩ => ?_
          · refine CompQL.of_caseOptV (fun hnone => ?_) (fun _ _ => CompQL.of_ret ?_)
            · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hnone
              have hrjt : r' = a0.1 := hEnc.2.2.2.2.2.2 hnone
              obtain ⟨mk, hMemI⟩ := hEnc.2.2.1
              have hChal1 : chalRem = 1 := by
                by_cases hc0 : chalRem = 0
                · exfalso
                  obtain ⟨ek, hek0, hrk, ec, hec0, heq⟩ := hInv0.2.2.2 hc0
                  exact hEnc.2.2.2.1 ec hec0
                    (heq.trans (hEnc.1.2 ek (hEnc.2.1 ek hek0) (i', (r', mk)) hMemI (hrk.trans hrjt.symm)))
                · have := hInv0.1
                  omega
              dsimp only [queryHmacEval, CompQL, isHmQLeg, ↓reduceIte]
              refine ⟨by omega, fun _ => ⟨0, Nat.zero_le 1, ?_,
                fun _ => ⟨(i', (r', mk)), hMemI, hrjt, Or.inl rfl⟩⟩⟩
              rw [hEnc.2.2.2.2.2.1]
              have h1 : (ρ.get (Ext.wk aSt)).2.2.2.2.2.2.1.length + recvRem + 1 ≤ rem := hChal1 ▸ hRem0
              omega
            · refine ⟨chalRem, hInv0.1, hEnc.2.2.2.2.2.1.symm ▸ hRem0, fun hc0 => ?_⟩
              obtain ⟨ek, hek0, hrk, ec, hec0, heq⟩ := hInv0.2.2.2 hc0
              exact ⟨ek, hEnc.2.1 ek hek0, hrk, Or.inr ⟨ec, hEnc.2.2.2.2.1 ▸ hec0, heq⟩⟩
          · refine CompQL.mono ((compQL_encPostC K_on _ _ rBud).of_liftPrim _ _)
              fun ctSt r' ⟨hr', hKeq, ⟨e0, hCeq, he0i⟩, hPlen⟩ => ?_
            subst hr'
            dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ]
              at hKeq hCeq he0i hPlen
            have hLenC : ctSt.2.2.1.length ≤ onUsed + 1 := by
              rw [hCeq, List.length_cons, hEnc.2.2.2.2.1]
              exact Nat.succ_le_succ hInv0.2.2.1
            refine ⟨cr, ⟨hcr1, hKeq ▸ hEnc.1, hLenC, fun hc0 => ?_⟩, by omega⟩
            obtain ⟨ek, hek, hrk, hOr⟩ := hcr0 hc0
            refine ⟨ek, hKeq.symm ▸ hek, hrk, ?_⟩
            rcases hOr with rfl | ⟨ec, hec, heq⟩
            · exact ⟨e0, hCeq.symm ▸ List.mem_cons_self, he0i⟩
            · exact ⟨ec, hCeq.symm ▸ List.mem_cons_of_mem _ hec, heq⟩
      all_goals
        dsimp only [armAMk, armAJt, armASendKeys, armASaltKeys, armANextKey, m5ArmPendLen]
        eval_env
        exact ⟨cr, hI5, hR5⟩
  · eval_env
    exact ⟨chalRem, m5ArmInv_mono_on (Nat.le_succ _) hInv0, hRem0⟩

private theorem compQL_m5IntSSendTailHC (onUsed recvRem chalRem rem : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sSt : Var Γ₃ armSStTy)
    (sh : Var Γ₄ idealShadowTy) (ρ : Env Δ)
    (hInv : M5ArmInv onUsed chalRem (.inr (.inl (ρ.get (Ext.wk sSt)))))
    (hRem : recvRem + chalRem ≤ rem) :
    CompQL isHmQLeg (m5IntSSendTailHC p mst sSt sh (Δ := Δ)) ρ
      (fun rsh r => ∃ chalRem',
        M5ArmInv (onUsed + 1) chalRem' (.inr (.inl rsh.1.2)) ∧ recvRem + chalRem' ≤ r) rem := by
  let s0 := ρ.get (Ext.wk sSt)
  have hInv0 : chalRem ≤ 1 ∧ (s0.2.1 ≤ s0.1 → chalRem = 1) := hInv
  have hInvSucc : chalRem ≤ 1 ∧ (s0.2.1 + 1 ≤ s0.1 → chalRem = 1) :=
    ⟨hInv0.1, fun hle => hInv0.2 (Nat.le_of_succ_le hle)⟩
  dsimp only [m5IntSSendTailHC]
  refine CompQL.of_letV fun _ _ => CompQL.of_letV fun sc' hsc' => ?_
  dsimp only [armSSendCount, v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hsc'
  refine CompQL.of_bindV (Mid := fun _ r => r = rem)
    (CompQL.of_ite
      (fun _ => CompQL.of_bindV_sample fun _ => CompQL.of_bindV_sample fun _ => CompQL.of_ret rfl)
      (fun _ => CompQL.of_bindV_prim fun _ => CompQL.of_bindV_prim fun _ => CompQL.of_ret rfl))
    fun _ r hr => ?_
  subst r
  refine CompQL.of_bindV_prim fun _ => CompQL.of_caseOptV (fun _ => CompQL.of_ret ?_) (fun _ _ => ?_)
  · dsimp only [armSMk, armSSIdx]
    eval_env
    rw [hsc']
    exact ⟨chalRem, hInvSucc, hRem⟩
  · refine CompQL.of_letV fun _ _ => CompQL.of_ite (fun _ => ?_) (fun _ => ?_)
    · refine CompQL.of_bindV_sample fun _ => CompQL.of_bindV_prim fun _ =>
        CompQL.of_bindV
          (Mid := fun _ r5 => ∃ cr, cr ≤ 1 ∧ (s0.2.1 + 1 ≤ s0.1 → cr = 1) ∧ recvRem + cr ≤ r5)
          ?_ fun _ r5 ⟨cr, hcr1, hcrImp, hcrR⟩ => CompQL.of_bindV_prim fun _ => CompQL.of_ret ?_
      · refine CompQL.of_ite
          (fun _ => CompQL.of_bindV_sample fun _ => CompQL.of_ret ⟨chalRem, hInvSucc.1, hInvSucc.2, hRem⟩)
          (fun _ => CompQL.of_ite (fun heqCond => ?_)
            (fun _ => CompQL.of_ret ⟨chalRem, hInvSucc.1, hInvSucc.2, hRem⟩))
        dsimp only [natEq, armSSendCount, armSSIdx, v, Ext.wk, Expr.eval, Env.get, env_get_zero,
          env_get_succ] at heqCond
        have heq' : s0.2.1 = s0.1 := of_decide_eq_true heqCond
        have hc1 : chalRem = 1 := hInv0.2 heq'.le
        refine CompQL.of_bindV (Mid := fun _ r' => r' = rem - 1) ?_ fun _ r' hr' => ?_
        · dsimp only [queryHmacEval, CompQL, isHmQLeg, ↓reduceIte]
          exact ⟨by omega, fun _ => rfl⟩
        · subst hr'
          exact CompQL.of_ret ⟨0, Nat.zero_le 1,
            fun hle => absurd (heq' ▸ hle) (Nat.not_succ_le_self _), by omega⟩
      · dsimp only [armSMk, armSSIdx]
        eval_env
        rw [hsc']
        exact ⟨cr, ⟨hcr1, hcrImp⟩, hcrR⟩
    · refine CompQL.of_bindV_prim fun _ => CompQL.of_bindV_prim fun _ =>
        CompQL.of_bindV_prim fun _ => CompQL.of_ret ?_
      dsimp only [armSMk, armSSIdx]
      eval_env
      rw [hsc']
      exact ⟨chalRem, hInvSucc, hRem⟩

attribute [local irreducible] m5IntASendTailHC m5IntSSendTailHC

private theorem compQL_m5IntSendHC {S : Setup} {b : QueryBudget}
    (opk : Bool) (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (xv : authSendQAtomicTy.denote)
    (hInv : M5ArmInv onUsed chalRem st.1.2) (hRem : m5PendLen st + recvRem + chalRem ≤ rem)
    (hOnK : onUsed < (AuthKindFuels.ofBudget S b).K_on) :
    let F := AuthKindFuels.ofBudget S b
    CompQL isHmQLeg (m5IntSendHC S F opk) (.cons (((st.1.1.1, st.1.2), xv), st.2) .nil)
      (fun v1 r => ∃ chalRem',
        M5ArmInv (onUsed + 1) chalRem' v1.1.2 ∧ m5ArmPendLen v1.1.2 + recvRem + chalRem' ≤ r) rem := by
  intro F
  dsimp only [m5IntSendHC]
  refine CompQL.of_letV fun _ _ => CompQL.of_letV fun arm harm =>
    CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => ?_
  dsimp only [Expr.eval, Env.get, env_get_zero, env_get_succ] at harm
  dsimp only [m5PendLen] at hRem
  have hBump : ∀ {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ intArmStateTy) (ρ : Env Γ),
      e.eval ρ = st.1.2 →
      ∃ cr, M5ArmInv (onUsed + 1) cr ((bumpSendCountIfSE e).eval ρ) ∧
        m5ArmPendLen ((bumpSendCountIfSE e).eval ρ) + recvRem + cr ≤ rem := fun e ρ he => by
    have hb := m5ArmInv_bumpSendCount e ρ (he.symm ▸ hInv)
    refine ⟨chalRem, hb.1, ?_⟩
    rw [hb.2, he]
    exact hRem
  refine CompQL.of_ite
    (fun _ => CompQL.of_ret (hBump _ _ (by
      eval_env
      exact harm)))
    (fun _ => CompQL.of_bindV_prim fun _ =>
      CompQL.of_caseOptV
        (fun _ => CompQL.of_ret (hBump _ _ (by
          eval_env
          exact harm)))
        (fun _ _ => CompQL.of_caseSumV (fun aSt ha => ?_)
          (fun sb hsb => CompQL.of_caseSumV (fun sSt hs => ?_) (fun bSt hb => ?_))))
  · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at ha
    rw [harm] at ha
    rw [ha] at hInv hRem
    exact CompQL.of_bindV
      (compQL_m5IntASendTailHC F.K_on onUsed recvRem chalRem rem _ _ _ _ _ hOnK hInv hRem)
      fun _ _ h => CompQL.of_ret h
  · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hsb hs
    rw [hs, harm] at hsb
    rw [hsb] at hInv hRem
    exact CompQL.of_bindV (compQL_m5IntSSendTailHC onUsed recvRem chalRem rem _ _ _ _ _ hInv
      (by simpa [m5ArmPendLen] using hRem))
      fun _ _ ⟨cr, hI, hR⟩ => CompQL.of_ret (by
        dsimp only [m5ArmPendLen]
        eval_env
        exact ⟨cr, hI, by simpa using hR⟩)
  · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hsb hb
    rw [hb, harm] at hsb
    rw [hsb] at hInv hRem
    exact CompQL.of_bindV_prim fun _ => CompQL.of_ret ⟨chalRem, hInv, hRem⟩

private theorem compQL_m5IntARecvSchedC (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (aSt : Var Γ₃ armAStTy)
    (ρ : Env Δ) {rem : ℕ} (hOK : MuKeysOK (ρ.get (Ext.wk aSt)).2.2.2.2.1) :
    let a0 := ρ.get (Ext.wk aSt)
    CompQL (fun _ => false) (m5IntARecvSchedC K_on K_ro mst p aSt (Δ := Δ)) ρ (fun res _ =>
      res.2.1 = a0.1 ∧ MuKeysOK res.2.2.2.2.2.1 ∧ (∀ ek ∈ a0.2.2.2.2.1, ek ∈ res.2.2.2.2.2.1) ∧
      res.2.2.2.2.2.2.1 = a0.2.2.2.2.2.1 ∧ res.2.2.2.2.2.2.2.1.length ≤ a0.2.2.2.2.2.2.1.length + 1) rem := by
  intro a0
  have hSame : a0.1 = a0.1 ∧ MuKeysOK a0.2.2.2.2.1 ∧ (∀ ek ∈ a0.2.2.2.2.1, ek ∈ a0.2.2.2.2.1) ∧
      a0.2.2.2.2.2.1 = a0.2.2.2.2.2.1 ∧ a0.2.2.2.2.2.2.1.length ≤ a0.2.2.2.2.2.2.1.length + 1 :=
    ⟨rfl, hOK, fun _ hm => hm, rfl, Nat.le_succ _⟩
  dsimp only [m5IntARecvSchedC]
  refine CompQL.of_letV fun _ _ => CompQL.of_caseOptV
    (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_bindV_zero fun _ =>
      CompQL.of_ite (fun _ => CompQL.of_ret hSame)
        (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_ret hSame))
    (fun _ _ => CompQL.of_ite
      (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_caseOptV
        (fun _ => CompQL.of_ret hSame)
        (fun _ _ => CompQL.of_ite (fun _ => CompQL.of_ret hSame)
          (fun _ => CompQL.of_letV fun _ _ => CompQL.of_caseOptV
            (fun _ => CompQL.of_ret hSame) (fun _ _ => ?_))))
      (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_ret hSame))
  refine CompQL.of_bindV (compQL_hmForgeC K_on _ _ ?_) fun mu' r ⟨hF1, hF2, hF3, hF4⟩ => ?_
  · dsimp only [armAMuSt]
    eval_env
    exact hOK
  dsimp only [armAMuSt, v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hF1 hF2 hF3 hF4
  refine CompQL.of_ret ?_
  dsimp only [armAMk, armAJt]
  eval_env
  exact ⟨rfl, hF1, hF2, hF3, hF4⟩

private theorem compQL_m5IntSRecvSchedC (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (mst : Var Γ₁ authM5StateTy) (p : Var Γ₂ preparedM5RecvTy) (sSt : Var Γ₃ armSStTy)
    (ρ : Env Δ) (rem : ℕ) :
    let s0 := ρ.get (Ext.wk sSt)
    CompQL (fun _ => false) (m5IntSRecvSchedC K_on K_ro mst p sSt (Δ := Δ)) ρ (fun res _ =>
      res.2.1 = s0.1 ∧ res.2.2.1 = s0.2.1) rem := by
  dsimp only [m5IntSRecvSchedC]
  refine CompQL.of_letV fun _ _ => CompQL.of_caseOptV
    (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_bindV_zero fun _ =>
      CompQL.of_ite
        (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_ret ⟨rfl, rfl⟩)
        (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_ret ⟨rfl, rfl⟩))
    (fun _ _ => CompQL.of_ite
      (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_caseOptV
        (fun _ => CompQL.of_ret ⟨rfl, rfl⟩)
        (fun _ _ => CompQL.of_ite (fun _ => CompQL.of_ret ⟨rfl, rfl⟩)
          (fun _ => CompQL.of_ret ⟨rfl, rfl⟩)))
      (fun _ => CompQL.of_bindV_zero fun _ => CompQL.of_bindV_zero fun _ =>
        CompQL.of_ret ⟨rfl, rfl⟩))

attribute [local irreducible] m5IntARecvSchedC m5IntSRecvSchedC

private theorem compQL_m5IntRecvHC {S : Setup} {b : QueryBudget}
    (opk : Bool) (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (xv : authRecvQAtomicTy.denote)
    (hInv : M5ArmInv onUsed chalRem st.1.2) (hRem : m5PendLen st + recvRem + chalRem ≤ rem)
    (hRecvPos : 0 < recvRem) :
    let F := AuthKindFuels.ofBudget S b
    CompQL isHmQLeg (m5IntRecvHC S F opk) (.cons (((st.1.1.1, st.1.2), xv), st.2) .nil)
      (fun rs r => M5ArmInv onUsed chalRem rs.2 ∧ m5ArmPendLen rs.2 + (recvRem - 1) + chalRem ≤ r) rem := by
  intro F
  dsimp only [m5IntRecvHC]
  refine CompQL.of_letV fun _ _ => CompQL.of_letV fun arm harm =>
    CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => CompQL.of_bindV_prim fun _ =>
    CompQL.of_caseOptV (fun _ => CompQL.of_ret ?_) (fun _ _ => ?_)
  · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at harm ⊢
    dsimp only [m5PendLen] at hRem
    rw [harm]
    exact ⟨hInv, by omega⟩
  · dsimp only [Expr.eval, Env.get, env_get_zero, env_get_succ] at harm
    dsimp only [m5PendLen] at hRem
    refine CompQL.of_bindV
      (Mid := fun (schedArm : (m5RecvSchedResTy.prod intArmStateTy).denote) r =>
        M5ArmInv onUsed chalRem schedArm.2 ∧ m5ArmPendLen schedArm.2 + (recvRem - 1) + chalRem ≤ r)
      ?_ fun _ _ hS => CompQL.of_letV fun _ _ => CompQL.of_bindV_prim fun _ => CompQL.of_ret hS
    refine CompQL.of_caseSumV (fun aSt ha => ?_)
      (fun sb hsb => CompQL.of_caseSumV (fun sSt hs => ?_) (fun bSt hb => ?_))
    · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at ha
      rw [harm] at ha
      rw [ha] at hInv hRem
      refine CompQL.of_bindV (CompQL.of_liftPrim _ _ (compQL_m5IntARecvSchedC F.K_on F.K_ro _ _ _ _ ?_))
        fun _ r ⟨hr, hA1, hA2, hA3, hA4, hA5⟩ => ?_
      · eval_env
        exact hInv.2.1
      subst r
      refine CompQL.of_ret ?_
      dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ, m5ArmPendLen]
        at hRem hA5 ⊢
      refine ⟨⟨hInv.1, hA2, hA4.symm ▸ hInv.2.2.1, fun hc0 => ?_⟩, by omega⟩
      obtain ⟨ek, hek, hrk, ec, hec, heq⟩ := hInv.2.2.2 hc0
      exact ⟨ek, hA3 ek hek, hrk.trans hA1.symm, ec, hA4.symm ▸ hec, heq⟩
    · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hsb hs
      rw [hs, harm] at hsb
      rw [hsb] at hInv hRem
      refine CompQL.of_bindV ((compQL_m5IntSRecvSchedC F.K_on F.K_ro _ _ _ _ rem).of_liftPrim _ _)
        fun _ r ⟨hr, hS1, hS2⟩ => ?_
      subst r
      refine CompQL.of_ret ?_
      dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ, m5ArmPendLen] at hRem ⊢
      exact ⟨⟨hInv.1, fun hle => hInv.2 (hS1 ▸ hS2 ▸ hle)⟩, by omega⟩
    · dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at hsb hb
      rw [hb, harm] at hsb
      rw [hsb] at hInv hRem
      dsimp only [m5ArmPendLen] at hRem
      refine CompQL.of_bindV
        (Mid := fun (_ : (m5RecvSchedResTy.prod armBStTy).denote) r => r = rem ∨ r = rem - 1) ?_
        fun _ r hrB => CompQL.of_ret ?_
      · dsimp only [m5IntBRecvSchedC]
        refine CompQL.of_bindV_prim fun _ => CompQL.of_caseOptV
          (fun _ => CompQL.of_ret (Or.inl rfl)) (fun _ _ => ?_)
        dsimp only [m5IntBTagChalC]
        refine CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ => CompQL.of_letV fun _ _ =>
          CompQL.of_ite (fun _ => ?_) (fun _ => CompQL.of_ret (Or.inl rfl))
        refine CompQL.of_bindV (Mid := fun _ r' => r' = rem - 1) ?_ fun _ r' hr' =>
          CompQL.of_ret (Or.inr hr')
        dsimp only [queryHmacEval, CompQL, isHmQLeg, ↓reduceIte]
        exact ⟨by omega, fun _ => rfl⟩
      · dsimp only [M5ArmInv, m5ArmPendLen, v, Ext.wk, Expr.eval, Env.get, env_get_zero,
          env_get_succ] at hInv ⊢
        exact ⟨hInv, by omega⟩

attribute [local irreducible] m5IntSendHC m5IntRecvHC syncM5ShadowRespC
  roM5ShadowArmC roRootM5ShadowArmC m5IntSendArmHC m5IntRecvArmHC shadowArmC addNonB2IfSBAtomicE

private theorem m5IntHandle_compQL {S : Setup} (b : QueryBudget)
    (onUsed recvRem chalRem rem : ℕ) (st : HmStM5.denote) (t0 : AuthQuery S)
    (hInv : M5ArmInv onUsed chalRem st.1.2)
    (hOnLt : isGameKind (authGame S) 0 (.inr t0) = true → onUsed < min b.q_on b.q_total)
    (hRecvPos : isAuthRecvQuery (.inr t0) → 0 < recvRem)
    (hRem : m5PendLen st + recvRem + chalRem ≤ rem) :
    CompQL isHmQ (prfHmacM5HandleHC S (AuthKindFuels.ofBudget S b))
      (.cons st (.cons ((authCodec S).qenc t0) .nil))
      (fun (p : ((authCodec S).R.prod HmStM5).denote) r => ∃ chalRem',
        M5ArmInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) chalRem' p.2.1.2 ∧
        m5PendLen p.2 + (recvRem - if isAuthRecvQuery (.inr t0) then 1 else 0) + chalRem' ≤ r) rem := by
  let F := AuthKindFuels.ofBudget S b
  let PostH : ((authCodec S).R.prod HmStM5).denote → ℕ → Prop := fun p r => ∃ chalRem',
    M5ArmInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) chalRem' p.2.1.2 ∧
    m5PendLen p.2 + (recvRem - if isAuthRecvQuery (.inr t0) then 1 else 0) + chalRem' ≤ r
  show CompQL isHmQ (prfHmacM5HandleHC S F) (.cons st (.cons ((authCodec S).qenc t0) .nil)) PostH rem
  have hSame : ∀ (r : (authCodec S).R.denote) (a : intShadowStTy.denote),
      a.2 = st.1.2 → PostH (r, (a, st.2)) rem := fun r a ha => by
    dsimp only [PostH, m5PendLen] at hRem ⊢
    refine ⟨chalRem, ha.symm ▸ m5ArmInv_mono_on (Nat.le_add_right _ _) hInv, ?_⟩
    rw [ha]
    omega
  have hBase : ∀ {arg : Ty pqSig}
      (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      (xv : (embedTy arg).denote),
      CompQL isHmQ (shadowArmC (sh := shA) (m5IntBaseArmC S step))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil))) PostH rem := fun step xv => by
    refine compQL_shadowArmC _ xv st _ ?_
    unfold m5IntBaseArmC
    refine CompQL.of_bind_ret ?_
    unfold liftM5PrimChal1
    exact compQL_liftM5Comp1 (liftPrimComp _) _ _
      (CompQL.of_queries_zero (queries_zero_of_prim _) _ fun _ => hSame _ _ rfl)
  have hSync : ∀ {arg : Ty pqAtomicSig} (xv : arg.denote) (v1 : (embedTy RSIntArm).denote) (r : ℕ)
      {Post : ((authCodec S).R.denote × intShadowStTy.denote) → ℕ → Prop},
      (∀ q0, q0.2.2 = v1.2 → Post q0 r) →
      CompQL (I := pqPrfHmacIface) isHmQ
        (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))
        (.cons v1 (.cons xv (.cons st.1 (.cons ((authCodec S).qenc t0) .nil)))) Post r :=
    fun xv v1 r _ hP => by
      refine CompQL.of_bind_ret ?_
      exact CompQL.of_queries_zero
        (by
          rw [wt_isHmQ_eq]
          exact syncM5ShadowRespC_queries_zero (I := pqPrfHmacIface) wtHmPrf (fun _ => 0) F.K_cap _ _)
        _ fun x => hP (x.1, (x.2, v1.2)) rfl
  have hSend : ∀ (opk : Bool), isGameKind (authGame S) 0 (.inr t0) = true → ¬isAuthRecvQuery (.inr t0) →
      ∀ (xv : authSendQAtomicTy.denote),
      CompQL isHmQ (m5IntSendArmHC S F opk)
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil))) PostH rem := fun opk hk0 hnr xv => by
    unfold m5IntSendArmHC
    have hOnK : onUsed < F.K_on := by
      dsimp only [F]
      rw [AuthKindFuels.K_on_eq_M_on]
      exact hOnLt hk0
    refine compQL_shadowBindC (Mid := fun (v1 : (embedTy RSIntArm).denote × shA.denote) r =>
        ∃ cr, M5ArmInv (onUsed + 1) cr v1.1.2 ∧ m5ArmPendLen v1.1.2 + recvRem + cr ≤ r)
      _ _ xv st _
      (compQL_liftM5Comp1 (m5IntSendHC S F opk) _ _ (by
        dsimp only [Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2]
        rw [projVal_eq_of_heq (y := (((st.1.1.1, st.1.2), xv), st.2)) HEq.rfl]
        exact CompQL.mono (compQL_m5IntSendHC opk onUsed recvRem chalRem rem st xv hInv hRem hOnK)
          fun v1 r hv => by
            rw [embedVal_eq_of_heq (y := v1) HEq.rfl]
            exact hv))
      fun v1 r ⟨cr, hI1, hR1⟩ => hSync xv v1.1 r fun q0 hq =>
        ⟨cr,
          by
            simp only [hk0, ↓reduceIte]
            rwa [hq],
          by
            simp only [hnr, ↓reduceIte, Nat.sub_zero]
            dsimp only [m5PendLen]
            rwa [hq]⟩
  have hRecv : ∀ (opk : Bool), isAuthRecvQuery (.inr t0) → ∀ (xv : authRecvQAtomicTy.denote),
      CompQL isHmQ (m5IntRecvArmHC S F opk)
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil))) PostH rem := fun opk hrT xv => by
    unfold m5IntRecvArmHC
    refine compQL_shadowBindC (Mid := fun (v1 : (embedTy RSIntArm).denote × shA.denote) r =>
        M5ArmInv onUsed chalRem v1.1.2 ∧ m5ArmPendLen v1.1.2 + (recvRem - 1) + chalRem ≤ r)
      _ _ xv st _
      (CompQL.of_bind_ret (compQL_liftM5Comp1 (m5IntRecvHC S F opk) _ _ (by
        dsimp only [Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0, Expr.v1, Expr.v2]
        rw [projVal_eq_of_heq (y := (((st.1.1.1, st.1.2), xv), st.2)) HEq.rfl]
        exact CompQL.mono (compQL_m5IntRecvHC opk onUsed recvRem chalRem rem st xv hInv hRem (hRecvPos hrT))
          fun rs r hv => by
            rw [embedVal_eq_of_heq (y := rs) HEq.rfl]
            exact hv)))
      fun v1 r ⟨hI1, hR1⟩ => hSync xv v1.1 r fun q0 hq =>
        ⟨chalRem, m5ArmInv_mono_on (Nat.le_add_right _ _) (hq.symm ▸ hI1),
          by
            simp only [hrT, ↓reduceIte]
            dsimp only [m5PendLen]
            rwa [hq]⟩
  dsimp only [prfHmacM5HandleHC]
  refine CompQL.of_dispatchAuthQ st t0
    (hBase (arg := .nat) _) (hBase (arg := .nat) _)
    (hBase (arg := .prod .nat .nat) _) (hBase (arg := .prod .nat (.prod .nat .nat)) _)
    (hSend true) (hSend false) (hRecv true) (hRecv false)
    (fun xv => by
      refine compQL_shadowArmC _ xv st _ ?_
      refine CompQL.of_bind_ret ?_
      exact CompQL.of_queries_zero
        (by
          rw [wt_isHmQ_eq]
          exact roM5ShadowArmC_queries_zero aiPrfHmac false wtHmPrf F.K_cap _ _)
        _ fun _ => hSame _ _ rfl)
    (fun xv => by
      refine compQL_shadowArmC _ xv st _ ?_
      refine CompQL.of_bind_ret ?_
      refine CompQL.of_queries_zero
        (by
          rw [wt_isHmQ_eq]
          exact roRootM5ShadowArmC_queries_zero aiPrfHmac false wtHmPrf F.K_cap _ _)
        _ fun r0 => ?_
      dsimp only [PostH, Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0]
      have hnb := m5ArmInv_addNonB2 (.snd .v2) (.fst .v1)
        (.cons r0 (.cons xv (.cons st.1 (.cons ((authCodec S).qenc t0) .nil)))) hInv
      refine ⟨chalRem, m5ArmInv_mono_on (Nat.le_add_right _ _) hnb.1, ?_⟩
      dsimp only [m5PendLen] at hRem ⊢
      rw [hnb.2]
      dsimp only [Expr.v2, Expr.eval, Env.get, env_get_zero, env_get_succ]
      omega)
    (fun _ => CompQL.of_ret (hSame _ _ rfl))
    (hBase (arg := B 32) _)

private theorem m5IntInit_compQL {S : Setup} (b : QueryBudget) (u : Unit) :
    CompQL isHmQ (prfHmacM5InitHC S b) (.cons u .nil)
      (fun (p : (Ty.unit.prod HmStM5).denote) r =>
        M5ArmInv 0 1 p.2.1.2 ∧ m5PendLen p.2 + S.N_recv_tot + 1 ≤ r) (S.N_recv_tot + 1) := by
  dsimp only [prfHmacM5InitHC, shadowInitC, prfHmacM5InitC]
  refine CompQL.of_bind_ret (CompQL.of_bind_ret ?_)
  have hLeg : CompQL isHmQLeg (m5IntInitLegC S b) (.cons u .nil)
      (fun p r => M5ArmInv 0 1 p.2.2 ∧ m5ArmPendLen p.2.2 + S.N_recv_tot + 1 ≤ r) (S.N_recv_tot + 1) := by
    dsimp only [m5IntInitLegC]
    refine CompQL.of_bindV_sample fun _ => CompQL.of_bindV_sample fun _ =>
      CompQL.of_letV fun arm harm => CompQL.of_ret ?_
    dsimp only [m5ArmPendLen, M5ArmInv, emptyMuE, armAMk, armSMk, v, Ext.wk, Expr.eval, Env.get,
      env_get_zero, env_get_succ] at harm ⊢
    rw [harm]
    split_ifs
    · exact ⟨⟨le_rfl, ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, le_rfl, fun h => nomatch h⟩,
        by simp⟩
    · exact ⟨⟨le_rfl, fun _ => rfl⟩, by simp⟩
    · exact ⟨le_rfl, by simp⟩
  exact CompQL.of_mapComp_tlPrfHmac (m5IntInitLegC S b) (.cons u .nil)
    (CompQL.mono hLeg fun p r hp => by
      dsimp only [CompQL, Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0, m5PendLen]
      rwa [eq_of_heq (embedVal_heq _ p)])

private theorem m5IntFinish_compQL {S : Setup} {b : QueryBudget}
    (st : HmStM5.denote) (b' : Bool) :
    CompQL isHmQ (prfHmacM5FinishHC (AuthKindFuels.ofBudget S b))
      (.cons st (.cons b' .nil)) (fun _ _ => True) (m5PendLen st) := by
  dsimp only [prfHmacM5FinishHC, shadowFstC, CompQL, Expr.eval, Env.get, env_get_zero, env_get_succ]
  refine CompQL.of_compRename _ (prfHmacM5FinishC (AuthKindFuels.ofBudget S b))
    (.cons st.1 (.cons b' .nil)) _
    (fun {_} vr => match vr with
      | .zero => rfl
      | .succ .zero => rfl) ?_
  dsimp only [prfHmacM5FinishC]
  refine compQL_liftM5Comp1 (m5IntFinishLegC (AuthKindFuels.ofBudget S b).K_on) _ _ ?_
  dsimp only [Expr.eval, Env.get, env_get_zero, env_get_succ, Expr.v0]
  rw [eq_of_heq (projVal_heq intArmStateTy st.1.2)]
  dsimp only [m5IntFinishLegC]
  refine CompQL.of_caseSumV (fun _ ha => ?_)
    (fun _ _ => CompQL.of_caseSumV (fun _ _ => CompQL.of_ret trivial)
      (fun _ _ => CompQL.of_ret trivial))
  dsimp only [v, Ext.wk, Expr.eval, Env.get, env_get_zero, env_get_succ] at ha
  dsimp only [m5IntAFinishC]
  refine CompQL.of_letV fun va hva => CompQL.of_letV fun _ _ => CompQL.of_letV fun vmst hvmst =>
    CompQL.of_letV fun vpend hvpend => CompQL.of_letV fun vpts0 hvpts0 =>
    CompQL.of_letV fun vpts hvpts =>
    CompQL.of_bindV (Mid := fun _ _ => True) ?_ (fun _ _ _ => CompQL.of_ret trivial)
  dsimp only [mapMV, CompQL]
  refine ⟨?_, fun _ _ _ _ => trivial⟩
  dsimp only [bindV, letV, letC, sampleChal, queryHmacEval, Comp.queries, isHmQLeg]
  rw [show max 0 (if (true : Bool) = true then 1 else 0) + (0 + 0) = 1 from rfl, Nat.mul_one]
  dsimp only [dedupE, eMap, muPend, armAMuSt, v, Ext.wk, Expr.eval, Env.get, env_get_zero,
    env_get_succ] at hva hvmst hvpend hvpts0 hvpts ⊢
  rw [hvpts, hvpts0, hvpend, hvmst, hva]
  dsimp only [m5PendLen, m5ArmPendLen]
  rw [ha]
  refine (List.length_take_le' _ _).trans ((foldr_ite_cons_length_le _ _).trans
    ((List.length_take_le' _ _).trans ?_))
  rw [List.length_map]
  exact List.length_take_le' _ _

attribute [local irreducible] prfHmacM5InitHC prfHmacM5HandleHC prfHmacM5FinishHC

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
  have hQBStep : ∀ {P : (unifSpec + authSpec S).Domain → Prop} [DecidablePred P]
      {q : (unifSpec + authSpec S).Domain} {mx : _ → OracleComp (unifSpec + authSpec S) Bool} {k : ℕ},
      IsQueryBoundP (liftM ((unifSpec + authSpec S).query q) >>= mx) P k →
      (P q → 0 < k) ∧ ∀ v, IsQueryBoundP (mx v) P (k - if P q then 1 else 0) := by
    intro P _ q mx k h
    rw [isQueryBoundP_query_bind_iff] at h
    by_cases hp : P q
    · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
      exact ⟨fun _ => h.1, h.2⟩
    · simp only [hp, not_false_eq_true, true_or, ↓reduceIte, true_and, Nat.sub_zero] at h ⊢
      exact ⟨False.elim, h⟩
  show QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun (p : Bool × HmStM5.denote) r => m5PendLen p.2 ≤ r)
    ((simulateQ (wireHandlerImpl hC) m).run st) rem
  induction m using OracleComp.inductionOn generalizing onUsed onRem recvRem chalRem rem st with
  | pure b' =>
      simp only [simulateQ_pure]
      change m5PendLen st ≤ rem
      omega
  | query_bind q0 mx ih =>
      have hOnStep := hQBStep hOnB
      have hRecvStep := hQBStep hRecvB
      rcases q0 with u0 | t0
      · rw [show ((simulateQ (wireHandlerImpl hC)
              (liftM ((unifSpec + authSpec S).query (.inl u0)) >>= mx)).run st) =
              (liftM ((unifSpec + wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw))).query (.inl u0)) :
                OracleComp _ _) >>= fun v => (simulateQ (wireHandlerImpl hC) (mx v)).run st by
            simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]]
        change OracleComp.construct _ _
          (liftM (OracleSpec.query (spec := unifSpec + wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw)))
            (Sum.inl u0)) >>= _) rem
        rw [construct_query_bind]
        simp only [show hmP0 (pqBaseSampFn w hw) (.inl u0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        intro v
        have hO := hOnStep.2 v
        have hR := hRecvStep.2 v
        simp only [show isGameKind (authGame S) 0 (.inl u0) = false from rfl, Bool.false_eq_true,
          show ¬isAuthRecvQuery (S := S) (.inl u0) by simp [isAuthRecvQuery], ↓reduceIte, Nat.sub_zero]
          at hO hR
        exact ih v onUsed onRem recvRem chalRem rem st hO hR hOtot hInv hRem
      · rw [show ((simulateQ (wireHandlerImpl hC)
              (liftM ((unifSpec + authSpec S).query (.inr t0)) >>= mx)).run st) =
              (wireEval hC (.cons st (.cons ((authCodec S).qenc t0) .nil))) >>=
                fun p => (simulateQ (wireHandlerImpl hC) (mx ((authCodec S).rdec t0 p.1))).run p.2 by
            simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc]]
        refine queriesLeave_bind
          (CompQL.to_queriesLeave (pqBaseSampFn w hw) _ _
            (m5IntHandle_compQL b onUsed recvRem chalRem rem st t0 hInv
              (fun hk => by
                have _ := hOnStep.1 hk
                omega) hRecvStep.1 hRem))
          fun p r ⟨cr, hInv', hrB⟩ => ih _ _ _ _ cr r p.2 (hOnStep.2 _) (hRecvStep.2 _) ?_ hInv' hrB
        by_cases hk : isGameKind (authGame S) 0 (.inr t0) = true
        · have _ := hOnStep.1 hk
          simp only [hk, ↓reduceIte]
          omega
        · rw [ite_eq_right (fun h => absurd h hk), Nat.add_zero, Nat.sub_zero]
          exact hOtot

section FinalQueryCaps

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
  · dsimp only [wireRedR, wireRed, reSampR, canonPrfHmacR, mapQueryRed, prfHmacM5_1KeyKindProgH]
    exact (queriesLeave_to_isQueryBoundP (P := hmP0 (pqBaseSampFn w hw)) (Post := fun _ _ => True)
      (queriesLeave_bind
        (CompQL.to_queriesLeave (pqBaseSampFn w hw) _ _ (m5IntInit_compQL (S := S) b u))
        fun p r ⟨hInv0, hr0Le⟩ =>
          queriesLeave_bind
            (m5IntLoop_queriesLeave b hw oa 0 (authKindCounts b 0) S.N_recv_tot 1 r p.2
              (hAdv.2.1 0) hRecv (Nat.zero_add (min b.q_on b.q_total)).le hInv0 hr0Le)
            fun r0 r' hr' =>
              queriesLeave_of_isQueryBoundP
                (queriesLeave_to_isQueryBoundP
                  (CompQL.to_queriesLeave (pqBaseSampFn w hw) _ _
                    (m5IntFinish_compQL (S := S) (b := b) r0.2 r0.1)))
                hr' (fun _ _ _ _ _ => trivial))).mono le_rfl
  · exact (hm_prim_queryBound_of_prog (pqBaseSampFn w hw) (prfHmacM5_1KeyKindProgH S b)
      (prfHmacM5_1KeyKindProgH_q_prim S b) oa hAdv.1 u).mono le_rfl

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
