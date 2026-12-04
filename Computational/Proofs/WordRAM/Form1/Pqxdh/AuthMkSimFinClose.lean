/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinX  -- proof-setup: allow-public-import

/-!
# Closed cap-free `exactX` bound on the `canonAuMkR` finish (`AuthMkSimFinClose`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`canonAuMk_finish_exactX_le`: for `64 ≤ w ≤ 192`, every `n` (no wire cap), and every final state
whose hybrid state satisfies `MkFinShort` (all fields read by the finalizer are `≤ 30000` bytes),
`exactX ((canonAuMkR S b w hw).finish) ≤ 10^9 + 5·10^8 · mOn · (mOn + 1)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy mapExpr mapComp tlPrfMk)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (MkStTy auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exactX_bind_ret exactX_compRename
  exprExtra_eq_zero_of_noOp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (reSampC_compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfMsgKeys1KeyKindProgH
  prfMkKindFinishC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinX (mkC mkX mkSupp mkX_ret mkX_bind_le
  mkX_bind_ret mkX_mapM_le mkX_ite mkX_sampleBool mkX_pow8_le mkX_x25519Base_le mkSupp_pow8_len
  mkSupp_x25519Base_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinDynX (finCondX exprExtra_finCond_le eqC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (prfMsgKeysFinishDsl finalizeAuthFixedDsl
  finalizeAuthFixedBodyDsl allHonestEcPksAuthDslK authStateTy authHybridStateTy
  notAllChallengedCleanDsl asHasWonAuth boolBeq)

/-- Per-query bound `441 · 30000 + 8937000`. -/
abbrev qX : ℕ := 22167000

variable {w : ℕ} (hw6 : 6 ≤ w)

/-! ## §1. Support combinators -/

private theorem gsupp_mapML_forall' {Sg : _root_.ReductionDsl.Sig} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface Sg T}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I} {α β : Type}
    (P : α → Prop) (Q : β → Prop)
    (f : α → OracleComp (unifSpec + Computational.Proofs.WordRAM.Compile.Interface.wireSpec I) β)
    (hf : ∀ x, P x → ∀ y ∈ gsupp I A (f x), Q y) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) →
      ∀ ys ∈ gsupp I A (_root_.ReductionDsl.mapML f xs), ∀ y ∈ ys, Q y
  | [], _, ys, hys, y, hy => by
      simp only [_root_.ReductionDsl.mapML] at hys
      rw [mem_gsupp_pure hys] at hy
      cases hy
  | x :: xs, hxs, ys, hys, y, hy => by
      simp only [_root_.ReductionDsl.mapML] at hys
      obtain ⟨hd, hhd, h1⟩ := mem_gsupp_bind hys
      obtain ⟨tl, htl, h2⟩ := mem_gsupp_bind h1
      rw [mem_gsupp_pure h2] at hy
      rcases List.mem_cons.mp hy with hyeq | hy'
      · subst hyeq
        exact hf x (hxs x List.mem_cons_self) y hhd
      · exact gsupp_mapML_forall' P Q f hf xs (fun z hz => hxs z (List.mem_cons_of_mem x hz))
          tl htl y hy'

theorem mkSupp_bind {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (hw : 0 < w)
    (c : Comp pqxdhOps pqPrimIface Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u)
    (ρ : Env (embedCtx Γ)) {y : (embedTy u).denote} (hy : y ∈ mkSupp w hw (.bind c k) ρ) :
    ∃ x ∈ mkSupp w hw c ρ, y ∈ mkSupp w hw k (.cons x ρ) :=
  mem_gsupp_bind hy

theorem mkSupp_ret {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (hw : 0 < w) (e : Expr pqxdhOps Γ t)
    (ρ : Env (embedCtx Γ)) {y : (embedTy t).denote} (hy : y ∈ mkSupp w hw (.ret e) ρ) :
    y = (mapExpr e).eval ρ :=
  mem_gsupp_pure hy

theorem mkSupp_mapM_forall {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {α β : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (hw : 0 < w) (K : ℕ)
    (l : Expr pqxdhOps Γ (.list α)) (f : Comp pqxdhOps pqPrimIface (α :: Γ) β)
    (ρ : Env (embedCtx Γ)) (Q : (embedTy β).denote → Prop)
    (hf : ∀ x, ∀ y ∈ mkSupp w hw f (.cons x ρ), Q y)
    {ys : List (embedTy β).denote} (hys : ys ∈ mkSupp w hw (.mapM K l f) ρ) :
    ∀ y ∈ ys, Q y :=
  gsupp_mapML_forall' (fun _ => True) Q (fun x => wireEval (mkC w hw f) (.cons x ρ))
    (fun x _ => hf x) (((mapExpr l).eval ρ).take K) (fun _ _ => trivial) ys hys

theorem mkX_bind_ret_le {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t u : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr pqxdhOps Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u) (ρ : Env (embedCtx Γ))
    (h0 : exprExtra (pqAuthEMF w) (mapExpr e) ρ = 0) {B : ℕ}
    (hk : mkX hw6 k (.cons ((mapExpr e).eval ρ) ρ) ≤ B) :
    mkX hw6 (.bind (.ret e) k) ρ ≤ B := by
  rw [mkX_bind_ret hw6, h0, Nat.zero_add]
  exact hk

/-! ## §2. The honest-EC-pk list -/

/-- Shortness of the fields read by the finalizer (all `≤ 30000` bytes). -/
structure MkFinShort (h : (embedTy authHybridStateTy).denote) : Prop where
  prin : ∀ p ∈ h.1.2.2.1, List.length p.2.2.1 ≤ 30000
  spk : ∀ e ∈ h.1.2.2.2.1, List.length e.2.2.1 ≤ 30000
  pqspk : ∀ e ∈ h.1.2.2.2.1, List.length e.2.2.2.2.2.1 ≤ 30000
  opk : ∀ o ∈ h.1.2.2.2.2.1, List.length o.2.2.1 ≤ 30000
  sess : ∀ s ∈ h.1.2.2.2.2.2.1, List.length s.2.2.2.2.2.2.2.2.1 ≤ 30000
  initK : ∀ r ∈ h.2.1, List.length r.2.2.1 ≤ 30000 ∧ List.length r.2.2.2 ≤ 30000
  recvK : ∀ r ∈ h.2.2.1, List.length r.2.2.1 ≤ 30000

theorem mkX_allHonest_le (hw192 : w ≤ 192) (S : Setup) (K : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (st : (embedTy authStateTy).denote) (ρ : Env (embedCtx Γ))
    (hP : ∀ p ∈ st.2.2.1, List.length p.2.2.1 ≤ 30000)
    (hB : ∀ e ∈ st.2.2.2.1, List.length e.2.2.1 ≤ 30000)
    (hO : ∀ o ∈ st.2.2.2.2.1, List.length o.2.2.1 ≤ 30000)
    (hS : ∀ s ∈ st.2.2.2.2.2.1, List.length s.2.2.2.2.2.2.2.2.1 ≤ 30000) :
    mkX hw6 (allHonestEcPksAuthDslK S K (Γ := Γ)) (.cons st ρ) ≤
      min K S.N_dh * qX + (min K S.N_dh * qX + (min K S.N_dh * qX +
        (min K S.N_dh * (qX + qX) + 0))) := by
  unfold allHonestEcPksAuthDslK
  refine mkX_bind_le hw6 _ _ _ ?_ (fun x1 _ => ?_)
  · refine (mkX_mapM_le hw6 _ _ _ _ (Bf := qX) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine (mkX_pow8_le hw6 hw192 _ _ (hP x (List.mem_of_mem_take hx))).trans ?_
      rw [exprExtra_eq_zero_of_noOp _ _ rfl]
    · rw [exprExtra_eq_zero_of_noOp _ _ rfl, Nat.zero_add]
  refine mkX_bind_le hw6 _ _ _ ?_ (fun x2 _ => ?_)
  · refine (mkX_mapM_le hw6 _ _ _ _ (Bf := qX) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine (mkX_pow8_le hw6 hw192 _ _ (hB x (List.mem_of_mem_take hx))).trans ?_
      rw [exprExtra_eq_zero_of_noOp _ _ rfl]
    · rw [exprExtra_eq_zero_of_noOp _ _ rfl, Nat.zero_add]
  refine mkX_bind_le hw6 _ _ _ ?_ (fun x3 _ => ?_)
  · refine (mkX_mapM_le hw6 _ _ _ _ (Bf := qX) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine (mkX_pow8_le hw6 hw192 _ _ (hO x (List.mem_of_mem_take hx))).trans ?_
      rw [exprExtra_eq_zero_of_noOp _ _ rfl]
    · rw [exprExtra_eq_zero_of_noOp _ _ rfl, Nat.zero_add]
  refine mkX_bind_le hw6 _ _ _ ?_ (fun x4 _ => ?_)
  · refine (mkX_mapM_le hw6 _ _ _ _ (Bf := qX + qX) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine mkX_bind_le hw6 _ _ _ ?_ (fun y hy => ?_)
      · refine (mkX_x25519Base_le hw6 hw192 _ _ (hS x (List.mem_of_mem_take hx))).trans ?_
        rw [exprExtra_eq_zero_of_noOp _ _ rfl]
      · refine (mkX_pow8_le hw6 hw192 _ _ (L := 30000)
          ((mkSupp_x25519Base_len (by omega) _ _ y hy).trans (by norm_num))).trans ?_
        rw [exprExtra_eq_zero_of_noOp _ _ rfl]
    · rw [exprExtra_eq_zero_of_noOp _ _ rfl, Nat.zero_add]
  · rw [mkX_ret, exprExtra_eq_zero_of_noOp _ _ rfl]

theorem mkSupp_allHonest_len (hw : 0 < w) (S : Setup) (K : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (st : (embedTy authStateTy).denote) (ρ : Env (embedCtx Γ))
    (ys : List Bytes) (hys : ys ∈ mkSupp w hw (allHonestEcPksAuthDslK S K (Γ := Γ)) (.cons st ρ)) :
    ∀ y ∈ ys, List.length y ≤ 14563 := by
  unfold allHonestEcPksAuthDslK at hys
  obtain ⟨a, ha, h1⟩ := mkSupp_bind hw _ _ _ hys
  obtain ⟨b, hb, h2⟩ := mkSupp_bind hw _ _ _ h1
  obtain ⟨c, hc, h3⟩ := mkSupp_bind hw _ _ _ h2
  obtain ⟨d, hd, h4⟩ := mkSupp_bind hw _ _ _ h3
  have hA : ∀ y ∈ a, List.length y ≤ 14563 :=
    mkSupp_mapM_forall hw _ _ _ _ _ (fun x y hy => mkSupp_pow8_len hw _ _ y hy) ha
  have hB : ∀ y ∈ b, List.length y ≤ 14563 :=
    mkSupp_mapM_forall hw _ _ _ _ _ (fun x y hy => mkSupp_pow8_len hw _ _ y hy) hb
  have hC : ∀ y ∈ c, List.length y ≤ 14563 :=
    mkSupp_mapM_forall hw _ _ _ _ _ (fun x y hy => mkSupp_pow8_len hw _ _ y hy) hc
  have hD : ∀ y ∈ d, List.length y ≤ 14563 :=
    mkSupp_mapM_forall hw _ _ _ _ _ (fun x y hy => by
      obtain ⟨z, _, hy'⟩ := mkSupp_bind hw _ _ _ hy
      exact mkSupp_pow8_len hw _ _ y hy') hd
  have he := mkSupp_ret hw _ _ h4
  subst he
  intro y hy
  have hy' : y ∈ ((((a ++ b).take (4 * min K S.N_dh) ++ c).take (4 * min K S.N_dh)) ++ d).take
      (4 * min K S.N_dh) := hy
  rcases List.mem_append.mp (List.mem_of_mem_take hy') with h | h
  · rcases List.mem_append.mp (List.mem_of_mem_take h) with h | h
    · rcases List.mem_append.mp (List.mem_of_mem_take h) with h | h
      · exact hA y h
      · exact hB y h
    · exact hC y h
  · exact hD y h

/-! ## §3. The finalizer body and `finalizeAuthFixedDsl` -/

theorem mkX_body_le (hw64 : 64 ≤ w) (S : Setup) (K : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (ρ : Env (embedCtx (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ)))
    (hxs : ∀ x ∈ (Expr.var (O := pqAtomicOps)
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedVar (.zero :
      Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _))).eval ρ,
      List.length x ≤ 30000)
    (hK : ∀ e ∈ ((Expr.var (O := pqAtomicOps)
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedVar (.succ (.succ .zero) :
      Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _))).eval
        ρ).1.2.2.2.1, List.length e.2.2.2.2.2.1 ≤ 30000)
    (hI : ∀ r ∈ ((Expr.var (O := pqAtomicOps)
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedVar (.succ (.succ .zero) :
      Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _))).eval
        ρ).2.1, List.length r.2.2.1 ≤ 30000 ∧ List.length r.2.2.2 ≤ 30000)
    (hR : ∀ r ∈ ((Expr.var (O := pqAtomicOps)
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedVar (.succ (.succ .zero) :
      Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _))).eval
        ρ).2.2.1, List.length r.2.2.1 ≤ 30000) :
    mkX hw6 (finalizeAuthFixedBodyDsl S K (Γ := Γ)) ρ ≤ finCondX S K 30000 + 6 := by
  have hc := exprExtra_finCond_le hw64 S K 30000 ρ hxs hK hI hR
  unfold finalizeAuthFixedBodyDsl
  rw [mkX_ite]
  refine Nat.add_le_add hc ?_
  split_ifs
  · exact le_of_eq (mkX_sampleBool _ _)
  · rw [mkX_ite]
    have h0 : exprExtra (pqAuthEMF w) (mapExpr (asHasWonAuth (Expr.var (O := pqxdhOps) (.succ .zero :
        Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _)))) ρ = 0 :=
      rfl
    rw [h0, Nat.zero_add]
    split_ifs
    · rw [mkX_ret]
      exact Nat.zero_le _
    · rw [mkX_ite]
      have h1 : exprExtra (pqAuthEMF w) (mapExpr (notAllChallengedCleanDsl K
          (Expr.var (O := pqxdhOps) (.succ .zero :
          Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _)))) ρ =
          0 := by
        simp only [notAllChallengedCleanDsl, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asSessions,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseChallenged,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.aseFresh,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.asePqspkHonest,
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr, mapExpr, exprExtra,
          Computational.Proofs.WordRAM.Compile.ExprCompile.loopX]
        simp
      rw [h1, Nat.zero_add]
      split_ifs
      · exact le_of_eq (mkX_sampleBool _ _)
      · rw [mkX_ret]
        simp [boolBeq, mapExpr, exprExtra]

theorem mkX_finalize_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (S : Setup) (K : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (h : (embedTy authHybridStateTy).denote) (ρ : Env (embedCtx (.bool :: .bool :: Γ)))
    (hs : MkFinShort h) :
    mkX hw6 (finalizeAuthFixedDsl S K (Γ := Γ)) (.cons h ρ) ≤
      5 * (min K S.N_dh * qX) + (finCondX S K 30000 + 6) := by
  unfold finalizeAuthFixedDsl
  refine mkX_bind_ret_le hw6 _ _ _ rfl ?_
  refine (mkX_bind_le hw6 _ _ _ (B₂ := finCondX S K 30000 + 6)
    (mkX_allHonest_le hw6 hw192 S K (Γ := authHybridStateTy :: .bool :: .bool :: Γ) h.1 (.cons h ρ)
      hs.prin hs.spk hs.opk hs.sess) ?_).trans (le_of_eq ?_)
  · intro xs hxs
    exact mkX_body_le hw6 hw64 S K _
      (fun x hx => (mkSupp_allHonest_len (by omega) S K _ _ xs hxs x hx).trans (by norm_num)) hs.pqspk hs.initK hs.recvK
  · ring

/-! ## §4. Outer wrappers and the closed theorem -/

theorem finish_exactX_eq_inner (S : Setup) (b : QueryBudget) (s : MkStTy.denote)
    (bo : (Ty.bool : Ty pqAtomicSig).denote) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (reSampC (pqBaseSampFn w (by omega)) (prfMsgKeys1KeyKindProgH S b).finish)
        (.cons s (.cons bo .nil)) =
      exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (reSampC (I := _root_.SignalPqxdh.Costed.pqPrfMkIface) (pqBaseSampFn w (by omega))
          (mapComp tlPrfMk (prfMsgKeysFinishDsl S (AuthKindFuels.ofBudget S b).K_on) :
            Comp pqAtomicOps _root_.SignalPqxdh.Costed.pqPrfMkIface _ _))
        (.cons s.1.1 (.cons bo .nil)) := by
  change exactX _ _ _ (reSampC _ (shadowFstC (prfMkKindFinishC S (AuthKindFuels.ofBudget S b))))
    _ = _
  simp only [shadowFstC, prfMkKindFinishC, reSampC, reSampC_compRename]
  rw [exactX_bind_ret, exactX_compRename _ _ _ _ _ (.cons s.1 (.cons bo .nil)) _
    (fun v => by cases v <;> rfl)]
  rw [exactX_bind_ret]
  change 0 + (0 + _) = _
  rw [Nat.zero_add, Nat.zero_add]
  refine (congrArg (fun c => exactX (auMkAns w (by omega)) (pqAuthEMF w)
    (pqECNatPrfMkG w hw6 authAnsCap) c _) (reSampC_compRename _ _ _)).trans ?_
  exact exactX_compRename _ _ _ _ _ _ _ (fun v => by cases v <;> rfl)

/-- **Closed cap-free `exactX` bound on the `canonAuMkR` finish** (all `n`, no wire cap). -/
theorem canonAuMk_finish_exactX_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget) (s : MkStTy.denote)
    (bo : (Ty.bool : Ty pqAtomicSig).denote) (hs : MkFinShort s.1.1.2.2.2.2.1) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
        (canonAuMkR S b w (by omega)).finish (.cons s (.cons bo .nil)) ≤
      1000000000 + 500000000 * ((AuthKindFuels.ofBudget S b).K_on *
        ((AuthKindFuels.ofBudget S b).K_on + 1)) := by
  have hw6 : 6 ≤ w := by omega
  refine (Eq.le (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinTop.canonAuMkR_finish_exactX_eq
    S b hw6 _)).trans ?_
  refine (Eq.le (finish_exactX_eq_inner hw6 S b s bo)).trans ?_
  set K := (AuthKindFuels.ofBudget S b).K_on
  unfold prfMsgKeysFinishDsl
  change mkX hw6 (Γ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy, .bool]) _
    (.cons s.1.1 (.cons bo .nil)) ≤ _
  refine mkX_bind_ret_le hw6 _ _ _ rfl ?_
  refine mkX_bind_ret_le hw6 _ _ _ rfl ?_
  refine mkX_bind_ret_le hw6 _ _ _ rfl ?_
  refine mkX_bind_ret_le hw6 _ _ _ rfl ?_
  refine (mkX_finalize_le hw6 hw64 hw192 S K s.1.1.2.2.2.2.1 _ hs).trans ?_
  have hm : min K S.N_dh ≤ K := Nat.min_le_left _ _
  have hfc : finCondX S K 30000 ≤ 1303820 * (K * K) := by
    unfold finCondX
    have h1 : (4 * min K S.N_dh) * ((4 * min K S.N_dh) * eqC 30000) ≤ (4 * K) * ((4 * K) * eqC 30000) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    have he : eqC 30000 = 65191 := rfl
    rw [he] at h1 ⊢
    linarith [h1]
  have hq : 5 * (min K S.N_dh * qX) ≤ 110835000 * K := by
    have := Nat.mul_le_mul_right qX hm
    simp only [qX] at this ⊢
    omega
  have hkk : K * (K + 1) = K * K + K := by ring
  rw [hkk]
  generalize K * K = KK at hfc ⊢
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose
