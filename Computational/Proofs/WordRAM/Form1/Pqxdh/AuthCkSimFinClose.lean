/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueriesInLift  -- proof-setup: allow-public-import

/-!
# Closed cap-free `exactX` bounds on the `canonAuCkR` init and finish (`AuthCkSimFinClose`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

* `canonAuCk_init_exactX_le_len`: for `64 ≤ w ≤ 192` and every challenger input `x`,
  `exactX ((canonAuCkR S b w hw).init) ≤ 2000000 + 38 · (|x.1| + |x.2|)` (the `clampPhase1`
  `pbytesTakeK` normalizer is linear in the input length); `canonAuCk_init_exactX_le` gives
  `≤ 10^9` for `|x.i| ≤ 2^20`.
* `canonAuCk_finish_exactX_le`: for `64 ≤ w ≤ 192`, every `n` (no wire cap), and every final
  state whose hybrid state satisfies `MkFinShort`,
  `exactX ((canonAuCkR S b w hw).finish) ≤ 10^9 + 5·10^8 · K_on · (K_on + 1)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps B)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy mapExpr mapComp tlAuthPrim)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exactX_bind_le exactX_bind_ret
  exactX_compRename exprExtra_eq_zero_of_noOp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (reSampC_compRename reSampC_clampPhase1
  compRename_queriesIn clampPhase1 clampFixedE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinTop (mapQueryComp_eq_self)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCk1KeyKindProgH
  prfCkKindFinishC prfCkKindInitC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowFstC
  shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roBothAvlTy emptyRoBothAvlE emptyRoAvlE emptyRoRootAvlE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose (MkFinShort qX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinDynX (finCondX exprExtra_finCond_le eqC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns ckX ckSupp ckX_ret ckX_bind_le
  ckX_bind_ret_le ckX_mapM_le ckX_ite ckX_sampleBool ckX_sampleIndex ckSupp_bind ckSupp_ret
  ckSupp_mapM_forall ckX_pow8_le ckX_x25519Base_le ckSupp_pow8_len ckSupp_x25519Base_len)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (prfCkFinishDsl prfCkInitDslK prfCkStTy
  finalizeAuthFixedDsl finalizeAuthFixedBodyDsl allHonestEcPksAuthDslK queryPrim authStateTy
  authHybridStateTy notAllChallengedCleanDsl asHasWonAuth boolBeq)

/-- State type of `canonAuCkR` (`(prfCkSt, (roAvl, rootAvl)), shadow`). -/
abbrev CkStTy : Ty pqAtomicSig := .prod (.prod (embedTy prfCkStTy) roBothAvlTy) shA

variable {w : ℕ} (hw : 0 < w)

/-- `64 ≤ w → 0 < w` (term-mode, so statement-level uses do not capture section variables). -/
theorem pos64 {w : ℕ} (h : 64 ≤ w) : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) h

/-! ## §1. The honest-EC-pk list -/

theorem ckX_allHonest_le (hw192 : w ≤ 192) (S : Setup) (K : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (st : (embedTy authStateTy).denote) (ρ : Env (embedCtx Γ))
    (hP : ∀ p ∈ st.2.2.1, List.length p.2.2.1 ≤ 30000)
    (hB : ∀ e ∈ st.2.2.2.1, List.length e.2.2.1 ≤ 30000)
    (hO : ∀ o ∈ st.2.2.2.2.1, List.length o.2.2.1 ≤ 30000)
    (hS : ∀ s ∈ st.2.2.2.2.2.1, List.length s.2.2.2.2.2.2.2.2.1 ≤ 30000) :
    ckX hw (allHonestEcPksAuthDslK S K (Γ := Γ)) (.cons st ρ) ≤
      min K S.N_dh * qX + (min K S.N_dh * qX + (min K S.N_dh * qX +
        (min K S.N_dh * (qX + qX) + 0))) := by
  unfold allHonestEcPksAuthDslK
  refine ckX_bind_le hw _ _ _ ?_ (fun x1 _ => ?_)
  · refine (ckX_mapM_le hw _ _ _ _ (Bf := qX) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine (ckX_pow8_le hw hw192 _ _ (hP x (List.mem_of_mem_take hx))).trans ?_
      rw [exprExtra_eq_zero_of_noOp _ _ rfl]
    · rw [exprExtra_eq_zero_of_noOp _ _ rfl, Nat.zero_add]
  refine ckX_bind_le hw _ _ _ ?_ (fun x2 _ => ?_)
  · refine (ckX_mapM_le hw _ _ _ _ (Bf := qX) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine (ckX_pow8_le hw hw192 _ _ (hB x (List.mem_of_mem_take hx))).trans ?_
      rw [exprExtra_eq_zero_of_noOp _ _ rfl]
    · rw [exprExtra_eq_zero_of_noOp _ _ rfl, Nat.zero_add]
  refine ckX_bind_le hw _ _ _ ?_ (fun x3 _ => ?_)
  · refine (ckX_mapM_le hw _ _ _ _ (Bf := qX) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine (ckX_pow8_le hw hw192 _ _ (hO x (List.mem_of_mem_take hx))).trans ?_
      rw [exprExtra_eq_zero_of_noOp _ _ rfl]
    · rw [exprExtra_eq_zero_of_noOp _ _ rfl, Nat.zero_add]
  refine ckX_bind_le hw _ _ _ ?_ (fun x4 _ => ?_)
  · refine (ckX_mapM_le hw _ _ _ _ (Bf := qX + qX) (fun x hx => ?_)).trans (le_of_eq ?_)
    · refine ckX_bind_le hw _ _ _ ?_ (fun y hy => ?_)
      · refine (ckX_x25519Base_le hw hw192 _ _ (hS x (List.mem_of_mem_take hx))).trans ?_
        rw [exprExtra_eq_zero_of_noOp _ _ rfl]
      · refine (ckX_pow8_le hw hw192 _ _ (L := 30000)
          ((ckSupp_x25519Base_len hw _ _ y hy).trans (by norm_num))).trans ?_
        rw [exprExtra_eq_zero_of_noOp _ _ rfl]
    · rw [exprExtra_eq_zero_of_noOp _ _ rfl, Nat.zero_add]
  · rw [ckX_ret, exprExtra_eq_zero_of_noOp _ _ rfl]

theorem ckSupp_allHonest_len (S : Setup) (K : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (st : (embedTy authStateTy).denote) (ρ : Env (embedCtx Γ))
    (ys : List Bytes) (hys : ys ∈ ckSupp w hw (allHonestEcPksAuthDslK S K (Γ := Γ)) (.cons st ρ)) :
    ∀ y ∈ ys, List.length y ≤ 14563 := by
  unfold allHonestEcPksAuthDslK at hys
  obtain ⟨a, ha, h1⟩ := ckSupp_bind hw _ _ _ hys
  obtain ⟨b, hb, h2⟩ := ckSupp_bind hw _ _ _ h1
  obtain ⟨c, hc, h3⟩ := ckSupp_bind hw _ _ _ h2
  obtain ⟨d, hd, h4⟩ := ckSupp_bind hw _ _ _ h3
  have hA : ∀ y ∈ a, List.length y ≤ 14563 :=
    ckSupp_mapM_forall hw _ _ _ _ _ (fun x y hy => ckSupp_pow8_len hw _ _ y hy) ha
  have hB : ∀ y ∈ b, List.length y ≤ 14563 :=
    ckSupp_mapM_forall hw _ _ _ _ _ (fun x y hy => ckSupp_pow8_len hw _ _ y hy) hb
  have hC : ∀ y ∈ c, List.length y ≤ 14563 :=
    ckSupp_mapM_forall hw _ _ _ _ _ (fun x y hy => ckSupp_pow8_len hw _ _ y hy) hc
  have hD : ∀ y ∈ d, List.length y ≤ 14563 :=
    ckSupp_mapM_forall hw _ _ _ _ _ (fun x y hy => by
      obtain ⟨z, _, hy'⟩ := ckSupp_bind hw _ _ _ hy
      exact ckSupp_pow8_len hw _ _ y hy') hd
  have he := ckSupp_ret hw _ _ h4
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

/-! ## §2. The finalizer body and `finalizeAuthFixedDsl` -/

theorem ckX_body_le (hw64 : 64 ≤ w) (S : Setup) (K : ℕ)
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
    ckX hw (finalizeAuthFixedBodyDsl S K (Γ := Γ)) ρ ≤ finCondX S K 30000 + 6 := by
  have hc := exprExtra_finCond_le hw64 S K 30000 ρ hxs hK hI hR
  unfold finalizeAuthFixedBodyDsl
  rw [ckX_ite]
  refine Nat.add_le_add hc ?_
  split_ifs
  · exact le_of_eq (ckX_sampleBool _ _)
  · rw [ckX_ite]
    have h0 : exprExtra (pqAuthEMF w) (mapExpr (asHasWonAuth (Expr.var (O := pqxdhOps) (.succ .zero :
        Var (.list (B 32) :: authStateTy :: authHybridStateTy :: .bool :: .bool :: Γ) _)))) ρ = 0 :=
      rfl
    rw [h0, Nat.zero_add]
    split_ifs
    · rw [ckX_ret]
      exact Nat.zero_le _
    · rw [ckX_ite]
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
      · exact le_of_eq (ckX_sampleBool _ _)
      · rw [ckX_ret]
        simp [boolBeq, mapExpr, exprExtra]

theorem ckX_finalize_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (S : Setup) (K : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (h : (embedTy authHybridStateTy).denote) (ρ : Env (embedCtx (.bool :: .bool :: Γ)))
    (hs : MkFinShort h) :
    ckX hw (finalizeAuthFixedDsl S K (Γ := Γ)) (.cons h ρ) ≤
      5 * (min K S.N_dh * qX) + (finCondX S K 30000 + 6) := by
  unfold finalizeAuthFixedDsl
  refine ckX_bind_ret_le hw _ _ _ rfl ?_
  refine (ckX_bind_le hw _ _ _ (B₂ := finCondX S K 30000 + 6)
    (ckX_allHonest_le hw hw192 S K (Γ := authHybridStateTy :: .bool :: .bool :: Γ) h.1 (.cons h ρ)
      hs.prin hs.spk hs.opk hs.sess) ?_).trans (le_of_eq ?_)
  · intro xs hxs
    exact ckX_body_le hw hw64 S K _
      (fun x hx => (ckSupp_allHonest_len hw S K _ _ xs hxs x hx).trans (by norm_num))
      hs.pqspk hs.initK hs.recvK
  · ring

/-! ## §3. Canonicalizer elimination -/

/-- The finish-phase query tags: `.pow8` and `.x25519Base`. -/
@[expose] def CkFinTag : pqAuthPrimIface.Tag → Prop
  | .inl .pow8 => True
  | .inl .x25519Base => True
  | _ => False

theorem canonAuthPrimC_eq_self {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (h : QueriesIn CkFinTag c) :
    canonAuthPrimC tightWidths c = c := by
  refine mapQueryComp_eq_self _ CkFinTag ?_ c h
  intro Γ g e hg
  rcases g with t0 | t0
  · cases t0 <;> first | rfl | exact hg.elim
  · exact hg.elim

theorem canonAuthPrimC_eq_self_noQ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (h : QueriesIn (fun _ => False) c) :
    canonAuthPrimC tightWidths c = c :=
  mapQueryComp_eq_self _ (fun _ => False) (fun _ _ hg => hg.elim) c h

theorem ck_finish_queriesIn (S : Setup) (b : QueryBudget) :
    QueriesIn CkFinTag (prfCk1KeyKindProgH S b).finish := by
  refine ⟨trivial, (compRename_queriesIn _ _ _).2 ⟨trivial, (compRename_queriesIn _ _ _).2 ?_⟩⟩
  simp [prfCkFinishDsl, mapComp, finalizeAuthFixedDsl, finalizeAuthFixedBodyDsl,
    allHonestEcPksAuthDslK, queryPrim, QueriesIn, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    tlAuthPrim, Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim, CkFinTag]
  exact trivial

theorem canonAuCkR_finish_eq_reSamp (S : Setup) (b : QueryBudget) (hw : 0 < w) :
    (canonAuCkR S b w hw).finish =
      reSampC (pqBaseSampFn w hw) (prfCk1KeyKindProgH S b).finish := by
  change reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths (prfCk1KeyKindProgH S b).finish) = _
  rw [canonAuthPrimC_eq_self _ (ck_finish_queriesIn S b)]

/-! ## §4. The closed finish theorem -/

theorem ck_finish_exactX_eq_inner (S : Setup) (b : QueryBudget)
    (s : CkStTy.denote) (bo : (Ty.bool : Ty pqAtomicSig).denote) :
    exactX (auCkAns w hw) (pqAuthEMF w) (pqECNatAuthPrimG w hw authAnsCap)
        (reSampC (pqBaseSampFn w hw) (prfCk1KeyKindProgH S b).finish)
        (.cons s (.cons bo .nil)) =
      exactX (auCkAns w hw) (pqAuthEMF w) (pqECNatAuthPrimG w hw authAnsCap)
        (reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw)
          (mapComp tlAuthPrim (prfCkFinishDsl S (AuthKindFuels.ofBudget S b).K_on) :
            Comp pqAtomicOps pqAuthPrimIface _ _))
        (.cons s.1.1 (.cons bo .nil)) := by
  change exactX _ _ _ (reSampC _ (shadowFstC (prfCkKindFinishC S (AuthKindFuels.ofBudget S b))))
    _ = _
  simp only [shadowFstC, prfCkKindFinishC, reSampC, reSampC_compRename]
  rw [exactX_bind_ret, exactX_compRename _ _ _ _ _ (.cons s.1 (.cons bo .nil)) _
    (fun v => by cases v <;> rfl)]
  rw [exactX_bind_ret]
  change 0 + (0 + _) = _
  rw [Nat.zero_add, Nat.zero_add]
  exact exactX_compRename _ _ _ _ _ _ _ (fun v => by cases v <;> rfl)

/-- **Closed cap-free `exactX` bound on the `canonAuCkR` finish** (all `n`, no wire cap). -/
theorem canonAuCk_finish_exactX_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget) (s : CkStTy.denote)
    (bo : (Ty.bool : Ty pqAtomicSig).denote) (hs : MkFinShort s.1.1.2.2.2.1) :
    exactX (auCkAns w (pos64 hw64)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw64) authAnsCap)
        (canonAuCkR S b w (pos64 hw64)).finish (.cons s (.cons bo .nil)) ≤
      1000000000 + 500000000 * ((AuthKindFuels.ofBudget S b).K_on *
        ((AuthKindFuels.ofBudget S b).K_on + 1)) := by
  have hw : 0 < w := by omega
  rw [canonAuCkR_finish_eq_reSamp S b hw]
  refine (Eq.le (ck_finish_exactX_eq_inner hw S b s bo)).trans ?_
  set K := (AuthKindFuels.ofBudget S b).K_on
  unfold prfCkFinishDsl
  change ckX hw (Γ := [prfCkStTy, .bool]) _ (.cons s.1.1 (.cons bo .nil)) ≤ _
  refine ckX_bind_ret_le hw _ _ _ rfl ?_
  refine ckX_bind_ret_le hw _ _ _ rfl ?_
  refine ckX_bind_ret_le hw _ _ _ rfl ?_
  refine (ckX_finalize_le hw hw64 hw192 S K s.1.1.2.2.2.1 _ hs).trans ?_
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

/-! ## §5. The init phase -/

theorem pqAuthEMF_opX_pbytesTakeK (hw64 : 64 ≤ w) (n k : ℕ+) (bs : Bytes) :
    (pqAuthEMF w).opX (.pbytesTakeK n k) bs = 38 * bs.length + 66 := by
  rw [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinDynX.pqAuthEMF_opX_of_pqMFOpB hw64 _ rfl]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight.pqEMF_opX_pbytesTakeK w n k bs

theorem ck_init_queriesIn (S : Setup) (b : QueryBudget) :
    QueriesIn (fun _ => False) (clampPhase1 (prfCk1KeyKindProgH S b).init) := by
  simp only [clampPhase1, PqCanonClampIn.needsClamp, Bool.or_self, ite_true]
  refine ⟨trivial, (compRename_queriesIn _ _ _).2 ?_⟩
  simp only [prfCk1KeyKindProgH, shadowInitC, prfCkKindInitC]
  refine ⟨⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp tlAuthPrim ?_, trivial⟩,
    trivial⟩
  simp [prfCkInitDslK, QueriesIn, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim]

theorem canonAuCkR_init_eq_reSamp (S : Setup) (b : QueryBudget) (hw : 0 < w) :
    (canonAuCkR S b w hw).init =
      reSampC (pqBaseSampFn w hw) (clampPhase1 (prfCk1KeyKindProgH S b).init) := by
  change reSampC (pqBaseSampFn w hw)
    (canonAuthPrimC tightWidths (clampPhase1 (prfCk1KeyKindProgH S b).init)) = _
  rw [canonAuthPrimC_eq_self_noQ _ (ck_init_queriesIn S b)]

theorem ckX_initDslK_le (S : Setup) (K : ℕ) (ρ : Env (embedCtx [.prod (B 32) (B 32)])) :
    ckX hw (prfCkInitDslK S K) ρ ≤ 6 + (6 + 0) := by
  unfold prfCkInitDslK
  refine ckX_bind_le hw _ _ _ (le_of_eq (ckX_sampleIndex hw _ _)) (fun _ _ => ?_)
  refine ckX_bind_le hw _ _ _ (le_of_eq (ckX_sampleBool hw _)) (fun _ _ => ?_)
  rw [ckX_ret, exprExtra_eq_zero_of_noOp _ _ rfl]

/-- `pqAuthEMF` op cost via the `pqEMF` size table, for table-covered ops. -/
theorem pqAuthEMF_opX_le_of_pqMFOpB (hw64 : 64 ≤ w) (o : _root_.ReductionDsl.AtomicPureOp)
    (ho : Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB o = true)
    (x : (pqAtomicOps.dom o).denote) {B : ℕ}
    (hB : 1377 * pqAtomicOps.cost o +
      1377 * Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w o x ≤ B) :
    (pqAuthEMF w).opX o x ≤ B := by
  rw [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinDynX.pqAuthEMF_opX_of_pqMFOpB hw64 o ho]
  exact (Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight.pqEMF_opX_of_pqMFOpB
    hw64 o ho x).trans hB

/-- The empty RO-AVL pair literal costs at most `10^6`. -/
theorem exprExtra_emptyRoBothAvlE_le (hw64 : 64 ≤ w) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    exprExtra (pqAuthEMF w) (emptyRoBothAvlE (Γ := Γ)) ρ ≤ 1000000 := by
  have hb192 := pqAuthEMF_opX_le_of_pqMFOpB hw64 (.bytesLit 192 []) rfl () (B := 300000)
    (Nat.le_of_ble_eq_true rfl)
  have hb32 := pqAuthEMF_opX_le_of_pqMFOpB hw64 (.bytesLit 32 []) rfl () (B := 60000)
    (Nat.le_of_ble_eq_true rfl)
  have hp32 := pqAuthEMF_opX_le_of_pqMFOpB hw64 (.pbytesLit 32 []) rfl () (B := 60000)
    (Nat.le_of_ble_eq_true rfl)
  simp only [emptyRoBothAvlE, emptyRoAvlE, emptyRoRootAvlE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlEmptyE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltB192E,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltDrKeyE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltPair32E,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltPbytesPair32E,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop, exprExtra,
    Expr.eval]
  omega

/-- The unclamped init core (`shadowInitC (prfCkKindInitC S b) .nil`) costs at most `1000012`. -/
theorem ck_initCore_exactX_le (hw64 : 64 ≤ w) (S : Setup) (b : QueryBudget)
    (y : (@Ty.prod pqAtomicSig (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote) :
    exactX (auCkAns w hw) (pqAuthEMF w) (pqECNatAuthPrimG w hw authAnsCap)
        (reSampC (pqBaseSampFn w hw) (prfCk1KeyKindProgH S b).init) (.cons y .nil) ≤
      12 + 1000000 := by
  simp only [prfCk1KeyKindProgH, shadowInitC, prfCkKindInitC, reSampC]
  refine (exactX_bind_le _ _ _ _ _ _ (B₁ := 12 + 1000000) (B₂ := 0) ?_ ?_).trans
    (Nat.add_zero _).le
  · refine exactX_bind_le _ _ _ _ _ _ (B₁ := 12) (B₂ := 1000000) ?_ (fun _ _ => ?_)
    · exact (ckX_initDslK_le hw S _ _).trans (by norm_num)
    · show exprExtra _ _ _ ≤ _
      simp only [Expr.v0, exprExtra, Nat.zero_add]
      exact exprExtra_emptyRoBothAvlE_le hw64 _
  · intro _ _
    exact (exprExtra_eq_zero_of_noOp _ _ rfl _).le

theorem exprExtra_clampPair_eq (hw64 : 64 ≤ w)
    (x : (@Ty.prod pqAtomicSig (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote) :
    exprExtra (pqAuthEMF w)
        (clampFixedE (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32))
          (.var .zero)) (.cons x .nil) =
      (38 * x.1.length + 66) + (38 * x.2.length + 66) := by
  simp [clampFixedE, exprExtra, pqAuthEMF_opX_pbytesTakeK hw64, Expr.eval, Env.get]

theorem ck_init_inner_le (hw64 : 64 ≤ w) (S : Setup) (b : QueryBudget)
    (x : (@Ty.prod pqAtomicSig (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote) :
    exactX (auCkAns w hw) (pqAuthEMF w) (pqECNatAuthPrimG w hw authAnsCap)
        (reSampC (pqBaseSampFn w hw) (clampPhase1 (prfCk1KeyKindProgH S b).init)) (.cons x .nil) ≤
      2000000 + 38 * (x.1.length + x.2.length) := by
  rw [reSampC_clampPhase1]
  simp only [clampPhase1, PqCanonClampIn.needsClamp, Bool.or_self, ite_true]
  rw [exactX_bind_ret, exactX_compRename _ _ _ _ _
    (.cons ((clampFixedE _ (.var .zero)).eval (.cons x .nil)) .nil) _
    (fun v => by cases v with | zero => rfl | succ v => nomatch v),
    exprExtra_clampPair_eq hw64 x]
  have h := ck_initCore_exactX_le hw hw64 S b ((clampFixedE _ (.var .zero)).eval (.cons x .nil))
  omega

/-- **Cap-free `exactX` bound on the `canonAuCkR` init**, linear in the challenger-input length
(only the `clampPhase1` `pbytesTakeK` normalizer reads the input). -/
theorem canonAuCk_init_exactX_le_len {w : ℕ} (hw64 : 64 ≤ w) (_hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget)
    (x : (@Ty.prod pqAtomicSig (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote) :
    exactX (auCkAns w (pos64 hw64)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw64) authAnsCap)
        (canonAuCkR S b w (pos64 hw64)).init (.cons x .nil) ≤
      2000000 + 38 * (x.1.length + x.2.length) := by
  have hw : 0 < w := by omega
  rw [canonAuCkR_init_eq_reSamp S b hw]
  exact ck_init_inner_le hw hw64 S b x

/-- **Closed init bound** for inputs of at most `2^20` bytes per component: `≤ 10^9`. -/
theorem canonAuCk_init_exactX_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (S : Setup) (b : QueryBudget)
    (x : (@Ty.prod pqAtomicSig (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote)
    (hx : x.1.length ≤ 1048576 ∧ x.2.length ≤ 1048576) :
    exactX (auCkAns w (pos64 hw64)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw64) authAnsCap)
        (canonAuCkR S b w (pos64 hw64)).init (.cons x .nil) ≤ 1000000000 := by
  have h := canonAuCk_init_exactX_le_len hw64 hw192 S b x
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose
