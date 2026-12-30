/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Two-Fuel `AuthPrfHmac` Branch Bounds

Step-cost, `.random64`-coin, primitive-query, AST-size, and byte-literal-size bounds over
`pqxdhOps` for the two-fuel `(K_on, K_ro)` `AuthPrfHmac` arms `intSendPrepKC`, `hmSendKC`,
`hmSchedPrepKC`, `hmSchedKC`, `hmRecvTailKC`, and `hmRecvKC`, proved via `PqAstSpecs` and
`auto_ast` with compositional `astCompW`/`astCompM` caching.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHm

open _root_.SignalPqxdh (Setup authMaxMsgLen authMaxWireLen)
open _root_.ReductionDsl (Ty Var Expr Comp bits bits_mono bits_mul)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (sampR64W compLitSize exprLitSize)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqPrimIface PSamp B primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT RSH Ext sendQTy recvQTy sessionIdTy authMkSaltCacheTy
  authHybridStateTy authHybridStateFixedTy authStateTy
  v letV bindV caseOptV eLet eLet2 eCaseOpt eCaseSum eFind
  natEq natLt isSomeE findHonestC isAdvRegC koskSenderOkC hkdfRoC rootRoC
  sidEq_cost cost_letC cost_samplePrim cost_queryPrim cost_bytesLen cost_bytesBeq cost_boolOr
  queries_letC bits_0)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (defaultMsgKeysE)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  muStTy schedPrepArgsTy schedArgsTy hmRecvDataTy
  muKeyIdTy encContTy schedOutTy schedFinArgsTy muKeys muChal muPend muBad muMk
  muKeyIdEq initKeyIdE hmKeyIdC encPostC hmEncPreIdC hmForgeIdC
  hmRecvPrepC forgeRetIdC hmSchedFinC finErasedE
  cost_widenB_ct cost_natLe etmBodyE_cost etmTagE_cost macInputE_cost bits_24)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (
  intSendPrepKC hmSendKC hmSchedPrepKC hmSchedKC hmRecvTailKC hmRecvKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  dslCostSpec dslSizeSpec litSpec
  comp_cost_eq_astW comp_queries_eq_astW comp_size_eq_astM comp_lit_le_astM
  expr_cost_eq_astW expr_size_eq_astM expr_lit_eq_astM)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (
  astCompW astCompM astExprW astExprM sqWeightSpec)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## §1. Compositional 5-Metric `auto_ast` Bundle (`Hm5Ast`) & Bit Helper -/

/-- Helper lemma bounding `bits (4 * min K n) ≤ bits K + 3` for `auto_ast` size goals, shared
with `AuthCoreKBranchCostHmH`. -/
theorem bits_four_min_le (K n : ℕ) : bits (4 * min K n) ≤ bits K + 3 := by
  have h1 : bits (min K n) ≤ bits K := bits_mono (Nat.min_le_left _ _)
  have h2 := bits_mul 4 (min K n)
  have h4 : bits 4 = 3 := by decide
  omega

private structure Hm5Ast {Γ : List PT} {r : PT} (c : Comp pqxdhOps pqPrimIface Γ r)
    (C R Q Z L : ℕ) : Prop where
  cost_ast : astCompW (dslCostSpec pqPrimIface) c ≤ C
  r64_ast : astCompW (sqWeightSpec pqPrimIface (sampR64W (I := pqPrimIface) rfl) (fun _ => 0)) c ≤ R
  queries_ast : astCompW (sqWeightSpec pqPrimIface samplerZeroQueryWeight primIfacePrimQueryWeight) c ≤ Q
  size_ast : astCompM (dslSizeSpec pqPrimIface) c ≤ Z
  lit_ast : astCompM (litSpec pqPrimIface) c ≤ L

private theorem Hm5Ast.cost {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) : c.cost ≤ C :=
  (comp_cost_eq_astW c).le.trans h.cost_ast

private theorem Hm5Ast.r64 {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) :
    c.queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) ≤ R :=
  (comp_queries_eq_astW (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) c).le.trans h.r64_ast

private theorem Hm5Ast.queries {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) :
    c.queries primIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q :=
  (comp_queries_eq_astW primIfacePrimQueryWeight samplerZeroQueryWeight c).le.trans h.queries_ast

private theorem Hm5Ast.size {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) : c.size ≤ Z :=
  (comp_size_eq_astM c).le.trans h.size_ast

private theorem Hm5Ast.litSize {Γ : List PT} {r : PT} {c : Comp pqxdhOps pqPrimIface Γ r}
    {C R Q Z L : ℕ} (h : Hm5Ast c C R Q Z L) : compLitSize c ≤ L :=
  (comp_lit_le_astM c).trans h.lit_ast

/-! ## §2. Legacy Exported Helpers (`brHm_*`) -/

theorem brHm_defaultMsgKeysE_litSize {Γ : List PT} :
    exprLitSize (defaultMsgKeysE (Γ := Γ)) = 0 := by
  rw [expr_lit_eq_astM pqPrimIface]
  auto_ast

theorem brHm_queries_authPrf_letC {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqSig T} {Γ : List PT} {a b : PT}
    (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps I (a :: Γ) b)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k).queries w ws =
      k.queries w ws := by
  simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.queries]

theorem brHm_findHonestC_r64 (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestC S K st ik).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brHm_isAdvRegC_r64 (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (isAdvRegC K st pk).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brHm_hkdfRoC_r64 (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 :=
  PqAstSpecs.hkdfRoC_r64_eq K st sec

theorem brHm_rootRoC_r64 (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 :=
  PqAstSpecs.rootRoC_r64_eq K st rk dh

theorem brHm_muKeyIdEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ muKeyIdTy) :
    (muKeyIdEq a b).cost = a.cost + b.cost + 55 := by
  simp only [muKeyIdEq, eLet2, eLet, eCaseSum, sidEq_cost, natEq, v, Expr.cost]
  omega

theorem brHm_initKeyIdE_cost (S : Setup) {Γ : List PT} (sid : Expr pqxdhOps Γ sessionIdTy) :
    (initKeyIdE S sid).cost = sid.cost + 7 := by
  simp only [initKeyIdE, eCaseSum, v, Expr.cost, bits_0]
  omega

theorem brHm_hmKeyIdC_cost (K : ℕ) {Δ : List PT} (a : Expr pqxdhOps Δ (.prod muKeyIdTy muStTy)) :
    (hmKeyIdC K a).cost = a.cost + 127 + K * 59 := by
  simp only [hmKeyIdC, letV, caseOptV, bindV, eFind, brHm_muKeyIdEq_cost,
    muKeys, muChal, muPend, muBad, muMk, cost_letC, cost_samplePrim,
    PSamp.cost, PSamp.ty, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Comp.cost, Expr.cost,
    PNat.val_ofNat]
  omega

theorem brHm_hmEncPreIdC_cost (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreIdC K a).cost = a.cost + 37296 + K * 118 := by
  have hMsg : (authMaxMsgLen : Nat) = 4096 := rfl
  simp only [hMsg, hmEncPreIdC, letV, caseOptV, bindV, eFind, brHm_muKeyIdEq_cost, natEq, natLt,
    brHm_hmKeyIdC_cost, muKeys, muChal, muPend, muBad, muMk,
    cost_letC, cost_samplePrim, cost_queryPrim, cost_widenB_ct,
    PSamp.cost, PSamp.ty, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Comp.cost, Expr.cost,
    PNat.val_ofNat]
  omega

theorem brHm_hmForgeIdC_cost (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))) :
    (hmForgeIdC K a).cost = a.cost + 291310 + K * 177 := by
  have hWire : (authMaxWireLen : Nat) = 8192 := rfl
  have hB8192 : bits 8192 = 14 := by decide
  simp only [hWire, hB8192, hmForgeIdC, letV, bindV, eCaseOpt, eFind, brHm_muKeyIdEq_cost,
    cost_natLe, isSomeE, brHm_hmKeyIdC_cost, macInputE_cost, etmBodyE_cost, etmTagE_cost,
    muKeys, muChal, muPend, muBad, muMk, cost_letC, cost_queryPrim, cost_bytesBeq, cost_bytesLen,
    cost_boolOr, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Comp.cost, Expr.cost, PNat.val_ofNat,
    bits_24]
  omega

theorem brHm_hmKeyIdC_r64 (K : ℕ) {Δ : List PT} (a : Expr pqxdhOps Δ (.prod muKeyIdTy muStTy)) :
    (hmKeyIdC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brHm_encPostC_r64 (K : ℕ) {Δ : List PT} (a : Expr pqxdhOps Δ (.prod encContTy (B 32))) :
    (encPostC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brHm_hmEncPreIdC_r64 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreIdC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brHm_hmForgeIdC_r64 (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))) :
    (hmForgeIdC K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brHm_forgeRetIdC_r64 (K : ℕ) {Γ₁ Δ : List PT}
    (fc : Var Γ₁ (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy)))) [Ext Γ₁ Δ]
    (idx : Expr pqxdhOps Δ muKeyIdTy) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy) :
    (forgeRetIdC K fc idx cache').queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brHm_koskSenderOkC_r64 (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkC S K st ik).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 := by
  rw [comp_queries_eq_astW]
  auto_ast

theorem brHm_letV_queries_le {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M : ℕ}
    (hk : (k .zero).queries (fun _ => 1) (fun _ => 0) ≤ M) :
    (letV e k).queries (fun _ => 1) (fun _ => 0) ≤ M := by
  simpa only [letV, queries_letC] using hk

theorem brHm_bindV_queries_le {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps pqPrimIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M₁ M₂ : ℕ}
    (hm : m.queries (fun _ => 1) (fun _ => 0) ≤ M₁)
    (hk : (k .zero).queries (fun _ => 1) (fun _ => 0) ≤ M₂) :
    (bindV m k).queries (fun _ => 1) (fun _ => 0) ≤ M₁ + M₂ := by
  simp only [bindV, Comp.queries]
  omega

theorem brHm_caseOptV_queries_le {Γ : List PT} {τ₁ τ₂ : PT}
    (o : Expr pqxdhOps Γ (.opt τ₁)) (kn : Comp pqxdhOps pqPrimIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M₁ M₂ : ℕ}
    (hn : kn.queries (fun _ => 1) (fun _ => 0) ≤ M₁)
    (hs : (ks .zero).queries (fun _ => 1) (fun _ => 0) ≤ M₂) :
    (caseOptV o kn ks).queries (fun _ => 1) (fun _ => 0) ≤ max M₁ M₂ := by
  simp only [caseOptV, Comp.queries]
  omega

theorem brHm_letV_size_le {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M : ℕ}
    (hk : (k .zero).size ≤ M) : (letV e k).size ≤ e.size + M + 2 := by
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.size]
  omega

theorem brHm_bindV_size_le {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps pqPrimIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M₁ M₂ : ℕ}
    (hm : m.size ≤ M₁) (hk : (k .zero).size ≤ M₂) : (bindV m k).size ≤ M₁ + M₂ + 1 := by
  simp only [bindV, Comp.size]
  omega

theorem brHm_caseOptV_size_le {Γ : List PT} {τ₁ τ₂ : PT}
    (o : Expr pqxdhOps Γ (.opt τ₁)) (kn : Comp pqxdhOps pqPrimIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M₁ M₂ : ℕ}
    (hn : kn.size ≤ M₁) (hs : (ks .zero).size ≤ M₂) :
    (caseOptV o kn ks).size ≤ o.size + M₁ + M₂ + 1 := by
  simp only [caseOptV, Comp.size]
  omega

theorem brHm_letV_litSize_le {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M : ℕ}
    (hk : compLitSize (k .zero) ≤ M) : compLitSize (letV e k) ≤ exprLitSize e + M := by
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, compLitSize]
  omega

theorem brHm_bindV_litSize_le {Γ : List PT} {τ₁ τ₂ : PT}
    (m : Comp pqxdhOps pqPrimIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M₁ M₂ : ℕ}
    (hm : compLitSize m ≤ M₁) (hk : compLitSize (k .zero) ≤ M₂) :
    compLitSize (bindV m k) ≤ M₁ + M₂ := by
  simp only [bindV, compLitSize]
  omega

theorem brHm_caseOptV_litSize_le {Γ : List PT} {τ₁ τ₂ : PT}
    (o : Expr pqxdhOps Γ (.opt τ₁)) (kn : Comp pqxdhOps pqPrimIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₂) {M₁ M₂ : ℕ}
    (hn : compLitSize kn ≤ M₁) (hs : compLitSize (ks .zero) ≤ M₂) :
    compLitSize (caseOptV o kn ks) ≤ exprLitSize o + M₁ + M₂ := by
  simp only [caseOptV, compLitSize]
  omega

private theorem brHm_hmSchedFinC_ast (S : Setup) (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedFinArgsTy) :
    Hm5Ast (hmSchedFinC S K a)
      (astExprW (dslCostSpec pqPrimIface) a + 351000 + K * 900) 0 2
      (astExprM (dslSizeSpec pqPrimIface) a + 4500 + 17 * bits K)
      (astExprM (litSpec pqPrimIface) a + 500) :=
  ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem brHm_hmSchedFinC_cost_le (S : Setup) (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedFinArgsTy) :
    (hmSchedFinC S K a).cost ≤ a.cost + 351000 + K * 900 := by
  rw [expr_cost_eq_astW pqPrimIface a]
  exact (brHm_hmSchedFinC_ast S K a).cost

theorem brHm_hmSchedFinC_r64 (S : Setup) (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedFinArgsTy) :
    (hmSchedFinC S K a).queries (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 :=
  Nat.eq_zero_of_le_zero (brHm_hmSchedFinC_ast S K a).r64

theorem brHm_hmSchedFinC_queries_le (S : Setup) (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedFinArgsTy) :
    (hmSchedFinC S K a).queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  (brHm_hmSchedFinC_ast S K a).queries

theorem brHm_hmSchedFinC_size_le (S : Setup) (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedFinArgsTy) :
    (hmSchedFinC S K a).size ≤ a.size + 4500 + 17 * bits K := by
  rw [expr_size_eq_astM pqPrimIface a]
  exact (brHm_hmSchedFinC_ast S K a).size

theorem brHm_hmSchedFinC_litSize_le (S : Setup) (K : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedFinArgsTy) :
    compLitSize (hmSchedFinC S K a) ≤ exprLitSize a + 500 := by
  rw [expr_lit_eq_astM pqPrimIface a]
  exact (brHm_hmSchedFinC_ast S K a).litSize

theorem brHm_finErasedE_size_le (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ : List PT}
    (kjo : Var Γ₁ (.prod .nat (.prod .nat .nat)))
    (usedT' : Var Γ₂ (.list (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32
      (.prod _root_.SignalPqxdh.LegacyCosted.U32 (B 32))))))
    (sndHon : Var Γ₃ .bool) (hstDec : Var Γ₄ authHybridStateTy) (res? : Var Γ₅ schedOutTy)
    [Ext Γ₁ Γ] [Ext Γ₂ Γ] [Ext Γ₃ Γ] [Ext Γ₄ Γ] [Ext Γ₅ Γ] :
    (finErasedE K opk (Γ := Γ) kjo usedT' sndHon hstDec res?).size ≤ 400 + 2 * bits K := by
  rw [expr_size_eq_astM pqPrimIface]
  auto_ast

theorem brHm_finErasedE_litSize_eq (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ : List PT}
    (kjo : Var Γ₁ (.prod .nat (.prod .nat .nat)))
    (usedT' : Var Γ₂ (.list (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32
      (.prod _root_.SignalPqxdh.LegacyCosted.U32 (B 32))))))
    (sndHon : Var Γ₃ .bool) (hstDec : Var Γ₄ authHybridStateTy) (res? : Var Γ₅ schedOutTy)
    [Ext Γ₁ Γ] [Ext Γ₂ Γ] [Ext Γ₃ Γ] [Ext Γ₄ Γ] [Ext Γ₅ Γ] :
    exprLitSize (finErasedE K opk (Γ := Γ) kjo usedT' sndHon hstDec res?) = 0 := by
  rw [expr_lit_eq_astM pqPrimIface]
  auto_ast

theorem brHm_letV_finErasedE_size_le (K : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (kjo : Var Γ₁ (.prod .nat (.prod .nat .nat)))
    (usedT' : Var Γ₂ (.list (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32
      (.prod _root_.SignalPqxdh.LegacyCosted.U32 (B 32))))))
    (sndHon : Var Γ₃ .bool) (hstDec : Var Γ₄ authHybridStateTy) (res? : Var Γ₅ schedOutTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    {τ : PT} (k : Var (RSH :: Δ) RSH → Comp pqxdhOps pqPrimIface (RSH :: Δ) τ)
    {M : ℕ} (hk : (k .zero).size ≤ M) :
    (letV (finErasedE K opk (Γ := Δ) kjo usedT' sndHon hstDec res?) k).size ≤
      402 + 2 * bits K + M := by
  have h1 := brHm_letV_size_le (finErasedE K opk (Γ := Δ) kjo usedT' sndHon hstDec res?) k hk
  have h2 := brHm_finErasedE_size_le K opk (Γ := Δ) kjo usedT' sndHon hstDec res?
  omega

private theorem brHm_hmRecvPrepC_ast (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Hm5Ast (hmRecvPrepC S K opk fhst x : Comp pqxdhOps pqPrimIface Δ (.opt hmRecvDataTy))
      (7000 + K * 300 + min K S.N_dh * 420) 0 (8 + 4 * min K S.N_dh)
      (4500 + 12 * bits K) 500 := by
  have _ : bits (min K S.N_dh) ≤ bits K := bits_mono (Nat.min_le_left _ _)
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem brHm_hmRecvPrepC_cost_le (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (hmRecvPrepC S K opk fhst x : Comp pqxdhOps pqPrimIface Δ (.opt hmRecvDataTy)).cost ≤
      7000 + K * 300 + min K S.N_dh * 420 :=
  (brHm_hmRecvPrepC_ast S K opk fhst x).cost

theorem brHm_hmRecvPrepC_r64 (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (hmRecvPrepC S K opk fhst x : Comp pqxdhOps pqPrimIface Δ (.opt hmRecvDataTy)).queries
      (fun _ => 0) (sampR64W (I := pqPrimIface) rfl) = 0 :=
  Nat.eq_zero_of_le_zero (brHm_hmRecvPrepC_ast S K opk fhst x).r64

theorem brHm_hmRecvPrepC_queries_le (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (hmRecvPrepC S K opk fhst x : Comp pqxdhOps pqPrimIface Δ (.opt hmRecvDataTy)).queries
      (fun _ => 1) (fun _ => 0) ≤ 8 + 4 * min K S.N_dh :=
  (brHm_hmRecvPrepC_ast S K opk fhst x).queries

theorem brHm_hmRecvPrepC_size_le (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (hmRecvPrepC S K opk fhst x : Comp pqxdhOps pqPrimIface Δ (.opt hmRecvDataTy)).size ≤
      4500 + 12 * bits K :=
  (brHm_hmRecvPrepC_ast S K opk fhst x).size

theorem brHm_hmRecvPrepC_litSize_le (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (hmRecvPrepC S K opk fhst x : Comp pqxdhOps pqPrimIface Δ (.opt hmRecvDataTy)) ≤
      500 :=
  (brHm_hmRecvPrepC_ast S K opk fhst x).litSize

/-! ## §3. Two-Fuel `AuthPrfHmac` Arm Bounds (`intSendPrepKC`..`hmRecvKC`) -/

private theorem intSendPrepKC_ast (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Hm5Ast (AuthCoreKArmsBase.intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x)
      (52000 + 3569 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro)
      0 (25 + 20 * min K_on S.N_dh) (12000 + 30 * bits K_on + 10 * bits K_ro) 4000 := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ := bits_four_min_le K_on S.N_dh
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem intSendPrepKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).cost ≤
      52000 + 3569 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro :=
  (intSendPrepKC_ast S K_on K_ro opk fhst x).cost

theorem intSendPrepKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 25 + 20 * min K_on S.N_dh :=
  (intSendPrepKC_ast S K_on K_ro opk fhst x).queries

theorem intSendPrepKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x).size ≤
      12000 + 30 * bits K_on + 10 * bits K_ro :=
  (intSendPrepKC_ast S K_on K_ro opk fhst x).size

theorem intSendPrepKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (fhst : Var Γ₁ authHybridStateFixedTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    compLitSize (intSendPrepKC S K_on K_ro opk (Δ := Δ) fhst x) ≤ 4000 :=
  (intSendPrepKC_ast S K_on K_ro opk fhst x).litSize

private theorem hmSendKC_ast (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Hm5Ast (AuthCoreKArmsBase.hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x)
      (106600 + 5319 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro)
      2 (30 + 20 * min K_on S.N_dh) (15000 + 40 * bits K_on + 10 * bits K_ro) 5000 := by
  rcases intSendPrepKC_ast S K_on K_ro opk (Δ := Δ) fhst x with ⟨_, _, _, _, _⟩
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmSendKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x).cost ≤
      106600 + 5319 * K_on + 1540 * min K_on S.N_dh + 531 * K_ro :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x).cost

theorem hmSendKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x).r64

theorem hmSendKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤ 30 + 20 * min K_on S.N_dh :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x).queries

theorem hmSendKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x).size ≤
      15000 + 40 * bits K_on + 10 * bits K_ro :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x).size

theorem hmSendKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    compLitSize (hmSendKC S K_on K_ro opk (Δ := Δ) jt fhst mst x) ≤ 5000 :=
  (hmSendKC_ast S K_on K_ro opk jt fhst mst x).litSize

private theorem hmSchedPrepKC_ast (S : Setup) (K_on K_ro : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedPrepArgsTy) :
    Hm5Ast (AuthCoreKArmsBase.hmSchedPrepKC S K_on K_ro a)
      (astExprW (dslCostSpec pqPrimIface) a + 9200 + 69 * K_on + 210 * min K_on S.N_dh +
        7350 * min K_on S.N_sess_tot + 531 * K_ro)
      0 (6 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (astExprM (dslSizeSpec pqPrimIface) a + 2500 + 3 * bits K_on + 3 * bits K_ro)
      (astExprM (litSpec pqPrimIface) a + 500) := by
  have _ : bits (min K_on S.N_dh) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  have _ : bits (min K_on S.N_sess_tot) ≤ bits K_on := bits_mono (Nat.min_le_left _ _)
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmSchedPrepKC_cost_le (S : Setup) (K_on K_ro : ℕ) {Δ : List (Ty pqSig)}
    (a : Expr pqxdhOps Δ schedPrepArgsTy) :
    (hmSchedPrepKC S K_on K_ro a).cost ≤
      a.cost + 9200 + 69 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot +
        531 * K_ro := by
  rw [expr_cost_eq_astW pqPrimIface a]
  exact (hmSchedPrepKC_ast S K_on K_ro a).cost

private theorem hmSchedKC_ast (S : Setup) (K_on K_ro : ℕ) {Δ : List PT}
    (a : Expr pqxdhOps Δ schedArgsTy) :
    Hm5Ast (AuthCoreKArmsBase.hmSchedKC S K_on K_ro a)
      (astExprW (dslCostSpec pqPrimIface) a + 360300 + 969 * K_on + 210 * min K_on S.N_dh +
        7350 * min K_on S.N_sess_tot + 531 * K_ro)
      0 (8 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (astExprM (dslSizeSpec pqPrimIface) a + 7200 + 20 * bits K_on + 3 * bits K_ro)
      (astExprM (litSpec pqPrimIface) a + 1100) := by
  have _ := fun {Δ'} b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') b).cost_ast
  have _ := fun {Δ'} b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') b).r64_ast
  have _ := fun {Δ'} b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') b).queries_ast
  have _ := fun {Δ'} b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') b).size_ast
  have _ := fun {Δ'} b => (hmSchedPrepKC_ast S K_on K_ro (Δ := Δ') b).lit_ast
  have _ := fun {Δ'} b => (brHm_hmSchedFinC_ast S K_on (Δ := Δ') b).cost_ast
  have _ := fun {Δ'} b => (brHm_hmSchedFinC_ast S K_on (Δ := Δ') b).r64_ast
  have _ := fun {Δ'} b => (brHm_hmSchedFinC_ast S K_on (Δ := Δ') b).queries_ast
  have _ := fun {Δ'} b => (brHm_hmSchedFinC_ast S K_on (Δ := Δ') b).size_ast
  have _ := fun {Δ'} b => (brHm_hmSchedFinC_ast S K_on (Δ := Δ') b).lit_ast
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmSchedKC_cost_le (S : Setup) (K_on K_ro : ℕ) {Δ : List (Ty pqSig)}
    (a : Expr pqxdhOps Δ schedArgsTy) :
    (hmSchedKC S K_on K_ro a).cost ≤
      a.cost + 360300 + 969 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot +
        531 * K_ro := by
  rw [expr_cost_eq_astW pqPrimIface a]
  exact (hmSchedKC_ast S K_on K_ro a).cost

private theorem hmRecvTailKC_ast (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    Hm5Ast (AuthCoreKArmsBase.hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d)
      (361200 + 1119 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro)
      0 (8 + 2 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (8000 + 22 * bits K_on + 3 * bits K_ro) 1100 := by
  have _ := fun {Δ'} b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') b).cost_ast
  have _ := fun {Δ'} b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') b).r64_ast
  have _ := fun {Δ'} b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') b).queries_ast
  have _ := fun {Δ'} b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') b).size_ast
  have _ := fun {Δ'} b => (hmSchedKC_ast S K_on K_ro (Δ := Δ') b).lit_ast
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmRecvTailKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy) (d : Var Γ₅ hmRecvDataTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] :
    (hmRecvTailKC S K_on K_ro opk (Δ := Δ) jt fhst mst x d).cost ≤
      361200 + 1119 * K_on + 210 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro :=
  (hmRecvTailKC_ast S K_on K_ro opk jt fhst mst x d).cost

private theorem hmRecvKC_ast (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Hm5Ast (AuthCoreKArmsBase.hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x)
      (368400 + 1469 * K_on + 630 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro)
      2 (30 + 10 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot)
      (16000 + 40 * bits K_on + 10 * bits K_ro) 5000 := by
  rcases brHm_hmRecvPrepC_ast S K_on opk (Δ := Δ) fhst x with ⟨_, _, _, _, _⟩
  let Δ' := hmRecvDataTy :: .opt hmRecvDataTy :: Δ
  have _ := fun (d : Var Δ' hmRecvDataTy) => (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d).cost_ast
  have _ := fun (d : Var Δ' hmRecvDataTy) => (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d).r64_ast
  have _ := fun (d : Var Δ' hmRecvDataTy) => (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d).queries_ast
  have _ := fun (d : Var Δ' hmRecvDataTy) => (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d).size_ast
  have _ := fun (d : Var Δ' hmRecvDataTy) => (hmRecvTailKC_ast S K_on K_ro opk (Δ := Δ') jt fhst mst x d).lit_ast
  exact ⟨by auto_ast, by auto_ast, by auto_ast, by auto_ast, by auto_ast⟩

theorem hmRecvKC_cost_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x).cost ≤
      368400 + 1469 * K_on + 630 * min K_on S.N_dh + 7350 * min K_on S.N_sess_tot + 531 * K_ro :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x).cost

theorem hmRecvKC_r64_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x).queries (fun _ => 0) (sampR64W rfl) ≤ 2 :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x).r64

theorem hmRecvKC_queries_prim_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x).queries
        primIfacePrimQueryWeight samplerZeroQueryWeight ≤
      30 + 10 * min K_on S.N_dh + 10 * min K_on S.N_sess_tot :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x).queries

theorem hmRecvKC_size_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x).size ≤
      16000 + 40 * bits K_on + 10 * bits K_ro :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x).size

theorem hmRecvKC_litSize_le (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy)
    (mst : Var Γ₃ muStTy) (x : Var Γ₄ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    compLitSize (hmRecvKC S K_on K_ro opk (Δ := Δ) jt fhst mst x) ≤ 5000 :=
  (hmRecvKC_ast S K_on K_ro opk jt fhst mst x).litSize

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostHm
