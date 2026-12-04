/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# `compQFit` / `AuthDomShort` canonical transfer (`AuthCanonDomShort`)

Untrusted, proof-side only (`std3` axioms only).

Bridges `compQFit` (specifically `AuthDomShort B_spqr B_pt B_ct`, parametric in `B_spqr B_pt B_ct`
and per-tag `capG : AuthPTag → ℕ`) across the **three** syntax rewrites wrapping `Auth.shcr`,
`Auth.cpa`, and `Auth.ck` arms:

1. **`reSampC (pqBaseSampFn w hw)`**: exact `compQFit` iff via `RoBothAvlReach.compQFit_reSampC_iff`
   and `pqBaseSampFn_support_eq`.
2. **`mapQueryComp fQ` / `canonAuthPrimC W`**: generic `compQFit_mapQueryComp_in` and its
   specialization `compQFit_canonAuthPrimC_authDomShort`, turning raw `compQFit` on `shcrAuth1KeyKindProgH`,
   `aeadCpa1KeyKindProgH`, and `prfCk1KeyKindProgH` directly into `compQFit` on `canonAuShcrR2`,
   `canonAuCpaR2`, and `canonAuCkR` (parametric in `B_spqr, B_pt, B_ct` and per-tag `capGc, capGa`).
3. **`canonAuthPTagQuery` `AuthDomShort` leaf**: `compQFit_canonAuthPTagQuery_authDomShort` —
   `AuthDomShort` is invariant under every width-canonicalizing rewrite (`widenSigDom`,
   `widenSpqrRecvDom`, `widenDmkDom`, `widenAeadDom`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort

open _root_.ReductionDsl (Comp Env Expr Iface Ty atomicBaseSamplers foldML iterM pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec msgKeysT pqAuthPrimIface)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shcrAuth1KeyKindProgH
  aeadCpa1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths PBT
  canonAuthPTag canonAuthPTagQuery canonAuthPrimC mapQueryComp tightWidths widenAeadDom
  widenPBE_eval widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrAH_inRange cpaH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (GsuppLeaf
  gsupp_mapQueryComp_subset_in)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2 canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2 (CanonGuardOK
  canonAuthPTagQuery_gsupp_prim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 redQueriesIn2_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG (authPrimAnsAG
  canonGuardOK_nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compQFit_reSampC_iff
  mem_gsupp_bind_iff mem_gsupp_pure_iff)

/-! ## 1. Exact support equality for `pqBaseSampFn` -/

theorem pqBaseSampFn_support_eq (w : ℕ) (hw : 0 < w)
    (s : (atomicBaseSamplers 0 Empty).Samp)
    (x : ((atomicBaseSamplers 0 Empty).sDom s).denote) :
    support (pqBaseSampFn w hw s x) = support ((atomicBaseSamplers 0 Empty).samp s x) :=
  OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s x)

/-! ## 2. Generic `compQFit` transfer across `mapQueryComp` -/

private theorem gsupp_iterM_subset {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {α : Type} (A A' : AnsPred I)
    {f₁ f₂ : α → OracleComp (unifSpec + wireSpec I) α}
    (hf : ∀ a, gsupp I A' (f₁ a) ⊆ gsupp I A (f₂ a)) :
    ∀ (n : ℕ) (a : α), gsupp I A' (iterM f₁ n a) ⊆ gsupp I A (iterM f₂ n a)
  | 0, a, y, hy => by
      simp only [iterM] at hy ⊢
      have heq := mem_gsupp_pure hy
      subst heq
      exact (mem_gsupp_pure_iff A).mpr rfl
  | n + 1, a, y, hy => by
      simp only [iterM] at hy ⊢
      obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
      exact (mem_gsupp_bind_iff A _ _ _).mpr
        ⟨x, hf a hx, gsupp_iterM_subset A A' hf n x hxy⟩

private theorem gsupp_foldML_subset {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {α β : Type} (A A' : AnsPred I)
    {f₁ f₂ : α → β → OracleComp (unifSpec + wireSpec I) β}
    (hf : ∀ x acc, gsupp I A' (f₁ x acc) ⊆ gsupp I A (f₂ x acc)) :
    ∀ (xs : List α) (b : β), gsupp I A' (foldML f₁ b xs) ⊆ gsupp I A (foldML f₂ b xs)
  | [], b, y, hy => by
      simp only [foldML] at hy ⊢
      have heq := mem_gsupp_pure hy
      subst heq
      exact (mem_gsupp_pure_iff A).mpr rfl
  | x :: xs, b, y, hy => by
      simp only [foldML] at hy ⊢
      obtain ⟨b', hb', hby⟩ := mem_gsupp_bind hy
      exact (mem_gsupp_bind_iff A _ _ _).mpr
        ⟨b', hf x b hb', gsupp_foldML_subset A A' hf xs b' hby⟩

/-- Generic `compQFit` transfer across `mapQueryComp fQ c` on tagged computations whose queries lie
in `U`. Requires: (a) per-query `GsuppLeaf A A' (.query g e) (fQ g e)` (`hqG`), and
(b) per-query `Q g (e.eval ρ) → compQFit A' Q' (fQ g e) ρ` (`hqQ`). -/
theorem compQFit_mapQueryComp_in {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (U : I.Tag → Prop) (A A' : AnsPred I)
    (Q Q' : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hqG : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), U g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)), GsuppLeaf A A' (.query g e) (fQ g e))
    (hqQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), U g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
        Q g (e.eval ρ) → compQFit A' Q' (fQ g e) ρ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn U c → ∀ (ρ : Env Γ), compQFit A Q c ρ → compQFit A' Q' (mapQueryComp @fQ c) ρ
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .sample _ _, _, _, _ => trivial
  | _, _, .query g e, hU, ρ, hq => hqQ g hU e ρ hq
  | _, _, .bind c k, hU, ρ, hq =>
      ⟨compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ c hU.1 ρ hq.1,
       fun x hx => compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ k hU.2 (.cons x ρ)
         (hq.2 x (gsupp_mapQueryComp_subset_in @fQ U A A' hqG c hU.1 ρ hx))⟩
  | _, _, .ite b c d, hU, ρ, hq => by
      dsimp only [mapQueryComp, compQFit] at hq ⊢
      split_ifs at hq ⊢ with hb
      · exact compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ c hU.1 ρ hq
      · exact compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ d hU.2 ρ hq
  | _, _, .caseOpt e n s, hU, ρ, hq => by
      dsimp only [mapQueryComp, compQFit] at hq ⊢
      cases hx : e.eval ρ <;> simp only [hx] at hq ⊢
      · exact compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ n hU.1 ρ hq
      · exact compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ s hU.2 _ hq
  | _, _, .caseSum e l r, hU, ρ, hq => by
      dsimp only [mapQueryComp, compQFit] at hq ⊢
      cases hx : e.eval ρ <;> simp only [hx] at hq ⊢
      · exact compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ l hU.1 _ hq
      · exact compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ r hU.2 _ hq
  | _, _, .iter n e body, hU, ρ, hq => fun j hj a ha =>
      compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ body hU (.cons a ρ)
        (hq j hj a (gsupp_iterM_subset A A'
          (fun x => gsupp_mapQueryComp_subset_in @fQ U A A' hqG body hU (.cons x ρ))
          j (e.eval ρ) ha))
  | _, _, .findM K l p, hU, ρ, hq => fun x hx =>
      compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ p hU (.cons x ρ) (hq x hx)
  | _, _, .anyM K l p, hU, ρ, hq => fun x hx =>
      compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ p hU (.cons x ρ) (hq x hx)
  | _, _, .mapM K l f, hU, ρ, hq => fun x hx =>
      compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ f hU (.cons x ρ) (hq x hx)
  | _, _, .consumeFirstM K l p _, hU, ρ, hq => fun x hx =>
      compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ p hU (.cons x ρ) (hq x hx)
  | _, _, .foldM K l z f, hU, ρ, hq => fun j hj x hxj acc hacc =>
      compQFit_mapQueryComp_in fQ U A A' Q Q' hqG hqQ f hU (.cons x (.cons acc ρ))
        (hq j hj x hxj acc (gsupp_foldML_subset A A'
          (fun y a => gsupp_mapQueryComp_subset_in @fQ U A A' hqG f hU (.cons y (.cons a ρ)))
          ((l.eval ρ).take j) (z.eval ρ) hacc))

/-! ## 3. Per-query `AuthDomShort` invariance under `canonAuthPTagQuery` -/

private theorem widenSpqrRecvDom_eval_eq {c M : ℕ+} (hc : c.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenAeadDom_eval_eq {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

/-- `canonAuthPTagQuery W` preserves `AuthDomShort B_spqr B_pt B_ct` on every in-range tag `t`. -/
theorem compQFit_canonAuthPTagQuery_authDomShort (W : CanonWidths) (A : AnsPred pqAuthPrimIface)
    (B_spqr B_pt B_ct : ℕ) {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ)
    (hdom : AuthDomShort B_spqr B_pt B_ct t (e.eval ρ)) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') t e) ρ := by
  rcases t with t | t
  · cases t <;> exact trivial
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact trivial
    | spqrInitSend p c =>
        simp only [canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hdom
        · exact ⟨hdom, fun _ _ => trivial⟩
    | spqrInitRecv p c =>
        simp only [canonAuthPTagQuery]
        split_ifs with hp
        · subst hp
          change (AuthDomShort B_spqr B_pt B_ct (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
            ((widenSpqrRecvDom c W.spqrRecvC e).eval ρ)
          rw [widenSpqrRecvDom_eval_eq ht.2]; exact hdom
        · refine ⟨?_, fun _ _ => trivial⟩
          change (AuthDomShort B_spqr B_pt B_ct (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
            ((widenSpqrRecvDom c W.spqrRecvC e).eval ρ)
          rw [widenSpqrRecvDom_eval_eq ht.2]; exact hdom
    | aeadEnc a m c =>
        simp only [canonAuthPTagQuery]
        split_ifs with hc
        · subst hc
          change (AuthDomShort B_spqr B_pt B_ct (.inr (.aeadEnc W.encA W.encM W.encC)))
            ((widenAeadDom a m W.encA W.encM e).eval ρ)
          rw [widenAeadDom_eval_eq ht.1 ht.2.1]; exact hdom
        · refine ⟨?_, fun _ _ => trivial⟩
          change (AuthDomShort B_spqr B_pt B_ct (.inr (.aeadEnc W.encA W.encM W.encC)))
            ((widenAeadDom a m W.encA W.encM e).eval ρ)
          rw [widenAeadDom_eval_eq ht.1 ht.2.1]; exact hdom
    | aeadDec a c m =>
        simp only [canonAuthPTagQuery]
        split_ifs with hm
        · subst hm
          change (AuthDomShort B_spqr B_pt B_ct (.inr (.aeadDec W.decA W.decC W.decM)))
            ((widenAeadDom a c W.decA W.decC e).eval ρ)
          rw [widenAeadDom_eval_eq ht.1 ht.2.1]; exact hdom
        · refine ⟨?_, fun _ _ => trivial⟩
          change (AuthDomShort B_spqr B_pt B_ct (.inr (.aeadDec W.decA W.decC W.decM)))
            ((widenAeadDom a c W.decA W.decC e).eval ρ)
          rw [widenAeadDom_eval_eq ht.1 ht.2.1]; exact hdom

/-! ## 4. Full `compQFit` transfer for `reSampC (pqBaseSampFn w hw) ∘ canonAuthPrimC W` -/

theorem compQFit_canonAuthPrimC_authDomShort (W : CanonWidths) (Ac Aa : AnsPred pqAuthPrimIface)
    (B_spqr B_pt B_ct : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hU : QueriesIn (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) c)
    (ρ : Env Γ) (hq : compQFit Aa (AuthDomShort B_spqr B_pt B_ct) c ρ) :
    compQFit Ac (AuthDomShort B_spqr B_pt B_ct) (canonAuthPrimC W c) ρ := by
  unfold canonAuthPrimC
  exact compQFit_mapQueryComp_in
    (fun g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) Aa Ac
    (AuthDomShort B_spqr B_pt B_ct) (AuthDomShort B_spqr B_pt B_ct)
    (fun g hg e => canonAuthPTagQuery_gsupp_prim W Ac Aa g hg.1 hg.2 e)
    (fun g hg e ρ' hdom =>
      compQFit_canonAuthPTagQuery_authDomShort W Ac B_spqr B_pt B_ct g hg.1 e ρ' hdom)
    c hU ρ hq

/-- Composite per-tag `nativeAnsAG` transfer through BOTH `canonAuthPrimC` and `reSampC (pqBaseSampFn w hw)`. -/
theorem compQFit_canonPrimReSamp_authDomShortG (W : CanonWidths) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange W t → capGc (canonAuthPTag W t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hR : QueriesIn (AuthPTagInRange W) c) (ρ : Env Γ)
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct) c ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (reSampC (pqBaseSampFn w hw) (canonAuthPrimC W c)) ρ :=
  (compQFit_reSampC_iff (I := pqAuthPrimIface) (pqBaseSampFn w hw) (pqBaseSampFn_support_eq w hw)
    (authPrimAnsAG capGc) (AuthDomShort B_spqr B_pt B_ct) (canonAuthPrimC W c) ρ).mpr
    (compQFit_canonAuthPrimC_authDomShort W (authPrimAnsAG capGc) (authPrimAnsAG capGa)
      B_spqr B_pt B_ct c
      (QueriesIn.mono (fun g hg => ⟨hg, canonGuardOK_nativeAnsAG W capGc capGa g (hcap g hg)⟩) c hR)
      ρ hq)

/-! ## 5. Direct phase bridges for `canonAuShcrR2`, `canonAuCpaR2`, and `canonAuCkR` -/

theorem compQFit_canonAuShcrR2_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (ρ : Env [.prod (ReductionDsl.PB 1568) (ReductionDsl.PB 3168)])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (clampIn2 (shcrAuth1KeyKindProgH S b)).init ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).init ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (clampIn2 (shcrAuth1KeyKindProgH S b)).init
    (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).init ρ hq

theorem compQFit_canonAuShcrR2_handlePre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (ρ : Env [(shcrAuth1KeyKindProgH S b).σ, (authCodec S).Q])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (shcrAuth1KeyKindProgH S b).handlePre ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).handlePre ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (shcrAuth1KeyKindProgH S b).handlePre (shcrAH_inRange S b).handlePre ρ hq

theorem compQFit_canonAuShcrR2_chDone (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (ρ : Env [(shcrAuth1KeyKindProgH S b).σ, .bool])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (shcrAuth1KeyKindProgH S b).chDone ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).chDone ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (shcrAuth1KeyKindProgH S b).chDone (shcrAH_inRange S b).chDone ρ hq

theorem compQFit_canonAuShcrR2_resume (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ)
    (ρ : Env [(shcrAuth1KeyKindProgH S b).σ, (shcrAuth1KeyKindProgH S b).π,
      .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (clampIn2 (shcrAuth1KeyKindProgH S b)).resume ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).resume ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (clampIn2 (shcrAuth1KeyKindProgH S b)).resume
    (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).resume ρ hq

theorem compQFit_canonAuShcrR2_handlePost (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (ρ : Env [(shcrAuth1KeyKindProgH S b).σ, (authCodec S).Q])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (shcrAuth1KeyKindProgH S b).handlePost ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).handlePost ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (shcrAuth1KeyKindProgH S b).handlePost (shcrAH_inRange S b).handlePost ρ hq

theorem compQFit_canonAuShcrR2_finish (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ)
    (ρ : Env [(shcrAuth1KeyKindProgH S b).σ, .bool,
      .prod (ReductionDsl.PB 32) (ReductionDsl.PB 1568)])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (clampIn2 (shcrAuth1KeyKindProgH S b)).finish ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuShcrR2 S b w hw).finish ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (clampIn2 (shcrAuth1KeyKindProgH S b)).finish
    (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).finish ρ hq

theorem compQFit_canonAuCpaR2_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (ρ : Env [.unit])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (aeadCpa1KeyKindProgH S b).init ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).init ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (aeadCpa1KeyKindProgH S b).init (cpaH_inRange S b).init ρ hq

theorem compQFit_canonAuCpaR2_handlePre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (ρ : Env [(aeadCpa1KeyKindProgH S b).σ, (authCodec S).Q])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (aeadCpa1KeyKindProgH S b).handlePre ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).handlePre ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (aeadCpa1KeyKindProgH S b).handlePre (cpaH_inRange S b).handlePre ρ hq

theorem compQFit_canonAuCpaR2_chDone (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (ρ : Env [(aeadCpa1KeyKindProgH S b).σ, .bool])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (aeadCpa1KeyKindProgH S b).chDone ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).chDone ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (aeadCpa1KeyKindProgH S b).chDone (cpaH_inRange S b).chDone ρ hq

theorem compQFit_canonAuCpaR2_resume (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ)
    (ρ : Env [(aeadCpa1KeyKindProgH S b).σ, (aeadCpa1KeyKindProgH S b).π,
      .opt (ReductionDsl.PB SignalPqxdh.authMaxWireLen)])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (aeadCpa1KeyKindProgH S b).resume ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).resume ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (aeadCpa1KeyKindProgH S b).resume (cpaH_inRange S b).resume ρ hq

theorem compQFit_canonAuCpaR2_handlePost (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ) (ρ : Env [(aeadCpa1KeyKindProgH S b).σ, (authCodec S).Q])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (aeadCpa1KeyKindProgH S b).handlePost ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).handlePost ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (aeadCpa1KeyKindProgH S b).handlePost (cpaH_inRange S b).handlePost ρ hq

theorem compQFit_canonAuCpaR2_finish (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (capGc capGa : AuthPTag → ℕ)
    (hcap : ∀ t, AuthPTagInRange tightWidths t → capGc (canonAuthPTag tightWidths t) ≤ capGa t)
    (B_spqr B_pt B_ct : ℕ)
    (ρ : Env [(aeadCpa1KeyKindProgH S b).σ, .bool,
      .opt (ReductionDsl.PB SignalPqxdh.authMaxWireLen)])
    (hq : compQFit (authPrimAnsAG capGa) (AuthDomShort B_spqr B_pt B_ct)
      (aeadCpa1KeyKindProgH S b).finish ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw)) (authPrimAnsAG capGc)
      (AuthDomShort B_spqr B_pt B_ct) (canonAuCpaR2 S b w hw).finish ρ :=
  compQFit_canonPrimReSamp_authDomShortG tightWidths hw capGc capGa hcap B_spqr B_pt B_ct
    (aeadCpa1KeyKindProgH S b).finish (cpaH_inRange S b).finish ρ hq

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
