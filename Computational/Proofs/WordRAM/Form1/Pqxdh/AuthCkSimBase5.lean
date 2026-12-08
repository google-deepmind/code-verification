/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach

/-!
# Canonical `Auth.ck` Guarded Short-Domain Transfer & `compQFit` Helpers (`AuthCkSimBase5`, `#17`)

Untrusted proof module (`std3` axioms only). Transfers guarded `AuCkShortDom0` (`ShortAnsAt ∧ Ans`)
across `canonAuthPrimC` and `reSampC` (`canonAuCk_shortDom_transfer`) and provides reusable
`compQFit` / `valCk_mono_lq` lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty anyML consumeFirstML findML foldML iterM
  mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes PrimQuery)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag pqAuthPrimIface)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagLay pqAuthPrimAnsBridge
  pqAuthPrimCodLay)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_le)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange ansBridgeReSamp
  canonAuthPTagQuery canonAuthPrimC mapQueryComp tightWidths widenAeadDom widenPBE_eval
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthPTagQuery_gsupp_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_coins_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compQFit_reSampC_iff
  mem_gsupp_bind_iff mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (shortAnsAt_wireSec_iff_layEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0 BLen LN TyCk ValCk
  auCkRawAns auCkTightCapG auCkTightCapG_canon_eq auCkTightRawAns tyCkRel_eq valCkShift_rel)

section PhaseClosers

set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

/-! ## §1. Guarded `compQFit` + `gsupp` Transfer Across `mapQueryComp` & `AuCkShortDom0` -/

theorem compQFit_mapQueryComp_guarded {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (U : I.Tag → Prop) (A A' : AnsPred I)
    (Q Q' : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hqLeaf : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), U g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ), Q g (e.eval ρ) →
        gsupp I A' (wireEval (fQ g e) ρ) ⊆ gsupp I A (wireEval (.query g e) ρ) ∧
        compQFit A' Q' (fQ g e) ρ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn U c → ∀ (ρ : Env Γ), compQFit A Q c ρ →
        gsupp I A' (wireEval (mapQueryComp @fQ c) ρ) ⊆ gsupp I A (wireEval c ρ) ∧
        compQFit A' Q' (mapQueryComp @fQ c) ρ := by
  intro Γ t c; induction c with
  | ret _ => intro _ _ _; exact ⟨fun _ h => h, trivial⟩
  | sample _ _ =>
      intro _ _ _
      exact ⟨fun _ h => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset h), trivial⟩
  | query g e => intro hU ρ hq; exact hqLeaf g hU e ρ hq
  | bind c k ihc ihk =>
      intro hU ρ hq
      obtain ⟨gsubC, qfC⟩ := ihc hU.1 ρ hq.1
      refine ⟨fun v hv => ?_, qfC, fun x hx => (ihk hU.2 (.cons x ρ) (hq.2 x (gsubC hx))).2⟩
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      have hx0 := gsubC hx
      exact (mem_gsupp_bind_iff A _ _ _).mpr ⟨x, hx0, (ihk hU.2 (.cons x ρ) (hq.2 x hx0)).1 hv'⟩
  | ite b c d ihc ihd =>
      intro hU ρ hq; dsimp only [mapQueryComp, compQFit, wireEval] at hq ⊢
      split_ifs at hq ⊢ <;> [exact ihc hU.1 ρ hq; exact ihd hU.2 ρ hq]
  | caseOpt e n s ihn ihs =>
      intro hU ρ hq; dsimp only [mapQueryComp, compQFit, wireEval] at hq ⊢
      rcases hx : e.eval ρ with _ | x <;> simp only [hx] at hq ⊢
      · exact ihn hU.1 ρ hq
      · exact ihs hU.2 (.cons x ρ) hq
  | caseSum e l r ihl ihr =>
      intro hU ρ hq; dsimp only [mapQueryComp, compQFit, wireEval] at hq ⊢
      rcases hx : e.eval ρ with x | y <;> simp only [hx] at hq ⊢
      · exact ihl hU.1 (.cons x ρ) hq
      · exact ihr hU.2 (.cons y ρ) hq
  | iter n e body ihb =>
      intro hU ρ hq
      have hsub : ∀ j ≤ n,
          gsupp I A' (iterM (fun x => wireEval (mapQueryComp @fQ body) (.cons x ρ)) j (e.eval ρ)) ⊆
          gsupp I A (iterM (fun x => wireEval body (.cons x ρ)) j (e.eval ρ)) := by
        intro j; induction j with
        | zero => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
        | succ j ih =>
            intro hjn y hy; rw [iterM_succ_right] at hy ⊢
            obtain ⟨a, ha, hy'⟩ := mem_gsupp_bind hy
            have ha0 := ih (by omega) ha
            exact (mem_gsupp_bind_iff A _ _ _).mpr ⟨a, ha0, (ihb hU (.cons a ρ) (hq j (by omega) a ha0)).1 hy'⟩
      exact ⟨hsub n le_rfl,
        fun j hj a ha => (ihb hU (.cons a ρ) (hq j hj a (hsub j (Nat.le_of_lt hj) ha))).2⟩
  | findM K l p ihp =>
      intro hU ρ hq
      refine ⟨?_, fun x hx => (ihp hU (.cons x ρ) (hq x hx)).2⟩
      suffices ∀ xs, (∀ x ∈ xs, x ∈ (l.eval ρ).take K) →
          gsupp I A' (findML (fun x => wireEval (mapQueryComp @fQ p) (.cons x ρ)) xs) ⊆
          gsupp I A (findML (fun x => wireEval p (.cons x ρ)) xs) from this _ (fun _ h => h)
      intro xs; induction xs with
      | nil => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
      | cons x xs ih =>
          intro hxs y hy; dsimp only [findML] at hy ⊢
          obtain ⟨b, hb, hy'⟩ := mem_gsupp_bind hy
          have hb0 := (ihp hU (.cons x ρ) (hq x (hxs x List.mem_cons_self))).1 hb
          refine (mem_gsupp_bind_iff A _ _ _).mpr ⟨b, hb0, ?_⟩
          cases b
          · exact ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hy'
          · exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy')
  | anyM K l p ihp =>
      intro hU ρ hq
      refine ⟨?_, fun x hx => (ihp hU (.cons x ρ) (hq x hx)).2⟩
      suffices ∀ xs, (∀ x ∈ xs, x ∈ (l.eval ρ).take K) →
          gsupp I A' (anyML (fun x => wireEval (mapQueryComp @fQ p) (.cons x ρ)) xs) ⊆
          gsupp I A (anyML (fun x => wireEval p (.cons x ρ)) xs) from this _ (fun _ h => h)
      intro xs; induction xs with
      | nil => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
      | cons x xs ih =>
          intro hxs y hy; dsimp only [anyML] at hy ⊢
          obtain ⟨b, hb, hy'⟩ := mem_gsupp_bind hy
          have hb0 := (ihp hU (.cons x ρ) (hq x (hxs x List.mem_cons_self))).1 hb
          refine (mem_gsupp_bind_iff A _ _ _).mpr ⟨b, hb0, ?_⟩
          cases b
          · exact ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hy'
          · exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy')
  | mapM K l f ihf =>
      intro hU ρ hq
      refine ⟨?_, fun x hx => (ihf hU (.cons x ρ) (hq x hx)).2⟩
      suffices ∀ xs, (∀ x ∈ xs, x ∈ (l.eval ρ).take K) →
          gsupp I A' (mapML (fun x => wireEval (mapQueryComp @fQ f) (.cons x ρ)) xs) ⊆
          gsupp I A (mapML (fun x => wireEval f (.cons x ρ)) xs) from this _ (fun _ h => h)
      intro xs; induction xs with
      | nil => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
      | cons x xs ih =>
          intro hxs y hy; dsimp only [mapML] at hy ⊢
          obtain ⟨v, hv, hy'⟩ := mem_gsupp_bind hy
          obtain ⟨vs, hvs, hy''⟩ := mem_gsupp_bind hy'
          have hv0 := (ihf hU (.cons x ρ) (hq x (hxs x List.mem_cons_self))).1 hv
          have hvs0 := ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hvs
          exact (mem_gsupp_bind_iff A _ _ _).mpr ⟨v, hv0,
            (mem_gsupp_bind_iff A _ _ _).mpr ⟨vs, hvs0,
              (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy'')⟩⟩
  | consumeFirstM K l p mk ihp =>
      intro hU ρ hq
      refine ⟨?_, fun x hx => (ihp hU (.cons x ρ) (hq x hx)).2⟩
      suffices ∀ xs, (∀ x ∈ xs, x ∈ (l.eval ρ).take K) →
          gsupp I A' (consumeFirstML (fun x => wireEval (mapQueryComp @fQ p) (.cons x ρ))
            (fun x => mk.eval (.cons x ρ)) xs) ⊆
          gsupp I A (consumeFirstML (fun x => wireEval p (.cons x ρ))
            (fun x => mk.eval (.cons x ρ)) xs) from this _ (fun _ h => h)
      intro xs; induction xs with
      | nil => intro _ y hy; exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
      | cons x xs ih =>
          intro hxs y hy; dsimp only [consumeFirstML] at hy ⊢
          obtain ⟨b, hb, hy'⟩ := mem_gsupp_bind hy
          have hb0 := (ihp hU (.cons x ρ) (hq x (hxs x List.mem_cons_self))).1 hb
          refine (mem_gsupp_bind_iff A _ _ _).mpr ⟨b, hb0, ?_⟩
          cases b
          · obtain ⟨r, hr, hy''⟩ := mem_gsupp_bind hy'
            exact (mem_gsupp_bind_iff A _ _ _).mpr
              ⟨r, ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hr,
               (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy'')⟩
          · exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy')
  | foldM K l z f ihf =>
      intro hU ρ hq
      have hsub : ∀ j ≤ K,
          gsupp I A' (foldML (fun x acc => wireEval (mapQueryComp @fQ f) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) ⊆
          gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) := by
        intro j; induction j with
        | zero =>
            intro _ y hy; simp only [List.take_zero, foldML] at hy ⊢
            exact (mem_gsupp_pure_iff A).mpr (mem_gsupp_pure hy)
        | succ j ih =>
            intro hjK y hy
            rcases hget : (l.eval ρ)[j]? with _ | x
            · rw [List.take_add_one, hget, Option.toList, List.append_nil] at hy ⊢; exact ih (by omega) hy
            · rw [List.take_add_one, hget, Option.toList, foldML_append_single] at hy ⊢
              obtain ⟨acc, hacc, hy'⟩ := mem_gsupp_bind hy
              have hacc0 := ih (by omega) hacc
              exact (mem_gsupp_bind_iff A _ _ _).mpr ⟨acc, hacc0,
                (ihf hU (.cons x (.cons acc ρ)) (hq j (by omega) x hget acc hacc0)).1 hy'⟩
      exact ⟨hsub K le_rfl,
        fun j hj x hx acc ha =>
          (ihf hU (.cons x (.cons acc ρ)) (hq j hj x hx acc (hsub j (Nat.le_of_lt hj) ha))).2⟩

private theorem gsupp_wireEval_query_sub {Γ : List (Ty pqAtomicSig)}
    {A₁ A₂ : AnsPred pqAuthPrimIface} (g' : AuthPTag) (e' : Expr pqAtomicOps Γ g'.dom) (ρ' : Env Γ)
    (h : ∀ z, A₁ g' (e'.eval ρ') z → A₂ g' (e'.eval ρ') z) :
    gsupp pqAuthPrimIface A₁ (wireEval (Comp.query (I := pqAuthPrimIface) g' e') ρ') ⊆
      gsupp pqAuthPrimIface A₂ (wireEval (Comp.query (I := pqAuthPrimIface) g' e') ρ') :=
  fun z hz =>
    mem_gsupp_query (I := pqAuthPrimIface) A₂ g' (e'.eval ρ') z
      (h z (gsupp_query_inr_subset (I := pqAuthPrimIface) A₁ g' (e'.eval ρ') hz))

theorem canonAuCk_shortDom_transfer {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange tightWidths) c)
    (ρ : Env Γ) (hq : compQFit auCkTightRawAns AuCkShortDom0 c ρ) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    compQFit
      (fun g x y =>
        ShortAnsAt (wireSpec (kiPrJ w hw0))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
          nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
            (auAuthPrimCapG authAnsCap) g x y)
      AuCkShortDom0 (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) ρ := by
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let A_raw : AnsPred pqAuthPrimIface := fun g x y =>
    (layEnc sEnc (authPTagLay g) y).length ≤ pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ g x) ∧
    auCkRawAns g x y
  have hiff : ∀ g x y,
      (ShortAnsAt (wireSpec (kiPrJ w hw0))
          (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
        nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
          (auAuthPrimCapG authAnsCap) g x y) ↔ A_raw g x y := by
    intro g x y
    have hs := shortAnsAt_wireSec_iff_layEnc (kiPrWS w hw0)
      (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
      (fun _ _ _ => rfl) (fun _ _ => rfl) pqPrimAnsBudget g x y
    exact and_congr hs Iff.rfl
  have hEq : (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0))
      (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0))
        (auAuthPrimCapG authAnsCap) g x y) = A_raw :=
    funext fun g => funext fun x => funext fun y => propext (hiff g x y)
  refine hEq.symm ▸ (compQFit_reSampC_iff (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0)
    A_raw AuCkShortDom0 (canonAuthPrimC tightWidths c) ρ).mpr ?_
  refine (compQFit_mapQueryComp_guarded
    (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (AuthPTagInRange tightWidths) auCkTightRawAns A_raw AuCkShortDom0 AuCkShortDom0
    (fun g hg e ρ' hdom => ⟨?_, ?_⟩) c hR ρ hq).2
  · intro y hy
    have hsub : gsupp pqAuthPrimIface A_raw
        (wireEval (canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ') ⊆
        gsupp pqAuthPrimIface auCkTightRawAns
        (wireEval (canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ') := by
      rcases g with pt | ft
      · cases pt <;>
        { dsimp only [canonAuthPTagQuery]
          exact gsupp_wireEval_query_sub _ _ _ fun _ h => h.2 }
      · cases ft with
        | spqrInitSend p c =>
            have hbud : ∀ (x0 : Bytes × Bytes), x0.1.length ≤ 32 ∧ x0.2.length ≤ 32 → ∀ z,
                A_raw (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC)) x0 z →
                auCkTightRawAns (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC)) x0 z := by
              intro x0 ⟨hk, hr⟩ z ⟨hz1, _⟩
              have h14 : (BitCodec.encode (14 : ℕ)).length ≤ 12 := by
                have h1 := encode_nat_len_le 14
                have h2 : Nat.log 2 (14 + 1) < 5 := Nat.log_lt_of_lt_pow (by decide) (by decide)
                omega
              have hqe : (BitCodec.encode (PrimQuery.spqrInitSend x0.1 x0.2)).length ≤ 600 := by
                change (BitCodec.encode (14 : ℕ) ++ BitCodec.encode x0.1 ++
                  BitCodec.encode x0.2).length ≤ 600
                rw [List.length_append, List.length_append, bytes_encode_length, bytes_encode_length]
                omega
              dsimp only [A_raw, authPTagLay, pqAuthPrimCodLay, auCkTightRawAns, nativeAnsAG,
                auCkTightCapG, pqPrimAnsBudget, pqAuthPrimAnsBridge, AuthPTag.enc,
                FirstMsgPTag.enc] at hz1 ⊢
              omega
            dsimp only [canonAuthPTagQuery]
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h
              dsimp only
              exact gsupp_wireEval_query_sub _ _ _ (hbud (e.eval ρ') hdom)
            · intro z hz; obtain ⟨z0, hz0, hz1⟩ := mem_gsupp_bind hz
              exact (mem_gsupp_bind_iff auCkTightRawAns _ _ _).mpr
                ⟨z0, gsupp_wireEval_query_sub _ _ _ (hbud (e.eval ρ') hdom) hz0,
                 (mem_gsupp_pure_iff auCkTightRawAns).mpr (mem_gsupp_pure hz1)⟩
        | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
            dsimp only [canonAuthPTagQuery]
            exact gsupp_wireEval_query_sub _ _ _ fun _ h => h.2
        | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
            dsimp only [canonAuthPTagQuery]
            split_ifs
            · subst_vars
              exact gsupp_wireEval_query_sub _ _ _ fun _ h => h.2
            · intro z hz; obtain ⟨z0, hz0, hz1⟩ := mem_gsupp_bind hz
              exact (mem_gsupp_bind_iff auCkTightRawAns _ _ _).mpr
                ⟨z0, gsupp_wireEval_query_sub _ _ _ (fun _ h => h.2) hz0,
                 (mem_gsupp_pure_iff auCkTightRawAns).mpr (mem_gsupp_pure hz1)⟩
    exact canonAuthPTagQuery_gsupp_raw pqAuthPrimAnsBridge tightWidths auCkTightCapG id
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      (fun t' e' ρ'' z hz => gsupp_query_inr_subset auCkTightRawAns t' _ hz)
      (fun t' e' ρ'' z hz => mem_gsupp_query auCkTightRawAns t' _ z hz)
      (fun t' => le_of_eq (auCkTightCapG_canon_eq tightWidths t')) g hg e ρ' (hsub hy)
  · rcases g with pt | ft
    · cases pt <;> trivial
    · cases ft with
      | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => trivial
      | spqrInitSend p c =>
          dsimp only [canonAuthPTagQuery]; split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; exact hdom
          · exact ⟨hdom, fun _ _ => trivial⟩
      | spqrInitRecv p c =>
          have hev : (widenSpqrRecvDom c tightWidths.spqrRecvC e).eval ρ' = e.eval ρ' := by
            unfold widenSpqrRecvDom; split_ifs with h; · cases h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.2]
          dsimp only [canonAuthPTagQuery]; split_ifs with hp
          · subst hp; change AuCkShortDom0 (.inr (.spqrInitRecv _ _)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩; change AuCkShortDom0 (.inr (.spqrInitRecv _ _)) _; rwa [hev]
      | aeadEnc a m c =>
          have hev : (widenAeadDom a m tightWidths.encA tightWidths.encM e).eval ρ' = e.eval ρ' := by
            unfold widenAeadDom; split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2.1]
          dsimp only [canonAuthPTagQuery]; split_ifs with hc
          · subst hc; change AuCkShortDom0 (.inr (.aeadEnc _ _ _)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩; change AuCkShortDom0 (.inr (.aeadEnc _ _ _)) _; rwa [hev]
      | aeadDec a c m =>
          have hev : (widenAeadDom a c tightWidths.decA tightWidths.decC e).eval ρ' = e.eval ρ' := by
            unfold widenAeadDom; split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2.1]
          dsimp only [canonAuthPTagQuery]; split_ifs with hm
          · subst hm; change AuCkShortDom0 (.inr (.aeadDec _ _ _)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩; change AuCkShortDom0 (.inr (.aeadDec _ _ _)) _; rwa [hev]


@[expose] def noQueriesB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noQueriesB c && noQueriesB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQueriesB b

theorem compQFit_of_noQueriesB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      noQueriesB c = true → ∀ ρ : Env Γ, compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ρ => by
      simp only [noQueriesB, Bool.and_eq_true] at h
      exact ⟨compQFit_of_noQueriesB A Q c h.1 ρ,
        fun x _ => compQFit_of_noQueriesB A Q k h.2 (.cons x ρ)⟩
  | _, _, .ite b c d, h, ρ => by
      simp only [noQueriesB, Bool.and_eq_true] at h; dsimp only [compQFit]
      split_ifs <;> [exact compQFit_of_noQueriesB A Q c h.1 ρ; exact compQFit_of_noQueriesB A Q d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [noQueriesB, Bool.and_eq_true] at h; dsimp only [compQFit]
      rcases e.eval ρ with _ | x
      · exact compQFit_of_noQueriesB A Q n h.1 ρ
      · exact compQFit_of_noQueriesB A Q s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [noQueriesB, Bool.and_eq_true] at h; dsimp only [compQFit]
      rcases e.eval ρ with x | y
      · exact compQFit_of_noQueriesB A Q l h.1 (.cons x ρ)
      · exact compQFit_of_noQueriesB A Q r h.2 (.cons y ρ)
  | _, _, .iter _ _ b, h, ρ => fun _ _ a _ => compQFit_of_noQueriesB A Q b h (.cons a ρ)
  | _, _, .findM _ _ b, h, ρ | _, _, .anyM _ _ b, h, ρ | _, _, .mapM _ _ b, h, ρ
  | _, _, .consumeFirstM _ _ b _, h, ρ => fun x _ => compQFit_of_noQueriesB A Q b h (.cons x ρ)
  | _, _, .foldM _ _ _ b, h, ρ => fun _ _ x _ acc _ =>
      compQFit_of_noQueriesB A Q b h (.cons x (.cons acc ρ))

theorem compQFit_mono_q {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) {Q Q' : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q g x → Q' g x) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      compQFit A Q c ρ → compQFit A Q' c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono_q A hQ c ρ h.1, fun x hx => compQFit_mono_q A hQ k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢ <;> [exact compQFit_mono_q A hQ c ρ h; exact compQFit_mono_q A hQ d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      rcases hx : e.eval ρ with _ | x <;> simp only [hx] at h ⊢
      · exact compQFit_mono_q A hQ n ρ h
      · exact compQFit_mono_q A hQ s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      rcases hx : e.eval ρ with x | y <;> simp only [hx] at h ⊢
      · exact compQFit_mono_q A hQ l (.cons x ρ) h
      · exact compQFit_mono_q A hQ r (.cons y ρ) h
  | _, _, .iter _ _ b, ρ, h => fun j hj a ha => compQFit_mono_q A hQ b (.cons a ρ) (h j hj a ha)
  | _, _, .findM _ _ b, ρ, h | _, _, .anyM _ _ b, ρ, h | _, _, .mapM _ _ b, ρ, h
  | _, _, .consumeFirstM _ _ b _, ρ, h => fun x hx => compQFit_mono_q A hQ b (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ b, ρ, h => fun j hj x hx acc ha =>
      compQFit_mono_q A hQ b (.cons x (.cons acc ρ)) (h j hj x hx acc ha)


private theorem blen_eval_mono_lq {L1 L2 L3 L4 Lq₁ Lq₂ : ℕ} (h : Lq₁ ≤ Lq₂) (x : BLen) :
    x.eval L1 L2 L3 L4 Lq₁ ≤ x.eval L1 L2 L3 L4 Lq₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left x.kq h) _

private theorem ln_eval_mono_lq {M0 Mst H Lq₁ Lq₂ : ℕ} (h : Lq₁ ≤ Lq₂) (l : LN) :
    l.eval M0 Mst H Lq₁ ≤ l.eval M0 Mst H Lq₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left l.klq h) _

theorem valCk_mono_lq {L1 L2 L3 L4 M0 Mst H Lq₁ Lq₂ : ℕ} (hLq : Lq₁ ≤ Lq₂)
    (t : Ty pqAtomicSig) (inv : TyCk t) {v : t.denote}
    (hv : ValCk L1 L2 L3 L4 M0 Mst H Lq₁ t inv v) :
    ValCk L1 L2 L3 L4 M0 Mst H Lq₂ t inv v :=
  valCkShift_rel (RB := Eq) (RN := Eq)
    (fun x _ hy => hy ▸ blen_eval_mono_lq hLq x)
    (fun l _ hy => hy ▸ ln_eval_mono_lq hLq l)
    t inv inv (tyCkRel_eq t inv) hv


theorem compQFit_true {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ), compQFit A (fun _ _ => True) c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun x _ => compQFit_true A k (.cons x ρ)⟩
  | _, _, .ite b c d, ρ => by
      dsimp only [compQFit]; split_ifs <;> [exact compQFit_true A c ρ; exact compQFit_true A d ρ]
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]
      rcases e.eval ρ with _ | x <;> [exact compQFit_true A n ρ; exact compQFit_true A s (.cons x ρ)]
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]
      rcases e.eval ρ with x | y <;> [exact compQFit_true A l (.cons x ρ); exact compQFit_true A r (.cons y ρ)]
  | _, _, .iter _ _ body, ρ => fun _ _ a _ => compQFit_true A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ
  | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ => fun _ _ x _ acc _ => compQFit_true A f (.cons x (.cons acc ρ))

end PhaseClosers

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5
