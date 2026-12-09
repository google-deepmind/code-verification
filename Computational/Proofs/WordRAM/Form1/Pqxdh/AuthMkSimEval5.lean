/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach

/-!
# Canonical `Auth.mk` Guarded Short-Domain Transfer (`AuthMkSimEval5`, `#18`)

Untrusted proof module (`std3` axioms only). Transfers guarded `AuMkShortDom` (`ShortAnsAt ∧ Ans`)
across `canonPrfMkC` and `reSampC` (`canonAuMk_shortDom_transfer`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (PrimQuery)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag pqPrfMkIface)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfMkAnsBridge pqPrfMkToQ)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrfMkTagInRange ansBridgeReSamp
  canonAuthPTagQuery canonPrfMkC canonPrfMkQuery tightWidths widenAeadDom widenPBE_eval
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthPTagQuery_gsupp_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compQFit_reSampC_iff
  mem_gsupp_bind_iff mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfMkCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (shortAnsAt_wireSec_iff_layEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuMkShortDom AuShortPTag
  auMkRawAns auMkTightCapG auMkTightCapG_canonL auMkTightRawAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (compQFit_mapQueryComp_guarded)

section PhaseClosers

/-! ## §1. Guarded `compQFit` + `gsupp` Transfer Across `mapQueryComp` & `AuMkShortDom` -/

private theorem gsupp_mono_ans_local {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    gsupp I A₁ oa ⊆ gsupp I A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro v hv
      exact (mem_gsupp_pure_iff A₂).mpr (mem_gsupp_pure hv)
  | query_bind t mx ih =>
      intro v hv
      rcases t with n | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
          mem_support_bind_iff] at hv ⊢
        obtain ⟨u, h1, h2⟩ := hv
        exact ⟨u, h1, ih u h2⟩
      · obtain ⟨u, hu, hvu⟩ := mem_gsupp_bind hv
        exact (mem_gsupp_bind_iff A₂ _ _ _).mpr
          ⟨u, mem_gsupp_query A₂ g x u (hImp g x u (gsupp_query_inr_subset A₁ g x hu)), ih u hvu⟩

private theorem compQFit_mono_ans {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A A' : AnsPred I} (hA : ∀ g x y, A' g x y → A g x y)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q c ρ → compQFit A' Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, _, h => h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono_ans hA Q c ρ h.1,
        fun x hx => compQFit_mono_ans hA Q k (.cons x ρ)
          (h.2 x (gsupp_mono_ans_local hA (wireEval c ρ) hx))⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢ <;>
        [exact compQFit_mono_ans hA Q c ρ h; exact compQFit_mono_ans hA Q d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      rcases hx : e.eval ρ with _ | x <;> simp only [hx] at h ⊢
      · exact compQFit_mono_ans hA Q n ρ h
      · exact compQFit_mono_ans hA Q s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      rcases hx : e.eval ρ with x | y <;> simp only [hx] at h ⊢
      · exact compQFit_mono_ans hA Q l (.cons x ρ) h
      · exact compQFit_mono_ans hA Q r (.cons y ρ) h
  | _, _, .iter _ z b, ρ, h =>
      fun j hj a ha => compQFit_mono_ans hA Q b (.cons a ρ)
        (h j hj a (gsupp_mono_ans_local hA _ ha))
  | _, _, .findM _ _ b, ρ, h | _, _, .anyM _ _ b, ρ, h | _, _, .mapM _ _ b, ρ, h
  | _, _, .consumeFirstM _ _ b _, ρ, h =>
      fun x hx => compQFit_mono_ans hA Q b (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ b, ρ, h =>
      fun j hj x hx acc ha => compQFit_mono_ans hA Q b (.cons x (.cons acc ρ))
        (h j hj x hx acc (gsupp_mono_ans_local hA _ ha))

theorem canonAuMk_shortDom_transfer {w : ℕ} (hw6 : 6 ≤ w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hR : QueriesIn (PrfMkTagInRange tightWidths) c)
    (ρ : Env Γ) (hq : compQFit auMkTightRawAns AuMkShortDom c ρ) :
    let hw0 : 0 < w := by omega
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    compQFit
      (fun g x y =>
        ShortAnsAt (wireSpec (auMkJ w hw6))
          (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧
          nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
            (auPrfMkCapG authAnsCap) g x y)
      AuMkShortDom (reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths c)) ρ := by
  intro hw0
  let _ := (auMkWS w hw6).domCodec
  let _ := (auMkWS w hw6).pairCodec
  let A_raw : AnsPred pqPrfMkIface := fun g x y =>
    (layEnc sEnc (pqPrfMkAnsBridge.codLay g) y).length ≤ pqChalAnsBudget (pqPrfMkAnsBridge.toQ g x) ∧
    auMkRawAns g x y
  have hiff : ∀ g x y,
      (ShortAnsAt (wireSpec (auMkJ w hw6))
          (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧
        nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
          (auPrfMkCapG authAnsCap) g x y) ↔ A_raw g x y := by
    intro g x y
    have hs := shortAnsAt_wireSec_iff_layEnc (auMkWS w hw6)
      (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
      (fun g' _ _ => by rcases g' with _ | _ <;> rfl)
      (fun g' _ => by rcases g' with _ | _ <;> rfl)
      pqChalAnsBudget g x y
    exact and_congr hs Iff.rfl
  refine compQFit_mono_ans (I := auMkJ w hw6) (fun g x y h => (hiff g x y).mp h) AuMkShortDom _ ρ ?_
  refine (compQFit_reSampC_iff (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0)
    A_raw AuMkShortDom (canonPrfMkC tightWidths c) ρ).mpr ?_
  refine (compQFit_mapQueryComp_guarded
    (fun g e => canonPrfMkQuery tightWidths g e)
    (PrfMkTagInRange tightWidths) auMkTightRawAns A_raw AuMkShortDom AuMkShortDom
    (fun g hg e ρ' hdom => ⟨?_, ?_⟩) c hR ρ hq).2
  · intro y hy
    have qSub : ∀ (g' : pqPrfMkIface.Tag) (e' : Expr pqAtomicOps _ (pqPrfMkIface.dom g')),
        (∀ z, A_raw g' (e'.eval ρ') z → auMkTightRawAns g' (e'.eval ρ') z) →
        gsupp pqPrfMkIface A_raw (wireEval (Comp.query (I := pqPrfMkIface) g' e') ρ') ⊆
          gsupp pqPrfMkIface auMkTightRawAns (wireEval (Comp.query (I := pqPrfMkIface) g' e') ρ') := by
      intro g' e' himp z hz
      dsimp only [wireEval] at hz ⊢
      exact mem_gsupp_query (I := pqPrfMkIface) auMkTightRawAns g' (e'.eval ρ') z
        (himp z (gsupp_query_inr_subset (I := pqPrfMkIface) A_raw g' (e'.eval ρ') hz))
    have qbSub : ∀ (g' : pqPrfMkIface.Tag) (e' : Expr pqAtomicOps _ (pqPrfMkIface.dom g'))
        {tOut : Ty pqAtomicSig} (rE : Expr pqAtomicOps (pqPrfMkIface.cod g' :: _) tOut),
        (∀ z, A_raw g' (e'.eval ρ') z → auMkTightRawAns g' (e'.eval ρ') z) →
        gsupp pqPrfMkIface A_raw
            (wireEval (Comp.bind (I := pqPrfMkIface) (.query g' e') (.ret rE)) ρ') ⊆
          gsupp pqPrfMkIface auMkTightRawAns
            (wireEval (Comp.bind (I := pqPrfMkIface) (.query g' e') (.ret rE)) ρ') := by
      intro g' e' _ rE himp z hz
      obtain ⟨z0, hz0, hz1⟩ := mem_gsupp_bind hz
      exact (mem_gsupp_bind_iff auMkTightRawAns _ _ _).mpr
        ⟨z0, qSub g' e' himp hz0, (mem_gsupp_pure_iff auMkTightRawAns).mpr (mem_gsupp_pure hz1)⟩
    rcases g with (pt | ft) | s
    · have hsub : gsupp pqPrfMkIface A_raw
          (wireEval (canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e') (.inl pt) e) ρ') ⊆
          gsupp pqPrfMkIface auMkTightRawAns
          (wireEval (canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e') (.inl pt) e) ρ') := by
        cases pt <;> exact qSub _ _ (fun _ h => h.2)
      exact canonAuthPTagQuery_gsupp_raw pqPrfMkAnsBridge tightWidths auMkTightCapG Sum.inl
        (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e')
        (fun t' e' ρ'' z hz => gsupp_query_inr_subset auMkTightRawAns (.inl t') _ hz)
        (fun t' e' ρ'' z hz => mem_gsupp_query auMkTightRawAns (.inl t') _ z hz)
        (fun t' => le_of_eq (auMkTightCapG_canonL tightWidths t')) (.inl pt) hg e ρ' (hsub hy)
    · have hsub : gsupp pqPrfMkIface A_raw
          (wireEval (canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e') (.inr ft) e) ρ') ⊆
          gsupp pqPrfMkIface auMkTightRawAns
          (wireEval (canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e') (.inr ft) e) ρ') := by
        cases ft with
        | spqrInitSend p c =>
            dsimp only [canonAuthPTagQuery]
            have hbud : ∀ z,
                A_raw (.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) (e.eval ρ') z →
                auMkTightRawAns (.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC)))
                  (e.eval ρ') z := by
              intro z ⟨hz1, _⟩
              have ⟨hk, hr⟩ := hdom
              have hqe : (BitCodec.encode (PrimQuery.spqrInitSend (e.eval ρ').1 (e.eval ρ').2)).length ≤ 600 := by
                change (BitCodec.encode (14 : ℕ) ++ BitCodec.encode (e.eval ρ').1 ++
                  BitCodec.encode (e.eval ρ').2).length ≤ 600
                rw [List.length_append, List.length_append, bytes_encode_length, bytes_encode_length]
                have h14 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le 14
                have : Nat.log 2 (14 + 1) < 5 := Nat.log_lt_of_lt_pow (by decide) (by decide)
                omega
              dsimp only [auMkTightRawAns, nativeAnsAG, auMkTightCapG, pqChalAnsBudget, pqPrimAnsBudget,
                pqPrfMkAnsBridge, pqPrfMkToQ, AuthPTag.enc, FirstMsgPTag.enc] at hz1 ⊢
              omega
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h; exact qSub _ _ hbud
            · exact qbSub _ _ _ hbud
        | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
            exact qSub _ _ (fun _ h => h.2)
        | spqrInitRecv _ _ =>
            dsimp only [canonAuthPTagQuery]
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h; exact qSub _ _ (fun _ h' => h'.2)
            · exact qbSub _ _ _ (fun _ h' => h'.2)
        | aeadEnc _ _ _ | aeadDec _ _ _ =>
            dsimp only [canonAuthPTagQuery]
            split_ifs with h
            · obtain ⟨rfl, rfl, rfl⟩ := h; exact qSub _ _ (fun _ h' => h'.2)
            · exact qbSub _ _ _ (fun _ h' => h'.2)
      exact canonAuthPTagQuery_gsupp_raw pqPrfMkAnsBridge tightWidths auMkTightCapG Sum.inl
        (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e')
        (fun t' e' ρ'' z hz => gsupp_query_inr_subset auMkTightRawAns (.inl t') _ hz)
        (fun t' e' ρ'' z hz => mem_gsupp_query auMkTightRawAns (.inl t') _ z hz)
        (fun t' => le_of_eq (auMkTightCapG_canonL tightWidths t')) (.inr ft) hg e ρ' (hsub hy)
    · have ⟨_, hz2⟩ := gsupp_query_inr_subset (I := pqPrfMkIface) A_raw (.inr tightWidths.prfMk) _ hy
      exact mem_gsupp_query (I := pqPrfMkIface) auMkTightRawAns (.inr s) _ y hz2
  · rcases g with (pt | ft) | s
    · cases pt <;> trivial
    · cases ft with
      | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => trivial
      | spqrInitSend p c =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; exact hdom
          · exact ⟨hdom, fun _ _ => trivial⟩
      | spqrInitRecv p c =>
          have hev : (widenSpqrRecvDom c tightWidths.spqrRecvC e).eval ρ' = e.eval ρ' := by
            unfold widenSpqrRecvDom; split_ifs with h; · cases h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.2]
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hp
          · subst hp; change AuShortPTag (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩
            change AuShortPTag (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC)) _; rwa [hev]
      | aeadEnc a m c =>
          have hev : (widenAeadDom a m tightWidths.encA tightWidths.encM e).eval ρ' = e.eval ρ' := by
            unfold widenAeadDom; split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2.1]
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hc
          · subst hc; change AuShortPTag (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩
            change AuShortPTag (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC)) _; rwa [hev]
      | aeadDec a c m =>
          have hev : (widenAeadDom a c tightWidths.decA tightWidths.decC e).eval ρ' = e.eval ρ' := by
            unfold widenAeadDom; split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2.1]
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hm
          · subst hm; change AuShortPTag (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM)) _; rwa [hev]
          · refine ⟨?_, fun _ _ => trivial⟩
            change AuShortPTag (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM)) _; rwa [hev]
    · trivial


end PhaseClosers

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5
