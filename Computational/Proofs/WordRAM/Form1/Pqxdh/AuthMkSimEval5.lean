/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH

/-!
# Canonical `canonAuMkR` Phase `compFitsW`, `compQFit`, & `AuMkReach` Closers (`AuthMkSimEval5`, `#18`)

Untrusted proof module (`std3` axioms only). Transfers the reflective `evalCompMk` bounds of
`AuthMkSimEval1`–`AuthMkSimEval4` across `canonPrfMkC` and `reSampC` onto `(canonAuMkR S b w hw0)`'s
`init`, `handle`, and `finish` phases, proving both `AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` and
guarded `AuMkShortDom` (`ShortAnsAt ∧ Ans`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery PrimQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authRT pqPrfMkIface)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfMkKindHandleC
  prfMsgKeys1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfMkAnsBridge pqPrfMkToQ)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrfMkTagInRange ansBridgeReSamp
  canonAuthPTagQuery canonPrfMkC canonPrfMkQuery tightWidths widenAeadDom widenPBE_eval
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (mkH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthPTagQuery_gsupp_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (compFitsW_canonMkReSamp
  compQFit_canonMkReSamp gsupp_canonMkReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compQFit_reSampC_iff
  mem_gsupp_bind_iff mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPTagCapG_le auPrfMkCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (canonAuMk_handle_noDhSecrets
  shortAnsAt_wireSec_iff_layEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuMkShortDom AuShortPTag EnvCkShift LN
  ParamAuthSide ValCk auMkRawAns auMkTightCapG auMkTightCapG_canonL auMkTightRawAns
  auPrfMkCapG_canonL auPrfMkCapG_canonR envCkCapOk mkM0 mkM0_bounds tyCkLeB valCkShift_of_leB
  valCk_stepSt valCk_weaken_L)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (CompCapsOKMk evalCompMk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase3 (ansMkBounded_raw ansMkBounded_tight
  evalCompMk_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckQShp ckQShp_capOk ckRecvQShp
  ckRespBound32_norm ckRespBoundOf ckSendQShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4 (authQ_valCk rdec_encode_len_of_bound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (compQFit_mapQueryComp_guarded
  compQFit_mono_q compQFit_of_noQueriesB noQueriesB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a (AuMkReach MkStTy mkRespShp
  mkRespShp_norm mkStShp mkStShp_capOk mkStShp_norm mk_finish_loose_ok mk_finish_tight_ok
  mk_init_loose_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4 (MkArmLooseOK mkArm0 mkArm1 mkArm10
  mkArm11 mkArm2 mkArm3 mkArm4 mkArm5 mkArm6 mkArm7 mkArm8 mkArm9 mk_handle_arms_loose_isSome
  mk_handle_arms_tight_ok mk_per_arm_loose_ok mk_prog_caps_ok mk_ro_arms_eval_ok prfMkKindHandleC_eq
  wireEval_dispatchAuthQ_qenc)

section PhaseClosers

/-! ## §0. Query Encoding `ValCk` Decomposition & Response Wire-Length Bound -/
theorem mkRespShp_bound : tyCkLeB authRT mkRespShp (ckRespBoundOf 30000 932068) = true := by kernel_rfl

theorem mk_rdec_encode_len_le {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {M0 Mst H Lq : ℕ} (hno : NoDhSecretsAuth r)
    (hr : ValCk 0 0 0 0 M0 Mst H Lq authRT mkRespShp r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 20000000 :=
  le_trans (rdec_encode_len_of_bound q hno (valCkShift_of_leB authRT mkRespShp _ mkRespShp_bound hr))
    (by decide)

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

/-! ## §3. Ready-to-Use Canonical `canonAuMkR` Phase Theorems (`init`, `handle`, `finish`) -/

private theorem init_noQueriesB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    noQueriesB (canonAuMkR S b w hw0).init = true := rfl

private theorem prfMk_handle_eq (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProgH S b).handle = prfMkKindHandleC S (AuthKindFuels.ofBudget S b) := rfl

private theorem canonAuMk_handle_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuMkR S b w hw0).handle =
      reSampC (pqBaseSampFn w hw0)
        (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) := rfl

private theorem mk_ro_arms_eval_ok' (S : Setup) (F : AuthKindFuels) :
    (∃ o, evalCompMk 932068 false false
      (.cons (t := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil)))
      (mkArm8 S F) = some o ∧ tyCkLeB authRT o.1 (ckRespBoundOf 32 32) = true) ∧
    (∃ o, evalCompMk 932068 false false
      (.cons (t := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
        (.cons mkStShp (.cons (ckQShp S) .nil)))
      (mkArm9 S F) = some o ∧ tyCkLeB authRT o.1 (ckRespBoundOf 32 32) = true) :=
  mk_ro_arms_eval_ok S F

section IrredPhases
attribute [local irreducible] prfMkKindHandleC
  mkArm0 mkArm1 mkArm2 mkArm3 mkArm4 mkArm5 mkArm6 mkArm7 mkArm8 mkArm9 mkArm10 mkArm11

private theorem fits_op_b_mono {w q_cap n : ℕ} (hqn : q_cap ≤ n)
    (hWR : CanonSigDdhLeafOK.WidenRoom w (4000000 + 8 * (n / 9) + 64))
    (hOp : MainSecurity.Fits w (opFitsK * w * (16 * ((4000000 + 8 * (n / 9)) / 32 + 6) + 2)))
    (hB : MainSecurity.Fits w (9 * (4000000 + 8 * (n / 9)) + 513)) :
    CanonSigDdhLeafOK.WidenRoom w (4000000 + 8 * (q_cap / 9) + 64) ∧
    MainSecurity.Fits w (opFitsK * w * (16 * ((4000000 + 8 * (q_cap / 9)) / 32 + 6) + 2)) ∧
    MainSecurity.Fits w (9 * (4000000 + 8 * (q_cap / 9)) + 513) := by
  have hq9 : q_cap / 9 ≤ n / 9 := Nat.div_le_div_right hqn
  have hd : (4000000 + 8 * (q_cap / 9)) / 32 ≤ (4000000 + 8 * (n / 9)) / 32 :=
    Nat.div_le_div_right (by omega)
  exact ⟨hWR.mono (by omega),
    Computational.Proofs.WordRAM.Compile.Phase.fits_mono
      (Nat.mul_le_mul_left _ (by omega)) hOp,
    Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hB⟩

theorem canonAuMk_init_ok {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n) (u : Unit) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let hw6 : 6 ≤ w := by have := hs.1.1; omega
    compFitsW (I := auMkJ w hw6) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
        (auPrfMkCapG authAnsCap))
      (canonAuMkR S b w hw0).init (.cons u .nil) ∧
    (∀ (A : AnsPred (auMkJ w hw6)) (Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop),
      compQFit (I := auMkJ w hw6) A Q (canonAuMkR S b w hw0).init (.cons u .nil)) ∧
    (∀ v ∈ gsupp (auMkJ w hw6)
        (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
          (auPrfMkCapG authAnsCap))
        (wireEval (canonAuMkR S b w hw0).init (.cons u .nil)),
      AuMkReach S b q_cap 0 v.2) := by
  intro hw0 hw6
  obtain ⟨hWR64, hWA, hOp, hB, hN, hlog192⟩ := hs.headroom64
  obtain ⟨hWR64', hOp', hB'⟩ := fits_op_b_mono hqn hWR64 hOp hB
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  have hcaps := (mk_prog_caps_ok hs).1
  obtain ⟨out, heval, hle⟩ := mk_init_loose_ok S b
  have hq9 : q_cap / 9 ≤ n / 9 := Nat.div_le_div_right hqn
  have hN0 : MainSecurity.Fits w (4000000 + 8 * mkM0 b + 4 * 0 +
      4 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap + 8 * (q_cap / 9)) :=
    Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hN
  have hEnv0 : EnvCkShift 0 0 0 0 (mkM0 b) 0
      (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) (q_cap / 9) 0
      (.cons (t := .unit) () .nil) (.cons (t := .unit) u .nil) := ⟨trivial, trivial⟩
  have hEnvCap0 : envCkCapOk (.cons (t := .unit) () .nil) = true := rfl
  have ⟨hfw, hqf, hgs⟩ := evalCompMk_sound (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
    le_rfl ansMkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
    hOp' hB' hN0 (fun k hk => hlog192 k (by omega)) (prfMsgKeys1KeyKindProgH S b).init
    (.cons (t := .unit) () .nil) (.cons (t := .unit) u .nil)
    (fun _ => rfl) (Nat.zero_le _) hEnvCap0 hcaps heval hEnv0
  have hfs : ∀ sm x, support (pqBaseSampFn w hw0 sm x) ⊆ support (pqPrfMkIface.smp.samp sm x) :=
    fun sm x => (pqBaseSampFn_support_eq w hw0 sm x).subset
  have hInR := (mkH_inRange S b).init
  have hnq := init_noQueriesB S b w hw0
  refine ⟨compFitsW_canonMkReSamp (pqBaseSampFn w hw0) hfs tightWidths (by decide)
      (auPrfMkCapG authAnsCap)
      (fun t => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap t))
      (fun s => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s))
      hWR64'
      (fun t => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (by unfold authAnsCap; decide) _)))
      (prfMsgKeys1KeyKindProgH S b).init hInR (.cons (t := .unit) u .nil)
      (compQFit_mono_q auMkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    fun A Q => compQFit_of_noQueriesB A Q _ hnq (.cons (t := .unit) u .nil),
    fun v hv => ?_⟩
  have hv0 := gsupp_canonMkReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
    (auPrfMkCapG authAnsCap)
    (fun t => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap t))
    (fun s => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s))
    (prfMsgKeys1KeyKindProgH S b).init hInR (.cons (t := .unit) u .nil) hv
  exact ⟨Nat.zero_le _,
    by simpa only [Nat.zero_mul] using valCkShift_of_leB MkStTy out.2 mkStShp hle (hgs v hv0).2⟩

private theorem canonAuMk_handle_gsupp {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n) (hk : k < b.q_total)
    {s : MkStTy.denote} (hR : AuMkReach S b q_cap k s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    (hw0 : 0 < w) (hw6 : 6 ≤ w)
    {v : (authCodec S).R.denote × MkStTy.denote}
    (hv : letI := (auMkWS w hw6).domCodec; letI := (auMkWS w hw6).pairCodec
      v ∈ gsupp (auMkJ w hw6)
        (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
          (auPrfMkCapG authAnsCap))
        (wireEval (canonAuMkR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    NoDhSecretsAuth v.1 ∧
    AuMkReach S b q_cap (k + 1) v.2 ∧
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
    (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 6000) := by
  let _ := (auMkWS w hw6).domCodec; let _ := (auMkWS w hw6).pairCodec
  let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
  let F := AuthKindFuels.ofBudget S b
  let H := avlHeightCap F.K_cap
  let Mst := k * (4 + 3 * H)
  obtain ⟨hWR64, _, hOp, hB, hN0, hlog192_0⟩ := hs.headroom64
  obtain ⟨_, hOp', hB'⟩ := fits_op_b_mono hqn hWR64 hOp hB
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  have hMstLe : k * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤
      b.q_total * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hk)
  have hq9 : q_cap / 9 ≤ n / 9 := Nat.div_le_div_right hqn
  have hN : MainSecurity.Fits w (4000000 + 8 * mkM0 b + 4 * Mst + 4 * H + 8 * (q_cap / 9)) := by
    dsimp only [Mst, H, F]
    exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hN0
  have hlog192 : ∀ m, m ≤ 4000000 + 8 * mkM0 b + 4 * Mst + 4 * H + 8 * (q_cap / 9) → Nat.log 2 m < 192 := by
    dsimp only [Mst, H, F]
    exact fun m hm => hlog192_0 m (by omega)
  obtain ⟨hcaps0, hcaps1, hcaps2, hcaps3, hcaps4, hcaps5, hcaps6, hcaps7, hcaps8, hcaps9, hcaps10, hcaps11⟩ :=
    (mk_prog_caps_ok hs).2.2.2
  obtain ⟨L1, L2, L3, L4, hLsum, hqVal⟩ := authQ_valCk (Mst := Mst) hs t ht
  have hsVal : ValCk L1 L2 L3 L4 (mkM0 b) Mst H (q_cap / 9) MkStTy mkStShp s := by
    have h0 : ValCk 0 0 0 0 (mkM0 b) Mst H (q_cap / 9) MkStTy (AuthCkSimBase1.tyCkNormSt MkStTy mkStShp) s := by
      rw [mkStShp_norm]; exact hR.2
    have h1 := valCk_weaken_L (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) MkStTy mkStShp h0
    rwa [mkStShp_norm] at h1
  have hEnv : EnvCkShift L1 L2 L3 L4 (mkM0 b) Mst H (q_cap / 9) 0
      (.cons mkStShp (.cons (ckQShp S) .nil)) ρ := ⟨hsVal, hqVal, trivial⟩
  have hEnvCap : envCkCapOk (.cons mkStShp (.cons (ckQShp S) .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨mkStShp_capOk, Bool.and_eq_true_iff.2 ⟨ckQShp_capOk S, rfl⟩⟩
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqPrfMkIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hInR : QueriesIn (PrfMkTagInRange tightWidths) (prfMkKindHandleC S F) := by
    rw [← prfMk_handle_eq]; exact (mkH_inRange S b).handle
  have hno := canonAuMk_handle_noDhSecrets S b w hw0 _ s ((authCodec S).qenc t) v hv
  have hv0 : v ∈ gsupp pqPrfMkIface auMkRawAns (wireEval (prfMkKindHandleC S F) ρ) := by
    rw [canonAuMk_handle_eq] at hv
    exact gsupp_canonMkReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
      (auPrfMkCapG authAnsCap)
      (fun g => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap g))
      (fun s' => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s'))
      (prfMkKindHandleC S F) hInR ρ hv
  rw [prfMkKindHandleC_eq] at hv0
  erw [wireEval_dispatchAuthQ_qenc (.var (.succ .zero)) ρ t rfl] at hv0
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11⟩ := mk_per_arm_loose_ok S F
  have armStep : ∀ {a : Ty pqAtomicSig} (sa : AuthCkSimBase1.TyCk a)
      (hcapSa : AuthCkSimBase1.tyCkCapOk a sa = true)
      (arm : Comp pqAtomicOps pqPrfMkIface [a, MkStTy, (authCodec S).Q] (.prod authRT MkStTy))
      (hcapA : CompCapsOKMk (mkM0 b) H arm) (hlA : MkArmLooseOK S sa arm)
      (x : a.denote) (hx : ValCk L1 L2 L3 L4 (mkM0 b) Mst H (q_cap / 9) a sa x),
      v ∈ gsupp pqPrfMkIface auMkRawAns (wireEval arm (.cons x ρ)) →
      ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT mkRespShp v.1 ∧
      ValCk 0 0 0 0 (mkM0 b) ((k + 1) * (4 + 3 * H)) H (q_cap / 9) MkStTy mkStShp v.2 := by
    intro a sa hcapSa arm hcapA ⟨o, heA, hstepR, hstepS⟩ x hx hvA
    have hvShp := (evalCompMk_sound le_rfl ansMkBounded_raw hLsum h32 hs.avlH_le
      hOp' hB' hN hlog192 arm (.cons sa (.cons mkStShp (.cons (ckQShp S) .nil))) (.cons x ρ)
      (fun _ => rfl) (Nat.zero_le _) (Bool.and_eq_true_iff.2 ⟨hcapSa, hEnvCap⟩)
      hcapA heA ⟨hx, hEnv⟩).2.2 v hvA
    have hrMk : ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT mkRespShp v.1 := by
      have hstepR' : AuthCkSimBase1.tyCkStepStB authRT o.1 (AuthCkSimBase1.tyCkNormSt authRT mkRespShp) = true := by
        rwa [mkRespShp_norm]
      have h1 := valCk_stepSt hLsum authRT o.1 mkRespShp hstepR' hvShp.1
      rwa [mkRespShp_norm] at h1
    have hsMk : ValCk 0 0 0 0 (mkM0 b) ((k + 1) * (4 + 3 * H)) H (q_cap / 9) MkStTy mkStShp v.2 := by
      have hstepS' : AuthCkSimBase1.tyCkStepStB MkStTy o.2 (AuthCkSimBase1.tyCkNormSt MkStTy mkStShp) = true := by
        rwa [mkStShp_norm]
      have h1 := valCk_stepSt hLsum MkStTy o.2 mkStShp hstepS' hvShp.2
      rw [mkStShp_norm] at h1
      rwa [show Mst + (4 + 3 * H) = (k + 1) * (4 + 3 * H) by dsimp [Mst]; ring] at h1
    exact ⟨hrMk, hsMk⟩
  have ⟨hrMk, hsMk⟩ : ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT mkRespShp v.1 ∧
      ValCk 0 0 0 0 (mkM0 b) ((k + 1) * (4 + 3 * H)) H (q_cap / 9) MkStTy mkStShp v.2 := by
    cases t with
    | initPrin u => exact armStep (a := .nat) LN.lit0 (by decide) _ hcaps0 hl0 u.val hqVal hv0
    | corruptIK u => exact armStep (a := .nat) LN.lit0 (by decide) _ hcaps1 hl1 u.val hqVal hv0
    | genSPK u j => exact armStep (a := .prod .nat .nat) (LN.lit0, LN.lit0) (by decide) _ hcaps2 hl2 (u.val, j.val) hqVal hv0
    | genOPK u j o => exact armStep (a := .prod .nat (.prod .nat .nat)) (LN.lit0, (LN.lit0, LN.lit0)) (by decide) _ hcaps3 hl3 (u.val, j.val, o.val) hqVal hv0
    | sendOPK u i bu m0 m1 => exact armStep (a := authSendQAtomicTy) ckSendQShp (by kernel_rfl) _ hcaps4 hl4 _ hqVal hv0
    | sendNoOPK u i bu m0 m1 => exact armStep (a := authSendQAtomicTy) ckSendQShp (by kernel_rfl) _ hcaps5 hl5 _ hqVal hv0
    | recvOPK u j o msg => exact armStep (a := authRecvQAtomicTy) ckRecvQShp (by kernel_rfl) _ hcaps6 hl6 _ hqVal hv0
    | recvNoOPK u j l msg => exact armStep (a := authRecvQAtomicTy) ckRecvQShp (by kernel_rfl) _ hcaps7 hl7 _ hqVal hv0
    | roQuery sec => exact armStep (a := PB 192) ⟨0, 1, 0, 0, 0, 0⟩ (by decide) _ hcaps8 hl8 sec hqVal hv0
    | roRootQuery rk dh => exact armStep (a := .prod (PB 32) (PB 32)) (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (by decide) _ hcaps9 hl9 (rk, dh) hqVal hv0
    | revealDhSecrets => exact armStep (a := .unit) () (by decide) _ hcaps10 hl10 () hqVal hv0
    | registerKey sk => exact armStep (a := PB 32) ⟨0, 1, 0, 0, 0, 0⟩ (by decide) _ hcaps11 hl11 sk hqVal hv0
  refine ⟨hno, ⟨by omega, hsMk⟩, mk_rdec_encode_len_le t hno hrMk, fun hk1 => ?_⟩
  obtain ⟨⟨oRo, heRo, hleRo⟩, ⟨oRt, heRt, hleRt⟩⟩ := mk_ro_arms_eval_ok' S F
  cases t with
  | roQuery sec =>
      have hsecVal : ValCk L1 L2 L3 L4 (mkM0 b) Mst H (q_cap / 9) (PB 192) ⟨0, 1, 0, 0, 0, 0⟩ sec := hqVal
      have hvRo := (evalCompMk_sound le_rfl ansMkBounded_raw hLsum h32 hs.avlH_le
        hOp' hB' hN hlog192 (mkArm8 S F) (.cons ⟨0, 1, 0, 0, 0, 0⟩ (.cons mkStShp (.cons (ckQShp S) .nil)))
        (.cons sec ρ) (fun _ => rfl) (Nat.zero_le _)
        (Bool.and_eq_true_iff.2 ⟨by decide, hEnvCap⟩) hcaps8 heRo ⟨hsecVal, hEnv⟩).2.2 v hv0
      have hb32 : ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT (ckRespBoundOf 32 32) v.1 := by
        have hst0 : AuthCkSimBase1.tyCkStepStB authRT (ckRespBoundOf 32 32)
            (AuthCkSimBase1.tyCkNormSt authRT (ckRespBoundOf 32 32)) = true := by kernel_rfl
        have h1 := valCk_stepSt hLsum authRT (ckRespBoundOf 32 32) (ckRespBoundOf 32 32) hst0
            (valCkShift_of_leB authRT oRo.1 (ckRespBoundOf 32 32) hleRo hvRo.1)
        rwa [ckRespBound32_norm] at h1
      exact le_trans (rdec_encode_len_of_bound (.roQuery sec) hno hb32) (by decide)
  | roRootQuery rk dh =>
      have hrkVal : ValCk L1 L2 L3 L4 (mkM0 b) Mst H (q_cap / 9) (.prod (PB 32) (PB 32))
          (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩) (rk, dh) := hqVal
      have hvRt := (evalCompMk_sound le_rfl ansMkBounded_raw hLsum h32 hs.avlH_le
        hOp' hB' hN hlog192 (mkArm9 S F) (.cons (⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩)
          (.cons mkStShp (.cons (ckQShp S) .nil)))
        (.cons (rk, dh) ρ) (fun _ => rfl) (Nat.zero_le _)
        (Bool.and_eq_true_iff.2 ⟨by decide, hEnvCap⟩) hcaps9 heRt ⟨hrkVal, hEnv⟩).2.2 v hv0
      have hb32 : ValCk 0 0 0 0 (mkM0 b) (Mst + (4 + 3 * H)) H (q_cap / 9) authRT (ckRespBoundOf 32 32) v.1 := by
        have hst0 : AuthCkSimBase1.tyCkStepStB authRT (ckRespBoundOf 32 32)
            (AuthCkSimBase1.tyCkNormSt authRT (ckRespBoundOf 32 32)) = true := by kernel_rfl
        have h1 := valCk_stepSt hLsum authRT (ckRespBoundOf 32 32) (ckRespBoundOf 32 32) hst0
          (valCkShift_of_leB authRT oRt.1 (ckRespBoundOf 32 32) hleRt hvRt.1)
        rwa [ckRespBound32_norm] at h1
      exact le_trans (rdec_encode_len_of_bound (.roRootQuery rk dh) hno hb32) (by decide)
  | _ => simp [authQueryKind] at hk1

theorem canonAuMk_handle_ok {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n) (hk : k < b.q_total)
    {s : MkStTy.denote} (hR : AuMkReach S b q_cap k s)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let hw6 : 6 ≤ w := by have := hs.1.1; omega
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ := Env.cons s (.cons ((authCodec S).qenc t) .nil)
    compFitsW (I := auMkJ w hw6) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
        (auPrfMkCapG authAnsCap))
      (canonAuMkR S b w hw0).handle ρ ∧
    (∀ v ∈ gsupp (auMkJ w hw6)
        (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
          (auPrfMkCapG authAnsCap))
        (wireEval (canonAuMkR S b w hw0).handle ρ),
      NoDhSecretsAuth v.1 ∧
      AuMkReach S b q_cap (k + 1) v.2 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
      (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 6000)) ∧
    (q_cap ≤ 2 ^ 20 →
      compQFit (I := auMkJ w hw6)
        (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
          (auPrfMkCapG authAnsCap))
        (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuMkR S b w hw0).handle ρ ∧
      compQFit (I := auMkJ w hw6)
        (fun g x y =>
          ShortAnsAt (wireSpec (auMkJ w hw6))
            (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧
            nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
              (auPrfMkCapG authAnsCap) g x y)
        AuMkShortDom (canonAuMkR S b w hw0).handle ρ) := by
  intro hw0 hw6; let _ := (auMkWS w hw6).domCodec; let _ := (auMkWS w hw6).pairCodec; intro ρ
  let F := AuthKindFuels.ofBudget S b
  let H := avlHeightCap F.K_cap
  let Mst := k * (4 + 3 * H)
  obtain ⟨hWR64, hWA, hOp, hB, hN0, hlog192_0⟩ := hs.headroom64
  obtain ⟨hWR64', hOp', hB'⟩ := fits_op_b_mono hqn hWR64 hOp hB
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  have hMstLe : k * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤
      b.q_total * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hk)
  have hq9 : q_cap / 9 ≤ n / 9 := Nat.div_le_div_right hqn
  have hN : MainSecurity.Fits w (4000000 + 8 * mkM0 b + 4 * Mst + 4 * H + 8 * (q_cap / 9)) := by
    dsimp only [Mst, H, F]
    exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hN0
  have hlog192 : ∀ m, m ≤ 4000000 + 8 * mkM0 b + 4 * Mst + 4 * H + 8 * (q_cap / 9) → Nat.log 2 m < 192 := by
    dsimp only [Mst, H, F]
    exact fun m hm => hlog192_0 m (by omega)
  have hcaps : CompCapsOKMk (mkM0 b) H (prfMkKindHandleC S F) := by
    rw [← prfMk_handle_eq]; exact (mk_prog_caps_ok hs).2.1
  obtain ⟨L1, L2, L3, L4, hLsum, hqVal⟩ := authQ_valCk (Mst := Mst) hs t ht
  have hsVal : ValCk L1 L2 L3 L4 (mkM0 b) Mst H (q_cap / 9) MkStTy mkStShp s := by
    have h0 : ValCk 0 0 0 0 (mkM0 b) Mst H (q_cap / 9) MkStTy (AuthCkSimBase1.tyCkNormSt MkStTy mkStShp) s := by
      rw [mkStShp_norm]; exact hR.2
    have h1 := valCk_weaken_L (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) MkStTy mkStShp h0
    rwa [mkStShp_norm] at h1
  have hEnv : EnvCkShift L1 L2 L3 L4 (mkM0 b) Mst H (q_cap / 9) 0
      (.cons mkStShp (.cons (ckQShp S) .nil)) ρ := ⟨hsVal, hqVal, trivial⟩
  have hEnvCap : envCkCapOk (.cons mkStShp (.cons (ckQShp S) .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨mkStShp_capOk, Bool.and_eq_true_iff.2 ⟨ckQShp_capOk S, rfl⟩⟩
  have hsomeL := mk_handle_arms_loose_isSome S F
  rcases heval : evalCompMk 932068 false false
    (.cons mkStShp (.cons (ckQShp S) .nil))
    (prfMkKindHandleC S F) with _ | outL
  · erw [heval] at hsomeL; nomatch hsomeL
  have ⟨hfw, hqf, _⟩ := evalCompMk_sound le_rfl ansMkBounded_raw hLsum h32 hs.avlH_le
    hOp' hB' hN hlog192 (prfMkKindHandleC S F) _ ρ (fun _ => rfl) (Nat.zero_le _)
    hEnvCap hcaps heval hEnv
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqPrfMkIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hInR : QueriesIn (PrfMkTagInRange tightWidths) (prfMkKindHandleC S F) := by
    rw [← prfMk_handle_eq]; exact (mkH_inRange S b).handle
  refine ⟨by
      rw [canonAuMk_handle_eq]
      exact compFitsW_canonMkReSamp (pqBaseSampFn w hw0) hfs tightWidths (by decide)
        (auPrfMkCapG authAnsCap)
        (fun g => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap g))
        (fun s' => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s'))
        hWR64'
        (fun g => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (by unfold authAnsCap; decide) _)))
        (prfMkKindHandleC S F) hInR ρ
        (compQFit_mono_q auMkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    fun v hv => canonAuMk_handle_gsupp hs hqn hk hR t ht hw0 hw6 hv,
    fun hq20 => ⟨?_, ?_⟩⟩
  · have hLq : q_cap / 9 ≤ 131072 := by omega
    rw [canonAuMk_handle_eq]
    exact compQFit_canonMkReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0) tightWidths
      (auPrfMkCapG authAnsCap)
      (fun g => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap g))
      (fun s' => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s'))
      (prfMkKindHandleC S F) hInR ρ
      (compQFit_mono_q auMkRawAns (fun _ _ h => h.2.1 hLq) _ _ hqf)
  · have hLq : q_cap / 9 ≤ 117000 := by omega
    have hsome := mk_handle_arms_tight_ok S F
    rcases heT : evalCompMk 30000 true false (.cons mkStShp (.cons (ckQShp S) .nil))
      (prfMkKindHandleC S F) with _ | outT
    · erw [heT] at hsome; nomatch hsome
    · have hqfT := (evalCompMk_sound (by decide) ansMkBounded_tight hLsum h32 hs.avlH_le
        hOp' hB' hN hlog192 (prfMkKindHandleC S F) _ ρ (fun _ => rfl) (Nat.zero_le _)
        hEnvCap hcaps heT hEnv).2.1
      rw [canonAuMk_handle_eq]
      exact canonAuMk_shortDom_transfer hw6 (prfMkKindHandleC S F) hInR ρ
        (compQFit_mono_q auMkTightRawAns (fun _ _ h => h.2.2 hLq rfl) _ _ hqfT)

theorem canonAuMk_finish_ok {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : ParamAuthSide S b w n) (hqn : q_cap ≤ n)
    {s : MkStTy.denote} (hR : AuMkReach S b q_cap k s) (c₀ : Bool) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let hw6 : 6 ≤ w := by have := hs.1.1; omega
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let ρ := Env.cons s (.cons (t := .bool) c₀ .nil)
    compFitsW (I := auMkJ w hw6) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
        (auPrfMkCapG authAnsCap))
      (canonAuMkR S b w hw0).finish ρ ∧
    (q_cap ≤ 2 ^ 20 →
      compQFit (I := auMkJ w hw6)
        (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
          (auPrfMkCapG authAnsCap))
        (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuMkR S b w hw0).finish ρ ∧
      compQFit (I := auMkJ w hw6)
        (fun g x y =>
          ShortAnsAt (wireSpec (auMkJ w hw6))
            (pqChalAnsBudget ∘ (auMkWS w hw6).wireIso.toQ) ⟨g, x⟩ y ∧
            nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0))
              (auPrfMkCapG authAnsCap) g x y)
        AuMkShortDom (canonAuMkR S b w hw0).finish ρ) := by
  intro hw0 hw6; let _ := (auMkWS w hw6).domCodec; let _ := (auMkWS w hw6).pairCodec; intro ρ
  let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap; let Mst := k * (4 + 3 * H)
  obtain ⟨hWR64, hWA, hOp, hB, hN0, hlog192_0⟩ := hs.headroom64
  obtain ⟨hWR64', hOp', hB'⟩ := fits_op_b_mono hqn hWR64 hOp hB
  obtain ⟨h32, _⟩ := mkM0_bounds hs
  have hMstLe : k * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤
      b.q_total * (4 + 3 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) := Nat.mul_le_mul_right _ hR.1
  have hq9 : q_cap / 9 ≤ n / 9 := Nat.div_le_div_right hqn
  have hN : MainSecurity.Fits w (4000000 + 8 * mkM0 b + 4 * Mst + 4 * H + 8 * (q_cap / 9)) := by
    dsimp only [Mst, H]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hN0
  have hlog192 : ∀ m, m ≤ 4000000 + 8 * mkM0 b + 4 * Mst + 4 * H + 8 * (q_cap / 9) → Nat.log 2 m < 192 := by
    dsimp only [Mst, H]; exact fun m hm => hlog192_0 m (by omega)
  have hcaps := (mk_prog_caps_ok hs).2.2.1
  have hEnv : EnvCkShift 0 0 0 0 (mkM0 b) Mst H (q_cap / 9) 0
      (.cons mkStShp (.cons (t := .bool) () .nil)) ρ := ⟨hR.2, trivial, trivial⟩
  have hEnvCap : envCkCapOk (.cons mkStShp (.cons (t := .bool) () .nil)) = true :=
    Bool.and_eq_true_iff.2 ⟨mkStShp_capOk, rfl⟩
  have hsomeL := mk_finish_loose_ok S b
  rcases heL : evalCompMk 932068 false false (.cons mkStShp (.cons (t := .bool) () .nil))
    (prfMsgKeys1KeyKindProgH S b).finish with _ | outL
  · rw [heL] at hsomeL; nomatch hsomeL
  have ⟨hfw, hqf, _⟩ := evalCompMk_sound (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
    le_rfl ansMkBounded_raw (Nat.zero_le _) h32 hs.avlH_le
    hOp' hB' hN hlog192 (prfMsgKeys1KeyKindProgH S b).finish _ ρ (fun _ => rfl) (Nat.zero_le _)
    hEnvCap hcaps heL hEnv
  have hfs : ∀ sm u, support (pqBaseSampFn w hw0 sm u) ⊆ support (pqPrfMkIface.smp.samp sm u) :=
    fun sm u => (pqBaseSampFn_support_eq w hw0 sm u).subset
  have hInR := (mkH_inRange S b).finish
  refine ⟨compFitsW_canonMkReSamp (pqBaseSampFn w hw0) hfs tightWidths (by decide)
      (auPrfMkCapG authAnsCap)
      (fun g => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap g))
      (fun s' => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s'))
      hWR64'
      (fun g => hWA.mono (Nat.div_le_div_right (auPTagCapG_le (by unfold authAnsCap; decide) _)))
      (prfMsgKeys1KeyKindProgH S b).finish hInR ρ
      (compQFit_mono_q auMkRawAns (fun _ _ h => h.1) _ _ hqf) hfw,
    fun hq20 => ⟨?_, ?_⟩⟩
  · have hLq : q_cap / 9 ≤ 131072 := by omega
    exact compQFit_canonMkReSamp (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0) tightWidths
      (auPrfMkCapG authAnsCap)
      (fun g => le_of_eq (auPrfMkCapG_canonL tightWidths authAnsCap g))
      (fun s' => le_of_eq (auPrfMkCapG_canonR tightWidths authAnsCap s'))
      (prfMsgKeys1KeyKindProgH S b).finish hInR ρ
      (compQFit_mono_q auMkRawAns (fun _ _ h => h.2.1 hLq) _ _ hqf)
  · have hLq : q_cap / 9 ≤ 117000 := by omega
    have hsomeT := mk_finish_tight_ok S b
    rcases heT : evalCompMk 30000 true false (.cons mkStShp (.cons (t := .bool) () .nil))
      (prfMsgKeys1KeyKindProgH S b).finish with _ | outT
    · rw [heT] at hsomeT; nomatch hsomeT
    have hqfT := (evalCompMk_sound (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0)
      (by decide) ansMkBounded_tight (Nat.zero_le _) h32 hs.avlH_le
      hOp' hB' hN hlog192 (prfMsgKeys1KeyKindProgH S b).finish _ ρ (fun _ => rfl) (Nat.zero_le _)
      hEnvCap hcaps heT hEnv).2.1
    exact canonAuMk_shortDom_transfer hw6 (prfMsgKeys1KeyKindProgH S b).finish hInR ρ
      (compQFit_mono_q auMkTightRawAns (fun _ _ h => h.2.2 hLq rfl) _ _ hqfT)
end IrredPhases
end PhaseClosers
end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval5
