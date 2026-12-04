/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.DslWordCodecProofs

/-!
# Per-step `dynX` foundation for `canonAuCkR.handle` (`#17 PQ-AU-SIM-ck`, Stage 2)
(`AuthCkSimStepDynXCore`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

For `canonAuCkR S b w hw0` over `(auCkAns w hw0, pqAuthEMF w, pqECNatAuthPrimG w hw0 authAnsCap)`:

1. `auCkAns_gsuppFiniteAll`, the tight site table `auCkSiteD` and the **`exactX ≤ dynX`** bridge
   `auCk_exactX_le_dynX` for every `pqAuthMFOpB` computation;
2. the raw (pre-`reSampC`) table `auCkRawTightSiteD` and the transfer `dynX_reSampC_eq_ck`, giving
   `canonAuCk_handle_exactX_le_rawDynX`;
3. evaluator hooks: `auCkOpH` (interface-independent, `= auMkOpH`) and `auCkRawCH` (samplers `6`,
   queries from `bcapQCk`), with soundness `auCkOpH_ok` / `auCkRawCH_ok`;
4. the dynX state shape `ckStBShp`, `CkDynStInv`, `ckHandleEnv_ok`, and the wrappers
   `ck_dynX_le_of_cert` and **`canonAuCk_handle_exactX_le_of_sound`**.

No cap hypotheses: every bound is linear in the single wire-scale `Lq`; `w` ranges over the frame.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireSpec wireEval)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.CompileSim (gsupp_bind_elim run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampC)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer flatSer authPTagDomSer
  ptagIdx ptagIdx_encode_len_le fmTagIdx fmTagIdx_encode_len_le regQ_ge_13 ptagDom_flat
  fmTagDom_flat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqAuthPrim_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le nativeAnsAG
  pqECNatAuthPrimG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCk1KeyKindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BLin.eval BShp BShpOK
  CompHooks FuelPoly FuelPoly.const FuelPoly.eval OpHook)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CompHooksOK OpHookOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (FuelPoly.lin auMkOpH auMkOpH_ok
  capShp capShp_ok layFlat sampleIndex_le bcapS flatBits_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (bshpBot mkStBShp)

/-! ## §1. `GsuppFiniteAll`, site tables and `exactX ≤ dynX` -/

private theorem gsupp_mem_pure {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S₀ T} (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

private theorem gsupp_mem_bind {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S₀ T} (A : AnsPred I) {α β : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α)
    (g : α → OracleComp (unifSpec + wireSpec I) β) (x : α) {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (g x)) :
    y ∈ gsupp I A (oa >>= g) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hx hy ⊢
  exact ⟨some x, hx, hy⟩

/-- Monotonicity of `gsupp` in the answer predicate. -/
private theorem gsupp_mono_ans {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    gsupp I A₁ oa ⊆ gsupp I A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro v hv
      have hveq := gsupp_pure_subset A₁ a hv
      rw [hveq]
      exact gsupp_mem_pure A₂ a
  | query_bind t mx ih =>
      intro v hv
      rcases t with n | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
          mem_support_bind_iff] at hv ⊢
        obtain ⟨u, h1, h2⟩ := hv
        exact ⟨u, h1, ih u h2⟩
      · obtain ⟨u, hu, hvu⟩ := gsupp_bind_elim hv
        exact gsupp_mem_bind A₂ _ _ u
          (mem_gsupp_query A₂ g x u (hImp g x u (gsupp_query_inr_subset A₁ g x hu)))
          (ih u hvu)

/-- **`GsuppFiniteAll` for `auCkAns w hw0`** (from `pqAuthPrim_gsuppFiniteAll` and
`auAuthPrimCapG authAnsCap g ≤ authAnsCap`). -/
theorem auCkAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (auCkAns w hw0) := by
  intro α oa
  refine (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
    (gsupp_mono_ans (fun g _ y hy => ?_) oa)
  exact le_trans hy (auPTagCapG_le (by unfold authAnsCap; decide) g)

/-- Bit-linear query weight over `reSampI pqAuthPrimIface _`. -/
@[expose] def auCkBitsQ (w : ℕ) (hw0 : 0 < w) (g : (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).Tag)
    (x : ((reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).dom g).denote) : ℕ :=
  49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length +
    68 * auAuthPrimCapG authAnsCap g + w + 14306

/-- **Tight run-local site table** for `canonAuCkR`: exact `(pqAuthEMF w).opX`, samplers `6`,
queries `auCkBitsQ`. -/
@[expose] def auCkSiteD (w : ℕ) (hw0 : 0 < w) :
    SiteD pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, auCkBitsQ w hw0⟩

theorem pqECNatAuthPrimG_sampX_eq {w : ℕ} (hw0 : 0 < w)
    (s : (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).smp.Samp)
    (x : ((reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).smp.sDom s).denote) :
    (pqECNatAuthPrimG w hw0 authAnsCap).sampX s x = 6 :=
  pqECNatReSampG_sampX _ _ _ rfl _ _ s x

theorem pqECNatAuthPrimG_queryX_le {w : ℕ} (hw0 : 0 < w)
    (g : (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).Tag)
    (x : ((reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).dom g).denote) :
    (pqECNatAuthPrimG w hw0 authAnsCap).queryX g x ≤ auCkBitsQ w hw0 g x :=
  pqECNatReSampG_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (auAuthPrimCapG authAnsCap) g x

/-- **`exactX ≤ dynX` (tight table)** for every `pqAuthMFOpB` computation over
`reSampI pqAuthPrimIface _`. -/
theorem auCk_exactX_le_dynX {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t)
    (hOps : CompOps (fun o => pqAuthMFOpB o = true) cm) (ρ : Env Γ) :
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm ρ ≤
      dynX (auCkAns w hw0) (auCkSiteD w hw0) cm ρ :=
  exactX_le_dynX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
    (auCkSiteD w hw0) (auCkAns_gsuppFiniteAll w hw0)
    (fun e _ => Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps
      (fun o => pqAuthMFOpB o = true) e)
    (fun e ρ he => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp
      (fun _ _ _ => le_refl _) e ρ (exprCalls_of_exprOps e he ρ))
    (fun s _ e ρ _ => le_of_eq (pqECNatAuthPrimG_sampX_eq hw0 s (e.eval ρ)))
    (fun g _ e ρ _ => pqECNatAuthPrimG_queryX_le hw0 g (e.eval ρ))
    cm ρ (sitesOK_of_compOps (auCkAns w hw0) cm hOps ρ)

/-- All three phases of `canonAuCkR` are `pqAuthMFOpB`. -/
theorem canonAuCkR_redOpsB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    redOpsB pqAuthMFOpB (canonAuCkR S b w hw0) = true := by
  dsimp only [canonAuCkR]
  rw [Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim.redOpsB_reSampR,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps.redOpsB_canonAuthPrimR_pqAuthMFOpB,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.redOpsB_pqAuthMFOpB_clampIn1]
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps.ckH_pqAuthMFOpB S b

/-! ## §2. Raw (pre-`reSampC`) table and the `reSampC` transfer -/

/-- Native per-tag answer guard on raw `pqAuthPrimIface`. -/
@[expose] def auCkRawAns : AnsPred pqAuthPrimIface :=
  nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)

/-- Raw query weight (identical to `auCkBitsQ`). -/
@[expose] def auCkRawBitsQ (w : ℕ) (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote) :
    ℕ :=
  49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length +
    68 * auAuthPrimCapG authAnsCap g + w + 14306

/-- Raw tight site table: exact `(pqAuthEMF w).opX`, samplers `6`, queries `auCkRawBitsQ`. -/
@[expose] def auCkRawTightSiteD (w : ℕ) : SiteD pqAtomicOps pqAuthPrimIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, auCkRawBitsQ w⟩

theorem gsupp_reSampC_auCk {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (auCkAns w hw0)
        (wireEval (reSampC (pqBaseSampFn w hw0) c) ρ) =
      gsupp pqAuthPrimIface auCkRawAns (wireEval c ρ) :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_reSampC_eq (pqBaseSampFn w hw0)
    (fun s x => Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort.pqBaseSampFn_support_eq
      w hw0 s x) auCkRawAns c ρ

/-- **`reSampC` transfer of the run-local site sum** (ck). -/
theorem dynX_reSampC_eq_ck {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    dynX (auCkAns w hw0) (auCkSiteD w hw0) (reSampC (pqBaseSampFn w hw0) c) ρ =
      dynX auCkRawAns (auCkRawTightSiteD w) c ρ := by
  have hf : (auCkSiteD w hw0).f = (auCkRawTightSiteD w).f := rfl
  induction c with
  | ret e => rfl
  | bind c k ihc ihk =>
    simp only [reSampC, dynX] at *
    rw [ihc, gsupp_reSampC_auCk hw0 c ρ]
    simp only [ihk]
  | ite b c d ihc ihd => simp only [reSampC, dynX, ihc, ihd, hf]
  | caseOpt e n s ihn ihs =>
    simp only [reSampC, dynX, hf]
    cases e.eval ρ <;> simp [ihn, ihs]
  | caseSum e l r ihl ihr =>
    simp only [reSampC, dynX, hf]
    cases e.eval ρ <;> simp [ihl, ihr]
  | sample s e => rfl
  | query g e => rfl
  | iter n e body ih =>
    have hS : ∀ k, gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (auCkAns w hw0)
        (_root_.ReductionDsl.iterM (fun a => wireEval (reSampC (pqBaseSampFn w hw0) body)
          (.cons a ρ)) k (e.eval ρ)) =
        gsupp pqAuthPrimIface auCkRawAns
          (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) :=
      fun k => by
        have h := gsupp_reSampC_auCk hw0 (Comp.iter k e body) ρ
        simpa only [reSampC, wireEval] using h
    simp only [reSampC, dynX, hf, hS, ih]
  | findM K l p ih => simp only [reSampC, dynX, ih, hf]
  | anyM K l p ih => simp only [reSampC, dynX, ih, hf]
  | mapM K l f ih => simp only [reSampC, dynX, ih, hf]
  | consumeFirstM K l p mk ih => simp only [reSampC, dynX, ih, hf]
  | foldM K l z f ih =>
    have hS : ∀ k, gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (auCkAns w hw0)
        (_root_.ReductionDsl.foldML (fun x acc => wireEval (reSampC (pqBaseSampFn w hw0) f)
          (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) =
        gsupp pqAuthPrimIface auCkRawAns (_root_.ReductionDsl.foldML
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) :=
      fun k => by
        have h := gsupp_reSampC_auCk hw0 (Comp.foldM k l z f) ρ
        simpa only [reSampC, wireEval] using h
    simp only [reSampC, dynX, hf, hS, ih]

/-- **`exactX` → raw `dynX`** on `canonAuCkR.handle` (tight table, `reSampC` transfer). -/
theorem canonAuCk_handle_exactX_le_rawDynX (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (ρ : Env [CkStTy, (authCodec S).Q]) :
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCkR S b w hw0).handle ρ ≤
      dynX auCkRawAns (auCkRawTightSiteD w)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))).handle ρ := by
  have h := canonAuCkR_redOpsB S b w hw0
  simp only [redOpsB, Bool.and_eq_true] at h
  exact (auCk_exactX_le_dynX hw0 _ (compOps_of_compOpsB _ _ h.2.1) ρ).trans
    (dynX_reSampC_eq_ck hw0 _ ρ).le

/-! ## §3. Evaluator hooks -/

/-- The operator hook is interface-independent: reuse `auMkOpH`. -/
abbrev auCkOpH : OpHook := auMkOpH

/-- **Operator hook soundness** against the raw ck site weights (`(pqAuthEMF w).opX`). -/
theorem auCkOpH_ok (F : AuthKindFuels) (M L : ℕ) {w : ℕ} (hw : 64 ≤ w) :
    OpHookOK F M L (auCkRawTightSiteD w).f auCkOpH :=
  auMkOpH_ok F M L hw

/-- Sampler hook: charge `6`; index draws `≤ N`. -/
@[expose] def auCkSOut : (s : pqAuthPrimIface.smp.Samp) → BShp (pqAuthPrimIface.smp.sDom s) →
    Option (FuelPoly × BShp (pqAuthPrimIface.smp.sTy s))
  | .bool, _ => some (FuelPoly.const 6, ())
  | .index N, _ => some (FuelPoly.const 6, some ⟨N, 0⟩)
  | .base _, _ => some (FuelPoly.const 6, (⟨0, 0⟩ : BLin))

/-- Cap on the query bit length: `≤ 12` tag-index bits + structural domain bits. -/
@[expose] def bcapQCk (g : pqAuthPrimIface.Tag) (sh : BShp (pqAuthPrimIface.dom g)) : Option BLin :=
  (bcapS _ sh).map fun b => ⟨b.c + 12, b.kq⟩

/-- Query charge from a bit cap `a` on the encoded query (`w ≤ 192`). -/
@[expose] def auCkQFuel (g : pqAuthPrimIface.Tag) (a : BLin) : FuelPoly :=
  FuelPoly.lin (49 * a.c + 68 * auAuthPrimCapG authAnsCap g + 192 + 14306) (49 * a.kq)

/-- Query hook: charge from `bcapQCk`, answer leaves `≤ cap/9` (flat answer layouts only). -/
@[expose] def auCkQOut (g : pqAuthPrimIface.Tag) (sh : BShp (pqAuthPrimIface.dom g)) :
    Option (FuelPoly × BShp (pqAuthPrimIface.cod g)) :=
  if layFlat (pqAuthPrimAnsBridge.codLay g) then
    (bcapQCk g sh).map fun a => (auCkQFuel g a, capShp (auAuthPrimCapG authAnsCap g / 9) _)
  else none

theorem bcapQCk_ok {w : ℕ} (hw0 : 0 < w) (L : ℕ) (g : pqAuthPrimIface.Tag)
    (sh : BShp (pqAuthPrimIface.dom g)) (b : BLin) (x : (pqAuthPrimIface.dom g).denote)
    (hb : bcapQCk g sh = some b) (hx : BShpOK L _ sh x) :
    (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length ≤ b.eval L := by
  rw [← (pqAuthPrimQuerySer hw0).bits_eq g x]
  simp only [bcapQCk, Option.map_eq_some_iff] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  show ((authPTagDomSer (w := w) regQ_ge_13 g).bits x).length ≤ _
  rcases g with p | p
  · have hp := ptagIdx_encode_len_le p
    have hf := flatBits_le (w := w) regQ_ge_13 L _ (ptagDom_flat p) [] sh a x ha hx
    show (BitCodec.encode (ptagIdx p) ++
      (flatSer (w := w) regQ_ge_13 _ (ptagDom_flat p) []).bits x).length ≤ _
    simp only [List.length_append, BLin.eval] at hf ⊢
    omega
  · have hp := fmTagIdx_encode_len_le p
    have hf := flatBits_le (w := w) regQ_ge_13 L _ (fmTagDom_flat p) [] sh a x ha hx
    show (BitCodec.encode (fmTagIdx p) ++
      (flatSer (w := w) regQ_ge_13 _ (fmTagDom_flat p) []).bits x).length ≤ _
    simp only [List.length_append, BLin.eval] at hf ⊢
    omega

/-- **Concrete compute hooks** for raw `pqAuthPrimIface`. -/
@[expose] def auCkRawCH : CompHooks pqAuthPrimIface := ⟨auCkSOut, auCkQOut⟩

theorem auCkRawCH_ok (F : AuthKindFuels) (M L : ℕ) {w : ℕ} (hw0 : 0 < w) (hw2 : w ≤ 192) :
    CompHooksOK F M L auCkRawAns (auCkRawTightSiteD w) auCkRawCH := by
  refine ⟨fun s sh r hr x _ => ?_, fun g sh r hr x hx => ?_⟩
  · cases s with
    | bool =>
      simp only [auCkRawCH, auCkSOut, Option.some.injEq] at hr; subst hr
      exact ⟨by simp [auCkRawTightSiteD, FuelPoly.eval, FuelPoly.const], fun _ _ => trivial⟩
    | index N =>
      simp only [auCkRawCH, auCkSOut, Option.some.injEq] at hr; subst hr
      exact ⟨by simp [auCkRawTightSiteD, FuelPoly.eval, FuelPoly.const], fun y hy => by
        have := sampleIndex_le N y hy
        show y ≤ N + 0 * L; simpa using this⟩
    | base b =>
      simp only [auCkRawCH, auCkSOut, Option.some.injEq] at hr; subst hr
      refine ⟨by simp [auCkRawTightSiteD, FuelPoly.eval, FuelPoly.const], fun y _ => ?_⟩
      cases b <;> trivial
  · simp only [auCkRawCH, auCkQOut] at hr
    split at hr
    · rename_i hf
      simp only [Option.map_eq_some_iff] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      refine ⟨?_, fun y hy => capShp_ok L _ _ y hf hy⟩
      have hE := bcapQCk_ok hw0 L g sh a x ha hx
      show auCkRawBitsQ w g x ≤ (auCkQFuel g a).eval F M L
      unfold auCkRawBitsQ
      generalize (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length = E at hE ⊢
      have e2 : 49 * a.kq * L = 49 * (a.kq * L) := Nat.mul_assoc _ _ _
      simp only [auCkQFuel, FuelPoly.eval, FuelPoly.lin, BLin.eval] at hE ⊢
      rw [e2]
      omega
    · exact absurd hr (by simp)

/-! ## §4. State shape, environment, wrappers -/

/-- The dynX state shape of `canonAuCkR`: `prfCk = ((), (none, ((32, 32), fhst)))` with its own
local `authStShp` (`bshpBot g1m` on `sentOPKEvents` / `sentNoOPKEvents`, decoupled from `mkStBShp`)
and the remaining `fhst`, RO-AVL, root-AVL and shadow shapes shared with `mkStBShp`. -/
@[expose] def ckStBShp : BShp CkStTy :=
  let c0 : BLin := ⟨0, 0⟩
  let c32 : BLin := ⟨32, 0⟩
  let c15k : BLin := ⟨14564, 0⟩
  let c30k : BLin := ⟨30000, 0⟩
  let g200k : BLin := ⟨200000, 1⟩
  let g1m : BLin := ⟨1000000, 2⟩
  let dkShp : BLin × (BLin × BLin) := (c32, (c32, c32))
  let sessShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authSessionEntryTy) :=
    (bshpBot c0 _, (g200k, (g200k, (g200k, (g200k,
      ((), ((), ((), (c32, (c32, ((), ())))))))))))
  let authStShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) :=
    ((), ((), ((none, bshpBot c15k _),
      (bshpBot c30k _, (bshpBot c15k _,
        (sessShp, (bshpBot g1m _, (bshpBot g1m _,
          (bshpBot g1m _, (bshpBot g1m _, (bshpBot g1m _,
            (bshpBot g1m _, (bshpBot g1m _, (bshpBot g1m _,
              ((g200k, dkShp),
                (((g200k, g200k), (c32, c32)), bshpBot g200k _))))))))))))))))
  let fhstShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy) :=
    ((authStShp, mkStBShp.1.1.2.2.2.2.1.2), mkStBShp.1.1.2.2.2.2.2)
  let prfShp : BShp (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy) :=
    ((), (none, ((c32, c32), fhstShp)))
  ((prfShp, mkStBShp.1.2), mkStBShp.2)

/-- **dynX state invariant** of `canonAuCkR` at wire-byte scale `Lq`. -/
@[expose] def CkDynStInv (Lq : ℕ) (s : CkStTy.denote) : Prop :=
  BShpOK Lq CkStTy ckStBShp s

theorem CkDynStInv.mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) {s : CkStTy.denote} (hs : CkDynStInv L₁ s) :
    CkDynStInv L₂ s :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX.BShpOK.mono h CkStTy ckStBShp s hs

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore
