/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach  -- proof-setup: allow-public-import
public import Computational.Specifications.MainSecurity.RAMCore  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG

/-!
# `exactX` Foundation for `Auth.msgk` (`#18 PQ-AU-SIM-mk`) (`AuthMkSimDynXBase`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

For the canonical macro-free `canonAuMkR S b w hw0` over `(pqAuthEMF w, pqECNatPrfMkG w _ authAnsCap)`:

1. `MkStTy` (the state type of `canonAuMkR`) and the per-tag native answer guard `auMkAns`;
2. `auMkAns_gsuppFiniteAll` and **`auMk_compXB_exactX`** (`CompXB` with `X := exactX`);
3. the sharp bit-linear run-local site table `auMkBitsSiteD` and the **`exactX ≤ dynX`** bridge
   `auMk_exactX_le_dynX` for every `pqAuthMFOpB` computation (in particular all three phases of
   `canonAuMkR`, `canonAuMkR_{init,handle,finish}_exactX_le_dynX`);
4. Regime A (`w = 64`) / Regime B (`w = 192`) witnesses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqPrfMkIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.CompileSim (gsupp_bind_elim run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqPrfMk_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (mkH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfMkCapG auPrfMkCapG_le nativeAnsAG
  pqECNatPrfMkG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)

/-! ## §1. State type and answer guard -/

/-- State type of `canonAuMkR` (`(prfMkSt, (roAvl, rootAvl)), shadow`). -/
abbrev MkStTy : Ty pqAtomicSig :=
  .prod (.prod (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy) roBothAvlTy) shA

/-- Per-tag native answer guard on `reSampI pqPrfMkIface (pqBaseSampFn w hw0)`. -/
@[expose] def auMkAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) :=
  nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w hw0)) (auPrfMkCapG authAnsCap)

/-! ## §2. `GsuppFiniteAll` and `CompXB` -/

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

/-- **`GsuppFiniteAll` for `auMkAns w hw0`** (from `pqPrfMk_gsuppFiniteAll` and
`auPrfMkCapG authAnsCap g ≤ authAnsCap`). -/
theorem auMkAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) (auMkAns w hw0) := by
  intro α oa
  refine (pqPrfMk_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
    (gsupp_mono_ans (fun g _ y hy => ?_) oa)
  exact le_trans hy (auPrfMkCapG_le (by unfold authAnsCap; decide) g)

/-- **`CompXB` for `exactX`** on any `reSampI pqPrfMkIface (pqBaseSampFn w hw0)` computation under
`auMkAns w hw0` over `(pqAuthEMF w, pqECNatPrfMkG w hw6 authAnsCap)`. -/
theorem auMk_compXB_exactX {w : ℕ} (hw6 : 6 ≤ w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) Γ t) :
    CompXB (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) cm
      (exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) cm) :=
  compXB_exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
    (auMkAns_gsuppFiniteAll w (by omega)) cm

/-! ## §3. Run-local site table and `exactX ≤ dynX` -/

/-- Bit-linear query weight: `49 * |encode (toQ g x)| + 68 * auPrfMkCapG authAnsCap g + w + 14306`. -/
@[expose] def auMkBitsQ (w : ℕ) (hw0 : 0 < w) (g : (reSampI pqPrfMkIface (pqBaseSampFn w hw0)).Tag)
    (x : ((reSampI pqPrfMkIface (pqBaseSampFn w hw0)).dom g).denote) : ℕ :=
  49 * (BitCodec.encode (pqPrfMkAnsBridge.toQ g x)).length +
    68 * auPrfMkCapG authAnsCap g + w + 14306

theorem pqECNatPrfMkG_sampX_eq {w : ℕ} (hw6 : 6 ≤ w)
    (s : (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))).smp.Samp)
    (x : ((reSampI pqPrfMkIface (pqBaseSampFn w (by omega))).smp.sDom s).denote) :
    (pqECNatPrfMkG w hw6 authAnsCap).sampX s x = 6 :=
  pqECNatReSampG_sampX _ _ _ rfl _ _ s x

theorem pqECNatPrfMkG_queryX_le {w : ℕ} (hw6 : 6 ≤ w)
    (g : (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))).Tag)
    (x : ((reSampI pqPrfMkIface (pqBaseSampFn w (by omega))).dom g).denote) :
    (pqECNatPrfMkG w hw6 authAnsCap).queryX g x ≤ auMkBitsQ w (by omega) g x :=
  pqECNatReSampG_queryX_bits_le w (by omega) (pqBaseSampFn w (by omega)) rfl
    (Computational.Proofs.WordRAM.Native.PqQuerySer.pqPrfMkQuerySer hw6) (auPrfMkCapG authAnsCap) g x

/-- **Tight run-local site table**: operator calls charged by the *exact* `(pqAuthEMF w).opX`
(so downstream evaluators may use the sharp per-op bounds, e.g. `25` per word on byte equality),
samplers `6`, queries `auMkBitsQ`. -/
@[expose] def auMkTightSiteD (w : ℕ) (hw0 : 0 < w) :
    SiteD pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, auMkBitsQ w hw0⟩

/-- **`exactX ≤ dynX` (tight table)** for every `pqAuthMFOpB` computation. -/
theorem auMk_exactX_le_dynXT {w : ℕ} (hw6 : 6 ≤ w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) Γ t)
    (hOps : CompOps (fun o => pqAuthMFOpB o = true) cm) (ρ : Env Γ) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) cm ρ ≤
      dynX (auMkAns w (by omega)) (auMkTightSiteD w (by omega)) cm ρ :=
  exactX_le_dynX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
    (auMkTightSiteD w (by omega)) (auMkAns_gsuppFiniteAll w (by omega))
    (fun e _ => Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps
      (fun o => pqAuthMFOpB o = true) e)
    (fun e ρ he => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp
      (fun _ _ _ => le_refl _) e ρ (exprCalls_of_exprOps e he ρ))
    (fun s _ e ρ _ => le_of_eq (pqECNatPrfMkG_sampX_eq hw6 s (e.eval ρ)))
    (fun g _ e ρ _ => pqECNatPrfMkG_queryX_le hw6 g (e.eval ρ))
    cm ρ (sitesOK_of_compOps (auMkAns w (by omega)) cm hOps ρ)

/-- All three phases of `canonAuMkR` are `pqAuthMFOpB`. -/
theorem canonAuMkR_redOpsB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    redOpsB pqAuthMFOpB (canonAuMkR S b w hw0) = true := by
  dsimp only [canonAuMkR]
  rw [Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim.redOpsB_reSampR,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps.redOpsB_canonPrfMkR_pqAuthMFOpB]
  exact mkH_pqAuthMFOpB S b

/-- **Per-phase `exactX ≤ dynX` (tight table)** on `canonAuMkR`. -/
theorem canonAuMkR_exactX_le_dynXT (S : Setup) (b : QueryBudget) {w : ℕ} (hw6 : 6 ≤ w) :
    (∀ ρ, exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (canonAuMkR S b w (by omega)).init ρ ≤
      dynX (auMkAns w (by omega)) (auMkTightSiteD w (by omega))
        (canonAuMkR S b w (by omega)).init ρ) ∧
    (∀ ρ : Env [MkStTy, (SignalPqxdh.Costed.authCodec S).Q], exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (canonAuMkR S b w (by omega)).handle ρ ≤
      dynX (auMkAns w (by omega)) (auMkTightSiteD w (by omega))
        (canonAuMkR S b w (by omega)).handle ρ) ∧
    (∀ ρ : Env [MkStTy, .bool], exactX (auMkAns w (by omega)) (pqAuthEMF w)
        (pqECNatPrfMkG w hw6 authAnsCap) (canonAuMkR S b w (by omega)).finish ρ ≤
      dynX (auMkAns w (by omega)) (auMkTightSiteD w (by omega))
        (canonAuMkR S b w (by omega)).finish ρ) := by
  have h := canonAuMkR_redOpsB S b w (by omega)
  simp only [redOpsB, Bool.and_eq_true] at h
  exact ⟨fun ρ => auMk_exactX_le_dynXT hw6 _ (compOps_of_compOpsB _ _ h.1) ρ,
    fun ρ => auMk_exactX_le_dynXT hw6 _ (compOps_of_compOpsB _ _ h.2.1) ρ,
    fun ρ => auMk_exactX_le_dynXT hw6 _ (compOps_of_compOpsB _ _ h.2.2) ρ⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase
