/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimDynClose -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# Canonical `Auth.ck` (`#17 PQ-AU-SIM-ck`) Compiler Core (`AuthCkSimCore`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

`Auth.ck` analogue of the `Auth.int` core in `PqCanonAuthIntSim`: the `q_cap`-parametric
reachability contract `AuCkDynReachG` (a `Prop` bundle `q_cap ≤ n ∧ q_cap ≤ 2 ^ 20`, since every
per-phase fact is discharged by `AuthCkSimBase5` / `AuthCkSimDynClose` / `AuthCkSimFinClose`), and
the 2-kind `init` / `step` / `finish` `PhaseOKG ∧ touched < canonSpace` cores `auCk_init_core`,
`auCk_step_core`, `auCk_fin_core` at reachable states `AuCkReach S b q_cap (c0 + c1) s`, all under
`ParamAuthSide` (non-vacuous at Regime A `w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`
with `q_cap = 2 ^ 20`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMSnapshot RAMWidthOK ramRunPhase
  runnerIOK stepFuel)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty iterM foldML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authQT authRT pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit compileRedB gsupp_bind_elim
  run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (ckH_phases_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t boolSer_t unitSer_t)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (bool_layOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  boolLay boolSer bool_layEnc pbPairLay pbPair_layEnc pbPair_layOK unitSer valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_tS_le
  layW_authQ layW_bool layW_pbPair natFinishPC natHandlePC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuCkNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonAuCkG_redGenOK1HT
  canonAuCk_hp_le_hm canonSpace_lt_two_pow_w_of_ramWidthOK natFin_phaseOKG_and_touched_at
  natInit_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon1Hp
  pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK
  pqCanonLayoutOK pqCanonTSMax q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0 ParamAuthSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a (AuCkReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (canonAuCk_finish_ok
  canonAuCk_handle_ok canonAuCk_init_fitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv (auCkReach_ckDynStInv auCk_encQ_div_le
  auCk_lq_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimDynClose (canonAuCkR_costAtS_off_le
  canonAuCkR_costAtS_on_le canonAuCk_finish_exactX_le_ckXF canonAuCk_handle_exactX_off_le_cOff
  canonAuCk_handle_exactX_on_le_cOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (canonAuCk_init_exactX_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (CkDynStInv
  auCkAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0 (auCk_boolSer_tS_le auCk_cAOut_len_le
  auCk_stepFuel_off_arith auCk_stepFuel_on_arith auCk_tB_off_le_delta1 auCk_tB_off_sum_le
  auCk_tB_on_le_delta0 auCk_tB_on_sum_le auCk_tSF_max_le canonAuthHeadlineFuels_ckKs
  compilePhase_natHandlePC_indep_t compQFit_true gsupp_mem_bind gsupp_mem_pure
  phaseFuel_canonAuCkNatRC_step phaseOKG_mono_rel stepFuel_pqCanonKindList_one
  stepFuel_pqCanonKindList_zero wordsFor_mono_len)

/-! ## §1. Public Answer/Domain Predicates & Dynamic Reachability Contracts (`AuCkDynReach`) -/

/-- Per-tag native answer guard on `kiPrJ w hw0` (verbatim `AuthCkSimFinX.auCkAns`). -/
abbrev auCkAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiPrJ w hw0) :=
  AuthCkSimFinX.auCkAns w hw0

/-- Domain predicate on `pqAuthPrimIface` (verbatim `AuthCkSimBase1.AuCkShortDom0`). -/
abbrev AuCkShortDom : (t : AuthPTag) → t.dom.denote → Prop := AuCkShortDom0

/-- **`q_cap`-parametric dynamic reachability contract for `canonAuCkR`.**

All per-phase facts (fits, `exactX`, response bounds, `compQFit`, reachability) are discharged
unconditionally by `AuthCkSimBase5` + `AuthCkSimDynClose` + `AuthCkSimFinClose`, with the 2-kind
reachable-state predicate `AuCkReach S b q_cap (c0 + c1)`. The only remaining data is the query
cap `q_cap`: `q_cap ≤ n` (wire) and `q_cap ≤ 2 ^ 20` (closers' `Lq = q_cap / 9 ≤ 116508` and the
short-domain `compQFit`). Non-vacuous at Regime A (`n = q_cap = 2 ^ 20`) and Regime B
(`n = 2 ^ 130`, `q_cap = 2 ^ 20`). -/
structure AuCkDynReachG (S : Setup) (b : QueryBudget) {w n : ℕ} (q_cap : ℕ)
    (_hSide : ParamAuthSide S b w n) : Prop where
  hqn : q_cap ≤ n
  hq20 : q_cap ≤ 2 ^ 20

/-- Headline `UnboundedAuthSide` specialization at `q_cap := n`. -/
abbrev AuCkDynReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : Prop :=
  AuCkDynReachG S b n (AuthCkSimBase1.UnboundedAuthSide.toParam hs)

/-- The headline certificate holds outright (`n ≤ ramWireMax = 2 ^ 20` from `UnboundedAuthSide`). -/
theorem auCkDynReach_of {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuCkDynReach S b hs :=
  ⟨le_rfl, hs.2.2.1⟩

/-! ## §2. Static `compQFit`, `GsuppFiniteAll`, Layout, `InOK`, Deserializer/Serializer, & Fuel Lemmas -/

section StaticHelpers

/-- Monotonicity of `gsupp` in the answer predicate `A`. -/
theorem gsupp_mono_ans {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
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

private theorem iterM_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (step : α → OracleComp (unifSpec + wireSpec I) α) :
    ∀ (j : ℕ) (a₀ : α), gsupp I A₁ (iterM step j a₀) ⊆ gsupp I A₂ (iterM step j a₀)
  | 0, a₀ => gsupp_mono_ans hImp (pure a₀)
  | j + 1, a₀ => by
      intro v hv
      change v ∈ gsupp I A₁ (step a₀ >>= fun a₁ => iterM step j a₁) at hv
      obtain ⟨a₁, ha₁, hv₁⟩ := gsupp_bind_elim hv
      exact gsupp_mem_bind A₂ _ _ a₁ (gsupp_mono_ans hImp _ ha₁)
        (iterM_gsupp_mono hImp step j a₁ hv₁)

private theorem foldML_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α β : Type} (step : α → β → OracleComp (unifSpec + wireSpec I) β) :
    ∀ (xs : List α) (z₀ : β), gsupp I A₁ (foldML step z₀ xs) ⊆ gsupp I A₂ (foldML step z₀ xs)
  | [], z₀ => gsupp_mono_ans hImp (pure z₀)
  | x :: xs, z₀ => by
      intro v hv
      change v ∈ gsupp I A₁ (step x z₀ >>= fun z₁ => foldML step z₁ xs) at hv
      obtain ⟨z₁, hz₁, hv₁⟩ := gsupp_bind_elim hv
      exact gsupp_mem_bind A₂ _ _ z₁ (gsupp_mono_ans hImp _ hz₁)
        (foldML_gsupp_mono hImp step xs z₁ hv₁)

/-- **`compQFit` is antitone in `A` (`A₁ ⊆ A₂`) and monotone in `Q` (`Q₁ ⊆ Q₂`)!** -/
theorem compQFit_mono_ans_dom {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A₁ A₂ : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hA : ∀ g x y, A₁ g x y → A₂ g x y) (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A₂ Q₁ cm ρ → compQFit A₁ Q₂ cm ρ := by
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
      intro ρ ⟨hc, hk⟩
      exact ⟨ihc ρ hc, fun x hx => ihk (.cons x ρ) (hk x (gsupp_mono_ans hA _ hx))⟩
  | ite b c d ihc ihd =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢
      · exact ihc ρ h
      · exact ihd ρ h
  | caseOpt e n s ihn ihs =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h
      · exact ihn ρ h
      · exact ihs _ h
  | caseSum e l r ihl ihr =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h
      · exact ihl _ h
      · exact ihr _ h
  | iter m e body ihb =>
      intro ρ h j hj a ha
      exact ihb (.cons a ρ) (h j hj a (iterM_gsupp_mono hA _ j (e.eval ρ) ha))
  | findM K l p ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | anyM K l p ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | mapM K l fn ihf =>
      intro ρ h x hx; exact ihf (.cons x ρ) (h x hx)
  | consumeFirstM K l p _ ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | foldM K l z fn ihf =>
      intro ρ h j hj x hx acc hacc
      exact ihf (.cons x (.cons acc ρ))
        (h j hj x hx acc (foldML_gsupp_mono hA _ ((l.eval ρ).take j) (z.eval ρ) hacc))

set_option linter.unnecessarySeqFocus false in
private theorem compReq_pqECNatAuthPrimG_eq (w : ℕ) (hw : 0 < w) (m cap : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) Γ t),
      compReq (pqAuthEMF w) (pqECNatAuthPrim w hw cap) cm =
        compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw m) cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [compReq, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compReq, ih1, ih2] <;> rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [compReq, ih] <;> rfl

/-- `CompXB` for `exactX` on any `kiPrJ w hw0` computation under `auCkAns w hw0`. -/
theorem auCk_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) :
    CompXB (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm
      (exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm) :=
  compXB_exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
    (auCkAns_gsuppFiniteAll w hw0) cm

/-- Static frame-slot requirement bounds `compReq ≤ 2000000` across all 3 phases of `canonAuCkR`. -/
theorem auCk_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := canonAuCkR S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  have hw0 : 0 < w := by omega
  obtain ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩⟩ :=
    ckH_phases_le (cap := authAnsCap) S b tightWidths hw64 hw0
  exact ⟨(compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap
      (canonAuCkR S b w hw0).init).symm.trans_le r1,
    (compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap
      (canonAuCkR S b w hw0).handle).symm.trans_le r2,
    (compReq_pqECNatAuthPrimG_eq w hw0 authAnsCap authAnsCap
      (canonAuCkR S b w hw0).finish).symm.trans_le r3⟩

/-- `LayoutOK` across `init`, `handle`, and `finish` of `canonAuCkR` (`room ≤ 2000000`). -/
theorem auCk_layoutOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (nIO : ℕ) :
    let hw0 : 0 < w := by omega
    let R := canonAuCkR S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.init) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.handle) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.finish) := by
  obtain ⟨r1, r2, r3⟩ := auCk_compReq_le S b hw64
  exact ⟨pqCanonLayoutOK r1, pqCanonLayoutOK r2, pqCanonLayoutOK r3⟩

/-- `InOK w (pqCanonHB w nIO) bs` for any bitstring `bs` with `bs.length ≤ nIO` under `RAMWidthOK`. -/
theorem inOK_pqCanonHB_of_len_le {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hn_lt : bs.length < 2 ^ w := by
    unfold canonSpace at hsp
    omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf := wordsFor_mono_len hw0 hbs
  dsimp only [pqCanonHB, pqCanonFB]
  omega

/-- Deserializer `ndesSlopeTD` bounds for `pbPairLay 32 32`, `boolLay`, and `authQLay`
(`w ≤ 192`). -/
theorem pbPairLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD (pbPairLay 32 32) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (pbPairLay 32 32) + 2 ≤ 70 := by decide
  have hc : layConst (pbPairLay 32 32) ≤ 29000 := by decide
  have hm : (laySlope (pbPairLay 32 32) + 2) * len ≤ 70 * nIO :=
    Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]
  omega

theorem boolLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 70 * (nIO + 1) + 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]
  simp only [boolLay, ndesSlopeTD, laySlope, layConst]
  omega

theorem authQLay_ndesSlopeTD_le {S : Setup} {w n : ℕ} (hw192 : w ≤ 192) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) :
    ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 := by
  have h0 : (BitCodec.encode t).length ≤ n := ht
  have h1 := authQ_ndesSlopeTD_le (w := w) t h0
  change ndesSlopeTD authQLay w (BitCodec.encode t).length ≤ 70 * (n + 1) + 30000
  omega

/-- `(authGame S).kind t` is `0` or `1`, matching `(authQueryKind t).val`. -/
theorem authGame_kind_Zero_or_One (S : Setup) (t : AuthQuery S) :
    ((authGame S).kind t = 0 ↔ authQueryKind t = 0) ∧
    ((authGame S).kind t ≠ 0 ↔ (authGame S).kind t = 1 ∧ authQueryKind t = 1) := by
  have hlt : (authQueryKind t).val < 2 := (authQueryKind t).isLt
  have hkeq : (authGame S).kind t = (authQueryKind t).val := rfl
  rcases h : authQueryKind t with ⟨_ | _ | k, hk⟩
  · simp [hkeq, h]
  · simp [hkeq, h]
  · omega

/-- Online (`kind = 0`) step-fuel bound against `stepFuel w tStep F.ckKs (authGame S) t`. -/
theorem auCk_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    let R := canonAuCkR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuCkNatRC S b hw64 n F
    let s := (canonAuthSplitNums S b).ck
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost +
        (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1)))
      (10725 * s.cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
    let tS := 480005010
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.ckKs (authGame S) t := by
  have h1 := phaseFuel_canonAuCkNatRC_step S b hw64 n (canonAuCkR S b w hw0).handle
  have h2 := canonAuthHeadlineFuels_ckKs S b n
  have h3 := stepFuel_pqCanonKindList_zero w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuCkR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).ck (authGame S) t hk0
  have heq : stepFuel w
      (phaseFuel 35 (canonAuCkNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).step
        (canonAuCkR S b w hw0).handle)
      (canonAuthHeadlineFuels S b n).ckKs (authGame S) t =
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * (canonAuCkR S b w hw0).handle.cost +
            (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * (canonAuthSplitNums S b).ck.cOn +
        4000000000 * (authKindCounts b 0 + 1) + 280 * (n + 1) + 6800050000) +
        runnerIOK * (((authGame S).encQ t).length / w + 1)) :=
    (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  exact le_trans
    (auCk_stepFuel_on_arith ((canonAuCkR S b w hw0).handle.cost)
      b.q_total (canonAuthSplitNums S b).ck.cOn (authKindCounts b 0) n
      (runnerIOK * (((authGame S).encQ t).length / w + 1)))
    (le_of_eq heq.symm)

/-- Offline (`kind ≠ 0`) step-fuel bound against `stepFuel w tStep F.ckKs (authGame S) t`. -/
theorem auCk_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let R := canonAuCkR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuCkNatRC S b hw64 n F
    let s := (canonAuthSplitNums S b).ck
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10835 * s.cOff + 30 * (n + 1) + 400000000)
    let tS := 150000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.ckKs (authGame S) t := by
  have hk1_eq : (authGame S).kind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp hk1).1
  have h1 := phaseFuel_canonAuCkNatRC_step S b hw64 n (canonAuCkR S b w hw0).handle
  have h2 := canonAuthHeadlineFuels_ckKs S b n
  have h3 := stepFuel_pqCanonKindList_one w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuCkR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).ck (authGame S) t
    hk1_eq
  have heq : stepFuel w
      (phaseFuel 35 (canonAuCkNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).step
        (canonAuCkR S b w hw0).handle)
      (canonAuthHeadlineFuels S b n).ckKs (authGame S) t =
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * (canonAuCkR S b w hw0).handle.cost +
            (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * (canonAuthSplitNums S b).ck.cOff + 400000000 + 100 * (n + 1) + 400000) +
        runnerIOK * (((authGame S).encQ t).length / w + 1)) :=
    (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  exact le_trans
    (auCk_stepFuel_off_arith ((canonAuCkR S b w hw0).handle.cost)
      b.q_total (canonAuthSplitNums S b).ck.cOff n
      (runnerIOK * (((authGame S).encQ t).length / w + 1)))
    (le_of_eq heq.symm)

end StaticHelpers

/-! ## §3. Core 2-Kind Phase Closers, `auCkPhaseFacts`, & `#10` (`AUTH-MKINT`) Exports -/

section PhaseAndResExports

/-- Heap parameters `(Δ_init, Δ_0, Δ_1, Hm)` for `canonAuCkR`. -/
@[expose] def auCkDeltaInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuCkR S b w hw0).init.cost + 1000000000)

@[expose] def auCkDelta0 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).ck 0

@[expose] def auCkDelta1 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).ck 1

@[expose] def auCkHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

/-- Universal `hp2Kind + Δ_fin ≤ auCkHm` bound for `canonAuCkR` under `ParamAuthSide`
(holds at BOTH Regime A `w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`!). -/
theorem auCk_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hSide : ParamAuthSide S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    hp2Kind (pqCanonHB w (authNIO n)) (auCkDeltaInit S b w hw0 n)
      (auCkDelta0 S b n) (auCkDelta1 S b n) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) +
        (35 * (canonAuCkR S b w hw0).finish.cost + (canonAuthHeadlineFuels S b n).ckXF)) ≤
      auCkHm S b n := by
  have hw0 : 0 < w := by have := hSide.1.1; omega
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have h := canonAuCk_hp_le_hm (n := n) S b hw0 hq192 hc0 hc1
  dsimp only [pqCanon1Hp, canonAuthHeadlineFuels, canonAuthNatFuels] at h ⊢
  dsimp only [hp2Kind, auCkDeltaInit, auCkDelta0, auCkDelta1, auCkHm]
  generalize (canonAuCkR S b w hw0).init.cost = ci at h ⊢
  generalize (canonAuCkR S b w hw0).finish.cost = cf at h ⊢
  generalize (canonAuthSplitNums S b).ck = sp at h ⊢
  generalize pqCanonHB w (authNIO n) = hb at h ⊢
  generalize pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n = hm at h ⊢
  omega

set_option linter.style.haveILetI false in
/-- **Core `init` `PhaseOKG ∧ (touched < canonSpace)`** for `canonAuCkR` under `ParamAuthSide`, at
any input `x` with `|cIn.encode x| ≤ authNIO n` and `|x.1|, |x.2| ≤ 2 ^ 20`. -/
theorem auCk_init_core {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : ParamAuthSide S b w n) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n)
    (hx20 : x.1.length ≤ 2 ^ 20 ∧ x.2.length ≤ 2 ^ 20) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := by omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuCkR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) R
      (canonAuCkNatRC S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auCkAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((ckWire (authGame S)).cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((ckWire (authGame S)).withBridge (wireBridgeT (kiPrJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n)
            (auCkDelta0 S b n) (auCkDelta1 S b n) 0 0 (auCkHm S b n) R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((ckWire (authGame S)).cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw192 : w ≤ 192 := hSide.1.2
  have hw0 : 0 < w := by omega
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let nIO := authNIO n
  let R := canonAuCkR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  have hGen := canonAuCkG_redGenOK1HT S b hw64 hw192
  have hgI := hGen.init (auCk_compXB_exactX w hw0 R.init)
  obtain ⟨_, _, _⟩ := auCk_compReq_le S b hw64
  obtain ⟨hLayI, _, _⟩ := auCk_layoutOK S b hw64 nIO
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWI := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hSide.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max
  have hHm0 : pqCanonHB w nIO + auCkDeltaInit S b w hw0 n ≤ auCkHm S b n := by
    have h0 := auCk_hp2Kind_add_fin_le_hm hSide (Nat.zero_le _) (Nat.zero_le _)
    dsimp only at h0
    rw [hp2Kind_zero] at h0
    exact Nat.le_of_add_right_le h0
  have hxEnc : (ckWire (authGame S)).cIn.encode x = layEnc sEnc (pbPairLay 32 32) x :=
    (pbPair_layEnc 32 32 x).symm
  have hinI : InOK w (pqCanonHB w nIO) ((ckWire (authGame S)).cIn.encode x) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hx
  have hxFit : ValFitsW w sEnc (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) x :=
    valFitsW_of_noNatList sEnc (pbPairLay 32 32) rfl x (by rw [← hxEnc]; exact hinI.1)
  have htDI : ndesSlopeTD (pbPairLay 32 32) w ((ckWire (authGame S)).cIn.encode x).length ≤
      70 * (nIO + 1) + 30000 := pbPairLay_ndesSlopeTD_le hw192 hx
  have hxI : exactX (auCkAns w hw0) E EC R.init (.cons x .nil) ≤ 1000000000 :=
    canonAuCk_init_exactX_le hw64 hw192 S b x
      ⟨by have h := hx20.1; norm_num at h; omega, by have h := hx20.2; norm_num at h; omega⟩
  have htBI : (35 * R.init.cost + exactX (auCkAns w hw0) E EC R.init (.cons x .nil)) ≤
      35 * R.init.cost + 1000000000 := Nat.add_le_add_left hxI _
  have hfitsI : compFitsW w sEnc (auCkAns w hw0) R.init (.cons x .nil) :=
    canonAuCk_init_fitsW hSide x hx
  have hBoth := natInit_phaseOKG_and_touched_at (I := kiPrJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCkAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (pqCanonHB w nIO + auCkDeltaInit S b w hw0 n) (auCkHm S b n) 1000000000
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 (canonAuCkNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).init R.init)
    hB (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) rfl (unitSer w []) (unitSer_t w [])
    R.init hgI le_rfl
    ((ckWire (authGame S)).withBridge (wireBridgeT (kiPrJ w hw0))).cAIn.decodeOut
    hWI hLayI le_rfl hHm0
    ((ckWire (authGame S)).cIn.encode x) hinI hxEnc (pbPair_layOK 32 32 x) hxFit htDI
    (unitSer_tS_le w) (fun _ => rfl) htBI le_rfl hfitsI
  refine ⟨?_, hBoth.2⟩
  exact phaseOKG_mono_rel hBoth.1 fun _ _ ⟨hd, hinv⟩ =>
    ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩

set_option linter.style.haveILetI false in
/-- **Core `step` (`handle`) `PhaseOKG ∧ (touched < canonSpace) ∧ (out = encode (decR t out))`**
at 2-kind `(c0, c1)` state under `ParamAuthSide`. -/
theorem auCk_step_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : ParamAuthSide S b w n) (D : AuCkDynReachG S b q_cap hSide)
    (snap : RAMSnapshot numRegs) (s : (canonAuCkR S b w (by have := hSide.1.1; omega)).σ.denote)
    (t : AuthQuery S)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 < b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auCkDeltaInit S b w (by have := hSide.1.1; omega) n)
      (auCkDelta0 S b n) (auCkDelta1 S b n) c0 c1 (auCkHm S b n)
      (canonAuCkR S b w (by have := hSide.1.1; omega)).σ snap s)
    (hR : AuCkReach S b q_cap (c0 + c1) s) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := by omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuCkR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuCkNatRC S b hw64 n F
    let fuel := stepFuel w (phaseFuel 35 rc.step R.handle) F.ckKs (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc (auCkAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.step R.handle)
      fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n)
            (auCkDelta0 S b n) (auCkDelta1 S b n) c0' c1' (auCkHm S b n) R.σ p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.step R.handle)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.step R.handle)
          fuel snap ((authGame S).encQ t)) →
      out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw192 : w ≤ 192 := hSide.1.2
  have hw0 : 0 < w := by omega
  let nIO := authNIO n
  let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
  let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
  have hc0' : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0
    · have := hk0 h0; omega
    · exact hc0
  have hc1' : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0
    · omega
    · have := hk1 h0; omega
  have hlen_n : ((authGame S).encQ t).length ≤ n := le_trans hlen D.hqn
  have hn_le_nIO := authNIO_ge_n n
  have hinS : InOK w (pqCanonHB w nIO) ((authGame S).encQ t) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 (le_trans hlen_n hn_le_nIO)
  have htDS : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    authQLay_ndesSlopeTD_le hw192 t hlen_n
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hSide.2.2.2
  have hqFit : ValFitsW w sEnc authQT ((authCodec S).qenc t) :=
    authQ_valFitsW_of_fits hSide.2.2.1 hw64 t (by
      unfold Fits canonSpace at *
      have : (BitCodec.encode t).length ≤ n := hlen_n
      omega)
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 480005010 else 150000
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then 20000000 else 3000
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    dsimp only [tS, pqCanonTSMax]
    split_ifs <;> omega
  have hWS := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hBS := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hnoDh, hrlen⟩
    dsimp only [tS]
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hrlen
      have h24 := authRSer_tS_le w t hnoDh hrlen
      omega
    · simp only [h0, ↓reduceIte] at hrlen
      have h24 := authRSer_tS_le w t hnoDh hrlen
      omega
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let R := canonAuCkR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuCkNatRC S b hw64 n F
  let sp := (canonAuthSplitNums S b).ck
  let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have hHm' : hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n)
      (auCkDelta0 S b n) (auCkDelta1 S b n) c0' c1' ≤ auCkHm S b n :=
    Nat.le_of_add_right_le (auCk_hp2Kind_add_fin_le_hm hSide hc0' hc1')
  have hGen := canonAuCkG_redGenOK1HT S b hw64 hw192
  have hgS := hGen.handleAt (auCk_compXB_exactX w hw0 R.handle)
  obtain ⟨_, _, _⟩ := auCk_compReq_le S b hw64
  obtain ⟨_, hLayS, _⟩ := auCk_layoutOK S b hw64 nIO
  have hOk := canonAuCk_handle_ok hSide D.hqn hsum hR t hlen
  have hFitsS : compFitsW w sEnc (auCkAns w hw0) R.handle ρ := hOk.1
  have hGs : ∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval R.handle ρ),
      NoDhSecretsAuth v.1 ∧ AuCkReach S b q_cap (c0 + c1 + 1) v.2 ∧
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
        (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000) :=
    hOk.2.2.1
  have hDyn : CkDynStInv (q_cap / 9) s := auCkReach_ckDynStInv hR
  have hq9 : ((authGame S).encQ t).length / 9 ≤ q_cap / 9 := auCk_encQ_div_le t hlen
  have hL9 : q_cap / 9 ≤ 116508 := auCk_lq_le q_cap D.hq20
  have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost R.handle ρ)
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1)))
        (10725 * sp.cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1))
    else
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10835 * sp.cOff + 30 * (n + 1) + 400000000)
  have hPG : ∀ v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval R.handle ρ), Pser v.1 := by
    intro v hv
    obtain ⟨hnoDh, -, h2e7, h3k⟩ := hGs v hv
    refine ⟨hnoDh, ?_⟩
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]; exact h2e7
    · simp only [h0, ↓reduceIte]
      exact h3k ((authGame_kind_Zero_or_One S t).2.mp h0).2
  have htB_ok : 35 * costAtS R.handle ρ + exactX (auCkAns w hw0) E EC R.handle ρ ≤ tB := by
    dsimp only [tB]
    by_cases h0 : (authGame S).kind t = 0
    · have hk_on : authQueryKind t = 0 := (authGame_kind_Zero_or_One S t).1.mp h0
      have hc_on := canonAuCkR_costAtS_on_le S b w hw0 s t hk_on
      have hxS : exactX (auCkAns w hw0) E EC R.handle ρ ≤
          min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
            (8800 * sp.cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) :=
        canonAuCk_handle_exactX_on_le_cOn S b n hw64 hw192 t h0 hDyn hq9 hL9
      simp only [h0, ↓reduceIte]
      exact le_min
        (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
        (le_trans (Nat.add_le_add hc_on (le_trans hxS (Nat.min_le_right _ _)))
          (auCk_tB_on_sum_le sp.cOn m0 n))
    · have hk_off : authQueryKind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp h0).2
      have hc_off := canonAuCkR_costAtS_off_le S b w hw0 s t hk_off
      have hxS : exactX (auCkAns w hw0) E EC R.handle ρ ≤
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (10800 * sp.cOff + 30 * (n + 1) + 400000000) :=
        canonAuCk_handle_exactX_off_le_cOff S b n hw64 hw192 t h0 hDyn hq9 hL9
      simp only [h0, ↓reduceIte]
      exact le_min
        (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
        (le_trans (Nat.add_le_add hc_off (le_trans hxS (Nat.min_le_right _ _)))
          (auCk_tB_off_sum_le sp.cOff n))
  have hΔ_ok : hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n)
      (auCkDelta0 S b n) (auCkDelta1 S b n) c0 c1 + (tD + tB) ≤
      hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n)
        (auCkDelta0 S b n) (auCkDelta1 S b n) c0' c1' := by
    dsimp only [c0', c1', tB, tD]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      rw [← hp2Kind_step_zero]
      exact Nat.add_le_add_left (auCk_tB_on_le_delta0 S b n _ (Nat.min_le_right _ _)) _
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      rw [← hp2Kind_step_nonzero]
      exact Nat.add_le_add_left (auCk_tB_off_le_delta1 S b n _ (Nat.min_le_right _ _)) _
  have hfuel_ok :
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.ckKs (authGame S) t := by
    dsimp only [natHandlePC, tD, tB, tS]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]
      exact auCk_stepFuel_ge_on S b hw64 (hw0 := hw0) n t h0
    · simp only [h0, ↓reduceIte]
      exact auCk_stepFuel_ge_off S b hw64 (hw0 := hw0) n t h0
  have hCodeEq : compilePhase w E EC rc.step R.handle =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) R.handle :=
    compilePhase_natHandlePC_indep_t hw0 E EC (pqCanonFB w nIO) (compReq E EC R.handle) F.ckXS
      (compLen E EC R.handle) F.ckTDS F.ckTSS tD tS authQLay (layW_authQ hw64) (authRSer w []) 3
      R.handle
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := by
    intro r ⟨hnoDh, _⟩
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hBS_any : auCkHm S b n + tS ≤ B_any := le_trans hBS (Nat.le_max_left _ _)
  have hStepDec := natStep_phaseOKG_and_touched_at (I := kiPrJ w hw0)
    (B := B_any) hw0 RAMMacros.none sEnc (auCkAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
    (hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n) (auCkDelta0 S b n)
      (auCkDelta1 S b n) c0 c1)
    (hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n) (auCkDelta0 S b n)
      (auCkDelta1 S b n) c0' c1')
    (auCkHm S b n) 0 tB tD tS
    (stepFuel w (phaseFuel 35 rc.step R.handle) F.ckKs (authGame S) t)
    hBS_any authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    R.handle hgS le_rfl ((authCodec S).rdec t) ((authGame S).decR t) Pser hPG
    hWS hLayS hΔ_ok hHm' htS_ok hOut_dec snap hsnap_any hInv
    ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
    htDS htB_ok hfuel_ok hFitsS
  have hStepRaw := natStep_phaseOKG_and_touched_at (I := kiPrJ w hw0)
    (B := B_any) hw0 RAMMacros.none sEnc (auCkAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
    (hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n) (auCkDelta0 S b n)
      (auCkDelta1 S b n) c0 c1)
    (hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n) (auCkDelta0 S b n)
      (auCkDelta1 S b n) c0' c1')
    (auCkHm S b n) 0 tB tD tS
    (stepFuel w (phaseFuel 35 rc.step R.handle) F.ckKs (authGame S) t)
    hBS_any authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
    R.handle hgS le_rfl (fun r => (authRSer w []).bits r) id Pser hPG
    hWS hLayS hΔ_ok hHm' htS_ok (fun _ _ => rfl) snap hsnap_any hInv
    ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
    htDS htB_ok hfuel_ok hFitsS
  refine ⟨?_, ?_, ?_⟩
  · rw [hCodeEq]
    exact hStepDec.1
  · intro hsnap_tch out c_end ho
    rw [hCodeEq] at ho
    exact (natStep_phaseOKG_and_touched_at (I := kiPrJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCkAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
      (hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n) (auCkDelta0 S b n)
        (auCkDelta1 S b n) c0 c1)
      (hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n) (auCkDelta0 S b n)
        (auCkDelta1 S b n) c0' c1')
      (auCkHm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.step R.handle) F.ckKs (authGame S) t)
      hBS authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      R.handle hgS le_rfl ((authCodec S).rdec t) ((authGame S).decR t) Pser hPG
      hWS hLayS hΔ_ok hHm' htS_ok hOut_dec snap hsnap_tch hInv
      ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
      htDS htB_ok hfuel_ok hFitsS).2 ho
  · intro out c_end ho
    rw [hCodeEq] at ho
    obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCkAns w hw0) (fun _ _ => True) _ _
        snap ((authGame S).encQ t) R.handle ρ id _ hStepRaw.1 (compQFit_true _ _ _)
        (wireAnsPred (auCkAns w hw0)) (fun _ _ _ _ hy => hy) (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
    have hnoDh := (hGs v hvg).1
    rw [hout_eq, authRSer_bits w [] t hnoDh, authGame_decR_encode]

set_option linter.style.haveILetI false in
/-- **Core `finish` `PhaseOKG ∧ (touched < canonSpace) ∧ (cOut.decode = some)`** at 2-kind `(c0, c1)`
state under `ParamAuthSide`. -/
theorem auCk_fin_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : ParamAuthSide S b w n) (D : AuCkDynReachG S b q_cap hSide)
    (snap : RAMSnapshot numRegs) (s : (canonAuCkR S b w (by have := hSide.1.1; omega)).σ.denote)
    (bv : Bool)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 ≤ b.q_total)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auCkDeltaInit S b w (by have := hSide.1.1; omega) n)
      (auCkDelta0 S b n) (auCkDelta1 S b n) c0 c1 (auCkHm S b n)
      (canonAuCkR S b w (by have := hSide.1.1; omega)).σ snap s)
    (hR : AuCkReach S b q_cap (c0 + c1) s) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := by omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuCkR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) R
      (canonAuCkNatRC S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auCkAns w hw0) R0.finishP R0.tFin snap
      ((ckWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        ((ckWire (authGame S)).withBridge (wireBridgeT (kiPrJ w hw0))).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap
            ((ckWire (authGame S)).cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap
          ((ckWire (authGame S)).cAOut.encode bv)) →
      ∃ o' tail, (ckWire (authGame S)).cOut.decode out = some (o', tail)) := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw192 : w ≤ 192 := hSide.1.2
  have hw0 : 0 < w := by omega
  let nIO := authNIO n
  have htSF_max := auCk_tSF_max_le nIO
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hSide.2.2.2
  have hBF := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSF_max
  have hbs_len := auCk_cAOut_len_le (S := S) hSide.2.1 bv
  have hinF := inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hbs_len
  have htDF : ndesSlopeTD boolLay w ((ckWire (authGame S)).cAOut.encode bv).length ≤
      70 * (nIO + 1) + 30000 := boolLay_ndesSlopeTD_le hw192 bv
  have htSF := auCk_boolSer_tS_le w nIO
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  let R := canonAuCkR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  have hGen := canonAuCkG_redGenOK1HT S b hw64 hw192
  have hgF := hGen.finish (auCk_compXB_exactX w hw0 R.finish)
  obtain ⟨_, _, hLayF⟩ := auCk_layoutOK S b hw64 nIO
  have hΔF := auCk_hp2Kind_add_fin_le_hm hSide hc0 hc1
  dsimp only at hΔF
  have _hsum := hsum
  have hxF : exactX (auCkAns w hw0) E EC R.finish (.cons s (.cons bv .nil)) ≤ F.ckXF :=
    canonAuCk_finish_exactX_le_ckXF hw64 hw192 S b n s bv (auCkReach_ckDynStInv hR)
  have htBF : 35 * R.finish.cost + exactX (auCkAns w hw0) E EC R.finish (.cons s (.cons bv .nil)) ≤
      35 * R.finish.cost + F.ckXF :=
    Nat.add_le_add_left hxF _
  have hFitsF : compFitsW w sEnc (auCkAns w hw0) R.finish (.cons s (.cons bv .nil)) :=
    (canonAuCk_finish_ok hSide D.hqn hR bv).1
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) F.ckXF
    (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) (boolSer w []) 3
  have hlBF : (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.finish := hgF.toGenOKCF.1 _ _ _
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := auCkAns w hw0) (cm := R.finish)
    (natDesSerOK_finishVR_at (I := kiPrJ w hw0) hw0 RAMMacros.none
      sEnc (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      (hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n) (auCkDelta0 S b n)
        (auCkDelta1 S b n) c0 c1)
      (auCkHm S b n) F.ckXF (compLen E EC R.finish)
      (35 * R.finish.cost + F.ckXF) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
      boolLay (layW_bool w) rfl (boolSer w [])
      (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) hlBF
      (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
      (fun v => v ∈ gsupp (kiPrJ w hw0) (auCkAns w hw0) (wireEval R.finish (.cons s (.cons bv .nil))))
      (fun _ _ => trivial)
      hWF hLayF hΔF (fun o _ => htSF o) (fun _ _ => rfl) snap s hInv
      ((ckWire (authGame S)).cAOut.encode bv) hinF
      (bool_layEnc bv).symm (bool_layOK bv) trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF hgF.toGenOKCF pc le_rfl snap
    ((ckWire (authGame S)).cAOut.encode bv) (.cons s (.cons bv .nil)) htBF
    (le_rfl : pc.tPre + (35 * R.finish.cost + F.ckXF) + pc.tSuf + 1 ≤
      phaseFuel 35 (canonAuCkNatRC S b hw64 n F).fin R.finish)
    id (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = (boolSer w []).bits o)
    hdsBits hFitsF
  refine ⟨phaseOKG_mono_rel hPhaseBits fun p o heq => by rw [heq]; cases o <;> rfl,
    fun hsnap_tch out c_end ho => ?_, fun {out c_end} ho => ?_⟩
  · exact (natFin_phaseOKG_and_touched_at (I := kiPrJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCkAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      (hp2Kind (pqCanonHB w nIO) (auCkDeltaInit S b w hw0 n) (auCkDelta0 S b n)
        (auCkDelta1 S b n) c0 c1)
      (auCkHm S b n) F.ckXF (35 * R.finish.cost + F.ckXF)
      (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
      (phaseFuel 35 (canonAuCkNatRC S b hw64 n F).fin R.finish)
      hBF boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) R.finish hgF le_rfl
      ((ckWire (authGame S)).withBridge (wireBridgeT (kiPrJ w hw0))).cOut.decodeOut
      (fun _ => True) (fun _ _ => trivial) hWF hLayF hΔF
      (fun o _ => htSF o) (fun o _ => by cases o <;> rfl) snap hsnap_tch hInv
      ((ckWire (authGame S)).cAOut.encode bv) hinF
      (bool_layEnc bv).symm (bool_layOK bv) trivial htDF htBF le_rfl hFitsF).2 ho
  · obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCkAns w hw0) (fun _ _ => True) _ _
        snap ((ckWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred (auCkAns w hw0)) (fun _ _ _ _ hy => hy)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    exact ⟨o, [], by dsimp only [id] at hout; rw [hout]; cases o <;> rfl⟩

end PhaseAndResExports

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore
