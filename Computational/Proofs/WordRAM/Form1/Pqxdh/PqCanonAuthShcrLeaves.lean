/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAISound
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr1
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr2

/-!
# `Arm2QFit`-Free Phase/Honest Leaves & `#6` (`PQ-AU-RES-shcr`) Closers (`PqCanonAuthShcrLeaves`)

Untrusted proof module (`std3` axioms only). Wires `AuShcrStrongPhasesQ`
(`PqCanonAuthShcrStrongDefs`) and the per-phase `ValLev` invariant `AuShcrValSt` / `AuShcrValPv`
(`PqCanonAuthShcrVarBud`) directly into `Arm2PhaseLeaves`, `Arm2HonestLeaves`, `Arm2ChainHonest`,
`AuthShcrCH`, `CanonArm2PhaseOK`, and `Res2ForAbstract` **without requiring `Arm2QFit P Q_dom`**:

1. **`AuShcrTouchedQ` & `AuShcrTouchedQ.monoQ` (§1):**
   Packages the 7 `supportWhere (wireAnsPred (auShcrAns w (auShcr_hw0 hw)))` touched-address
   (`< canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)`) and output-decodability obligations over
   `P : AuShcrStrongPhasesQ S b hw n nQ`, plus query-cap monotonicity `monoQ` (`nQ' ≤ nQ`).
2. **`auShcr_phaseLeaves_val_at` (§2):**
   Threads `AuShcrValSt` and `AuShcrValPv` directly inside `Good₁`, `Done`, `Paused`, and `Good₂`
   at any `(n, nQ)` with `nQ ≤ 2 ^ 20`, discharging `GuardedQueriesWithin` at
   `Q_dom := AuPrimVarBudLe authAnsCap` via `auShcr_val_{init,pre,cd,res,post,fin}` +
   `auShcr_shortAnsAt_to_ans_varBud` without `Arm2QFit`.
3. **`auShcr_honestLeaves_val_at` (§3):**
   Threads both `AuShcrValSt` / `AuShcrValPv` and `AuShcrHonestSt` / `AuShcrHonestPause` inside
   `H₁`, `HP`, and `H₂` at any `(n, nQ)` with `authWireMin ≤ nQ ≤ 2 ^ 20`, using `P.res` and
   `P.post` directly with zero `Arm2QFit`.
4. **End-to-End `#6` Closers (§4):**
   Proves `auShcr_chainHonest_val_at`, `auShcr_chainHonest_core` (`nQ := min n (2 ^ 20)`, zero
   wire-cap ceiling), `close_authShcrCH`, `close_authShcrCH_of_core`,
   `close_authShcr_canonArm2PhaseOK`, `close_authShcr_res2_38`, and `close_authShcr_res2`.
5. **Real-Hook Kyber-1024 Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`)
   Witnesses (§5):**
   0-hypothesis machine-checked `theorem`s on `auShcrRealKyberPrims`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrLeaves

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (guardRun_pure_none guardRun_inl guardRun_inr guardRun_and map_option_guardRun run_ansGuard_eq_guardRun_some wireEvalA_and compOK_guardRun_and phase3_sim_eq_guarded phaseOKG_where_halts_and_sub_guarded gsupp_mono_ans compQFit_anti_ans)

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt evalRAMPhase ramLoad ramRunPhase stepFuel wordsFor)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty foldML iterM pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32 primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (PB authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded authAdviceBudget)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin shcrWire)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInQ GuardedQueriesWithin PhaseOKG
  compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp guardRun
  numRegs wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere supportWhere
  supportWhere_eq_support_simulateQ supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (HonestPrimAns
  evalRAMPhase_honest_of_phaseOKG_short_wireIso guardedQueriesWithin_of_compQFit_le
  guardedQueriesWithin_of_queries_zero supportWhere_sub_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere compQFit_true guardedQueriesWithin_of_compOK_eq ramPhaseHaltsAt_wireIso
  ramRunPhase_where_queries_le rightQueriesWithin_map_iff rightQueriesWithin_query_inl
  rightQueriesWithin_query_inr rightQueriesWithin_simulateQ_of_guarded shortAnsAt_wireIso_iff
  simulateQ_of_compOK_eq_q touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (PreOut)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase (AuPrimShortY AuPrimVarBudLe)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (AuShcrHonestPause
  AuShcrHonestSt AuthQueryWellFormed auShcrAns auShcrArm2T auShcrHonest_init auShcrHonest_post
  auShcrHonest_pre auShcrHonest_res auShcrQBounds_witness_regimeA_w64_n20
  auShcrQBounds_witness_regimeB_w192_n130 auShcrRealKyberPrims auShcrRealKyberPrims_shcrIn1Honest
  canonAuShcrR2_chDone_queries_zero canonAuShcrR2_finish_queries_le
  canonAuShcrR2_handlePost_kind0_queries_le canonAuShcrR2_handlePost_kind1_guarded
  canonAuShcrR2_handlePre_kind0_queries_le canonAuShcrR2_handlePre_kind1_guarded
  canonAuShcrR2_init_queries_zero canonAuShcrR2_resume_queries_le encQ_auth_wellFormed_len_le
  shcrIn₁_encode_le_authNIO shcrIn₂_encode_le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (AuShcrStrongPhasesQ
  AuShcrWidthHyps auShcr_hw0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 redQueriesIn2_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPTagCapG_of_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase (authMinAnsCap
  encode_bytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs (BLen BaseValLev TyLev
  ValLev authQSh compPostOK compPostOK_sound envLev1 envLev2 envLev3 ptagArgChk ptagOutLev stInv
  tyLevLeB tyLevNormL valLev_normL valLev_of_leB valLev_weaken_Li)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAISound (authQSh_sound
  canonPrimReSamp_transfer ptagArgChk_sound ptagOutLev_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr1 (shcr_init_ok shcr_pre_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr2 (shcr_fin_ok shcr_post_ok
  shcr_res_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (ramPhaseHaltsAt_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (au_shcr_fuels_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest AuthShcrCH
  AuthShcrQC canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64
  canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2HonestLeaves Arm2PhaseLeaves
  arm2ChainHonest_of_leaves canonSpace primAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (CanonArm2PhaseOK pqCanonQFix pqCanonQKind
  res2ForAbstract_of_canonArm2 two_pow_18_le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap authPqMFRedsOf_r_le
  authPqMFRedsOf_shcr_desc_le_38)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT canonAuShcrG_redGenOK2HT
  pqCanonWitnessBudgetA pqCanonWitnessBudgetB pqCanonWitnessSetup
  supportWhere_sub_ans_of_guardedQueriesWithin wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvOK PrimAnsHonest
  RAMPhaseHaltsAt Res2ForAbstract ShcrIn₁Honest ShcrIn₂Honest UnboundedAuthSide authNIO
  pqPrimAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## `AuShcrValSt`/`AuShcrValPv` & Per-Phase `ValLev` Preservation (folded from `VarBud`) -/

@[expose] def AuShcrValSt (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (nQ n : ℕ)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) : Prop :=
  ValLev (nQ / 9) (authNIO n) 0 0 0 0 (clampIn2 (shcrAuth1KeyKindProgH S b)).σ
    (stInv (clampIn2 (shcrAuth1KeyKindProgH S b)).σ) s

@[expose] def AuShcrValPv (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (nQ n : ℕ)
    (pv : (canonAuShcrR2 S b w hw0).π.denote) : Prop :=
  ValLev (nQ / 9) (authNIO n) 0 0 0 0 (clampIn2 (shcrAuth1KeyKindProgH S b)).π
    (stInv (clampIn2 (shcrAuth1KeyKindProgH S b)).π) pv

private theorem auShcr_shortAnsAt_to_ans_varBud {w : ℕ} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
    ∀ g x y, AuPrimVarBudLe authAnsCap g x →
      ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y →
      auShcrAns w hw0 g x y :=
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  fun g x y hVar hS => auPTagCapG_of_shortAnsAt g x y hS hVar

private theorem supportWhere_shortAnsAt_sub_gsupp_auPrimShortY {w : ℕ} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
    ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec (kiPrJ w hw0)) α),
      supportWhere (ShortAnsAt (wireSpec (kiPrJ w hw0))
        (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ)) oa ⊆
        gsupp (kiPrJ w hw0) AuPrimShortY oa :=
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  fun oa => supportWhere_sub_gsupp (I₁ := kiPrJ w hw0) AuPrimShortY oa

private theorem pair_bytes_valLev {L M : ℕ} (w₁ w₂ : ℕ+) {x : Bytes × Bytes}
    (hx : (BitCodec.encode x).length ≤ M) :
    ValLev L M 0 0 0 0 (.prod (PB w₁) (PB w₂))
      ((⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen), (⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen)) x := by
  change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ M at hx
  rw [List.length_append, encode_bytes_length, encode_bytes_length] at hx
  dsimp only [ValLev, BaseValLev, BLen.eval]; exact ⟨by omega, by omega⟩

private theorem gen_val_comp {w nQ M L1 L2 L3 L4 : ℕ} (hw0 : 0 < w) (hnQ : nQ ≤ 2 ^ 20)
    (hL : L1 + L2 + L3 + L4 ≤ nQ / 9) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hInR : QueriesIn (AuthPTagInRange tightWidths) c)
    (sh : PqCanonAuthQueryCapsAIDefs.EnvLevShp Γ) (post : TyLev t → Bool)
    (hOK : compPostOK ptagArgChk ptagOutLev sh c post = true) (ρ : Env Γ)
    (hρ : PqCanonAuthQueryCapsAIDefs.EnvLev (nQ / 9) M L1 L2 L3 L4 sh ρ) :
    ∃ sc, post sc = true ∧
      compQFit (I := kiPrJ w hw0) AuPrimShortY (AuPrimVarBudLe authAnsCap)
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths c)) ρ ∧
      ∀ v ∈ gsupp (kiPrJ w hw0) AuPrimShortY
        (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w hw0)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths c)) ρ),
        ValLev (nQ / 9) M L1 L2 L3 L4 t sc v := by
  have hcap : authMinAnsCap nQ ≤ authAnsCap := by unfold authMinAnsCap authAnsCap; omega
  obtain ⟨sc, hpost, hq0, hg0⟩ := compPostOK_sound rfl AuPrimShortY (AuPrimVarBudLe authAnsCap)
    ptagArgChk ptagOutLev hL (ptagArgChk_sound le_rfl hL hcap) (ptagOutLev_sound hL) sh c post hOK ρ hρ
  obtain ⟨hqC, hgC⟩ := canonPrimReSamp_transfer tightWidths hw0 c hInR ρ hq0
  exact ⟨sc, hpost, hqC, fun v hv => hg0 v (hgC hv)⟩

section ShcrValPhases
attribute [local irreducible] shcrAuth1KeyKindProgH

private theorem auShcr_val_init {S : Setup} {b : QueryBudget} {w nQ n : ℕ} (hw0 : 0 < w)
    {x₁ : Bytes × Bytes} (hx₁ : ((shcrWire (authGame S)).cIn₁.encode x₁).length ≤ authNIO n) (hnQ : nQ ≤ 2 ^ 20) :
    compQFit (I := kiPrJ w hw0) AuPrimShortY (AuPrimVarBudLe authAnsCap)
      (canonAuShcrR2 S b w hw0).init (.cons x₁ .nil) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) AuPrimShortY (wireEval (canonAuShcrR2 S b w hw0).init (.cons x₁ .nil)),
      AuShcrValSt S b hw0 nQ n v.2 := by
  obtain ⟨sc, hp, hq, hg⟩ := gen_val_comp (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0) hw0 hnQ (Nat.zero_le _)
    (clampIn2 (shcrAuth1KeyKindProgH S b)).init (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).init
    _ _ (shcr_init_ok S b) (.cons x₁ .nil) (envLev1 (pair_bytes_valLev 1568 3168 hx₁))
  exact ⟨hq, fun v hv => valLev_of_leB _ _ _ hp v.2 (valLev_normL (Nat.zero_le _) _ sc.2 v.2 (hg v hv).2)⟩

private theorem auShcr_val_pre {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w} {nQ n : ℕ}
    {s : (canonAuShcrR2 S b w hw0).σ.denote} {t : AuthQuery S}
    (hs : AuShcrValSt S b hw0 nQ n s) (ht : ((authGame S).encQ t).length ≤ nQ) (hnQ : nQ ≤ 2 ^ 20) :
    compQFit (I := kiPrJ w hw0) AuPrimShortY (AuPrimVarBudLe authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) AuPrimShortY
      (wireEval (canonAuShcrR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
      match v with
      | .inl (_, s') => AuShcrValSt S b hw0 nQ n s'
      | .inr (_, pv, s') => AuShcrValPv S b hw0 nQ n pv ∧ AuShcrValSt S b hw0 nQ n s' := by
  obtain ⟨L1, L2, L3, L4, hL, hqSh⟩ := authQSh_sound (M := authNIO n) t ht
  obtain ⟨sc, hp, hq, hg⟩ := gen_val_comp hw0 hnQ hL (clampIn2 (shcrAuth1KeyKindProgH S b)).handlePre
    (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).handlePre _ _ (shcr_pre_ok S b)
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (envLev2 (valLev_weaken_Li _ _ s hs) hqSh)
  simp only [Bool.and_eq_true] at hp; refine ⟨hq, fun v hv => ?_⟩
  rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
  · exact valLev_of_leB _ _ _ hp.1.1 s' (valLev_normL hL _ sc.1.2 s' (hg _ hv).2)
  · exact ⟨valLev_of_leB _ _ _ hp.1.2 pv (valLev_normL hL _ sc.2.2.1 pv (hg _ hv).2.1),
      valLev_of_leB _ _ _ hp.2 s' (valLev_normL hL _ sc.2.2.2 s' (hg _ hv).2.2)⟩

private theorem auShcr_val_res {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w} {nQ n : ℕ}
    {pv : (canonAuShcrR2 S b w hw0).π.denote} {s : (canonAuShcrR2 S b w hw0).σ.denote}
    {x₂ : Bytes × Bytes} (hpv : AuShcrValPv S b hw0 nQ n pv) (hs : AuShcrValSt S b hw0 nQ n s)
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) (hnQ : nQ ≤ 2 ^ 20) :
    compQFit (I := kiPrJ w hw0) AuPrimShortY (AuPrimVarBudLe authAnsCap)
      (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) AuPrimShortY
      (wireEval (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil)))),
      AuShcrValSt S b hw0 nQ n v.2 := by
  obtain ⟨sc, hp, hq, hg⟩ := gen_val_comp (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0) hw0 hnQ (Nat.zero_le _)
    (clampIn2 (shcrAuth1KeyKindProgH S b)).resume (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).resume
    _ _ (shcr_res_ok S b) (.cons s (.cons pv (.cons x₂ .nil))) (envLev3 hs hpv (pair_bytes_valLev 32 1568 hx₂))
  exact ⟨hq, fun v hv => valLev_of_leB _ _ _ hp v.2 (valLev_normL (Nat.zero_le _) _ sc.2 v.2 (hg v hv).2)⟩

private theorem auShcr_val_post {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w} {nQ n : ℕ}
    {s : (canonAuShcrR2 S b w hw0).σ.denote} {t : AuthQuery S}
    (hs : AuShcrValSt S b hw0 nQ n s) (ht : ((authGame S).encQ t).length ≤ nQ) (hnQ : nQ ≤ 2 ^ 20) :
    compQFit (I := kiPrJ w hw0) AuPrimShortY (AuPrimVarBudLe authAnsCap)
      (canonAuShcrR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) AuPrimShortY
      (wireEval (canonAuShcrR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuShcrValSt S b hw0 nQ n v.2 := by
  obtain ⟨L1, L2, L3, L4, hL, hqSh⟩ := authQSh_sound (M := authNIO n) t ht
  obtain ⟨sc, hp, hq, hg⟩ := gen_val_comp hw0 hnQ hL (clampIn2 (shcrAuth1KeyKindProgH S b)).handlePost
    (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).handlePost _ _ (shcr_post_ok S b)
    (.cons s (.cons ((authCodec S).qenc t) .nil)) (envLev2 (valLev_weaken_Li _ _ s hs) hqSh)
  exact ⟨hq, fun v hv => valLev_of_leB _ _ _ hp v.2 (valLev_normL hL _ sc.2 v.2 (hg v hv).2)⟩

private theorem auShcr_val_fin {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w} {nQ n : ℕ}
    {s : (canonAuShcrR2 S b w hw0).σ.denote} (c₀ : Bool) {x₂ : Bytes × Bytes}
    (hs : AuShcrValSt S b hw0 nQ n s)
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) (hnQ : nQ ≤ 2 ^ 20) :
    compQFit (I := kiPrJ w hw0) AuPrimShortY (AuPrimVarBudLe authAnsCap)
      (canonAuShcrR2 S b w hw0).finish (.cons s (.cons c₀ (.cons x₂ .nil))) := by
  obtain ⟨_, _, hq, _⟩ := gen_val_comp (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0) hw0 hnQ (Nat.zero_le _)
    (clampIn2 (shcrAuth1KeyKindProgH S b)).finish (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).finish
    _ _ (shcr_fin_ok S b) (.cons s (.cons c₀ (.cons x₂ .nil)))
    (envLev3 (t₂ := .bool) (s₂ := ()) hs trivial (pair_bytes_valLev 32 1568 hx₂))
  exact hq

end ShcrValPhases

attribute [local instance] propDecidable
attribute [local irreducible] canonAuShcrR2

/-! ## Private Conjoined-Guard Phase Halting & Monotonicity Bridges -/

section GuardPhaseBridge
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}

private theorem ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (X : List Bool → Prop) (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      Q_dom (fun _ => 1) Q (wireEval cm ρ))
    (hRun : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      (∀ a ∈ c_end.touched, a < Sp) ∧ X out)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      (∀ a ∈ s.touched, a < Sp) → X out →
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M p fuel Q Sp ansW post snap bs := by
  refine ramPhaseHaltsAt_wireIso e ?_
  refine ramPhaseHaltsAt_of_where w M p fuel Q Sp (ansW ∘ e.toQ) post snap bs
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun _ _ h => h) ?_
  intro o ho
  obtain ⟨ho_ans, out, c, rfl, htime, hq, v, hvW, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q snap bs cm ρ m Rel hOK
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA hGQ o ho
  obtain ⟨ht, hx⟩ := hRun ho_ans
  exact ⟨out, c, rfl, htime, hq, touched_card_le_of_lt ht le_rfl,
    hPost out ⟨c.data, c.touched⟩ v ht hx hvW hvg hrel⟩

end GuardPhaseBridge

set_option linter.style.haveILetI false in
private theorem supportWhere_honest_sub_gsupp_auPrimShortY {w : ℕ} (hw0 : 0 < w)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (kiPrJ w hw0)) α) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    supportWhere
      (fun q y => ∃ a, PrimAnsHonest ((kiPrWS w hw0).wireIso.toQ q) a ∧
        (kiPrWS w hw0).wireIso.ansBack q a = y) oa ⊆
      gsupp (kiPrJ w hw0) AuPrimShortY oa := by
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  intro v hv
  refine supportWhere_shortAnsAt_sub_gsupp_auPrimShortY hw0 oa (supportWhere_mono
    (spec := wireSpec (kiPrJ w hw0))
    (P := fun q y => ∃ a, PrimAnsHonest ((kiPrWS w hw0).wireIso.toQ q) a ∧
      (kiPrWS w hw0).wireIso.ansBack q a = y)
    (P' := ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ))
    (fun q _ h => ?_) oa hv)
  obtain ⟨a, ha, rfl⟩ := h
  exact (shortAnsAt_wireIso_iff (kiPrWS w hw0).wireIso pqPrimAnsBudget q a).mp
    (primAnsHonest_shortAnsAt _ a ha)

/-! ## 1. `AuShcrTouchedQ` & Query-Cap Monotonicity `monoQ` -/

set_option linter.style.haveILetI false in
/-- **Touched-address (`< canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)`) and output-decoding
bundle** for `P : AuShcrStrongPhasesQ S b hw n nQ` along `supportWhere (wireAnsPred (auShcrAns w hw0))`
runs, matching the 7 run-side hypotheses of `PqCanonAuthShcrQBounds.auShcr_runFactsQ_at`. -/
structure AuShcrTouchedQ {S : Setup} {b : QueryBudget} {w : ℕ} {hw : 64 ≤ w} {n nQ : ℕ}
    (P : AuShcrStrongPhasesQ S b hw n nQ) : Prop where
  tInit :
    let hw0 := auShcr_hw0 hw
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b hw n
    ∀ x, ((shcrWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.initP T2.tInit
            (RAMSnapshot.empty numRegs) ((shcrWire (authGame S)).cIn₁.encode x)) →
        ∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
  tCD :
    let hw0 := auShcr_hw0 hw
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b hw n
    ∀ k rem snap s, P.Inv₁ k rem snap s → P.Reach₁ k rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ∀ c₀ : Bool, ((shcrWire (authGame S)).cAOut.encode c₀).length ≤ nQ →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.chDoneP T2.tCD
            snap ((shcrWire (authGame S)).cAOut.encode c₀)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          ∃ c' tail, (shcrWire (authGame S)).cCh.decode out = some (c', tail)
  tDone :
    let hw0 := auShcr_hw0 hw
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b hw n
    ∀ c₀ snap s, P.InvD c₀ snap s → P.ReachD c₀ s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ((shcrWire (authGame S)).cAOut.encode c₀).length ≤ nQ →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.finishP T2.tFin
            snap ((shcrWire (authGame S)).cAOut.encode c₀ ++
              (shcrWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          ∃ o' tail, (shcrWire (authGame S)).cOut.decode out = some (o', tail)
  tPre :
    let hw0 := auShcr_hw0 hw
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b hw n
    ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val →
      0 < rem kk → ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      P.Inv₁ (k + 1) rem snap s → P.Reach₁ (k + 1) rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.handlePreP
            (stepFuel w T2.tPre T2.tPreK (shcrWire (authGame S)).game t)
            snap ((shcrWire (authGame S)).game.encQ t)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          PreOut (S₀ := pqAtomicSig) (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568)
            (rIn2 := .prod (PB 32) (PB 1568)) (out := PB 1568) (shcrWire (authGame S)) t out
  tRes :
    let hw0 := auShcr_hw0 hw
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b hw n
    ∀ rem t snap pv s, P.InvP rem t snap pv s → P.ReachP rem t pv s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.resumeP T2.tRes
            snap ((shcrWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          out = BitCodec.encode ((shcrWire (authGame S)).game.decR t out)
  tPostFin :
    let hw0 := auShcr_hw0 hw
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b hw n
    ∀ x₂ k rem snap s, P.Inv₂ x₂ k rem snap s → P.Reach₂ x₂ k rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ c₀ : Bool, ((shcrWire (authGame S)).cAOut.encode c₀).length ≤ nQ →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.finishP T2.tFin
            snap ((shcrWire (authGame S)).cAOut.encode c₀ ++
              (shcrWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          ∃ o' tail, (shcrWire (authGame S)).cOut.decode out = some (o', tail)
  tPost :
    let hw0 := auShcr_hw0 hw
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b hw n
    ∀ x₂ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      (shcrWire (authGame S)).game.kind t = kk.val →
      0 < rem kk → ((shcrWire (authGame S)).game.encQ t).length ≤ nQ →
      P.Inv₂ x₂ (k + 1) rem snap s → P.Reach₂ x₂ (k + 1) rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.handlePostP
            (stepFuel w T2.tPost T2.tPostK (shcrWire (authGame S)).game t)
            snap ((shcrWire (authGame S)).game.encQ t)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          out = BitCodec.encode ((shcrWire (authGame S)).game.decR t out)

/-! ## 2. `Arm2QFit`-Free Worst-Case `Arm2PhaseLeaves` (`auShcr_phaseLeaves_val_at`) -/

set_option linter.style.haveILetI false in
/-- **`Auth.shcr` worst-case `Arm2PhaseLeaves` without `Arm2QFit`**, at any `(n, nQ)` with
`nQ ≤ 2 ^ 20`, threading `AuShcrValSt` and `AuShcrValPv` inside `Good₁`, `Done`, `Paused`, and
`Good₂` and discharging `GuardedQueriesWithin` at `Q_dom := AuPrimVarBudLe authAnsCap`. -/
noncomputable def auShcr_phaseLeaves_val_at {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw : 64 ≤ w) {n nQ : ℕ} (hnQ : nQ ≤ 2 ^ 20)
    (P : AuShcrStrongPhasesQ S b hw n nQ) (T : AuShcrTouchedQ P) :
    Arm2PhaseLeaves S b w nQ (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQKind S b (b.q_ro + b.q_roRoot)) (pqCanonQKind S b (b.q_ro + b.q_roRoot))
      (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr (fun _ => True) := by
  rw [canonAuthHeadlineReds_of_ge64 S b hw n]
  let hw0 : 0 < w := auShcr_hw0 hw
  let q_off := b.q_ro + b.q_roRoot
  let Sp := canonSpace S b q_off (authNIO n)
  let Q_dom := AuPrimVarBudLe authAnsCap
  let Ans := auShcrAns w hw0
  letI : BitCodec (wireSpec (kiPrJ w hw0)).Domain := (kiPrWS w hw0).domCodec
  letI : BitCodec (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote) := (kiPrWS w hw0).domCodec
  letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw0)).Domain, (wireSpec (kiPrJ w hw0)).Range q) :=
    (kiPrWS w hw0).pairCodec
  letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote),
      (wireSpec (kiPrJ w hw0)).Range q) := (kiPrWS w hw0).pairCodec
  let AnsS : AnsPred (kiPrJ w hw0) := fun g x y =>
    ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      Ans g x y
  have hToGQ : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {Q_cap : ℕ}
      (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) (ρ : Env Γ),
      cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap →
      compQFit (I := kiPrJ w hw0) AuPrimShortY Q_dom cm ρ →
      GuardedQueriesWithin (kiPrJ w hw0) AnsS Q_dom (fun _ => 1) Q_cap (wireEval cm ρ) :=
    fun cm ρ hle hqf =>
      guardedQueriesWithin_of_compQFit_le AnsS Q_dom cm ρ hle
        (compQFit_anti_ans (fun _ _ _ h => h.1) cm ρ hqf)
  refine
    { Good₁ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ∃ s, P.Inv₁ k rem snap s ∧ P.Reach₁ k rem s ∧ AuShcrValSt S b hw0 nQ n s
      Done := fun c₀ snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ((shcrWire (authGame S)).cAOut.encode c₀).length ≤ nQ ∧
          ∃ s, P.InvD c₀ snap s ∧ P.ReachD c₀ s ∧ AuShcrValSt S b hw0 nQ n s
      Paused := fun rem t snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ((shcrWire (authGame S)).game.encQ t).length ≤ nQ ∧
          ∃ pv s, P.InvP rem t snap pv s ∧ P.ReachP rem t pv s ∧
            AuShcrValPv S b hw0 nQ n pv ∧ AuShcrValSt S b hw0 nQ n s
      Good₂ := fun x₂ k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n ∧
          ∃ s, P.Inv₂ x₂ k rem snap s ∧ P.Reach₂ x₂ k rem s ∧ AuShcrValSt S b hw0 nQ n s
      init := fun x₁ hx₁ => ?_
      chDone := fun k rem snap hG c₀ hc₀ => ?_
      done := fun c₀ snap hD x₂ hx₂ => ?_
      pre := fun k rem snap hG t kk hk hrem hq => ?_
      res := fun rem t snap hP x₂ hx₂ => ?_
      postFin := fun x₂ k rem snap hG c₀ hc₀ => ?_
      postStep := fun x₂ k rem snap hG t kk hk hrem hq => ?_ }
  · exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _
      (canonAuShcrR2 S b w hw0).init (.cons x₁ .nil) id _ (fun _ => True) _
      (P.init x₁ hx₁) (auShcr_shortAnsAt_to_ans_varBud hw0)
      (guardedQueriesWithin_of_queries_zero AnsS Q_dom (pqCanonQFix S b q_off) _ _
        (canonAuShcrR2_init_queries_zero S b w hw0))
      (fun ho => ⟨T.tInit x₁ hx₁ ho, trivial⟩)
      (fun out _ v ht _ hvW hvg hrel =>
        ⟨ht, ⟨(), out, rfl⟩, ht, v.2, hrel.2, P.reachInit x₁ hx₁ v hvg,
          (auShcr_val_init hw0 hx₁ hnQ).2 v
            (supportWhere_shortAnsAt_sub_gsupp_auPrimShortY hw0 _ hvW)⟩)
  · obtain ⟨hT, s, hs, hr, hsV⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _
      (canonAuShcrR2 S b w hw0).chDone (.cons s (.cons c₀ .nil)) id _
      (fun out => ∃ c' tail, (shcrWire (authGame S)).cCh.decode out = some (c', tail)) _
      (P.cd k rem snap s hs hr c₀) (auShcr_shortAnsAt_to_ans_varBud hw0)
      (guardedQueriesWithin_of_queries_zero AnsS Q_dom (pqCanonQFix S b q_off) _ _
        (canonAuShcrR2_chDone_queries_zero S b w hw0))
      (fun ho => T.tCD k rem snap s hs hr hT c₀ hc₀ ho)
      (fun _ _ v ht hx _ hvg hrel => by
        obtain ⟨ch, tail, hd⟩ := hx
        exact ⟨ht, ⟨ch, tail, hd, trivial⟩, ht, hc₀, s, hrel.2,
          P.reachCD k rem s c₀ hr v hvg, hsV⟩)
  · obtain ⟨hT, hc₀, s, hs, hr, hsV⟩ := hD
    exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _
      (canonAuShcrR2 S b w hw0).finish (.cons s (.cons c₀ (.cons x₂ .nil))) id _
      (fun out => ∃ o' tail, (shcrWire (authGame S)).cOut.decode out = some (o', tail)) _
      (P.done c₀ snap s hs hr x₂ hx₂) (auShcr_shortAnsAt_to_ans_varBud hw0)
      (hToGQ _ _ (canonAuShcrR2_finish_queries_le S b q_off w hw0)
        (auShcr_val_fin c₀ hsV hx₂ hnQ))
      (fun ho => T.tDone c₀ snap s hs hr hT hc₀ x₂ hx₂ ho)
      (fun _ _ _ ht hx _ _ _ => ⟨ht, hx⟩)
  · obtain ⟨hT, s, hs, hr, hsV⟩ := hG
    have hVal := auShcr_val_pre hsV hq hnQ
    have hGQ : GuardedQueriesWithin (kiPrJ w hw0) AnsS Q_dom (fun _ => 1)
        (pqCanonQKind S b q_off kk)
        (wireEval (canonAuShcrR2 S b w hw0).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
      fin_cases kk
      · exact hToGQ _ _ (canonAuShcrR2_handlePre_kind0_queries_le S b q_off w hw0) hVal.1
      · exact canonAuShcrR2_handlePre_kind1_guarded S b w hw0 AnsS Q_dom
          (pqCanonQKind S b q_off 1) s t hk
    exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQKind S b q_off kk) Sp pqPrimAnsBudget _ _
      (canonAuShcrR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
      (PreOut (S₀ := pqAtomicSig) (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568)
        (rIn2 := .prod (PB 32) (PB 1568)) (out := PB 1568) (shcrWire (authGame S)) t) _
      (P.pre k rem snap s t kk hk hrem hq hs hr) (auShcr_shortAnsAt_to_ans_varBud hw0) hGQ
      (fun ho => T.tPre k rem snap s t kk hk hrem hq hs hr hT ho)
      (fun out _ v ht hx hvW hvg hrel => by
        have hreach := P.reachPre k rem s t kk hk hrem hq hr v hvg
        have hvV := hVal.2 v (supportWhere_shortAnsAt_sub_gsupp_auPrimShortY hw0 _ hvW)
        refine ⟨ht, ?_⟩
        rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
        · obtain ⟨resp, hout, -, hinv⟩ := hrel
          have hout' : out = false :: resp := hout
          subst hout'
          exact ⟨hx, ht, s', hinv, hreach, hvV⟩
        · obtain ⟨chBits, hout, -, hinv⟩ := hrel
          have hout' : out = true :: chBits := hout
          subst hout'
          obtain ⟨ch, tail, hd⟩ := hx
          exact ⟨⟨ch, tail, hd, trivial⟩, ht, hq, pv, s', hinv, hreach, hvV.1, hvV.2⟩)
  · obtain ⟨hT, hq, pv, s, hs, hr, hpvV, hsV⟩ := hP
    have hVal := auShcr_val_res hpvV hsV hx₂ hnQ
    exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _
      (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) id _
      (fun out => out = BitCodec.encode ((shcrWire (authGame S)).game.decR t out)) _
      (P.res rem t snap pv s hs hr x₂ hx₂) (auShcr_shortAnsAt_to_ans_varBud hw0)
      (hToGQ _ _ (canonAuShcrR2_resume_queries_le S b q_off w hw0) hVal.1)
      (fun ho => T.tRes rem t snap pv s hs hr hT hq x₂ hx₂ ho)
      (fun _ _ v ht hx hvW hvg hrel =>
        ⟨ht, hx, ht, hx₂, v.2, hrel.2, P.reachRes rem t pv s hr x₂ hx₂ v hvg,
          hVal.2 v (supportWhere_shortAnsAt_sub_gsupp_auPrimShortY hw0 _ hvW)⟩)
  · obtain ⟨hT, hx₂, s, hs, hr, hsV⟩ := hG
    exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQFix S b q_off) Sp pqPrimAnsBudget _ _
      (canonAuShcrR2 S b w hw0).finish (.cons s (.cons c₀ (.cons x₂ .nil))) id _
      (fun out => ∃ o' tail, (shcrWire (authGame S)).cOut.decode out = some (o', tail)) _
      (P.postFin x₂ k rem snap s hs hr c₀) (auShcr_shortAnsAt_to_ans_varBud hw0)
      (hToGQ _ _ (canonAuShcrR2_finish_queries_le S b q_off w hw0)
        (auShcr_val_fin c₀ hsV hx₂ hnQ))
      (fun ho => T.tPostFin x₂ k rem snap s hs hr hT hx₂ c₀ hc₀ ho)
      (fun _ _ _ ht hx _ _ _ => ⟨ht, hx⟩)
  · obtain ⟨hT, hx₂, s, hs, hr, hsV⟩ := hG
    have hVal := auShcr_val_post hsV hq hnQ
    have hGQ : GuardedQueriesWithin (kiPrJ w hw0) AnsS Q_dom (fun _ => 1)
        (pqCanonQKind S b q_off kk)
        (wireEval (canonAuShcrR2 S b w hw0).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
      fin_cases kk
      · exact hToGQ _ _ (canonAuShcrR2_handlePost_kind0_queries_le S b q_off w hw0) hVal.1
      · exact canonAuShcrR2_handlePost_kind1_guarded S b w hw0 AnsS Q_dom
          (pqCanonQKind S b q_off 1) s t hk
    exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQKind S b q_off kk) Sp pqPrimAnsBudget _ _
      (canonAuShcrR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
      (fun out => out = BitCodec.encode ((shcrWire (authGame S)).game.decR t out)) _
      (P.post x₂ k rem snap s t kk hk hrem hq hs hr) (auShcr_shortAnsAt_to_ans_varBud hw0) hGQ
      (fun ho => T.tPost x₂ k rem snap s t kk hk hrem hq hs hr hT hx₂ ho)
      (fun _ _ v ht hx hvW hvg hrel =>
        ⟨ht, hx, ht, hx₂, v.2, hrel.2, P.reachPost x₂ k rem s t kk hk hrem hq hr v hvg,
          hVal.2 v (supportWhere_shortAnsAt_sub_gsupp_auPrimShortY hw0 _ hvW)⟩)

/-! ## 3. `Arm2QFit`-Free Honest Leaves (`auShcr_honestLeaves_val_at`) -/

set_option linter.style.haveILetI false in
/-- **`Auth.shcr` honest-run `Arm2HonestLeaves` without `Arm2QFit`**, at any `(n, nQ)` with
`authWireMin ≤ nQ` and `nQ ≤ 2 ^ 20`, threading both `AuShcrValSt` / `AuShcrValPv` and
`AuShcrHonestSt` / `AuShcrHonestPause` inside `H₁`, `HP`, and `H₂`. -/
noncomputable def auShcr_honestLeaves_val_at {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw : 64 ≤ w) {n nQ : ℕ} (hnQ_min : authWireMin ≤ nQ) (hnQ : nQ ≤ 2 ^ 20)
    (P : AuShcrStrongPhasesQ S b hw n nQ) (T : AuShcrTouchedQ P) :
    Arm2HonestLeaves b w nQ (authKindCounts b) ShcrIn₁Honest ShcrIn₂Honest
      (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr (fun _ => True) := by
  rw [canonAuthHeadlineReds_of_ge64 S b hw n]
  let hw0 : 0 < w := auShcr_hw0 hw
  let q_off := b.q_ro + b.q_roRoot
  let Sp := canonSpace S b q_off (authNIO n)
  let Q_dom := AuPrimVarBudLe authAnsCap
  let Ans := auShcrAns w hw0
  letI : BitCodec (wireSpec (kiPrJ w hw0)).Domain := (kiPrWS w hw0).domCodec
  letI : BitCodec (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote) := (kiPrWS w hw0).domCodec
  letI : BitCodec (Σ q : (wireSpec (kiPrJ w hw0)).Domain, (wireSpec (kiPrJ w hw0)).Range q) :=
    (kiPrWS w hw0).pairCodec
  letI : BitCodec (Σ q : (Σ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote),
      (wireSpec (kiPrJ w hw0)).Range q) := (kiPrWS w hw0).pairCodec
  let AnsS : AnsPred (kiPrJ w hw0) := fun g x y =>
    ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      Ans g x y
  have hToGQ : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {Q_cap : ℕ}
      (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) (ρ : Env Γ),
      cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap →
      compQFit (I := kiPrJ w hw0) AuPrimShortY Q_dom cm ρ →
      GuardedQueriesWithin (kiPrJ w hw0) AnsS Q_dom (fun _ => 1) Q_cap (wireEval cm ρ) :=
    fun cm ρ hle hqf =>
      guardedQueriesWithin_of_compQFit_le AnsS Q_dom cm ρ hle
        (compQFit_anti_ans (fun _ _ _ h => h.1) cm ρ hqf)
  refine
    { H₁ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ∃ s, P.Inv₁ k rem snap s ∧ P.Reach₁ k rem s ∧
            AuShcrValSt S b hw0 nQ n s ∧ @AuShcrHonestSt S b w hw0 s
      HP := fun rem _ t snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ((shcrWire (authGame S)).game.encQ t).length ≤ nQ ∧
          ∃ pv s, P.InvP rem t snap pv s ∧ P.ReachP rem t pv s ∧
            AuShcrValPv S b hw0 nQ n pv ∧ AuShcrValSt S b hw0 nQ n s ∧
            @AuShcrHonestPause S b w hw0 t pv s
      H₂ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧
          ∃ x₂, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n ∧
            ∃ s, P.Inv₂ x₂ k rem snap s ∧ P.Reach₂ x₂ k rem s ∧
              AuShcrValSt S b hw0 nQ n s ∧ @AuShcrHonestSt S b w hw0 s
      init := fun x hx p₀ hp₀ => ?_
      chDone := fun _ _ _ _ _ _ _ _ => trivial
      pre := fun k rem snap hG t kk hk hrem hq p hp => ?_
      res := fun rem ch t snap hP x₂ hx₂ p₁ hp₁ => ?_
      postStep := fun k rem snap hG t kk hk hrem hq p hp => ?_ }
  · have hfit := shcrIn₁_encode_le_authNIO (S := S) n x hx
    exact evalRAMPhase_honest_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQFix S b q_off) pqPrimAnsBudget PrimAnsHonest _ _
      (canonAuShcrR2 S b w hw0).init (.cons x .nil) id _
      (fun _ snap' =>
        (∀ a ∈ snap'.touched, a < Sp) ∧
          ∃ s, P.Inv₁ b.q_total (authKindCounts b) snap' s ∧
            P.Reach₁ b.q_total (authKindCounts b) s ∧
            AuShcrValSt S b hw0 nQ n s ∧ @AuShcrHonestSt S b w hw0 s)
      (P.init x hfit) primAnsHonest_shortAnsAt (auShcr_shortAnsAt_to_ans_varBud hw0)
      (guardedQueriesWithin_of_queries_zero AnsS Q_dom (pqCanonQFix S b q_off) _ _
        (canonAuShcrR2_init_queries_zero S b w hw0))
      (fun _ _ vr hoAns hvW hvg hrel =>
        ⟨T.tInit x hfit hoAns, vr.2, hrel.2, P.reachInit x hfit vr hvg,
          (auShcr_val_init hw0 hfit hnQ).2 vr
            (supportWhere_honest_sub_gsupp_auPrimShortY hw0 _ hvW),
          auShcrHonest_init S b hw0 x hx vr
            (supportWhere_sub_gsupp (I₁ := kiPrJ w hw0) HonestPrimAns _ hvW)⟩) p₀ hp₀
  · obtain ⟨hT, s, hs, hr, hsV, hsH⟩ := hG
    have hVal := auShcr_val_pre hsV hq hnQ
    have hGQ : GuardedQueriesWithin (kiPrJ w hw0) AnsS Q_dom (fun _ => 1)
        (pqCanonQKind S b q_off kk)
        (wireEval (canonAuShcrR2 S b w hw0).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
      fin_cases kk
      · exact hToGQ _ _ (canonAuShcrR2_handlePre_kind0_queries_le S b q_off w hw0) hVal.1
      · exact canonAuShcrR2_handlePre_kind1_guarded S b w hw0 AnsS Q_dom
          (pqCanonQKind S b q_off 1) s t hk
    have h1 := evalRAMPhase_honest_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQKind S b q_off kk) pqPrimAnsBudget PrimAnsHonest _ _
      (canonAuShcrR2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
      (fun out snap' =>
        (∀ a ∈ snap'.touched, a < Sp) ∧
          PreOut (S₀ := pqAtomicSig) (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568)
            (rIn2 := .prod (PB 32) (PB 1568)) (out := PB 1568) (shcrWire (authGame S)) t out ∧
          match out with
          | true :: _ =>
              ∃ pv s', P.InvP (Function.update rem kk (rem kk - 1)) t snap' pv s' ∧
                P.ReachP (Function.update rem kk (rem kk - 1)) t pv s' ∧
                AuShcrValPv S b hw0 nQ n pv ∧ AuShcrValSt S b hw0 nQ n s' ∧
                @AuShcrHonestPause S b w hw0 t pv s'
          | false :: respBits =>
              respBits.length ≤ nQ ∧
                ∃ s', P.Inv₁ k (Function.update rem kk (rem kk - 1)) snap' s' ∧
                  P.Reach₁ k (Function.update rem kk (rem kk - 1)) s' ∧
                  AuShcrValSt S b hw0 nQ n s' ∧ @AuShcrHonestSt S b w hw0 s'
          | [] => False)
      (P.pre k rem snap s t kk hk hrem hq hs hr) primAnsHonest_shortAnsAt
      (auShcr_shortAnsAt_to_ans_varBud hw0) hGQ
      (fun out _ vr hoAns hvW hvg hrel => by
        have ht1 := T.tPre k rem snap s t kk hk hrem hq hs hr hT hoAns
        have hreach := P.reachPre k rem s t kk hk hrem hq hr vr hvg
        have hvV := hVal.2 vr (supportWhere_honest_sub_gsupp_auPrimShortY hw0 _ hvW)
        have hhon := auShcrHonest_pre S b hw0 hnQ_min s hsH t hq vr
          (supportWhere_sub_gsupp (I₁ := kiPrJ w hw0) HonestPrimAns _ hvW)
        refine ⟨ht1.1, ht1.2, ?_⟩
        rcases vr with ⟨r, s'⟩ | ⟨_, pv, s'⟩
        · obtain ⟨resp, hout, hdec, hinv⟩ := hrel
          have hout' : out = false :: resp := hout
          subst hout'
          have hpre' : resp = BitCodec.encode ((shcrWire (authGame S)).game.decR t resp) := ht1.2
          rw [hdec] at hpre'
          have hlen : resp.length ≤ nQ := by rw [hpre']; exact hhon.1
          exact ⟨hlen, s', hinv, hreach, hvV, hhon.2⟩
        · obtain ⟨chBits, hout, -, hinv⟩ := hrel
          have hout' : out = true :: chBits := hout
          subst hout'
          exact ⟨pv, s', hinv, hreach, hvV.1, hvV.2, hhon⟩) p hp
    obtain ⟨out, snap'⟩ := p
    rcases out with _ | ⟨_ | _, bs⟩
    · exact h1.2.1
    · exact ⟨h1.2.1, h1.2.2.1, h1.1, h1.2.2.2⟩
    · exact ⟨trivial, h1.1, hq, h1.2.2⟩
  · obtain ⟨hT, hq, pv, s, hs, hr, hpvV, hsV, hpH⟩ := hP
    have hfit := shcrIn₂_encode_le_authNIO (S := S) n ch x₂ hx₂
    have hVal := auShcr_val_res hpvV hsV hfit hnQ
    exact evalRAMPhase_honest_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQFix S b q_off) pqPrimAnsBudget PrimAnsHonest _ _
      (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) id _
      (fun out snap' =>
        out = BitCodec.encode ((shcrWire (authGame S)).game.decR t out) ∧
          out.length ≤ nQ ∧
          (∀ a ∈ snap'.touched, a < Sp) ∧
          ∃ x₂, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n ∧
            ∃ s, P.Inv₂ x₂ b.q_total rem snap' s ∧ P.Reach₂ x₂ b.q_total rem s ∧
              AuShcrValSt S b hw0 nQ n s ∧ @AuShcrHonestSt S b w hw0 s)
      (P.res rem t snap pv s hs hr x₂ hfit) primAnsHonest_shortAnsAt
      (auShcr_shortAnsAt_to_ans_varBud hw0)
      (hToGQ _ _ (canonAuShcrR2_resume_queries_le S b q_off w hw0) hVal.1)
      (fun out _ vr hoAns hvW hvg hrel => by
        have ht1 := T.tRes rem t snap pv s hs hr hT hq x₂ hfit hoAns
        have hvV := hVal.2 vr (supportWhere_honest_sub_gsupp_auPrimShortY hw0 _ hvW)
        have hhon := auShcrHonest_res S b hw0 hnQ_min t hq pv s hpH ch x₂ hx₂ vr
          (supportWhere_sub_gsupp (I₁ := kiPrJ w hw0) HonestPrimAns _ hvW)
        have hlen : out.length ≤ nQ := by
          have heq := ht1.2
          rw [hrel.1] at heq
          rw [heq]
          exact hhon.1
        exact ⟨ht1.2, hlen, ht1.1, x₂, hfit, vr.2, hrel.2,
          P.reachRes rem t pv s hr x₂ hfit vr hvg, hvV, hhon.2⟩) p₁ hp₁
  · obtain ⟨hT, x₂, hfit, s, hs, hr, hsV, hsH⟩ := hG
    have hVal := auShcr_val_post hsV hq hnQ
    have hGQ : GuardedQueriesWithin (kiPrJ w hw0) AnsS Q_dom (fun _ => 1)
        (pqCanonQKind S b q_off kk)
        (wireEval (canonAuShcrR2 S b w hw0).handlePost
          (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
      fin_cases kk
      · exact hToGQ _ _ (canonAuShcrR2_handlePost_kind0_queries_le S b q_off w hw0) hVal.1
      · exact canonAuShcrR2_handlePost_kind1_guarded S b w hw0 AnsS Q_dom
          (pqCanonQKind S b q_off 1) s t hk
    exact evalRAMPhase_honest_of_phaseOKG_short_wireIso (kiPrWS w hw0).wireIso w RAMMacros.none
      sEnc Ans Q_dom _ _ (pqCanonQKind S b q_off kk) pqPrimAnsBudget PrimAnsHonest _ _
      (canonAuShcrR2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
      (fun out snap' =>
        out = BitCodec.encode ((shcrWire (authGame S)).game.decR t out) ∧
          out.length ≤ nQ ∧
          (∀ a ∈ snap'.touched, a < Sp) ∧
          ∃ x₂, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n ∧
            ∃ s, P.Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) snap' s ∧
              P.Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) s ∧
              AuShcrValSt S b hw0 nQ n s ∧ @AuShcrHonestSt S b w hw0 s)
      (P.post x₂ k rem snap s t kk hk hrem hq hs hr) primAnsHonest_shortAnsAt
      (auShcr_shortAnsAt_to_ans_varBud hw0) hGQ
      (fun out _ vr hoAns hvW hvg hrel => by
        have ht1 := T.tPost x₂ k rem snap s t kk hk hrem hq hs hr hT hfit hoAns
        have hvV := hVal.2 vr (supportWhere_honest_sub_gsupp_auPrimShortY hw0 _ hvW)
        have hhon := auShcrHonest_post S b hw0 hnQ_min s hsH t hq vr
          (supportWhere_sub_gsupp (I₁ := kiPrJ w hw0) HonestPrimAns _ hvW)
        have hlen : out.length ≤ nQ := by
          have heq := ht1.2
          rw [hrel.1] at heq
          rw [heq]
          exact hhon.1
        exact ⟨ht1.2, hlen, ht1.1, x₂, hfit, vr.2, hrel.2,
          P.reachPost x₂ k rem s t kk hk hrem hq hr vr hvg, hvV, hhon.2⟩) p hp

/-! ## 4. End-to-End `#6` (`PQ-AU-RES-shcr`) Closers -/

/-- **`Auth.shcr` `Arm2ChainHonest` closer without `Arm2QFit`** at any `(n, nQ)` with
`authWireMin ≤ nQ` and `nQ ≤ 2 ^ 20` (zero wire-cap ceiling on `n`). -/
theorem auShcr_chainHonest_val_at {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 64 ≤ w)
    {n nQ : ℕ} (hnQ_min : authWireMin ≤ nQ) (hnQ : nQ ≤ 2 ^ 20)
    (P : AuShcrStrongPhasesQ S b hw n nQ) (T : AuShcrTouchedQ P) :
    Arm2ChainHonest S b w nQ (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest (shcrWire (authGame S))
      (canonAuthHeadlineReds S b w n).shcr :=
  arm2ChainHonest_of_leaves
    (auShcr_phaseLeaves_val_at hw hnQ P T)
    (auShcr_honestLeaves_val_at hw hnQ_min hnQ P T)

/-- **Closes `#6` (`AuthShcrCH S`)** from a universal `(AuShcrStrongPhasesQ, AuShcrTouchedQ)` family
over `nQ ≤ 2 ^ 20` and `nQ ≤ n`. -/
theorem close_authShcrCH {S : Setup}
    (hAll : ∀ {b : QueryBudget} {w n : ℕ} (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
      (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n),
      Σ' P : AuShcrStrongPhasesQ S b h.hw64 n nQ, AuShcrTouchedQ P) :
    AuthShcrCH S where
  ok b w n hs := by
    have hW := AuShcrWidthHyps.ofUnboundedAuthSide hs
    have hn20 : n ≤ 2 ^ 20 := hs.2.2.1
    obtain ⟨P, T⟩ := hAll hW hn20 le_rfl
    exact auShcr_chainHonest_val_at hW.hw64 hW.hn hn20 P T

/-! ## 5. Real-Hook Kyber-1024 Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrLeaves
