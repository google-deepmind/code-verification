/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHonest -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
public import Computational.Proofs.WordRAM.Form1.PhaseOKHalts -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedHs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.Kyber1024Delta.HeadlineProof

/-!
# `#6` (`PQ-AU-RES-shcr`) Query Bounds, Honest Pullbacks, Chain-Honest Closers, & Real-Hook Witnesses (`PqCanonAuthShcrQBounds`)

Untrusted proof module (`Computational/Proofs/`, `std3` axioms only). Establishes the complete
query-cap, answer-guard, honest-run pullback, parameterized `Arm2ChainHonest` closer, protocol
well-formed `AuthQuery` bit-length bound, and concrete Kyber-1024 Regime A / Regime B witnesses for
`Auth.shcr` (`canonAuShcrR2`):

1. **Answer & Domain Predicates + `ShortAnsAt` / `PrimAnsHonest` Bridges (§1):**
   Defines `auShcrAns` and `AuShcrShortDom`, proving `auShcr_shortAnsAt_to_ans`,
   `auShcr_shortAnsAt_to_ans_default`, `auShcr_shortAnsAt_of_nonVar`, `auShcr_honestAns_of_shortAns`,
   and honest Stage-1 / Stage-2 input bounds (`shcrIn₁_encode_le_authNIO`, `shcrIn₂_encode_le_authNIO`).
2. **All 6 Per-Phase Executed-Query Bounds on `canonAuShcrR2` (§2):**
   Proves `init = 0`, `chDone = 0`, `resume ≤ pqCanonQFix`, `finish ≤ pqCanonQFix`, tight
   `40 + 20 * min (min b.q_on b.q_total) S.N_dh ≤ pqCanonQKind _ _ _ 0` on `handlePre` and
   `handlePost`, and `GuardedQueriesWithin` on kind-1 (`roQuery` / `roRootQuery`) offline steps.
3. **Honest State/Pause Pullbacks on `canonAuShcrR2` (§3):**
   Lifts `ShcrHonestSt` and `ShcrHonestPause` to `(canonAuShcrR2 S b w hw0).σ` / `.π` and proves
   `auShcrHonest_{init,pre,res,post}` via `gsupp_canonAuCk_subset`.
4. **Parameterized `Arm2RunFactsQ`, `Arm2PhaseLeaves`, `Arm2HonestLeaves`, & `Arm2ChainHonest` Closers (§4):**
   Proves `auShcr_runFactsQ_at`, `auShcr_phaseLeaves_at`, `auShcr_honestFactsQ_of_reach`,
   `auShcr_honestLeaves_at`, `close_au_shcr_chainHonest_of_facts`, `close_au_shcr_chainHonest_at`,
   and `close_au_shcr_chainHonest` at general `(n, nQ)` with zero `ramWireMax` symbol.
5. **Protocol-Well-Formed `AuthQuery` Bound & Real-Hook Regime A / Regime B Witnesses (§5):**
   Defines `AuthQueryWellFormed` (`0` `ramWireMax`, `0` `encQ` cap), proves
   `encQ_auth_wellFormed_len_le ≤ authWireMin`, and instantiates concrete Kyber-1024 witnesses at
   `(w = 64, n = 2 ^ 20, q_total = 2 ^ 22)` and `(w = 192, n = 2 ^ 130, q_total = 2 ^ 30)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds

open Classical (propDecidable)
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt evalRAMPhase ramLoad ramRunPhase stepFuel wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var foldML iterM pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes HandshakeHdr PreKeyBundleInput PreKeyMsg Primitives
  QueryBudget Setup SetupFits32 primSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Costed (AuthPTag PB authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight samplerZeroQueryWeight
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin shcrWire)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext RS buPqspkB eCaseOpt pauseTy pdBu recvQTy
  sendQTy shcrGenSpkB shcrGenSpkB_queries shcrStTy tryPauseC tryPauseC_queries v)
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoVerification.E2E (modelPrims realUnreachedPrims)
open CryptoVerification.SignalSession (realPEParams)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024KemKeyGen_valid)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename compRename_queries embedTy
  mapComp_queries_le tlAuthPrim tlAuthPrim_primW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy corruptKB dispatchAuthQ genOpkKB
  initPrin1KeyKB registerKB roBaseShadowArmC roBothAvlTy roRootBaseShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (liftAuthPrim1
  shcrAcceptKB shcrAuth1KeyKindProgH shcrBaseArmC shcrKindHandlePostC shcrKindHandlePreC shcrSendKC
  syncShcrShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKBranchCostShcrH
  (shcrAcceptKB_queries_prim_le shcrSendKC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le roBaseShadowArmC_queries_zero roRootBaseShadowArmC_queries_zero
   syncRoBothC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseClampedHs
  (corruptKB_queries_prim_le genOpkKB_queries_prim_le initPrin1KeyKB_queries_prim_le
   registerKB_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
  (shcrKindChDoneC_queries_prim_le shcrKindFinishC_queries_prim_le shcrKindInitC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
  (shcrKindResumeC_queries_prim_le)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le
  modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInQ GuardedQueriesWithin PhaseOKG
  compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp guardRun
  numRegs wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length natToBits_length_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere supportWhere
  supportWhere_eq_support_simulateQ supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (AuthQueryBudgetShort
  primAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (HonestPrimAns
  evalRAMPhase_honest_of_phaseOKG_short_wireIso gsupp_canonAuCk_subset
  guardedQueriesWithin_of_compQFit_le guardedQueriesWithin_of_queries_zero supportWhere_sub_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp canonAuthPrimC
  canonAuthPrimC_queries mapQueryComp pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin answersInQ_implWhere
  compQFit_true guardedQueriesWithin_of_compOK_eq ramRunPhase_where_queries_le
  rightQueriesWithin_map_iff rightQueriesWithin_query_inl rightQueriesWithin_query_inr
  rightQueriesWithin_simulateQ_of_guarded shortAnsAt_wireIso_iff simulateQ_of_compOK_eq_q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (Arm2HonestFactsQ Arm2PhaseFacts
  Arm2QFit Arm2RunFactsQ PreOut arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHonest (ShcrHonestPause ShcrHonestSt
  shcrHonest_init shcrHonest_post shcrHonest_pre shcrHonest_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 queries_clampPhase1
  queries_clampPhase3 redQueriesIn2_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (stepCostBudgetRAM_floor
  stepCostBudgetRAM_quad_lb stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest
  canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2HonestLeaves Arm2PhaseLeaves
  arm2ChainHonest_of_leaves canonSpace shcrIn₁_fit shcrIn₂_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT canonAuShcrG_redGenOK2HT
  pqCanonTouchedAt_witness_regimeA_w64_n20_q22 pqCanonTouchedAt_witness_regimeB_w192_n130_q30
  pqCanonWitnessBudgetA pqCanonWitnessBudgetB pqCanonWitnessSetup
  supportWhere_sub_ans_of_guardedQueriesWithin wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_of_shortAnsAt
  isVarAuthPTag nativeAnsAG pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest ShcrIn₁Honest
  ShcrIn₂Honest UnboundedAuthSide authNIO pqPrimAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)

attribute [local instance] propDecidable

/-! ## 1. Answer Predicate `auShcrAns`, Domain Predicate `AuShcrShortDom`, & `ShortAnsAt` / Honest Bridges -/

/-- Native answer-bit guard of `canonAuShcrR2 S b w hw0` on `kiPrJ w hw0` at `auAuthPrimCapG authAnsCap`. -/
@[expose] def auShcrAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiPrJ w hw0) :=
  nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) (auAuthPrimCapG authAnsCap)

/-- Honest `KemShCr` Stage-1 input `(pk, sk)` (`1568 × 3168` bytes) fits `authNIO n` for all `n`. -/
theorem shcrIn₁_encode_le_authNIO {S : Setup} (n : ℕ) (x : Bytes × Bytes) (hx : ShcrIn₁Honest x) :
    ((shcrWire (authGame S)).cIn₁.encode x).length ≤ authNIO n :=
  (shcrIn₁_fit (authGame S) n x hx).trans (Nat.le_max_left _ _)

/-- Honest `KemShCr` Stage-2 input `(ss, ct)` (`32 × 1568` bytes) fits `authNIO n` for all `n`. -/
theorem shcrIn₂_encode_le_authNIO {S : Setup} (n : ℕ) (c : Bytes) (x₂ : Bytes × Bytes)
    (hx₂ : ShcrIn₂Honest c x₂) :
    ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n :=
  (shcrIn₂_fit (authGame S) n c x₂ hx₂).trans (Nat.le_max_left _ _)

/-! ## 2. All 6 Per-Phase Executed-Query Bounds on `canonAuShcrR2` -/

theorem canonPrimReSamp_queries_unit (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (reSampC (pqBaseSampFn w hw0 : SampFn pqAuthPrimIface)
      (canonAuthPrimC tightWidths cm)).queries (fun _ => 1) (fun _ => 0) =
      cm.queries (fun _ => 1) (fun _ => 0) :=
  let f : SampFn pqAuthPrimIface := pqBaseSampFn w hw0
  (queries_reSampC (I := pqAuthPrimIface) f (fun _ => 1) (fun _ => 0)
    (canonAuthPrimC tightWidths cm)).trans
    (canonAuthPrimC_queries tightWidths (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) cm)

/-- `(canonAuShcrR2 S b w hw0).init` makes `0` `pqAuthPrimIface` queries. -/
theorem canonAuShcrR2_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonPrimReSamp_queries_unit w hw0
    (clampIn2 (shcrAuth1KeyKindProgH S b)).init).trans ?_
  rw [queries_clampPhase1]
  exact shcrKindInitC_queries_prim_le S b

/-- `(canonAuShcrR2 S b w hw0).chDone` makes `0` `pqAuthPrimIface` queries. -/
theorem canonAuShcrR2_chDone_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).chDone.queries (fun _ => 1) (fun _ => 0) = 0 :=
  (canonPrimReSamp_queries_unit w hw0 (shcrAuth1KeyKindProgH S b).chDone).trans
    (shcrKindChDoneC_queries_prim_le S (AuthKindFuels.ofBudget S b))

/-- `(canonAuShcrR2 S b w hw0).resume` makes `≤ 20` `pqAuthPrimIface` queries. -/
theorem canonAuShcrR2_resume_queries_le_20 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).resume.queries (fun _ => 1) (fun _ => 0) ≤ 20 := by
  refine (canonPrimReSamp_queries_unit w hw0
    (clampIn2 (shcrAuth1KeyKindProgH S b)).resume).trans_le ?_
  rw [queries_clampPhase3]
  exact shcrKindResumeC_queries_prim_le S (AuthKindFuels.ofBudget S b)

/-- `(canonAuShcrR2 S b w hw0).resume` queries fit within `pqCanonQFix S b q_off` for every `q_off`. -/
theorem canonAuShcrR2_resume_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).resume.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b q_off := by
  have h20 := canonAuShcrR2_resume_queries_le_20 S b w hw0
  have hflR := stepCostBudgetRAM_floor S b
  have hflS := stepCostBudgetSplitRAM_decomp S b q_off
  dsimp only at hflS
  exact le_min (h20.trans (by omega)) (h20.trans (by omega))

/-- `(canonAuShcrR2 S b w hw0).finish` makes `≤ min b.q_on b.q_total` `pqAuthPrimIface` queries. -/
theorem canonAuShcrR2_finish_queries_le_mOn (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).finish.queries (fun _ => 1) (fun _ => 0) ≤ min b.q_on b.q_total := by
  refine (canonPrimReSamp_queries_unit w hw0
    (clampIn2 (shcrAuth1KeyKindProgH S b)).finish).trans_le ?_
  rw [queries_clampPhase3]
  have hq := shcrKindFinishC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  rwa [AuthKindFuels.K_on_eq_M_on S b] at hq

/-- `(canonAuShcrR2 S b w hw0).finish` queries fit within `pqCanonQFix S b q_off` for every `q_off`. -/
theorem canonAuShcrR2_finish_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ) (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b q_off := by
  have hm := canonAuShcrR2_finish_queries_le_mOn S b w hw0
  set M_on := min b.q_on b.q_total
  have hUnif : M_on ≤ stepCostBudgetRAM S b := by
    have hq := stepCostBudgetRAM_quad_lb S b
    have hle1 : M_on ≤ b.q_total := Nat.min_le_right _ _
    have hle2 : b.q_total ≤ 587776 * (b.q_total + 1) * (b.q_total + 1) := by nlinarith
    exact hle1.trans (hle2.trans hq)
  have hSplit : M_on ≤ stepCostBudgetSplitRAM S b q_off := by
    have hs := stepCostBudgetSplitRAM_decomp S b q_off
    dsimp only at hs
    have hle : M_on ≤ 587776 * (M_on * (M_on + 1)) + 587776 := by nlinarith
    exact hle.trans (le_trans (Nat.le_add_right _ _) hs)
  exact le_min (hm.trans hUnif) (hm.trans hSplit)

private theorem liftAuthPrim1_queries_le_unit {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftAuthPrim1 c e).queries (fun _ => 1) (fun _ => 0) ≤ c.queries (fun _ => 1) (fun _ => 0) := by
  have hm := mapComp_queries_le tlAuthPrim (fun _ => 1) (fun _ => 0)
    authPrimIfacePrimQueryWeight tlAuthPrim_primW c
  unfold liftAuthPrim1
  simp only [Comp.queries, Nat.zero_add]
  rw [compRename_queries]
  exact hm

private theorem syncShcrShadowRespC_queries_unit_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncShcrShadowRespC cap scsE roBothE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  unfold syncShcrShadowRespC
  simp only [Comp.queries, syncRoBothC_queries_zero, Nat.add_zero]

private theorem shcrBaseArmC_queries_unit_le (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RS)
    {Γ : List (Ty pqAtomicSig)} {Q : ℕ}
    (hq : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
      (st : Var Γ₁ authStateTy) (x : Var Γ₂ arg),
      (step (Δ := Δ) st x).queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    (shcrBaseArmC S step (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) ≤ Q := by
  have hl := liftAuthPrim1_queries_le_unit
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun st =>
     _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
     step st x)
    (.pair (.fst (.fst .v1)) .v0 :
      Expr pqAtomicOps (embedTy arg :: .prod (embedTy shcrStTy) roBothAvlTy :: Γ) _)
  have h0 := hq (st := .vz) (x := .vz)
    (Γ₁ := [authStateTy, .prod authStateTy arg])
    (Γ₂ := [arg, authStateTy, .prod authStateTy arg])
    (Δ := [arg, authStateTy, .prod authStateTy arg])
  unfold shcrBaseArmC
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.add_zero, Nat.zero_add] at hl ⊢
  exact hl.trans h0

/-- Tight online `handlePre` query bound (`≤ 40 + 20 * min M_on S.N_dh ≤ pqCanonQKind S b q_off 0`
for all `q_off`, preserving `min F.K_on S.N_dh` even when `b.q_on = 0`). -/
theorem canonAuShcrR2_handlePre_kind0_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ)
    (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).handlePre.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b q_off 0 := by
  refine (canonPrimReSamp_queries_unit w hw0 (shcrAuth1KeyKindProgH S b).handlePre).trans_le ?_
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  set M_on := min b.q_on b.q_total
  have hEqMin : min F.K_on S.N_dh = min M_on S.N_dh := by rw [hKon]
  have hSendPre : ∀ opk : Bool,
      (Comp.bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (tryPauseC S F.K_on opk s x) fun p =>
           .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d))))
          (.pair (.fst .v1) .v0 :
            Expr pqAtomicOps [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _))
        (.caseOpt .v0
          (.bind (.bind (liftAuthPrim1
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
               _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
               shcrSendKC S F.K_on F.K_ro opk s x)
              (.pair (.fst .v2) .v1))
            (syncShcrShadowRespC F.K_cap .v0 (.snd .v3)))
            (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))).queries (fun _ => 1) (fun _ => 0) ≤
        40 + 20 * min M_on S.N_dh := by
    intro opk
    let Δs := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]
    have hl1 := liftAuthPrim1_queries_le_unit
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV (tryPauseC S F.K_on opk s x) fun p =>
       .ret (eCaseOpt (v p) .noneE fun d => .someE (.pair (buPqspkB (pdBu (v d))) (v d))))
      (.pair (.fst .v1) .v0 :
        Expr pqAtomicOps [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _)
    have hl2 := liftAuthPrim1_queries_le_unit
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       shcrSendKC S F.K_on F.K_ro opk s x)
      (.pair (.fst .v2) .v1 :
        Expr pqAtomicOps [embedTy (.opt (.prod (B 1568) pauseTy)),
          authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _)
    have hqp : (tryPauseC S F.K_on opk (.vz : Var [shcrStTy, .prod shcrStTy sendQTy] _)
        (.vz : Var Δs _) (Δ := Δs)).queries (fun _ => 1) (fun _ => 0) = 5 + 10 * min F.K_on S.N_dh :=
      tryPauseC_queries S F.K_on opk _ _
    have hqs : (shcrSendKC S F.K_on F.K_ro opk (.vz : Var [shcrStTy, .prod shcrStTy sendQTy] _)
        (.vz : Var Δs _) (Δ := Δs)).queries (fun _ => 1) (fun _ => 0) ≤ 25 + 10 * min F.K_on S.N_dh :=
      shcrSendKC_queries_prim_le S F.K_on F.K_ro opk _ _
    simp only [Comp.queries, syncShcrShadowRespC_queries_unit_zero]
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.add_zero, Nat.zero_add] at hl1 hl2 ⊢
    omega
  have hRecvPre : ∀ opk : Bool,
      (Comp.bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           shcrAcceptKB S F.K_on F.K_ro opk s x)
          (.pair (.fst .v1) .v0 :
            Expr pqAtomicOps [authRecvQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))).queries (fun _ => 1) (fun _ => 0) ≤
        40 + 20 * min M_on S.N_dh := by
    intro opk
    let Δr := [recvQTy, shcrStTy, .prod shcrStTy recvQTy]
    have hl := liftAuthPrim1_queries_le_unit
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       shcrAcceptKB S F.K_on F.K_ro opk s x)
      (.pair (.fst .v1) .v0 :
        Expr pqAtomicOps [authRecvQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _)
    have hqa : (shcrAcceptKB S F.K_on F.K_ro opk (.vz : Var [shcrStTy, .prod shcrStTy recvQTy] _)
        (.vz : Var Δr _) (Δ := Δr)).queries (fun _ => 1) (fun _ => 0) ≤ 22 + 4 * min F.K_on S.N_dh :=
      shcrAcceptKB_queries_prim_le S F.K_on F.K_ro opk _ _
    simp only [Comp.queries, syncShcrShadowRespC_queries_unit_zero]
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add] at hl ⊢
    omega
  change (shcrKindHandlePreC S F).queries (fun _ => 1) (fun _ => 0) ≤ _
  unfold shcrKindHandlePreC
  dsimp only
  refine le_trans (dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 1) (fun _ => 0)
    (Q := 40 + 20 * min M_on S.N_dh) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by omega)
  · simp only [Comp.queries, Nat.add_zero]
    exact (shcrBaseArmC_queries_unit_le S (fun st u => initPrin1KeyKB F st u)
      (initPrin1KeyKB_queries_prim_le F)).trans (by omega)
  · simp only [Comp.queries, Nat.add_zero]
    exact (shcrBaseArmC_queries_unit_le S (fun st u => corruptKB F st u)
      (fun st u => le_of_eq (corruptKB_queries_prim_le F st u))).trans (by omega)
  · simp only [Comp.queries, Nat.add_zero]
    have hl := liftAuthPrim1_queries_le_unit
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       shcrGenSpkB S F.K_on s x)
      (.pair (.fst .v1) .v0 :
        Expr pqAtomicOps [.prod .nat .nat, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _)
    have hq : (shcrGenSpkB S F.K_on
        (.vz : Var [shcrStTy, .prod shcrStTy (.prod .nat .nat)] _)
        (.vz : Var [.prod .nat .nat, shcrStTy, .prod shcrStTy (.prod .nat .nat)] _)
        (Δ := [.prod .nat .nat, shcrStTy, .prod shcrStTy (.prod .nat .nat)])).queries
        (fun _ => 1) (fun _ => 0) = 4 :=
      shcrGenSpkB_queries S F.K_on _ _
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add] at hl ⊢
    omega
  · simp only [Comp.queries, Nat.add_zero]
    exact (shcrBaseArmC_queries_unit_le S (fun st x => genOpkKB F st x)
      (genOpkKB_queries_prim_le F)).trans (by omega)
  · exact hSendPre true
  · exact hSendPre false
  · simp only [Comp.queries, Nat.add_zero]; exact hRecvPre true
  · simp only [Comp.queries, Nat.add_zero]; exact hRecvPre false
  · simp only [Comp.queries, Nat.add_zero]
    erw [roBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap]
    omega
  · simp only [Comp.queries, Nat.add_zero]
    erw [roRootBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap]
    omega
  · simp only [Comp.queries]
    omega
  · simp only [Comp.queries, Nat.add_zero]
    exact (shcrBaseArmC_queries_unit_le S (fun st sk => registerKB st sk)
      registerKB_queries_prim_le).trans (by omega)

/-- Tight online `handlePost` query bound (`≤ 40 + 20 * min M_on S.N_dh ≤ pqCanonQKind S b q_off 0`). -/
theorem canonAuShcrR2_handlePost_kind0_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ)
    (hw0 : 0 < w) :
    (canonAuShcrR2 S b w hw0).handlePost.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b q_off 0 := by
  refine (canonPrimReSamp_queries_unit w hw0 (shcrAuth1KeyKindProgH S b).handlePost).trans_le ?_
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  set M_on := min b.q_on b.q_total
  have hEqMin : min F.K_on S.N_dh = min M_on S.N_dh := by rw [hKon]
  have hSendPost : ∀ opk : Bool,
      (Comp.bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           shcrSendKC S F.K_on F.K_ro opk s x)
          (.pair (.fst .v1) .v0 :
            Expr pqAtomicOps [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))).queries (fun _ => 1) (fun _ => 0) ≤
        40 + 20 * min M_on S.N_dh := by
    intro opk
    let Δs := [sendQTy, shcrStTy, .prod shcrStTy sendQTy]
    have hl := liftAuthPrim1_queries_le_unit
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       shcrSendKC S F.K_on F.K_ro opk s x)
      (.pair (.fst .v1) .v0 :
        Expr pqAtomicOps [authSendQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _)
    have hqs : (shcrSendKC S F.K_on F.K_ro opk (.vz : Var [shcrStTy, .prod shcrStTy sendQTy] _)
        (.vz : Var Δs _) (Δ := Δs)).queries (fun _ => 1) (fun _ => 0) ≤ 25 + 10 * min F.K_on S.N_dh :=
      shcrSendKC_queries_prim_le S F.K_on F.K_ro opk _ _
    simp only [Comp.queries, syncShcrShadowRespC_queries_unit_zero]
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add] at hl ⊢
    omega
  have hRecvPost : ∀ opk : Bool,
      (Comp.bind (liftAuthPrim1
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
           _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
           shcrAcceptKB S F.K_on F.K_ro opk s x)
          (.pair (.fst .v1) .v0 :
            Expr pqAtomicOps [authRecvQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _))
        (syncShcrShadowRespC F.K_cap .v0 (.snd .v2))).queries (fun _ => 1) (fun _ => 0) ≤
        40 + 20 * min M_on S.N_dh := by
    intro opk
    let Δr := [recvQTy, shcrStTy, .prod shcrStTy recvQTy]
    have hl := liftAuthPrim1_queries_le_unit
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       shcrAcceptKB S F.K_on F.K_ro opk s x)
      (.pair (.fst .v1) .v0 :
        Expr pqAtomicOps [authRecvQAtomicTy, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _)
    have hqa : (shcrAcceptKB S F.K_on F.K_ro opk (.vz : Var [shcrStTy, .prod shcrStTy recvQTy] _)
        (.vz : Var Δr _) (Δ := Δr)).queries (fun _ => 1) (fun _ => 0) ≤ 22 + 4 * min F.K_on S.N_dh :=
      shcrAcceptKB_queries_prim_le S F.K_on F.K_ro opk _ _
    simp only [Comp.queries, syncShcrShadowRespC_queries_unit_zero]
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add] at hl ⊢
    omega
  change (shcrKindHandlePostC S F).queries (fun _ => 1) (fun _ => 0) ≤ _
  unfold shcrKindHandlePostC
  dsimp only
  refine le_trans (dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 1) (fun _ => 0)
    (Q := 40 + 20 * min M_on S.N_dh) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by omega)
  · exact (shcrBaseArmC_queries_unit_le S (fun st u => initPrin1KeyKB F st u)
      (initPrin1KeyKB_queries_prim_le F)).trans (by omega)
  · exact (shcrBaseArmC_queries_unit_le S (fun st u => corruptKB F st u)
      (fun st u => le_of_eq (corruptKB_queries_prim_le F st u))).trans (by omega)
  · have hl := liftAuthPrim1_queries_le_unit
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
       shcrGenSpkB S F.K_on s x)
      (.pair (.fst .v1) .v0 :
        Expr pqAtomicOps [.prod .nat .nat, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q] _)
    have hq : (shcrGenSpkB S F.K_on
        (.vz : Var [shcrStTy, .prod shcrStTy (.prod .nat .nat)] _)
        (.vz : Var [.prod .nat .nat, shcrStTy, .prod shcrStTy (.prod .nat .nat)] _)
        (Δ := [.prod .nat .nat, shcrStTy, .prod shcrStTy (.prod .nat .nat)])).queries
        (fun _ => 1) (fun _ => 0) = 4 :=
      shcrGenSpkB_queries S F.K_on _ _
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.ReductionDsl.Comp.letC, Comp.queries, Nat.zero_add] at hl ⊢
    omega
  · exact (shcrBaseArmC_queries_unit_le S (fun st x => genOpkKB F st x)
      (genOpkKB_queries_prim_le F)).trans (by omega)
  · exact hSendPost true
  · exact hSendPost false
  · exact hRecvPost true
  · exact hRecvPost false
  · simp only [Comp.queries, Nat.add_zero]
    erw [roBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap]
    omega
  · simp only [Comp.queries, Nat.add_zero]
    erw [roRootBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap]
    omega
  · simp only [Comp.queries]
    omega
  · exact (shcrBaseArmC_queries_unit_le S (fun st sk => registerKB st sk)
      registerKB_queries_prim_le).trans (by omega)

private theorem dispatchAuthQ_shcr_kind1_guarded (S : Setup) (w : ℕ) (hw0 : 0 < w)
    {stTy outTy : Ty pqAtomicSig}
    (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : stTy.denote) (t : AuthQuery S)
    (ht : (∃ sec, t = .roQuery sec) ∨ (∃ rk dh, t = .roRootQuery rk dh))
    (hComp : Comp pqAtomicOps pqAuthPrimIface [stTy, (authCodec S).Q] outTy)
    (a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)
    (hDisp : hComp = dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)
    (hzRo : armRo.queries (fun _ => 1) (fun _ => 0) = 0)
    (hzRt : armRoRoot.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths hComp))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hDisp]
  rcases ht with ⟨sec, rfl⟩ | ⟨rk, dh, rfl⟩
  · dsimp only [dispatchAuthQ, canonAuthPrimC, mapQueryComp, reSampC, wireEval, authCodec,
      _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
    refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
    change (reSampC (pqBaseSampFn w hw0 : SampFn pqAuthPrimIface)
      (canonAuthPrimC tightWidths (compRename _ armRo))).queries (fun _ => 1) (fun _ => 0) = 0
    rw [canonPrimReSamp_queries_unit w hw0 _]
    erw [compRename_queries]
    exact hzRo
  · dsimp only [dispatchAuthQ, canonAuthPrimC, mapQueryComp, reSampC, wireEval, authCodec,
      _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
    refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
    change (reSampC (pqBaseSampFn w hw0 : SampFn pqAuthPrimIface)
      (canonAuthPrimC tightWidths (compRename _ armRoRoot))).queries (fun _ => 1) (fun _ => 0) = 0
    rw [canonPrimReSamp_queries_unit w hw0 _]
    erw [compRename_queries]
    exact hzRt

/-- On kind-1 (`roQuery` / `roRootQuery`), `(canonAuShcrR2 S b w hw0).handlePre` makes `0`
`pqAuthPrimIface` queries, satisfying `GuardedQueriesWithin` at any `A`, `Q`, and `Q_cap`. -/
theorem canonAuShcrR2_handlePre_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
      (wireEval (canonAuShcrR2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let F := AuthKindFuels.ofBudget S b
  let St : Ty pqAtomicSig := .prod (embedTy shcrStTy) roBothAvlTy
  let Out : Ty pqAtomicSig := .sum (.prod (authCodec S).R St)
    (.prod (PB 1568) (.prod (embedTy pauseTy) St))
  let roArm : Comp pqAtomicOps pqAuthPrimIface [PB 192, St, (authCodec S).Q] Out :=
    .bind (.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
      (.ret (.inl .v0))
  let rtArm : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), St, (authCodec S).Q] Out :=
    .bind (.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
      (.ret (.inl .v0))
  have hzRo : roArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [roArm]
    simp only [Comp.queries, Nat.add_zero]
    erw [roBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap]
  have hzRt : rtArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [rtArm]
    simp only [Comp.queries, Nat.add_zero]
    erw [roRootBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap]
  have ht : (∃ sec, t = .roQuery sec) ∨ (∃ rk dh, t = .roRootQuery rk dh) := by
    cases t with
    | roQuery sec => exact Or.inl ⟨sec, rfl⟩
    | roRootQuery rk dh => exact Or.inr ⟨rk, dh, rfl⟩
    | _ => cases hk
  exact dispatchAuthQ_shcr_kind1_guarded S w hw0 A Q Q_cap s t ht (shcrKindHandlePreC S F)
    _ _ _ _ _ _ _ _ roArm rtArm _ _ rfl hzRo hzRt

/-- On kind-1 (`roQuery` / `roRootQuery`), `(canonAuShcrR2 S b w hw0).handlePost` makes `0`
`pqAuthPrimIface` queries, satisfying `GuardedQueriesWithin` at any `A`, `Q`, and `Q_cap`. -/
theorem canonAuShcrR2_handlePost_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
      (wireEval (canonAuShcrR2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let F := AuthKindFuels.ofBudget S b
  let St : Ty pqAtomicSig := .prod (embedTy shcrStTy) roBothAvlTy
  let Out : Ty pqAtomicSig := .prod (authCodec S).R St
  let roArm : Comp pqAtomicOps pqAuthPrimIface [PB 192, St, (authCodec S).Q] Out :=
    .bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))
  let rtArm : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), St, (authCodec S).Q] Out :=
    .bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
      (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))
  have hzRo : roArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [roArm]
    simp only [Comp.queries, Nat.add_zero]
    erw [roBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap]
  have hzRt : rtArm.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [rtArm]
    simp only [Comp.queries, Nat.add_zero]
    erw [roRootBaseShadowArmC_queries_zero aiAuthPrim (fun _ => 1) F.K_cap]
  have ht : (∃ sec, t = .roQuery sec) ∨ (∃ rk dh, t = .roRootQuery rk dh) := by
    cases t with
    | roQuery sec => exact Or.inl ⟨sec, rfl⟩
    | roRootQuery rk dh => exact Or.inr ⟨rk, dh, rfl⟩
    | _ => cases hk
  exact dispatchAuthQ_shcr_kind1_guarded S w hw0 A Q Q_cap s t ht (shcrKindHandlePostC S F)
    _ _ _ _ _ _ _ _ roArm rtArm _ _ rfl hzRo hzRt

/-! ## 3. Honest State/Pause Pullbacks on `canonAuShcrR2` -/

/-- Honest-run state invariant lifted to `(canonAuShcrR2 S b w hw0).σ.denote`. -/
@[expose] def AuShcrHonestSt {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w} :
    (canonAuShcrR2 S b w hw0).σ.denote → Prop :=
  @ShcrHonestSt S b

/-- Honest-run pause invariant lifted to `(canonAuShcrR2 S b w hw0).π.denote` and `.σ.denote`. -/
@[expose] def AuShcrHonestPause {S : Setup} {b : QueryBudget} {w : ℕ} {hw0 : 0 < w} :
    AuthQuery S → (canonAuShcrR2 S b w hw0).π.denote → (canonAuShcrR2 S b w hw0).σ.denote → Prop :=
  @ShcrHonestPause S b

attribute [local irreducible] shcrAuth1KeyKindProgH

set_option linter.constructorNameAsVariable false in
theorem auShcrHonest_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (x₁ : Bytes × Bytes) (hx₁ : ShcrIn₁Honest x₁)
    (vr : (Ty.unit.prod (canonAuShcrR2 S b w hw0).σ).denote)
    (hv : vr ∈ gsupp (kiPrJ w hw0) HonestPrimAns
      (wireEval (canonAuShcrR2 S b w hw0).init (.cons x₁ .nil))) :
    @AuShcrHonestSt S b w hw0 vr.2 :=
  shcrHonest_init S b x₁ hx₁ vr
    (gsupp_canonAuCk_subset hw0 (clampIn2 (shcrAuth1KeyKindProgH S b)).init
      (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).init (.cons x₁ .nil) hv)

set_option linter.constructorNameAsVariable false in
theorem auShcrHonest_pre (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonAuShcrR2 S b w hw0).σ.denote)
    (hs : @AuShcrHonestSt S b w hw0 s) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n)
    (vr : ((Ty.prod (authCodec S).R (canonAuShcrR2 S b w hw0).σ).sum
      (Ty.prod (PB 1568)
        (Ty.prod (canonAuShcrR2 S b w hw0).π (canonAuShcrR2 S b w hw0).σ))).denote)
    (hv : vr ∈ gsupp (kiPrJ w hw0) HonestPrimAns
      (wireEval (canonAuShcrR2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    match vr with
    | .inl (r, s') =>
        (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n ∧ @AuShcrHonestSt S b w hw0 s'
    | .inr (_, pv, s') => @AuShcrHonestPause S b w hw0 t pv s' := by
  have h := shcrHonest_pre S b hn s hs t ht vr
    (gsupp_canonAuCk_subset hw0 (shcrAuth1KeyKindProgH S b).handlePre
      (shcrAH_inRange S b).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) hv)
  rcases vr with ⟨r, s'⟩ | ⟨_, pv, s'⟩
  · exact h
  · exact h

set_option linter.constructorNameAsVariable false in
theorem auShcrHonest_res (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (pv : (canonAuShcrR2 S b w hw0).π.denote) (s : (canonAuShcrR2 S b w hw0).σ.denote)
    (hp : @AuShcrHonestPause S b w hw0 t pv s) (_c : Bytes) (x₂ : Bytes × Bytes)
    (hx₂ : ShcrIn₂Honest _c x₂)
    (vr : (Ty.prod (authCodec S).R (canonAuShcrR2 S b w hw0).σ).denote)
    (hv : vr ∈ gsupp (kiPrJ w hw0) HonestPrimAns
      (wireEval (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil))))) :
    (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ @AuShcrHonestSt S b w hw0 vr.2 :=
  shcrHonest_res S b hn t ht pv s hp _c x₂ hx₂ vr
    (gsupp_canonAuCk_subset hw0 (clampIn2 (shcrAuth1KeyKindProgH S b)).resume
      (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)).resume
      (.cons s (.cons pv (.cons x₂ .nil))) hv)

set_option linter.constructorNameAsVariable false in
theorem auShcrHonest_post (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonAuShcrR2 S b w hw0).σ.denote)
    (hs : @AuShcrHonestSt S b w hw0 s) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n)
    (vr : (Ty.prod (authCodec S).R (canonAuShcrR2 S b w hw0).σ).denote)
    (hv : vr ∈ gsupp (kiPrJ w hw0) HonestPrimAns
      (wireEval (canonAuShcrR2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ @AuShcrHonestSt S b w hw0 vr.2 :=
  shcrHonest_post S b hn s hs t ht vr
    (gsupp_canonAuCk_subset hw0 (shcrAuth1KeyKindProgH S b).handlePost
      (shcrAH_inRange S b).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) hv)

attribute [local irreducible] canonAuShcrR2

/-! ## 4. Parameterized `Arm2RunFactsQ`, `Arm2PhaseLeaves`, `Arm2HonestLeaves`, & `Arm2ChainHonest` Closers -/

section GuardPhaseBridge
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}

theorem guardRun_pure_none {I : Iface S₀ T} (P : AnsPred I) {α : Type} :
    guardRun I P (pure none : OracleComp (unifSpec + wireSpec I) (Option α)) = pure none := by
  unfold guardRun; simp

theorem guardRun_inl {I : Iface S₀ T} (B : AnsPred I) {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + wireSpec I).Range (.inl u) → OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I B (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun z => guardRun I B (mx z) := by
  unfold guardRun; rw [run_simulateQ_ansGuard_inl, bind_assoc]

theorem guardRun_inr {I : Iface S₀ T} (B : AnsPred I) {α : Type} (g : I.Tag)
    (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) →
      OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I B (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= fun y =>
        if B g x y then guardRun I B (mx y) else pure none := by
  unfold guardRun; rw [run_simulateQ_ansGuard_inr, bind_assoc]
  exact congrArg (_ >>= ·) (funext fun y => by by_cases hy : B g x y <;> simp [hy])

theorem guardRun_and (I : Iface S₀ T) (P A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I (fun g x y => P g x y ∧ A g x y) oa = guardRun I P (guardRun I A oa) := by
  induction oa using OracleComp.inductionOn with
  | pure o => cases o <;> simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [guardRun_inl, guardRun_inl, guardRun_inl]; exact congrArg (_ >>= ·) (funext ih)
      · rw [guardRun_inr, guardRun_inr, guardRun_inr]; refine congrArg (_ >>= ·) (funext fun y => ?_)
        by_cases hP : P g x y <;> by_cases hA : A g x y
        · simp [hP, hA, ih y]
        · simp only [hP, hA, and_false, ↓reduceIte, guardRun_pure_none]
        · simp [hP, hA]
        · simp [hP, hA]

theorem map_option_guardRun (I : Iface S₀ T) (P : AnsPred I) {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    Option.map f <$> guardRun I P oa = guardRun I P (Option.map f <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure o => cases o <;> simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [map_bind, guardRun_inl, guardRun_inl, map_bind]; exact congrArg (_ >>= ·) (funext ih)
      · rw [map_bind, guardRun_inr, guardRun_inr, map_bind]; refine congrArg (_ >>= ·) (funext fun y => ?_)
        by_cases hP : P g x y <;> simp [hP, ih y]

theorem run_ansGuard_eq_guardRun_some (I : Iface S₀ T) (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    (simulateQ (ansGuard I A) oa).run = guardRun I A (some <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [map_bind, guardRun_inl, run_simulateQ_ansGuard_inl]; exact congrArg (_ >>= ·) (funext ih)
      · rw [map_bind, guardRun_inr, run_simulateQ_ansGuard_inr]
        exact congrArg (_ >>= ·) (funext fun y => by by_cases hA : A g x y <;> simp [hA, ih y])

theorem wireEvalA_and (I : Iface S₀ T) (P A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) :
    wireEvalA I (fun g x y => P g x y ∧ A g x y) cm ρ = guardRun I P (wireEvalA I A cm ρ) := by
  unfold wireEvalA; rw [run_ansGuard_eq_guardRun_some, run_ansGuard_eq_guardRun_some, guardRun_and]

theorem compOK_guardRun_and {I : Iface S₀ T} {P A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type}
    {Fz : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β))}
    (hEqA : Option.map Prod.fst <$> guardRun I A Fz = wireEvalA I A cm ρ) :
    Option.map Prod.fst <$> guardRun I (fun g x y => P g x y ∧ A g x y) Fz =
      wireEvalA I (fun g x y => P g x y ∧ A g x y) cm ρ := by
  rw [guardRun_and, map_option_guardRun, hEqA, wireEvalA_and]

theorem phase3_sim_eq_guarded {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {r : ℕ} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (w : ℕ) (M : RAMMacros)
    (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r}
    (hload : ramLoad w snap bs = some c0) {lP lB lS tP tB tS hw : ℕ}
    {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop} {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    {V : Type} (Fz : OracleComp (unifSpec + wireSpec I) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop) (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
    (hS : BlockSpec (spec := wireSpec I) w M p (lP + lB) lS PreS PostS tS
      (fun c => pure (some (gS c))))
    (ptr len : Fin r) (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hF : tP + tB + tS + 1 + hw ≤ fuel)
    (hnn : none ∉ support (simulateQ impl Fz))
    (hfit : ∀ z, some z ∈ support Fz →
      Fits w ((gS z.2).data.regs ptr + wordsFor w ((gS z.2).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → wordsFor w ((gS z.2).data.regs len) ≤ hw) :
    simulateQ impl (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
      Option.map (fun z : V × RAMCfg r => (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2))) <$>
        simulateQ impl Fz := by
  have hB0 : BlockSpec (spec := wireSpec I) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by rw [Nat.zero_add]; exact blockSpec_supp hB
  have hPB := BlockSpec.seq (blockSpec_supp hP) hB0
    (by rintro c c' - rfl - ⟨-, hs⟩; simpa [eq_comm] using hs)
  have hS0 : BlockSpec (spec := wireSpec I) w M p (0 + (lP + lB)) lS PreS PostS tS
      (fun c => pure (some (gS c))) := by rw [Nat.zero_add]; exact hS
  have hPBS := BlockSpec.seq (blockSpec_supp hPB) hS0 (by
    rintro c c' - rfl hc' ⟨-, hsupp⟩
    simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    rcases hsupp with ⟨_ | z, ho, he⟩ <;> cases he
    exact hPreS z ho (by simpa using hc'))
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz) (by
    rintro c ⟨-, rfl⟩; simp only [obind_pure_some]; exact obind_map_det Fz Prod.snd gS)
  have hsim := fun c' hc' => (mem_support_sim_map_some impl (gS ∘ Prod.snd) Fz c').mp hc'
  rw [ramRunPhase_sim_eq impl w M p fuel snap bs hload hBlk (c0 := c0) rfl ptr len hhalt
    ((none_mem_support_sim_map impl _ Fz).not.mpr hnn)
    (fun c' hc' => by obtain ⟨z, hz, rfl⟩ := hsim c' hc'; exact hfit z (support_simulateQ_subset impl _ hz))
    (fun c' hc' => by obtain ⟨z, hz, rfl⟩ := hsim c' hc'; exact hwords z (support_simulateQ_subset impl _ hz))
    (hw := hw) (by omega), simulateQ_map, simulateQ_map, Functor.map_map]
  congr 1; funext o; cases o <;> rfl

theorem phaseOKG_where_halts_and_sub_guarded {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I (fun g x y => P ⟨g, x⟩ y ∧ Ans g x y) Q_dom (fun _ => 1) Q
      (wireEval cm ρ)) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      o ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) ∧
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧ c.queries ≤ Q ∧
        ∃ vr ∈ supportWhere P (wireEval cm ρ), vr ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m vr) := by
  set PA : AnsPred I := fun g x y => P ⟨g, x⟩ y ∧ Ans g x y
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hEqPA := compOK_guardRun_and (P := fun g x y => P ⟨g, x⟩ y) (hEqA (gP c0))
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h' => ⟨h'.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hAQ : AnswersInQ (implWhere (spec := wireSpec I) P) Q_dom PA :=
    answersInQ_implWhere PA Q_dom P (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩)
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 1) PA hAQ cm ρ (F (gP c0)) hEqPA hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := fun hn => by
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hval : ∀ z, some z ∈ support (simulateQ (implWhere P) (F (gP c0))) →
      z.1 ∈ support (simulateQ (implWhere P) (wireEval cm ρ)) := fun z hz => by
    have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨vr, hvr, he⟩ := h1; cases he; exact hvr
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq_guarded (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1
    PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hAQ_ans := answersInQ_implWhere Ans (fun _ _ => True) (wireAnsPred (I := I) Ans) (fun _ _ _ _ hy => hy)
  have hGQ_ans := wireEval_queriesWithin Ans (fun _ _ => True) (fun _ => 1) (fun _ => 0) cm ρ (compQFit_true Ans cm ρ)
  have hEq_ans := simulateQ_of_compOK_eq_q (implWhere (wireAnsPred (I := I) Ans)) (fun _ _ => True)
    (fun _ => 1) Ans hAQ_ans cm ρ (F (gP c0)) (hEqA (gP c0)) hGQ_ans
  have hnn_ans : none ∉ support (simulateQ (implWhere (wireAnsPred (I := I) Ans)) (F (gP c0))) := fun hn => by
    have h1 : none ∈ support (Option.map Prod.fst <$>
        simulateQ (implWhere (wireAnsPred (I := I) Ans)) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq_ans, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hPhaseEq_ans := phase3_sim_eq_guarded (implWhere (wireAnsPred (I := I) Ans)) w M p fuel snap
    bs hload hP (F (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega)
    hnn_ans (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hSubPA := supportWhere_sub_ans_of_guardedQueriesWithin PA Q_dom (fun _ => 1)
    (guardedQueriesWithin_of_compOK_eq hEqPA hGQ) P (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩)
  have hSubAns := supportWhere_mono (spec := wireSpec I) (P := wireAnsPred PA)
    (P' := wireAnsPred Ans) (fun _ _ hpa => hpa.2) (F (gP c0))
  have hRQ_wire : RightQueriesWithin (simulateQ (implWhere P) (wireEval cm ρ)) Q := by
    refine rightQueriesWithin_simulateQ_of_guarded (implWhere P)
      (fun u => rightQueriesWithin_query_inl u 0) (fun g x => ?_) Q_dom PA hAQ _ hGQ
    simp only [implWhere]; rw [rightQueriesWithin_map_iff]
    exact rightQueriesWithin_query_inr (spec := specWhere (wireSpec I) P) ⟨g, x⟩ 0
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) Q := by
    rw [hPhaseEq, rightQueriesWithin_map_iff, ← rightQueriesWithin_map_iff (Option.map Prod.fst),
      hEq, rightQueriesWithin_map_iff]; exact hRQ_wire
  intro o ho
  have ho_sim : o ∈ support (simulateQ (implWhere P)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) := by
    rwa [← supportWhere_eq_support_simulateQ]
  have ho_ans : o ∈ supportWhere (wireAnsPred (I := I) Ans)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) := by
    rw [supportWhere_eq_support_simulateQ, hPhaseEq_ans, support_map]
    have ho_sim' := ho_sim; rw [hPhaseEq, support_map] at ho_sim'; obtain ⟨oz, hoz, rfl⟩ := ho_sim'
    rw [← supportWhere_eq_support_simulateQ] at hoz ⊢; exact ⟨oz, hSubAns (hSubPA hoz), rfl⟩
  obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts (implWhere P) w M p fuel snap bs hload hP (F (gP c0))
    hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho_sim
  have hzr := support_simulateQ_subset (implWhere P) _ hz
  refine ⟨ho_ans, _, _, rfl, by omega, ramRunPhase_where_queries_le P w M p fuel snap bs Q hRQ_phase ho,
    z.1, ?_, (hexit z hzr).2.2, (hsufz z hzr).2.2.2⟩
  rw [supportWhere_eq_support_simulateQ]; exact hval z hz

end GuardPhaseBridge

theorem gsupp_mono_ans {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    {A₁ A₂ : AnsPred I₁} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) :
    gsupp I₁ A₁ oa ⊆ gsupp I₁ A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro v hv
      rw [mem_gsupp_pure_iff] at hv ⊢
      exact hv
  | query_bind t mx ih =>
      intro v hv
      rcases t with u | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
          mem_support_bind_iff] at hv ⊢
        obtain ⟨z, hz, h2⟩ := hv
        exact ⟨z, hz, ih z h2⟩
      · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr,
          mem_support_bind_iff] at hv ⊢
        obtain ⟨y, hy0, hy⟩ := hv
        by_cases h1 : A₁ g x y
        · simp only [h1, ↓reduceIte] at hy
          have hy2 := ih y hy
          simp only [gsupp, Set.mem_ofPred_eq] at hy2
          exact ⟨y, hy0, by simpa [hImp g x y h1] using hy2⟩
        · simp [h1] at hy

theorem compQFit_anti_ans {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A₁ A₂ : AnsPred I₁} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      compQFit A₂ Q cm ρ → compQFit A₁ Q cm ρ
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, _, h => h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_anti_ans hImp c ρ h.1,
       fun x hx => compQFit_anti_ans hImp k (.cons x ρ) (h.2 x (gsupp_mono_ans hImp _ hx))⟩
  | _, _, .ite e c₁ c₂, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs with he <;> simp only [he, ↓reduceIte] at h
      · exact compQFit_anti_ans hImp c₁ ρ h
      · exact compQFit_anti_ans hImp c₂ ρ h
  | _, _, .caseOpt e cn cs, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> simp only [he] at h
      · exact compQFit_anti_ans hImp cn ρ h
      · exact compQFit_anti_ans hImp cs (.cons _ ρ) h
  | _, _, .caseSum e cl cr, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> simp only [he] at h
      · exact compQFit_anti_ans hImp cl (.cons _ ρ) h
      · exact compQFit_anti_ans hImp cr (.cons _ ρ) h
  | _, _, .iter _ e body, ρ, h =>
      fun j hj a ha => compQFit_anti_ans hImp body (.cons a ρ)
        (h j hj a (gsupp_mono_ans hImp (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) ha))
  | _, _, .findM _ _ p, ρ, h => fun x hx => compQFit_anti_ans hImp p (.cons x ρ) (h x hx)
  | _, _, .anyM _ _ p, ρ, h => fun x hx => compQFit_anti_ans hImp p (.cons x ρ) (h x hx)
  | _, _, .mapM _ _ f, ρ, h => fun x hx => compQFit_anti_ans hImp f (.cons x ρ) (h x hx)
  | _, _, .consumeFirstM _ _ p _, ρ, h => fun x hx => compQFit_anti_ans hImp p (.cons x ρ) (h x hx)
  | _, _, .foldM _ xs init f, ρ, h =>
      fun j hj x hx acc hacc => compQFit_anti_ans hImp f (.cons x (.cons acc ρ))
        (h j hj x hx acc (gsupp_mono_ans hImp
          (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (init.eval ρ) ((xs.eval ρ).take j)) hacc))

/-- Compiled 2-stage transducer of `Auth.shcr` at `(w, n)` (equals `(canonAuthHeadlineReds S b w n).shcr`
when `64 ≤ w`). -/
abbrev auShcrArm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :=
  let hw0 : 0 < w := by omega
  let F := canonAuthHeadlineFuels S b n
  arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) (canonAuShcrR2 S b w hw0)
    (canonAuShcrNatRC2 S b hw n F) F.shcrKsPre F.shcrKsPost

/-! ## 5. Protocol-Well-Formed `AuthQuery` Bound & Real-Hook Regime A / Regime B Witnesses -/

/-- Protocol-well-formed `AuthQuery S` (standard PQXDH bundle/header/SPQR/AEAD/RO/key byte lengths,
carrying **zero `encQ` cap** and **zero `ramWireMax`**). -/
def AuthQueryWellFormed {S : Setup} : AuthQuery S → Prop
  | .sendOPK _ _ bu m0 m1 | .sendNoOPK _ _ bu m0 m1 =>
      bu.ikB.length ≤ 32 ∧ bu.spkB.length ≤ 32 ∧ bu.spkSig.length ≤ 64 ∧
      (match bu.opkB? with | none => True | some (_, pk) => pk.length ≤ 32) ∧
      bu.pqspkB.length ≤ 1568 ∧ bu.pqspkSig.length ≤ 64 ∧
      m0.length ≤ 4096 ∧ m1.length ≤ 4096
  | .recvOPK _ _ _ msg | .recvNoOPK _ _ _ msg =>
      msg.hdr.ikAPk.length ≤ 32 ∧ msg.hdr.ekAPk.length ≤ 32 ∧ msg.hdr.kemCt.length ≤ 1568 ∧
      msg.ephAPk.length ≤ 32 ∧ msg.pqRatchetMsg.length ≤ 8192 ∧ msg.aeadCt.length ≤ 8192
  | .roQuery sec => sec.length ≤ 256
  | .roRootQuery rk dh => rk.length ≤ 32 ∧ dh.length ≤ 32
  | .registerKey sk => sk.length ≤ 64
  | _ => True

/-- Every `AuthQueryWellFormed` query has canonical bit-encoding `≤ authWireMin` (`2 ^ 19`),
derived purely from the `Auth` query structure with **zero `ramWireMax`**. -/
theorem encQ_auth_wellFormed_len_le {S : Setup} (hS : SetupFits32 S) {q : AuthQuery S}
    (hq : AuthQueryWellFormed q) :
    ((authGame S).encQ q).length ≤ authWireMin := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hS
  have hp32 : ∀ x : UInt32, (BitCodec.encode x).length ≤ 70 := fun x => by
    show (List.ofFn fun (i : Fin 32) => x.toBitVec.getLsbD i.val).length ≤ 70
    simp
  have hfin : ∀ {m : ℕ} (hm : m ≤ 2 ^ 32) (i : Fin m), (BitCodec.encode i).length ≤ 70 := by
    intro m hm i
    show (BitCodec.encode i.val).length ≤ 70
    have hlt : i.val < 2 ^ 32 := lt_of_lt_of_le i.isLt hm
    have hb := bits_le_of_lt_two_pow (by decide) hlt
    have hl := encode_nat_length i.val
    have hn := natToBits_length_le i.val
    omega
  have htag : ∀ k : ℕ, k ≤ 16 → (BitCodec.encode k).length ≤ 20 := by
    intro k hk
    have hlt : k < 2 ^ 5 := by omega
    have hb := bits_le_of_lt_two_pow (by decide) hlt
    have hl := encode_nat_length k
    have hn := natToBits_length_le k
    omega
  have hbnd : ∀ bu : PreKeyBundleInput,
      bu.ikB.length ≤ 32 → bu.spkB.length ≤ 32 → bu.spkSig.length ≤ 64 →
      (match bu.opkB? with | none => True | some (_, pk) => pk.length ≤ 32) →
      bu.pqspkB.length ≤ 1568 → bu.pqspkSig.length ≤ 64 →
      (BitCodec.encode bu).length ≤ 20000 := by
    intro bu h1 h2 h3 h4 h5 h6
    have hop : (BitCodec.encode bu.opkB?).length ≤ 400 := by
      rcases hopk : bu.opkB? with _ | ⟨oid, pk⟩
      · show ([false] : List Bool).length ≤ 400; decide
      · rw [hopk] at h4
        show (true :: (BitCodec.encode oid ++ BitCodec.encode pk)).length ≤ 400
        have := hp32 oid
        simp only [List.length_cons, List.length_append, bytes_encode_length]
        omega
    change (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
      BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
      BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length ≤ 20000
    have := hp32 bu.spkId
    have := hp32 bu.pqspkId
    simp only [List.length_append, bytes_encode_length]
    omega
  have hmsg : ∀ m : PreKeyMsg,
      m.hdr.ikAPk.length ≤ 32 → m.hdr.ekAPk.length ≤ 32 → m.hdr.kemCt.length ≤ 1568 →
      m.ephAPk.length ≤ 32 → m.pqRatchetMsg.length ≤ 8192 → m.aeadCt.length ≤ 8192 →
      (BitCodec.encode m).length ≤ 200000 := by
    intro m h1 h2 h3 h4 h5 h6
    have hop : (BitCodec.encode m.hdr.opkId?).length ≤ 100 := by
      rcases m.hdr.opkId? with _ | oid
      · show ([false] : List Bool).length ≤ 100; decide
      · show (true :: BitCodec.encode oid).length ≤ 100
        have := hp32 oid
        simp only [List.length_cons]
        omega
    have hhdr : (BitCodec.encode m.hdr).length ≤ 20000 := by
      change (BitCodec.encode m.hdr.ikAPk ++ BitCodec.encode m.hdr.ekAPk ++
        BitCodec.encode m.hdr.spkId ++ BitCodec.encode m.hdr.opkId? ++
        BitCodec.encode m.hdr.pqspkId ++ BitCodec.encode m.hdr.kemCt).length ≤ 20000
      have := hp32 m.hdr.spkId
      have := hp32 m.hdr.pqspkId
      simp only [List.length_append, bytes_encode_length]
      omega
    change (BitCodec.encode m.hdr ++ BitCodec.encode m.ephAPk ++
      BitCodec.encode m.pqRatchetMsg ++ BitCodec.encode m.aeadCt).length ≤ 200000
    simp only [List.length_append, bytes_encode_length]
    omega
  have haw : (524288 : ℕ) = authWireMin := rfl
  rw [← haw]
  cases q with
  | initPrin u =>
      show (BitCodec.encode (0 : ℕ) ++ BitCodec.encode u).length ≤ 524288
      have := htag 0 (by decide); have := hfin hId u
      simp only [List.length_append]; omega
  | corruptIK u =>
      show (BitCodec.encode (1 : ℕ) ++ BitCodec.encode u).length ≤ 524288
      have := htag 1 (by decide); have := hfin hId u
      simp only [List.length_append]; omega
  | genSPK u j =>
      show (BitCodec.encode (2 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j).length ≤ 524288
      have := htag 2 (by decide); have := hfin hId u; have := hfin hRecv j
      simp only [List.length_append]; omega
  | genOPK u j o =>
      show (BitCodec.encode (3 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
        BitCodec.encode o).length ≤ 524288
      have := htag 3 (by decide); have := hfin hId u; have := hfin hRecv j; have := hfin hOpk o
      simp only [List.length_append]; omega
  | sendOPK u i bu m0 m1 =>
      obtain ⟨h1, h2, h3, h4, h5, h6, hm0, hm1⟩ := hq
      show (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ 524288
      have := htag 4 (by decide); have := hfin hId u; have := hfin hSendOpk i
      have := hbnd bu h1 h2 h3 h4 h5 h6
      simp only [List.length_append, bytes_encode_length]; omega
  | sendNoOPK u i bu m0 m1 =>
      obtain ⟨h1, h2, h3, h4, h5, h6, hm0, hm1⟩ := hq
      show (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ 524288
      have := htag 5 (by decide); have := hfin hId u; have := hfin hSendNoOpk i
      have := hbnd bu h1 h2 h3 h4 h5 h6
      simp only [List.length_append, bytes_encode_length]; omega
  | recvOPK k j o msg =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
      show (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode o ++ BitCodec.encode msg).length ≤ 524288
      have := htag 6 (by decide); have := hfin hId k; have := hfin hRecv j; have := hfin hOpk o
      have := hmsg msg h1 h2 h3 h4 h5 h6
      simp only [List.length_append]; omega
  | recvNoOPK k j l msg =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
      show (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode l ++ BitCodec.encode msg).length ≤ 524288
      have := htag 7 (by decide); have := hfin hId k; have := hfin hRecv j; have := hfin hNoOpk l
      have := hmsg msg h1 h2 h3 h4 h5 h6
      simp only [List.length_append]; omega
  | roQuery s =>
      show (BitCodec.encode (8 : ℕ) ++ BitCodec.encode s).length ≤ 524288
      have := htag 8 (by decide); have : s.length ≤ 256 := hq
      simp only [List.length_append, bytes_encode_length]; omega
  | roRootQuery rk dh =>
      obtain ⟨hrk, hdh⟩ := hq
      show (BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh).length ≤ 524288
      have := htag 9 (by decide)
      simp only [List.length_append, bytes_encode_length]; omega
  | revealDhSecrets =>
      show (BitCodec.encode (10 : ℕ)).length ≤ 524288
      exact (htag 10 (by decide)).trans (by decide)
  | registerKey sk =>
      show (BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk).length ≤ 524288
      have := htag 11 (by decide); have : sk.length ≤ 64 := hq
      simp only [List.length_append, bytes_encode_length]; omega

/-- Concrete Kyber-1024 + X25519 + SPQR real-hook primitives (`modelPrims` over `kyber1024KemKeyGen`). -/
noncomputable def auShcrRealKyberPrims : Primitives :=
  modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams

/-- Real Kyber-1024 key generation produces `ShcrIn₁Honest` `(1568B, 3168B)` keypairs for every seed. -/
theorem auShcrRealKyberPrims_shcrIn1Honest (seed : Bytes) :
    ShcrIn₁Honest (auShcrRealKyberPrims.kemKeyGen seed) :=
  ⟨(kyber1024KemKeyGen_valid seed).1.le, (kyber1024KemKeyGen_valid seed).2.le⟩

set_option linter.style.haveILetI false in
/-- **Regime A (`w = 64, n = 2 ^ 20, q_total = 2 ^ 22, q_on = 16`)** real-hook Kyber-1024 witness
for `PqCanonAuthShcrQBounds`. -/
theorem auShcrQBounds_witness_regimeA_w64_n20 :
    let P := auShcrRealKyberPrims
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetA
    let q_off := b.q_ro + b.q_roRoot
    let x1 : Bytes × Bytes := P.kemKeyGen (List.replicate 64 0)
    let x2 : Bytes × Bytes := (List.replicate 32 0, List.replicate 1568 0)
    let qSend : AuthQuery S :=
      .sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩
        ⟨List.replicate 32 0, 0, List.replicate 32 0, List.replicate 64 0,
         none, 0, x1.1, List.replicate 64 0⟩
        (List.replicate 128 0) (List.replicate 128 0)
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn 64 (by decide))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn 64 (by decide))).pairCodec
    SpqrOutBounded P ∧ (∀ seed, ShcrIn₁Honest (P.kemKeyGen seed)) ∧
    b.q_total = 2 ^ 22 ∧ b.q_on = 16 ∧ UnboundedAuthSide S b 64 (2 ^ 20) ∧
    ShcrIn₁Honest x1 ∧ ((shcrWire (authGame S)).cIn₁.encode x1).length ≤ authNIO (2 ^ 20) ∧
    ShcrIn₂Honest x1.1 x2 ∧ ((shcrWire (authGame S)).cIn₂.encode x2).length ≤ authNIO (2 ^ 20) ∧
    AuthQueryWellFormed qSend ∧ ((authGame S).encQ qSend).length ≤ authWireMin ∧
    (canonAuShcrR2 S b 64 (by decide)).init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (canonAuShcrR2 S b 64 (by decide)).chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (canonAuShcrR2 S b 64 (by decide)).resume.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b q_off ∧
    (canonAuShcrR2 S b 64 (by decide)).finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b q_off ∧
    (canonAuShcrR2 S b 64 (by decide)).handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b q_off 0 ∧
    (canonAuShcrR2 S b 64 (by decide)).handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b q_off 0 ∧
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn 64 (by decide))) 35 64 RAMMacros.none sEnc
      (auShcrAns 64 (by decide)) (pqAuthEMF 64) (pqECNatAuthPrimG 64 (by decide) authAnsCap)
      (canonAuShcrR2 S b 64 (by decide)) := by
  dsimp only
  have hSpqr : SpqrOutBounded auShcrRealKyberPrims := modelPrims_spqrOutBounded _ _
  have hW := pqCanonTouchedAt_witness_regimeA_w64_n20_q22
  have hSideA : UnboundedAuthSide pqCanonWitnessSetup pqCanonWitnessBudgetA 64 (2 ^ 20) := hW.2.1
  let x1 := auShcrRealKyberPrims.kemKeyGen (List.replicate 64 0)
  have hx1 : ShcrIn₁Honest x1 := auShcrRealKyberPrims_shcrIn1Honest (List.replicate 64 0)
  let x2 : Bytes × Bytes := (List.replicate 32 0, List.replicate 1568 0)
  have hx2 : ShcrIn₂Honest x1.1 x2 := ⟨List.length_replicate, List.length_replicate⟩
  let qSend : AuthQuery pqCanonWitnessSetup :=
    .sendOPK ⟨0, by decide⟩ ⟨0, by decide⟩
      ⟨List.replicate 32 0, 0, List.replicate 32 0, List.replicate 64 0,
       none, 0, x1.1, List.replicate 64 0⟩
      (List.replicate 128 0) (List.replicate 128 0)
  have hqWF : AuthQueryWellFormed qSend := by
    dsimp only [AuthQueryWellFormed, qSend]
    exact ⟨by rw [List.length_replicate], by rw [List.length_replicate],
      by rw [List.length_replicate], trivial, hx1.1,
      by rw [List.length_replicate], by rw [List.length_replicate]; decide,
      by rw [List.length_replicate]; decide⟩
  exact ⟨hSpqr, auShcrRealKyberPrims_shcrIn1Honest, by decide, by decide, hSideA, hx1,
    shcrIn₁_encode_le_authNIO (2 ^ 20) x1 hx1, hx2,
    shcrIn₂_encode_le_authNIO (2 ^ 20) x1.1 x2 hx2,
    hqWF, encQ_auth_wellFormed_len_le hSideA.2.2.2.1 hqWF,
    canonAuShcrR2_init_queries_zero _ _ 64 (by decide),
    canonAuShcrR2_chDone_queries_zero _ _ 64 (by decide),
    canonAuShcrR2_resume_queries_le _ _ _ 64 (by decide),
    canonAuShcrR2_finish_queries_le _ _ _ 64 (by decide),
    canonAuShcrR2_handlePre_kind0_queries_le _ _ _ 64 (by decide),
    canonAuShcrR2_handlePost_kind0_queries_le _ _ _ 64 (by decide),
    canonAuShcrG_redGenOK2HT _ _ (by decide) (by decide)⟩

set_option linter.style.haveILetI false in
/-- **Exact Regime B (`w = 192, n = 2 ^ 130, nQ = min n (2 ^ 20) = 2 ^ 20, q_total = 2 ^ 30, q_on = 2 ^ 16`)**
real-hook Kyber-1024 witness with **zero `ramWireMax` symbol**. -/
theorem auShcrQBounds_witness_regimeB_w192_n130 :
    let P := auShcrRealKyberPrims
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetB
    let q_off := b.q_ro + b.q_roRoot
    let w := 192
    let n := 2 ^ 130
    let nQ := min n (2 ^ 20)
    let x1 : Bytes × Bytes := P.kemKeyGen (List.replicate 64 0)
    let x2 : Bytes × Bytes := (List.replicate 32 0, List.replicate 1568 0)
    let qRecv : AuthQuery S :=
      .recvOPK ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
        ⟨⟨List.replicate 32 0, List.replicate 32 0, 0, some 0, 0, List.replicate 1568 0⟩,
         List.replicate 32 0, List.replicate 512 0, List.replicate 512 0⟩
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by decide))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by decide))).pairCodec
    SpqrOutBounded P ∧ (∀ seed, ShcrIn₁Honest (P.kemKeyGen seed)) ∧
    RAMWordWindow w ∧ SetupFits32 S ∧ b.q_total = 2 ^ 30 ∧ b.q_on = 2 ^ 16 ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off (authNIO n)) (authNIO n) ∧
    authWireMin ≤ nQ ∧ nQ ≤ 2 ^ 20 ∧ nQ ≤ n ∧
    ShcrIn₁Honest x1 ∧ ((shcrWire (authGame S)).cIn₁.encode x1).length ≤ authNIO n ∧
    ShcrIn₂Honest x1.1 x2 ∧ ((shcrWire (authGame S)).cIn₂.encode x2).length ≤ authNIO n ∧
    AuthQueryWellFormed qRecv ∧ ((authGame S).encQ qRecv).length ≤ nQ ∧
    (canonAuShcrR2 S b w (by decide)).init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (canonAuShcrR2 S b w (by decide)).chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (canonAuShcrR2 S b w (by decide)).resume.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b q_off ∧
    (canonAuShcrR2 S b w (by decide)).finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b q_off ∧
    (canonAuShcrR2 S b w (by decide)).handlePre.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b q_off 0 ∧
    (canonAuShcrR2 S b w (by decide)).handlePost.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b q_off 0 ∧
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by decide))) 35 w RAMMacros.none sEnc
      (auShcrAns w (by decide)) (pqAuthEMF w) (pqECNatAuthPrimG w (by decide) authAnsCap)
      (canonAuShcrR2 S b w (by decide)) := by
  dsimp only
  have hSpqr : SpqrOutBounded auShcrRealKyberPrims := modelPrims_spqrOutBounded _ _
  have hW := pqCanonTouchedAt_witness_regimeB_w192_n130_q30
  have hnQ_min : authWireMin ≤ min (2 ^ 130) (2 ^ 20) := by unfold authWireMin; decide
  have hnQ_20 : min (2 ^ 130) (2 ^ 20) ≤ 2 ^ 20 := Nat.min_le_right _ _
  have hnQ_n : min (2 ^ 130) (2 ^ 20) ≤ 2 ^ 130 := Nat.min_le_left _ _
  let x1 := auShcrRealKyberPrims.kemKeyGen (List.replicate 64 0)
  have hx1 : ShcrIn₁Honest x1 := auShcrRealKyberPrims_shcrIn1Honest (List.replicate 64 0)
  let x2 : Bytes × Bytes := (List.replicate 32 0, List.replicate 1568 0)
  have hx2 : ShcrIn₂Honest x1.1 x2 := ⟨List.length_replicate, List.length_replicate⟩
  let qRecv : AuthQuery pqCanonWitnessSetup :=
    .recvOPK ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      ⟨⟨List.replicate 32 0, List.replicate 32 0, 0, some 0, 0, List.replicate 1568 0⟩,
       List.replicate 32 0, List.replicate 512 0, List.replicate 512 0⟩
  have hqWF : AuthQueryWellFormed qRecv := by
    dsimp only [AuthQueryWellFormed, qRecv]
    exact ⟨by rw [List.length_replicate], by rw [List.length_replicate],
      by rw [List.length_replicate], by rw [List.length_replicate],
      by rw [List.length_replicate]; decide, by rw [List.length_replicate]; decide⟩
  have hqEnc : ((authGame pqCanonWitnessSetup).encQ qRecv).length ≤ min (2 ^ 130) (2 ^ 20) :=
    (encQ_auth_wellFormed_len_le hW.2.1 hqWF).trans hnQ_min
  exact ⟨hSpqr, auShcrRealKyberPrims_shcrIn1Honest, hW.1, hW.2.1,
    by norm_num [pqCanonWitnessBudgetB], by norm_num [pqCanonWitnessBudgetB],
    hW.2.2.2.1, hnQ_min, hnQ_20, hnQ_n,
    hx1, shcrIn₁_encode_le_authNIO (2 ^ 130) x1 hx1,
    hx2, shcrIn₂_encode_le_authNIO (2 ^ 130) x1.1 x2 hx2,
    hqWF, hqEnc,
    canonAuShcrR2_init_queries_zero _ _ 192 (by decide),
    canonAuShcrR2_chDone_queries_zero _ _ 192 (by decide),
    canonAuShcrR2_resume_queries_le _ _ _ 192 (by decide),
    canonAuShcrR2_finish_queries_le _ _ _ 192 (by decide),
    canonAuShcrR2_handlePre_kind0_queries_le _ _ _ 192 (by decide),
    canonAuShcrR2_handlePost_kind0_queries_le _ _ _ 192 (by decide),
    canonAuShcrG_redGenOK2HT _ _ (by decide) (by decide)⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds
