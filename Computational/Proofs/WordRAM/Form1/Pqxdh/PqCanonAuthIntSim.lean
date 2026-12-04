/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts

/-!
# Canonical `Auth.int` (`PQ-AU-SIM-int` `#20` & `PQ-AU-RES-int` `#10` Hooks) Compiler & Simulation Glue (`PqCanonAuthIntSim`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Parameterizes over a minimal 2-kind dynamic reachability certificate `AuHmDynReach S b hs` on
`canonAuHmR S b w hw0` (discharged in parallel by `PqCanonAuthIntReach`) and proves all compiler,
Word-RAM, run-side, `KernelSim1`, `CanonDom1`, and honest-run exports gating both:
1. **`#20 PQ-AU-SIM-int`** (`auInt_kernel`, `auInt_dom_hmDomShort`, matching
   `AuthCanonKernelSimG.int_kernel` and `.int_dom` in `PqCanonHeadline`);
2. **`#10 PQ-AU-RES-int`** (`auIntPhaseFacts`, `auInt_init_touched_lt`, `auInt_step_touched_lt`,
   `auInt_step_out_canon`, `auInt_step_touched_and_canon`, `auInt_fin_touched_lt`,
   `auInt_step_qfit`, `auInt_step_qfit_on`, `auInt_fin_qfit`, `auInt_qfit`,
   `auInt_dom_shortDom`, and `auInt_honest_resp_len` /
   `auInt_honestResp_of_honestReach`, matching every hypothesis of `AuthMkIntRes`'s
   `authIntQC_of_kernelSim` and `authIntCH_of_phases` verbatim);
3. **Regime A (`w = 64, n = 2 ^ 20, q_total = 2 ^ 24`) and Regime B (`w = 192, n = 2 ^ 130,
   q_total = 2 ^ 30`)** machine-checked non-vacuity and headroom witnesses (§5).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec OracleRAMTransducer RAMCfg
  RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec evalRAMPhase
  packBits ramRunPhase runnerIOK stepFuel wordsFor)
open _root_.MainSecurity.RAMBound (ramKindIO)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr GameCodec Iface Ops
  PTag Sig Ty Var anyML atomicPureOps bits consumeFirstML findML foldML iterM mapML pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery AuthResponse BoundedAdv Bytes PrimBaseSpec
  QueryBudget Setup SetupFits32 authSpec prfHmacSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authQT authRT hmacPrfOracle
  pqAuthChalIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin intWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac compRename compRename_cost exprRename
  exprRename_cost exprRename_eval liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop
  avlCountE avlHeightCap avlInsertAtPathC avlKvE avlMkE avlPathItemTy avlRebalanceStepE
  avlSearchB192C avlShapeE avlTy joinHeightE maxNatE mkShapeNodeE nodeHeightE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ roAvlTy roFixedShadowArmC roListAtomicTy roRootFixedShadowArmC roShadowStepC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (compRename_pureEval?)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (hmRebuildE prfHmac1KeyKindProgH prfHmacKindHandleC shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_bind_subset gsupp_pure_subset
  gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit compileRedB gsupp_bind_elim phaseOKG_coup run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  simulateQ_liftImpl wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (hmH_phases_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t boolSer_t unitSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCFHT)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Native.Layout (LayOK layEnc)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (bool_layOK pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  authRSer_worstCase_ansCap23_le boolLay boolSer bool_layEnc unitLay unitSer unit_layEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_tS_le
  boolSer_tS_le layW_authQ layW_bool layW_unit natFinishPC natHandlePC natRC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt hp2Kind
  hp2Kind_mono hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS
  costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels withKindFuels_tFin
  withKindFuels_tInit withKindFuels_tStep)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths PBT
  ansBridgeReSamp canonAuthPTag canonAuthPTagQuery canonPrfHmacC canonPrfHmacQuery canonPrfHmacR
  castPB_cost mapQueryComp pqPrfHmacWireSecW tightWidths widenAeadDom widenDmkDom widenPBE
  widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (pureEval?_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort CanonDom1
  pqECNatPrfHmac queries_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuHmR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG auPrfHmacCapG_le
  isVarAuthPTag nativeAnsAG pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap authPqMFRedsOf
  canonAuHmNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums TightPrfHmacExactTag
  auPTagHmExactB authNIO_ge_n canonAuthNatFuels costAtS_reSampC cost_widenPBE_le_succ hmH_exact
  mapQueryComp_costAtS_le_mul pqCanonKindList tightPrfHmacExactB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded IntAnsHonest
  RAMHandleLoopHonestResp UnboundedAuthSide authNIO isGameKind isQueryBoundP_mono_pred
  pqChalAnsBudget pqxdhRAMTimeMin supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (evalRAMPhase_honest_wireIso
  phaseOKG_q_where_halts_queries shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (canonAuHm_handle_noDhSecrets)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqPrfHmac_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds
  compReq_pqECNatPrfHmacG_eq isGameKind0B isGameKindNonzeroB runRAMHandleLoop_coup2Kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1PhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHolesQ (Arm1QFit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (AuIntPhaseFacts
  authChalDomShort auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT canonAuHmG_redGenOK1HT
  canonAuHm_hp_le_hm canonSpace_auth_lt_two_pow_w canonSpace_lt_two_pow_w_of_ramWidthOK
  natFin_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at
  natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon1Hp pqCanonDelta pqCanonFB pqCanonHB
  pqCanonHm pqCanonHm_add_ts_le pqCanonHm_auth_natWidthAt pqCanonHm_natWidthAt_of_ramWidthOK
  pqCanonLayoutOK pqCanonTSMax pqCanonTouchedAt_witness_regimeB_w192_n130_q30 pqCanonWitnessBudgetB
  pqCanonWitnessSetup pqCanonWitnessSetup_fits32 pqCanon_overhead_slack_80x_q16
  q_total_le_two_pow_192_of_ramWidthOK supportWhere_ramRunPhase_sub_ans_of_phaseOKG_q wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (armSplitNumsOf1 canonAuthHeadlineFuels canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64 canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (prfHmac1KeyKindProgH_splitCert)

/-! ## §1. Public Answer/Domain Predicates & Dynamic Reachability Contracts (`AuHmDynReach`) -/

/-- Per-tag native answer guard on `auHmJ w hw0` (`2 ^ 23` on the 4 variable SPQR/AEAD tags,
`2 ^ 17` on all 15 fixed primitive tags and `.inr` HMAC tags). -/
@[expose] def auHmAns (w : ℕ) (hw0 : 0 < w) : AnsPred (auHmJ w hw0) :=
  nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w hw0))
    (auPrfHmacCapG authAnsCap)

set_option linter.style.haveILetI false in
/-- Conjoined `ShortAnsAt ... pqChalAnsBudget ∧ auHmAns` answer guard on `auHmJ w hw0`
(caps `.spqrInitSend (32B, 32B)` at `263,320` bits so `firstMsgADE` has `ad.length ≤ 30,000 ≤ 180,000`). -/
@[expose] def auHmShortAns (w : ℕ) (hw0 : 0 < w) : AnsPred (auHmJ w hw0) :=
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  fun g x y =>
    ShortAnsAt (wireSpec (auHmJ w hw0))
      (pqChalAnsBudget ∘ (auHmWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      auHmAns w hw0 g x y

/-- Variable-query argument bounds ensuring `pqPrimAnsBudget (t.enc x) ≤ authAnsCap` (`2 ^ 23`)
under `n ≤ ramWireMax = 2 ^ 20` (defined identically to `AuthMkIntRes.AuShortPTag`). -/
@[expose] def AuShortPTag : (t : AuthPTag) → t.dom.denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, m) => k.length ≤ 32 ∧ m.length ≤ 131072
  | .inr (.aeadEnc _ _ _), ((ck, mk, iv), ad, pt) =>
      ck.length ≤ 16384 ∧ mk.length ≤ 16384 ∧ iv.length ≤ 16384 ∧
      ad.length ≤ 180000 ∧ pt.length ≤ 131072
  | .inr (.aeadDec _ _ _), ((ck, mk, iv), ad, ct) =>
      ck.length ≤ 16384 ∧ mk.length ≤ 16384 ∧ iv.length ≤ 16384 ∧
      ad.length ≤ 180000 ∧ ct.length ≤ 131072
  | _, _ => True

/-- Domain predicate on `pqPrfHmacIface` (definitionally identical to `AuthMkIntRes.AuHmShortDom`). -/
@[expose] def AuHmShortDom : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop
  | .inl t, x => AuShortPTag t x
  | .inr _, _ => True

/-- Boolean discriminator for the 4 variable-length SPQR/AEAD primitive tags on `pqPrfHmacIface`. -/
@[expose] def isVarHmTag : pqPrfHmacIface.Tag → Bool
  | .inl t => isVarAuthPTag t
  | .inr _ => false

/-- Width, setup, and wire-minimum side condition for `canonAuHmR` **without** `n ≤ ramWireMax`
(satisfied at BOTH Regime A `w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`). -/
@[expose] def AuIntSide (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧
  authWireMin ≤ n ∧
  SetupFits32 S ∧
  RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)

theorem AuIntSide.of_unboundedAuthSide {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuIntSide S b w n :=
  ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-- Canonical `Auth.int` transducer at `64 ≤ w` (definitionally equal to
`(canonAuthHeadlineReds S b w n).int` via `canonAuthHeadlineReds_of_ge64`, with `.r = numRegs`). -/
noncomputable abbrev canonAuHmTrans (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) : OracleRAMTransducer :=
  letI := (auHmWS w (by omega)).domCodec
  letI := (auHmWS w (by omega)).pairCodec
  withKindFuels (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
    (canonAuHmR S b w (by omega)) (canonAuHmNatRC S b hw64 n (canonAuthHeadlineFuels S b n)))
    (canonAuthHeadlineFuels S b n).intKs

/-- **`(Q_bare, Q_short, q_cap, AuIntSide)`-parametric 2-kind dynamic reachability contract for
`canonAuHmR`** (non-vacuous at BOTH Regime A `w = 64, n = 2 ^ 20, q_cap = n` and Regime B
`w = 192, n = 2 ^ 130, q_cap = 2 ^ 20` since `AuIntSide` omits `n ≤ ramWireMax`):
- `qShortStepOn` holds under bare `auHmAns w hw0` for `Q_bare` (`AuthHmDomShort (2 ^ 17) ...`, `#20`);
- `qShortStepOn_shortDom` holds under conjoined `auHmShortAns w hw0` (`ShortAnsAt ∧ auHmAns`) for
  `Q_short` (`AuHmShortDom`, `#10`). -/
structure AuHmDynReachG (S : Setup) (b : QueryBudget) {w n : ℕ}
    (Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop)
    (q_cap : ℕ) (hSide : AuIntSide S b w n) where
  /-- 2-kind `(c0, c1)` reachable-state predicate on `(canonAuHmR S b w hw0).σ.denote`. -/
  Reach2 : ℕ → ℕ → (canonAuHmR S b w (by have := hSide.1.1; omega)).σ.denote → Prop
  /-- `init` establishes `Reach2 0 0` on `gsupp`. -/
  reachInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
      (wireEval (canonAuHmR S b w hw0).init (.cons () .nil)),
      Reach2 0 0 v.2
  /-- Online (`kind = 0`) `handle` step advances `Reach2 c0 c1 → Reach2 (c0 + 1) c1`. -/
  reachStep0 :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
        (wireEval (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 (c0 + 1) c1 v.2
  /-- Offline (`kind ≠ 0`) `handle` step advances `Reach2 c0 c1 → Reach2 c0 (c1 + 1)`. -/
  reachStep1 :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 < authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t ≠ 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
        (wireEval (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 c0 (c1 + 1) v.2
  /-- `compFitsW` on `init`. -/
  fitsInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    compFitsW w sEnc (auHmAns w hw0) (canonAuHmR S b w hw0).init (.cons () .nil)
  /-- `compFitsW` on `handle`. -/
  fitsStep :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auHmAns w hw0) (canonAuHmR S b w hw0).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))
  /-- `compFitsW` on `finish`. -/
  fitsFin :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
      Reach2 c0 c1 s →
      compFitsW w sEnc (auHmAns w hw0) (canonAuHmR S b w hw0).finish (.cons s (.cons bv .nil))
  /-- `exactX` extra-cost bound `≤ 1,000,000,000` on `init`. -/
  xInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuHmR S b w hw0).init (.cons () .nil) ≤ 1000000000
  /-- Per-kind `exactX` extra-cost bound on `handle` (`≤ 44,200,000 * bits F.K_cap + 30 * (n + 1)
  + 400M` via `xStep_off_of_bits_K_cap` on `kind ≠ 0`). -/
  xStep :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        if (authGame S).kind t = 0 then
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (8800 * (canonAuthSplitNums S b).int.cOn +
              4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
        else
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (10000 * (canonAuthSplitNums S b).int.cOff + 30 * (n + 1) + 400000000)
  /-- `exactX` extra-cost bound `≤ intXF = 1e9 + 5e8 * (m0 * (m0 + 1))` on `finish`. -/
  xFin :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} (bv : Bool),
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 ≤ b.q_total →
      Reach2 c0 c1 s →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (canonAuHmR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
        (canonAuthHeadlineFuels S b n).intXF
  /-- Per-kind worst-case encoded response bit-length on `handle`. -/
  respStep :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
        (wireEval (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
          if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
  /-- Online (`kind = 0`) `compQFit` for `Q_bare` under bare `auHmAns w hw0` (`#20`). -/
  qShortStepOn :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auHmAns w hw0) Q_bare
        (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))
  /-- Online (`kind = 0`) `compQFit` for `Q_short` under conjoined `auHmShortAns w hw0` (`#10`). -/
  qShortStepOn_shortDom :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      Reach2 c0 c1 s →
      compQFit (auHmShortAns w hw0) Q_short
        (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))

/-- Headline `UnboundedAuthSide` specialization of `AuHmDynReachG` at
`Q_bare := AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)`, `Q_short := AuHmShortDom`, `q_cap := n`. -/
abbrev AuHmDynReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : Type :=
  AuHmDynReachG S b (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuHmShortDom n
    (AuIntSide.of_unboundedAuthSide hs)

set_option linter.style.haveILetI false in
/-- `AuIntSide`-parametric honest-run state & response-length certificate on `canonAuHmR`. -/
structure AuHmHonestReachG (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (D : AuHmDynReachG S b Q_bare Q_short q_cap hSide) where
  /-- Additional honest-run state predicate (may be `fun _ => True` when `D.Reach2` already bounds
  stored public-key entries below `n / 2`). -/
  HonestSt : (canonAuHmR S b w (by have := hSide.1.1; omega)).σ.denote → Prop
  /-- `init` under `IntAnsHonest` establishes `HonestSt`. -/
  honInit :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let e := (auHmWS w hw0).wireIso
    ∀ v ∈ supportWhere (fun q y => ∃ a, IntAnsHonest (e.toQ q) a ∧ e.ansBack q a = y)
      (wireEval (canonAuHmR S b w hw0).init (.cons () .nil)),
      HonestSt v.2
  /-- `handle` under `IntAnsHonest` preserves `HonestSt` and emits `≤ n`-bit encoded responses. -/
  honStep :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let e := (auHmWS w hw0).wireIso
    ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w hw0).σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ q_cap →
      D.Reach2 c0 c1 s → HonestSt s →
      ∀ v ∈ supportWhere (fun q y => ∃ a, IntAnsHonest (e.toQ q) a ∧ e.ansBack q a = y)
        (wireEval (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonestSt v.2

/-- Headline `UnboundedAuthSide` specialization of `AuHmHonestReachG`. -/
abbrev AuHmHonestReach (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs) : Type :=
  AuHmHonestReachG S b (AuIntSide.of_unboundedAuthSide hs) D

/-! ## §2. Static `compQFit`, `GsuppFiniteAll`, Layout, `InOK`, Deserializer/Serializer, & Fuel Lemmas -/

section StaticHelpers

private theorem gsupp_mem_pure {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

private theorem gsupp_mem_bind {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (g : α → OracleComp (unifSpec + wireSpec I) β) (x : α) {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (g x)) :
    y ∈ gsupp I A (oa >>= g) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hx hy ⊢
  exact ⟨some x, hx, hy⟩

/-- Monotonicity of `gsupp` in the answer predicate `A`. -/
theorem gsupp_mono_ans {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    gsupp I A₁ oa ⊆ gsupp I A₂ oa :=
  AutoPqCanonMiscRen.gsupp_mono_ans hImp oa

private theorem phaseOKG_mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₁)
    (hImp : ∀ pq b, Rel₁ pq b → Rel₂ pq b) :
    PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, fun v c' hpc hfd hvg =>
      let ⟨hp1, hp2, hp3, hp4⟩ := h9 v c' hpc hfd hvg
      ⟨hp1, hp2, hp3, hImp _ _ hp4⟩⟩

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

/-- `AuHmShortDom` refines `AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` (`131072 = 2 ^ 17`). -/
theorem auHmShortDom_to_authHmDomShort (g : pqPrfHmacIface.Tag)
    (x : (pqPrfHmacIface.dom g).denote) (h : AuHmShortDom g x) :
    AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x := by
  rcases g with (t0 | t0) | _
  · cases t0 <;> trivial
  · cases t0 with
    | spqrInitSend _ _ => exact h
    | spqrInitRecv _ _ => exact ⟨h.1, h.2⟩
    | aeadEnc _ _ _ => exact h.2.2.2.2
    | aeadDec _ _ _ => exact h.2.2.2.2
    | _ => trivial
  · trivial

private def compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Comp O₁ I₁ Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => !isVar g
  | _, _, .bind m k | _, _, .ite _ m k | _, _, .caseOpt _ m k | _, _, .caseSum _ m k =>
      compNoVarTag isVar m && compNoVarTag isVar k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compNoVarTag isVar b

private theorem compQFit_of_compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (isVar : I₁.Tag → Bool) (hQ : ∀ g x, isVar g = false → Q g x)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    ∀ (ρ : Env Γ), compNoVarTag isVar c = true → compQFit A Q c ρ := by
  induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e =>
      intro ρ h
      simp only [compNoVarTag, Bool.not_eq_true'] at h
      exact hQ g (e.eval ρ) h
  | bind m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      exact ⟨ihm ρ h.1, fun x _ => ihk (.cons x ρ) h.2⟩
  | ite b m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]
      split_ifs
      · exact ihm ρ h.1
      · exact ihk ρ h.2
  | caseOpt e m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]
      cases e.eval ρ
      · exact ihm ρ h.1
      · exact ihk _ h.2
  | caseSum e m k ihm ihk =>
      intro ρ h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      dsimp only [compQFit]
      cases e.eval ρ
      · exact ihm _ h.1
      · exact ihk _ h.2
  | iter _ _ _ ih =>
      intro ρ h _ _ a _; exact ih (.cons a ρ) h
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ h x _; exact ih (.cons x ρ) h
  | foldM _ _ _ _ ih =>
      intro ρ h _ _ x _ acc _; exact ih (.cons x (.cons acc ρ)) h

private theorem compNoVarTag_reSampC {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (f : SampFn I₁) (isVar : I₁.Tag → Bool)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compNoVarTag (I₁ := reSampI I₁ f) isVar (reSampC f c) = compNoVarTag isVar c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [reSampC, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [reSampC, compNoVarTag, ih]

private theorem compNoVarTag_compRename {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool)
    {Γ Δ : List (Ty S₁)} (ren : ∀ {u}, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Δ u)
    {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compNoVarTag isVar (compRename ren c) = compNoVarTag isVar c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, compNoVarTag, ih]

private theorem compNoVarTag_false {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compNoVarTag (fun _ => false) c = true := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compNoVarTag, ih1, ih2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih

private theorem compQFit_true {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    compQFit A (fun _ _ => True) c ρ :=
  compQFit_of_compNoVarTag A (fun _ _ => True) (fun _ => false) (fun _ _ _ => trivial) c ρ
    (compNoVarTag_false c)

private theorem compNoVarTag_mapQueryComp {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface pqAtomicSig T₁} (isVar : I₁.Tag → Bool)
    (fQ : ∀ {Γ} (g : I₁.Tag), Expr pqAtomicOps Γ (I₁.dom g) → Comp pqAtomicOps I₁ Γ (I₁.cod g))
    (hfQ : ∀ {Γ} (g : I₁.Tag) (e : Expr pqAtomicOps Γ (I₁.dom g)),
      isVar g = false → compNoVarTag isVar (fQ g e) = true)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ t) :
    compNoVarTag isVar c = true → compNoVarTag isVar (mapQueryComp fQ c) = true := by
  induction c with
  | ret _ | sample _ _ => intro _; rfl
  | query g e =>
      intro h
      simp only [compNoVarTag, Bool.not_eq_true'] at h
      exact hfQ g e h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h
      simp only [compNoVarTag, Bool.and_eq_true] at h
      simp only [mapQueryComp, compNoVarTag, ih1 h.1, ih2 h.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      intro h
      exact ih h

private theorem auShortPTag_of_not_var (t : AuthPTag) (x : t.dom.denote)
    (h : isVarAuthPTag t = false) : AuShortPTag t x := by
  rcases t with t0 | t0
  · cases t0 <;> trivial
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases h
    | _ => trivial

/-- `AuHmShortDom` holds unconditionally on all non-variable tags (`isVarHmTag g = false`). -/
theorem auHmShortDom_of_not_var (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (h : isVarHmTag g = false) : AuHmShortDom g x := by
  rcases g with t | _
  · exact auShortPTag_of_not_var t x h
  · trivial

/-- `AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` holds unconditionally on all non-variable tags. -/
theorem authHmDomShort_of_not_var (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (h : isVarHmTag g = false) : AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x :=
  auHmShortDom_to_authHmDomShort g x (auHmShortDom_of_not_var g x h)

private theorem canonAuthPTagQuery_noVar (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) (ht : isVarAuthPTag t = false) :
    compNoVarTag isVarHmTag
      (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqPrfHmacIface) (.inl t') e') t e) =
      true := by
  rcases t with t0 | t0
  · cases t0 <;> rfl
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases ht
    | _ => rfl

private theorem compNoVarTag_canonHmReSamp {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (hc : compNoVarTag isVarHmTag c = true) :
    compNoVarTag (I₁ := auHmJ w hw0) isVarHmTag
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) = true := by
  rw [compNoVarTag_reSampC]
  refine compNoVarTag_mapQueryComp isVarHmTag _ (fun g e hg => ?_) c hc
  rcases g with t0 | _
  · exact canonAuthPTagQuery_noVar tightWidths t0 e hg
  · rfl

/-- **Unconditional `compQFit` on `(canonAuHmR S b w hw0).init`** for any `Q_dom` holding on
non-variable tags (zero state invariant needed!). -/
theorem canonAuHmR_init_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (auHmJ w hw0))
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarHmTag g = false → Q_dom g x) (ρ : Env [.unit]) :
    compQFit A Q_dom (canonAuHmR S b w hw0).init ρ :=
  compQFit_of_compNoVarTag A Q_dom isVarHmTag hQ _ ρ (compNoVarTag_canonHmReSamp hw0 _ rfl)

/-- **Unconditional `compQFit` on `(canonAuHmR S b w hw0).finish`** for any `Q_dom` holding on
non-variable tags (zero state invariant needed!). -/
theorem canonAuHmR_finish_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (auHmJ w hw0))
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarHmTag g = false → Q_dom g x)
    (ρ : Env [(canonAuHmR S b w hw0).σ, .bool]) :
    compQFit A Q_dom (canonAuHmR S b w hw0).finish ρ :=
  compQFit_of_compNoVarTag A Q_dom isVarHmTag hQ _ ρ (compNoVarTag_canonHmReSamp hw0 _ rfl)

theorem canonAuHmR_finish_compQFit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (auHmJ w hw0)) (ρ : Env [(canonAuHmR S b w hw0).σ, .bool]) :
    compQFit A AuHmShortDom (canonAuHmR S b w hw0).finish ρ :=
  canonAuHmR_finish_compQFit_of S b w hw0 A AuHmShortDom auHmShortDom_of_not_var ρ

private theorem compQFit_caseSum_inl {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A : AnsPred I₁} {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    {Γ : List (Ty S₁)} {a b t : Ty S₁} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} {ρ : Env Γ} {x : a.denote}
    (he : e.eval ρ = .inl x) (hl : compQFit A Q l (.cons x ρ)) :
    compQFit A Q (.caseSum e l r) ρ := by
  dsimp only [compQFit]; rw [he]; exact hl

private theorem compQFit_caseSum_inr {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {A : AnsPred I₁} {Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop}
    {Γ : List (Ty S₁)} {a b t : Ty S₁} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} {ρ : Env Γ} {y : b.denote}
    (he : e.eval ρ = .inr y) (hr : compQFit A Q r (.cons y ρ)) :
    compQFit A Q (.caseSum e l r) ρ := by
  dsimp only [compQFit]; rw [he]; exact hr

/-- **Exact `1×` (not `310×`!) `35 * costAtS ≤ 35 * cOff` bound on offline (`authQueryKind t = 1`)
queries**: `.roQuery` and `.roRootQuery` issue zero oracle queries, so `canonPrfHmacC tightWidths`
leaves their `costAtS` unchanged (`= costAtS (prfHmac1KeyKindProgH S b).handle ≤ cOff`)! -/
theorem canonAuHmR_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuHmR S b w hw0).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonAuHmR S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (canonAuthSplitNums S b).int.cOff := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfHmac1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert := (prfHmac1KeyKindProgH_splitCert S b).off_le st t h1
  have hSp : (canonAuthSplitNums S b).int.cOff = (prfHmac1KeyKindProgH_splitCert S b).cOff := rfl
  rw [← hSp] at hCert
  have hRe : costAtS (canonAuHmR S b w hw0).handle ρ =
      costAtS (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)) ρ :=
    costAtS_reSampC (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
      (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)) ρ
  refine Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans ?_)) hCert)
  change costAtS (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)) ρ =
    costAtS (prfHmacKindHandleC S F) ρ
  cases t with
  | roQuery sec =>
      have hDc : DispatchesToS (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS (prfHmacKindHandleC S F) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1
  | roRootQuery rk dh =>
      have hDc : DispatchesToS (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS (prfHmacKindHandleC S F) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1
  | _ => cases h1

private theorem compNoVarTag_hmArm9 (isVar : pqPrfHmacIface.Tag → Bool) (S : Setup) (F : AuthKindFuels) :
    compNoVarTag isVar
      (shadowArmC (sh := shA) (Γ := [(authCodec S).Q])
        (.bind (roFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))))) = true :=
  rfl

private theorem compNoVarTag_hmArm10 (isVar : pqPrfHmacIface.Tag → Bool) (S : Setup) (F : AuthKindFuels) :
    compNoVarTag isVar
      (shadowArmC (sh := shA) (Γ := [(authCodec S).Q])
        (.bind (roRootFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0)))))) = true :=
  rfl

/-- **Unconditional `compQFit` on offline (`kind ≠ 0`) `handle` queries** (`.roQuery` and
`.roRootQuery` issue zero oracle queries, needing zero state invariant!). -/
theorem canonAuHmR_handle_kind1_compQFit_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (auHmJ w hw0))
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ : ∀ g x, isVarHmTag g = false → Q_dom g x)
    (s : (canonAuHmR S b w hw0).σ.denote) (t : AuthQuery S)
    (hk : (authGame S).kind t ≠ 0) :
    compQFit A Q_dom (canonAuHmR S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let F := AuthKindFuels.ofBudget S b
  change compQFit A Q_dom
    (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)))
    (.cons s (.cons ((authCodec S).qenc t) .nil))
  cases t with
  | roQuery sec =>
      refine compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inl rfl ?_
      refine compQFit_of_compNoVarTag A Q_dom (isVarHmTag : (auHmJ w hw0).Tag → Bool) hQ _ _ ?_
      exact compNoVarTag_canonHmReSamp hw0 _
        ((compNoVarTag_compRename isVarHmTag _ _).trans (compNoVarTag_hmArm9 isVarHmTag S F))
  | roRootQuery rk dh =>
      refine compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inr rfl <|
        compQFit_caseSum_inr rfl <| compQFit_caseSum_inl rfl ?_
      refine compQFit_of_compNoVarTag A Q_dom (isVarHmTag : (auHmJ w hw0).Tag → Bool) hQ _ _ ?_
      exact compNoVarTag_canonHmReSamp hw0 _
        ((compNoVarTag_compRename isVarHmTag _ _).trans (compNoVarTag_hmArm10 isVarHmTag S F))
  | _ => exact absurd rfl hk

theorem canonAuHmR_handle_kind1_compQFit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (auHmJ w hw0))
    (s : (canonAuHmR S b w hw0).σ.denote) (t : AuthQuery S)
    (hk : (authGame S).kind t ≠ 0) :
    compQFit A AuHmShortDom (canonAuHmR S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) :=
  canonAuHmR_handle_kind1_compQFit_of S b w hw0 A AuHmShortDom auHmShortDom_of_not_var s t hk

/-- **`GsuppFiniteAll` for `auHmAns w hw0`**: immediate from `pqPrfHmac_gsuppFiniteAll` and
`auPrfHmacCapG authAnsCap g ≤ authAnsCap`. -/
theorem auHmAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (auHmJ w hw0) (auHmAns w hw0) := by
  intro α oa
  refine (pqPrfHmac_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
    (gsupp_mono_ans (fun g _ y hy => ?_) oa)
  exact le_trans hy (auPrfHmacCapG_le (by unfold authAnsCap; decide) g)

/-- `CompXB` for `exactX` on any `auHmJ w hw0` computation under `auHmAns w hw0`. -/
theorem auHm_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (auHmJ w hw0) Γ t) :
    CompXB (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) cm
      (exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) cm) :=
  compXB_exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
    (auHmAns_gsuppFiniteAll w hw0) cm

/-- Static frame-slot requirement bounds `compReq ≤ 2000000` across all 3 phases of `canonAuHmR`. -/
theorem auInt_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let R := canonAuHmR S b w hw0
    let EC := pqECNatPrfHmacG w hw0 authAnsCap
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  have hw0 : 0 < w := by omega
  obtain ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩⟩ :=
    hmH_phases_le (cap := authAnsCap) S b tightWidths hw64 hw0
  exact ⟨(compReq_pqECNatPrfHmacG_eq w hw0 (auPrfHmacCapG authAnsCap) authAnsCap
      (canonAuHmR S b w hw0).init).trans_le r1,
    (compReq_pqECNatPrfHmacG_eq w hw0 (auPrfHmacCapG authAnsCap) authAnsCap
      (canonAuHmR S b w hw0).handle).trans_le r2,
    (compReq_pqECNatPrfHmacG_eq w hw0 (auPrfHmacCapG authAnsCap) authAnsCap
      (canonAuHmR S b w hw0).finish).trans_le r3⟩

/-- `LayoutOK` across `init`, `handle`, and `finish` of `canonAuHmR` (`room ≤ 2000000`). -/
theorem auInt_layoutOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (nIO : ℕ) :
    let hw0 : 0 < w := by omega
    let R := canonAuHmR S b w hw0
    let EC := pqECNatPrfHmacG w hw0 authAnsCap
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.init) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.handle) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.finish) := by
  obtain ⟨r1, r2, r3⟩ := auInt_compReq_le S b hw64
  exact ⟨pqCanonLayoutOK r1, pqCanonLayoutOK r2, pqCanonLayoutOK r3⟩

private theorem wordsFor_mono_len {w a b : ℕ} (hw : 0 < w) (hab : a ≤ b) :
    wordsFor w a ≤ wordsFor w b := by
  have hw0 : w ≠ 0 := by omega
  simp only [wordsFor, hw0, ↓reduceIte]
  exact Nat.div_le_div_right (by omega)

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

/-- Deserializer `ndesSlopeTD` bounds for `unitLay`, `boolLay`, and `authQLay` (`w ≤ 192`). -/
theorem unitLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) :
    ndesSlopeTD unitLay w ([] : List Bool).length ≤ 70 * (nIO + 1) + 30000 := by
  simp only [unitLay, ndesSlopeTD, laySlope, layConst, List.length_nil]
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

open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (compRename_costAtS
  costAtS_bind_ge_left roFixedShadowArmC_costAtS_ge shadowArmC_costAtS_ge zeroVal)

private def hmSt0Val : (prfHmac1KeyKindProgH ⟨0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩).σ.denote :=
  zeroVal _ rfl

private theorem hmSt0Val_hasWon_false {Γ : List (Ty pqAtomicSig)} {t0 : Ty pqAtomicSig}
    (x : t0.denote) (ρ : Env Γ) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedHasWonE
      (.fst (.fst .v0))).eval
        (.cons ((hmSt0Val.1.1.2.1, hmSt0Val.1.2), x) ρ) = false := rfl

/-- **Public `4420 * bits F.K_cap ≤ cOff` lower bound** from `(prfHmac1KeyKindProgH_splitCert S b).off_le`,
enabling downstream `PqCanonAuthIntReach` to prove `D.xStep` transparently in `bits F.K_cap` without
unfolding `(canonAuthSplitNums S b).int.cOff`. -/
theorem bits_K_cap_le_cOff (S : Setup) (b : QueryBudget) :
    4420 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (canonAuthSplitNums S b).int.cOff := by
  let F := AuthKindFuels.ofBudget S b
  have hWon0 : ∀ {Γ : List (Ty pqAtomicSig)} {t0 : Ty pqAtomicSig}
      (x : t0.denote) (ρ : Env Γ),
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedHasWonE
        (.fst (.fst .v0))).eval
          (.cons ((hmSt0Val.1.1.2.1, hmSt0Val.1.2), x) ρ) = false := hmSt0Val_hasWon_false
  generalize hmSt0Val = st₀ at hWon0
  let ρ₀ : Env [(prfHmac1KeyKindProgH S b).σ, (authCodec S).Q] :=
    Env.cons st₀ (Env.cons ((authCodec S).qenc (.roQuery [])) Env.nil)
  have hCert := (prfHmac1KeyKindProgH_splitCert S b).off_le st₀ (.roQuery []) rfl
  have hSp : (canonAuthSplitNums S b).int.cOff = (prfHmac1KeyKindProgH_splitCert S b).cOff := rfl
  rw [← hSp] at hCert
  refine le_trans ?_ hCert
  have hD1 : DispatchesToS (prfHmac1KeyKindProgH S b).handle ρ₀ _ _ _ :=
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
  rw [costAtS_eq_of_dispatchesToS hD1]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (le_of_eq (compRename_costAtS
    (Γ := [_root_.ReductionDsl.PB 192, (prfHmac1KeyKindProgH S b).σ, (authCodec S).Q]) _
    (shadowArmC (sh := shA)
      (.bind (roFixedShadowArmC aiPrfHmac F.K_cap (.pair (.fst (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (hmRebuildE (.fst .v2) (.snd .v0))))))
    (Env.cons ([] : (_root_.ReductionDsl.PB 192).denote) ρ₀) _ ?_).symm)
  · refine le_trans ?_ (shadowArmC_costAtS_ge _ _ st₀ (.cons ((authCodec S).qenc (.roQuery [])) .nil))
    refine le_trans ?_ (costAtS_bind_ge_left _ _ _)
    exact roFixedShadowArmC_costAtS_ge aiPrfHmac F.K_cap _ _ _ (hWon0 _ _)
  · intro a v
    cases v with
    | zero => rfl
    | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v

/-- **Transparent `bits F.K_cap` bridge into `D.xStep`'s offline (`kind ≠ 0`) bound**! -/
theorem xStep_off_of_bits_K_cap (S : Setup) (b : QueryBudget) (n : ℕ) {X : ℕ}
    (hX : X ≤ 44200000 * bits (AuthKindFuels.ofBudget S b).K_cap + 30 * (n + 1) + 400000000) :
    X ≤ min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10000 * (canonAuthSplitNums S b).int.cOff + 30 * (n + 1) + 400000000) := by
  refine le_min (le_trans hX ?_) (le_trans hX ?_)
  · have hKcap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
      dsimp only [AuthKindFuels.ofBudget]
      have h1 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
      have h2 : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
      omega
    have hbits : bits (AuthKindFuels.ofBudget S b).K_cap ≤
        (AuthKindFuels.ofBudget S b).K_cap + 1 := by
      unfold bits
      exact Nat.succ_le_succ (Nat.log_le_self 2 _)
    generalize bits (AuthKindFuels.ofBudget S b).K_cap = bk at hbits ⊢
    generalize (AuthKindFuels.ofBudget S b).K_cap = kc at hKcap hbits
    omega
  · have hc := bits_K_cap_le_cOff S b
    generalize bits (AuthKindFuels.ofBudget S b).K_cap = bk at hc ⊢
    generalize (canonAuthSplitNums S b).int.cOff = cOff at hc ⊢
    omega

private theorem compilePhase_natHandlePC_indep_t {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hw : 0 < w) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB room xMax lB tD₁ tS₁ tD₂ tS₂ : ℕ) {Qt Rt : Ty S₀}
    (LQ : Computational.Proofs.WordRAM.Native.Layout.Lay Qt)
    (hLQ : Computational.Proofs.WordRAM.Native.Des.LayW w LQ)
    (SR : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc regLen Rt []) (dst : ℕ)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    compilePhase w E EC (natHandlePC hw FB room xMax lB tD₁ tS₁ LQ hLQ SR dst) cm =
      compilePhase w E EC (natHandlePC hw FB room xMax lB tD₂ tS₂ LQ hLQ SR dst) cm :=
  rfl

private theorem cost_canonAuthPTagQuery_hm55 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht0 : auPTagHmExactB t = true) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 55 * (e.cost + t.qCost) := by
  refine (AutoPqCanonMiscRen.cost_canonAuthPTagQuery_overhead tightWidths inj hinj t e).trans ?_
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  rcases t with t | t <;> cases t <;>
    simp only [auPTagHmExactB, decide_eq_true_eq, CanonComp.canonAuthPTag,
      AutoPqCanonMiscRen.canonAuthPTagOverhead, AutoPqCanonMiscRen.widenPBEOverhead,
      AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at ht0 ⊢ <;>
    (try split_ifs) <;>
    omega

private theorem cost_canonPrfHmacQuery_au {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfHmacIface.Tag) (hg : TightPrfHmacExactTag g)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) :
    (canonPrfHmacQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  rcases g with t0 | m
  · exact cost_canonAuthPTagQuery_hm55
      (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
      (fun _ _ => rfl) t0 hg e
  · dsimp only [TightPrfHmacExactTag, tightPrfHmacExactB] at hg
    rw [decide_eq_true_eq] at hg
    have hm : m = tightWidths.hmac := Subtype.ext hg
    subst hm
    dsimp only [canonPrfHmacQuery, Comp.cost, pqAuthChalIface, hmacPrfOracle] at e ⊢
    unfold widenPBE
    simp only [↓reduceDIte, castPB_cost]
    omega

/-- **Tight `55×` (`35 * 55 = 1925`, not `35 * 310 = 10850`!) `35 * costAtS ≤ 1925 * cOn` bound on
online (`authQueryKind t = 0`) queries**: leaves `10850 - 1925 = 8925 * cOn ≥ 8800 * cOn` spare in
BOTH `intKs[0]` and `auIntDelta0` (`8800 * 1111 = 9,776,800 * F.K_ro` for `hkdfRoC` / `rootRoC`
cache lookup `exactX` on corrupted-peer online steps)! -/
theorem canonAuHmR_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuHmR S b w hw0).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonAuHmR S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (canonAuthSplitNums S b).int.cOn := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfHmac1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert := (prfHmac1KeyKindProgH_splitCert S b).on_le st t h0
  have hSp : (canonAuthSplitNums S b).int.cOn = (prfHmac1KeyKindProgH_splitCert S b).cOn := rfl
  rw [← hSp] at hCert
  have hRe : costAtS (canonAuHmR S b w hw0).handle ρ =
      costAtS (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)) ρ :=
    costAtS_reSampC (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
      (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)) ρ
  have h55 : costAtS (canonPrfHmacC tightWidths (prfHmacKindHandleC S F)) ρ ≤
      55 * costAtS (prfHmacKindHandleC S F) ρ := by
    have h := mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonPrfHmacQuery tightWidths g e)
      (fun g e ρ' => by
        rcases g with t0 | _
        · exact pureEval?_canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
            (fun _ _ _ => rfl) t0 e ρ'
        · dsimp only [canonPrfHmacQuery]; rfl)
      (fun g hg e => cost_canonPrfHmacQuery_au g hg e)
      (prfHmacKindHandleC S F) (hmH_exact S b).handle ρ
    dsimp only [canonPrfHmacC]
    exact h
  have h1 := le_trans (le_of_eq hRe) (le_trans h55 (Nat.mul_le_mul_left 55 hCert))
  have h35_55 : ∀ x, 35 * (55 * x) = 1925 * x := fun x => by omega
  exact le_trans (Nat.mul_le_mul_left 35 h1) (le_of_eq (h35_55 _))

private theorem auInt_tB_on_sum_le (cOn m0 n : ℕ) :
    1925 * cOn + (8800 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) ≤
      10725 * cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)) := by
  omega

private theorem auInt_tB_off_sum_le (cOff n : ℕ) :
    35 * cOff + (10000 * cOff + 30 * (n + 1) + 400000000) ≤
      10035 * cOff + 30 * (n + 1) + 400000000 := by
  omega

private theorem auInt_tB_on_le_delta0 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10725 * (canonAuthSplitNums S b).int.cOn +
      (4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).int 0 := by
  dsimp only [pqCanonDelta]
  generalize (canonAuthSplitNums S b).int.cOn = cOn at hb ⊢
  generalize authKindCounts b 0 = m0 at hb ⊢
  omega

private theorem auInt_tB_off_le_delta1 (S : Setup) (b : QueryBudget) (n tB : ℕ)
    (hb : tB ≤ 10035 * (canonAuthSplitNums S b).int.cOff + 30 * (n + 1) + 400000000) :
    (70 * (n + 1) + 30000) + tB ≤
      pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).int 1 := by
  dsimp only [pqCanonDelta]
  generalize (canonAuthSplitNums S b).int.cOff = cOff at hb ⊢
  omega

private theorem phaseFuel_canonAuHmNatRC_step (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) :
    phaseFuel 35 (canonAuHmNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).step cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem canonAuthHeadlineFuels_intKs (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).intKs =
      pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000
        (canonAuthSplitNums S b).int :=
  rfl

private theorem stepFuel_pqCanonKindList_zero {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk0 : game.kind t = 0) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOn + 4000000000 * (mOn + 1) + k0 * (n + 1) + cA) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]
  rw [hk0]
  rfl

private theorem stepFuel_pqCanonKindList_one {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindList mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 400000000 + k1 * (n + 1) + 400000) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindList]
  rw [hk1]
  rfl

private theorem auInt_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10725 * cOn + (4000000000 * (m0 + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
  exact le_min (by omega) (by omega)

private theorem auInt_stepFuel_off_arith (hCost qTot cOff n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10035 * cOff + 30 * (n + 1) + 400000000) +
      (7 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000 + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1))
      ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10035 * cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10035 * cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

/-- Online (`kind = 0`) step-fuel bound against `stepFuel w tStep F.intKs (authGame S) t`. -/
theorem auInt_stepFuel_ge_on (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) (hk0 : (authGame S).kind t = 0) :
    let R := canonAuHmR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuHmNatRC S b hw64 n F
    let s := (canonAuthSplitNums S b).int
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10725 * s.cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
    let tS := 26 * (n + 1) + 3400000000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.intKs (authGame S) t := by
  have h1 := phaseFuel_canonAuHmNatRC_step S b hw64 n (canonAuHmR S b w hw0).handle
  have h2 := canonAuthHeadlineFuels_intKs S b n
  have h3 := stepFuel_pqCanonKindList_zero w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuHmR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).int (authGame S) t hk0
  have heq : stepFuel w
      (phaseFuel 35 (canonAuHmNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).step
        (canonAuHmR S b w hw0).handle)
      (canonAuthHeadlineFuels S b n).intKs (authGame S) t =
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * (canonAuHmR S b w hw0).handle.cost +
            (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * (canonAuthSplitNums S b).int.cOn +
        4000000000 * (authKindCounts b 0 + 1) + 280 * (n + 1) + 6800050000) +
        runnerIOK * (((authGame S).encQ t).length / w + 1)) :=
    (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  exact le_trans
    (auInt_stepFuel_on_arith ((canonAuHmR S b w hw0).handle.cost)
      b.q_total (canonAuthSplitNums S b).int.cOn (authKindCounts b 0) n
      (runnerIOK * (((authGame S).encQ t).length / w + 1)))
    (le_of_eq heq.symm)

/-- Offline (`kind ≠ 0`) step-fuel bound against `stepFuel w tStep F.intKs (authGame S) t`. -/
theorem auInt_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let R := canonAuHmR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuHmNatRC S b hw64 n F
    let s := (canonAuthSplitNums S b).int
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10035 * s.cOff + 30 * (n + 1) + 400000000)
    let tS := 150000
    (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.intKs (authGame S) t := by
  have hk1_eq : (authGame S).kind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp hk1).1
  have h1 := phaseFuel_canonAuHmNatRC_step S b hw64 n (canonAuHmR S b w hw0).handle
  have h2 := canonAuthHeadlineFuels_intKs S b n
  have h3 := stepFuel_pqCanonKindList_one w
    (((70 * (n + 1) + 30000) + 5) +
      (35 * (canonAuHmR S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
    10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).int (authGame S) t
    hk1_eq
  have heq : stepFuel w
      (phaseFuel 35 (canonAuHmNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).step
        (canonAuHmR S b w hw0).handle)
      (canonAuthHeadlineFuels S b n).intKs (authGame S) t =
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * (canonAuHmR S b w hw0).handle.cost +
            (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * (canonAuthSplitNums S b).int.cOff + 400000000 + 100 * (n + 1) + 400000) +
        runnerIOK * (((authGame S).encQ t).length / w + 1)) :=
    (congrArg₂ (fun x y => stepFuel w x y (authGame S) t) h1 h2).trans h3
  exact le_trans
    (auInt_stepFuel_off_arith ((canonAuHmR S b w hw0).handle.cost)
      b.q_total (canonAuthSplitNums S b).int.cOff n
      (runnerIOK * (((authGame S).encQ t).length / w + 1)))
    (le_of_eq heq.symm)

end StaticHelpers

/-! ## §3. Core 2-Kind Phase Closers, `auIntPhaseFacts`, & `#10` (`AUTH-MKINT`) Exports -/

section PhaseAndResExports

/-- Heap parameters `(Δ_init, Δ_0, Δ_1, Hm)` for `canonAuHmR`. -/
@[expose] def auIntDeltaInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuHmR S b w hw0).init.cost + 1000000000)

@[expose] def auIntDelta0 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).int 0

@[expose] def auIntDelta1 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (canonAuthSplitNums S b).int 1

@[expose] def auIntHm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

/-- Universal `hp2Kind + Δ_fin ≤ auIntHm` bound for `canonAuHmR` under `AuIntSide`
(holds at BOTH Regime A `w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`!). -/
theorem auInt_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hSide : AuIntSide S b w n)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    hp2Kind (pqCanonHB w (authNIO n)) (auIntDeltaInit S b w hw0 n)
      (auIntDelta0 S b n) (auIntDelta1 S b n) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) +
        (35 * (canonAuHmR S b w hw0).finish.cost + (canonAuthHeadlineFuels S b n).intXF)) ≤
      auIntHm S b n := by
  have hw0 : 0 < w := by have := hSide.1.1; omega
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have h := canonAuHm_hp_le_hm (n := n) S b hw0 hq192 hc0 hc1
  dsimp only [pqCanon1Hp, canonAuthHeadlineFuels, canonAuthNatFuels] at h ⊢
  dsimp only [hp2Kind, auIntDeltaInit, auIntDelta0, auIntDelta1, auIntHm]
  generalize (canonAuHmR S b w hw0).init.cost = ci at h ⊢
  generalize (canonAuHmR S b w hw0).finish.cost = cf at h ⊢
  generalize (canonAuthSplitNums S b).int = sp at h ⊢
  generalize pqCanonHB w (authNIO n) = hb at h ⊢
  generalize pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n = hm at h ⊢
  omega

set_option linter.style.haveILetI false in
/-- **Core `init` `PhaseOKG ∧ (touched < canonSpace)`** for `canonAuHmR` under `AuIntSide`. -/
theorem auInt_init_core {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (D : AuHmDynReachG S b Q_bare Q_short q_cap hSide) (u : Unit) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := by omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuHmR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) R
      (canonAuHmNatRC S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auHmAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((intWire (authGame S)).cIn.encode u) R.init (.cons u .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((intWire (authGame S)).withBridge (wireBridgeT (auHmJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n)
            (auIntDelta0 S b n) (auIntDelta1 S b n) 0 0 (auIntHm S b n) R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auHmAns w hw0))
        (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((intWire (authGame S)).cIn.encode u)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) := by
  cases u
  have hw64 : 64 ≤ w := hSide.1.1
  have hw192 : w ≤ 192 := hSide.1.2
  have hw0 : 0 < w := by omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let nIO := authNIO n
  let R := canonAuHmR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatPrfHmacG w hw0 authAnsCap
  have hGen := canonAuHmG_redGenOK1HT S b hw64 hw192
  have hgI := hGen.init (auHm_compXB_exactX w hw0 R.init)
  obtain ⟨_, _, _⟩ := auInt_compReq_le S b hw64
  obtain ⟨hLayI, _, _⟩ := auInt_layoutOK S b hw64 nIO
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWI := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hSide.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max
  have hHm0 : pqCanonHB w nIO + auIntDeltaInit S b w hw0 n ≤ auIntHm S b n := by
    have h0 := auInt_hp2Kind_add_fin_le_hm hSide (Nat.zero_le _) (Nat.zero_le _)
    dsimp only at h0
    rw [hp2Kind_zero] at h0
    exact Nat.le_of_add_right_le h0
  have hbs : (intWire (authGame S)).cIn.encode () = [] := rfl
  have hinI : InOK w (pqCanonHB w nIO) ((intWire (authGame S)).cIn.encode ()) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 (by rw [hbs]; exact Nat.zero_le _)
  have htDI : ndesSlopeTD unitLay w ((intWire (authGame S)).cIn.encode ()).length ≤
      70 * (nIO + 1) + 30000 := by
    rw [hbs]; exact unitLay_ndesSlopeTD_le hw192
  have htBI : (35 * R.init.cost + exactX (auHmAns w hw0) E EC R.init (.cons () .nil)) ≤
      35 * R.init.cost + 1000000000 := Nat.add_le_add_left D.xInit _
  have hBoth := natInit_phaseOKG_and_touched_at (I := auHmJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auHmAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (pqCanonHB w nIO + auIntDeltaInit S b w hw0 n) (auIntHm S b n) 1000000000
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 (canonAuHmNatRC S b hw64 n (canonAuthHeadlineFuels S b n)).init R.init)
    hB unitLay (layW_unit w) rfl (unitSer w []) (unitSer_t w []) R.init hgI le_rfl
    ((intWire (authGame S)).withBridge (wireBridgeT (auHmJ w hw0))).cAIn.decodeOut
    hWI hLayI le_rfl hHm0
    ((intWire (authGame S)).cIn.encode ()) hinI
    (by rw [hbs, unit_layEnc]; rfl) (by simp [unitLay, LayOK]) trivial htDI
    (unitSer_tS_le w) (fun _ => rfl) htBI le_rfl D.fitsInit
  refine ⟨?_, hBoth.2⟩
  exact phaseOKG_mono_rel hBoth.1 fun _ _ ⟨hd, hinv⟩ =>
    ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩

set_option linter.style.haveILetI false in
/-- **Core `step` (`handle`) `PhaseOKG ∧ (touched < canonSpace) ∧ (out = encode (decR t out))`**
at 2-kind `(c0, c1)` state under `AuIntSide`. -/
theorem auInt_step_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ n)
    (D : AuHmDynReachG S b Q_bare Q_short q_cap hSide)
    (snap : RAMSnapshot numRegs) (s : (canonAuHmR S b w (by have := hSide.1.1; omega)).σ.denote)
    (t : AuthQuery S)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 < b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auIntDeltaInit S b w (by have := hSide.1.1; omega) n)
      (auIntDelta0 S b n) (auIntDelta1 S b n) c0 c1 (auIntHm S b n)
      (canonAuHmR S b w (by have := hSide.1.1; omega)).σ snap s)
    (hR : D.Reach2 c0 c1 s) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := by omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuHmR S b w hw0
    let F := canonAuthHeadlineFuels S b n
    let rc := canonAuHmNatRC S b hw64 n F
    let fuel := stepFuel w (phaseFuel 35 rc.step R.handle) F.intKs (authGame S) t
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc (auHmAns w hw0)
      (compilePhase w (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) rc.step R.handle)
      fuel snap ((authGame S).encQ t) R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n)
            (auIntDelta0 S b n) (auIntDelta1 S b n) c0' c1' (auIntHm S b n) R.σ p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auHmAns w hw0))
          (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) rc.step R.handle)
            fuel snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auHmAns w hw0))
        (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) rc.step R.handle)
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
  have hlen_n : ((authGame S).encQ t).length ≤ n := le_trans hlen hq_cap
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
  let tS := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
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
      have h23 := authRSer_worstCase_ansCap23_le w (π := []) (by simp) t hnoDh hrlen
      omega
    · simp only [h0, ↓reduceIte] at hrlen
      have h24 := authRSer_tS_le w t hnoDh hrlen
      omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let R := canonAuHmR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatPrfHmacG w hw0 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuHmNatRC S b hw64 n F
  let sp := (canonAuthSplitNums S b).int
  let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have hHm' : hp2Kind (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n)
      (auIntDelta0 S b n) (auIntDelta1 S b n) c0' c1' ≤ auIntHm S b n :=
    Nat.le_of_add_right_le (auInt_hp2Kind_add_fin_le_hm hSide hc0' hc1')
  have hGen := canonAuHmG_redGenOK1HT S b hw64 hw192
  have hgS := hGen.handleAt (auHm_compXB_exactX w hw0 R.handle)
  obtain ⟨_, _, _⟩ := auInt_compReq_le S b hw64
  obtain ⟨_, hLayS, _⟩ := auInt_layoutOK S b hw64 nIO
  have hFitsS := D.fitsStep hc0 hc1 hsum hk0 hk1 hlen hR
  have hxS := D.xStep hc0 hc1 hsum hk0 hk1 hlen hR
  have hResp := D.respStep hc0 hc1 hsum hk0 hk1 hlen hR
  have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost R.handle ρ)
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * sp.cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
    else
      min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10035 * sp.cOff + 30 * (n + 1) + 400000000)
  have hPG : ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0) (wireEval R.handle ρ), Pser v.1 :=
    fun v hv => ⟨canonAuHm_handle_noDhSecrets S b w hw0 (auHmAns w hw0) s _ v hv, hResp v hv⟩
  have htB_ok : 35 * costAtS R.handle ρ + exactX (auHmAns w hw0) E EC R.handle ρ ≤ tB := by
    dsimp only [tB]
    by_cases h0 : (authGame S).kind t = 0
    · have hk_on : authQueryKind t = 0 := (authGame_kind_Zero_or_One S t).1.mp h0
      have hc_on := canonAuHmR_costAtS_on_le S b w hw0 s t hk_on
      simp only [h0, ↓reduceIte] at hxS ⊢
      exact le_min
        (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
        (le_trans (Nat.add_le_add hc_on (le_trans hxS (Nat.min_le_right _ _)))
          (auInt_tB_on_sum_le sp.cOn m0 n))
    · have hk_off : authQueryKind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp h0).2
      have hc_off := canonAuHmR_costAtS_off_le S b w hw0 s t hk_off
      simp only [h0, ↓reduceIte] at hxS ⊢
      exact le_min
        (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
        (le_trans (Nat.add_le_add hc_off (le_trans hxS (Nat.min_le_right _ _)))
          (auInt_tB_off_sum_le sp.cOff n))
  have hΔ_ok : hp2Kind (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n)
      (auIntDelta0 S b n) (auIntDelta1 S b n) c0 c1 + (tD + tB) ≤
      hp2Kind (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n)
        (auIntDelta0 S b n) (auIntDelta1 S b n) c0' c1' := by
    dsimp only [c0', c1', tB, tD]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      rw [← hp2Kind_step_zero]
      exact Nat.add_le_add_left (auInt_tB_on_le_delta0 S b n _ (Nat.min_le_right _ _)) _
    · simp only [h0, ↓reduceIte, Nat.add_zero]
      rw [← hp2Kind_step_nonzero]
      exact Nat.add_le_add_left (auInt_tB_off_le_delta1 S b n _ (Nat.min_le_right _ _)) _
  have hfuel_ok :
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
      (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
        tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) F.intKs (authGame S) t := by
    dsimp only [natHandlePC, tD, tB, tS]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]
      exact auInt_stepFuel_ge_on S b hw64 (hw0 := hw0) n t h0
    · simp only [h0, ↓reduceIte]
      exact auInt_stepFuel_ge_off S b hw64 (hw0 := hw0) n t h0
  have hCodeEq : compilePhase w E EC rc.step R.handle =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC R.handle) 0 (compLen E EC R.handle)
          tD tS authQLay (layW_authQ hw64) (authRSer w []) 3) R.handle :=
    compilePhase_natHandlePC_indep_t hw0 E EC (pqCanonFB w nIO) (compReq E EC R.handle) F.intXS
      (compLen E EC R.handle) F.intTDS F.intTSS tD tS authQLay (layW_authQ hw64) (authRSer w []) 3
      R.handle
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := by
    intro r ⟨hnoDh, _⟩
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hBS_any : auIntHm S b n + tS ≤ B_any := le_trans hBS (Nat.le_max_left _ _)
  have mkStep := fun {B_t : ℕ} (hB_t : auIntHm S b n + tS ≤ B_t)
      (hsn_t : ∀ a ∈ snap.touched, a < B_t) {β : Type} (rdec : authRT.denote → β)
      (decR : List Bool → β) (hOut : ∀ r, Pser r → decR ((authRSer w []).bits r) = rdec r) =>
    natStep_phaseOKG_and_touched_at (I := auHmJ w hw0) (B := B_t) hw0 RAMMacros.none sEnc
      (auHmAns w hw0) E EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handle)
      (hp2Kind (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n) (auIntDelta0 S b n)
        (auIntDelta1 S b n) c0 c1)
      (hp2Kind (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n) (auIntDelta0 S b n)
        (auIntDelta1 S b n) c0' c1')
      (auIntHm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.step R.handle) F.intKs (authGame S) t)
      hB_t authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      R.handle hgS le_rfl rdec decR Pser hPG hWS hLayS hΔ_ok hHm' htS_ok hOut snap hsn_t hInv
      ((authGame S).encQ t) hinS (authQ_layEnc S t) (authQ_layOK S t) hqFit
      htDS htB_ok hfuel_ok hFitsS
  have hStepDec := mkStep hBS_any hsnap_any ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec
  have hStepRaw := mkStep hBS_any hsnap_any (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)
  refine ⟨by rw [hCodeEq]; exact hStepDec.1,
    fun hsnap_tch out c_end ho => by
      rw [hCodeEq] at ho
      exact (mkStep hBS hsnap_tch ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 ho,
    fun {out c_end} ho => by
      rw [hCodeEq] at ho
      obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
        phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auHmAns w hw0) (fun _ _ => True) _ _
          snap ((authGame S).encQ t) R.handle ρ id _ hStepRaw.1 (compQFit_true _ _ _)
          (wireAnsPred (auHmAns w hw0)) (fun _ _ _ _ hy => hy) (some (out, c_end)) ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
      have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
      have hnoDh := canonAuHm_handle_noDhSecrets S b w hw0 (auHmAns w hw0) s _ v hvg
      rw [hout_eq, authRSer_bits w [] t hnoDh, authGame_decR_encode]⟩

private theorem auInt_tSF_max_le (nIO : ℕ) :
    100 * (nIO + 1) + 40000000 ≤ pqCanonTSMax nIO := by
  unfold pqCanonTSMax; omega

private theorem auInt_cAOut_len_le {S : Setup} {n : ℕ} (hn_min : authWireMin ≤ n) (bv : Bool) :
    ((intWire (authGame S)).cAOut.encode bv).length ≤ authNIO n := by
  have h1 : ((intWire (authGame S)).cAOut.encode bv).length = 1 := by cases bv <;> rfl
  have h512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hn_min
  have hn := authNIO_ge_n n
  omega

private theorem auInt_boolSer_tS_le (w nIO : ℕ) (o : Bool) :
    5 + (boolSer w []).time o + 5 ≤ 100 * (nIO + 1) + 40000000 :=
  le_trans (boolSer_tS_le w nIO o) (by omega)

set_option linter.style.haveILetI false in
/-- **Core `finish` `PhaseOKG ∧ (touched < canonSpace) ∧ (cOut.decode = some)`** at 2-kind `(c0, c1)`
state under `AuIntSide`. -/
theorem auInt_fin_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (D : AuHmDynReachG S b Q_bare Q_short q_cap hSide)
    (snap : RAMSnapshot numRegs) (s : (canonAuHmR S b w (by have := hSide.1.1; omega)).σ.denote)
    (bv : Bool)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 ≤ b.q_total)
    (hInv : NatInv2Kind w sEnc (pqCanonHB w (authNIO n))
      (auIntDeltaInit S b w (by have := hSide.1.1; omega) n)
      (auIntDelta0 S b n) (auIntDelta1 S b n) c0 c1 (auIntHm S b n)
      (canonAuHmR S b w (by have := hSide.1.1; omega)).σ snap s)
    (hR : D.Reach2 c0 c1 s) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := by omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuHmR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) R
      (canonAuHmNatRC S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auHmAns w hw0) R0.finishP R0.tFin snap
      ((intWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        ((intWire (authGame S)).withBridge (wireBridgeT (auHmJ w hw0))).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auHmAns w hw0))
          (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap
            ((intWire (authGame S)).cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auHmAns w hw0))
        (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none R0.finishP R0.tFin snap
          ((intWire (authGame S)).cAOut.encode bv)) →
      ∃ o' tail, (intWire (authGame S)).cOut.decode out = some (o', tail)) := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw192 : w ≤ 192 := hSide.1.2
  have hw0 : 0 < w := by omega
  let nIO := authNIO n
  have htSF_max := auInt_tSF_max_le nIO
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hSide.2.2.2
  have hBF := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSF_max
  have hbs_len := auInt_cAOut_len_le (S := S) hSide.2.1 bv
  have hinF := inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hbs_len
  have htDF : ndesSlopeTD boolLay w ((intWire (authGame S)).cAOut.encode bv).length ≤
      70 * (nIO + 1) + 30000 := boolLay_ndesSlopeTD_le hw192 bv
  have htSF := auInt_boolSer_tS_le w nIO
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  let R := canonAuHmR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatPrfHmacG w hw0 authAnsCap
  let F := canonAuthHeadlineFuels S b n
  have hGen := canonAuHmG_redGenOK1HT S b hw64 hw192
  have hgF := hGen.finish (auHm_compXB_exactX w hw0 R.finish)
  obtain ⟨_, _, hLayF⟩ := auInt_layoutOK S b hw64 nIO
  have hΔF := auInt_hp2Kind_add_fin_le_hm hSide hc0 hc1
  dsimp only at hΔF
  have htBF : 35 * R.finish.cost + exactX (auHmAns w hw0) E EC R.finish (.cons s (.cons bv .nil)) ≤
      35 * R.finish.cost + F.intXF :=
    Nat.add_le_add_left (D.xFin bv hc0 hc1 hsum hR) _
  have hFitsF := D.fitsFin bv hc0 hc1 hsum hR
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) F.intXF
    (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) (boolSer w []) 3
  have hlBF : (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.finish := hgF.toGenOKCF.1 _ _ _
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := auHmAns w hw0) (cm := R.finish)
    (natDesSerOK_finishVR_at (I := auHmJ w hw0) hw0 RAMMacros.none
      sEnc (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      (hp2Kind (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n) (auIntDelta0 S b n)
        (auIntDelta1 S b n) c0 c1)
      (auIntHm S b n) F.intXF (compLen E EC R.finish)
      (35 * R.finish.cost + F.intXF) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
      boolLay (layW_bool w) rfl (boolSer w [])
      (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) hlBF
      (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
      (fun v => v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0) (wireEval R.finish (.cons s (.cons bv .nil))))
      (fun _ _ => trivial)
      hWF hLayF hΔF (fun o _ => htSF o) (fun _ _ => rfl) snap s hInv
      ((intWire (authGame S)).cAOut.encode bv) hinF
      (bool_layEnc bv).symm (bool_layOK bv) trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF hgF.toGenOKCF pc le_rfl snap
    ((intWire (authGame S)).cAOut.encode bv) (.cons s (.cons bv .nil)) htBF
    (le_rfl : pc.tPre + (35 * R.finish.cost + F.intXF) + pc.tSuf + 1 ≤
      phaseFuel 35 (canonAuHmNatRC S b hw64 n F).fin R.finish)
    id (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = (boolSer w []).bits o)
    hdsBits hFitsF
  refine ⟨phaseOKG_mono_rel hPhaseBits fun p o heq => by rw [heq]; cases o <;> rfl,
    fun hsnap_tch out c_end ho => ?_, fun {out c_end} ho => ?_⟩
  · exact (natFin_phaseOKG_and_touched_at (I := auHmJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auHmAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      (hp2Kind (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n) (auIntDelta0 S b n)
        (auIntDelta1 S b n) c0 c1)
      (auIntHm S b n) F.intXF (35 * R.finish.cost + F.intXF)
      (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
      (phaseFuel 35 (canonAuHmNatRC S b hw64 n F).fin R.finish)
      hBF boolLay (layW_bool w) rfl (boolSer w []) (boolSer_t w []) R.finish hgF le_rfl
      ((intWire (authGame S)).withBridge (wireBridgeT (auHmJ w hw0))).cOut.decodeOut
      (fun _ => True) (fun _ _ => trivial) hWF hLayF hΔF
      (fun o _ => htSF o) (fun o _ => by cases o <;> rfl) snap hsnap_tch hInv
      ((intWire (authGame S)).cAOut.encode bv) hinF
      (bool_layEnc bv).symm (bool_layOK bv) trivial htDF htBF le_rfl hFitsF).2 ho
  · obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auHmAns w hw0) (fun _ _ => True) _ _
        snap ((intWire (authGame S)).cAOut.encode bv) R.finish (.cons s (.cons bv .nil)) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred (auHmAns w hw0)) (fun _ _ _ _ hy => hy)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    exact ⟨o, [], by dsimp only [id] at hout; rw [hout]; cases o <;> rfl⟩

@[expose] def auIntInv {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuHmR S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (auIntDeltaInit S b w hw0 n)
    (auIntDelta0 S b n) (auIntDelta1 S b n)
    (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) (auIntHm S b n)
    (canonAuHmR S b w hw0).σ snap s

@[expose] def auIntReach {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (D : AuHmDynReachG S b Q_bare Q_short q_cap hSide)
    (k : ℕ) (rem : Fin 2 → ℕ)
    (s : (canonAuHmR S b w (by have := hSide.1.1; omega)).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  D.Reach2 (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) s

private theorem rem_step_counts {S : Setup} (b : QueryBudget) {k : ℕ} {rem : Fin 2 → ℕ}
    {t : AuthQuery S} {kk : Fin 2} (hkind : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (hsum : (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + (k + 1) ≤ b.q_total) :
    let c0 := authKindCounts b 0 - rem 0
    let c1 := authKindCounts b 1 - rem 1
    let rem' := Function.update rem kk (rem kk - 1)
    c0 + c1 < b.q_total ∧
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) ∧
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) ∧
    rem' 0 ≤ authKindCounts b 0 ∧
    rem' 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem' 0) + (authKindCounts b 1 - rem' 1) + k ≤ b.q_total ∧
    authKindCounts b 0 - rem' 0 = c0 + (if (authGame S).kind t = 0 then 1 else 0) ∧
    authKindCounts b 1 - rem' 1 = c1 + (if (authGame S).kind t = 0 then 0 else 1) := by
  fin_cases kk
  · simp only [Fin.zero_eta] at hkind hrem ⊢
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hu0 : Function.update rem 0 (rem 0 - 1) 0 = rem 0 - 1 := Function.update_self 0 _ rem
    have hu1 : Function.update rem 0 (rem 0 - 1) 1 = rem 1 :=
      Function.update_of_ne h01.symm _ rem
    rw [hu0, hu1]
    have hkind0 : (authGame S).kind t = 0 := hkind
    simp only [hkind0, ↓reduceIte]
    refine ⟨by omega, fun _ => by omega, fun hne => absurd rfl hne, by omega, hr1, by omega,
      by omega, by omega⟩
  · simp only [Fin.mk_one] at hkind hrem ⊢
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hu1 : Function.update rem 1 (rem 1 - 1) 1 = rem 1 - 1 := Function.update_self 1 _ rem
    have hu0 : Function.update rem 1 (rem 1 - 1) 0 = rem 0 :=
      Function.update_of_ne h10.symm _ rem
    rw [hu0, hu1]
    have hne : (authGame S).kind t ≠ 0 := by
      have : (authGame S).kind t = 1 := hkind
      omega
    simp only [hne, ↓reduceIte]
    refine ⟨by omega, False.elim, fun _ => by omega, hr0, by omega, by omega,
      by omega, by omega⟩

set_option linter.style.haveILetI false in
/-- **Bundled `AuIntPhaseFacts` for canonical `Auth.int` under `AuIntSide`** (valid at BOTH
Regime A `w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`). -/
@[expose] noncomputable def auIntPhaseFacts_of_side (S : Setup) (b : QueryBudget) {w n : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (D : AuHmDynReachG S b Q_bare Q_short n hSide) :
    AuIntPhaseFacts S b hSide.1.1 n sEnc (auHmAns w (by have := hSide.1.1; omega)) :=
  let hw0 : 0 < w := by have := hSide.1.1; omega
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  { Inv := auIntInv hw0
    Reach := auIntReach hSide D
    init := fun x _ => by
      have hI := (auInt_init_core hSide D x).1
      exact phaseOKG_mono_rel (Rel₂ := fun p q =>
          ((intWire (authGame S)).withBridge (wireBridgeT (auHmJ w hw0))).cAIn.decodeOut p.1 = q.1 ∧
            auIntInv hw0 b.q_total (authKindCounts b) p.2 q.2)
        hI fun _ _ ⟨hd, hinv⟩ =>
          ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩
    reachInit := fun x _ v hv => by
      cases x
      exact ⟨le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using D.reachInit v hv⟩
    step := fun k rem snap s t kk hk hrem hlen hInv hRc => by
      obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      have hS := (auInt_step_core hSide le_rfl D snap s t (Nat.sub_le _ _) (Nat.sub_le _ _)
        hlt hk0 hk1 hlen hN hR2).1
      exact phaseOKG_mono_rel (Rel₂ := fun p v =>
          (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
            auIntInv hw0 k (Function.update rem kk (rem kk - 1)) p.2 v.2)
        hS fun _ _ ⟨hd, hN'⟩ =>
          ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩
    reachStep := fun k rem s t kk hk hrem hlen hRc v hv => by
      obtain ⟨hr0, hr1, hsum, hR2⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      refine ⟨hr0', hr1', hsum', ?_⟩
      rw [he0, he1]
      by_cases h0 : (authGame S).kind t = 0
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact D.reachStep0 (hk0 h0) (Nat.sub_le _ _) hlt h0 hlen hR2 v hv
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact D.reachStep1 (Nat.sub_le _ _) (hk1 h0) hlt h0 hlen hR2 v hv
    fin := fun k rem snap s c₀ _ hInv hRc => by
      obtain ⟨_, _, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      exact (auInt_fin_core hSide D snap s c₀ (Nat.sub_le _ _) (Nat.sub_le _ _)
        (by omega) hN hR2).1 }

/-- **Headline `AuIntPhaseFacts` for canonical `Auth.int`** from `D : AuHmDynReach S b hs`. -/
noncomputable abbrev auIntPhaseFacts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs) :
    AuIntPhaseFacts S b hs.1.1 n sEnc (auHmAns w (by have := hs.1.1; omega)) :=
  auIntPhaseFacts_of_side S b (AuIntSide.of_unboundedAuthSide hs) D

set_option linter.style.haveILetI false in
/-- **`#10` `init` `< canonSpace` touched closer** (matches `hTchI` of `AuthMkIntRes.authIntCH_of_phases`). -/
theorem auInt_init_touched_lt (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs) (u : Unit) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let Rint := canonAuHmTrans S b hs.1.1 n
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auHmJ w hw0) (auHmAns w hw0))
        (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none Rint.initP Rint.tInit
          (RAMSnapshot.empty numRegs) ((intWire (authGame S)).cIn.encode u)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) :=
  (auInt_init_core (AuIntSide.of_unboundedAuthSide hs) D u).2

set_option linter.style.haveILetI false in
/-- **`#10` `step` `< canonSpace` touched closer**. -/
theorem auInt_step_touched_lt (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs D
    let Rint := canonAuHmTrans S b hs.1.1 n
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : (canonAuHmR S b w hw0).σ.denote) (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
      P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auHmJ w hw0) (auHmAns w hw0))
          (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none Rint.handleP
            (stepFuel w Rint.tStep Rint.tStepK (authGame S) t) snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) := by
  dsimp only
  intro k rem snap s t kk hk hrem hlen hInv hRc hTch out c_end ho
  obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
  obtain ⟨_, _, _, hR2⟩ := hRc
  obtain ⟨hlt, hk0, hk1, _, _, _, _, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
  exact (auInt_step_core (AuIntSide.of_unboundedAuthSide hs) le_rfl D snap s t
    (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hN hR2).2.1 hTch ho

set_option linter.style.haveILetI false in
/-- **`#10` `step` canonical output bit-roundtrip closer** (`out = BitCodec.encode (decR t out)`). -/
theorem auInt_step_out_canon (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs D
    let Rint := canonAuHmTrans S b hs.1.1 n
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : (canonAuHmR S b w hw0).σ.denote) (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
      P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auHmJ w hw0) (auHmAns w hw0))
          (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none Rint.handleP
            (stepFuel w Rint.tStep Rint.tStepK (authGame S) t) snap ((authGame S).encQ t)) →
        out = BitCodec.encode ((authGame S).decR t out) := by
  dsimp only
  intro k rem snap s t kk hk hrem hlen hInv hRc out c_end ho
  obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
  obtain ⟨_, _, _, hR2⟩ := hRc
  obtain ⟨hlt, hk0, hk1, _, _, _, _, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
  exact (auInt_step_core (AuIntSide.of_unboundedAuthSide hs) le_rfl D snap s t
    (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hN hR2).2.2 ho

set_option linter.style.haveILetI false in
/-- **Combined `#10` `step` `< canonSpace` touched + canonical output closer** (matches `hTchS` of
`AuthMkIntRes.authIntCH_of_phases` verbatim!). -/
theorem auInt_step_touched_and_canon (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuHmR S b w (by have := hs.1.1; omega)).σ.denote)
    (t : AuthQuery S) (kk : Fin 2) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs D
    let Rint := canonAuHmTrans S b hs.1.1 n
    (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
    P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
    (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auHmJ w hw0) (auHmAns w hw0))
        (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none Rint.handleP
           (stepFuel w Rint.tStep Rint.tStepK (authGame S) t) snap ((authGame S).encQ t)) →
      (∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
        out = BitCodec.encode ((authGame S).decR t out) :=
  fun hk hrem hlen hInv hRc hTch _ _ ho =>
    ⟨auInt_step_touched_lt S b hs D k rem snap s t kk hk hrem hlen hInv hRc hTch ho,
     auInt_step_out_canon S b hs D k rem snap s t kk hk hrem hlen hInv hRc ho⟩

set_option linter.style.haveILetI false in
/-- **Combined `#10` `finish` `< canonSpace` touched + `cOut.decode = some` closer** (matches `hTchF`
of `AuthMkIntRes.authIntCH_of_phases` verbatim!). -/
theorem auInt_fin_touched_and_decode (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuHmR S b w (by have := hs.1.1; omega)).σ.denote) (bv : Bool) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs D
    let Rint := canonAuHmTrans S b hs.1.1 n
    ((intWire (authGame S)).cAOut.encode bv).length ≤ n →
    P.Inv k rem snap s → P.Reach k rem s →
    (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auHmJ w hw0) (auHmAns w hw0))
        (ramRunPhase (spec := wireSpec (auHmJ w hw0)) w RAMMacros.none Rint.finishP Rint.tFin
          snap ((intWire (authGame S)).cAOut.encode bv)) →
      (∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
        ∃ o' tail, (intWire (authGame S)).cOut.decode out = some (o', tail) := by
  dsimp only
  intro _ hInv hRc hTch out c_end ho
  obtain ⟨_, _, hsum, hN⟩ := hInv
  obtain ⟨_, _, _, hR2⟩ := hRc
  have hF := auInt_fin_core (AuIntSide.of_unboundedAuthSide hs) D snap s bv
    (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hN hR2
  exact ⟨hF.2.1 hTch ho, hF.2.2 ho⟩

set_option linter.style.haveILetI false in
private theorem compQFit_auHmShortAns_congr_hw {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) {w : ℕ} (hw₁ hw₂ : 0 < w)
    (Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop) (ρ : Env Γ)
    (h :
      letI := (auHmWS w hw₁).domCodec
      letI := (auHmWS w hw₁).pairCodec
      compQFit (I := auHmJ w hw₁)
        (fun g x y => ShortAnsAt (wireSpec (auHmJ w hw₁))
          (pqChalAnsBudget ∘ (auHmWS w hw₁).wireIso.toQ) ⟨g, x⟩ y ∧
          auHmAns w hw₁ g x y)
        Q (reSampC (pqBaseSampFn w hw₁) cm) ρ) :
    letI := (auHmWS w hw₂).domCodec
    letI := (auHmWS w hw₂).pairCodec
    compQFit (I := auHmJ w hw₂)
      (fun g x y => ShortAnsAt (wireSpec (auHmJ w hw₂))
        (pqChalAnsBudget ∘ (auHmWS w hw₂).wireIso.toQ) ⟨g, x⟩ y ∧
        auHmAns w hw₂ g x y)
      Q (reSampC (pqBaseSampFn w hw₂) cm) ρ := by
  cases Subsingleton.elim hw₁ hw₂
  exact h

set_option linter.style.haveILetI false in
private theorem auInt_step_qfit_of_hw (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs)
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQdom : ∀ g x, AuHmShortDom g x → Q_dom g x) (hw0 : 0 < w) :
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs D
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (s : (canonAuHmR S b w hw0).σ.denote)
      (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
      P.Reach (k + 1) rem s →
      compQFit (I := auHmJ w hw0)
        (fun g x y => ShortAnsAt (wireSpec (auHmJ w hw0))
          (pqChalAnsBudget ∘ (auHmWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auHmAns w hw0 g x y)
        Q_dom (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) :=
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  fun k rem s t kk hk hrem hlen hRc => by
    let hwS : 0 < w := by have := (AuIntSide.of_unboundedAuthSide hs).1.1; omega
    obtain ⟨hr0, hr1, hsum, hR2⟩ := hRc
    obtain ⟨hlt, hk0, _, _, _, _, _, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
    by_cases h0 : (authGame S).kind t = 0
    · have h1 := compQFit_auHmShortAns_congr_hw
        (canonPrfHmacC tightWidths (prfHmacKindHandleC S (AuthKindFuels.ofBudget S b)))
        hwS hw0 AuHmShortDom (.cons s (.cons ((authCodec S).qenc t) .nil))
        (D.qShortStepOn_shortDom (hk0 h0) (Nat.sub_le _ _) hlt h0 hlen hR2)
      exact compQFit_mono_ans_dom (I := auHmJ w hw0) (fun _ _ _ h => h) hQdom
        (canonAuHmR S b w hw0).handle _ h1
    · exact compQFit_mono_ans_dom (I := auHmJ w hw0) (fun _ _ _ h => h) hQdom
        (canonAuHmR S b w hw0).handle _
        (canonAuHmR_handle_kind1_compQFit S b w hw0 _ s t h0)

set_option linter.style.haveILetI false in
/-- **Polymorphic `#10` `step` `compQFit` closer** across `kk = 0` and `kk = 1` for ANY `Q_dom`
refined by `AuHmShortDom` (e.g. `AuthMkIntRes.AuHmShortDom`). -/
theorem auInt_step_qfit_of (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs)
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQdom : ∀ g x, AuHmShortDom g x → Q_dom g x) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (auHmWS w hw0).domCodec
    letI := (auHmWS w hw0).pairCodec
    let P := auIntPhaseFacts S b hs D
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (s : (canonAuHmR S b w hw0).σ.denote)
      (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
      P.Reach (k + 1) rem s →
      compQFit (I := auHmJ w hw0)
        (fun g x y => ShortAnsAt (wireSpec (auHmJ w hw0))
          (pqChalAnsBudget ∘ (auHmWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ auHmAns w hw0 g x y)
        Q_dom (canonAuHmR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) :=
  auInt_step_qfit_of_hw S b hs D Q_dom hQdom _

end PhaseAndResExports

/-! ## §4. 2-Kind `KernelSim1` & `CanonDom1` Builders + `#20` Simulation Exports -/

section SimExports

/-- **Guarded wire-kernel equality at 2-kind `(c0, c1)` reachability (`Reach2 c0 c1 s`)**:
upgrades `PqCanonAuthChalLeaf.kernel_eq_phasesR_2kind` so `hRstep`, `hstep`, and `hfin` receive
exact 2-kind `(c0, c1)` bounds (`c0 ≤ m0`, `c1 ≤ m1`, `kind = 0 → c0 < m0`, `kind ≠ 0 → c1 < m1`). -/
theorem kernel_eq_phasesR_reach2 {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : ℕ) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : ℕ) (ks : List ℕ)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Inv : ℕ → ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel m0 m1 : ℕ)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach2 0 0 v.2)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (ws.game.kind t = 0 → c0 < m0) → (ws.game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
          (c1 + if ws.game.kind t = 0 then 0 else 1) v.2)
    (hinit : PhaseOKG w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ Inv 0 0 p.2 q.2))
    (hstep : ∀ c0 c1 t snap s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (ws.game.kind t = 0 → c0 < m0) → (ws.game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Inv c0 c1 snap s → Reach2 c0 c1 s →
      PhaseOKG w M enc A handleP (stepFuel w tStep ks ws.game t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧
          Inv (c0 + if ws.game.kind t = 0 then 1 else 0)
            (c1 + if ws.game.kind t = 0 then 0 else 1) p.2 v.2))
    (hfin : ∀ c0 c1 snap s b,
      c0 ≤ m0 → c1 ≤ m1 → c0 + c1 ≤ qFuel → Inv c0 c1 snap s → Reach2 c0 c1 s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hQ0 : ∀ a, IsQueryBoundP (Adv a) (fun q => isGameKind0B ws.game q = true) m0)
    (hQ1 : ∀ a, IsQueryBoundP (Adv a) (fun q => isGameKindNonzeroB ws.game q = true) m1)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl A) :
    simulateQ impl
        ((withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks).evalKernel
          w M ws Adv x qFuel) = simulateQ impl (wireRedR R Adv x) := by
  let Rram := withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks
  have hK : simulateQ (liftImpl impl) (Rram.evalKernel w M ws Adv x qFuel) =
      simulateQ (liftImpl impl) (wireRed (wireEval R.init (.cons x .nil))
        (wireHandlerImpl R.handle) (fun s b => wireEval R.finish (.cons s (.cons b .nil))) Adv) := by
    apply Coup.eq
    simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure]
    have hCi : Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ (Inv 0 0 p.2 q.2 ∧ Reach2 0 0 q.2))
        (simulateQ (liftImpl impl)
          (evalRAMPhase (spec := wireSpec I) w M Rram.initP Rram.tInit
            (RAMSnapshot.empty numRegs) (ws.cIn.encode x)))
        (simulateQ (liftImpl impl) (wireEval R.init (.cons x .nil))) := by
      have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hinit impl hA
      have hC1 := coup_restrict_map impl A hA _ _ id
        (fun q : aIn.denote × R.σ.denote => Reach2 0 0 q.2) (fun v hv => hRinit v hv) hC0
      rw [id_map] at hC1
      exact hC1.mono fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
    refine hCi.bind fun p q hpq => ?_
    rw [hpq.1]
    dsimp only [Rram, withKindFuels, mkTransducer]
    refine (runRAMHandleLoop_coup2Kind w M handleP
      (stepFuel w tStep ks ws.game) ws.game ws.cAOut (liftImpl impl)
      (wireHandlerImpl R.handle) Q_in
      (fun c0 c1 snap s => Inv c0 c1 snap s ∧ Reach2 c0 c1 s) qFuel m0 m1 (fun _ => rfl)
      (fun c0 c1 n' t snap s hsum hc0 hc1 hk0 hk1 ht ⟨hinv, hR⟩ => by
        have hklt : c0 + c1 < qFuel := by omega
        have hP := hstep c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hinv hR
        have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hP impl hA
        have hC1 := coup_restrict_map impl A hA _
          (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))) id
          (fun v : Cd.R.denote × R.σ.denote =>
            Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
              (c1 + if ws.game.kind t = 0 then 0 else 1) v.2)
          (fun v hv => hRstep c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv) hC0
        rw [id_map] at hC1
        have hC2 := hC1.map (f := id)
          (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
          (R' := fun (p' : List Bool × RAMSnapshot numRegs) (q' : G.Range t × R.σ.denote) =>
            ws.game.decR t p'.1 = q'.1 ∧
              (Inv (c0 + if ws.game.kind t = 0 then 1 else 0)
                (c1 + if ws.game.kind t = 0 then 0 else 1) p'.2 q'.2 ∧
               Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
                (c1 + if ws.game.kind t = 0 then 0 else 1) q'.2))
          (fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
        rw [id_map, ← simulateQ_map] at hC2
        simpa only [wireHandlerImpl, StateT.run_mk] using hC2)
      (Adv q.1) qFuel 0 0 m0 m1 p.2 q.2 (by omega) (by omega) (by omega)
      (hQ q.1) (hQ0 q.1) (hQ1 q.1) (hG q.1) hpq.2).bind fun p' q' hpq' => ?_
    rw [hpq'.1]
    rw [← bind_pure (simulateQ (liftImpl impl) (wireEval R.finish (.cons q'.2 (.cons q'.1 .nil))))]
    obtain ⟨c0', c1', hc0', hc1', hsum', hInv', hR'⟩ := hpq'.2
    have hPf := hfin c0' c1' p'.2 q'.2 q'.1 hc0' hc1' hsum' hInv' hR'
    have hCf := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPf impl hA
    rw [id_map] at hCf
    exact hCf.bind fun _ _ h'' => Coup.pure h''
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK
  exact optionT_lift_inj ws.cOut.defaultVal hK

/-- **2-kind `wireHandlerImpl` `GuardedQueriesWithin` (`wt = 0`) + `Reach2` induction!** -/
theorem wireHandlerImpl_reach2_and_queries_zero {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (game : GameWireCodec G)
    (Q_in : G.Domain → Prop) (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (qFuel m0 m1 : ℕ)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if game.kind t = 0 then 1 else 0)
          (c1 + if game.kind t = 0 then 0 else 1) v.2)
    (hQstep : ∀ c0 c1 t s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (n c0 c1 r0 r1 : ℕ) (s : R.σ.denote),
      c0 + c1 + n = qFuel → c0 + r0 = m0 → c1 + r1 = m1 →
      IsQueryBoundP oa (fun q => q.isRight = true) n →
      IsQueryBoundP oa (fun q => isGameKind0B game q = true) r0 →
      IsQueryBoundP oa (fun q => isGameKindNonzeroB game q = true) r1 →
      AllGameQueries Q_in oa → Reach2 c0 c1 s →
      GuardedQueriesWithin I A Q (fun _ => 0) 0
        ((simulateQ (wireHandlerImpl R.handle) oa).run s) ∧
      (∀ r ∈ gsupp I A ((simulateQ (wireHandlerImpl R.handle) oa).run s),
        ∃ c0' c1', c0' ≤ m0 ∧ c1' ≤ m1 ∧ c0' + c1' ≤ qFuel ∧ Reach2 c0' c1' r.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro n c0 c1 r0 r1 s hsum hc0 hc1 _ _ _ _ hR
      simp only [simulateQ_pure, StateT.run_pure]
      refine ⟨GuardedQueriesWithin.pure _ _, fun r hr => ?_⟩
      simp only [gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure, support_pure,
        Set.mem_singleton_iff, Option.some.injEq] at hr
      subst hr
      exact ⟨c0, c1, by omega, by omega, by omega, hR⟩
  | query_bind q mx ih =>
      intro n c0 c1 r0 r1 s hsum hc0 hc1 hb hb0 hb1 hG hR
      rw [isQueryBoundP_query_bind_iff] at hb hb0 hb1
      simp only [AllGameQueries, construct_query_bind] at hG
      rcases q with u | t
      · have hrun : ((simulateQ (wireHandlerImpl R.handle)
            (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s) =
            liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
              fun v => (simulateQ (wireHandlerImpl R.handle) (mx v)).run s := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hb' := fun v => hb.2 v
        have hb0' := fun v => hb0.2 v
        have hb1' := fun v => hb1.2 v
        dsimp only [isGameKind0B, isGameKindNonzeroB, Sum.isRight] at hb' hb0' hb1'
        simp only [Bool.false_eq_true, ↓reduceIte] at hb' hb0' hb1'
        refine ⟨?_, ?_⟩
        · unfold GuardedQueriesWithin
          rw [run_simulateQ_ansGuard_inl]
          simp only [WireQueriesWithin, construct_query_bind]
          exact fun v => (ih v n c0 c1 r0 r1 s hsum hc0 hc1 (hb' v) (hb0' v) (hb1' v) (hG v) hR).1
        · intro r hr
          simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
            mem_support_bind_iff] at hr
          obtain ⟨v, -, hrv⟩ := hr
          exact (ih v n c0 c1 r0 r1 s hsum hc0 hc1 (hb' v) (hb0' v) (hb1' v) (hG v) hR).2 r hrv
      · obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
        have hklt : c0 + c1 < qFuel := by omega
        have hrun : ((simulateQ (wireHandlerImpl R.handle)
            (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s) =
            wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)) >>= fun v =>
              (simulateQ (wireHandlerImpl R.handle) (mx (Cd.rdec t v.1))).run v.2 := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left]
        rw [hrun]
        have hqz : R.handle.queries (fun _ => 0) (fun _ => 0) = 0 := queries_zero R.handle
        by_cases hki : game.kind t = 0
        · have hk0t : isGameKind0B game (.inr t) = true := by simp [isGameKind0B, hki]
          have hk1t : isGameKindNonzeroB game (.inr t) = false := by simp [isGameKindNonzeroB, hki]
          rw [hk0t] at hb0; rw [hk1t] at hb1
          simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
            true_or, true_and] at hb0 hb1
          have hr0 : 0 < r0 := hb0.1
          have hStepQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.handle _
            (hQstep c0 c1 t s hklt (by omega) (by omega) (fun _ => by omega)
              (fun h => absurd hki h) hG.1 hR)
          rw [hqz] at hStepQ
          refine ⟨(GuardedQueriesWithin.bind hStepQ (n₂ := 0) fun v hv => ?_).mono (by omega), ?_⟩
          · have hRv := hRstep c0 c1 s t hklt (by omega) (by omega) (fun _ => by omega)
              (fun h => absurd hki h) hG.1 hR v hv
            simp only [hki, ↓reduceIte, Nat.add_zero] at hRv
            exact (ih (Cd.rdec t v.1) n' (c0 + 1) c1 (r0 - 1) r1 v.2
              (by omega) (by omega) hc1 (by simpa using hb.2 _) (hb0.2 _) (hb1 _)
              (hG.2 _) hRv).1
          · intro r hr
            obtain ⟨v, hv, hrv⟩ := gsupp_bind_elim hr
            have hRv := hRstep c0 c1 s t hklt (by omega) (by omega) (fun _ => by omega)
              (fun h => absurd hki h) hG.1 hR v hv
            simp only [hki, ↓reduceIte, Nat.add_zero] at hRv
            exact (ih (Cd.rdec t v.1) n' (c0 + 1) c1 (r0 - 1) r1 v.2
              (by omega) (by omega) hc1 (by simpa using hb.2 _) (hb0.2 _) (hb1 _)
              (hG.2 _) hRv).2 r hrv
        · have hk0t : isGameKind0B game (.inr t) = false := by simp [isGameKind0B, hki]
          have hk1t : isGameKindNonzeroB game (.inr t) = true := by simp [isGameKindNonzeroB, hki]
          rw [hk0t] at hb0; rw [hk1t] at hb1
          simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
            true_or, true_and] at hb0 hb1
          have hr1 : 0 < r1 := hb1.1
          have hStepQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.handle _
            (hQstep c0 c1 t s hklt (by omega) (by omega) (fun h => absurd h hki)
              (fun _ => by omega) hG.1 hR)
          rw [hqz] at hStepQ
          refine ⟨(GuardedQueriesWithin.bind hStepQ (n₂ := 0) fun v hv => ?_).mono (by omega), ?_⟩
          · have hRv := hRstep c0 c1 s t hklt (by omega) (by omega) (fun h => absurd h hki)
              (fun _ => by omega) hG.1 hR v hv
            simp only [hki, ↓reduceIte, Nat.add_zero] at hRv
            exact (ih (Cd.rdec t v.1) n' c0 (c1 + 1) r0 (r1 - 1) v.2
              (by omega) hc0 (by omega) (by simpa using hb.2 _) (hb0 _) (hb1.2 _)
              (hG.2 _) hRv).1
          · intro r hr
            obtain ⟨v, hv, hrv⟩ := gsupp_bind_elim hr
            have hRv := hRstep c0 c1 s t hklt (by omega) (by omega) (fun h => absurd h hki)
              (fun _ => by omega) hG.1 hR v hv
            simp only [hki, ↓reduceIte, Nat.add_zero] at hRv
            exact (ih (Cd.rdec t v.1) n' c0 (c1 + 1) r0 (r1 - 1) v.2
              (by omega) hc0 (by omega) (by simpa using hb.2 _) (hb0 _) (hb1.2 _)
              (hG.2 _) hRv).2 r hrv

/-- **One-stop 2-kind `GuardedQueriesWithin` (`wt = 0`) builder on `wireRedR`!** -/
theorem wireRedR_queriesWithin_reach2 {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (game : GameWireCodec G)
    (Q_in : G.Domain → Prop) (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel m0 m1 : ℕ)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach2 0 0 v.2)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if game.kind t = 0 then 1 else 0)
          (c1 + if game.kind t = 0 then 0 else 1) v.2)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ c0 c1 t s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ c0 c1 s b,
      c0 ≤ m0 → c1 ≤ m1 → c0 + c1 ≤ qFuel → Reach2 c0 c1 s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (oa : OracleComp (unifSpec + G) aOut.denote)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B game q = true) m0)
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB game q = true) m1)
    (hG : AllGameQueries Q_in oa) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireRedR R (fun _ => oa) x) := by
  unfold wireRedR wireRed
  have hqi : R.init.queries (fun _ => 0) (fun _ => 0) = 0 := queries_zero R.init
  have hqf : R.finish.queries (fun _ => 0) (fun _ => 0) = 0 := queries_zero R.finish
  have hInitQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.init _ hQinit
  rw [hqi] at hInitQ
  refine (GuardedQueriesWithin.bind hInitQ (n₂ := 0) fun p hp => ?_).mono (by omega)
  have hloop := wireHandlerImpl_reach2_and_queries_zero A Q R game Q_in Reach2 qFuel m0 m1
    hRstep hQstep oa qFuel 0 0 m0 m1 p.2 (by omega) (by omega) (by omega) hQ hQ0 hQ1 hG
    (hRinit p hp)
  refine (GuardedQueriesWithin.bind hloop.1 (n₂ := 0) fun r hr => ?_).mono (by omega)
  obtain ⟨c0', c1', hc0', hc1', hsum', hR'⟩ := hloop.2 r hr
  have hFinQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.finish _
    (hQfin c0' c1' r.2 r.1 hc0' hc1' hsum' hR')
  rwa [hqf] at hFinQ

private theorem advGameBounded_to_kindBounds {S : Setup} {b : QueryBudget} {n : ℕ}
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa) :
    IsQueryBoundP oa (fun q => q.isRight = true) b.q_total ∧
    IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0) ∧
    IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1) ∧
    AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa := by
  refine ⟨hAdv.1, ?_, ?_, hAdv.2.2⟩
  · exact isQueryBoundP_mono_pred oa
      (fun q hq => by rcases q with _ | t <;> [cases hq; exact hq])
      (hAdv.2.1 0)
  · refine isQueryBoundP_mono_pred oa (fun q hq => ?_) (hAdv.2.1 1)
    rcases q with _ | t
    · cases hq
    · simp only [isGameKindNonzeroB, decide_eq_true_eq] at hq
      have hk1 := ((authGame_kind_Zero_or_One S t).2.mp hq).1
      simp [isGameKind, hk1]

set_option linter.style.haveILetI false in
/-- **`(q_cap, AuIntSide)`-parametric `KernelSim1` export (`auInt_kernel_of_side`)**: holds at BOTH
Regime A `w = 64, n = 2 ^ 20, q_cap = n` and Regime B `w = 192, n = 2 ^ 130, q_cap = 2 ^ 20`! -/
theorem auInt_kernel_of_side (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ n)
    (D : AuHmDynReachG S b Q_bare Q_short q_cap hSide)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit q_cap A.1.run) :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by have := hSide.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) (canonAuthHeadlineReds S b w n).int w b.q_total A.1.run () := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw0 : 0 < w := by omega
  let B_ws := pqPrfHmacWireSecW tightWidths
  let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec
  letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  rw [canonAuthHeadlineReds_of_ge64 S b hw64 n]
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  let nIO := authNIO n
  let R := canonAuHmR S b w hw0
  let F := canonAuthHeadlineFuels S b n
  let rc := canonAuHmNatRC S b hw64 n F
  let ws := (intWire (authGame S)).withBridge (wireBridgeT (auHmJ w hw0))
  have hws_game : ws.game = authGame S := rfl
  unfold KernelSim1 Link.KernelSim1Aux
  exact kernel_eq_phasesR_reach2 R w RAMMacros.none sEnc (auHmAns w hw0)
    (fun t => ((authGame S).encQ t).length ≤ q_cap)
    (compilePhase w (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) rc.init R.init)
    (compilePhase w (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) rc.step R.handle)
    (compilePhase w (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) rc.fin R.finish)
    (phaseFuel 35 rc.init R.init)
    (phaseFuel 35 rc.step R.handle)
    (phaseFuel 35 rc.fin R.finish)
    F.intKs ws
    (fun c0 c1 snap s => NatInv2Kind w sEnc (pqCanonHB w nIO) (auIntDeltaInit S b w hw0 n)
      (auIntDelta0 S b n) (auIntDelta1 S b n) c0 c1 (auIntHm S b n) R.σ snap s)
    D.Reach2 () b.q_total (authKindCounts b 0) (authKindCounts b 1)
    D.reachInit
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv => by
      rw [hws_game] at hk0 hk1 ⊢
      by_cases h0 : (authGame S).kind t = 0
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact D.reachStep0 (hk0 h0) hc1 hklt h0 ht hR v hv
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact D.reachStep1 hc0 (hk1 h0) hklt h0 ht hR v hv)
    (auInt_init_core hSide D ()).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv hR => by
      rw [hws_game] at hk0 hk1 ⊢
      exact (auInt_step_core hSide hq_cap D snap s t hc0 hc1 hklt hk0 hk1 ht hInv hR).1)
    (fun c0 c1 snap s bv hc0 hc1 hsum hInv hR =>
      (auInt_fin_core hSide D snap s bv hc0 hc1 hsum hInv hR).1)
    (fun _ => A.1.run)
    (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (implA (auHmJ w hw0) (auHmAns w hw0))
    (answersIn_implA (auHmAns w hw0))

/-- **`#20 PQ-AU-SIM-int` `KernelSim1` export (`auInt_kernel`)**: matches BOTH
`AuthCanonKernelSimG.int_kernel` (`PqCanonHeadline.lean:705`) AND
`AuthMkIntRes.authIntQC_of_kernelSim` (`hSim`) verbatim! -/
theorem auInt_kernel (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) (canonAuthHeadlineReds S b w n).int w b.q_total A.1.run () :=
  auInt_kernel_of_side S b (AuIntSide.of_unboundedAuthSide hs) le_rfl D A hFit

private theorem pqBaseSampFn_proof_irrel (w : ℕ) (hw₁ hw₂ : 0 < w) :
    pqBaseSampFn w hw₁ = pqBaseSampFn w hw₂ := by
  cases Subsingleton.elim hw₁ hw₂; rfl

private theorem canonDom1_congr {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {T : OracleSpec.{0, 0} ιT} {I : Iface pqAtomicSig T}
    {f₁ f₂ : SampFn I} (hf : f₁ = f₂)
    {Ans₁ Ans₂ : AnsPred I} (hA : Ans₁ = Ans₂)
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out}
    {oa : OracleComp (unifSpec + G) Bool} {x : rIn.denote}
    (h : CanonDom1 f₁ Ans₁ Q Rd oa x) :
    CanonDom1 f₂ Ans₂ Q Rd oa x := by
  subst hf; subst hA; exact h

private theorem canonDom1_of_eq_reSampR {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {T : OracleSpec.{0, 0} ιT} {I J : Iface pqAtomicSig T}
    (f : SampFn I) (hJ : J = reSampI I f)
    (Ans' : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (R : CostedReduction pqAtomicOps J G Cd rIn .unit .bool out)
    (hR : HEq R (reSampR f Rd))
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (AnsJ : AnsPred J) (hAJ : HEq AnsJ (Ans' : AnsPred (reSampI I f)))
    (QJ : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (hQJ : HEq QJ (Q_dom : ∀ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote → Prop))
    (hgw : GuardedQueriesWithin J AnsJ QJ (fun _ => 0) 0 (wireRedR R (fun _ => oa) x)) :
    CanonDom1 f Ans' Q_dom Rd oa x := by
  subst hJ; cases hR; cases hAJ; cases hQJ; exact ⟨hgw⟩

private theorem auHmJ_eq_reSampI (w : ℕ) (hw₁ hw₂ : 0 < w) :
    auHmJ w hw₁ = reSampI pqPrfHmacIface (pqBaseSampFn w hw₂) := by
  cases Subsingleton.elim hw₁ hw₂; rfl

private theorem canonAuHmR_heq_reSampR (S : Setup) (b : QueryBudget) (w : ℕ) (hw₁ hw₂ : 0 < w) :
    HEq (canonAuHmR S b w hw₁)
      (reSampR (pqBaseSampFn w hw₂) (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))) := by
  cases Subsingleton.elim hw₁ hw₂; rfl

private theorem ans_heq_auHmJ (w : ℕ) (hw₁ hw₂ : 0 < w) (Ans' : AnsPred pqPrfHmacIface) :
    HEq (Ans' : AnsPred (auHmJ w hw₁))
      (Ans' : AnsPred (reSampI pqPrfHmacIface (pqBaseSampFn w hw₂))) := by
  cases Subsingleton.elim hw₁ hw₂; rfl

private theorem qdom_heq_auHmJ (w : ℕ) (hw₁ hw₂ : 0 < w)
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop) :
    HEq (Q_dom : ∀ g : (auHmJ w hw₁).Tag, ((auHmJ w hw₁).dom g).denote → Prop)
      (Q_dom : ∀ g : (reSampI pqPrfHmacIface (pqBaseSampFn w hw₂)).Tag,
        ((reSampI pqPrfHmacIface (pqBaseSampFn w hw₂)).dom g).denote → Prop) := by
  cases Subsingleton.elim hw₁ hw₂; rfl

private theorem wireRedR_auHm_of_R (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (R : CostedReduction pqAtomicOps (auHmJ w hw0) (authSpec S) (authCodec S) .unit .unit .bool
      .bool)
    (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (hRinit : ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0) (wireEval R.init (.cons () .nil)),
      Reach2 0 0 v.2)
    (hRstep0 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap → Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
        (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 (c0 + 1) c1 v.2)
    (hRstep1 : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 ≤ authKindCounts b 0 → c1 < authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t ≠ 0 → ((authGame S).encQ t).length ≤ q_cap → Reach2 c0 c1 s →
      ∀ v ∈ gsupp (auHmJ w hw0) (auHmAns w hw0)
        (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach2 c0 (c1 + 1) v.2)
    (A₀ : AnsPred (auHmJ w hw0))
    (Q_dom₀ : ∀ g : (auHmJ w hw0).Tag, ((auHmJ w hw0).dom g).denote → Prop)
    (hInitQ : compQFit A₀ Q_dom₀ R.init (.cons () .nil))
    (hStepOn : ∀ {c0 c1 : ℕ} {s : R.σ.denote} {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap → Reach2 c0 c1 s →
      compQFit A₀ Q_dom₀ R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hStepK1 : ∀ (s : R.σ.denote) (t : AuthQuery S), (authGame S).kind t ≠ 0 →
      compQFit A₀ Q_dom₀ R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hFinQ : ∀ (s : R.σ.denote) (bv : Bool),
      compQFit A₀ Q_dom₀ R.finish (.cons s (.cons bv .nil)))
    (AnsJ : AnsPred (auHmJ w hw0))
    (hAns₀ : ∀ g x y, AnsJ g x y → A₀ g x y)
    (hAns : ∀ g x y, AnsJ g x y → auHmAns w hw0 g x y)
    (QJ : ∀ g : (auHmJ w hw0).Tag, ((auHmJ w hw0).dom g).denote → Prop)
    (hQdom : ∀ g x, Q_dom₀ g x → QJ g x)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true)
      (authKindCounts b 1))
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ q_cap) oa) :
    GuardedQueriesWithin (auHmJ w hw0) AnsJ QJ (fun _ => 0) 0 (wireRedR R (fun _ => oa) ()) :=
  wireRedR_queriesWithin_reach2 (I := auHmJ w hw0) AnsJ QJ R (authGame S)
    (fun t => ((authGame S).encQ t).length ≤ q_cap) Reach2 () b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => hRinit v
      (gsupp_mono_ans (I := auHmJ w hw0) hAns (wireEval R.init (.cons () .nil)) hv))
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv => by
      have hv' := gsupp_mono_ans (I := auHmJ w hw0) hAns
        (wireEval R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))) hv
      by_cases h0 : (authGame S).kind t = 0
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact hRstep0 (hk0 h0) hc1 hklt h0 ht hR v hv'
      · simp only [h0, ↓reduceIte, Nat.add_zero]
        exact hRstep1 hc0 (hk1 h0) hklt h0 ht hR v hv')
    (compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom R.init (.cons () .nil) hInitQ)
    (fun c0 c1 t s hklt hc0 hc1 hk0 _ ht hR =>
      compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom
        R.handle (.cons s (.cons ((authCodec S).qenc t) .nil))
        (by
          by_cases h0 : (authGame S).kind t = 0
          · exact hStepOn (hk0 h0) hc1 hklt h0 ht hR
          · exact hStepK1 s t h0))
    (fun _ _ s bv _ _ _ _ =>
      compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom R.finish (.cons s (.cons bv .nil))
        (hFinQ s bv))
    oa hQ hQ0 hQ1 hFit

/-- **Polymorphic `CanonDom1` on `canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)`** under
`AuIntSide` (no `n ≤ ramWireMax`!; bridges `auHmJ` and `reSampI` via `canonDom1_of_eq_reSampR` so
WHNF never unfolds `wireRedR` or `canonPrfHmacR`!). -/
theorem auInt_dom_of_bounds (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    {Q_bare Q_short : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (D : AuHmDynReachG S b Q_bare Q_short q_cap hSide)
    (A₀ : AnsPred (auHmJ w (by have := hSide.1.1; omega)))
    (Q_dom₀ : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ₀ : ∀ g x, isVarHmTag g = false → Q_dom₀ g x)
    (hStepOn : ∀ {c0 c1 : ℕ} {s : (canonAuHmR S b w (by have := hSide.1.1; omega)).σ.denote}
      {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ q_cap →
      D.Reach2 c0 c1 s →
      compQFit A₀ Q_dom₀
        (canonAuHmR S b w (by have := hSide.1.1; omega)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (Ans' : AnsPred pqPrfHmacIface)
    (hAns₀ : ∀ g x y, Ans' g x y → A₀ g x y)
    (hAns : ∀ g x y, Ans' g x y → auHmAns w (by have := hSide.1.1; omega) g x y)
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQdom : ∀ g x, Q_dom₀ g x → Q_dom g x)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true)
      (authKindCounts b 1))
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ q_cap) oa) :
    CanonDom1 (pqBaseSampFn w (by have := hSide.1.1; omega)) Ans' Q_dom
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) oa () :=
  canonDom1_of_eq_reSampR (pqBaseSampFn w (by have := hSide.1.1; omega))
    (auHmJ_eq_reSampI w (by have := hSide.1.1; omega) (by have := hSide.1.1; omega))
    Ans' Q_dom (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
    (canonAuHmR S b w (by have := hSide.1.1; omega))
    (canonAuHmR_heq_reSampR S b w (by have := hSide.1.1; omega) (by have := hSide.1.1; omega))
    oa () Ans'
    (ans_heq_auHmJ w (by have := hSide.1.1; omega) (by have := hSide.1.1; omega) Ans')
    Q_dom
    (qdom_heq_auHmJ w (by have := hSide.1.1; omega) (by have := hSide.1.1; omega) Q_dom)
    (@wireRedR_auHm_of_R S b w q_cap (by have := hSide.1.1; omega)
      (canonAuHmR S b w (by have := hSide.1.1; omega))
      D.Reach2 D.reachInit D.reachStep0 D.reachStep1 A₀ Q_dom₀
      (canonAuHmR_init_compQFit_of S b w (by have := hSide.1.1; omega) A₀ Q_dom₀ hQ₀
        (.cons () .nil))
      hStepOn
      (fun s t h0 => canonAuHmR_handle_kind1_compQFit_of S b w (by have := hSide.1.1; omega) A₀
        Q_dom₀ hQ₀ s t h0)
      (fun s bv => canonAuHmR_finish_compQFit_of S b w (by have := hSide.1.1; omega) A₀ Q_dom₀ hQ₀
        (.cons s (.cons bv .nil)))
      Ans' hAns₀ hAns Q_dom hQdom oa hQ hQ0 hQ1 hFit)

/-- **`#20 PQ-AU-SIM-int` `CanonDom1` export (`auInt_dom_hmDomShort`)**: matches
`AuthCanonKernelSimG.int_dom` (`PqCanonHeadline.lean:705`) verbatim! -/
theorem auInt_dom_hmDomShort (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run () := by
  let hSide := AuIntSide.of_unboundedAuthSide hs
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact canonDom1_congr (pqBaseSampFn_proof_irrel w (by have := hSide.1.1; omega)
      (by have := hs.1.1; omega)) rfl
    (auInt_dom_of_bounds S b hSide D
      (auHmAns w (by have := hSide.1.1; omega))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) authHmDomShort_of_not_var
      D.qShortStepOn
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (fun _ _ _ h => h) (fun _ _ _ h => h)
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ _ h => h)
      A.1.run hQ hQ0 hQ1 hFit)

set_option linter.style.haveILetI false in
private theorem primShortAns_to_auHmShortAns {w : ℕ} (hw : 0 < w)
    (g : pqPrfHmacIface.Tag) (x' : (pqPrfHmacIface.dom g).denote)
    (y : (pqPrfHmacIface.cod g).denote)
    (h : (∃ a : (primSpec + prfHmacSpec).Range ((pqPrfHmacWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
            ((pqPrfHmacWireSecW tightWidths).toQ g x') a ∧
          (pqPrfHmacWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap) g x' y) :
    auHmShortAns w hw g x' y := by
  letI := (auHmWS w hw).domCodec
  letI := (auHmWS w hw).pairCodec
  rcases h with ⟨⟨a, ha, rfl⟩, hn⟩
  exact ⟨(shortAnsAt_wireIso_iff (auHmWS w hw).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha, hn⟩

/-- **Polymorphic `#10` conjoined-guard `CanonDom1` export** for ANY `Q_dom` refined by
`AuHmShortDom` (e.g. `AuthMkIntRes.AuHmShortDom`). -/
theorem auInt_dom_shortDom_of (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (D : AuHmDynReach S b hs)
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQdom : ∀ g x, AuHmShortDom g x → Q_dom g x)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (fun g x' y =>
        (∃ a : (primSpec + prfHmacSpec).Range ((pqPrfHmacWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
            ((pqPrfHmacWireSecW tightWidths).toQ g x') a ∧
          (pqPrfHmacWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap) g x' y)
      Q_dom
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) oa () :=
  let hSide := AuIntSide.of_unboundedAuthSide hs
  let ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
  canonDom1_congr (pqBaseSampFn_proof_irrel w (by have := hSide.1.1; omega)
      (by have := hs.1.1; omega)) rfl
    (auInt_dom_of_bounds S b hSide D
      (auHmShortAns w (by have := hSide.1.1; omega)) AuHmShortDom auHmShortDom_of_not_var
      D.qShortStepOn_shortDom
      (fun g x' y =>
        (∃ a : (primSpec + prfHmacSpec).Range ((pqPrfHmacWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
            ((pqPrfHmacWireSecW tightWidths).toQ g x') a ∧
          (pqPrfHmacWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap) g x' y)
      (primShortAns_to_auHmShortAns (by have := hSide.1.1; omega))
      (fun _ _ _ h => h.2) Q_dom hQdom oa hQ hQ0 hQ1 hFit)

end SimExports

/-! ## §5. Regime A (`w = 64, n = 2 ^ 20, q = 2 ^ 24`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section RegimeWitnesses

/-- Concrete Regime A `QueryBudget` at **`q_total = 2 ^ 24`** (`q_ro = 2 ^ 22`, `q_on = 16`):
uniform `q_total * xOn` exceeds `2 ^ 64` by `> 61,000×`, while `UnboundedAuthSide`, `80×`
frame/serializer overhead slack, `canonSpace < 2 ^ 64`, `NatWidthAt 64`, `LayoutOK`,
`RedGenOK1HT`, `auInt_hp2Kind_add_fin_le_hm`, and per-kind `stepFuel` bounds ALL hold! -/
@[expose] def pqCanonWitnessBudgetA_q24 : QueryBudget :=
  { q_ro := 2 ^ 22
    q_roRoot := 0
    q_total := 2 ^ 24
    q_on := 16 }

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
