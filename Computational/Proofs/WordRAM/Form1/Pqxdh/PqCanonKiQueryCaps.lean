/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.StepSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHHandlerRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# `Res1ForAbstract.queryCaps` Closers for `KeyInd.sig` & `KeyInd.gdh` (`PqCanonKiQueryCaps`)

Untrusted proof module (`std3` axioms only). Discharges the answer-bounded
`restrictAnsAt pqChalAnsBudget` challenger query-cap obligations (`Res1ForAbstract.queryCaps` of
`UnboundedAssembly` under `advOK := KeyIndAdvOK S b`) from `KernelSim1` for the hoisted canonical
macro-free `KeyInd` reductions `canonKiSigR` and `canonKiGdhR` (`PQ-KI-RES-sig`, `PQ-KI-RES-gdh`):

1. **Generic `PrimBaseSpec + X` CPS `reSampR` query-bound preservation & `unifAssocBridge`
   `KernelSim1` transport (§1):**
   * `reSampR_eval_isQueryBoundP`: transports any coin-ignoring `IsQueryBoundP` bound from `R.eval`
     to `(reSampR f R).eval` whenever `∀ s x, f s x =ᵈ I.smp.samp s x` (via CPS induction +
     `OracleComp.support_eq_of_evalDistEq`).
   * `res1_assoc_queryCaps_of_kernelSim1_q`: generic 1-stage `Res1ForAbstract.queryCaps` closer over
     `primSpec + X` (`unifAssocBridge primSpec X`) from `KernelSim1` + `GuardedQueriesWithin` +
     DSL `.eval` query bounds (also directly reusable for `Auth.{sig, gdh, mk, int}`).
   * `keyIndNativeSigDdhAns_of_shortAnsAt`: **unconditional** `keyIndNativeSigDdhAns keyIndAnsCap`
     across all `pqAuthSigAndDdhIface` tags under `ShortAnsAt (primSpec + sigAndDdhSpec)
     pqChalAnsBudget` (`Q = fun _ _ => True`).
2. **Direct semantic `isSigChalQuery` bounds on `H.eval` (§2):**
   * `sigKeyInd1KeyKindAtomicProgH_sigBounded` and `fgKeyInd1KeyGapDhKindAtomicProgH_sigBounded`
     (`≤ 2 * min S.N_spk_tot S.N_recv` for every adversary `A`, without `primElimL`), via the
     `2 * bud` potential (`StepSigPot`).
3. **Direct semantic `isDdhChalQuery` bounds on `H.eval` under `BoundedAdv` (§3):**
   * `sigKeyInd1KeyKindAtomicProgH_ddhBounded` and `fgKeyInd1KeyGapDhKindAtomicProgH_ddhBounded`
     (`≤ gdhQueryBudget S b` under `BoundedAdv (KeyIndAdversary S) b`, without `primElimL`),
     combining the syntactic `4 * b.q_total ^ 2` bound with the monotone bilinear shadow potential
     `shadowDdhPhi |fgL| |fgSess| r_rem s_rem`.
4. **Closed `queryCaps` theorems & satisfiability witnesses at `w = 64` and `w = 192, n = 2 ^ 130`
   (§4):**
   * `ki_sig_queryCaps_of_kernelSim1` and `ki_gdh_queryCaps_of_kernelSim1`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRAMTransducer RAMMacros RAMWidthOK
  RAMWordWindow ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  instBitCodecList natToBits ramWireMax restrictAnsAt specAnsAt)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_uint8_length)
open _root_.MainSecurity.RAMBound (unifAssocBridge)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops PB Sig Ty
  TwoStageCostedReduction Var anyML anyML_queryBound consumeFirstML consumeFirstML_queryBound findML
  findML_queryBound foldML foldML_queryBound handlerImpl isGameQuery iterM iterM_queryBound mapML
  mapML_queryBound onGame pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface take_mul_le)
open _root_.SignalPqxdh (BoundedAdv Bytes KeyIndAdversary KeyIndQuery KeyIndResponse PrimBaseSpec
  PrimQuery QueryBounded QueryBudget Setup SetupFits32 activeIdCount activeOpkCount activeSendCount
  activeSendOpkCount activeSpkCount isDdhChalQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndRoQuery isKeyIndSendQuery isPrimQuery isSigChalQuery keyIndSpec primQueryBudget primSpec
  sigAndDdhSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps)
open _root_.SignalPqxdh.Security (authPrimIfacePrimQueryWeight chalIfaceDdhQueryWeight
  chalIfacePrimQueryWeight chalIfaceSigQueryWeight gdhPrimQueryBudget gdhQueryBudget
  keyIndKindCounts keyIndQueryKind primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.FgGapDh (GdhSimSpec)
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit ramWireMin
  shcrWire sigWire)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Env.get_succ' Env.get_zero' Ext
  Ext.refl_wk' Ext.step_wk' PT accQTy anyMV bernoulliRatioGdhC bindV buMk
  bundleP8C caseOptV caseSumV checkProvHC chooseArm2C chooseInitRandHC chooseRespRandHC
  computeOptPosInitC computePosC corruptB ddhQ eCaseOpt eFind eMap emptySimE emptyStE encEC encKEM
  entryMatchesC eqB feDk feMk findHonestHC findMV findMapStepC finishAcceptGdhHC fgPatchEntryTy
  fgPosTy gPrim gdhStateTy genOpkGdh2B genSpkGdh2B honestPeerHC initDh1CandHC initQTy isGameOpkHC
  isGameSpkHC isSomeE keyIndRespTy keyIndStateTy koskBundleOkPowsHC koskSenderOkPowsHC letV
  liftGdhToSigDdh litB logFindC lookupSpkSkHC mkSecretPosC nat2Eq natEq paMk paMode paOpkMode
  paSpkIdx paU paUp paV pa2Mk partnerHC peIkAPk qIsCanonical qKemDecaps qKemEncaps qKemKeyGen
  qPow8 qSigDdhSign qSigSign qSigVerify qX25519 qX25519Base rBundle rNone registerGdhB
  resolveSigPkHC respDh1CandC revealB revealSpkB s1Base s1Budget s1Fg s1Forgery s1Mk s1Pk s1Prim
  s1Target s1Upd sBool sBytes32 sDrKey96 sIndex sRandom64 sbMk sbPqspkPk sbSpkPk sig1KeyStTy
  sig1KeyTargetGenSpkB simTy slice32 smBase smFgL smLog smMk smPows smRaw smUpd spkPowsC stMk
  stOpks stPrin stResps stSess stSpks stUpd testB u32OfNat v wrapBase2 wrapSim2)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (bindV_queries caseOptV_queries
  computeOptPosInitC_chal computePosC_chal ddhQ_queries_wDdhGdh entryMatchesC_chal findMV_queries
  foldMV_queries gPrim_queries_wDdhGdh letV_queries mapMV_queries mkSecretPosC_chal wDdhGdh wsZero)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhComp_eval
  liftGdhComp_queries_ddh liftGdhComp_queries_sig liftGdhToSign_bind liftGdhToSign_pure
  mem_support_liftGdhToSign sigChalQ_dsl)
open Computational.Proofs.SignalPqxdh.AtomicLift (TagLift compRename embedEnv embedTy embedVal
  exprRename finSidToNatExpr mapComp mapComp_eval mapComp_queries_le mapExpr projVal
  embedVal_projVal samplerZeroQueryWeight_eq tlSigDdhKeyInd tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_sigW)
open Computational.Proofs.ReductionDsl.StepSim (isQueryBoundP_or_add)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (S1ARS activeSigBudget
  fgActiveTotalIndexCount gdh1KeyActiveStateTy genOpkActiveGdhB genSpk1KeyActiveGdhB
  genSpkGdhActiveB initPrin1KeyActiveGdhB optNatMatchesE saInner saTP sig1KeyActiveInitPrinB
  sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdh1KeyKindBaseInit gdh1KeyKindInitC gdhKindGenOpkLeg gdhKindGenSpkLeg gdhKindInitPrinLeg
  gdhKindRoArm gdhWrapDelegNoFgLeg initParams1KeyKindC liftSigDdhNoFgArm liftSigDdhSessArm
  sig1KeyActiveKindStTy sig1KeyKindBaseFinish sig1KeyKindBaseFinish_unsupported sig1KeyKindBaseInit
  sig1KeyKindBaseInit_unsupported sig1KeyKindFinishC sig1KeyKindInitC sigGetFgAtomicE
  sigHasForgeryAtomicE sigKindGenSpkLeg sigKindInitPrinLeg sigKindRoArm sigSetFgAtomicE
  sigWrapGdh2NoFgLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (extract1KeyActiveHC fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindFinishCH gdh1KeyKindHandleCH
   gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindGenSpkLegH gdhKindInitiateSessLegH
   genSpk1KeyActiveGdhBH genSpkGdh2BH genSpkGdhActiveBH shcrKeyInd1KeyKindAtomicProgH
   sig1KeyKindHandleCH sig1KeyTargetGenSpkBH sigKeyInd1KeyKindAtomicProgH
   sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH sigKindGenSpkLegH sigKindInitiateSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
  (shcrKeyInd1KeyKindAtomicProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
  (compRename_queries' dispatchKeyIndQ_queries_le' sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
  (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlEmptyE avlInsertAtPathC avlSearchB192C dfltB192E dfltDrKeyE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
  (avlInsertAtPathC_queries avlSearchB192C_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE atomicRNoneE dispatchKeyIndQ emptyVarRen finPairToNatE finTripleToNatE
   initPayToNatE ren1 runAt2 runAt3 runAt4)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase
  (dispatchKeyIndQ_eval runAt2_eval runAt3_eval runAt4_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (KeyIndKFuels dfltFgRoValE emptyFgShadowE fgPatchShadowC fgSessCtrTy fgSessScanC fgSessScanPackC
   fgShadowAtomicTy gdhLift1Key keyIndKFuelsOfBudget liftGdhAtomic parsedMissRespSimE
   rawMissRespSimE roHitRespSimE roLenEqE roNotPrefixE roParsedPostPosShadowAtomicC
   roParsedPrePos160C roParsedPrePos192C roParsedShadowAtomicC roPosPackTy
   roRawFallbackShadowAtomicC runAt1 sampleDrKey96LiftC seqFgEntryDkE seqFgEntryTy sessScanMinPredC
   simShadowAtomicTy wkSndVar)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
  (acceptNoOpkGdhShadowBH acceptOpkGdh2ShadowBH acceptOpkGdhCoreShadowBH extractMode0KCH
   gdhFinishKH initiateGdh2ShadowBH initiateGdhActiveShadowInnerBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRoFrame
  (runAt1_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine
  (corruptB_unsup gdhKindAcceptNoOpkSessLegH_unsup gdhKindAcceptOpkSessLegH_unsup
   gdhKindGenOpkLeg_unsup gdhKindGenSpkLegH_unsup gdhKindInitPrinLeg_unsup
   gdhKindInitiateSessLegH_unsup gdhWrapDelegNoFgLeg_unsup liftBase_queries_hr noFgArm_eval
   registerGdhB_unsup revealB_unsup revealSpkB_unsup sessArm_eval testB_unsup wrapBase2_unsup
   wrapSim2_unsup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHHandlerRefine
  (genOpkGdh2B_unsup liftGdhToSigDdh_unsup sigKindAcceptNoOpkSessLegH_unsup
   sigKindAcceptOpkSessLegH_unsup sigKindGenSpkLegH_unsup sigKindInitPrinLeg_unsup
   sigKindInitiateSessLegH_unsup sigWrapGdh2NoFgLeg_unsup)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (simulateQ_wireRedR wireRedR)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin WireQueriesWithin
  run_eq_of_implA_q)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso simulateQ_evalKernel_transport)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge
  pqAuthSigDdhToQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded
  Form1KeyIndForAbstract GdhInHonest KeyIndAdvOK ShcrIn₁Honest ShcrIn₂Honest SigInHonest
  UnboundedSide gdhChalPreds isGameKind isQueryBoundP_mono_pred keyIndNIO liftChalPred
  pqChalAnsBudget pqPrimAnsBudget pqxdhRAMTimeMin sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthR2 pqSigDdhToAuthR
  pqSigDdhToAuthR_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2 WireCompat pqBaseSampFn
  pqBaseSampFn_deq pqPrimToAuthR2_totalQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthPTag canonAuthPrimC canonAuthPrimC_queries canonAuthPrimR2 canonAuthSigDdhC_eval
  canonAuthSigDdhQuery canonAuthSigDdhR mapQueryComp mapQueryRed pqAuthPrimWireSecW
  pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncQuery
  canonKiTruncR truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndChainHonestHypsT
  KeyIndQueryCapHypsT KeyIndSimHoleHypsT canonKeyIndHeadlineRedsT canonKeyIndHeadlineRedsT_shcr_eq
  form1KeyIndForAbstract_35_of_leavesT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonWitnessBudgetA
  pqCanonWitnessBudgetB pqCanonWitnessSetup pqCanonWitnessSetup_fits32)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  reSampR_canonAuthSigDdhR_eval sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded_gdh
  clampFixedBounded_sig clampIn1 clampIn1_eval clampIn2 pqSigDdhToAuthR_clampIn1
  redQueriesIn_clampIn1 totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q answersInSInvQ_of_imp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  keyIndNativeSigDdhAns pqAuthSigDdh_tight_wireCompat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped clampBudget
  keyIndAdvOK_of_clampBudget keyIndBudgetClamped_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (keyIndNativePrimAns_of_shortAnsAt
  res2_prim_queryCaps_of_kernelSim2Q isQueryBoundP_query_zero isQueryBoundP_query_one liftStateless simulateQ_run_liftStateless simulateQ_run'_liftStateless liftStateless_comp restrictAnsAt_eq_restrictAssoc_comp isQueryBoundP_simulateQ_restrictAssoc kernelSim2Q_true_of_kernelSim2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1QueryCap Arm2QueryCap KeyIndChainHonestHyps KeyIndQueryCapHyps KeyIndSimHoleHyps canonKeyIndHeadlineReds)

/-! ## 1. CPS `reSampR` query-bound preservation & `unifAssocBridge` `KernelSim1` transport -/

section RestrictAssocTransport

theorem simulateQ_coin_bind_isQueryBoundP_iff {ιX : Type} {X : OracleSpec ιX}
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    {α β : Type} (p : ProbComp α) (k : α → OracleComp (PrimBaseSpec + X) β) (M : ℕ) :
    ((simulateQ (fun u =>
        (query (spec := PrimBaseSpec + X) (.inl (.inl u)) :
          OracleComp (PrimBaseSpec + X) (unifSpec.Range u))) p >>= k).IsQueryBoundP P M) ↔
      ∀ a ∈ support p, (k a).IsQueryBoundP P M := by
  induction p using OracleComp.inductionOn generalizing M with
  | pure a => simp
  | query_bind u mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, bind_assoc]
    change (liftM ((PrimBaseSpec + X).query (.inl (.inl u))) >>= fun r =>
      simulateQ (fun n =>
          (query (spec := PrimBaseSpec + X) (.inl (.inl n)) :
            OracleComp (PrimBaseSpec + X) (unifSpec.Range n)))
        (mx r) >>= k).IsQueryBoundP P M ↔ _
    rw [isQueryBoundP_query_bind_iff]
    simp only [hP0 u, not_false_eq_true, true_or, ↓reduceIte, true_and]
    constructor
    · intro h a ha
      rw [mem_support_bind_iff] at ha
      obtain ⟨r, -, hr⟩ := ha
      exact (ih r M).mp (h r) a hr
    · intro h r
      refine (ih r M).mpr fun a ha => h a ?_
      rw [mem_support_bind_iff]
      exact ⟨r, by simp, ha⟩

private theorem iterM_bind_isQueryBoundP {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α β : Type}
    (f₁ f₂ : α → OracleComp T α)
    (hf : ∀ a {γ : Type} (k₁ k₂ : α → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (n : ℕ) (a : α) (k₁ k₂ : α → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (iterM f₂ n a >>= k₂).IsQueryBoundP P M → (iterM f₁ n a >>= k₁).IsQueryBoundP P M
  | 0, a, k₁, k₂, hk, M, h => by
      simp only [iterM, pure_bind] at h ⊢
      exact hk a M h
  | n + 1, a, k₁, k₂, hk, M, h => by
      simp only [iterM, bind_assoc] at h ⊢
      exact hf a _ _ (fun b N => iterM_bind_isQueryBoundP P f₁ f₂ hf n b k₁ k₂ hk N) M h

private theorem findML_bind_isQueryBoundP {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α β : Type}
    (f₁ f₂ : α → OracleComp T Bool)
    (hf : ∀ a {γ : Type} (k₁ k₂ : Bool → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (k₁ k₂ : Option α → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (findML f₂ l >>= k₂).IsQueryBoundP P M → (findML f₁ l >>= k₁).IsQueryBoundP P M
  | [], k₁, k₂, hk, M, h => by
      simp only [findML, pure_bind] at h ⊢
      exact hk none M h
  | x :: xs, k₁, k₂, hk, M, h => by
      simp only [findML, bind_assoc] at h ⊢
      refine hf x _ _ (fun b N hb => ?_) M h
      cases b
      · simpa using findML_bind_isQueryBoundP P f₁ f₂ hf xs k₁ k₂ hk N (by simpa using hb)
      · simp only [↓reduceIte, pure_bind] at hb ⊢
        exact hk (some x) N hb

private theorem anyML_bind_isQueryBoundP {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α β : Type}
    (f₁ f₂ : α → OracleComp T Bool)
    (hf : ∀ a {γ : Type} (k₁ k₂ : Bool → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (k₁ k₂ : Bool → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (anyML f₂ l >>= k₂).IsQueryBoundP P M → (anyML f₁ l >>= k₁).IsQueryBoundP P M
  | [], k₁, k₂, hk, M, h => by
      simp only [anyML, pure_bind] at h ⊢
      exact hk false M h
  | x :: xs, k₁, k₂, hk, M, h => by
      simp only [anyML, bind_assoc] at h ⊢
      refine hf x _ _ (fun b N hb => ?_) M h
      cases b
      · simpa using anyML_bind_isQueryBoundP P f₁ f₂ hf xs k₁ k₂ hk N (by simpa using hb)
      · simp only [↓reduceIte, pure_bind] at hb ⊢
        exact hk true N hb

private theorem mapML_bind_isQueryBoundP {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α δ β : Type}
    (f₁ f₂ : α → OracleComp T δ)
    (hf : ∀ a {γ : Type} (k₁ k₂ : δ → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (k₁ k₂ : List δ → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (mapML f₂ l >>= k₂).IsQueryBoundP P M → (mapML f₁ l >>= k₁).IsQueryBoundP P M
  | [], k₁, k₂, hk, M, h => by
      simp only [mapML, pure_bind] at h ⊢
      exact hk [] M h
  | x :: xs, k₁, k₂, hk, M, h => by
      simp only [mapML, bind_assoc] at h ⊢
      exact hf x _ _ (fun y N hy =>
        mapML_bind_isQueryBoundP P f₁ f₂ hf xs
          (fun ys => k₁ (y :: ys)) (fun ys => k₂ (y :: ys))
          (fun ys K => hk (y :: ys) K) N (by simpa [bind_assoc] using hy)) M h

private theorem consumeFirstML_bind_isQueryBoundP {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α β : Type}
    (f₁ f₂ : α → OracleComp T Bool) (mark : α → α)
    (hf : ∀ a {γ : Type} (k₁ k₂ : Bool → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a >>= k₂).IsQueryBoundP P M → (f₁ a >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (k₁ k₂ : Bool × List α → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (consumeFirstML f₂ mark l >>= k₂).IsQueryBoundP P M →
        (consumeFirstML f₁ mark l >>= k₁).IsQueryBoundP P M
  | [], k₁, k₂, hk, M, h => by
      simp only [consumeFirstML, pure_bind] at h ⊢
      exact hk (false, []) M h
  | x :: xs, k₁, k₂, hk, M, h => by
      simp only [consumeFirstML, bind_assoc] at h ⊢
      refine hf x _ _ (fun b N hb => ?_) M h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at hb ⊢
        exact consumeFirstML_bind_isQueryBoundP P f₁ f₂ mark hf xs
          (fun r => k₁ (r.1, x :: r.2)) (fun r => k₂ (r.1, x :: r.2))
          (fun r K => hk (r.1, x :: r.2) K) N hb
      · simp only [↓reduceIte, pure_bind] at hb ⊢
        exact hk (true, mark x :: xs) N hb

private theorem foldML_bind_isQueryBoundP {ι : Type} {T : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] {α δ β : Type}
    (f₁ f₂ : α → δ → OracleComp T δ)
    (hf : ∀ a acc {γ : Type} (k₁ k₂ : δ → OracleComp T γ),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (f₂ a acc >>= k₂).IsQueryBoundP P M → (f₁ a acc >>= k₁).IsQueryBoundP P M) :
    ∀ (l : List α) (z : δ) (k₁ k₂ : δ → OracleComp T β),
      (∀ x N, (k₂ x).IsQueryBoundP P N → (k₁ x).IsQueryBoundP P N) →
      ∀ M, (foldML f₂ z l >>= k₂).IsQueryBoundP P M → (foldML f₁ z l >>= k₁).IsQueryBoundP P M
  | [], z, k₁, k₂, hk, M, h => by
      simp only [foldML, pure_bind] at h ⊢
      exact hk z M h
  | x :: xs, z, k₁, k₂, hk, M, h => by
      simp only [foldML, bind_assoc] at h ⊢
      exact hf x z _ _ (fun z' N => foldML_bind_isQueryBoundP P f₁ f₂ hf xs z' k₁ k₂ hk N) M h

abbrev QBLe {ι : Type} {T : OracleSpec ι} (P : ι → Prop) [DecidablePred P] {α : Type}
    (m₁ m₂ : OracleComp T α) : Prop :=
  ∀ {β : Type} (k₁ k₂ : α → OracleComp T β),
    (∀ a N, (k₂ a).IsQueryBoundP P N → (k₁ a).IsQueryBoundP P N) →
    ∀ M, (m₂ >>= k₂).IsQueryBoundP P M → (m₁ >>= k₁).IsQueryBoundP P M

private theorem queriesIn_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c d | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      ⟨queriesIn_true c, queriesIn_true d⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true b

structure CompStructTrans {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I₁ I₂ : Iface S T) where
  tr : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I₁ Γ t → Comp O I₂ Γ t
  ret : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), tr (.ret e) = .ret e
  bind : ∀ {Γ : List (Ty S)} {a b : Ty S} (c : Comp O I₁ Γ a) (d : Comp O I₁ (a :: Γ) b),
    tr (.bind c d) = .bind (tr c) (tr d)
  ite : ∀ {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I₁ Γ t),
    tr (.ite b c d) = .ite b (tr c) (tr d)
  caseOpt : ∀ {Γ : List (Ty S)} {a t : Ty S} (e : Expr O Γ (.opt a))
    (n : Comp O I₁ Γ t) (s : Comp O I₁ (a :: Γ) t), tr (.caseOpt e n s) = .caseOpt e (tr n) (tr s)
  caseSum : ∀ {Γ : List (Ty S)} {a b t : Ty S} (e : Expr O Γ (.sum a b))
    (l : Comp O I₁ (a :: Γ) t) (r : Comp O I₁ (b :: Γ) t), tr (.caseSum e l r) = .caseSum e (tr l) (tr r)
  iter : ∀ {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t) (body : Comp O I₁ (t :: Γ) t),
    tr (.iter n e body) = .iter n e (tr body)
  findM : ∀ {Γ : List (Ty S)} {a : Ty S} (K : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I₁ (a :: Γ) .bool),
    tr (.findM K l p) = .findM K l (tr p)
  anyM : ∀ {Γ : List (Ty S)} {a : Ty S} (K : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I₁ (a :: Γ) .bool),
    tr (.anyM K l p) = .anyM K l (tr p)
  mapM : ∀ {Γ : List (Ty S)} {a b : Ty S} (K : ℕ) (l : Expr O Γ (.list a)) (g : Comp O I₁ (a :: Γ) b),
    tr (.mapM K l g) = .mapM K l (tr g)
  consumeFirstM : ∀ {Γ : List (Ty S)} {a : Ty S} (K : ℕ) (l : Expr O Γ (.list a))
    (p : Comp O I₁ (a :: Γ) .bool) (mk : Expr O (a :: Γ) a),
    tr (.consumeFirstM K l p mk) = .consumeFirstM K l (tr p) mk
  foldM : ∀ {Γ : List (Ty S)} {a b : Ty S} (K : ℕ) (l : Expr O Γ (.list a)) (z : Expr O Γ b)
    (g : Comp O I₁ (a :: b :: Γ) b),
    tr (.foldM K l z g) = .foldM K l z (tr g)

theorem compTrans_qble {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I₁ I₂ : Iface S T} (P : ι → Prop) [DecidablePred P] (U : I₁.Tag → Prop)
    (M : CompStructTrans (O := O) I₁ I₂)
    (hS : ∀ {Γ : List (Ty S)} (s : I₁.smp.Samp) (e : Expr O Γ (I₁.smp.sDom s)) (ρ : Env Γ),
      QBLe P ((M.tr (.sample s e)).eval ρ) ((Comp.sample (I := I₁) s e).eval ρ))
    (hQ : ∀ {Γ : List (Ty S)} (g : I₁.Tag) (e : Expr O Γ (I₁.dom g)),
      U g → ∀ (ρ : Env Γ), QBLe P ((M.tr (.query g e)).eval ρ) ((Comp.query (I := I₁) g e).eval ρ)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I₁ Γ t), QueriesIn U c → ∀ (ρ : Env Γ),
      QBLe P ((M.tr c).eval ρ) (c.eval ρ)
  | _, _, .ret e, _, ρ, _, _, _, hk, _, h => by
      rw [M.ret]; simp only [Comp.eval, pure_bind] at h ⊢; exact hk (e.eval ρ) _ h
  | _, _, .bind c d, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.bind]; simp only [Comp.eval, bind_assoc] at h ⊢
      exact compTrans_qble P U M hS hQ c hU.1 ρ _ _ (fun x _ => compTrans_qble P U M hS hQ d hU.2 (.cons x ρ) k₁ k₂ hk _) _ h
  | _, _, .ite b c d, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.ite]; simp only [Comp.eval] at h ⊢; split_ifs with hb
      · simp only [hb, ↓reduceIte] at h; exact compTrans_qble P U M hS hQ c hU.1 ρ k₁ k₂ hk _ h
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h; exact compTrans_qble P U M hS hQ d hU.2 ρ k₁ k₂ hk _ h
  | _, _, .caseOpt e n s, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.caseOpt]; simp only [Comp.eval] at h ⊢
      rcases he : e.eval ρ with _ | v <;> rw [he] at h
      · exact compTrans_qble P U M hS hQ n hU.1 ρ k₁ k₂ hk _ h
      · exact compTrans_qble P U M hS hQ s hU.2 (.cons v ρ) k₁ k₂ hk _ h
  | _, _, .caseSum e l r, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.caseSum]; simp only [Comp.eval] at h ⊢
      rcases he : e.eval ρ with vl | vr <;> rw [he] at h
      · exact compTrans_qble P U M hS hQ l hU.1 (.cons vl ρ) k₁ k₂ hk _ h
      · exact compTrans_qble P U M hS hQ r hU.2 (.cons vr ρ) k₁ k₂ hk _ h
  | _, _, .sample s e, _, ρ, _, k₁, k₂, hk, M, h => hS s e ρ k₁ k₂ hk M h
  | _, _, .query g e, hU, ρ, _, k₁, k₂, hk, M, h => hQ g e hU ρ k₁ k₂ hk M h
  | _, _, .iter n e body, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.iter]; simp only [Comp.eval] at h ⊢
      exact iterM_bind_isQueryBoundP P _ _ (fun a _ => compTrans_qble P U M hS hQ body hU (.cons a ρ)) n (e.eval ρ) k₁ k₂ hk _ h
  | _, _, .findM K l p, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.findM]; simp only [Comp.eval] at h ⊢
      exact findML_bind_isQueryBoundP P _ _ (fun a _ => compTrans_qble P U M hS hQ p hU (.cons a ρ)) ((l.eval ρ).take K) k₁ k₂ hk _ h
  | _, _, .anyM K l p, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.anyM]; simp only [Comp.eval] at h ⊢
      exact anyML_bind_isQueryBoundP P _ _ (fun a _ => compTrans_qble P U M hS hQ p hU (.cons a ρ)) ((l.eval ρ).take K) k₁ k₂ hk _ h
  | _, _, .mapM K l g, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.mapM]; simp only [Comp.eval] at h ⊢
      exact mapML_bind_isQueryBoundP P _ _ (fun a _ => compTrans_qble P U M hS hQ g hU (.cons a ρ)) ((l.eval ρ).take K) k₁ k₂ hk _ h
  | _, _, .consumeFirstM K l p mk, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.consumeFirstM]; simp only [Comp.eval] at h ⊢
      exact consumeFirstML_bind_isQueryBoundP P _ _ (fun a => mk.eval (.cons a ρ))
        (fun a _ => compTrans_qble P U M hS hQ p hU (.cons a ρ)) ((l.eval ρ).take K) k₁ k₂ hk _ h
  | _, _, .foldM K l z g, hU, ρ, _, k₁, k₂, hk, _, h => by
      rw [M.foldM]; simp only [Comp.eval] at h ⊢
      exact foldML_bind_isQueryBoundP P _ _ (fun a acc _ => compTrans_qble P U M hS hQ g hU (.cons a (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ) k₁ k₂ hk _ h

private theorem handlerTrans_qble {S : Sig} {O : Ops S} {ιX : Type} {X : OracleSpec ιX}
    {I₁ I₂ : Iface S (PrimBaseSpec + X)} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    (hcoin₁ : ∀ u, I₁.fwdU u = (query (spec := PrimBaseSpec + X) (.inl (.inl u)) : OracleComp (PrimBaseSpec + X) (unifSpec.Range u)))
    (hcoin₂ : ∀ u, I₂.fwdU u = (query (spec := PrimBaseSpec + X) (.inl (.inl u)) : OracleComp (PrimBaseSpec + X) (unifSpec.Range u)))
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    {σ : Ty S} (hnd₁ : Comp O I₁ [σ, C.Q] (.prod C.R σ)) (hnd₂ : Comp O I₂ [σ, C.Q] (.prod C.R σ))
    (hHnd : ∀ ρ, QBLe P (hnd₂.eval ρ) (hnd₁.eval ρ))
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (s : σ.denote), QBLe P ((simulateQ (handlerImpl (I := I₂) (C := C) hnd₂) oa).run s)
      ((simulateQ (handlerImpl (I := I₁) (C := C) hnd₁) oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro s _ k₁ k₂ hk M h
      simp only [simulateQ_pure, StateT.run_pure, pure_bind] at h ⊢; exact hk (a, s) M h
  | query_bind q mx ih =>
      intro s _ k₁ k₂ hk M h
      rw [run_simulateQ_stateT_query_bind, bind_assoc] at h ⊢
      rcases q with u | t
      · have hL : ∀ {I : Iface S (PrimBaseSpec + X)} (hc : I.fwdU u = (query (spec := PrimBaseSpec + X) (.inl (.inl u)) : OracleComp (PrimBaseSpec + X) _))
            (hnd : Comp O I [σ, C.Q] (.prod C.R σ)),
            ((handlerImpl (I := I) (C := C) hnd) (.inl u)).run s =
              (fun r => (r, s)) <$> (liftM ((PrimBaseSpec + X).query (.inl (.inl u))) : OracleComp (PrimBaseSpec + X) (unifSpec.Range u)) := by
          intro I hc hnd; change (StateT.lift (I.fwdU u)).run s = _; rw [hc, StateT.run_lift]; simp [map_eq_bind_pure_comp]
        rw [hL (hcoin₁ u) hnd₁, bind_map_left, isQueryBoundP_query_bind_iff] at h
        rw [hL (hcoin₂ u) hnd₂, bind_map_left, isQueryBoundP_query_bind_iff]
        simp only [hP0 u, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
        exact fun r => ih r s k₁ k₂ hk M (h r)
      · dsimp only [handlerImpl, StateT.run, StateT.mk] at h ⊢
        simp only [bind_assoc, pure_bind] at h ⊢
        exact hHnd (.cons s (.cons (C.qenc t) .nil)) _ _ (fun p N => ih (C.rdec t p.1) p.2 k₁ k₂ hk N) M h

theorem redTrans_eval_isQueryBoundP {S : Sig} {O : Ops S} {ιX : Type} {X : OracleSpec ιX}
    {I₁ I₂ : Iface S (PrimBaseSpec + X)} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (hcoin₁ : ∀ u, I₁.fwdU u = (query (spec := PrimBaseSpec + X) (.inl (.inl u)) : OracleComp (PrimBaseSpec + X) (unifSpec.Range u)))
    (hcoin₂ : ∀ u, I₂.fwdU u = (query (spec := PrimBaseSpec + X) (.inl (.inl u)) : OracleComp (PrimBaseSpec + X) (unifSpec.Range u)))
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (R₁ : CostedReduction O I₁ G C rIn aIn aOut out)
    (init₂ : Comp O I₂ [rIn] (.prod aIn R₁.σ))
    (handle₂ : Comp O I₂ [R₁.σ, C.Q] (.prod C.R R₁.σ))
    (finish₂ : Comp O I₂ [R₁.σ, aOut] out)
    (hInit : ∀ ρ, QBLe P (init₂.eval ρ) (R₁.init.eval ρ))
    (hHandle : ∀ ρ, QBLe P (handle₂.eval ρ) (R₁.handle.eval ρ))
    (hFinish : ∀ ρ, QBLe P (finish₂.eval ρ) (R₁.finish.eval ρ))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hR : (R₁.eval Adv x).IsQueryBoundP P M) :
    ((⟨R₁.σ, init₂, handle₂, finish₂⟩ : CostedReduction O I₂ G C rIn aIn aOut out).eval Adv x).IsQueryBoundP P M := by
  unfold CostedReduction.eval CostedReduction.impl at hR ⊢; dsimp only at hR ⊢
  rw [← bind_pure (_ >>= _)]; rw [← bind_pure (_ >>= _)] at hR
  simp only [bind_assoc] at hR ⊢
  exact hInit (.cons x .nil) _ _
    (fun p N => handlerTrans_qble hcoin₁ hcoin₂ P hP0 _ _ hHandle (Adv p.1) p.2 _ _
      (fun q K => hFinish (.cons q.2 (.cons q.1 .nil)) pure pure (fun _ _ hz => hz) K) N) M hR

/-- **Exact `IsQueryBoundP` preservation under `reSampR`** for any coin-ignoring predicate `P` when
`∀ s x, f s x =ᵈ I.smp.samp s x`. -/
theorem reSampR_eval_isQueryBoundP {S : Sig} {O : Ops S} {ιX : Type} {X : OracleSpec ιX}
    {I : Iface S (PrimBaseSpec + X)} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    {rIn aIn aOut out : Ty S} (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hcoin : ∀ u, I.fwdU u =
      (query (spec := PrimBaseSpec + X) (.inl (.inl u)) :
        OracleComp (PrimBaseSpec + X) (unifSpec.Range u)))
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (R : CostedReduction O I G C rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hR : (R.eval Adv x).IsQueryBoundP P M) :
    ((reSampR f R).eval Adv x).IsQueryBoundP P M := by
  let tr : CompStructTrans (O := O) I (reSampI I f) :=
    ⟨reSampC f, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hQ : ∀ {Γ t} (c : Comp O I Γ t) ρ, QBLe P ((reSampC f c).eval ρ) (c.eval ρ) :=
    fun c ρ => compTrans_qble P (fun _ => True) tr
      (fun s e ρ _ k₁ k₂ hk M h => by
        have hfwd : I.fwdU = fun u => (query (spec := PrimBaseSpec + X) (.inl (.inl u)) : OracleComp (PrimBaseSpec + X) (unifSpec.Range u)) := funext hcoin
        change (simulateQ I.fwdU (I.smp.samp s (e.eval ρ)) >>= k₂).IsQueryBoundP P M at h
        change (simulateQ (reSampI I f).fwdU (f s (e.eval ρ)) >>= k₁).IsQueryBoundP P M
        have hfwd' : (reSampI I f).fwdU = fun u => (query (spec := PrimBaseSpec + X) (.inl (.inl u)) : OracleComp (PrimBaseSpec + X) (unifSpec.Range u)) := funext hcoin
        rw [hfwd, simulateQ_coin_bind_isQueryBoundP_iff P hP0] at h
        rw [hfwd', simulateQ_coin_bind_isQueryBoundP_iff P hP0]
        intro a ha; rw [OracleComp.support_eq_of_evalDistEq (hf s (e.eval ρ))] at ha; exact hk a M (h a ha))
      (fun g e _ ρ _ k₁ k₂ hk M h => by
        change ((I.dec g (e.eval ρ) <$> (liftM ((PrimBaseSpec + X).query (I.enc g (e.eval ρ))) : OracleComp (PrimBaseSpec + X) _)) >>= k₂).IsQueryBoundP P M at h
        change ((I.dec g (e.eval ρ) <$> (liftM ((PrimBaseSpec + X).query (I.enc g (e.eval ρ))) : OracleComp (PrimBaseSpec + X) _)) >>= k₁).IsQueryBoundP P M
        rw [bind_map_left, isQueryBoundP_query_bind_iff] at h ⊢; exact ⟨h.1, fun u => hk _ _ (h.2 u)⟩)
      c (queriesIn_true c) ρ
  exact redTrans_eval_isQueryBoundP (I₂ := reSampI I f) hcoin hcoin P hP0 R
    (reSampC f R.init) (reSampC f R.handle) (reSampC f R.finish)
    (hQ R.init) (hQ R.handle) (hQ R.finish) Adv x hR

/-- Answer-restricting query implementation mapping `PrimBaseSpec + X` into
`unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget`. -/
@[expose] def restrictAssoc {ιX : Type} {X : OracleSpec ιX}
    [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)] :
    QueryImpl (PrimBaseSpec + X)
      (OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget))
  | .inl (.inl u) =>
      (query (spec := unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (.inl u) :
        OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (unifSpec.Range u))
  | .inl (.inr pq) =>
      Subtype.val <$>
        (query (spec := unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (.inr (.inl pq)) :
          OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
            { a : primSpec.Range pq //
              ShortAnsAt (primSpec + X) pqChalAnsBudget (.inl pq) a })
  | .inr xq =>
      Subtype.val <$>
        (query (spec := unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (.inr (.inr xq)) :
          OracleComp (unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget)
            { a : X.Range xq //
              ShortAnsAt (primSpec + X) pqChalAnsBudget (.inr xq) a })

/-- Pullback of a `(primSpec + X)` query predicate to `PrimBaseSpec + X` (`false` on coins). -/
@[expose] def assocPred {ιX : Type} {X : OracleSpec ιX}
    (p : (primSpec + X).Domain → Bool) : (PrimBaseSpec + X).Domain → Bool
  | .inl (.inl _) => false
  | .inl (.inr pq) => p (.inl pq)
  | .inr xq => p (.inr xq)

private theorem answersInSInv_restrictChal {ιW ιT : Type} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface pqAtomicSig T}
    [BitCodec (wireSpec J).Domain]
    [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (e : WireIso (wireSpec J) W) (ansW : W.Domain → ℕ) (Ans : AnsPred J)
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (hAns : ∀ g x a, Q g x → ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a → Ans g x (e.ansBack ⟨g, x⟩ a)) :
    AnswersInSInv (liftStateless (restrictAnsAt (spec := W) ansW) ∘ₛ e.impl)
      (fun g x y => Q g x → Ans g x y) (fun _ => True) := by
  refine ⟨fun u _ _ p _ => trivial, fun g x _ _ p hp => ⟨fun hQ => ?_, trivial⟩⟩
  rw [liftStateless_comp] at hp
  have h1 : (restrictAnsAt (spec := W) ansW ∘ₛ e.impl) (.inr ⟨g, x⟩) =
      (fun v : { a : W.Range (e.toQ ⟨g, x⟩) // ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a } =>
          e.ansBack ⟨g, x⟩ v.1) <$>
        (query (spec := unifSpec + specAnsAt W ansW) (.inr (e.toQ ⟨g, x⟩)) :
          OracleComp (unifSpec + specAnsAt W ansW)
            { a : W.Range (e.toQ ⟨g, x⟩) // ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a }) := by
    change simulateQ (restrictAnsAt (spec := W) ansW)
      (e.ansBack ⟨g, x⟩ <$>
        (liftM ((unifSpec + W).query (Sum.inr (e.toQ ⟨g, x⟩))) :
          OracleComp (unifSpec + W) (W.Range (e.toQ ⟨g, x⟩)))) = _
    rw [simulateQ_map, simulateQ_spec_query]
    simp [restrictAnsAt, Functor.map_map]
  change p ∈ support ((StateT.lift
    ((restrictAnsAt (spec := W) ansW ∘ₛ e.impl) (.inr ⟨g, x⟩))).run ()) at hp
  rw [h1] at hp
  have hL : ∀ {α : Type} (m : OracleComp (unifSpec + specAnsAt W ansW) α),
      (StateT.lift m).run () = (fun y => (y, ())) <$> m := by
    intro α m; simp [StateT.run_lift, map_eq_bind_pure_comp]
  rw [hL, support_map, Set.mem_image] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  rw [support_map, Set.mem_image] at hy
  obtain ⟨⟨a, ha⟩, -, rfl⟩ := hy
  exact hAns g x a hQ ha

theorem wireQueriesWithin_true {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    WireQueriesWithin I (fun _ _ => True) (fun _ => 0) oa 0 :=
  PqCanonQueryCaps.wireQueriesWithin_true I oa

/-- **Generic 1-stage `Res1ForAbstract.queryCaps` closer over `primSpec + X`**
(`unifAssocBridge primSpec X`) from `KernelSim1` + `GuardedQueriesWithin` + `.eval` query bounds. -/
theorem res1_assoc_queryCaps_of_kernelSim1_q {ιG ιX : Type} {G : OracleSpec.{0, 0} ιG}
    {X : OracleSpec.{0, 0} ιX} [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)]
    {I : Iface pqAtomicSig (PrimBaseSpec + X)}
    (B_ws : WireSec (primSpec + X) (PrimBaseSpec + X) I)
    (hCompat : WireCompat B_ws (unifAssocBridge primSpec X))
    (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G (primSpec + X) (PrimBaseSpec + X) rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    {numClasses : ℕ} (ps : Fin numClasses → (primSpec + X).Domain → Bool)
    (caps : Fin numClasses → ℕ)
    (hAns : ∀ g x a, Q g x →
      ShortAnsAt (primSpec + X) pqChalAnsBudget (B_ws.toQ g x) a →
      Ans g x (B_ws.ansBack g x a))
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B_ws f Ans Rd wire R w qFuel oa x)
    (hQW : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
        (wireRedR (reSampR f Rd) (fun _ => oa) x))
    (hEval : ∀ j : Fin numClasses,
      IsQueryBoundP ((reSampR f Rd).eval (fun _ => oa) x)
        (fun t => assocPred (ps j) t = true) (caps j))
    (j : Fin numClasses) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + X) pqChalAnsBudget)
        (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) (ps j) q = true)
      (caps j) :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    let J := reSampI I f
    let e := (B_ws.reSamp f).wireIso
    let impl₀ := restrictAnsAt (spec := primSpec + X) pqChalAnsBudget
    rw [simulateQ_evalKernel_transport e R w RAMMacros.none wire (wireBridgeT J)
      (fun _ => oa) x qFuel]
    have hInv := answersInSInv_restrictChal e pqChalAnsBudget Ans Q hAns
    have hRun := congrArg (Prod.fst <$> ·) (run_eq_of_implA_q (I := J) Ans Q (fun _ => 0) 0
      (liftStateless impl₀ ∘ₛ e.impl) (fun _ _ => True) (answersInSInvQ_of_imp hInv (fun _ => 0))
      wire.cOut.defaultVal hSim hQW () trivial)
    change (simulateQ (liftStateless impl₀ ∘ₛ e.impl) _).run' () =
      (simulateQ (liftStateless impl₀ ∘ₛ e.impl) _).run' () at hRun
    rw [liftStateless_comp, simulateQ_run'_liftStateless, simulateQ_run'_liftStateless] at hRun
    rw [hRun]
    have hAP : assocPred (ps j) = PqCanonQueryCaps.assocPred (ps j) :=
      funext fun q => by rcases q with (u | pq) | xq <;> rfl
    have hBr : impl₀ ∘ₛ e.impl = PqCanonQueryCaps.restrictAssoc ∘ₛ wireBridge J := by
      funext q
      show simulateQ impl₀ (e.impl q) = simulateQ PqCanonQueryCaps.restrictAssoc (wireBridge J q)
      rw [show impl₀ = PqCanonQueryCaps.restrictAssoc ∘ₛ (unifAssocBridge primSpec X).toQueryImpl from
            restrictAnsAt_eq_restrictAssoc_comp,
          QueryImpl.simulateQ_compose,
          show simulateQ (unifAssocBridge primSpec X).toQueryImpl (e.impl q) = wireBridge J q from
            B_ws.reSamp_bridgeCompat f hCompat q]
    rw [hBr, QueryImpl.simulateQ_compose, simulateQ_wireRedR]
    exact isQueryBoundP_simulateQ_restrictAssoc (ps j) _ (by simpa only [hAP] using hEval j)

private theorem pqPrimAnsBudget_inl (t : _root_.ReductionDsl.PTag)
    (x : (pqAuthPrimIface.dom (.inl t)).denote) :
    pqPrimAnsBudget (AuthPTag.enc (.inl t) x) = 2 ^ 17 := by
  cases t with
  | x25519 | kemEncaps | kemDecaps => rcases x with ⟨_, _⟩; rfl
  | sigSign _ | sigVerify _ => rcases x with ⟨_, _, _⟩; rfl
  | _ => rfl

/-- **Unconditional `keyIndNativeSigDdhAns keyIndAnsCap`** across all `pqAuthSigAndDdhIface` tags
under `ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget`. -/
theorem keyIndNativeSigDdhAns_of_shortAnsAt (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote)
    (a : (primSpec + sigAndDdhSpec).Range ((pqAuthSigDdhWireSecW tightWidths).toQ g x))
    (ha : ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget
      ((pqAuthSigDdhWireSecW tightWidths).toQ g x) a) :
    keyIndNativeSigDdhAns keyIndAnsCap g x ((pqAuthSigDdhWireSecW tightWidths).ansBack g x a) := by
  rcases g with (t | _) | (m | ⟨⟩)
  · have hAnsLen : (pqAuthSigDdhAnsBridge.ansEnc (pqAuthSigDdhToQ (.inl (.inl t)) x) a).length ≤
        pqChalAnsBudget (pqAuthSigDdhToQ (.inl (.inl t)) x) := by
      unfold ShortAnsAt at ha
      change (BitCodec.encode (⟨pqAuthSigDdhToQ (.inl (.inl t)) x, a⟩ :
          Σ q : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q)).length ≤
        (BitCodec.encode (pqAuthSigDdhToQ (.inl (.inl t)) x)).length +
          pqChalAnsBudget (pqAuthSigDdhToQ (.inl (.inl t)) x) at ha
      rw [pqAuthSigDdhAnsBridge.sigma_split (pqAuthSigDdhToQ (.inl (.inl t)) x) a,
        List.length_append] at ha
      omega
    change (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay (.inl (.inl t)))
      (pqAuthSigDdhAnsBridge.ansBack (.inl (.inl t)) x a)).length ≤ keyIndAnsCap
    rw [pqAuthSigDdhAnsBridge.layEnc_ansBack (.inl (.inl t)) x a]
    change (pqAuthSigDdhAnsBridge.ansEnc (pqAuthSigDdhToQ (.inl (.inl t)) x) a).length ≤ 2 ^ 17
    have hb : pqChalAnsBudget (pqAuthSigDdhToQ (.inl (.inl t)) x) = 2 ^ 17 :=
      pqPrimAnsBudget_inl t x
    omega
  · trivial
  · have hAnsLen :
        (pqAuthSigDdhAnsBridge.ansEnc (pqAuthSigDdhToQ (.inr (.inl m)) x) a).length ≤
          pqChalAnsBudget (pqAuthSigDdhToQ (.inr (.inl m)) x) := by
      unfold ShortAnsAt at ha
      change (BitCodec.encode (⟨pqAuthSigDdhToQ (.inr (.inl m)) x, a⟩ :
          Σ q : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q)).length ≤
        (BitCodec.encode (pqAuthSigDdhToQ (.inr (.inl m)) x)).length +
          pqChalAnsBudget (pqAuthSigDdhToQ (.inr (.inl m)) x) at ha
      rw [pqAuthSigDdhAnsBridge.sigma_split (pqAuthSigDdhToQ (.inr (.inl m)) x) a,
        List.length_append] at ha
      omega
    change (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay (.inr (.inl m)))
      (pqAuthSigDdhAnsBridge.ansBack (.inr (.inl m)) x a)).length ≤ keyIndAnsCap
    rw [pqAuthSigDdhAnsBridge.layEnc_ansBack (.inr (.inl m)) x a]
    exact hAnsLen
  · have hAnsLen :
        (pqAuthSigDdhAnsBridge.ansEnc (pqAuthSigDdhToQ (.inr (.inr ())) x) a).length ≤
          pqChalAnsBudget (pqAuthSigDdhToQ (.inr (.inr ())) x) := by
      unfold ShortAnsAt at ha
      change (BitCodec.encode (⟨pqAuthSigDdhToQ (.inr (.inr ())) x, a⟩ :
          Σ q : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q)).length ≤
        (BitCodec.encode (pqAuthSigDdhToQ (.inr (.inr ())) x)).length +
          pqChalAnsBudget (pqAuthSigDdhToQ (.inr (.inr ())) x) at ha
      rw [pqAuthSigDdhAnsBridge.sigma_split (pqAuthSigDdhToQ (.inr (.inr ())) x) a,
        List.length_append] at ha
      omega
    change (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay (.inr (.inr ())))
      (pqAuthSigDdhAnsBridge.ansBack (.inr (.inr ())) x a)).length ≤ keyIndAnsCap
    rw [pqAuthSigDdhAnsBridge.layEnc_ansBack (.inr (.inr ())) x a]
    exact hAnsLen

end RestrictAssocTransport

/-! ## 2. Direct semantic `isSigChalQuery` bounds on `sig` & `gdh` hoisted programs -/

private theorem letV_eval_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    {Γ : List PT} {α β : PT} (e : Expr pqxdhOps Γ α)
    (k : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β) (ρ : Env Γ)
    (val : α.denote) (h : e.eval ρ = val) :
    (letV e k).eval ρ = (k .zero).eval (.cons val ρ) := by
  subst h; simp [letV, Comp.eval]

section HoistedSigBounds

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-- Stepwise `isSigChalQuery` potential invariant (`k` queries used, remaining potential `≤ n - k`). -/
@[expose] def StepSigPot {α : Type} (pot : α → ℕ)
    (oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) (n : ℕ) : Prop :=
  ∃ k ≤ n, oa.IsQueryBoundP (fun q => isSigChalQuery q = true) k ∧
    ∀ a ∈ support oa, pot a ≤ n - k

private theorem stepSigPot_of_zero {α : Type} {pot : α → ℕ}
    {oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α} {n : ℕ}
    (h0 : oa.IsQueryBoundP (fun q => isSigChalQuery q = true) 0)
    (hsupp : ∀ a ∈ support oa, pot a ≤ n) :
    StepSigPot pot oa n :=
  ⟨0, Nat.zero_le n, h0, fun a ha => by simpa using hsupp a ha⟩

private theorem stepSigPot_map {α β : Type} {potA : α → ℕ} {potB : β → ℕ}
    (f : α → β) (hf : ∀ a, potB (f a) ≤ potA a)
    {oa : OracleComp (PrimBaseSpec + sigAndDdhSpec) α} {n : ℕ}
    (h : StepSigPot potA oa n) :
    StepSigPot potB (f <$> oa) n := by
  obtain ⟨k, hk, hq, hs⟩ := h
  refine ⟨k, hk, ?_, fun b hb => ?_⟩
  · rw [map_eq_bind_pure_comp]
    exact (isQueryBoundP_bind hq fun a _ => isQueryBoundP_pure _ (f a) 0).mono (by omega)
  · rw [support_map, Set.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact (hf a).trans (hs a ha)

private theorem simulateQ_handlerImpl_sigPot {S : Sig} {O : Ops S}
    {I : Iface S (PrimBaseSpec + sigAndDdhSpec)}
    (hU : ∀ u, (I.fwdU u).IsQueryBoundP (fun q => isSigChalQuery q = true) 0)
    {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {σ : Ty S}
    (pot : σ.denote → ℕ)
    (hnd : Comp O I [σ, C.Q] (.prod C.R σ))
    (hStep : ∀ s t, StepSigPot (fun p => pot p.2)
      (hnd.eval (.cons s (.cons (C.qenc t) .nil))) (pot s))
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ s : σ.denote, ((simulateQ (handlerImpl (I := I) (C := C) hnd) oa).run s).IsQueryBoundP
      (fun q => isSigChalQuery q = true) (pot s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro s; simp
  | query_bind q mx ih =>
      intro s
      rw [run_simulateQ_stateT_query_bind]
      rcases q with u | t
      · change ((StateT.lift (I.fwdU u)).run s >>= _) |>.IsQueryBoundP _ _
        rw [StateT.run_lift]
        simp only [bind_assoc, pure_bind]
        exact (isQueryBoundP_bind (hU u) fun v _ => ih v s).mono (by omega)
      · obtain ⟨k, hk_le, hqk, hsupp⟩ := hStep s t
        dsimp only [handlerImpl, StateT.run, StateT.mk]
        simp only [bind_assoc, pure_bind]
        exact (isQueryBoundP_bind hqk fun p hp =>
          (ih (C.rdec t p.1) p.2).mono (hsupp p hp)).mono (by omega)

private theorem pqSigAndDdh_sigW_hw :
    ∀ (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote),
      isSigChalQuery (pqSigAndDdhIface.enc g x) = true → 1 ≤ chalIfaceSigQueryWeight g := by
  rintro (t | (m | ⟨⟩)) x hx <;> simp [isSigChalQuery, chalIfaceSigQueryWeight] at hx ⊢

private theorem pqSigAndDdh_fwdU_sigBound (n : ℕ) :
    (pqSigAndDdhIface.fwdU n).IsQueryBoundP (fun q => isSigChalQuery q = true) 0 := by
  change IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) _)
    (fun qr => isSigChalQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isSigChalQuery]

private abbrev lcSigW := _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
private abbrev lcZeroWS := _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight

private theorem legacySigDdh_sigW_hw :
    ∀ (g : (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).Tag)
      (x : ((_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).dom g).denote),
      isSigChalQuery ((_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).enc g x) = true →
        1 ≤ lcSigW g := by
  rintro (t | (m | ⟨⟩)) x hx <;>
    simp [isSigChalQuery, lcSigW, _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface,
      _root_.SignalPqxdh.LegacyCosted.pqChalIface,
      _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle,
      _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight] at hx ⊢

private theorem legacySigDdh_fwdU_sigBound (n : ℕ) :
    ((_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).fwdU n).IsQueryBoundP
      (fun q => isSigChalQuery q = true) 0 := by
  change IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) _)
    (fun qr => isSigChalQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isSigChalQuery]

private theorem legacyComp_sigZero {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ)
    (hc : c.queries lcSigW lcZeroWS = 0) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP (fun q => isSigChalQuery q = true) 0 :=
  (c.queryBound_eval (fun q => isSigChalQuery q = true) lcSigW lcZeroWS
    legacySigDdh_sigW_hw legacySigDdh_fwdU_sigBound ρ).mono (le_of_eq hc)

private theorem atomicComp_sigZero {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ τ)
    (hc : c.queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP (fun q => isSigChalQuery q = true) 0 :=
  (c.queryBound_eval (fun q => isSigChalQuery q = true) chalIfaceSigQueryWeight
    samplerZeroQueryWeight pqSigAndDdh_sigW_hw pqSigAndDdh_fwdU_sigBound ρ).mono (le_of_eq hc)

private theorem liftGdhAtomic_sig_zero {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhAtomic gdhLift1Key c).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
  refine (mapComp_queries_le tlSigDdhKeyInd
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wSig1Key
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key
    chalIfaceSigQueryWeight tlSigDdhKeyInd_sigW (liftGdhComp c)).trans ?_
  rw [liftGdhComp_queries_sig]

private theorem roParsedShadowAtomicC_sig_zero (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gdhLift1Key f).queries chalIfaceSigQueryWeight
      samplerZeroQueryWeight = 0 := by
  have hDr : (liftGdhAtomic gdhLift1Key (gPrim (sDrKey96 (Γ := [])))).queries
      chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := rfl
  have hPre160 := liftGdhAtomic_sig_zero
    (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
      (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)
  have hPre192 := liftGdhAtomic_sig_zero
    (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
      (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)
  have hScan := liftGdhAtomic_sig_zero (fgSessScanPackC f.kOn)
  unfold roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
    sampleDrKey96LiftC
  simp only [runAt1, runAt3, runAt4, Comp.queries, compRename_queries',
    avlSearchB192C_queries, avlInsertAtPathC_queries, hDr, hPre160, hPre192, hScan]
  omega

/-- Signing potential `2 * bud` on `sig1KeyActiveKindStTy`. -/
@[expose] def sigKindPot (sK : sig1KeyActiveKindStTy.denote) : ℕ :=
  2 * sK.1.2.2.2.2.1

private theorem legacyComp_sigBound {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ)
    {K : ℕ} (hc : c.queries lcSigW lcZeroWS ≤ K) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP (fun q => isSigChalQuery q = true) K :=
  (c.queryBound_eval (fun q => isSigChalQuery q = true) lcSigW lcZeroWS
    legacySigDdh_sigW_hw legacySigDdh_fwdU_sigBound ρ).mono hc

private theorem letV_sig_eval {Γ : List PT} {τ₁ τ₂ : PT}
    (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ →
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    (ρ : Env Γ) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) (fun x => (k .zero).eval (.cons x ρ))

private theorem bindV_sig_eval {Γ : List PT} {τ₁ τ₂ : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ →
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂)
    (ρ : Env Γ) :
    (bindV c k).eval ρ = c.eval ρ >>= fun x => (k .zero).eval (.cons x ρ) := rfl

private theorem sigKindGenSpkLegH_sigPot (K_on : ℕ) (stL : sig1KeyActiveStTy.denote)
    (payL : (Ty.prod .nat .nat : PT).denote) :
    StepSigPot (fun r => 2 * r.2.2.2.2.2.1)
      ((sigKindGenSpkLegH K_on).eval (.cons stL (.cons payL .nil))) (2 * stL.2.2.2.2.1) := by
  unfold sigKindGenSpkLegH
  dsimp only [Comp.eval]
  split_ifs with hFg hTp
  · exact stepSigPot_of_zero (by simp) (fun r hr => by
      simp [Expr.eval, v] at hr; subst hr; exact le_rfl)
  · rw [letV_sig_eval, bindV_sig_eval]
    unfold sig1KeyTargetGenSpkBH
    dsimp only [Comp.eval]
    split_ifs with hAny
    · exact stepSigPot_of_zero (by simp) (fun r hr => by
        simp [Expr.eval, v] at hr; subst hr; exact le_rfl)
    · unfold caseOptV; dsimp only [Comp.eval]
      split
      · exact stepSigPot_of_zero (by simp) (fun r hr => by
          simp [Expr.eval, v] at hr; subst hr; exact le_rfl)
      · rename_i uE _
        split_ifs with hBud0
        · exact stepSigPot_of_zero (by simp) (fun r hr => by
            simp [Expr.eval, v] at hr; subst hr; exact le_rfl)
        · have hBudNe : (stL.2.2.2.2.1 : ℕ) ≠ 0 := by
            dsimp only [Expr.eval, natEq, saInner, s1Budget, v, Ext.step_wk', Ext.refl_wk',
              Env.get_zero', Env.get_succ'] at hBud0
            simp at hBud0
            exact decide_eq_false_iff_not.mp hBud0
          have hGe2 : 2 ≤ 2 * stL.2.2.2.2.1 :=
            Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.mpr hBudNe)
          refine ⟨2, hGe2, ?_, fun out hout => ?_⟩
          · exact (isQueryBoundP_bind (m := 0)
              (legacyComp_sigBound (K := 2) _ (by
                simp [bindV_queries,
                  _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_sigQueries,
                  qSigDdhSign, Comp.queries, lcSigW,
                  _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]) _)
              fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
          · rw [mem_support_bind_iff] at hout
            obtain ⟨r0, hr0, hout⟩ := hout
            simp only [support_pure, Set.mem_singleton_iff] at hout
            subst hout
            rw [bindV_sig_eval, mem_support_bind_iff] at hr0; obtain ⟨spkSk, _, hr0⟩ := hr0
            rw [bindV_sig_eval, mem_support_bind_iff] at hr0; obtain ⟨spkPk, _, hr0⟩ := hr0
            rw [bindV_sig_eval, mem_support_bind_iff] at hr0; obtain ⟨sig1, _, hr0⟩ := hr0
            rw [bindV_sig_eval, mem_support_bind_iff] at hr0; obtain ⟨seed, _, hr0⟩ := hr0
            rw [bindV_sig_eval, mem_support_bind_iff] at hr0; obtain ⟨kp, _, hr0⟩ := hr0
            rw [bindV_sig_eval, mem_support_bind_iff] at hr0; obtain ⟨sig2, _, hr0⟩ := hr0
            simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hr0
            subst hr0
            dsimp only [Expr.eval, saTP, saInner, s1Upd, s1Mk, s1Budget, v,
              Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
            show 2 * (stL.2.2.2.2.1 - 1) ≤ 2 * stL.2.2.2.2.1 - 2
            rw [Nat.mul_sub_left_distrib]
  · refine stepSigPot_of_zero
      (legacyComp_sigZero _ (by
        simp [letV_queries, bindV_queries,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_sigQueries, Comp.queries]) _)
      fun out hout => ?_
    rw [letV_sig_eval, letV_sig_eval, letV_sig_eval, letV_sig_eval, bindV_sig_eval,
      mem_support_bind_iff] at hout
    obtain ⟨r, _, hout⟩ := hout
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    dsimp only [Expr.eval, saTP, saInner, s1Upd, s1Mk, s1Budget, v,
      Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
    exact le_rfl

private theorem sigNoFgLeg_sigPot (S : Setup) {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [sig1KeyActiveStTy, qPayTy] (.prod keyIndRespTy sig1KeyActiveStTy))
    (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hZ : leg.queries lcSigW lcZeroWS = 0)
    (hBud : ∀ stL payL r, r ∈ support (leg.eval (.cons stL (.cons payL .nil))) →
      r.2.2.2.2.2.1 = stL.2.2.2.2.1)
    (payA : PayAtomic.denote) (sK : sig1KeyActiveKindStTy.denote)
    (qEnc : ((pqKeyIndCodec S).Q).denote) :
    StepSigPot (fun p => sigKindPot p.2)
      ((liftSigDdhNoFgArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil))))
      (sigKindPot sK) := by
  let stL := projVal sig1KeyActiveStTy sK.1
  have hsK : sK = (embedVal sig1KeyActiveStTy stL, sK.2) := by
    rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
  let payL := projVal qPayTy
    (payE.eval (.cons payA (.cons (embedVal sig1KeyActiveStTy stL, sK.2) (.cons qEnc .nil))))
  have hPay : payE.eval (.cons payA (.cons (embedVal sig1KeyActiveStTy stL, sK.2) (.cons qEnc .nil))) =
      embedVal qPayTy payL := (embedVal_projVal _ _).symm
  have hPotEq : sigKindPot (embedVal sig1KeyActiveStTy stL, sK.2) = 2 * stL.2.2.2.2.1 := by
    rcases stL with ⟨_, ⟨_, ⟨_, ⟨_, ⟨bud, _⟩⟩⟩⟩⟩; rfl
  rw [hsK, hPotEq, noFgArm_eval S payE leg hU payA stL sK.2 qEnc payL hPay]
  refine stepSigPot_map (potA := fun r => 2 * r.2.2.2.2.2.1) _ (fun r => ?_)
    (stepSigPot_of_zero (legacyComp_sigZero leg hZ (.cons stL (.cons payL .nil))) fun r hr => by
      rw [hBud stL payL r hr])
  rcases r with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨bud', _⟩⟩⟩⟩⟩⟩; exact le_rfl

private theorem sigSessLeg_sigPot (S : Setup) {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod sig1KeyActiveStTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod sig1KeyActiveStTy fgSessCtrTy)))
    (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hZ : leg.queries lcSigW lcZeroWS = 0)
    (hBud : ∀ stL fgSc payL r, r ∈ support (leg.eval (.cons (stL, fgSc) (.cons payL .nil))) →
      r.2.1.2.2.2.2.1 = stL.2.2.2.2.1)
    (payA : PayAtomic.denote) (sK : sig1KeyActiveKindStTy.denote)
    (qEnc : ((pqKeyIndCodec S).Q).denote) :
    StepSigPot (fun p => sigKindPot p.2)
      ((liftSigDdhSessArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil))))
      (sigKindPot sK) := by
  let stL := projVal sig1KeyActiveStTy sK.1
  let fgSc := projVal fgSessCtrTy (sK.2.1, sK.2.2.1)
  have hsK : sK = (embedVal sig1KeyActiveStTy stL, sK.2) := by
    rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
  have hSc : (sK.2.1, sK.2.2.1) = embedVal fgSessCtrTy fgSc :=
    (embedVal_projVal fgSessCtrTy (sK.2.1, sK.2.2.1)).symm
  let payL := projVal qPayTy
    (payE.eval (.cons payA (.cons (embedVal sig1KeyActiveStTy stL, sK.2) (.cons qEnc .nil))))
  have hPay : payE.eval (.cons payA (.cons (embedVal sig1KeyActiveStTy stL, sK.2) (.cons qEnc .nil))) =
      embedVal qPayTy payL := (embedVal_projVal _ _).symm
  have hPotEq : sigKindPot (embedVal sig1KeyActiveStTy stL, sK.2) = 2 * stL.2.2.2.2.1 := by
    rcases stL with ⟨_, ⟨_, ⟨_, ⟨_, ⟨bud, _⟩⟩⟩⟩⟩; rfl
  rw [hsK, hPotEq, sessArm_eval S payE leg hU payA stL fgSc sK.2 hSc qEnc payL hPay]
  refine stepSigPot_map (potA := fun r => 2 * r.2.1.2.2.2.2.1) _ (fun r => ?_)
    (stepSigPot_of_zero (legacyComp_sigZero leg hZ (.cons (stL, fgSc) (.cons payL .nil)))
      fun r hr => by rw [hBud stL fgSc payL r hr])
  rcases r with ⟨_, ⟨⟨_, ⟨_, ⟨_, ⟨_, ⟨bud', _⟩⟩⟩⟩⟩, _⟩⟩; exact le_rfl

private theorem sigWrapGdh2NoFgLeg_bud {qPayTy : PT}
    (gdhBody : Var [ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, sig1KeyStTy,
        sig1KeyActiveStTy, qPayTy] _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty →
      Var [simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, sig1KeyStTy,
        sig1KeyActiveStTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        sig1KeyStTy, sig1KeyActiveStTy, qPayTy] keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod keyIndRespTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty))
    (stL : sig1KeyActiveStTy.denote) (payL : qPayTy.denote)
    (r : (Ty.prod keyIndRespTy sig1KeyActiveStTy : PT).denote)
    (hr : r ∈ support ((sigWrapGdh2NoFgLeg gdhBody).eval (.cons stL (.cons payL .nil)))) :
    r.2.2.2.2.2.1 = stL.2.2.2.2.1 := by
  unfold sigWrapGdh2NoFgLeg at hr
  simp only [Comp.eval] at hr
  split_ifs at hr
  · simp [Expr.eval, v] at hr; subst hr; rfl
  · simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl

private theorem sig_pa2Mk_eval {Γ : List PT} (st : sig1KeyStTy.denote) (ρ : Env Γ) :
    (pa2Mk (litB 32 []) (s1Pk (v (.zero : Var (sig1KeyStTy :: Γ) sig1KeyStTy))) (litB 32 [])
      .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval (.cons st ρ) =
    ([], (st.2.2.1, ([], (none, (false, (none, (none, (false, (none, 1))))))))) := rfl

private theorem gdh_pa2Mk_eval {Γ : List PT}
    (pa : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy.denote) (ρ : Env Γ) :
    (pa2Mk (paU (v (.zero : Var (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy :: Γ) _)))
      (paV (v (.zero : Var (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy :: Γ) _)))
      (paUp (v (.zero : Var (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy :: Γ) _)))
      .none (.bool false) .none .none
      (paOpkMode (v (.zero : Var (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy :: Γ) _)))
      .none (.nat 1)).eval (.cons pa ρ) =
    (pa2Mk (paU (v (.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy] _)))
      (paV (v (.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy] _)))
      (paUp (v (.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy] _)))
      .none (.bool false) .none .none
      (paOpkMode (v (.zero : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy] _)))
      .none (.nat 1)).eval (.cons pa .nil) := rfl

/-- **Direct semantic `isSigChalQuery` cap on `sigKeyInd1KeyKindAtomicProgH`** (no `primElimL`). -/
theorem sigKeyInd1KeyKindAtomicProgH_sigBounded (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (pk : Bytes) :
    ((sigKeyInd1KeyKindAtomicProgH S b).eval A pk).IsQueryBoundP
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  have hInitZ : (sig1KeyKindInitC S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    unfold sig1KeyKindInitC
    simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcSigW lcZeroWS
      chalIfaceSigQueryWeight tlSigDdhKeyInd_sigW _).trans ?_
    simp [sig1KeyKindBaseInit, bindV_queries,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_sigQueries, Comp.queries]
  have hFinZ : sig1KeyKindFinishC.queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    unfold sig1KeyKindFinishC runAt2
    simp only [Comp.queries, compRename_queries', Nat.zero_add, samplerZeroQueryWeight_eq]
    exact (mapComp_queries_le tlSigDdhKeyInd lcSigW lcZeroWS
      chalIfaceSigQueryWeight tlSigDdhKeyInd_sigW _).trans (le_refl 0)
  have hInitPot : ∀ p ∈ support ((sig1KeyKindInitC S b).eval (.cons pk .nil)),
      sigKindPot p.2 ≤ 2 * min S.N_spk_tot S.N_recv := by
    intro p hp
    have hEnv : (Env.cons pk .nil : Env [PB 32]) =
        embedEnv (.cons (projVal (_root_.SignalPqxdh.LegacyCosted.B 32) pk) .nil) := by
      simp [embedEnv, embedVal_projVal]
    simp only [sig1KeyKindInitC, Comp.eval, hEnv,
      mapComp_eval tlSigDdhKeyInd (sig1KeyKindBaseInit S b) (sig1KeyKindBaseInit_unsupported S b),
      mem_support_bind_iff, support_map, Set.mem_image, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨_, ⟨r0, hr0, rfl⟩, rfl⟩ := hp
    simp only [sig1KeyKindBaseInit, bindV, Comp.eval, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hr0
    obtain ⟨_, _, _, _, rfl⟩ := hr0
    have hact : activeSigBudget S b ≤ min S.N_spk_tot S.N_recv := Nat.min_le_right _ _
    change 2 * activeSigBudget S b ≤ 2 * min S.N_spk_tot S.N_recv
    omega
  have hStep : ∀ sK t, StepSigPot (fun p => sigKindPot p.2)
      ((sig1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      (sigKindPot sK) := by
    intro sK t
    let f := keyIndKFuelsOfBudget S b
    have hWrap : ∀ {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
        (payE : Expr pqAtomicOps (PayAtomic :: [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
        (gdhBody : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty →
          Var [simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] simTy →
          Var [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] keyIndStateTy →
          Var [sig1KeyActiveStTy, qPayTy] qPayTy →
          Comp pqxdhOps pqGapDhIface
            [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
            (.prod keyIndRespTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty)),
        (∀ p1 p2 p3 p4, (gdhBody p1 p2 p3 p4).queries
          Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0) →
        ∀ (payA : PayAtomic.denote) (qEnc : ((pqKeyIndCodec S).Q).denote),
        StepSigPot (fun p => sigKindPot p.2)
          ((liftSigDdhNoFgArm S payE (sigWrapGdh2NoFgLeg gdhBody)).eval (.cons payA (.cons sK (.cons qEnc .nil))))
          (sigKindPot sK) := fun payE gdhBody hU payA qEnc =>
      sigNoFgLeg_sigPot S payE _ (sigWrapGdh2NoFgLeg_unsup _ hU)
        (by simp [sigWrapGdh2NoFgLeg, letV_queries, bindV_queries,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_sigQueries, Comp.queries])
        (sigWrapGdh2NoFgLeg_bud _) payA sK qEnc
    have hInitSess : ∀ (hasOpk : Bool) {PayAtomic : Ty pqAtomicSig}
        (payE : Expr pqAtomicOps (PayAtomic :: [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]) (embedTy initQTy))
        (payA : PayAtomic.denote) (qEnc : ((pqKeyIndCodec S).Q).denote),
        StepSigPot (fun p => sigKindPot p.2)
          ((liftSigDdhSessArm S payE (sigKindInitiateSessLegH S f hasOpk)).eval (.cons payA (.cons sK (.cons qEnc .nil))))
          (sigKindPot sK) := fun hasOpk {PayAtomic} payE payA qEnc => by
      refine sigSessLeg_sigPot S payE _ (sigKindInitiateSessLegH_unsup S f hasOpk)
        (by simp [sigKindInitiateSessLegH, extract1KeyActiveHC, letV_queries, bindV_queries,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_sigQueries,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_sigQueries, Comp.queries])
        (fun stL fgSc payL r hr => ?_) payA sK qEnc
      unfold sigKindInitiateSessLegH at hr
      rw [letV_eval_eq _ _ _ stL rfl, letV_eval_eq _ _ _ fgSc rfl] at hr
      dsimp only [Comp.eval] at hr
      split_ifs at hr
      · simp [Expr.eval, v] at hr; subst hr; rfl
      · rw [letV_eval_eq _ _ _ payL.2.2 (by simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk',
            Env.get_zero', Env.get_succ'])] at hr
        simp only [bindV, Comp.eval, mem_support_bind_iff] at hr
        obtain ⟨fgV, _, h2⟩ := hr
        split_ifs at h2
        · simp [Expr.eval, v] at h2; subst h2; rfl
        · rw [letV_eval_eq _ _ _ stL.2 (by simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']),
              letV_eval_eq _ _ _ _ (sig_pa2Mk_eval stL.2 _),
              letV_eval_eq _ _ _ stL.2.1 (by simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']),
              letV_eval_eq _ _ _ stL.2.1.1 (by simp [Expr.eval, smBase, v, Ext.refl_wk', Env.get_zero'])] at h2
          simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h2
          obtain ⟨_, _, rfl⟩ := h2; rfl
    unfold sig1KeyKindHandleCH
    rw [dispatchKeyIndQ_eval]
    cases t
    · refine sigNoFgLeg_sigPot S _ _ (sigKindInitPrinLeg_unsup f.kOn)
        (by simp [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV_queries, bindV_queries,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_sigQueries, Comp.queries])
        (fun stL payL r hr => ?_) _ sK _
      unfold sigKindInitPrinLeg sig1KeyActiveInitPrinB at hr
      simp only [letV, bindV, Comp.eval, pure_bind] at hr
      split_ifs at hr
      · simp [Expr.eval, v] at hr; subst hr; rfl
      · simp [Expr.eval, v] at hr; subst hr; rfl
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨_, _, _, _, rfl⟩ := hr; rfl
    · exact hWrap (qPayTy := .nat) _ _ (fun _ _ _ _ => by rw [wrapBase2_unsup, corruptB_unsup]) _ _
    · rename_i u_id j_recv
      dsimp only
      let qEnc := (pqKeyIndCodec S).qenc (.genSPK u_id j_recv)
      let stL := projVal sig1KeyActiveStTy sK.1
      have hsK : sK = (embedVal sig1KeyActiveStTy stL, sK.2) := by rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
      let payE := finPairToNatE S.N_id S.N_recv
        (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)),
          sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] _)
      let payL := projVal (.prod .nat .nat)
        (payE.eval (.cons (u_id, j_recv) (.cons (embedVal sig1KeyActiveStTy stL, sK.2) (.cons qEnc .nil))))
      have hPotEq : sigKindPot (embedVal sig1KeyActiveStTy stL, sK.2) = 2 * stL.2.2.2.2.1 := by
        rcases stL with ⟨_, ⟨_, ⟨_, ⟨_, ⟨bud, _⟩⟩⟩⟩⟩; rfl
      change StepSigPot (fun p => sigKindPot p.2)
        ((liftSigDdhNoFgArm S payE (sigKindGenSpkLegH f.kOn)).eval (.cons (u_id, j_recv) (.cons sK (.cons qEnc .nil)))) (sigKindPot sK)
      rw [hsK, hPotEq, noFgArm_eval S payE (sigKindGenSpkLegH f.kOn) (sigKindGenSpkLegH_unsup f.kOn)
        (u_id, j_recv) stL sK.2 qEnc payL (embedVal_projVal (.prod .nat .nat) _).symm]
      exact stepSigPot_map (potA := fun r => 2 * r.2.2.2.2.2.1) _
        (fun r => by rcases r with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨bud', _⟩⟩⟩⟩⟩⟩; exact le_rfl)
        (sigKindGenSpkLegH_sigPot f.kOn stL payL)
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapSim2_unsup, genOpkGdh2B_unsup]) _ _
    · exact hInitSess true _ _ _
    · exact hInitSess false _ _ _
    · refine sigSessLeg_sigPot S _ _ (sigKindAcceptOpkSessLegH_unsup S f)
        (by simp [sigKindAcceptOpkSessLegH, letV_queries, bindV_queries,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_sigQueries, Comp.queries])
        (fun _ _ _ _ hr => by
          unfold sigKindAcceptOpkSessLegH at hr; simp only [letV, bindV, Comp.eval, pure_bind] at hr
          split_ifs at hr
          · simp [Expr.eval, v] at hr; subst hr; rfl
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; obtain ⟨_, _, rfl⟩ := hr; rfl) _ sK _
    · refine sigSessLeg_sigPot S _ _ (sigKindAcceptNoOpkSessLegH_unsup S f)
        (by simp [sigKindAcceptNoOpkSessLegH, letV_queries, bindV_queries,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_sigQueries, Comp.queries])
        (fun _ _ _ _ hr => by
          unfold sigKindAcceptNoOpkSessLegH at hr; simp only [letV, bindV, Comp.eval, pure_bind] at hr
          split_ifs at hr
          · simp [Expr.eval, v] at hr; subst hr; rfl
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; obtain ⟨_, _, rfl⟩ := hr; rfl) _ sK _
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapBase2_unsup, testB_unsup]) _ _
    · have hRoZ : (sigKindRoArm S f).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
        unfold sigKindRoArm; simp only [runAt2, Comp.queries, compRename_queries', roParsedShadowAtomicC_sig_zero f]; omega
      refine stepSigPot_of_zero (atomicComp_sigZero (sigKindRoArm S f) hRoZ _) fun out hout => ?_
      rcases sK with ⟨⟨tp?, ⟨smA, ⟨ord, ⟨pkV, ⟨bud, fg?⟩⟩⟩⟩⟩, shA⟩
      unfold sigKindRoArm at hout; simp only [Comp.eval] at hout
      split_ifs at hout
      · simp [Expr.eval, Expr.v1] at hout; subst hout; exact le_rfl
      · simp only [runAt2_eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
        obtain ⟨_, _, rfl⟩ := hout
        dsimp [sigKindPot, sigSetFgAtomicE, saTP, saInner, s1Upd, s1Mk, s1Target, s1Pk, s1Budget,
          s1Forgery, mapExpr, exprRename, ren1, Expr.eval, Expr.v0, Expr.v2, Env.get]
        exact le_rfl
    · exact stepSigPot_of_zero (by simp [Comp.eval]) (fun out hout => by
        simp [Comp.eval, Expr.eval, Expr.v1] at hout; subst hout; exact le_rfl)
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapBase2_unsup, revealB_unsup]) _ _
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapSim2_unsup, registerGdhB_unsup]) _ _
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapBase2_unsup, revealSpkB_unsup]) _ _
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [sigKeyInd1KeyKindAtomicProgH]
  refine (isQueryBoundP_bind (m := 2 * min S.N_spk_tot S.N_recv)
    (atomicComp_sigZero _ hInitZ (.cons pk .nil)) fun p hp => ?_).mono (by omega)
  refine (isQueryBoundP_bind (m := 0)
    ((simulateQ_handlerImpl_sigPot pqSigAndDdh_fwdU_sigBound sigKindPot
      (sig1KeyKindHandleCH S b) hStep (A p.1) p.2).mono (hInitPot p hp))
    fun q _ => atomicComp_sigZero _ hFinZ (.cons q.2 (.cons q.1 .nil))).mono (by omega)

/-- Signing potential `2 * sigB` on `gdh1KeyActiveKindStateTy`. -/
@[expose] def gdhKindPot (sK : gdh1KeyActiveKindStateTy.denote) : ℕ :=
  2 * sK.1.1.2

private abbrev lcSigW1 := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wSig1Key
private abbrev lcZeroWS1 := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key

private theorem legacySig1_eq : lcSigW1 = lcSigW := by
  funext g; rcases g with _ | (_ | ⟨⟩) <;> rfl

private theorem legacyZero1_eq : lcZeroWS1 = lcZeroWS := rfl

private theorem gdhKindGenSpkLegH_sigPot (K_on : ℕ) (stL : gdh1KeyActiveStateTy.denote)
    (payL : (Ty.prod .nat .nat : PT).denote) :
    StepSigPot (fun r => 2 * r.2.1.2)
      ((gdhKindGenSpkLegH K_on).eval (.cons stL (.cons payL .nil))) (2 * stL.1.2) := by
  unfold gdhKindGenSpkLegH genSpk1KeyActiveGdhBH
  rw [letV_sig_eval, letV_sig_eval, letV_sig_eval, letV_sig_eval, letV_sig_eval]
  dsimp only [Comp.eval]
  split_ifs with hTp hAny
  · exact stepSigPot_of_zero (by simp) (fun r hr => by
      simp [Expr.eval, v] at hr; subst hr; exact le_rfl)
  · unfold caseOptV; dsimp only [Comp.eval]
    split
    · exact stepSigPot_of_zero (by simp) (fun r hr => by
        simp [Expr.eval, v] at hr; subst hr; exact le_rfl)
    · rename_i ue _
      split_ifs with hBud0
      · exact stepSigPot_of_zero (by simp) (fun r hr => by
          simp [Expr.eval, v] at hr; subst hr; exact le_rfl)
      · have hBudNe : (stL.1.2 : ℕ) ≠ 0 := by
          dsimp only [Expr.eval, natEq, v, Ext.step_wk', Ext.refl_wk',
            Env.get_zero', Env.get_succ'] at hBud0
          simp at hBud0
          exact decide_eq_false_iff_not.mp hBud0
        have hGe2 : 2 ≤ 2 * stL.1.2 :=
          Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.mpr hBudNe)
        refine ⟨2, hGe2,
          legacyComp_sigBound (K := 2) _ (by
            rw [← legacySig1_eq, ← legacyZero1_eq]
            simp [letV_queries, bindV_queries, liftGdhComp_queries_sig,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl_queries_sig,
              Comp.queries]) _,
          fun out hout => ?_⟩
        rw [letV_sig_eval] at hout
        rw [bindV_sig_eval, mem_support_bind_iff] at hout; obtain ⟨spkSkRaw, _, hout⟩ := hout
        rw [bindV_sig_eval, mem_support_bind_iff] at hout; obtain ⟨spkPkRaw, _, hout⟩ := hout
        rw [letV_sig_eval, letV_sig_eval] at hout
        rw [bindV_sig_eval, mem_support_bind_iff] at hout; obtain ⟨spkSig, _, hout⟩ := hout
        rw [bindV_sig_eval, mem_support_bind_iff] at hout; obtain ⟨seed, _, hout⟩ := hout
        rw [bindV_sig_eval, mem_support_bind_iff] at hout; obtain ⟨kp, _, hout⟩ := hout
        rw [bindV_sig_eval, mem_support_bind_iff] at hout; obtain ⟨pqSig, _, hout⟩ := hout
        simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hout
        subst hout
        dsimp only [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
        show 2 * (stL.1.2 - 1) ≤ 2 * stL.1.2 - 2
        rw [Nat.mul_sub_left_distrib]
  · refine stepSigPot_of_zero
      (legacyComp_sigZero _ (by
        rw [← legacySig1_eq, ← legacyZero1_eq]
        simp [bindV_queries, liftGdhComp_queries_sig, Comp.queries]) _)
      fun out hout => ?_
    rw [bindV_sig_eval, mem_support_bind_iff] at hout
    obtain ⟨res, _, hout⟩ := hout
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    dsimp only [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
    exact le_rfl

private theorem gdhNoFgLeg_sigPot (S : Setup) {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [gdh1KeyActiveStateTy, qPayTy] (.prod keyIndRespTy gdh1KeyActiveStateTy))
    (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hZ : leg.queries lcSigW1 lcZeroWS1 = 0)
    (hBud : ∀ stL payL r, r ∈ support (leg.eval (.cons stL (.cons payL .nil))) →
      r.2.1.2 = stL.1.2)
    (payA : PayAtomic.denote) (sK : gdh1KeyActiveKindStateTy.denote)
    (qEnc : ((pqKeyIndCodec S).Q).denote) :
    StepSigPot (fun p => gdhKindPot p.2)
      ((liftSigDdhNoFgArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil))))
      (gdhKindPot sK) := by
  rw [legacySig1_eq, legacyZero1_eq] at hZ
  let stL := projVal gdh1KeyActiveStateTy sK.1
  have hsK : sK = (embedVal gdh1KeyActiveStateTy stL, sK.2) := by
    rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
  let payL := projVal qPayTy
    (payE.eval (.cons payA (.cons (embedVal gdh1KeyActiveStateTy stL, sK.2) (.cons qEnc .nil))))
  have hPay : payE.eval (.cons payA (.cons (embedVal gdh1KeyActiveStateTy stL, sK.2) (.cons qEnc .nil))) =
      embedVal qPayTy payL := (embedVal_projVal _ _).symm
  have hPotEq : gdhKindPot (embedVal gdh1KeyActiveStateTy stL, sK.2) = 2 * stL.1.2 := by
    rcases stL with ⟨⟨_, sigB⟩, _⟩; rfl
  rw [hsK, hPotEq, noFgArm_eval S payE leg hU payA stL sK.2 qEnc payL hPay]
  refine stepSigPot_map (potA := fun r => 2 * r.2.1.2) _ (fun r => ?_)
    (stepSigPot_of_zero (legacyComp_sigZero leg hZ (.cons stL (.cons payL .nil))) fun r hr => by
      rw [hBud stL payL r hr])
  rcases r with ⟨_, ⟨⟨_, sigB'⟩, _⟩⟩; exact le_rfl

private theorem gdhSessLeg_sigPot (S : Setup) {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod gdh1KeyActiveStateTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod gdh1KeyActiveStateTy fgSessCtrTy)))
    (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (hZ : leg.queries lcSigW1 lcZeroWS1 = 0)
    (hBud : ∀ stL fgSc payL r, r ∈ support (leg.eval (.cons (stL, fgSc) (.cons payL .nil))) →
      r.2.1.1.2 = stL.1.2)
    (payA : PayAtomic.denote) (sK : gdh1KeyActiveKindStateTy.denote)
    (qEnc : ((pqKeyIndCodec S).Q).denote) :
    StepSigPot (fun p => gdhKindPot p.2)
      ((liftSigDdhSessArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil))))
      (gdhKindPot sK) := by
  rw [legacySig1_eq, legacyZero1_eq] at hZ
  let stL := projVal gdh1KeyActiveStateTy sK.1
  let fgSc := projVal fgSessCtrTy (sK.2.1, sK.2.2.1)
  have hsK : sK = (embedVal gdh1KeyActiveStateTy stL, sK.2) := by
    rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
  have hSc : (sK.2.1, sK.2.2.1) = embedVal fgSessCtrTy fgSc :=
    (embedVal_projVal fgSessCtrTy (sK.2.1, sK.2.2.1)).symm
  let payL := projVal qPayTy
    (payE.eval (.cons payA (.cons (embedVal gdh1KeyActiveStateTy stL, sK.2) (.cons qEnc .nil))))
  have hPay : payE.eval (.cons payA (.cons (embedVal gdh1KeyActiveStateTy stL, sK.2) (.cons qEnc .nil))) =
      embedVal qPayTy payL := (embedVal_projVal _ _).symm
  have hPotEq : gdhKindPot (embedVal gdh1KeyActiveStateTy stL, sK.2) = 2 * stL.1.2 := by
    rcases stL with ⟨⟨_, sigB⟩, _⟩; rfl
  rw [hsK, hPotEq, sessArm_eval S payE leg hU payA stL fgSc sK.2 hSc qEnc payL hPay]
  refine stepSigPot_map (potA := fun r => 2 * r.2.1.1.2) _ (fun r => ?_)
    (stepSigPot_of_zero (legacyComp_sigZero leg hZ (.cons (stL, fgSc) (.cons payL .nil)))
      fun r hr => by rw [hBud stL fgSc payL r hr])
  rcases r with ⟨_, ⟨⟨⟨_, sigB'⟩, _⟩, _⟩⟩; exact le_rfl

private theorem gdhWrapDelegNoFgLeg_bud {qPayTy : PT}
    (gdhBody : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty →
      Var [simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
          gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty))
    (stL : gdh1KeyActiveStateTy.denote) (payL : qPayTy.denote)
    (r : (Ty.prod keyIndRespTy gdh1KeyActiveStateTy : PT).denote)
    (hr : r ∈ support ((gdhWrapDelegNoFgLeg gdhBody).eval (.cons stL (.cons payL .nil)))) :
    r.2.1.2 = stL.1.2 := by
  unfold gdhWrapDelegNoFgLeg at hr
  simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  rfl

private theorem gdh1KeyKindBaseInit_unsup (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindBaseInit S b).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  have hInitP : ∀ {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
      (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (_root_.SignalPqxdh.LegacyCosted.B 32))),
      (liftGdhComp (initParams1KeyKindC S b (Δ := Δ) uv)).queries
        tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
    intro Γ₁ Δ _ uv
    rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase.liftGdhComp_unsupported_keyInd]
    unfold initParams1KeyKindC; dsimp only
    by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
    · simp [h0, Comp.queries]
    · simp only [h0, ↓reduceIte]
      have hCh : ∀ {Γ₁' Δ' : List PT} [Ext Γ₁' Δ'] {τ : PT} (w1 w2 : ℕ)
          (c1 c2 : ∀ {Δ'' : List PT} [Ext Γ₁' Δ''], Comp pqxdhOps pqGapDhIface Δ'' τ),
          (∀ {Δ'' : List PT} [Ext Γ₁' Δ''],
            (c1 (Δ'' := Δ'')).queries Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0) →
          (∀ {Δ'' : List PT} [Ext Γ₁' Δ''],
            (c2 (Δ'' := Δ'')).queries Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0) →
          (chooseArm2C (Γ₁ := Γ₁') (Δ := Δ') w1 w2 c1 c2).queries
            Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
        intro Γ₁' Δ' _ τ w1 w2 c1 c2 hc1 hc2
        unfold chooseArm2C
        split_ifs
        · exact hc2
        · exact hc1
        · unfold bernoulliRatioGdhC
          split_ifs <;> simp [bindV, gPrim, liftBase_queries_hr, sIndex, Comp.queries, hc1, hc2]
      refine hCh _ _ _ _ (hCh _ _ _ _ ?_ ?_) (hCh _ _ _ _ ?_ ?_) <;>
        (intro Δ'' _; split_ifs <;> simp [bindV, gPrim, liftBase_queries_hr, sIndex, Comp.queries])
  unfold gdh1KeyKindBaseInit
  simp [letV, bindV, Comp.queries, hInitP,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase.liftGdhComp_unsupported_keyInd,
    gPrim, liftBase_queries_hr, sBool]

/-- **Direct semantic `isSigChalQuery` cap on `fgKeyInd1KeyGapDhKindAtomicProgH`** (no `primElimL`). -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_sigBounded (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval A (U, V)).IsQueryBoundP
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  have hInitZ : (gdh1KeyKindInitC S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    unfold gdh1KeyKindInitC
    simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcSigW1 lcZeroWS1
      chalIfaceSigQueryWeight tlSigDdhKeyInd_sigW (gdh1KeyKindBaseInit S b)).trans ?_
    simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
  have hFinZ : (gdh1KeyKindFinishCH S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
    unfold gdh1KeyKindFinishCH runAt2
    simp only [Comp.queries, compRename_queries', Nat.zero_add]
    exact liftGdhAtomic_sig_zero (gdhFinishKH S (keyIndKFuelsOfBudget S b))
  have hInitPot : ∀ p ∈ support ((gdh1KeyKindInitC S b).eval (.cons (U, V) .nil)),
      gdhKindPot p.2 ≤ 2 * min S.N_spk_tot S.N_recv := by
    intro p hp
    let uvL := projVal (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32)) (U, V)
    have hEnv : (Env.cons (U, V) .nil : Env [.prod (PB 32) (PB 32)]) =
        embedEnv (.cons uvL .nil) := by
      simp [uvL, embedEnv, embedVal_projVal]
    simp only [gdh1KeyKindInitC, Comp.eval, hEnv,
      mapComp_eval tlSigDdhKeyInd (gdh1KeyKindBaseInit S b) (gdh1KeyKindBaseInit_unsup S b),
      mem_support_bind_iff, support_map, Set.mem_image, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨_, ⟨r0, hr0, rfl⟩, rfl⟩ := hp
    simp only [gdh1KeyKindBaseInit, letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hr0
    obtain ⟨_, _, _, _, rfl⟩ := hr0
    have hact : activeSigBudget S b ≤ min S.N_spk_tot S.N_recv := Nat.min_le_right _ _
    change 2 * activeSigBudget S b ≤ 2 * min S.N_spk_tot S.N_recv
    omega
  have hStep : ∀ sK t, StepSigPot (fun p => gdhKindPot p.2)
      ((gdh1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      (gdhKindPot sK) := by
    intro sK t
    let f := keyIndKFuelsOfBudget S b
    have hWrap : ∀ {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
        (payE : Expr pqAtomicOps (PayAtomic :: [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
        (gdhBody : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty →
          Var [simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] simTy →
          Var [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
          Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
          Comp pqxdhOps pqGapDhIface
            [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
            (.prod keyIndRespTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty)),
        (∀ p1 p2 p3 p4, (gdhBody p1 p2 p3 p4).queries
          Computational.Proofs.SignalPqxdh.AtomicLift.tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0) →
        ∀ (payA : PayAtomic.denote) (qEnc : ((pqKeyIndCodec S).Q).denote),
        StepSigPot (fun p => gdhKindPot p.2)
          ((liftSigDdhNoFgArm S payE (gdhWrapDelegNoFgLeg gdhBody)).eval (.cons payA (.cons sK (.cons qEnc .nil))))
          (gdhKindPot sK) := fun payE gdhBody hU payA qEnc =>
      gdhNoFgLeg_sigPot S payE _ (gdhWrapDelegNoFgLeg_unsup _ hU)
        (by simp [gdhWrapDelegNoFgLeg, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries])
        (gdhWrapDelegNoFgLeg_bud _) payA sK qEnc
    unfold gdh1KeyKindHandleCH
    rw [dispatchKeyIndQ_eval]
    cases t
    · refine gdhNoFgLeg_sigPot S _ _ (gdhKindInitPrinLeg_unsup f.kOn)
        (by simp [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries])
        (fun _ _ _ hr => by
          unfold gdhKindInitPrinLeg initPrin1KeyActiveGdhB at hr; simp only [letV, bindV, Comp.eval, pure_bind] at hr
          split_ifs at hr
          · simp [Expr.eval, v] at hr; subst hr; rfl
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; obtain ⟨_, _, _, _, rfl⟩ := hr; rfl) _ sK _
    · exact hWrap (qPayTy := .nat) _ _ (fun _ _ _ _ => by rw [wrapBase2_unsup, corruptB_unsup]) _ _
    · rename_i u_id j_recv
      dsimp only
      let qEnc := (pqKeyIndCodec S).qenc (.genSPK u_id j_recv)
      let stL := projVal gdh1KeyActiveStateTy sK.1
      have hsK : sK = (embedVal gdh1KeyActiveStateTy stL, sK.2) := by rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
      let payE := finPairToNatE S.N_id S.N_recv
        (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)),
          gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _)
      let payL := projVal (.prod .nat .nat)
        (payE.eval (.cons (u_id, j_recv) (.cons (embedVal gdh1KeyActiveStateTy stL, sK.2) (.cons qEnc .nil))))
      have hPotEq : gdhKindPot (embedVal gdh1KeyActiveStateTy stL, sK.2) = 2 * stL.1.2 := by rcases stL with ⟨⟨_, sigB⟩, _⟩; rfl
      change StepSigPot (fun p => gdhKindPot p.2)
        ((liftSigDdhNoFgArm S payE (gdhKindGenSpkLegH f.kOn)).eval (.cons (u_id, j_recv) (.cons sK (.cons qEnc .nil)))) (gdhKindPot sK)
      rw [hsK, hPotEq, noFgArm_eval S payE (gdhKindGenSpkLegH f.kOn) (gdhKindGenSpkLegH_unsup f.kOn)
        (u_id, j_recv) stL sK.2 qEnc payL (embedVal_projVal (.prod .nat .nat) _).symm]
      exact stepSigPot_map (potA := fun r => 2 * r.2.1.2) _
        (fun r => by rcases r with ⟨_, ⟨⟨_, sigB'⟩, _⟩⟩; exact le_rfl)
        (gdhKindGenSpkLegH_sigPot f.kOn stL payL)
    · refine gdhNoFgLeg_sigPot S _ _ (gdhKindGenOpkLeg_unsup f.kOn)
        (by simp [gdhKindGenOpkLeg, genOpkActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries])
        (fun _ _ _ hr => by
          unfold gdhKindGenOpkLeg genOpkActiveGdhB at hr; simp only [letV, bindV, Comp.eval, pure_bind] at hr
          split_ifs at hr
          · simp [Expr.eval, v] at hr; subst hr; rfl
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; obtain ⟨_, _, _, _, rfl⟩ := hr; rfl) _ sK _
    · refine gdhSessLeg_sigPot S _ _ (gdhKindInitiateSessLegH_unsup S f true)
        (by simp [gdhKindInitiateSessLegH, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries])
        (fun _ _ _ _ hr => by unfold gdhKindInitiateSessLegH at hr; simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; obtain ⟨_, _, rfl⟩ := hr; rfl) _ sK _
    · refine gdhSessLeg_sigPot S _ _ (gdhKindInitiateSessLegH_unsup S f false)
        (by simp [gdhKindInitiateSessLegH, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries])
        (fun _ _ _ _ hr => by unfold gdhKindInitiateSessLegH at hr; simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; obtain ⟨_, _, rfl⟩ := hr; rfl) _ sK _
    · refine gdhSessLeg_sigPot S _ _ (gdhKindAcceptOpkSessLegH_unsup S f)
        (by simp [gdhKindAcceptOpkSessLegH, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries])
        (fun _ _ _ _ hr => by unfold gdhKindAcceptOpkSessLegH at hr; simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; obtain ⟨_, _, rfl⟩ := hr; rfl) _ sK _
    · refine gdhSessLeg_sigPot S _ _ (gdhKindAcceptNoOpkSessLegH_unsup S f)
        (by simp [gdhKindAcceptNoOpkSessLegH, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries])
        (fun _ _ _ _ hr => by unfold gdhKindAcceptNoOpkSessLegH at hr; simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr; obtain ⟨_, _, rfl⟩ := hr; rfl) _ sK _
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapBase2_unsup, testB_unsup]) _ _
    · have hRoZ : (gdhKindRoArm S f).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
        unfold gdhKindRoArm; simp only [runAt2, Comp.queries, compRename_queries', roParsedShadowAtomicC_sig_zero f, Nat.add_zero]
      refine stepSigPot_of_zero (atomicComp_sigZero (gdhKindRoArm S f) hRoZ _) fun out hout => ?_
      unfold gdhKindRoArm at hout; simp only [Comp.eval, runAt2_eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨_, _, rfl⟩ := hout; exact le_rfl
    · exact stepSigPot_of_zero (by simp [Comp.eval]) (fun out hout => by
        simp [Comp.eval, Expr.eval, Expr.v1] at hout; subst hout; exact le_rfl)
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapBase2_unsup, revealB_unsup]) _ _
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapSim2_unsup, registerGdhB_unsup]) _ _
    · exact hWrap _ _ (fun _ _ _ _ => by rw [wrapBase2_unsup, revealSpkB_unsup]) _ _
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
  refine (isQueryBoundP_bind (m := 2 * min S.N_spk_tot S.N_recv)
    (atomicComp_sigZero _ hInitZ (.cons (U, V) .nil)) fun p hp => ?_).mono (by omega)
  refine (isQueryBoundP_bind (m := 0)
    ((simulateQ_handlerImpl_sigPot pqSigAndDdh_fwdU_sigBound gdhKindPot
      (gdh1KeyKindHandleCH S b) hStep (A p.1) p.2).mono (hInitPot p hp))
    fun q _ => atomicComp_sigZero _ hFinZ (.cons q.2 (.cons q.1 .nil))).mono (by omega)

end HoistedSigBounds

/-! ## 3. Direct semantic `isDdhChalQuery` bounds on `sig` & `gdh` hoisted programs -/

section HoistedDdhBounds

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-- Monotone bilinear shadow DDH potential tracking `L = |fgL|` and `S = |fgSess|`. -/
@[expose] def shadowDdhPhi (L S r_rem s_rem : ℕ) : ℕ :=
  4 * r_rem * S + 4 * s_rem * L + 4 * r_rem * s_rem + 2 * s_rem * (s_rem - 1)

private theorem shadowDdhPhi_zero (M_ro M_sess : ℕ) :
    shadowDdhPhi 0 0 M_ro M_sess = 4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1) := by
  simp [shadowDdhPhi]

private theorem shadowDdhPhi_mono {L₁ L₂ S₁ S₂ r s : ℕ} (hL : L₁ ≤ L₂) (hS : S₁ ≤ S₂) :
    shadowDdhPhi L₁ S₁ r s ≤ shadowDdhPhi L₂ S₂ r s := by
  unfold shadowDdhPhi
  have h1 := Nat.mul_le_mul_left (4 * r) hS
  have h2 := Nat.mul_le_mul_left (4 * s) hL
  omega

private theorem shadowDdhPhi_ro_step (L S r' s_rem : ℕ) :
    4 * S + shadowDdhPhi (L + 1) S r' s_rem = shadowDdhPhi L S (r' + 1) s_rem := by
  unfold shadowDdhPhi; ring

private theorem shadowDdhPhi_sess_step (L S r_rem s' : ℕ) :
    4 * L + shadowDdhPhi (L + 1) (S + 1) r_rem s' = shadowDdhPhi L S r_rem (s' + 1) := by
  unfold shadowDdhPhi
  rcases s' with _ | k
  · simp; ring
  · simp only [Nat.add_sub_cancel]; ring

private def isRoQ {S : Setup} : KeyIndQuery S → Bool
  | .roQuery _ => true
  | _ => false

private def isSessQ {S : Setup} : KeyIndQuery S → Bool
  | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ | .acceptOPK _ _ _ _ | .acceptNoOPK _ _ _ _ => true
  | _ => false

private def isDdhSimQuery (q : GdhSimSpec.Domain) : Bool := q.isRight

private theorem pqSigAndDdh_ddhW_hw :
    ∀ (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote),
      isDdhChalQuery (pqSigAndDdhIface.enc g x) = true → 1 ≤ chalIfaceDdhQueryWeight g := by
  rintro (t | (m | ⟨⟩)) x hx <;> simp [isDdhChalQuery, chalIfaceDdhQueryWeight] at hx ⊢

private theorem pqSigAndDdh_fwdU_ddhBound (n : ℕ) :
    (pqSigAndDdhIface.fwdU n).IsQueryBoundP (fun q => isDdhChalQuery q = true) 0 := by
  change IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) _)
    (fun qr => isDdhChalQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isDdhChalQuery]

private theorem gdhIface_ddhW_hw :
    ∀ (g : pqGapDhIface.Tag) (x : (pqGapDhIface.dom g).denote),
      isDdhSimQuery (pqGapDhIface.enc g x) = true → 1 ≤ wDdhGdh g := by
  rintro (t | u) x hx
  · simp [isDdhSimQuery, pqGapDhIface, _root_.SignalPqxdh.LegacyCosted.pqChalIface] at hx
  · cases u; decide

private theorem gdhIface_fwdU_ddhBound (n : ℕ) :
    (pqGapDhIface.fwdU n).IsQueryBoundP (fun q => isDdhSimQuery q = true) 0 := by
  change IsQueryBoundP
    (liftM (OracleSpec.query (spec := GdhSimSpec) (.inl (.inl n))) : OracleComp GdhSimSpec _)
    (fun qr => isDdhSimQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isDdhSimQuery]

private theorem liftGdhToSign_ddhQueryBound {α : Type} (oa : OracleComp GdhSimSpec α) {M : ℕ}
    (h : oa.IsQueryBoundP (fun q => isDdhSimQuery q = true) M) :
    (liftGdhToSign oa).IsQueryBoundP (fun q => isDdhChalQuery q = true) M := by
  induction oa using OracleComp.inductionOn generalizing M with
  | pure _ => simp [liftGdhToSign_pure]
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rw [liftGdhToSign_bind]
      rcases t with bq | dq
      · change ((liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl bq)) :
            OracleComp (PrimBaseSpec + sigAndDdhSpec) _) >>=
          fun u => liftGdhToSign (mx u)).IsQueryBoundP _ _
        rw [isQueryBoundP_query_bind_iff]
        have h0 : isDdhChalQuery (.inl bq) = false := by cases bq <;> rfl
        have h0s : isDdhSimQuery (.inl bq) = false := rfl
        simp only [h0s, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h
        refine ⟨Or.inl (by simp [h0]), fun u => ?_⟩
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact ih u (h u)
      · rcases h.1 with hfalse | hpos
        · exact False.elim (hfalse rfl)
        · rcases M with _ | M
          · omega
          · change ((liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inr (.inr dq))) :
                OracleComp (PrimBaseSpec + sigAndDdhSpec) _) >>=
              fun u => liftGdhToSign (mx u)).IsQueryBoundP _ _
            rw [isQueryBoundP_query_bind_iff]
            have h1 : isDdhChalQuery (.inr (.inr dq)) = true := rfl
            have h1s : isDdhSimQuery (.inr dq) = true := rfl
            simp only [h1s, ↓reduceIte, Nat.add_sub_cancel] at h
            refine ⟨Or.inr (Nat.succ_pos M), fun u => ?_⟩
            simp only [h1, ↓reduceIte, Nat.add_sub_cancel]
            exact ih u (h.2 u)

private theorem liftGdhToSigDdh_eq_liftGdhComp {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    liftGdhToSigDdh c = liftGdhComp c := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | _ => simp_all [liftGdhToSigDdh, liftGdhComp]

private theorem liftGdhToSigDdh_eval_eq {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) (ρ : Env Γ) :
    (liftGdhToSigDdh c).eval ρ = liftGdhToSign (c.eval ρ) := by
  rw [liftGdhToSigDdh_eq_liftGdhComp]
  exact liftGdhComp_eval c ρ

private abbrev lcDdhW := _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
private abbrev lcDdhW1 := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wDdh1Key

private theorem legacySigDdh_ddhW_hw :
    ∀ (g : (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).Tag)
      (x : ((_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).dom g).denote),
      isDdhChalQuery ((_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).enc g x) = true →
        1 ≤ lcDdhW g := by
  rintro (t | (m | ⟨⟩)) x hx <;>
    simp [isDdhChalQuery, lcDdhW, _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface,
      _root_.SignalPqxdh.LegacyCosted.pqChalIface,
      _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle,
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight] at hx ⊢

private theorem legacySigDdh_fwdU_ddhBound (n : ℕ) :
    ((_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).fwdU n).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) 0 := by
  change IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl n))) :
      OracleComp (PrimBaseSpec + sigAndDdhSpec) _)
    (fun qr => isDdhChalQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isDdhChalQuery]

private theorem fgPatchShadowC_chal (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).queries wDdhGdh wsZero =
      4 * kFg := by
  simp [fgPatchShadowC, letV_queries, bindV_queries, findMV_queries, caseOptV_queries,
    entryMatchesC_chal, gPrim_queries_wDdhGdh, Comp.queries]
  omega

private theorem chooseInitRandHC_chal (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy)
    (s : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy) :
    (chooseInitRandHC S K st s).queries wDdhGdh wsZero = 0 := by
  simp [chooseInitRandHC, bindV_queries, caseOptV_queries, gPrim_queries_wDdhGdh, Comp.queries]

private theorem chooseRespRandHC_chal (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy)
    (r : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespEntryTy) :
    (chooseRespRandHC S K st r).queries wDdhGdh wsZero = 0 := by
  simp [chooseRespRandHC, bindV_queries, caseOptV_queries, gPrim_queries_wDdhGdh, Comp.queries]

private theorem initDh1CandHC_chal (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (spkPows : Var Γ₁ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (advPows : Var Γ₂ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (s : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy) :
    (initDh1CandHC S K spkPows advPows s).queries wDdhGdh wsZero = 0 := by
  simp [initDh1CandHC, letV_queries, gPrim_queries_wDdhGdh]

private theorem gdhComp_ddhZero {Γ : List PT} {τ : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) (hc : c.queries wDdhGdh wsZero = 0) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP (fun q => isDdhSimQuery q = true) 0 :=
  (c.queryBound_eval (fun q => isDdhSimQuery q = true) wDdhGdh wsZero
    gdhIface_ddhW_hw gdhIface_fwdU_ddhBound ρ).mono (le_of_eq hc)

private theorem gdhZero_bind_ddh {Γ : List PT} {τ : PT} {β : Type}
    (c : Comp pqxdhOps pqGapDhIface Γ τ) (ρ : Env Γ)
    (k : τ.denote → OracleComp GdhSimSpec β) {M : ℕ}
    (hc : c.queries wDdhGdh wsZero = 0)
    (hk : ∀ x ∈ support (c.eval ρ), (k x).IsQueryBoundP (fun q => isDdhSimQuery q = true) M) :
    (c.eval ρ >>= k).IsQueryBoundP (fun q => isDdhSimQuery q = true) M := by
  simpa using isQueryBoundP_bind (gdhComp_ddhZero c hc ρ) hk

private theorem fgPatchShadowC_ddhStep (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) (ρ : Env Δ) :
    ((fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).eval ρ).IsQueryBoundP
        (fun q => isDdhSimQuery q = true) (4 * (fgL.eval ρ).length) ∧
      ∀ r ∈ support ((fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).eval ρ),
        r.2.1.length ≤ (fgL.eval ρ).length + 1 ∧
        r.2.2.1.length ≤ (fgSess.eval ρ).length + 1 := by
  unfold fgPatchShadowC
  simp only [letV, bindV, findMV, caseOptV, Comp.eval, pure_bind]
  let packVal : (Ty.prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat) : PT).denote :=
    (fgL.eval ρ, (fgSess.eval ρ, ctr.eval ρ))
  have hFind : (findML
      (fun e => (entryMatchesC (Δ := fgPatchEntryTy ::
          Ty.prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat) :: Δ)
          pos1 pos2 pos3 pos4? ss .zero).eval
        (.cons e (.cons packVal ρ)))
      ((fgL.eval ρ).take kFg)).IsQueryBoundP
        (fun q => isDdhSimQuery q = true) (4 * (fgL.eval ρ).length) := by
    refine (findML_queryBound (k := 4) _ (fun e => ?_) ((fgL.eval ρ).take kFg)).mono ?_
    · exact ((entryMatchesC (Δ := fgPatchEntryTy ::
          Ty.prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat) :: Δ)
          pos1 pos2 pos3 pos4? ss .zero).queryBound_eval
        (fun q => isDdhSimQuery q = true) wDdhGdh wsZero gdhIface_ddhW_hw gdhIface_fwdU_ddhBound
        (.cons e (.cons packVal ρ))).mono (by rw [entryMatchesC_chal])
    · have hlen : ((fgL.eval ρ).take kFg).length ≤ (fgL.eval ρ).length := by simp
      exact (Nat.mul_le_mul_right 4 hlen).trans (by omega)
  refine ⟨(isQueryBoundP_bind (m := 0) hFind fun hit _ => ?_).mono (by omega), fun r hr => ?_⟩
  · rcases hit with _ | e
    · dsimp only [Expr.eval, v, Ext.refl_wk', Env.get_zero', Comp.eval]
      exact gdhZero_bind_ddh _ _ _ (gPrim_queries_wDdhGdh sDrKey96)
        fun _ _ => isQueryBoundP_pure _ _ 0
    · dsimp only [Expr.eval, v, Ext.refl_wk', Env.get_zero', Comp.eval]
      exact isQueryBoundP_pure _ _ 0
  · rw [mem_support_bind_iff] at hr
    obtain ⟨hit, _, hr⟩ := hr
    rcases hit with _ | e
    · dsimp only [Expr.eval, v, Ext.refl_wk', Env.get_zero', Comp.eval] at hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr
      simp [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
    · dsimp only [Expr.eval, v, Ext.refl_wk', Env.get_zero', Comp.eval] at hr
      simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']

private theorem liftGdhAtomic_ddh_le {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhAtomic gdhLift1Key c).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      c.queries wDdhGdh wsZero := by
  unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
  refine (mapComp_queries_le tlSigDdhKeyInd lcDdhW1 lcZeroWS1
    chalIfaceDdhQueryWeight tlSigDdhKeyInd_ddhW (liftGdhComp c)).trans ?_
  rw [liftGdhComp_queries_ddh]

private theorem embedVal_list_length {τ : PT} (xs : List τ.denote) :
    (embedVal (.list τ) xs).length = xs.length := by
  simp [embedVal]

private theorem projVal_list_length {τ : PT} (xs : (embedTy (.list τ)).denote) :
    (projVal (.list τ) xs).length = xs.length := by
  simp [projVal]

private theorem embedVal_prod {a b : PT} (x : (Ty.prod a b : PT).denote) :
    embedVal (.prod a b) x = (embedVal a x.1, embedVal b x.2) := rfl

private theorem projVal_sim_fgL_len (smA : (embedTy simTy).denote) :
    (projVal simTy smA).2.1.length = smA.2.1.length := by
  rcases smA with ⟨_, ⟨fgL, ⟨_, ⟨_, _⟩⟩⟩⟩
  exact projVal_list_length fgL

private theorem roHitRespSimE_fgL_len
    (dk : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy).denote)
    (smA : (embedTy simTy).denote) (sec : (PB 192).denote) :
    ((mapExpr roHitRespSimE).eval (.cons dk (.cons smA (.cons sec .nil)))).2.2.1.length =
      smA.2.1.length := by
  have hEnv : (Env.cons dk (.cons smA (.cons sec .nil)) :
      Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy, embedTy simTy, PB 192]) =
      embedEnv (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy dk)
        (.cons (projVal simTy smA)
          (.cons (projVal (_root_.SignalPqxdh.LegacyCosted.B 192) sec) .nil))) := by
    simp [embedEnv, embedVal_projVal]
  rw [hEnv, Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr_eval]
  simp only [roHitRespSimE, Expr.eval, smUpd, smMk, smFgL, v, Ext.refl_wk',
    Env.get_zero', Env.get_succ', embedVal_prod]
  rw [embedVal_list_length, projVal_sim_fgL_len]

private theorem rawMissRespSimE_fgL_len
    (dk : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy).denote)
    (smA : (embedTy simTy).denote) (sec : (PB 192).denote) :
    ((mapExpr rawMissRespSimE).eval (.cons dk (.cons smA (.cons sec .nil)))).2.2.1.length =
      smA.2.1.length := by
  have hEnv : (Env.cons dk (.cons smA (.cons sec .nil)) :
      Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy, embedTy simTy, PB 192]) =
      embedEnv (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy dk)
        (.cons (projVal simTy smA)
          (.cons (projVal (_root_.SignalPqxdh.LegacyCosted.B 192) sec) .nil))) := by
    simp [embedEnv, embedVal_projVal]
  rw [hEnv, Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr_eval]
  simp only [rawMissRespSimE, Expr.eval, smUpd, smMk, smFgL, v, Ext.refl_wk',
    Env.get_zero', Env.get_succ', embedVal_prod]
  rw [embedVal_list_length, projVal_sim_fgL_len]

private theorem parsedMissRespSimE_fgL_len
    (dk : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy).denote)
    (pack : (embedTy roPosPackTy).denote) (smA : (embedTy simTy).denote) (sec : (PB 192).denote) :
    ((mapExpr parsedMissRespSimE).eval
      (.cons dk (.cons pack (.cons smA (.cons sec .nil))))).2.2.1.length =
      smA.2.1.length + 1 := by
  have hEnv : (Env.cons dk (.cons pack (.cons smA (.cons sec .nil))) :
      Env [embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy,
        embedTy roPosPackTy, embedTy simTy, PB 192]) =
      embedEnv (.cons (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy dk)
        (.cons (projVal roPosPackTy pack)
          (.cons (projVal simTy smA)
            (.cons (projVal (_root_.SignalPqxdh.LegacyCosted.B 192) sec) .nil)))) := by
    simp [embedEnv, embedVal_projVal]
  rw [hEnv, Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr_eval]
  simp only [parsedMissRespSimE, Expr.eval, smUpd, smMk, smFgL, v, Ext.refl_wk',
    Env.get_zero', Env.get_succ', embedVal_prod]
  rw [embedVal_list_length, List.length_cons, projVal_sim_fgL_len]

private theorem roRawFallbackShadowAtomicC_ddhStep (f : KeyIndKFuels)
    (sSh : simShadowAtomicTy.denote) (sec : (PB 192).denote) :
    ((roRawFallbackShadowAtomicC gdhLift1Key f).eval (.cons sSh (.cons sec .nil))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) (4 * sSh.2.1.length) ∧
      ∀ out ∈ support ((roRawFallbackShadowAtomicC gdhLift1Key f).eval (.cons sSh (.cons sec .nil))),
        out.2.1.2.1.length ≤ sSh.1.2.1.length + 1 ∧
        out.2.2.1.length ≤ sSh.2.1.length := by
  have hRawZ : (roRawFallbackShadowAtomicC gdhLift1Key f).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := by
    unfold roRawFallbackShadowAtomicC sampleDrKey96LiftC
    simp [runAt3, Comp.queries, avlSearchB192C_queries, avlInsertAtPathC_queries]
    rfl
  refine ⟨((roRawFallbackShadowAtomicC gdhLift1Key f).queryBound_eval
      (fun q => isDdhChalQuery q = true) chalIfaceDdhQueryWeight samplerZeroQueryWeight
      pqSigAndDdh_ddhW_hw pqSigAndDdh_fwdU_ddhBound _).mono (by rw [hRawZ]; omega),
    fun out hout => ?_⟩
  unfold roRawFallbackShadowAtomicC at hout
  rw [Comp.eval, mem_support_bind_iff] at hout
  obtain ⟨sr, _, hout⟩ := hout
  rcases sr with ⟨_ | hit, path⟩
  · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      runAt3_eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨dk, _, _, _, rfl⟩ := hout
    rw [rawMissRespSimE_fgL_len]
    exact ⟨Nat.le_succ _, le_rfl⟩
  · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v2, Expr.v3,
      runAt3_eval, pure_bind, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    rw [roHitRespSimE_fgL_len]
    exact ⟨Nat.le_succ _, le_rfl⟩

private theorem fgSessScanPackC_ddhBound (kOn minIdx : ℕ)
    (pack : (embedTy roPosPackTy).denote) (sessA : (embedTy (.list seqFgEntryTy)).denote) :
    ((liftGdhAtomic gdhLift1Key (fgSessScanPackC kOn)).eval
      (.cons minIdx (.cons pack (.cons sessA .nil)))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * sessA.length) := by
  have hUnsup : (liftGdhComp (fgSessScanPackC kOn)).queries
      tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
    rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase.liftGdhComp_unsupported_keyInd]
    simp [fgSessScanPackC, fgSessScanC, sessScanMinPredC, letV, findMV, Comp.queries,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase.entryMatchesC_unsupported_zero]
  let packL := projVal roPosPackTy pack
  let sessL := projVal (.list seqFgEntryTy) sessA
  have hEnv : (Env.cons minIdx (.cons pack (.cons sessA .nil)) :
      Env [embedTy .nat, embedTy roPosPackTy, embedTy (.list seqFgEntryTy)]) =
      embedEnv (.cons (projVal .nat minIdx) (.cons packL (.cons sessL .nil))) := by
    simp [packL, sessL, embedEnv, embedVal_projVal]
  dsimp only [liftGdhAtomic, gdhLift1Key]
  rw [hEnv, mapComp_eval tlSigDdhKeyInd (liftGdhComp (fgSessScanPackC kOn)) hUnsup,
    liftGdhComp_eval, map_eq_bind_pure_comp]
  have hGdh : ((fgSessScanPackC kOn).eval
      (.cons (projVal .nat minIdx) (.cons packL (.cons sessL .nil)))).IsQueryBoundP
      (fun q => isDdhSimQuery q = true) (4 * sessA.length) := by
    unfold fgSessScanPackC fgSessScanC
    simp only [letV, findMV, Comp.eval, pure_bind]
    dsimp only [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get]
    refine (findML_queryBound (k := 4) _ (fun se => ?_) (sessL.take kOn)).mono ?_
    · refine ((sessScanMinPredC .zero .zero .zero .zero .zero .zero .zero).queryBound_eval
        (fun q => isDdhSimQuery q = true) wDdhGdh wsZero gdhIface_ddhW_hw gdhIface_fwdU_ddhBound
        _).mono ?_
      simp only [sessScanMinPredC, letV_queries, Comp.queries]
      rw [entryMatchesC_chal]
      omega
    · have hlen : (sessL.take kOn).length ≤ sessA.length := by
        have h1 : (sessL.take kOn).length ≤ sessL.length := by simp
        exact h1.trans (le_of_eq (projVal_list_length sessA))
      exact (Nat.mul_le_mul_right 4 hlen).trans (by omega)
  exact (isQueryBoundP_bind (m := 0) (liftGdhToSign_ddhQueryBound _ hGdh)
    fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

private theorem comp_ite_eval {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Expr pqAtomicOps Γ .bool)
    (t e : Comp pqAtomicOps pqSigAndDdhIface Γ τ) (ρ : Env Γ) :
    (Comp.ite c t e).eval ρ = if c.eval ρ then t.eval ρ else e.eval ρ := rfl

private theorem comp_bind_eval {Γ : List (Ty pqAtomicSig)} {α β : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ α)
    (k : Comp pqAtomicOps pqSigAndDdhIface (α :: Γ) β) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = c.eval ρ >>= fun x => k.eval (.cons x ρ) := rfl

private theorem roParsedPostPosShadowAtomicC_ddhStep (f : KeyIndKFuels)
    (pack : (embedTy roPosPackTy).denote) (sSh : simShadowAtomicTy.denote) (sec : (PB 192).denote) :
    ((roParsedPostPosShadowAtomicC gdhLift1Key f).eval
        (.cons pack (.cons sSh (.cons sec .nil)))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * sSh.2.1.length) ∧
    ∀ out ∈ support ((roParsedPostPosShadowAtomicC gdhLift1Key f).eval
        (.cons pack (.cons sSh (.cons sec .nil)))),
      out.2.1.2.1.length ≤ sSh.1.2.1.length + 1 ∧
      out.2.2.1.length ≤ sSh.2.1.length := by
  unfold roParsedPostPosShadowAtomicC
  refine ⟨?_, fun out hout => ?_⟩
  · rw [comp_bind_eval]
    refine (isQueryBoundP_bind (m := 4 * sSh.2.1.length)
      ((avlSearchB192C f.kAvl _ _).queryBound_eval _ chalIfaceDdhQueryWeight samplerZeroQueryWeight
        pqSigAndDdh_ddhW_hw pqSigAndDdh_fwdU_ddhBound _ |>.mono (by rw [avlSearchB192C_queries]))
      fun sr _ => ?_).mono (by omega)
    dsimp only
    rw [comp_bind_eval, runAt3_eval]
    refine (isQueryBoundP_bind (m := 0)
      (by simpa [Expr.eval, Expr.v1, Expr.v2, Env.get] using fgSessScanPackC_ddhBound f.kOn _ pack sSh.2.1)
      fun sc _ => ?_).mono (by omega)
    rcases sc with _ | scHit
    · rcases sr with ⟨_ | hit, path⟩
      · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1]
        have hSmpZ : ∀ {Γ}, (sampleDrKey96LiftC gdhLift1Key (Γ := Γ)).queries
            chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := by
          intro Γ; unfold sampleDrKey96LiftC; rw [compRename_queries']; rfl
        refine (isQueryBoundP_bind (m := 0)
          ((sampleDrKey96LiftC gdhLift1Key).queryBound_eval _
            chalIfaceDdhQueryWeight samplerZeroQueryWeight pqSigAndDdh_ddhW_hw
            pqSigAndDdh_fwdU_ddhBound _ |>.mono (by rw [hSmpZ])) fun _ _ => ?_).mono (by omega)
        refine (isQueryBoundP_bind (m := 0)
          ((avlInsertAtPathC f.kAvl _ _ _ _).queryBound_eval _
            chalIfaceDdhQueryWeight samplerZeroQueryWeight pqSigAndDdh_ddhW_hw
            pqSigAndDdh_fwdU_ddhBound _ |>.mono (by rw [avlInsertAtPathC_queries]))
          fun _ _ => ?_).mono (by omega)
        simp [runAt4_eval, Comp.eval]
      · simp [Comp.eval, Expr.eval, Expr.v0, Expr.v1, runAt3_eval]
    · simp [Comp.eval, Expr.eval, Expr.v0, runAt3_eval]
  · rw [comp_bind_eval, mem_support_bind_iff] at hout
    obtain ⟨sr, _, hout⟩ := hout
    dsimp only at hout
    rw [comp_bind_eval, runAt3_eval, mem_support_bind_iff] at hout
    obtain ⟨sc, _, hout⟩ := hout
    rcases sc with _ | scHit
    · rcases sr with ⟨_ | hit, path⟩
      · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, runAt4_eval, pure_bind,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
        obtain ⟨dk, _, _, _, rfl⟩ := hout
        rw [parsedMissRespSimE_fgL_len]
        exact ⟨le_rfl, le_rfl⟩
      · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, runAt3_eval, pure_bind,
          support_pure, Set.mem_singleton_iff] at hout
        subst hout
        rw [roHitRespSimE_fgL_len]
        exact ⟨Nat.le_succ _, le_rfl⟩
    · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, runAt3_eval, pure_bind,
        support_pure, Set.mem_singleton_iff] at hout
      subst hout
      rw [roHitRespSimE_fgL_len]
      exact ⟨Nat.le_succ _, le_rfl⟩

private theorem atomicComp_ddhZero {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ τ)
    (hc : c.queries chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP (fun q => isDdhChalQuery q = true) 0 :=
  (c.queryBound_eval (fun q => isDdhChalQuery q = true) chalIfaceDdhQueryWeight
    samplerZeroQueryWeight pqSigAndDdh_ddhW_hw pqSigAndDdh_fwdU_ddhBound ρ).mono (le_of_eq hc)

private theorem roParsedPrePos160_ddhZero (eVal : (PB 192).denote) :
    ((liftGdhAtomic gdhLift1Key
      (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).eval (.cons eVal .nil)).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) 0 := by
  have hPreZ : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((liftGdhAtomic_ddh_le _).trans
      (by simp [roParsedPrePos160C, bindV_queries, letV_queries, mkSecretPosC_chal, Comp.queries]))
  exact atomicComp_ddhZero _ hPreZ (.cons eVal .nil)

private theorem roParsedPrePos192_ddhZero (eVal : (PB 192).denote) :
    ((liftGdhAtomic gdhLift1Key
      (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).eval (.cons eVal .nil)).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) 0 := by
  have hPreZ : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((liftGdhAtomic_ddh_le _).trans
      (by simp [roParsedPrePos192C, bindV_queries, letV_queries, mkSecretPosC_chal, Comp.queries]))
  exact atomicComp_ddhZero _ hPreZ (.cons eVal .nil)

private theorem roParsedBranch_ddhStep (f : KeyIndKFuels)
    (pre : Comp pqAtomicOps pqSigAndDdhIface [PB 192] (embedTy roPosPackTy))
    (hPre : ∀ eVal, (pre.eval (.cons eVal .nil)).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) 0)
    (sSh : simShadowAtomicTy.denote) (sec : (PB 192).denote) :
    ((Comp.bind (runAt1 .v1 pre)
        (runAt3 .v0 .v1 .v2 (roParsedPostPosShadowAtomicC gdhLift1Key f))).eval
      (.cons sSh (.cons sec .nil))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) (4 * sSh.2.1.length) ∧
      ∀ out ∈ support ((Comp.bind (runAt1 .v1 pre)
          (runAt3 .v0 .v1 .v2 (roParsedPostPosShadowAtomicC gdhLift1Key f))).eval
        (.cons sSh (.cons sec .nil))),
        out.2.1.2.1.length ≤ sSh.1.2.1.length + 1 ∧
        out.2.2.1.length ≤ sSh.2.1.length := by
  rw [comp_bind_eval, runAt1_eval']
  refine ⟨(isQueryBoundP_bind (m := 4 * sSh.2.1.length) (hPre _)
    fun pack _ => ?_).mono (by omega), fun out hout => ?_⟩
  · rw [runAt3_eval]
    dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2]
    exact (roParsedPostPosShadowAtomicC_ddhStep f pack sSh sec).1
  · rw [mem_support_bind_iff] at hout
    obtain ⟨pack, _, hout⟩ := hout
    rw [runAt3_eval] at hout
    dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2] at hout
    exact (roParsedPostPosShadowAtomicC_ddhStep f pack sSh sec).2 out hout

private theorem roParsedShadowAtomicC_ddhStep (f : KeyIndKFuels)
    (sSh : simShadowAtomicTy.denote) (sec : (PB 192).denote) :
    ((roParsedShadowAtomicC gdhLift1Key f).eval (.cons sSh (.cons sec .nil))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) (4 * sSh.2.1.length) ∧
      ∀ out ∈ support ((roParsedShadowAtomicC gdhLift1Key f).eval (.cons sSh (.cons sec .nil))),
        out.2.1.2.1.length ≤ sSh.1.2.1.length + 1 ∧
        out.2.2.1.length ≤ sSh.2.1.length := by
  unfold roParsedShadowAtomicC
  dsimp only
  rw [comp_ite_eval]; split_ifs
  · exact roRawFallbackShadowAtomicC_ddhStep f sSh sec
  · rw [comp_ite_eval]; split_ifs
    · exact roParsedBranch_ddhStep f _ roParsedPrePos160_ddhZero sSh sec
    · rw [comp_ite_eval]; split_ifs
      · exact roParsedBranch_ddhStep f _ roParsedPrePos192_ddhZero sSh sec
      · exact roRawFallbackShadowAtomicC_ddhStep f sSh sec

private theorem simulateQ_handlerImpl_shadowDdhPhi {S : Setup} {σ : Ty pqAtomicSig}
    (lenL lenS : σ.denote → ℕ)
    (hnd : Comp pqAtomicOps pqSigAndDdhIface [σ, (pqKeyIndCodec S).Q] (.prod (pqKeyIndCodec S).R σ))
    (hRo : ∀ st gq, isRoQ gq = true →
      (hnd.eval (.cons st (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) (4 * lenS st) ∧
      ∀ p ∈ support (hnd.eval (.cons st (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
        lenL p.2 ≤ lenL st + 1 ∧ lenS p.2 ≤ lenS st)
    (hSess : ∀ st gq, isSessQ gq = true →
      (hnd.eval (.cons st (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) (4 * lenL st) ∧
      ∀ p ∈ support (hnd.eval (.cons st (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
        lenL p.2 ≤ lenL st + 1 ∧ lenS p.2 ≤ lenS st + 1)
    (hOther : ∀ st gq, isRoQ gq = false → isSessQ gq = false →
      (hnd.eval (.cons st (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) 0 ∧
      ∀ p ∈ support (hnd.eval (.cons st (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
        lenL p.2 ≤ lenL st ∧ lenS p.2 ≤ lenS st)
    {α : Type} (oa : OracleComp (unifSpec + keyIndSpec S) α) :
    ∀ (r_rem s_rem : ℕ) (st : σ.denote),
      oa.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) r_rem →
      oa.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) s_rem →
      ((simulateQ (handlerImpl (C := pqKeyIndCodec S) hnd) oa).run st).IsQueryBoundP
        (fun q => isDdhChalQuery q = true)
        (shadowDdhPhi (lenL st) (lenS st) r_rem s_rem) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro r_rem s_rem st _ _; simp
  | query_bind t mx ih =>
      intro r_rem s_rem st hR_oa hS_oa
      rw [isQueryBoundP_query_bind_iff] at hR_oa hS_oa
      rw [run_simulateQ_stateT_query_bind]
      rcases t with uq | gq
      · change ((StateT.lift (pqSigAndDdhIface.fwdU uq)).run st >>= _) |>.IsQueryBoundP _ _
        rw [StateT.run_lift]
        simp only [bind_assoc, pure_bind]
        exact (isQueryBoundP_bind (m := shadowDdhPhi (lenL st) (lenS st) r_rem s_rem)
          (pqSigAndDdh_fwdU_ddhBound uq) fun v _ =>
          ih v r_rem s_rem st
            (by simpa [onGame] using hR_oa.2 v)
            (by simpa [onGame] using hS_oa.2 v)).mono (by omega)
      · dsimp only [handlerImpl, StateT.run, StateT.mk]
        simp only [bind_assoc, pure_bind]
        cases hR : isRoQ gq
        · cases hS : isSessQ gq
          · obtain ⟨hq0, hpost⟩ := hOther st gq hR hS
            refine (isQueryBoundP_bind (m := shadowDdhPhi (lenL st) (lenS st) r_rem s_rem)
              hq0 fun p hp => ?_).mono (by omega)
            obtain ⟨hL', hS'⟩ := hpost p hp
            exact (ih ((pqKeyIndCodec S).rdec gq p.1) r_rem s_rem p.2
              (by simpa [onGame, hR] using hR_oa.2 _)
              (by simpa [onGame, hS] using hS_oa.2 _)).mono (shadowDdhPhi_mono hL' hS')
          · have hPos : 0 < s_rem := hS_oa.1.resolve_left (by simp [onGame, hS])
            obtain ⟨s', rfl⟩ : ∃ s', s_rem = s' + 1 := ⟨s_rem - 1, by omega⟩
            obtain ⟨hqS, hpost⟩ := hSess st gq hS
            refine (isQueryBoundP_bind
              (m := shadowDdhPhi (lenL st + 1) (lenS st + 1) r_rem s') hqS fun p hp => ?_).mono
              (le_of_eq (shadowDdhPhi_sess_step (lenL st) (lenS st) r_rem s'))
            obtain ⟨hL', hS'⟩ := hpost p hp
            exact (ih ((pqKeyIndCodec S).rdec gq p.1) r_rem s' p.2
              (by simpa [onGame, hR] using hR_oa.2 _)
              (by simpa [onGame, hS] using hS_oa.2 _)).mono (shadowDdhPhi_mono hL' hS')
        · have hS : isSessQ gq = false := by
            (cases gq <;> simp only [isRoQ, Bool.false_eq_true] at hR); rfl
          have hPos : 0 < r_rem := hR_oa.1.resolve_left (by simp [onGame, hR])
          obtain ⟨r', rfl⟩ : ∃ r', r_rem = r' + 1 := ⟨r_rem - 1, by omega⟩
          obtain ⟨hqR, hpost⟩ := hRo st gq hR
          refine (isQueryBoundP_bind
            (m := shadowDdhPhi (lenL st + 1) (lenS st) r' s_rem) hqR fun p hp => ?_).mono
            (le_of_eq (shadowDdhPhi_ro_step (lenL st) (lenS st) r' s_rem))
          obtain ⟨hL', hS'⟩ := hpost p hp
          exact (ih ((pqKeyIndCodec S).rdec gq p.1) r' s_rem p.2
            (by simpa [onGame, hR] using hR_oa.2 _)
            (by simpa [onGame, hS] using hS_oa.2 _)).mono (shadowDdhPhi_mono hL' hS')

private def GdhStepSpec {α : Type} (M : ℕ) (P : α → Prop)
    (oa : OracleComp GdhSimSpec α) : Prop :=
  oa.IsQueryBoundP (fun q => isDdhSimQuery q = true) M ∧ ∀ r ∈ support oa, P r

private theorem gdhStep_ret {Γ : List PT} {τ : PT} {M : ℕ} {P : τ.denote → Prop}
    (e : Expr pqxdhOps Γ τ) (ρ : Env Γ) (hP : P (e.eval ρ)) :
    GdhStepSpec M P ((Comp.ret (I := pqGapDhIface) e).eval ρ) :=
  ⟨isQueryBoundP_pure _ _ M, fun r hr => by
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hr
    exact hr ▸ hP⟩

private theorem gdhStep_ite {Γ : List PT} {τ : PT} {M : ℕ} {P : τ.denote → Prop}
    (b : Expr pqxdhOps Γ .bool) (t f : Comp pqxdhOps pqGapDhIface Γ τ) (ρ : Env Γ)
    (ht : GdhStepSpec M P (t.eval ρ)) (hf : GdhStepSpec M P (f.eval ρ)) :
    GdhStepSpec M P ((Comp.ite b t f).eval ρ) := by
  change GdhStepSpec M P (if b.eval ρ then t.eval ρ else f.eval ρ)
  split_ifs
  · exact ht
  · exact hf

private theorem gdhStep_letV {Γ : List PT} {τ₁ τ₂ : PT} {M : ℕ} {P : τ₂.denote → Prop}
    (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂) (ρ : Env Γ)
    (hk : ∀ x, x = e.eval ρ → GdhStepSpec M P ((k .zero).eval (.cons x ρ))) :
    GdhStepSpec M P ((letV e k).eval ρ) := by
  change GdhStepSpec M P (pure (e.eval ρ) >>= fun x => (k .zero).eval (.cons x ρ))
  rw [pure_bind]
  exact hk (e.eval ρ) rfl

private theorem gdhStep_letV' {Γ : List PT} {τ₁ τ₂ : PT} {M : ℕ} {P : τ₂.denote → Prop}
    (e : Expr pqxdhOps Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂) (ρ : Env Γ)
    (hk : ∀ x, GdhStepSpec M P ((k .zero).eval (.cons x ρ))) :
    GdhStepSpec M P ((letV e k).eval ρ) :=
  gdhStep_letV e k ρ (fun x _ => hk x)

private theorem gdhStep_caseOptV {Γ : List PT} {τ₁ τ₂ : PT} {M : ℕ} {P : τ₂.denote → Prop}
    (o : Expr pqxdhOps Γ (.opt τ₁))
    (kn : Comp pqxdhOps pqGapDhIface Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂) (ρ : Env Γ)
    (hn : GdhStepSpec M P (kn.eval ρ))
    (hs : ∀ x, GdhStepSpec M P ((ks .zero).eval (.cons x ρ))) :
    GdhStepSpec M P ((caseOptV o kn ks).eval ρ) := by
  unfold caseOptV; dsimp only [Comp.eval]
  cases o.eval ρ with
  | none => exact hn
  | some x => exact hs x

private theorem gdhStep_bindV_zero {Γ : List PT} {τ₁ τ₂ : PT} {M : ℕ} {P : τ₂.denote → Prop}
    (c : Comp pqxdhOps pqGapDhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂) (ρ : Env Γ)
    (hc : c.queries wDdhGdh wsZero = 0)
    (hk : ∀ x, GdhStepSpec M P ((k .zero).eval (.cons x ρ))) :
    GdhStepSpec M P ((bindV c k).eval ρ) := by
  refine ⟨gdhZero_bind_ddh c ρ _ hc (fun x _ => (hk x).1), fun r hr => ?_⟩
  change r ∈ support (c.eval ρ >>= fun x => (k .zero).eval (.cons x ρ)) at hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨x, _, hr⟩ := hr
  exact (hk x).2 r hr

private theorem gdhStep_bindV {Γ : List PT} {τ₁ τ₂ : PT} {M : ℕ}
    {Q : τ₁.denote → Prop} {P : τ₂.denote → Prop}
    (c : Comp pqxdhOps pqGapDhIface Γ τ₁)
    (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ) τ₂) (ρ : Env Γ)
    (hc : GdhStepSpec M Q (c.eval ρ))
    (hk : ∀ x, Q x → GdhStepSpec 0 P ((k .zero).eval (.cons x ρ))) :
    GdhStepSpec M P ((bindV c k).eval ρ) := by
  refine ⟨(isQueryBoundP_bind (m := 0) hc.1 (fun x hx => (hk x (hc.2 x hx)).1)).mono (by omega),
    fun r hr => ?_⟩
  change r ∈ support (c.eval ρ >>= fun x => (k .zero).eval (.cons x ρ)) at hr
  rw [mem_support_bind_iff] at hr
  obtain ⟨x, hx, hr⟩ := hr
  exact (hk x (hc.2 x hx)).2 r hr

private theorem gdhStep_fgPatch (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γsm Γsh Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γsm Δ] [Ext Γsh Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sm : Var Γsm simTy) (fgSh : Var Γsh fgSessCtrTy)
    (L_sm L_sh : ℕ) (ρ : Env Δ)
    (hSm : (ρ.get (Ext.wk sm)).2.1.length = L_sm)
    (hSh : (ρ.get (Ext.wk fgSh)).1.length = L_sh) :
    GdhStepSpec (4 * L_sm)
      (fun r => r.2.1.length ≤ L_sm + 1 ∧ r.2.2.1.length ≤ L_sh + 1)
      ((fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss
        (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))).eval ρ) := by
  have h := fgPatchShadowC_ddhStep kFg pos1 pos2 pos3 pos4? ss
    (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh)) ρ
  dsimp only [Expr.eval, smFgL, v] at h
  rw [hSm, hSh] at h
  exact h

local macro "gdh_step_walk" : tactic => `(tactic| repeat (first
  | (with_reducible refine gdhStep_letV' _ _ _ fun _ => ?_)
  | (with_reducible refine gdhStep_ite _ _ _ _ (gdhStep_ret _ _ (by
      dsimp only [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
      exact ⟨Nat.le_succ _, Nat.le_succ _⟩)) ?_)
  | (with_reducible refine gdhStep_caseOptV _ _ _ _ (gdhStep_ret _ _ (by
      dsimp only [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
      exact ⟨Nat.le_succ _, Nat.le_succ _⟩)) fun _ => ?_)
  | (with_reducible refine gdhStep_bindV_zero _ _ _ (by first
      | exact gPrim_queries_wDdhGdh _
      | exact computePosC_chal _ _ _ _
      | exact computeOptPosInitC_chal _ _ _
      | exact mkSecretPosC_chal _
      | exact chooseInitRandHC_chal _ _ _ _) fun _ => ?_)))

private theorem initiateGdh2ShadowBH_ddhStep (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty)
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ initQTy) (ρ : Env Δ) :
    ((initiateGdh2ShadowBH S f pa sm bSt fgSh hasOpk x).eval ρ).IsQueryBoundP
        (fun q => isDdhSimQuery q = true) (4 * (ρ.get (Ext.wk sm)).2.1.length) ∧
      ∀ r ∈ support ((initiateGdh2ShadowBH S f pa sm bSt fgSh hasOpk x).eval ρ),
        r.2.1.2.1.length ≤ (ρ.get (Ext.wk sm)).2.1.length + 1 ∧
        r.2.2.1.length ≤ (ρ.get (Ext.wk fgSh)).1.length + 1 := by
  change GdhStepSpec (4 * (ρ.get (Ext.wk sm)).2.1.length)
    (fun r => r.2.1.2.1.length ≤ (ρ.get (Ext.wk sm)).2.1.length + 1 ∧
      r.2.2.1.length ≤ (ρ.get (Ext.wk fgSh)).1.length + 1)
    ((initiateGdh2ShadowBH S f pa sm bSt fgSh hasOpk x).eval ρ)
  unfold initiateGdh2ShadowBH
  gdh_step_walk
  refine gdhStep_bindV _ _ _
    (gdhStep_fgPatch f.kFg _ _ _ _ _ sm fgSh (ρ.get (Ext.wk sm)).2.1.length (ρ.get (Ext.wk fgSh)).1.length _
      (by dsimp only [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'])
      (by dsimp only [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']))
    fun patchR hPatch =>
    gdhStep_letV' _ _ _ fun _ => gdhStep_letV _ _ _ fun fgL' hFgL' => gdhStep_letV _ _ _ fun fgSh' hFgSh' =>
    gdhStep_letV' _ _ _ fun _ => gdhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ =>
    gdhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => gdhStep_letV' _ _ _ fun _ =>
    gdhStep_bindV_zero _ _ _ (chooseInitRandHC_chal S _ _ _) fun _ =>
    gdhStep_letV _ _ _ fun smV hSmV => gdhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun fh => gdhStep_ret _ _ ?_
  have hSmLen : smV.2.1 = patchR.2.1 := by
    dsimp only [Expr.eval, smUpd, smMk, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at hSmV hFgL'; rw [hSmV, hFgL']
  have hShEq : fgSh' = patchR.2.2 := by
    dsimp only [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at hFgSh'; exact hFgSh'
  cases fh <;> (dsimp only [eCaseOpt, Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']; rw [hSmLen, hShEq]; exact hPatch)

private theorem initiateGdhActiveShadowInnerBH_ddhStep (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy)
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat) (x : Var Γ₄ initQTy) (ρ : Env Δ) :
    ((initiateGdhActiveShadowInnerBH S f pa sm bSt fgSh sendOpkCnt hasOpk x).eval ρ).IsQueryBoundP
        (fun q => isDdhSimQuery q = true) (4 * (ρ.get (Ext.wk sm)).2.1.length) ∧
      ∀ r ∈ support ((initiateGdhActiveShadowInnerBH S f pa sm bSt fgSh sendOpkCnt hasOpk x).eval ρ),
        r.2.1.1.2.1.length ≤ (ρ.get (Ext.wk sm)).2.1.length + 1 ∧
        r.2.1.2.1.length ≤ (ρ.get (Ext.wk fgSh)).1.length + 1 := by
  change GdhStepSpec (4 * (ρ.get (Ext.wk sm)).2.1.length)
    (fun r => r.2.1.1.2.1.length ≤ (ρ.get (Ext.wk sm)).2.1.length + 1 ∧
      r.2.1.2.1.length ≤ (ρ.get (Ext.wk fgSh)).1.length + 1)
    ((initiateGdhActiveShadowInnerBH S f pa sm bSt fgSh sendOpkCnt hasOpk x).eval ρ)
  unfold initiateGdhActiveShadowInnerBH
  gdh_step_walk
  refine gdhStep_bindV _ _ _
    (gdhStep_fgPatch f.kFg _ _ _ _ _ sm fgSh (ρ.get (Ext.wk sm)).2.1.length (ρ.get (Ext.wk fgSh)).1.length _
      (by dsimp only [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'])
      (by dsimp only [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']))
    fun patchR hPatch =>
    gdhStep_letV' _ _ _ fun _ => gdhStep_letV _ _ _ fun fgL' hFgL' => gdhStep_letV _ _ _ fun fgSh' hFgSh' =>
    gdhStep_letV' _ _ _ fun _ => gdhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ =>
    gdhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun _ => gdhStep_letV' _ _ _ fun _ =>
    gdhStep_bindV_zero _ _ _ (chooseInitRandHC_chal S _ _ _) fun _ =>
    gdhStep_letV _ _ _ fun smV hSmV => gdhStep_letV' _ _ _ fun _ =>
    gdhStep_bindV_zero _ _ _ (gPrim_queries_wDdhGdh _) fun fh => gdhStep_ret _ _ ?_
  have hSmLen : smV.2.1 = patchR.2.1 := by
    dsimp only [Expr.eval, smUpd, smMk, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at hSmV hFgL'; rw [hSmV, hFgL']
  have hShEq : fgSh' = patchR.2.2 := by
    dsimp only [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at hFgSh'; exact hFgSh'
  cases fh <;> (dsimp only [eCaseOpt, Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']; rw [hSmLen, hShEq]; exact hPatch)

private theorem finishAcceptGdhHC_ddhZero (S : Setup) (K : ℕ)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat))
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.opkEntryTy)))
    (usedO' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32
      (.prod _root_.SignalPqxdh.LegacyCosted.U32 (_root_.SignalPqxdh.LegacyCosted.B 32))))))
    (patchR : Var Γ₇ (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy
      (.list fgPatchEntryTy)))
    (ikP8 : Var Γ₈ (_root_.SignalPqxdh.LegacyCosted.B 32)) :
    (finishAcceptGdhHC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8).queries
      wDdhGdh wsZero = 0 := by
  simp [finishAcceptGdhHC, letV_queries, bindV_queries, gPrim_queries_wDdhGdh,
    chooseRespRandHC_chal, Comp.queries]

private theorem finishAcceptGdhHC_fgL (S : Setup) (K : ℕ)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (_root_.SignalPqxdh.LegacyCosted.B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat))
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.opkEntryTy)))
    (usedO' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod _root_.SignalPqxdh.LegacyCosted.U32
      (.prod _root_.SignalPqxdh.LegacyCosted.U32 (_root_.SignalPqxdh.LegacyCosted.B 32))))))
    (patchR : Var Γ₇ (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.drKeyTy
      (.list fgPatchEntryTy)))
    (ikP8 : Var Γ₈ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Δ)
    (accRes : (Ty.prod keyIndRespTy simTy : PT).denote)
    (hacc : accRes ∈ support
      ((finishAcceptGdhHC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8).eval ρ)) :
    accRes.2.2.1 = (ρ.get (Ext.wk patchR)).2 := by
  unfold finishAcceptGdhHC at hacc
  simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hacc
  obtain ⟨_, _, _, _, rfl⟩ := hacc
  simp only [Expr.eval, eCaseOpt, smUpd, smMk, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
  split <;> rfl

local macro "gdh_accept_tail" f:ident sm:ident fgSh:ident rho:ident : tactic => `(tactic| (
  refine gdhStep_bindV _ _ _
    (gdhStep_fgPatch ($f).kFg _ _ _ _ _ $sm $fgSh (($rho).get (Ext.wk $sm)).2.1.length (($rho).get (Ext.wk $fgSh)).1.length _
      (by dsimp only [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'])
      (by dsimp only [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']))
    fun _ hPatch =>
    gdhStep_letV _ _ _ fun _ hPatchR =>
    gdhStep_bindV _ _ _
      ⟨gdhComp_ddhZero _ (finishAcceptGdhHC_ddhZero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _,
       fun accRes hAcc => finishAcceptGdhHC_fgL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ accRes hAcc⟩
      fun _ hAcc =>
    gdhStep_ret _ _ (by
      dsimp only [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at hPatchR hAcc ⊢
      rw [hAcc, hPatchR]; exact hPatch)))

private theorem acceptOpkGdh2ShadowBH_ddhStep (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty)
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ) :
    ((acceptOpkGdh2ShadowBH S f pa sm bSt fgSh x).eval ρ).IsQueryBoundP
        (fun q => isDdhSimQuery q = true) (4 * (ρ.get (Ext.wk sm)).2.1.length) ∧
      ∀ r ∈ support ((acceptOpkGdh2ShadowBH S f pa sm bSt fgSh x).eval ρ),
        r.2.1.2.1.length ≤ (ρ.get (Ext.wk sm)).2.1.length + 1 ∧
        r.2.2.1.length ≤ (ρ.get (Ext.wk fgSh)).1.length + 1 := by
  change GdhStepSpec (4 * (ρ.get (Ext.wk sm)).2.1.length)
    (fun r => r.2.1.2.1.length ≤ (ρ.get (Ext.wk sm)).2.1.length + 1 ∧
      r.2.2.1.length ≤ (ρ.get (Ext.wk fgSh)).1.length + 1)
    ((acceptOpkGdh2ShadowBH S f pa sm bSt fgSh x).eval ρ)
  unfold acceptOpkGdh2ShadowBH acceptOpkGdhCoreShadowBH
  gdh_step_walk
  apply gdhStep_ite <;> (gdh_step_walk; gdh_accept_tail f sm fgSh ρ)

private theorem acceptNoOpkGdhShadowBH_ddhStep (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ) :
    ((acceptNoOpkGdhShadowBH S f sm bSt fgSh x).eval ρ).IsQueryBoundP
        (fun q => isDdhSimQuery q = true) (4 * (ρ.get (Ext.wk sm)).2.1.length) ∧
      ∀ r ∈ support ((acceptNoOpkGdhShadowBH S f sm bSt fgSh x).eval ρ),
        r.2.1.2.1.length ≤ (ρ.get (Ext.wk sm)).2.1.length + 1 ∧
        r.2.2.1.length ≤ (ρ.get (Ext.wk fgSh)).1.length + 1 := by
  change GdhStepSpec (4 * (ρ.get (Ext.wk sm)).2.1.length)
    (fun r => r.2.1.2.1.length ≤ (ρ.get (Ext.wk sm)).2.1.length + 1 ∧
      r.2.2.1.length ≤ (ρ.get (Ext.wk fgSh)).1.length + 1)
    ((acceptNoOpkGdhShadowBH S f sm bSt fgSh x).eval ρ)
  unfold acceptNoOpkGdhShadowBH
  gdh_step_walk; gdh_accept_tail f sm fgSh ρ

private theorem isQueryBoundP_of_imp' {ι₀ : Type} {spec : OracleSpec ι₀} {α : Type}
    {oa : OracleComp spec α} {p p₀ : ι₀ → Prop} [DecidablePred p] [DecidablePred p₀]
    (himp : ∀ q, p q → p₀ q) {m : ℕ} (h₀ : oa.IsQueryBoundP p₀ m) :
    oa.IsQueryBoundP p m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure x => exact isQueryBoundP_pure p x m
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h₀ ⊢
      refine ⟨?_, fun u => (ih u (h₀.2 u)).mono ?_⟩
      · by_cases hp : p t
        · exact Or.inr (h₀.1.resolve_left (not_not.mpr (himp t hp)))
        · exact Or.inl hp
      · by_cases hp : p t
        · have hp₀ : p₀ t := himp t hp
          simp [hp, hp₀]
        · simp only [hp, ↓reduceIte]; split <;> omega

private theorem keyIndBoundedAdv_splits (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    let M_ro := min b.q_ro b.q_total
    let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
    A.1.run.IsQueryBoundP (isGameQuery (G := keyIndSpec S)) b.q_total ∧
    A.1.run.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) M_ro ∧
    A.1.run.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) M_sess := by
  intro M_ro M_sess
  obtain ⟨hRoRaw, hSend, hRecv, hTotRaw, hOnRaw⟩ := A.2
  have hTot : A.1.run.IsQueryBoundP (isGameQuery (G := keyIndSpec S)) b.q_total :=
    isQueryBoundP_of_imp' (fun q hq => by cases q <;> [exact hq.elim; rfl]) hTotRaw
  have hRoOn : A.1.run.IsQueryBoundP
      (onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) b.q_ro :=
    isQueryBoundP_of_imp' (fun t ht => by
      rcases t with _ | gq; · exact ht.elim
      cases gq <;> simp_all [onGame, isRoQ, isKeyIndRoQuery]) hRoRaw
  have hSessOn : A.1.run.IsQueryBoundP
      (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) S.N_sess_tot :=
    isQueryBoundP_or_add (p₁ := isKeyIndSendQuery) (p₂ := isKeyIndRecvQuery) (fun t ht => by
      rcases t with _ | gq; · exact ht.elim
      cases gq <;> simp_all [onGame, isSessQ, isKeyIndSendQuery, isKeyIndRecvQuery]) hSend hRecv
  have hSessQOn : A.1.run.IsQueryBoundP
      (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) b.q_on :=
    isQueryBoundP_of_imp' (fun t ht => by
      rcases t with _ | gq; · exact ht.elim
      cases gq <;> simp_all [onGame, isSessQ, isKeyIndOnlineQuery]) hOnRaw
  have hRoM : A.1.run.IsQueryBoundP
      (onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) M_ro := by
    by_cases h1 : b.q_ro ≤ b.q_total
    · simpa [M_ro, Nat.min_eq_left h1] using hRoOn
    · simpa [M_ro, Nat.min_eq_right (Nat.le_of_not_le h1)] using
        isQueryBoundP_of_imp' (fun t ht => by cases t <;> [exact ht.elim; trivial]) hTot
  have hSessOnTot : A.1.run.IsQueryBoundP
      (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) (min b.q_on b.q_total) := by
    by_cases hOn : b.q_on ≤ b.q_total
    · simpa [Nat.min_eq_left hOn] using hSessQOn
    · simpa [Nat.min_eq_right (Nat.le_of_not_le hOn)] using
        isQueryBoundP_of_imp' (fun t ht => by cases t <;> [exact ht.elim; trivial]) hTot
  have hSessM : A.1.run.IsQueryBoundP
      (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) M_sess := by
    by_cases h2 : min b.q_on b.q_total ≤ S.N_sess_tot
    · simpa [M_sess, Nat.min_eq_left h2] using hSessOnTot
    · simpa [M_sess, Nat.min_eq_right (Nat.le_of_not_le h2)] using hSessOn
  exact ⟨hTot, hRoM, hSessM⟩

private theorem sigWrapGdh2NoFgLeg_fgL_unchanged {qPayTy : PT}
    (gdhBody : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, sig1KeyStTy,
        sig1KeyActiveStTy, qPayTy] _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty →
      Var [simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, sig1KeyStTy,
        sig1KeyActiveStTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        sig1KeyStTy, sig1KeyActiveStTy, qPayTy] keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod keyIndRespTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty))
    (hBody : ∀ pa sm bSt x env r,
      r ∈ support ((gdhBody pa sm bSt x).eval env) → r.2.2.2.1 = (env.get (Ext.wk sm)).2.1)
    (stL : sig1KeyActiveStTy.denote) (payL : qPayTy.denote) (r : S1ARS.denote)
    (hr : r ∈ support ((sigWrapGdh2NoFgLeg gdhBody).eval (.cons stL (.cons payL .nil)))) :
    r.2.2.1.2.1 = stL.2.1.2.1 := by
  unfold sigWrapGdh2NoFgLeg at hr
  dsimp only [Comp.eval] at hr
  split_ifs at hr
  · simp [Expr.eval, v] at hr; subst hr; rfl
  · rw [letV_eval_eq _ _ _ stL.2 (by simp [Expr.eval, v, Env.get_zero']),
        letV_eval_eq _ _ _ _ (sig_pa2Mk_eval stL.2 _),
        letV_eval_eq _ _ _ stL.2.1 (by simp [Expr.eval, v, Env.get_succ', Env.get_zero']),
        letV_eval_eq _ _ _ stL.2.1.1 (by simp [Expr.eval, smBase, v, Env.get_zero'])] at hr
    simp only [bindV, Comp.eval, liftGdhToSigDdh_eval_eq, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨res, hres, rfl⟩ := hr
    exact hBody _ _ _ _ _ res (mem_support_liftGdhToSign hres)

private theorem gdhWrapDelegNoFgLeg_fgL_unchanged {qPayTy : PT}
    (gdhBody : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty →
      Var [simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.gdh1KeyStateTy,
          gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty))
    (hBody : ∀ pa2 sm bSt x env r,
      r ∈ support ((gdhBody pa2 sm bSt x).eval env) → r.2.2.2.1 = (env.get (Ext.wk sm)).2.1)
    (stL : gdh1KeyActiveStateTy.denote) (payL : qPayTy.denote)
    (r : (Ty.prod keyIndRespTy gdh1KeyActiveStateTy : PT).denote)
    (hr : r ∈ support ((gdhWrapDelegNoFgLeg gdhBody).eval (.cons stL (.cons payL .nil)))) :
    r.2.1.1.2.2.1 = stL.1.1.2.2.1 := by
  unfold gdhWrapDelegNoFgLeg at hr
  rw [letV_eval_eq _ _ _ stL.1 rfl,
      letV_eval_eq _ _ _ stL.1.1.1 rfl,
      letV_eval_eq _ _ _ _ (gdh_pa2Mk_eval stL.1.1.1 _),
      letV_eval_eq _ _ _ stL.1.1.2 rfl,
      letV_eval_eq _ _ _ stL.1.1.2.1 rfl] at hr
  simp only [bindV, Comp.eval, liftGdhComp_eval, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨res, hres, rfl⟩ := hr
  exact hBody _ _ _ _ _ res (mem_support_liftGdhToSign hres)

private theorem wrapBase2_fgL_unchanged {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty)
    (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy))
    (env : Env Δ)
    (r : (Ty.prod keyIndRespTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty : PT).denote)
    (hr : r ∈ support ((wrapBase2 pa sm c).eval env)) :
    r.2.2.2.1 = (env.get (Ext.wk sm)).2.1 := by
  unfold wrapBase2 at hr
  simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp [Expr.eval, smUpd, smMk, smFgL, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']

private theorem wrapSim2_fgL_unchanged {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty)
    (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy))
    {env : Env Δ} {L0 : List fgPatchEntryTy.denote}
    (hc : ∀ out ∈ support (c.eval env), out.2.2.1 = L0)
    (r : (Ty.prod keyIndRespTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty : PT).denote)
    (hr : r ∈ support ((wrapSim2 pa c).eval env)) :
    r.2.2.2.1 = L0 := by
  unfold wrapSim2 at hr
  simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨out, hout, rfl⟩ := hr
  exact hc out hout

private theorem liftNoFg_queries_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (w : (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).Tag → ℕ)
    (hw : ∀ {Γ} (g : (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).Tag)
      (e : Expr pqAtomicOps Γ (embedTy ((_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤ w g) :
    (liftSigDdhNoFgArm S payE arm).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      arm.queries w lcZeroWS := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero, samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS chalIfaceDdhQueryWeight hw arm

private theorem liftSess_queries_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy)))
    (w : (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).Tag → ℕ)
    (hw : ∀ {Γ} (g : (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).Tag)
      (e : Expr pqAtomicOps Γ (embedTy ((_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface).dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤ w g) :
    (liftSigDdhSessArm S payE arm).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      arm.queries w lcZeroWS := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero, samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS chalIfaceDdhQueryWeight hw arm

private theorem sig1KeyKindInitC_ddhZero (S : Setup) (b : QueryBudget) :
    (sig1KeyKindInitC S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  unfold sig1KeyKindInitC; simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd lcDdhW lcZeroWS chalIfaceDdhQueryWeight tlSigDdhKeyInd_ddhW _).trans (by
    simp [sig1KeyKindBaseInit, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries, Comp.queries])

private theorem sig1KeyKindFinishC_ddhZero :
    sig1KeyKindFinishC.queries chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  unfold sig1KeyKindFinishC runAt2; simp only [Comp.queries, compRename_queries', Nat.zero_add, samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd lcDdhW lcZeroWS chalIfaceDdhQueryWeight tlSigDdhKeyInd_ddhW _).trans (le_refl 0)

private theorem gdh1KeyKindInitC_ddhZero (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hInitP : ∀ {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
      (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))),
      (initParams1KeyKindC S b (Δ := Δ) uv).queries wDdhGdh wsZero = 0 := by
    intro Γ₁ Δ _ uv; unfold initParams1KeyKindC; dsimp only
    by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
    · simp [h0]; rfl
    · simp only [h0, ↓reduceIte]
      have hCh : ∀ {Γ₁' Δ' : List PT} [Ext Γ₁' Δ'] {τ : PT} (w1 w2 : ℕ)
          (c1 c2 : ∀ {Δ'' : List PT} [Ext Γ₁' Δ''], Comp pqxdhOps pqGapDhIface Δ'' τ),
          (∀ {Δ'' : List PT} [Ext Γ₁' Δ''], (c1 (Δ'' := Δ'')).queries wDdhGdh wsZero = 0) →
          (∀ {Δ'' : List PT} [Ext Γ₁' Δ''], (c2 (Δ'' := Δ'')).queries wDdhGdh wsZero = 0) →
          (chooseArm2C (Γ₁ := Γ₁') (Δ := Δ') w1 w2 c1 c2).queries wDdhGdh wsZero = 0 := by
        intro Γ₁' Δ' _ τ w1 w2 c1 c2 hc1 hc2; unfold chooseArm2C
        split_ifs
        · exact hc2
        · exact hc1
        · unfold bernoulliRatioGdhC
          split_ifs <;> simp [bindV, gPrim, liftBase_queries_hr, sIndex, wsZero, Comp.queries, hc1, hc2]
      refine hCh _ _ _ _ (hCh _ _ _ _ ?_ ?_) (hCh _ _ _ _ ?_ ?_) <;>
        (intro Δ'' _; split_ifs <;> simp [bindV, gPrim, liftBase_queries_hr, sIndex, wsZero, Comp.queries])
  unfold gdh1KeyKindInitC; simp only [Comp.queries, Nat.add_zero, samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd lcDdhW1 lcZeroWS1 chalIfaceDdhQueryWeight tlSigDdhKeyInd_ddhW (gdh1KeyKindBaseInit S b)).trans (by
    simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries, liftGdhComp_queries_ddh, hInitP, gPrim_queries_wDdhGdh, Comp.queries])

private theorem roParsedShadowAtomicC_ddhQueries_le (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gdhLift1Key f).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * f.kOn := by
  have hPre160 : (liftGdhAtomic gdhLift1Key (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192]) (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((liftGdhAtomic_ddh_le _).trans (by simp [roParsedPrePos160C, bindV_queries, letV_queries, mkSecretPosC_chal, Comp.queries]))
  have hPre192 : (liftGdhAtomic gdhLift1Key (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192]) (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((liftGdhAtomic_ddh_le _).trans (by simp [roParsedPrePos192C, bindV_queries, letV_queries, mkSecretPosC_chal, Comp.queries]))
  have hScan : (liftGdhAtomic gdhLift1Key (fgSessScanPackC f.kOn)).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * f.kOn :=
    (liftGdhAtomic_ddh_le _).trans (by simp [fgSessScanPackC, fgSessScanC, sessScanMinPredC, letV_queries, findMV_queries, entryMatchesC_chal, Comp.queries]; omega)
  have hDr : (liftGdhAtomic gdhLift1Key (gPrim (sDrKey96 (Γ := [])))).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := rfl
  unfold roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC sampleDrKey96LiftC
  simp only [runAt1, runAt3, runAt4, Comp.queries, compRename_queries', avlSearchB192C_queries, avlInsertAtPathC_queries, hDr, hPre160, hPre192]
  omega

private theorem sigKeyInd1KeyKindAtomicProgH_q_ddh_quad (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProgH S b).totalQueries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤ 4 * b.q_total ^ 2 := by
  have hInit := le_of_eq (sig1KeyKindInitC_ddhZero S b)
  have hFin := le_of_eq sig1KeyKindFinishC_ddhZero
  have hfOn : (keyIndKFuelsOfBudget S b).kOn ≤ b.q_total := Nat.min_le_right _ _
  have hfFg : (keyIndKFuelsOfBudget S b).kFg ≤ b.q_total := Nat.min_le_left _ _
  have hRo : (sigKindRoArm S (keyIndKFuelsOfBudget S b)).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * b.q_total := by
    have := roParsedShadowAtomicC_ddhQueries_le (keyIndKFuelsOfBudget S b)
    unfold sigKindRoArm runAt2; simp only [Comp.queries, compRename_queries']; omega
  have hH : (sig1KeyKindHandleCH S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * b.q_total := by
    unfold sig1KeyKindHandleCH; dsimp only
    apply dispatchKeyIndQ_queries_le'
    · refine (liftNoFg_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV_queries, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp [sigKindGenSpkLegH, sig1KeyTargetGenSpkBH, wrapSim2, genSpkGdh2BH, letV_queries, bindV_queries, caseOptV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, qSigDdhSign, gPrim_queries_wDdhGdh, Comp.queries, _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight]
    · refine (liftNoFg_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp [sigWrapGdh2NoFgLeg, wrapSim2, genOpkGdh2B, letV_queries, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSess_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH, letV_queries, bindV_queries, caseOptV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, fgPatchShadowC_chal, chooseInitRandHC_chal, Comp.queries]; omega
    · refine (liftSess_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH, letV_queries, bindV_queries, caseOptV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, fgPatchShadowC_chal, chooseInitRandHC_chal, Comp.queries]; omega
    · refine (liftSess_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp only [sigKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH, finishAcceptGdhHC, letV_queries, bindV_queries, caseOptV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, computePosC_chal, mkSecretPosC_chal, fgPatchShadowC_chal, chooseRespRandHC_chal, Comp.queries]; omega
    · refine (liftSess_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp only [sigKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC, letV_queries, bindV_queries, caseOptV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, computePosC_chal, fgPatchShadowC_chal, chooseRespRandHC_chal, Comp.queries]; omega
    · refine (liftNoFg_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · exact hRo
    · simp [Comp.queries]
    · refine (liftNoFg_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp [sigWrapGdh2NoFgLeg, wrapSim2, registerGdhB, letV_queries, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ _ tlSigDdhKeyInd_ddhW).trans ?_
      simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
  have hMul := Nat.mul_le_mul_left b.q_total hH
  dsimp only [CostedReduction.totalQueries, sigKeyInd1KeyKindAtomicProgH]
  nlinarith

private theorem gdh1KeyKindFinishCH_ddhQueries_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindFinishCH S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      b.q_total + S.N_dh + S.N_sess_tot := by
  have hfOff : (keyIndKFuelsOfBudget S b).kOff ≤ b.q_total := Nat.min_le_right _ _
  have hfOnD : min (keyIndKFuelsOfBudget S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  have hfOnS : min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
  unfold gdh1KeyKindFinishCH runAt2; simp only [Comp.queries, compRename_queries', Nat.zero_add]
  refine (liftGdhAtomic_ddh_le (gdhFinishKH S (keyIndKFuelsOfBudget S b))).trans ?_
  simp only [gdhFinishKH, extractMode0KCH, logFindC, spkPowsC, findMapStepC,
    initDh1CandHC_chal, respDh1CandC, letV_queries, bindV_queries, caseOptV_queries,
    findMV_queries, mapMV_queries, foldMV_queries, ddhQ_queries_wDdhGdh,
    gPrim_queries_wDdhGdh, Comp.queries, Nat.mul_one, Nat.mul_zero,
    Nat.add_zero, Nat.zero_add, Nat.max_zero, max_self]
  omega

private theorem fgKeyInd1KeyGapDhKindAtomicProgH_q_ddh_quad (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).totalQueries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight b.q_total ≤
      4 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  have hInit := le_of_eq (gdh1KeyKindInitC_ddhZero S b)
  have hFin := gdh1KeyKindFinishCH_ddhQueries_le S b
  have hfOn : (keyIndKFuelsOfBudget S b).kOn ≤ b.q_total := Nat.min_le_right _ _
  have hfFg : (keyIndKFuelsOfBudget S b).kFg ≤ b.q_total := Nat.min_le_left _ _
  have hRo : (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * b.q_total := by
    have := roParsedShadowAtomicC_ddhQueries_le (keyIndKFuelsOfBudget S b)
    unfold gdhKindRoArm runAt2; simp only [Comp.queries, compRename_queries']; omega
  have hH : (gdh1KeyKindHandleCH S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * b.q_total := by
    unfold gdh1KeyKindHandleCH; dsimp only
    apply dispatchKeyIndQ_queries_le'
    · refine (liftNoFg_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH, genSpkGdhActiveBH, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp [gdhKindGenOpkLeg, genOpkActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSess_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, fgPatchShadowC_chal, chooseInitRandHC_chal, Comp.queries]; omega
    · refine (liftSess_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, fgPatchShadowC_chal, chooseInitRandHC_chal, Comp.queries]; omega
    · refine (liftSess_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp only [gdhKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH, finishAcceptGdhHC, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal, mkSecretPosC_chal, fgPatchShadowC_chal, chooseRespRandHC_chal, Comp.queries]; omega
    · refine (liftSess_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp only [gdhKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal, fgPatchShadowC_chal, chooseRespRandHC_chal, Comp.queries]; omega
    · refine (liftNoFg_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · exact hRo
    · simp [Comp.queries]
    · refine (liftNoFg_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp [gdhWrapDelegNoFgLeg, wrapSim2, registerGdhB, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftNoFg_queries_le S _ _ lcDdhW1 tlSigDdhKeyInd_ddhW).trans ?_; rw [← legacyZero1_eq]
      simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
  have hMul := Nat.mul_le_mul_left b.q_total hH
  dsimp only [CostedReduction.totalQueries, fgKeyInd1KeyGapDhKindAtomicProgH]
  nlinarith

private theorem extract1KeyActiveHC_ddhZero (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ sig1KeyActiveStTy)
    (bu : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.preKeyBundleTy) :
    (extract1KeyActiveHC S K (Δ := Δ) st bu).queries lcDdhW lcZeroWS = 0 := by
  simp [extract1KeyActiveHC, letV_queries, bindV_queries,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries, Comp.queries]

private abbrev sigKindLenL (sK : sig1KeyActiveKindStTy.denote) : ℕ := sK.1.2.1.2.1.length
private abbrev sigKindLenS (sK : sig1KeyActiveKindStTy.denote) : ℕ := sK.2.1.length

private theorem sigKindHandle_ddhStepRo (S : Setup) (b : QueryBudget)
    (sK : sig1KeyActiveKindStTy.denote) (gq : KeyIndQuery S) (hR : isRoQ gq = true) :
    ((sig1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * sigKindLenS sK) ∧
    ∀ p ∈ support ((sig1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
      sigKindLenL p.2 ≤ sigKindLenL sK + 1 ∧ sigKindLenS p.2 ≤ sigKindLenS sK := by
  let f := keyIndKFuelsOfBudget S b
  cases gq <;> simp only [isRoQ, Bool.false_eq_true] at hR
  rename_i sec
  unfold sig1KeyKindHandleCH
  rw [dispatchKeyIndQ_eval]
  dsimp only [sigKindRoArm]
  rcases sK with ⟨⟨tp?, ⟨smA, ⟨ord, ⟨pkV, ⟨bud, fg?⟩⟩⟩⟩⟩, shA⟩
  rw [comp_ite_eval]
  split_ifs
  · exact ⟨by simp [Comp.eval], fun p hp => by
      simp [Comp.eval, Expr.eval, Expr.v1] at hp
      subst hp; exact ⟨Nat.le_succ _, le_rfl⟩⟩
  · rw [comp_bind_eval, runAt2_eval]
    have hGet : ∀ qE : ((pqKeyIndCodec S).Q).denote,
        (sigGetFgAtomicE (Expr.var Var.zero.succ).fst : Expr pqAtomicOps
          [PB 192, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] (embedTy simTy)).eval
          (.cons sec (.cons ((tp?, (smA, (ord, (pkV, (bud, fg?))))), shA) (.cons qE .nil))) = smA := by
      intro qE
      dsimp [sigGetFgAtomicE, saInner, s1Fg, mapExpr, exprRename, ren1,
        Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
        Computational.Proofs.SignalPqxdh.AtomicLift.embedVar, Expr.eval, Env.get]
      rcases smA with ⟨_, ⟨_, ⟨_, ⟨_, _⟩⟩⟩⟩; rfl
    have hRoS := roParsedShadowAtomicC_ddhStep f (smA, shA) sec
    refine ⟨(isQueryBoundP_bind (m := 0)
      (by dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1]; rw [hGet]; exact hRoS.1)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by dsimp only [sigKindLenS]; omega), fun p hp => ?_⟩
    rw [mem_support_bind_iff] at hp
    obtain ⟨out, hout, hp⟩ := hp
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1] at hout
    rw [hGet] at hout
    have ⟨hL', hS'⟩ := hRoS.2 out hout
    dsimp [sigKindLenL, sigKindLenS, sigSetFgAtomicE, saTP, saInner, s1Upd, s1Mk, mapExpr,
      exprRename, ren1, Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
      Computational.Proofs.SignalPqxdh.AtomicLift.embedVar, Expr.eval, Expr.v0, Expr.v2, Env.get]
    exact ⟨hL', hS'⟩

private theorem sigKindInitSess_ddhLeg (S : Setup) (f : KeyIndKFuels)
    (stL : sig1KeyActiveStTy.denote) (fgSc : fgSessCtrTy.denote)
    (hasOpk : Bool) (payL : initQTy.denote) :
    ((sigKindInitiateSessLegH S f hasOpk).eval (.cons (stL, fgSc) (.cons payL .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * stL.2.1.2.1.length) ∧
    ∀ r ∈ support ((sigKindInitiateSessLegH S f hasOpk).eval (.cons (stL, fgSc) (.cons payL .nil))),
      r.2.1.2.1.2.1.length ≤ stL.2.1.2.1.length + 1 ∧ r.2.2.1.length ≤ fgSc.1.length + 1 := by
  unfold sigKindInitiateSessLegH
  rw [letV_eval_eq _ _ _ stL rfl, letV_eval_eq _ _ _ fgSc rfl]
  dsimp only [Comp.eval]
  split_ifs
  · exact ⟨by simp, fun r hr => by
      simp [Expr.eval, v] at hr; subst hr
      exact ⟨Nat.le_succ _, Nat.le_succ _⟩⟩
  · rw [letV_eval_eq _ _ _ payL.2.2 (by simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk',
        Env.get_zero', Env.get_succ'])]
    dsimp only [bindV, Comp.eval]
    refine ⟨(isQueryBoundP_bind (m := 4 * stL.2.1.2.1.length)
      ((extract1KeyActiveHC S f.kOn _ _).queryBound_eval
        (fun q => isDdhChalQuery q = true) lcDdhW lcZeroWS
        legacySigDdh_ddhW_hw legacySigDdh_fwdU_ddhBound _ |>.mono
        (le_of_eq (extract1KeyActiveHC_ddhZero S f.kOn _ _)))
      fun fgV _ => ?_).mono (by omega), fun r hr => ?_⟩
    · split_ifs
      · simp
      · rw [letV_eval_eq _ _ _ stL.2 (by simp [Expr.eval, v, Ext.step_wk',
              Ext.refl_wk', Env.get_zero', Env.get_succ']),
            letV_eval_eq _ _ _ _ (sig_pa2Mk_eval stL.2 _),
            letV_eval_eq _ _ _ stL.2.1 (by simp [Expr.eval, v, Ext.step_wk',
              Ext.refl_wk', Env.get_zero', Env.get_succ']),
            letV_eval_eq _ _ _ stL.2.1.1 (by simp [Expr.eval, smBase, v,
              Ext.refl_wk', Env.get_zero'])]
        dsimp only [bindV, Comp.eval]
        rw [liftGdhToSigDdh_eval_eq]
        refine (isQueryBoundP_bind (m := 0)
          (liftGdhToSign_ddhQueryBound _ (initiateGdh2ShadowBH_ddhStep S f hasOpk _ _ _ _ _ _).1)
          fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
        simp [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
    · rw [mem_support_bind_iff] at hr
      obtain ⟨fgV, _, hr⟩ := hr
      split_ifs at hr
      · simp [Expr.eval, v, Env.get_zero', Env.get_succ'] at hr
        subst hr; exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      · rw [letV_eval_eq _ _ _ stL.2 (by simp [Expr.eval, v, Ext.step_wk',
              Ext.refl_wk', Env.get_zero', Env.get_succ']),
            letV_eval_eq _ _ _ _ (sig_pa2Mk_eval stL.2 _),
            letV_eval_eq _ _ _ stL.2.1 (by simp [Expr.eval, v, Ext.step_wk',
              Ext.refl_wk', Env.get_zero', Env.get_succ']),
            letV_eval_eq _ _ _ stL.2.1.1 (by simp [Expr.eval, smBase, v,
              Ext.refl_wk', Env.get_zero'])] at hr
        simp only [Comp.eval, liftGdhToSigDdh_eval_eq, mem_support_bind_iff,
          support_pure, Set.mem_singleton_iff] at hr
        obtain ⟨res, hres, rfl⟩ := hr
        have hP := (initiateGdh2ShadowBH_ddhStep S f hasOpk _ _ _ _ _ _).2 _ (mem_support_liftGdhToSign hres)
        simpa [Expr.eval, s1Upd, s1Mk, v, Ext.step_wk', Ext.refl_wk',
          Env.get_zero', Env.get_succ'] using hP

private theorem sigKindAccOpk_ddhLeg (S : Setup) (f : KeyIndKFuels)
    (stL : sig1KeyActiveStTy.denote) (fgSc : fgSessCtrTy.denote) (payL : accQTy.denote) :
    ((sigKindAcceptOpkSessLegH S f).eval (.cons (stL, fgSc) (.cons payL .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * stL.2.1.2.1.length) ∧
    ∀ r ∈ support ((sigKindAcceptOpkSessLegH S f).eval (.cons (stL, fgSc) (.cons payL .nil))),
      r.2.1.2.1.2.1.length ≤ stL.2.1.2.1.length + 1 ∧ r.2.2.1.length ≤ fgSc.1.length + 1 := by
  unfold sigKindAcceptOpkSessLegH
  rw [letV_eval_eq _ _ _ stL rfl, letV_eval_eq _ _ _ fgSc rfl]
  dsimp only [Comp.eval]
  split_ifs
  · exact ⟨by simp, fun r hr => by simp [Expr.eval, v] at hr; subst hr; exact ⟨Nat.le_succ _, Nat.le_succ _⟩⟩
  · rw [letV_eval_eq _ _ _ stL.2 (by simp [Expr.eval, v, Env.get_succ', Env.get_zero']),
        letV_eval_eq _ _ _ _ (sig_pa2Mk_eval stL.2 _),
        letV_eval_eq _ _ _ stL.2.1 (by simp [Expr.eval, v, Env.get_succ', Env.get_zero']),
        letV_eval_eq _ _ _ stL.2.1.1 (by simp [Expr.eval, smBase, v, Env.get_zero'])]
    dsimp only [bindV, Comp.eval]; rw [liftGdhToSigDdh_eval_eq]
    refine ⟨(isQueryBoundP_bind (m := 0) (liftGdhToSign_ddhQueryBound _ (acceptOpkGdh2ShadowBH_ddhStep S f _ _ _ _ _ _).1)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']), fun r hr => ?_⟩
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨res, hres, rfl⟩ := hr
    simpa [Expr.eval, s1Upd, s1Mk, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] using
      (acceptOpkGdh2ShadowBH_ddhStep S f _ _ _ _ _ _).2 _ (mem_support_liftGdhToSign hres)

private theorem sigKindAccNoOpk_ddhLeg (S : Setup) (f : KeyIndKFuels)
    (stL : sig1KeyActiveStTy.denote) (fgSc : fgSessCtrTy.denote) (payL : accQTy.denote) :
    ((sigKindAcceptNoOpkSessLegH S f).eval (.cons (stL, fgSc) (.cons payL .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * stL.2.1.2.1.length) ∧
    ∀ r ∈ support ((sigKindAcceptNoOpkSessLegH S f).eval (.cons (stL, fgSc) (.cons payL .nil))),
      r.2.1.2.1.2.1.length ≤ stL.2.1.2.1.length + 1 ∧ r.2.2.1.length ≤ fgSc.1.length + 1 := by
  unfold sigKindAcceptNoOpkSessLegH
  rw [letV_eval_eq _ _ _ stL rfl, letV_eval_eq _ _ _ fgSc rfl]
  dsimp only [Comp.eval]
  split_ifs
  · exact ⟨by simp, fun r hr => by simp [Expr.eval, v] at hr; subst hr; exact ⟨Nat.le_succ _, Nat.le_succ _⟩⟩
  · rw [letV_eval_eq _ _ _ stL.2 (by simp [Expr.eval, v, Env.get_succ', Env.get_zero']),
        letV_eval_eq _ _ _ stL.2.1 (by simp [Expr.eval, v, Env.get_zero']),
        letV_eval_eq _ _ _ stL.2.1.1 (by simp [Expr.eval, smBase, v, Env.get_zero'])]
    dsimp only [bindV, Comp.eval]; rw [liftGdhToSigDdh_eval_eq]
    refine ⟨(isQueryBoundP_bind (m := 0) (liftGdhToSign_ddhQueryBound _ (acceptNoOpkGdhShadowBH_ddhStep S f _ _ _ _ _).1)
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']), fun r hr => ?_⟩
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨res, hres, rfl⟩ := hr
    simpa [Expr.eval, s1Upd, s1Mk, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] using
      (acceptNoOpkGdhShadowBH_ddhStep S f _ _ _ _ _).2 _ (mem_support_liftGdhToSign hres)

private theorem sigKindHandle_ddhStepSess (S : Setup) (b : QueryBudget)
    (sK : sig1KeyActiveKindStTy.denote) (gq : KeyIndQuery S) (hS : isSessQ gq = true) :
    ((sig1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * sigKindLenL sK) ∧
    ∀ p ∈ support ((sig1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
      sigKindLenL p.2 ≤ sigKindLenL sK + 1 ∧ sigKindLenS p.2 ≤ sigKindLenS sK + 1 := by
  let f := keyIndKFuelsOfBudget S b
  let stL := projVal sig1KeyActiveStTy sK.1
  let fgSc := projVal fgSessCtrTy (sK.2.1, sK.2.2.1)
  have hsK : sK = (embedVal sig1KeyActiveStTy stL, sK.2) := by
    rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
  have hSc : (sK.2.1, sK.2.2.1) = embedVal fgSessCtrTy fgSc :=
    (embedVal_projVal fgSessCtrTy (sK.2.1, sK.2.2.1)).symm
  have hLenLEq : stL.2.1.2.1.length = sigKindLenL sK := by
    dsimp [stL, sigKindLenL]; exact projVal_list_length sK.1.2.1.2.1
  have hLenSEq : fgSc.1.length = sigKindLenS sK := by
    dsimp [fgSc, sigKindLenS]; exact projVal_list_length sK.2.1
  have hLiftSess : ∀ {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
      (payE : Expr pqAtomicOps (PayAtomic :: [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
      (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
        [.prod sig1KeyActiveStTy fgSessCtrTy, qPayTy]
        (.prod keyIndRespTy (.prod sig1KeyActiveStTy fgSessCtrTy)))
      (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
      (hLeg : ∀ payL,
        ((leg.eval (.cons (stL, fgSc) (.cons payL .nil))).IsQueryBoundP
          (fun q => isDdhChalQuery q = true) (4 * stL.2.1.2.1.length) ∧
        ∀ r ∈ support (leg.eval (.cons (stL, fgSc) (.cons payL .nil))),
          r.2.1.2.1.2.1.length ≤ stL.2.1.2.1.length + 1 ∧ r.2.2.1.length ≤ fgSc.1.length + 1))
      (payA : PayAtomic.denote) (qEnc : ((pqKeyIndCodec S).Q).denote),
      ((liftSigDdhSessArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil)))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) (4 * sigKindLenL sK) ∧
      ∀ p ∈ support ((liftSigDdhSessArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil)))),
        sigKindLenL p.2 ≤ sigKindLenL sK + 1 ∧ sigKindLenS p.2 ≤ sigKindLenS sK + 1 := by
    intro qPayTy PayAtomic payE leg hU hLeg payA qEnc
    let payL := projVal qPayTy
      (payE.eval (.cons payA (.cons (embedVal sig1KeyActiveStTy stL, sK.2) (.cons qEnc .nil))))
    conv =>
      enter [1, 1]
      rw [hsK, sessArm_eval S payE leg hU payA stL fgSc sK.2 hSc qEnc payL (embedVal_projVal _ _).symm]
    refine ⟨by
      rw [map_eq_bind_pure_comp]
      exact (isQueryBoundP_bind (m := 0) (hLeg payL).1
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by rw [hLenLEq]; omega),
      fun p hp => ?_⟩
    rw [hsK, sessArm_eval S payE leg hU payA stL fgSc sK.2 hSc qEnc payL (embedVal_projVal _ _).symm,
      support_map, Set.mem_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := (hLeg payL).2 r hr
    have e1 : sigKindLenL (embedVal sig1KeyActiveStTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sK.2.2.2))) =
        r.2.1.2.1.2.1.length := embedVal_list_length _
    have e2 : sigKindLenS (embedVal sig1KeyActiveStTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sK.2.2.2))) =
        r.2.2.1.length := embedVal_list_length _
    rw [e1, e2, ← hLenLEq, ← hLenSEq]; exact ⟨h1, h2⟩
  unfold sig1KeyKindHandleCH
  rw [dispatchKeyIndQ_eval]
  cases gq <;> simp only [isSessQ, Bool.false_eq_true] at hS
  · exact hLiftSess _ _ (sigKindInitiateSessLegH_unsup S f true) (sigKindInitSess_ddhLeg S f stL fgSc true) _ _
  · exact hLiftSess _ _ (sigKindInitiateSessLegH_unsup S f false) (sigKindInitSess_ddhLeg S f stL fgSc false) _ _
  · exact hLiftSess _ _ (sigKindAcceptOpkSessLegH_unsup S f) (sigKindAccOpk_ddhLeg S f stL fgSc) _ _
  · exact hLiftSess _ _ (sigKindAcceptNoOpkSessLegH_unsup S f) (sigKindAccNoOpk_ddhLeg S f stL fgSc) _ _

private theorem sigKindHandle_ddhStepOther (S : Setup) (b : QueryBudget)
    (sK : sig1KeyActiveKindStTy.denote) (gq : KeyIndQuery S)
    (hR : isRoQ gq = false) (hS : isSessQ gq = false) :
    ((sig1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) 0 ∧
    ∀ p ∈ support ((sig1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
      sigKindLenL p.2 ≤ sigKindLenL sK ∧ sigKindLenS p.2 ≤ sigKindLenS sK := by
  let f := keyIndKFuelsOfBudget S b
  let stL := projVal sig1KeyActiveStTy sK.1
  have hsK : sK = (embedVal sig1KeyActiveStTy stL, sK.2) := by
    rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
  have hLenLEq : stL.2.1.2.1.length = sigKindLenL sK := by
    dsimp [stL, sigKindLenL]; exact projVal_list_length sK.1.2.1.2.1
  have hLiftNoFg : ∀ {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
      (payE : Expr pqAtomicOps (PayAtomic :: [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
      (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
        [sig1KeyActiveStTy, qPayTy] (.prod keyIndRespTy sig1KeyActiveStTy))
      (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
      (hZ : leg.queries lcDdhW lcZeroWS = 0)
      (hEqL : ∀ payL r, r ∈ support (leg.eval (.cons stL (.cons payL .nil))) →
        r.2.2.1.2.1 = stL.2.1.2.1)
      (payA : PayAtomic.denote) (qEnc : ((pqKeyIndCodec S).Q).denote),
      ((liftSigDdhNoFgArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil)))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) 0 ∧
      ∀ p ∈ support ((liftSigDdhNoFgArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil)))),
        sigKindLenL p.2 ≤ sigKindLenL sK ∧ sigKindLenS p.2 ≤ sigKindLenS sK := by
    intro qPayTy PayAtomic payE leg hU hZ hEqL payA qEnc
    let payL := projVal qPayTy
      (payE.eval (.cons payA (.cons (embedVal sig1KeyActiveStTy stL, sK.2) (.cons qEnc .nil))))
    have hArmZ : (liftSigDdhNoFgArm S payE leg).queries
        chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
      Nat.eq_zero_of_le_zero ((liftNoFg_queries_le S payE leg lcDdhW tlSigDdhKeyInd_ddhW).trans
        (le_of_eq hZ))
    refine ⟨((liftSigDdhNoFgArm S payE leg).queryBound_eval _ _ _ pqSigAndDdh_ddhW_hw
      pqSigAndDdh_fwdU_ddhBound _).mono (by rw [hArmZ]), fun p hp => ?_⟩
    rw [hsK, noFgArm_eval S payE leg hU payA stL sK.2 qEnc payL (embedVal_projVal _ _).symm,
      support_map, Set.mem_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    have e1 : sigKindLenL (embedVal sig1KeyActiveStTy r.2, sK.2) = r.2.2.1.2.1.length :=
      embedVal_list_length _
    rw [e1, hEqL payL r hr, hLenLEq]
    exact ⟨le_rfl, le_rfl⟩
  unfold sig1KeyKindHandleCH
  rw [dispatchKeyIndQ_eval]
  cases gq <;> simp only [isRoQ, isSessQ, Bool.true_eq_false] at hR hS
  · refine hLiftNoFg _ _ (sigKindInitPrinLeg_unsup f.kOn)
      (by simp [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV_queries, bindV_queries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries, Comp.queries])
      (fun payL r hr => ?_) _ _
    unfold sigKindInitPrinLeg sig1KeyActiveInitPrinB at hr
    simp only [letV, bindV, Comp.eval, pure_bind] at hr
    split_ifs at hr
    · simp [Expr.eval, v] at hr; subst hr; rfl
    · simp [Expr.eval, v] at hr; subst hr; rfl
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, _, _, _, rfl⟩ := hr; rfl
  · exact hLiftNoFg (qPayTy := .nat) _ _ (sigWrapGdh2NoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapBase2_unsup, corruptB_unsup])
      (by simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
            gPrim_queries_wDdhGdh, Comp.queries])
      (sigWrapGdh2NoFgLeg_fgL_unchanged _ (fun _ _ _ _ env r hr =>
        wrapBase2_fgL_unchanged _ _ _ env r hr) stL) _ _
  · refine hLiftNoFg _ _ (sigKindGenSpkLegH_unsup f.kOn)
      (by simp [sigKindGenSpkLegH, sig1KeyTargetGenSpkBH, wrapSim2, genSpkGdh2BH,
            letV_queries, bindV_queries, caseOptV_queries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim_ddhQueries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
            qSigDdhSign, gPrim_queries_wDdhGdh, Comp.queries, lcDdhW,
            _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight])
      (fun payL r hr => ?_) _ _
    unfold sigKindGenSpkLegH at hr
    simp only [Comp.eval] at hr
    split_ifs at hr
    · simp [Expr.eval, v] at hr; subst hr; rfl
    · simp only [letV, bindV, sig1KeyTargetGenSpkBH, caseOptV, Comp.eval, pure_bind,
        mem_support_bind_iff] at hr
      obtain ⟨r0, hr0, hr⟩ := hr
      simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
      split_ifs at hr0
      · simp [Expr.eval, v] at hr0; subst hr0; rfl
      · split at hr0
        · simp [Expr.eval, v] at hr0; subst hr0; rfl
        · split_ifs at hr0
          · simp [Expr.eval, v] at hr0; subst hr0; rfl
          · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr0
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hr0; rfl
    · rw [letV_eval_eq _ _ _ stL.2 (by simp [Expr.eval, v, Env.get_zero']),
          letV_eval_eq _ _ _ _ (sig_pa2Mk_eval stL.2 _),
          letV_eval_eq _ _ _ stL.2.1 (by simp [Expr.eval, v, Env.get_succ', Env.get_zero']),
          letV_eval_eq _ _ _ stL.2.1.1 (by simp [Expr.eval, smBase, v, Env.get_zero'])] at hr
      simp only [bindV, Comp.eval, liftGdhToSigDdh_eval_eq,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨res, hres, rfl⟩ := hr
      refine wrapSim2_fgL_unchanged _ _ (fun out hout => ?_) res (mem_support_liftGdhToSign hres)
      unfold genSpkGdh2BH at hout
      simp only [Comp.eval] at hout
      split_ifs at hout
      · simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at hout
        subst hout; rfl
      · unfold caseOptV at hout; simp only [Comp.eval] at hout
        split at hout
        · simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at hout
          subst hout; rfl
        · simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hout
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hout
          simp [smUpd, smMk, smFgL, Expr.eval, v, Ext.step_wk', Ext.refl_wk',
            Env.get_zero', Env.get_succ']
  · refine hLiftNoFg _ _ (sigWrapGdh2NoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapSim2_unsup, genOpkGdh2B_unsup])
      (by simp [sigWrapGdh2NoFgLeg, wrapSim2, genOpkGdh2B, letV_queries, bindV_queries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
            gPrim_queries_wDdhGdh, Comp.queries])
      (sigWrapGdh2NoFgLeg_fgL_unchanged _ (fun _ sm _ _ env r hr =>
        wrapSim2_fgL_unchanged _ _ (fun out hout => ?_) r hr) stL) _ _
    unfold genOpkGdh2B at hout
    simp only [Comp.eval] at hout
    split_ifs at hout
    · simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk'] at hout
      subst hout; rfl
    · simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hout
      obtain ⟨_, _, _, _, rfl⟩ := hout
      simp [smUpd, smMk, smFgL, Expr.eval, v, Ext.step_wk', Ext.refl_wk',
        Env.get_zero', Env.get_succ']
  · exact hLiftNoFg _ _ (sigWrapGdh2NoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapBase2_unsup, testB_unsup])
      (by simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
            gPrim_queries_wDdhGdh, Comp.queries])
      (sigWrapGdh2NoFgLeg_fgL_unchanged _ (fun _ _ _ _ env r hr =>
        wrapBase2_fgL_unchanged _ _ _ env r hr) stL) _ _
  · exact ⟨by simp [Comp.eval], fun p hp => by
      simp [Comp.eval, Expr.eval, Expr.v1] at hp; subst hp; exact ⟨le_rfl, le_rfl⟩⟩
  · exact hLiftNoFg _ _ (sigWrapGdh2NoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapBase2_unsup, revealB_unsup])
      (by simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
            gPrim_queries_wDdhGdh, Comp.queries])
      (sigWrapGdh2NoFgLeg_fgL_unchanged _ (fun _ _ _ _ env r hr =>
        wrapBase2_fgL_unchanged _ _ _ env r hr) stL) _ _
  · refine hLiftNoFg _ _ (sigWrapGdh2NoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapSim2_unsup, registerGdhB_unsup])
      (by simp [sigWrapGdh2NoFgLeg, wrapSim2, registerGdhB, letV_queries, bindV_queries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
            gPrim_queries_wDdhGdh, Comp.queries])
      (sigWrapGdh2NoFgLeg_fgL_unchanged _ (fun _ sm _ _ env r hr =>
        wrapSim2_fgL_unchanged _ _ (fun out hout => ?_) r hr) stL) _ _
    unfold registerGdhB at hout
    simp only [Comp.eval] at hout
    split_ifs at hout
    · simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk'] at hout
      subst hout; rfl
    · simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨_, _, _, _, rfl⟩ := hout
      simp [smUpd, smMk, smFgL, Expr.eval, v, Ext.step_wk', Ext.refl_wk',
        Env.get_zero', Env.get_succ']
  · exact hLiftNoFg _ _ (sigWrapGdh2NoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapBase2_unsup, revealSpkB_unsup])
      (by simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh_ddhQueries,
            gPrim_queries_wDdhGdh, Comp.queries])
      (sigWrapGdh2NoFgLeg_fgL_unchanged _ (fun _ _ _ _ env r hr =>
        wrapBase2_fgL_unchanged _ _ _ env r hr) stL) _ _

/-- **Direct semantic `isDdhChalQuery` cap on `sigKeyInd1KeyKindAtomicProgH`** under `BoundedAdv`. -/
theorem sigKeyInd1KeyKindAtomicProgH_ddhBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) := by
  obtain ⟨hTot, hRoM, hSessM⟩ := keyIndBoundedAdv_splits S b A
  let M_ro := min b.q_ro b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  by_cases hLe : 4 * b.q_total ^ 2 ≤ 4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)
  · refine (((sigKeyInd1KeyKindAtomicProgH S b).queryBound_eval
        (fun q => isDdhChalQuery q = true) chalIfaceDdhQueryWeight samplerZeroQueryWeight
        pqSigAndDdh_ddhW_hw pqSigAndDdh_fwdU_ddhBound (fun _ => A.1.run) b.q_total
        (fun _ => hTot) pk).mono (sigKeyInd1KeyKindAtomicProgH_q_ddh_quad S b)).mono ?_
    unfold gdhQueryBudget; dsimp only
    change 4 * b.q_total ^ 2 ≤
      min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) +
        b.q_total + S.N_dh + S.N_sess_tot
    rw [Nat.min_eq_left hLe]; omega
  · have hMin : min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) =
        4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1) :=
      Nat.min_eq_right (Nat.le_of_not_le hLe)
    have hInitZ := sig1KeyKindInitC_ddhZero S b
    have hFinZ := sig1KeyKindFinishC_ddhZero
    have hInitEmpty : ∀ p ∈ support ((sig1KeyKindInitC S b).eval (.cons pk .nil)),
        sigKindLenL p.2 = 0 ∧ sigKindLenS p.2 = 0 := by
      intro p hp
      have hEnv : (Env.cons pk .nil : Env [PB 32]) =
          embedEnv (.cons (projVal (_root_.SignalPqxdh.LegacyCosted.B 32) pk) .nil) := by
        simp [embedEnv, embedVal_projVal]
      simp only [sig1KeyKindInitC, Comp.eval, hEnv,
        mapComp_eval tlSigDdhKeyInd (sig1KeyKindBaseInit S b) (sig1KeyKindBaseInit_unsupported S b),
        mem_support_bind_iff, support_map, Set.mem_image, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨_, ⟨r0, hr0, rfl⟩, rfl⟩ := hp
      simp only [sig1KeyKindBaseInit, bindV, Comp.eval, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hr0
      obtain ⟨_, _, _, _, rfl⟩ := hr0
      exact ⟨rfl, rfl⟩
    unfold CostedReduction.eval CostedReduction.impl
    dsimp only [sigKeyInd1KeyKindAtomicProgH]
    refine (isQueryBoundP_bind (m := 4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1))
      (((sig1KeyKindInitC S b).queryBound_eval _ _ _ pqSigAndDdh_ddhW_hw
        pqSigAndDdh_fwdU_ddhBound (.cons pk .nil)).mono (by rw [hInitZ]))
      fun p hp => ?_).mono ?_
    · obtain ⟨hL0, hS0⟩ := hInitEmpty p hp
      refine (isQueryBoundP_bind (m := 0)
        ((simulateQ_handlerImpl_shadowDdhPhi sigKindLenL sigKindLenS (sig1KeyKindHandleCH S b)
          (sigKindHandle_ddhStepRo S b) (sigKindHandle_ddhStepSess S b)
          (sigKindHandle_ddhStepOther S b) A.1.run M_ro M_sess p.2 hRoM hSessM).mono
          (by rw [hL0, hS0, shadowDdhPhi_zero]))
        fun q _ => (sig1KeyKindFinishC.queryBound_eval _ _ _ pqSigAndDdh_ddhW_hw
          pqSigAndDdh_fwdU_ddhBound (.cons q.2 (.cons q.1 .nil))).mono (by rw [hFinZ])).mono
        (by omega)
    · unfold gdhQueryBudget; dsimp only
      change 0 + (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) ≤
        min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) +
          b.q_total + S.N_dh + S.N_sess_tot
      rw [hMin]; omega

private abbrev gdhKindLenL (sK : gdh1KeyActiveKindStateTy.denote) : ℕ := sK.1.1.1.2.2.1.length
private abbrev gdhKindLenS (sK : gdh1KeyActiveKindStateTy.denote) : ℕ := sK.2.1.length

private theorem gdhKindHandle_ddhStepRo (S : Setup) (b : QueryBudget)
    (sK : gdh1KeyActiveKindStateTy.denote) (gq : KeyIndQuery S) (hR : isRoQ gq = true) :
    ((gdh1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * gdhKindLenS sK) ∧
    ∀ p ∈ support ((gdh1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
      gdhKindLenL p.2 ≤ gdhKindLenL sK + 1 ∧ gdhKindLenS p.2 ≤ gdhKindLenS sK := by
  let f := keyIndKFuelsOfBudget S b
  cases gq <;> simp only [isRoQ, Bool.false_eq_true] at hR
  rename_i sec
  unfold gdh1KeyKindHandleCH
  rw [dispatchKeyIndQ_eval]
  dsimp only [gdhKindRoArm]
  rw [comp_bind_eval, runAt2_eval]
  have hRoS := roParsedShadowAtomicC_ddhStep f (sK.1.1.1.2, sK.2) sec
  refine ⟨(isQueryBoundP_bind (m := 0)
    (by simpa [Expr.eval, Expr.v0, Expr.v1, Env.get] using hRoS.1)
    fun _ _ => isQueryBoundP_pure _ _ 0).mono (by dsimp only [gdhKindLenS]; omega), fun p hp => ?_⟩
  rw [mem_support_bind_iff] at hp
  obtain ⟨out, hout, hp⟩ := hp
  simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  simp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hout
  simpa [gdhKindLenL, gdhKindLenS, Expr.eval, Env.get, Expr.v0, Expr.v2] using hRoS.2 out hout

private theorem gdhKindInitSess_ddhLeg (S : Setup) (f : KeyIndKFuels)
    (stL : gdh1KeyActiveStateTy.denote) (fgSc : fgSessCtrTy.denote)
    (hasOpk : Bool) (payL : initQTy.denote) :
    ((gdhKindInitiateSessLegH S f hasOpk).eval (.cons (stL, fgSc) (.cons payL .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * stL.1.1.2.2.1.length) ∧
    ∀ r ∈ support ((gdhKindInitiateSessLegH S f hasOpk).eval (.cons (stL, fgSc) (.cons payL .nil))),
      r.2.1.1.1.2.2.1.length ≤ stL.1.1.2.2.1.length + 1 ∧ r.2.2.1.length ≤ fgSc.1.length + 1 := by
  unfold gdhKindInitiateSessLegH
  rw [letV_eval_eq _ _ _ stL rfl,
      letV_eval_eq _ _ _ fgSc rfl,
      letV_eval_eq _ _ _ stL.1 rfl,
      letV_eval_eq _ _ _ stL.1.1.1 rfl,
      letV_eval_eq _ _ _ stL.1.1.2 rfl,
      letV_eval_eq _ _ _ stL.1.1.2.1 rfl,
      letV_eval_eq _ _ _ stL.2.2 rfl]
  dsimp only [bindV, Comp.eval]
  rw [liftGdhComp_eval]
  refine ⟨(isQueryBoundP_bind (m := 0)
    (liftGdhToSign_ddhQueryBound _ (initiateGdhActiveShadowInnerBH_ddhStep S f hasOpk _ _ _ _ _ _ _).1)
    fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_, fun r hr => ?_⟩
  · simp [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨res, hres, rfl⟩ := hr
    simpa [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] using
      (initiateGdhActiveShadowInnerBH_ddhStep S f hasOpk _ _ _ _ _ _ _).2 _ (mem_support_liftGdhToSign hres)

private theorem gdhKindAccOpk_ddhLeg (S : Setup) (f : KeyIndKFuels)
    (stL : gdh1KeyActiveStateTy.denote) (fgSc : fgSessCtrTy.denote) (payL : accQTy.denote) :
    ((gdhKindAcceptOpkSessLegH S f).eval (.cons (stL, fgSc) (.cons payL .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * stL.1.1.2.2.1.length) ∧
    ∀ r ∈ support ((gdhKindAcceptOpkSessLegH S f).eval (.cons (stL, fgSc) (.cons payL .nil))),
      r.2.1.1.1.2.2.1.length ≤ stL.1.1.2.2.1.length + 1 ∧ r.2.2.1.length ≤ fgSc.1.length + 1 := by
  unfold gdhKindAcceptOpkSessLegH
  rw [letV_eval_eq _ _ _ stL rfl, letV_eval_eq _ _ _ fgSc rfl, letV_eval_eq _ _ _ stL.1 rfl,
      letV_eval_eq _ _ _ stL.1.1.1 rfl, letV_eval_eq _ _ _ _ (gdh_pa2Mk_eval stL.1.1.1 _),
      letV_eval_eq _ _ _ stL.1.1.2 rfl, letV_eval_eq _ _ _ stL.1.1.2.1 rfl]
  dsimp only [bindV, Comp.eval]; rw [liftGdhComp_eval]
  refine ⟨(isQueryBoundP_bind (m := 0) (liftGdhToSign_ddhQueryBound _ (acceptOpkGdh2ShadowBH_ddhStep S f _ _ _ _ _ _).1)
    fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']), fun r hr => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨res, hres, rfl⟩ := hr
  simpa [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] using
    (acceptOpkGdh2ShadowBH_ddhStep S f _ _ _ _ _ _).2 _ (mem_support_liftGdhToSign hres)

private theorem gdhKindAccNoOpk_ddhLeg (S : Setup) (f : KeyIndKFuels)
    (stL : gdh1KeyActiveStateTy.denote) (fgSc : fgSessCtrTy.denote) (payL : accQTy.denote) :
    ((gdhKindAcceptNoOpkSessLegH S f).eval (.cons (stL, fgSc) (.cons payL .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * stL.1.1.2.2.1.length) ∧
    ∀ r ∈ support ((gdhKindAcceptNoOpkSessLegH S f).eval (.cons (stL, fgSc) (.cons payL .nil))),
      r.2.1.1.1.2.2.1.length ≤ stL.1.1.2.2.1.length + 1 ∧ r.2.2.1.length ≤ fgSc.1.length + 1 := by
  unfold gdhKindAcceptNoOpkSessLegH
  rw [letV_eval_eq _ _ _ stL rfl, letV_eval_eq _ _ _ fgSc rfl, letV_eval_eq _ _ _ stL.1 rfl,
      letV_eval_eq _ _ _ stL.1.1.1 rfl, letV_eval_eq _ _ _ stL.1.1.2 rfl, letV_eval_eq _ _ _ stL.1.1.2.1 rfl]
  dsimp only [bindV, Comp.eval]; rw [liftGdhComp_eval]
  refine ⟨(isQueryBoundP_bind (m := 0) (liftGdhToSign_ddhQueryBound _ (acceptNoOpkGdhShadowBH_ddhStep S f _ _ _ _ _).1)
    fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp [Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ']), fun r hr => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨res, hres, rfl⟩ := hr
  simpa [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] using
    (acceptNoOpkGdhShadowBH_ddhStep S f _ _ _ _ _).2 _ (mem_support_liftGdhToSign hres)

private theorem gdhKindHandle_ddhStepSess (S : Setup) (b : QueryBudget)
    (sK : gdh1KeyActiveKindStateTy.denote) (gq : KeyIndQuery S) (hS : isSessQ gq = true) :
    ((gdh1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (4 * gdhKindLenL sK) ∧
    ∀ p ∈ support ((gdh1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
      gdhKindLenL p.2 ≤ gdhKindLenL sK + 1 ∧ gdhKindLenS p.2 ≤ gdhKindLenS sK + 1 := by
  let f := keyIndKFuelsOfBudget S b
  let stL := projVal gdh1KeyActiveStateTy sK.1
  let fgSc := projVal fgSessCtrTy (sK.2.1, sK.2.2.1)
  have hsK : sK = (embedVal gdh1KeyActiveStateTy stL, sK.2) := by
    rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
  have hSc : (sK.2.1, sK.2.2.1) = embedVal fgSessCtrTy fgSc :=
    (embedVal_projVal fgSessCtrTy (sK.2.1, sK.2.2.1)).symm
  have hLenLEq : stL.1.1.2.2.1.length = gdhKindLenL sK := by
    dsimp [stL, gdhKindLenL]; exact projVal_list_length sK.1.1.1.2.2.1
  have hLenSEq : fgSc.1.length = gdhKindLenS sK := by
    dsimp [fgSc, gdhKindLenS]; exact projVal_list_length sK.2.1
  have hLiftSess : ∀ {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
      (payE : Expr pqAtomicOps (PayAtomic :: [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
      (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
        [.prod gdh1KeyActiveStateTy fgSessCtrTy, qPayTy]
        (.prod keyIndRespTy (.prod gdh1KeyActiveStateTy fgSessCtrTy)))
      (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
      (hLeg : ∀ payL,
        ((leg.eval (.cons (stL, fgSc) (.cons payL .nil))).IsQueryBoundP
          (fun q => isDdhChalQuery q = true) (4 * stL.1.1.2.2.1.length) ∧
        ∀ r ∈ support (leg.eval (.cons (stL, fgSc) (.cons payL .nil))),
          r.2.1.1.1.2.2.1.length ≤ stL.1.1.2.2.1.length + 1 ∧ r.2.2.1.length ≤ fgSc.1.length + 1))
      (payA : PayAtomic.denote) (qEnc : ((pqKeyIndCodec S).Q).denote),
      ((liftSigDdhSessArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil)))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) (4 * gdhKindLenL sK) ∧
      ∀ p ∈ support ((liftSigDdhSessArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil)))),
        gdhKindLenL p.2 ≤ gdhKindLenL sK + 1 ∧ gdhKindLenS p.2 ≤ gdhKindLenS sK + 1 := by
    intro qPayTy PayAtomic payE leg hU hLeg payA qEnc
    let payL := projVal qPayTy
      (payE.eval (.cons payA (.cons (embedVal gdh1KeyActiveStateTy stL, sK.2) (.cons qEnc .nil))))
    conv =>
      enter [1, 1]
      rw [hsK, sessArm_eval S payE leg hU payA stL fgSc sK.2 hSc qEnc payL (embedVal_projVal _ _).symm]
    refine ⟨by
      rw [map_eq_bind_pure_comp]
      exact (isQueryBoundP_bind (m := 0) (hLeg payL).1
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by rw [hLenLEq]; omega),
      fun p hp => ?_⟩
    rw [hsK, sessArm_eval S payE leg hU payA stL fgSc sK.2 hSc qEnc payL (embedVal_projVal _ _).symm,
      support_map, Set.mem_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := (hLeg payL).2 r hr
    have e1 : gdhKindLenL (embedVal gdh1KeyActiveStateTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sK.2.2.2))) =
        r.2.1.1.1.2.2.1.length := embedVal_list_length _
    have e2 : gdhKindLenS (embedVal gdh1KeyActiveStateTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sK.2.2.2))) =
        r.2.2.1.length := embedVal_list_length _
    rw [e1, e2, ← hLenLEq, ← hLenSEq]; exact ⟨h1, h2⟩
  unfold gdh1KeyKindHandleCH
  rw [dispatchKeyIndQ_eval]
  cases gq <;> simp only [isSessQ, Bool.false_eq_true] at hS
  · exact hLiftSess _ _ (gdhKindInitiateSessLegH_unsup S f true) (gdhKindInitSess_ddhLeg S f stL fgSc true) _ _
  · exact hLiftSess _ _ (gdhKindInitiateSessLegH_unsup S f false) (gdhKindInitSess_ddhLeg S f stL fgSc false) _ _
  · exact hLiftSess _ _ (gdhKindAcceptOpkSessLegH_unsup S f) (gdhKindAccOpk_ddhLeg S f stL fgSc) _ _
  · exact hLiftSess _ _ (gdhKindAcceptNoOpkSessLegH_unsup S f) (gdhKindAccNoOpk_ddhLeg S f stL fgSc) _ _

private theorem gdhKindHandle_ddhStepOther (S : Setup) (b : QueryBudget)
    (sK : gdh1KeyActiveKindStateTy.denote) (gq : KeyIndQuery S)
    (hR : isRoQ gq = false) (hS : isSessQ gq = false) :
    ((gdh1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) 0 ∧
    ∀ p ∈ support ((gdh1KeyKindHandleCH S b).eval (.cons sK (.cons ((pqKeyIndCodec S).qenc gq) .nil))),
      gdhKindLenL p.2 ≤ gdhKindLenL sK ∧ gdhKindLenS p.2 ≤ gdhKindLenS sK := by
  let f := keyIndKFuelsOfBudget S b
  let stL := projVal gdh1KeyActiveStateTy sK.1
  have hsK : sK = (embedVal gdh1KeyActiveStateTy stL, sK.2) := by
    rcases sK with ⟨s1, s2⟩; simp [stL, embedVal_projVal]
  have hLenLEq : stL.1.1.2.2.1.length = gdhKindLenL sK := by
    dsimp [stL, gdhKindLenL]; exact projVal_list_length sK.1.1.1.2.2.1
  have hLiftNoFg : ∀ {qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
      (payE : Expr pqAtomicOps (PayAtomic :: [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
      (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
        [gdh1KeyActiveStateTy, qPayTy] (.prod keyIndRespTy gdh1KeyActiveStateTy))
      (hU : leg.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
      (hZ : leg.queries lcDdhW1 lcZeroWS1 = 0)
      (hEqL : ∀ payL r, r ∈ support (leg.eval (.cons stL (.cons payL .nil))) →
        r.2.1.1.2.2.1 = stL.1.1.2.2.1)
      (payA : PayAtomic.denote) (qEnc : ((pqKeyIndCodec S).Q).denote),
      ((liftSigDdhNoFgArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil)))).IsQueryBoundP
        (fun q => isDdhChalQuery q = true) 0 ∧
      ∀ p ∈ support ((liftSigDdhNoFgArm S payE leg).eval (.cons payA (.cons sK (.cons qEnc .nil)))),
        gdhKindLenL p.2 ≤ gdhKindLenL sK ∧ gdhKindLenS p.2 ≤ gdhKindLenS sK := by
    intro qPayTy PayAtomic payE leg hU hZ hEqL payA qEnc
    let payL := projVal qPayTy
      (payE.eval (.cons payA (.cons (embedVal gdh1KeyActiveStateTy stL, sK.2) (.cons qEnc .nil))))
    have hArmZ : (liftSigDdhNoFgArm S payE leg).queries
        chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
      Nat.eq_zero_of_le_zero ((liftNoFg_queries_le S payE leg lcDdhW1 tlSigDdhKeyInd_ddhW).trans
        (le_of_eq hZ))
    refine ⟨((liftSigDdhNoFgArm S payE leg).queryBound_eval _ _ _ pqSigAndDdh_ddhW_hw
      pqSigAndDdh_fwdU_ddhBound _).mono (by rw [hArmZ]), fun p hp => ?_⟩
    rw [hsK, noFgArm_eval S payE leg hU payA stL sK.2 qEnc payL (embedVal_projVal _ _).symm,
      support_map, Set.mem_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    have e1 : gdhKindLenL (embedVal gdh1KeyActiveStateTy r.2, sK.2) = r.2.1.1.2.2.1.length :=
      embedVal_list_length _
    rw [e1, hEqL payL r hr, hLenLEq]
    exact ⟨le_rfl, le_rfl⟩
  unfold gdh1KeyKindHandleCH
  rw [dispatchKeyIndQ_eval]
  cases gq <;> simp only [isRoQ, isSessQ, Bool.true_eq_false] at hR hS
  · refine hLiftNoFg _ _ (gdhKindInitPrinLeg_unsup f.kOn)
      (by simp [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV_queries, bindV_queries,
            liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries])
      (fun payL r hr => ?_) _ _
    unfold gdhKindInitPrinLeg initPrin1KeyActiveGdhB at hr
    simp only [letV, bindV, Comp.eval, pure_bind] at hr
    split_ifs at hr
    · simp [Expr.eval, v] at hr; subst hr; rfl
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, _, _, _, rfl⟩ := hr; rfl
  · exact hLiftNoFg (qPayTy := .nat) _ _ (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapBase2_unsup, corruptB_unsup])
      (by simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries,
            liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries])
      (gdhWrapDelegNoFgLeg_fgL_unchanged _ (fun _ _ _ _ env r hr =>
        wrapBase2_fgL_unchanged _ _ _ env r hr) stL) _ _
  · refine hLiftNoFg _ _ (gdhKindGenSpkLegH_unsup f.kOn)
      (by simp [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH, genSpkGdhActiveBH,
            letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl_queries_ddh,
            gPrim_queries_wDdhGdh, Comp.queries])
      (fun payL r hr => ?_) _ _
    unfold gdhKindGenSpkLegH genSpk1KeyActiveGdhBH at hr
    rw [letV_eval_eq _ _ _ stL.1 rfl,
        letV_eval_eq _ _ _ stL.1.1.1 rfl,
        letV_eval_eq _ _ _ stL.1.1.2 rfl,
        letV_eval_eq _ _ _ stL.1.1.2.1 rfl,
        letV_eval_eq _ _ _ stL.1.2 rfl] at hr
    dsimp only [Comp.eval] at hr
    split_ifs at hr
    · simp [Expr.eval, v] at hr; subst hr; rfl
    · unfold caseOptV at hr; simp only [Comp.eval] at hr
      split at hr
      · simp [Expr.eval, v] at hr; subst hr; rfl
      · split_ifs at hr
        · simp [Expr.eval, v] at hr; subst hr; rfl
        · simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hr
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hr; rfl
    · simp only [bindV, Comp.eval, liftGdhComp_eval, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hr
      obtain ⟨res, hres, rfl⟩ := hr
      have h0 := mem_support_liftGdhToSign hres
      unfold genSpkGdhActiveBH at h0
      simp only [Comp.eval] at h0
      split_ifs at h0
      · simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at h0
        subst h0; rfl
      · unfold caseOptV at h0; simp only [Comp.eval] at h0
        split at h0
        · simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk', Env.get_zero', Env.get_succ'] at h0
          subst h0; rfl
        · simp only [letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at h0
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h0
          simp [smUpd, smMk, smFgL, Expr.eval, v, Ext.step_wk', Ext.refl_wk',
            Env.get_zero', Env.get_succ']
  · refine hLiftNoFg _ _ (gdhKindGenOpkLeg_unsup f.kOn)
      (by simp [gdhKindGenOpkLeg, genOpkActiveGdhB, letV_queries, bindV_queries,
            liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries])
      (fun payL r hr => ?_) _ _
    unfold gdhKindGenOpkLeg genOpkActiveGdhB at hr
    simp only [letV, bindV, Comp.eval, pure_bind] at hr
    split_ifs at hr
    · simp [Expr.eval, v] at hr; subst hr; rfl
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨_, _, _, _, rfl⟩ := hr; rfl
  · exact hLiftNoFg _ _ (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapBase2_unsup, testB_unsup])
      (by simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries,
            liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries])
      (gdhWrapDelegNoFgLeg_fgL_unchanged _ (fun _ _ _ _ env r hr =>
        wrapBase2_fgL_unchanged _ _ _ env r hr) stL) _ _
  · exact ⟨by simp [Comp.eval], fun p hp => by
      simp [Comp.eval, Expr.eval, Expr.v1] at hp; subst hp; exact ⟨le_rfl, le_rfl⟩⟩
  · exact hLiftNoFg _ _ (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapBase2_unsup, revealB_unsup])
      (by simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries,
            liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries])
      (gdhWrapDelegNoFgLeg_fgL_unchanged _ (fun _ _ _ _ env r hr =>
        wrapBase2_fgL_unchanged _ _ _ env r hr) stL) _ _
  · refine hLiftNoFg _ _ (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapSim2_unsup, registerGdhB_unsup])
      (by simp [gdhWrapDelegNoFgLeg, wrapSim2, registerGdhB, letV_queries, bindV_queries,
            liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries])
      (gdhWrapDelegNoFgLeg_fgL_unchanged _ (fun _ sm _ _ env r hr =>
        wrapSim2_fgL_unchanged _ _ (fun out hout => ?_) r hr) stL) _ _
    unfold registerGdhB at hout
    simp only [Comp.eval] at hout
    split_ifs at hout
    · simp [Expr.eval, v, Ext.step_wk', Ext.refl_wk'] at hout
      subst hout; rfl
    · simp only [bindV, Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨_, _, _, _, rfl⟩ := hout
      simp [smUpd, smMk, smFgL, Expr.eval, v, Ext.step_wk', Ext.refl_wk',
        Env.get_zero', Env.get_succ']
  · exact hLiftNoFg _ _ (gdhWrapDelegNoFgLeg_unsup _ fun _ _ _ _ => by
        rw [wrapBase2_unsup, revealSpkB_unsup])
      (by simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries,
            liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries])
      (gdhWrapDelegNoFgLeg_fgL_unchanged _ (fun _ _ _ _ env r hr =>
        wrapBase2_fgL_unchanged _ _ _ env r hr) stL) _ _

/-- **Direct semantic `isDdhChalQuery` cap on `fgKeyInd1KeyGapDhKindAtomicProgH`** under `BoundedAdv`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_ddhBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (U V : Bytes) :
    ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) := by
  obtain ⟨hTot, hRoM, hSessM⟩ := keyIndBoundedAdv_splits S b A
  let M_ro := min b.q_ro b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  by_cases hLe : 4 * b.q_total ^ 2 ≤ 4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)
  · refine (((fgKeyInd1KeyGapDhKindAtomicProgH S b).queryBound_eval
        (fun q => isDdhChalQuery q = true) chalIfaceDdhQueryWeight samplerZeroQueryWeight
        pqSigAndDdh_ddhW_hw pqSigAndDdh_fwdU_ddhBound (fun _ => A.1.run) b.q_total
        (fun _ => hTot) (U, V)).mono (fgKeyInd1KeyGapDhKindAtomicProgH_q_ddh_quad S b)).mono ?_
    unfold gdhQueryBudget; dsimp only
    change 4 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot ≤
      min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) +
        b.q_total + S.N_dh + S.N_sess_tot
    rw [Nat.min_eq_left hLe]
  · have hMin : min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) =
        4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1) :=
      Nat.min_eq_right (Nat.le_of_not_le hLe)
    have hInitZ := gdh1KeyKindInitC_ddhZero S b
    have hFinLe := gdh1KeyKindFinishCH_ddhQueries_le S b
    have hInitEmpty : ∀ p ∈ support ((gdh1KeyKindInitC S b).eval (.cons (U, V) .nil)),
        gdhKindLenL p.2 = 0 ∧ gdhKindLenS p.2 = 0 := by
      intro p hp
      let uvL := projVal (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (_root_.SignalPqxdh.LegacyCosted.B 32)) (U, V)
      have hEnv : (Env.cons (U, V) .nil : Env [.prod (PB 32) (PB 32)]) =
          embedEnv (.cons uvL .nil) := by
        simp [uvL, embedEnv, embedVal_projVal]
      simp only [gdh1KeyKindInitC, Comp.eval, hEnv,
        mapComp_eval tlSigDdhKeyInd (gdh1KeyKindBaseInit S b) (gdh1KeyKindBaseInit_unsup S b),
        mem_support_bind_iff, support_map, Set.mem_image, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨_, ⟨r0, hr0, rfl⟩, rfl⟩ := hp
      simp only [gdh1KeyKindBaseInit, letV, bindV, Comp.eval, pure_bind, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hr0
      obtain ⟨_, _, _, _, rfl⟩ := hr0
      exact ⟨rfl, rfl⟩
    unfold CostedReduction.eval CostedReduction.impl
    dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
    refine (isQueryBoundP_bind (m := (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) +
        (b.q_total + S.N_dh + S.N_sess_tot))
      (((gdh1KeyKindInitC S b).queryBound_eval _ _ _ pqSigAndDdh_ddhW_hw
        pqSigAndDdh_fwdU_ddhBound (.cons (U, V) .nil)).mono (by rw [hInitZ]))
      fun p hp => ?_).mono ?_
    · obtain ⟨hL0, hS0⟩ := hInitEmpty p hp
      refine (isQueryBoundP_bind (m := b.q_total + S.N_dh + S.N_sess_tot)
        ((simulateQ_handlerImpl_shadowDdhPhi gdhKindLenL gdhKindLenS (gdh1KeyKindHandleCH S b)
          (gdhKindHandle_ddhStepRo S b) (gdhKindHandle_ddhStepSess S b)
          (gdhKindHandle_ddhStepOther S b) A.1.run M_ro M_sess p.2 hRoM hSessM).mono
          (by rw [hL0, hS0, shadowDdhPhi_zero]))
        fun q _ => ((gdh1KeyKindFinishCH S b).queryBound_eval _ _ _ pqSigAndDdh_ddhW_hw
          pqSigAndDdh_fwdU_ddhBound (.cons q.2 (.cons q.1 .nil))).mono hFinLe).mono
        (by omega)
    · unfold gdhQueryBudget; dsimp only
      change 0 + ((4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) +
          (b.q_total + S.N_dh + S.N_sess_tot)) ≤
        min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) +
          b.q_total + S.N_dh + S.N_sess_tot
      rw [hMin]; omega

end HoistedDdhBounds

/-! ## 4. Closed `Res1ForAbstract.queryCaps` for `KeyInd.sig` & `KeyInd.gdh` + witnesses -/

section ConcreteKeyIndQueryCaps

set_option allowUnsafeReducibility true
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

theorem pqAuthSigAndDdhIface_dec_surj (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (v : (pqAuthSigAndDdhIface.cod g).denote) :
    ∃ u : (PrimBaseSpec + sigAndDdhSpec).Range (pqAuthSigAndDdhIface.enc g x),
      pqAuthSigAndDdhIface.dec g x u = v := by
  rcases g with (t | t) | (m | u)
  · cases t <;> first | exact ⟨v, rfl⟩ | exact ⟨⟨v.1, v.2.1, v.2.2⟩, rfl⟩
  · cases t <;> first | exact ⟨v, rfl⟩ | exact ⟨⟨v.1, v.2.1, v.2.2⟩, rfl⟩
  · exact ⟨v, rfl⟩
  · exact ⟨v, rfl⟩

theorem canonKiTruncQuery_qble (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (hg : QueriesIn (AuthSigDdhTagInRange W) (Comp.query (I := pqAuthSigAndDdhIface) g e))
    (ρ : Env Γ) :
    QBLe P ((canonKiTruncQuery W g e).eval ρ) ((Comp.query (I := pqAuthSigAndDdhIface) g e).eval ρ) := by
  intro _ k₁ k₂ hk M h
  have hc : (canonAuthSigDdhQuery W g e).eval ρ = (Comp.query g e).eval ρ :=
    canonAuthSigDdhC_eval W (.query g e) hg ρ
  change ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
      (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) : OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= k₂).IsQueryBoundP P M at h
  rw [bind_map_left, isQueryBoundP_query_bind_iff] at h
  have hTrunc : (truncQ (canonAuthSigDdhQuery W g e)).eval ρ >>= k₁ =
      ((Comp.query g e).eval ρ >>= fun y => k₁ ((truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval (.cons y ρ))) := by
    change (((canonAuthSigDdhQuery W g e).eval ρ >>= fun y => pure ((truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval (.cons y ρ))) >>= k₁) = _
    rw [hc, bind_assoc]; simp only [pure_bind]
  have hDoTrunc : ((truncQ (canonAuthSigDdhQuery W g e)).eval ρ >>= k₁).IsQueryBoundP P M := by
    rw [hTrunc]
    change ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) : OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= _).IsQueryBoundP P M
    rw [bind_map_left, isQueryBoundP_query_bind_iff]
    refine ⟨h.1, fun u => ?_⟩
    obtain ⟨u', hu'⟩ := pqAuthSigAndDdhIface_dec_surj g (e.eval ρ)
      ((truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)).eval (.cons (pqAuthSigAndDdhIface.dec g (e.eval ρ) u) ρ))
    exact hk _ _ (hu' ▸ h.2 u')
  have hNoTrunc : ((canonAuthSigDdhQuery W g e).eval ρ >>= k₁).IsQueryBoundP P M := by
    rw [hc]
    change ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
        (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) : OracleComp (PrimBaseSpec + sigAndDdhSpec) _)) >>= k₁).IsQueryBoundP P M
    rw [bind_map_left, isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun u => hk _ _ (h.2 u)⟩
  rcases g with (t | t) | (m | u)
  · exact hDoTrunc
  · exact hNoTrunc
  · exact hDoTrunc
  · exact hNoTrunc

/-- **Exact `IsQueryBoundP` preservation under `canonKiTruncR`:** pure declared-width answer
truncation (`truncE`) on `PTag`/`sign` answers preserves every coin-ignoring `IsQueryBoundP`
bound `1:1`. -/
theorem canonKiTruncR_eval_isQueryBoundP {κ : Type} {G : OracleSpec κ}
    {C : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G C rIn aIn aOut out)
    (hQ : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hR : (R.eval Adv x).IsQueryBoundP P M) :
    ((canonKiTruncR W R).eval Adv x).IsQueryBoundP P M := by
  let tr : CompStructTrans (O := pqAtomicOps) pqAuthSigAndDdhIface pqAuthSigAndDdhIface :=
    ⟨canonKiTruncC W, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hC : ∀ {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c → ∀ ρ, QBLe P ((canonKiTruncC W c).eval ρ) (c.eval ρ) :=
    fun c hUc ρ => compTrans_qble P (AuthSigDdhTagInRange W) tr
      (fun s e ρ _ k₁ k₂ hk M h => by
        have hfwd : pqAuthSigAndDdhIface.fwdU = fun u => (query (spec := PrimBaseSpec + sigAndDdhSpec) (.inl (.inl u)) : OracleComp (PrimBaseSpec + sigAndDdhSpec) (unifSpec.Range u)) := rfl
        change (simulateQ pqAuthSigAndDdhIface.fwdU (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ)) >>= k₂).IsQueryBoundP P M at h
        change (simulateQ pqAuthSigAndDdhIface.fwdU (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ)) >>= k₁).IsQueryBoundP P M
        rw [hfwd, simulateQ_coin_bind_isQueryBoundP_iff P hP0] at h ⊢; exact fun a ha => hk a M (h a ha))
      (fun g e hg ρ => canonKiTruncQuery_qble W P g e hg ρ)
      c hUc ρ
  exact redTrans_eval_isQueryBoundP (fun _ => rfl) (fun _ => rfl) P hP0 R
    (canonKiTruncC W R.init) (canonKiTruncC W R.handle) (canonKiTruncC W R.finish)
    (hC R.init hQ.init) (hC R.handle hQ.handle) (hC R.finish hQ.finish) Adv x hR

section IrredEvalCaps
attribute [local irreducible] CostedReduction.eval

private theorem ki_tArm_queryCaps_of_kernelSim1 (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    {rIn out : Ty pqAtomicSig}
    (hw : 0 < w)
    (H : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out)
    (InHon : rIn.denote → Prop)
    (wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) (PrimBaseSpec + sigAndDdhSpec) rIn.denote Unit Bool out.denote)
    (preds : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool) (caps : Fin 3 → ℕ)
    (hInR : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR (clampIn1 H)))
    (hClamp : ∀ x, InHon x → ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
      (clampIn1 H).eval (fun _ => oa) x = H.eval (fun _ => oa) x)
    (hCaps : ∀ (x : rIn.denote), InHon x → ∀ (A : BoundedAdv (KeyIndAdversary S) b) (i : Fin 3),
      (H.eval (fun _ => A.1.run) x).IsQueryBoundP (fun t => assocPred (preds i) t = true) (caps i))
    (R : OracleRAMTransducer)
    (hSim : ∀ (x : rIn.denote), InHon x → (wire.cIn.encode x).length ≤ nIO →
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
        AdvGameBounded wire.game b.q_total (keyIndKindCounts b) n oa → KeyIndAdvOK S b oa →
        KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
          (keyIndNativeSigDdhAns keyIndAnsCap) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 H)))
          wire R w b.q_total oa x) :
    ∀ (x : rIn.denote), InHon x → (wire.cIn.encode x).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
      AdvGameBounded wire.game b.q_total (keyIndKindCounts b) n oa → KeyIndAdvOK S b oa →
      ∀ j : Fin 3,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
            (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
          (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget) (preds j) q = true)
          (caps j) := by
  intro x hxHon hx oa hAGB hAdvOK j
  let fs := pqBaseSampFn w hw
  have hSim0 := hSim x hxHon hx oa hAGB hAdvOK
  have hEv : ∀ i : Fin 3, ((pqSigDdhToAuthR (clampIn1 H)).eval (fun _ => oa) x).IsQueryBoundP
      (fun t => assocPred (preds i) t = true) (caps i) := fun i => by
    rw [pqSigDdhToAuthR_eval, hClamp x hxHon]; exact hCaps x hxHon ⟨⟨oa⟩, hAdvOK⟩ i
  generalize pqSigDdhToAuthR (clampIn1 H) = R0 at hSim0 hInR hEv
  exact res1_assoc_queryCaps_of_kernelSim1_q (pqAuthSigDdhWireSecW tightWidths)
    pqAuthSigDdh_tight_wireCompat fs (keyIndNativeSigDdhAns keyIndAnsCap) (fun _ _ => True)
    (canonKiTruncR tightWidths R0) wire R w b.q_total preds caps
    (fun g x a _ ha => keyIndNativeSigDdhAns_of_shortAnsAt g x a ha) oa x hSim0
    (wireQueriesWithin_true (reSampI pqAuthSigAndDdhIface fs) _)
    (fun i => reSampR_eval_isQueryBoundP fs (pqBaseSampFn_deq w hw) (fun _ => rfl)
      (fun t => assocPred (preds i) t = true) (fun _ h => Bool.noConfusion h)
      (canonKiTruncR tightWidths R0) (fun _ => oa) x
      (canonKiTruncR_eval_isQueryBoundP tightWidths (fun t => assocPred (preds i) t = true)
        (fun _ h => Bool.noConfusion h) R0 hInR (fun _ => oa) x (hEv i))) j

/-- **T-arm `Res1ForAbstract.queryCaps` closer for `KeyInd.sig` (`canonKiTSigR`)**
(`PQ-KI-RES-sig` on the `CanonKiHeadlineT` T-chain) from `KernelSim1` at
`keyIndNativeSigDdhAns keyIndAnsCap`. -/
theorem ki_tSig_queryCaps_of_kernelSim1 (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hw : 0 < w) (R : OracleRAMTransducer)
    (hSim : ∀ (pk : Bytes), SigInHonest pk →
      ((sigWire (keyIndGame S)).cIn.encode pk).length ≤ nIO →
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
        AdvGameBounded (sigWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
        KeyIndAdvOK S b oa →
        KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
          (keyIndNativeSigDdhAns keyIndAnsCap)
          (canonKiTruncR tightWidths
            (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
          (sigWire (keyIndGame S)) R w b.q_total oa pk) :
    ∀ (pk : Bytes), SigInHonest pk → ((sigWire (keyIndGame S)).cIn.encode pk).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
      AdvGameBounded (sigWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
      KeyIndAdvOK S b oa →
      ∀ j : Fin 3,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
            (R.evalKernel w RAMMacros.none (sigWire (keyIndGame S)) (fun _ => oa) pk b.q_total))
          (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
            (sigChalPreds j) q = true)
          (![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b] j) :=
  ki_tArm_queryCaps_of_kernelSim1 S b (rIn := PB 32) hw (sigKeyInd1KeyKindAtomicProgH S b) SigInHonest
    (sigWire (keyIndGame S)) sigChalPreds
    ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
    (pqSigDdhToAuthR_clampIn1 _ ▸ redQueriesIn_clampIn1 _ _ (sigKH_toAuth_inRange S b))
    (fun pk hpk oa => clampIn1_eval _ _ (clampFixedBounded_sig hpk))
    (fun pk _ A i => by
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (sigKeyInd1KeyKindAtomicProgH_sigBounded S b (fun _ => A.1.run) pk)
        rcases t with (_ | _) | (_ | _) <;> exact ht
      · refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (sigKeyInd1KeyKindAtomicProgH_ddhBounded S b A pk)
        rcases t with (_ | _) | (_ | _) <;> exact ht
      · refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget S b A pk)
        rcases t with (_ | _) | (_ | _) <;> exact ht
      · omega)
    R hSim

/-- **T-arm `Res1ForAbstract.queryCaps` closer for `KeyInd.gdh` (`canonKiTGdhR`)**
(`PQ-KI-RES-gdh` on the `CanonKiHeadlineT` T-chain) from `KernelSim1` at
`keyIndNativeSigDdhAns keyIndAnsCap`. -/
theorem ki_tGdh_queryCaps_of_kernelSim1 (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hw : 0 < w) (R : OracleRAMTransducer)
    (hSim : ∀ (uv : Bytes × Bytes), GdhInHonest uv →
      ((gdhWire (keyIndGame S)).cIn.encode uv).length ≤ nIO →
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
        AdvGameBounded (gdhWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
        KeyIndAdvOK S b oa →
        KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
          (keyIndNativeSigDdhAns keyIndAnsCap)
          (canonKiTruncR tightWidths
            (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
          (gdhWire (keyIndGame S)) R w b.q_total oa uv) :
    ∀ (uv : Bytes × Bytes), GdhInHonest uv → ((gdhWire (keyIndGame S)).cIn.encode uv).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
      AdvGameBounded (gdhWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
      KeyIndAdvOK S b oa →
      ∀ j : Fin 3,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
            (R.evalKernel w RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => oa) uv b.q_total))
          (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
            (gdhChalPreds j) q = true)
          (![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] j) :=
  ki_tArm_queryCaps_of_kernelSim1 S b (rIn := .prod (PB 32) (PB 32)) hw (fgKeyInd1KeyGapDhKindAtomicProgH S b) GdhInHonest
    (gdhWire (keyIndGame S)) gdhChalPreds
    ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
    (pqSigDdhToAuthR_clampIn1 _ ▸ redQueriesIn_clampIn1 _ _ (gdhKH_toAuth_inRange S b))
    (fun uv huv oa => clampIn1_eval _ _ (clampFixedBounded_gdh huv))
    (fun ⟨U, V⟩ _ A i => by
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (fgKeyInd1KeyGapDhKindAtomicProgH_ddhBounded S b A U V)
        rcases t with (_ | _) | (_ | _) <;> exact ht
      · refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (fgKeyInd1KeyGapDhKindAtomicProgH_sigBounded S b (fun _ => A.1.run) U V)
        rcases t with (_ | _) | (_ | _) <;> exact ht
      · refine isQueryBoundP_mono_pred _ (fun t ht => ?_) (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget S b A (U, V))
        rcases t with (_ | _) | (_ | _) <;> exact ht
      · omega)
    R hSim

end IrredEvalCaps

/-- **Standalone `Res2ForAbstract.queryCaps` closer for `KeyInd.shcr`** (`PQ-KI-RES-shcr`) from
length-bounded `KernelSim2` on `clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)`. -/
theorem ki_shcr_queryCaps_of_kernelSim2 (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    (hw : 0 < w) (R : TwoStageRAMTransducer)
    (hSim : ∀ (x₁ x₂ : Bytes × Bytes),
      ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ nIO →
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ nIO →
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
        AdvGameBounded (shcrWire (keyIndGame S)).game b.q_total (keyIndKindCounts b) n oa →
        KeyIndAdvOK S (clampBudget b) oa →
        KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
          (keyIndNativePrimAns keyIndAnsCap)
          (canonAuthPrimR2 tightWidths
            (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
          (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ nIO)
          (shcrWire (keyIndGame S)) R w b.q_total oa x₁) :
    Arm2QueryCap b w n nIO (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) R (KeyIndAdvOK S (clampBudget b)) := by
  refine ⟨fun x₁ x₂ hx₁ hx₂ oa hAGB hAdvOK => ?_⟩
  let Rd0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  let fp := pqBaseSampFn w hw
  have hQ0 : Rd0.totalQueries primIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
    (totalQueries_clampIn2 _ _ _ _).le.trans (shcrKeyInd1KeyKindAtomicProgH_q_prim S b)
  have h1 := totalQueries_reSampR2 (f := fp) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total
  have h2 := CanonComp.canonAuthPrimR2_totalQueries tightWidths
    (wt := authPrimIfacePrimQueryWeight) (ws := samplerZeroQueryWeight)
    (fun _ => rfl) (pqPrimToAuthR2 Rd0) b.q_total
  have h3 := pqPrimToAuthR2_totalQueries Rd0 b.q_total
  have hTot : (reSampR2 fp (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))).totalQueries
      (I := reSampI pqAuthPrimIface fp)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
    Nat.le_trans (Nat.le_of_eq (h1.trans (h2.trans h3))) hQ0
  exact res2_prim_queryCaps_of_kernelSim2Q (pqAuthPrimWireSecW tightWidths) fp
    (keyIndNativePrimAns keyIndAnsCap) (fun _ _ => True)
    (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0)) (shcrWire (keyIndGame S))
    R w b.q_total (primQueryBudget S b) hTot
    (fun g x a _ ha => keyIndNativePrimAns_of_shortAnsAt g x a ha)
    oa hAGB.1 x₁ x₂ hx₂
    (kernelSim2Q_true_of_kernelSim2 (pqAuthPrimWireSecW tightWidths) fp
      (keyIndNativePrimAns keyIndAnsCap) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
      (shcrWire (keyIndGame S)) R w b.q_total oa x₁
      (hSim x₁ x₂ hx₁ hx₂ oa hAGB hAdvOK))

/-! ### Real-Hook Multi-Query Non-Empty Witnesses in Regime A (`w = 64, n = 2 ^ 20, q ≤ 2 ^ 24`)
and Regime B (`w = 192, n = 2 ^ 130 + 2 ^ 18` at `q ≤ 2 ^ 24` and `q = 2 ^ 30`, no `n ≤ ramWireMax`) -/

end ConcreteKeyIndQueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps
